#!/usr/bin/env python3
"""Audit compiled Lean 4 C-IR for FBIP exclusivity checks and unintended RC=2 array clones.

Scans `.lake/build/ir/LeanSVM/Compiler/*.c` across hot compiler passes (`Lower*`, `Optimize*`,
`RegAlloc*`, `CodeGen*`, `Validate*`, `Spill*`, or `--all`) and reports per-file counts of:
  - `lean_is_exclusive` (FBIP exclusivity fast-path guards)
  - `lean_inc` / `lean_inc_ref` (reference-count increments)
  - array / ByteArray mutators (`lean_(byte_)?array_(u?set|fset|fswap|push|pop)`)
  - explicit clones (`lean_copy_byte_array`, `lean_copy_expand_array`)
  - `rc2_risk` sites where `lean_inc(v)` immediately precedes a mutator on `v`.
"""
import argparse
import dataclasses
import re
import sys
from pathlib import Path

HOT_PREFIXES = ("Lower", "Optimize", "RegAlloc", "CodeGen", "Validate", "Spill")

EXCL_RE = re.compile(r"\blean_is_exclusive\b")
INC_RE = re.compile(r"\blean_inc(?:_ref)?\s*\(\s*([A-Za-z0-9_]+)\s*\)")
MUT_RE = re.compile(
    r"\b(lean_(?:byte_)?array_(?:u?set|fset|fswap|push|pop))\s*\(\s*([A-Za-z0-9_]+)"
)
COPY_RE = re.compile(r"\b(lean_copy_byte_array|lean_copy_expand_array)\s*\(")
FN_DEF_RE = re.compile(r"^LEAN_EXPORT\s+.+?\b([A-Za-z0-9_]+)\s*\(")


@dataclasses.dataclass
class Rc2Finding:
    file_name: str
    line: int
    fn_name: str
    kind: str
    op: str
    var: str


@dataclasses.dataclass
class FileAudit:
    file_name: str
    bytes_size: int
    excl_count: int
    inc_count: int
    mut_count: int
    explicit_copy_count: int
    rc2_risk_count: int
    findings: list[Rc2Finding]


def audit_c_file(path: Path) -> FileAudit:
    lines = path.read_text(errors="replace").splitlines()
    excl_count = 0
    inc_count = 0
    mut_count = 0
    explicit_copy_count = 0
    findings: list[Rc2Finding] = []
    cur_fn = "<toplevel>"

    for idx, line in enumerate(lines):
        fn_m = FN_DEF_RE.match(line)
        if fn_m:
            cur_fn = fn_m.group(1)

        excl_count += len(EXCL_RE.findall(line))
        inc_count += len(INC_RE.findall(line))

        copy_m = COPY_RE.search(line)
        if copy_m:
            explicit_copy_count += 1
            findings.append(
                Rc2Finding(path.name, idx + 1, cur_fn, "explicit_copy", copy_m.group(1), "-")
            )

        mut_m = MUT_RE.search(line)
        if mut_m:
            mut_count += 1
            op, var = mut_m.group(1), mut_m.group(2)
            window = "\n".join(lines[max(0, idx - 12) : idx])
            if re.search(rf"\blean_inc(?:_ref)?\s*\(\s*{re.escape(var)}\s*\)", window):
                kind = "shared_fallback_inc" if "lean_dec(" in window or "v_isShared" in window else "direct_inc_before_mut"
                findings.append(Rc2Finding(path.name, idx + 1, cur_fn, kind, op, var))

    return FileAudit(
        file_name=path.name,
        bytes_size=path.stat().st_size,
        excl_count=excl_count,
        inc_count=inc_count,
        mut_count=mut_count,
        explicit_copy_count=explicit_copy_count,
        rc2_risk_count=len(findings),
        findings=findings,
    )


def select_ir_files(ir_dir: Path, audit_all: bool, explicit_files: list[str]) -> list[Path]:
    if explicit_files:
        return [Path(f) for f in explicit_files if Path(f).exists()]
    if not ir_dir.exists():
        return []
    files = sorted(ir_dir.glob("*.c"))
    if audit_all:
        return files
    return [f for f in files if f.name.startswith(HOT_PREFIXES)]


def format_report(results: list[FileAudit], top_n: int, verbose: bool) -> str:
    out: list[str] = []
    hdr = f"{'File':40s} {'Excl':>6s} {'Inc':>7s} {'ArrMut':>7s} {'Copy':>5s} {'RC2Risk':>8s}"
    out.append(hdr)
    out.append("-" * len(hdr))
    tot_excl = tot_inc = tot_mut = tot_copy = tot_rc2 = 0
    all_findings: list[Rc2Finding] = []
    for r in results:
        tot_excl += r.excl_count
        tot_inc += r.inc_count
        tot_mut += r.mut_count
        tot_copy += r.explicit_copy_count
        tot_rc2 += r.rc2_risk_count
        all_findings.extend(r.findings)
        if verbose or r.mut_count > 0 or r.rc2_risk_count > 0 or r.excl_count > 0:
            out.append(
                f"{r.file_name:40s} {r.excl_count:6d} {r.inc_count:7d} "
                f"{r.mut_count:7d} {r.explicit_copy_count:5d} {r.rc2_risk_count:8d}"
            )
    out.append("-" * len(hdr))
    out.append(
        f"{'TOTAL (' + str(len(results)) + ' files)':40s} {tot_excl:6d} {tot_inc:7d} "
        f"{tot_mut:7d} {tot_copy:5d} {tot_rc2:8d}"
    )
    if all_findings and top_n > 0:
        out.append("")
        out.append(f"Top {min(top_n, len(all_findings))} RC=2 clone risk sites:")
        for f in all_findings[:top_n]:
            out.append(f"  - {f.file_name}:{f.line} [{f.kind}] {f.op}({f.var}) in {f.fn_name}")
    return "\n".join(out)


def main() -> int:
    ap = argparse.ArgumentParser(description="Audit LeanSVM Compiler C-IR for FBIP / RC=2 clones.")
    ap.add_argument(
        "--ir-dir",
        default=".lake/build/ir/LeanSVM/Compiler",
        help="Path to compiled C-IR directory",
    )
    ap.add_argument("--all", action="store_true", help="Audit all Compiler *.c files, not just hot passes")
    ap.add_argument("--top", type=int, default=15, help="Show top N RC=2 risk sites")
    ap.add_argument("--verbose", action="store_true", help="Include files with zero array mutators")
    ap.add_argument("--fail-on-explicit-copy", action="store_true", help="Exit nonzero on explicit copy calls")
    ap.add_argument("files", nargs="*", help="Optional explicit .c files to audit")
    args = ap.parse_args()

    ir_dir = Path(args.ir_dir)
    c_files = select_ir_files(ir_dir, args.all, args.files)
    if not c_files:
        print(f"FBIP C-IR audit: no C files found under {ir_dir} (run `lake build` first)")
        return 0

    results = [audit_c_file(p) for p in c_files]
    print(format_report(results, args.top, args.verbose))
    if args.fail_on_explicit_copy and any(r.explicit_copy_count > 0 for r in results):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
