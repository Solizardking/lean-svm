#!/usr/bin/env python3
"""Build tests/poh/vectors.json for Examples.PohVerify from a slot made by Agave v4.4.2.

tests/poh/agave_entries.bin is `wincode::serialize(&Vec<Entry>)` written by Agave's own crates
(copied from Solizardking/lean-solana-client tests/poh/fixtures/, provenance in its README;
160 entries, start hash 0x42*32, last hash in agave_SUMMARY.txt). This script parses the entries,
computes each entry's mixin (Agave's `hash_signatures`: leaf sha256(0x00 || sig), node
sha256(0x01 || l || r), odd levels pair the last node with itself), and checks that replaying
PoH from the start hash reproduces every entry hash Agave wrote and Agave's last hash. If the
mixin code were wrong that check would fail, so every vector below is anchored to Agave.

Vectors: each segment is instruction data `start[32] || record*` (record = num_hashes u64 LE,
kind u64 LE (0 tick, 1 entry with transactions), mixin[32], hash[32]) and the expected verdict.
Segments are runs of consecutive transaction entries (ticks here carry ~12,500 hashes, beyond
one transaction's compute budget), plus tampered copies that must be rejected.
"""
import hashlib, json, os, struct, sys

H = lambda b: hashlib.sha256(b).digest()


def cu16(b, p):
    v = 0
    for i in range(3):
        x = b[p + i]
        v |= (x & 0x7F) << (7 * i)
        if x < 0x80:
            return v, p + i + 1
    raise ValueError("short_vec")


def parse_tx(b, p):
    ns, p = cu16(b, p)
    sigs = [b[p + 64 * i:p + 64 * i + 64] for i in range(ns)]
    p += 64 * ns
    v0 = b[p] == 0x80
    p += 1 if v0 else 0
    p += 3
    nk, p = cu16(b, p)
    p += 32 * nk + 32
    ni, p = cu16(b, p)
    for _ in range(ni):
        p += 1
        na, p = cu16(b, p); p += na
        nd, p = cu16(b, p); p += nd
    if v0:
        nl, p = cu16(b, p)
        for _ in range(nl):
            p += 32
            nw, p = cu16(b, p); p += nw
            nr, p = cu16(b, p); p += nr
    return sigs, p


def parse(b):
    (n,) = struct.unpack_from("<Q", b, 0)
    p, out = 8, []
    for _ in range(n):
        nh, = struct.unpack_from("<Q", b, p)
        h = b[p + 8:p + 40]
        ntx, = struct.unpack_from("<Q", b, p + 40)
        p += 48
        sigs = []
        for _ in range(ntx):
            s, p = parse_tx(b, p)
            sigs += s
        out.append((nh, h, ntx, sigs))
    assert p == len(b)
    return out


def mixin(sigs):
    if not sigs:
        return bytes(32)
    lvl = [H(b"\x00" + s) for s in sigs]
    while len(lvl) > 1:
        lvl = [H(b"\x01" + lvl[i] + lvl[i + 1 if i + 1 < len(lvl) else i]) for i in range(0, len(lvl), 2)]
    return lvl[0]


def next_hash(h, nh, mix):
    if mix is None:
        for _ in range(nh):
            h = H(h)
        return h
    for _ in range(max(nh, 1) - 1):
        h = H(h)
    return H(h + mix)


def rec(nh, mix, h):
    return struct.pack("<QQ", nh, 0 if mix is None else 1) + (mix or bytes(32)) + h


def main():
    d = sys.argv[1] if len(sys.argv) > 1 else "tests/poh"
    b = open(os.path.join(d, "agave_entries.bin"), "rb").read()
    summ = dict(l.strip().split("=", 1) for l in open(os.path.join(d, "agave_SUMMARY.txt")) if "=" in l)
    es = parse(b)
    start = bytes.fromhex(summ["start_hash"])
    hashes, h = [], start
    for nh, eh, ntx, sigs in es:
        h = next_hash(h, nh, mixin(sigs) if ntx else None)
        assert h == eh, "replay disagrees with Agave's entry hash"
        hashes.append(h)
    assert h.hex() == summ["last_hash"] and len(es) == int(summ["entries"])
    vecs = []
    i = 0
    while i < len(es):
        if es[i][2] == 0:
            i += 1
            continue
        j = i
        while j < len(es) and es[j][2] > 0:
            j += 1
        prev = start if i == 0 else hashes[i - 1]
        recs = [rec(es[t][0], mixin(es[t][3]), es[t][1]) for t in range(i, j)]
        name = f"entries-{i}-{j - 1}"
        vecs.append({"name": name, "data": (prev + b"".join(recs)).hex(), "expect": True,
                     "final": hashes[j - 1].hex()})
        if len(vecs) <= 8:
            r0 = bytearray(recs[0])
            def bad(tag, mut):
                r = bytearray(r0); mut(r)
                vecs.append({"name": f"{name}-{tag}", "data": (prev + bytes(r) + b"".join(recs[1:])).hex(),
                             "expect": False})
            bad("hash-bit", lambda r: r.__setitem__(48, r[48] ^ 1))
            bad("mixin-bit", lambda r: r.__setitem__(16, r[16] ^ 0x80))
            bad("count+1", lambda r: struct.pack_into("<Q", r, 0, struct.unpack_from("<Q", r, 0)[0] + 1))
            bad("as-tick", lambda r: struct.pack_into("<Q", r, 8, 0))
            vecs.append({"name": f"{name}-bad-start", "data": (bytes([prev[0] ^ 1]) + prev[1:] + b"".join(recs)).hex(),
                         "expect": False})
        i = j
    json.dump({"source": "Agave v4.4.2 slot (lean-solana-client tests/poh/fixtures)",
               "vectors": vecs}, open(os.path.join(d, "vectors.json"), "w"), indent=1)
    print(f"{len(vecs)} vectors ({sum(v['expect'] for v in vecs)} accept); replay matches Agave's {len(es)} entry hashes")


if __name__ == "__main__":
    main()
