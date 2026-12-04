"""
Primary AST-Audited Zero-Float Pure-Stdlib Verifier for All Six Remaining Open
d in {3, 4} Hypercube Statistics Constants (Cycle 18 — Six-Crown Full-Q_5 Sweep).

Verifies in 100% exact integer and Fraction arithmetic (zero floats, zero '/' true-division,
strict stdlib import whitelist enforced by AST self-audit):
  1. stat_3_3 : lambda(3, 3)
  2. stat_4_1 : lambda(4, 1)
  3. stat_4_3 : lambda(4, 3)
  4. stat_4_5 : lambda(4, 5)
  5. stat_4_6 : lambda(4, 6)
  6. stat_4_7 : lambda(4, 7)

For each certificate:
  - Exact integer Gram PSD reconstruction Q = R^T R / D_g for all 11 Q_4 blocks and all Q_3->Q_4 blocks.
  - Exact stabilizer averaging Qbar_t^{(3)} = avg_{g in Stab(tau_t)} Pi_g^T Q_t^{(3)} Pi_g.
  - Exact pairwise envelope verification 2 * Qbar_t^{(3)}[i, j] <= uF[wc[i]] + uF[wc[j]].
  - Exact exhaustion of ALL Case-1 Stab(c_0)-orbit representatives on Q_5.
  - Exact exhaustion of ALL vertex-count-coupled two-tier Case-2 multiset tuples on Q_5.
  - Exact verification of all four finite-n diagonal upper-bound constants (mu <= K).
"""
import ast
import hashlib
import itertools
import json
import pathlib
import sys
import time
from fractions import Fraction

ALLOWED_IMPORTS = frozenset({"ast", "fractions", "hashlib", "itertools", "json", "pathlib", "sys", "time"})


def ast_audit_file(path):
    """Strict AST audit: enforces pure-stdlib import whitelist and bans float literals,
    float() calls, true-division '/', time.time(), and dynamic eval/exec."""
    src = pathlib.Path(path).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(path))
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root not in ALLOWED_IMPORTS:
                    violations.append(f"Disallowed import '{alias.name}' at line {node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root not in ALLOWED_IMPORTS:
                violations.append(f"Disallowed from-import '{node.module}' at line {node.lineno}")
        elif isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            violations.append(f"Float literal {node.value!r} at line {node.lineno}")
        elif isinstance(node, ast.Div):
            violations.append(f"True-division '/' operator in {path}")
        elif isinstance(node, ast.Name) and node.id in {"float", "eval", "exec", "compile"}:
            violations.append(f"Disallowed builtin '{node.id}' at line {node.lineno}")
        elif isinstance(node, ast.Attribute) and node.attr == "time":
            violations.append(f"Disallowed '.time' access at line {node.lineno}")
    assert not violations, f"AST audit failed on {path}: {violations}"


def fmt_dec(fr, digits=8):
    """Exact decimal formatting of a Fraction using pure integer arithmetic."""
    neg = fr < 0
    a = -fr if neg else fr
    scale = 10 ** digits
    scaled = (a.numerator * scale) // a.denominator
    whole = scaled // scale
    frac = scaled % scale
    sign = "-" if neg else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def fmt_ms(ns):
    ms = ns // 1000000
    return f"{ms // 1000}.{ms % 1000:03d}s"


def cube_autos(d):
    n = 1 << d
    return [
        tuple(sum((1 << i) for i in range(d) if (v >> p[i]) & 1) ^ m for v in range(n))
        for m in range(n)
        for p in itertools.permutations(range(d))
    ]


def subcubes(d, k):
    res = []
    for cs in itertools.combinations(range(d), k):
        others = [c for c in range(d) if c not in cs]
        for fix in range(1 << (d - k)):
            base = sum((1 << others[i]) for i in range(d - k) if (fix >> i) & 1)
            res.append(tuple(base | sum((1 << cs[j]) for j in range(k) if (b >> j) & 1) for b in range(1 << k)))
    return res


def build_geometry():
    autos3 = cube_autos(3)
    autos4 = cube_autos(4)

    q3_reps, q3_to_rep = [], [None] * 256
    for c in range(256):
        if q3_to_rep[c] is not None:
            continue
        tid = len(q3_reps)
        q3_reps.append(c)
        for mp in autos3:
            nc = sum((1 << mp[v]) for v in range(8) if (c >> v) & 1)
            if q3_to_rep[nc] is None:
                inv = [0] * 8
                for v in range(8):
                    inv[mp[v]] = v
                q3_to_rep[nc] = (tid, tuple(inv))
    assert len(q3_reps) == 22
    q3_stabs = [
        [mp for mp in autos3 if sum((1 << mp[v]) for v in range(8) if (rep >> v) & 1) == rep]
        for rep in q3_reps
    ]

    q4_canon = [-1] * 65536
    q4_reps, q4_stabs = [], []
    for c in range(65536):
        if q4_canon[c] != -1:
            continue
        cid = len(q4_reps)
        q4_reps.append(c)
        st = []
        for mp in autos4:
            nc = 0
            x = c
            while x:
                lsb = x & -x
                nc |= 1 << mp[lsb.bit_length() - 1]
                x ^= lsb
            q4_canon[nc] = cid
            if nc == c:
                st.append(mp)
        q4_stabs.append(st)
    assert len(q4_reps) == 402
    pop_q4 = [c.bit_count() for c in q4_reps]

    q4_spec_order = [
        (0, 2, 0), (0, 2, 1),
        (1, 2, 0), (1, 2, 1), (1, 2, 3),
        (2, 3, 0), (2, 3, 1), (2, 3, 3), (2, 3, 6), (2, 3, 7), (2, 3, 15),
    ]
    q4_inc = {}
    for s, m, ts in [(0, 2, [0, 1]), (1, 2, [0, 1, 3]), (2, 3, [0, 1, 3, 6, 7, 15])]:
        ns, nm = 1 << s, 1 << m
        nf = 1 << (nm - ns)
        th = []
        for v0 in range(16):
            for sc in itertools.permutations(range(4), s):
                rem = [c for c in range(4) if c not in sc]
                ab = []
                for Ac in itertools.permutations(rem, m - s):
                    rem2 = [c for c in rem if c not in Ac]
                    for Bc in itertools.permutations(rem2, m - s):
                        cA = list(sc) + list(Ac)
                        cB = list(sc) + list(Bc)
                        ab.append((
                            tuple(v0 ^ sum((1 << cA[j]) for j in range(m) if (b >> j) & 1) for b in range(nm)),
                            tuple(v0 ^ sum((1 << cB[j]) for j in range(m) if (b >> j) & 1) for b in range(nm)),
                        ))
                th.append((tuple(v0 ^ sum((1 << sc[j]) for j in range(s) if (b >> j) & 1) for b in range(ns)), ab))
        for t in ts:
            per_hid = []
            for Hc in q4_reps:
                cnts = {}
                for vs, ab in th:
                    if sum((1 << j) for j, v in enumerate(vs) if (Hc >> v) & 1) != t:
                        continue
                    for vA, vB in ab:
                        fa = sum((1 << (j - ns)) for j in range(ns, nm) if (Hc >> vA[j]) & 1)
                        fb = sum((1 << (j - ns)) for j in range(ns, nm) if (Hc >> vB[j]) & 1)
                        cnts[(fa, fb)] = cnts.get((fa, fb), 0) + 1
                per_hid.append(list(cnts.items()))
            q4_inc[(s, m, t)] = (nf, per_hid)

    q5_facets = subcubes(5, 4)
    cross_facets = [
        ([(j, v) for j, v in enumerate(vs) if v < 16], [(j, v - 16) for j, v in enumerate(vs) if v >= 16])
        for vs in q5_facets
        if not (all(v < 16 for v in vs) or all(v >= 16 for v in vs))
    ]
    q5_q3s = []
    for cs in itertools.combinations(range(5), 3):
        rem = [c for c in range(5) if c not in cs]
        c1, c2 = rem[0], rem[1]
        for b1 in (0, 1):
            for b2 in (0, 1):
                vsC = tuple(((b1 << c1) | (b2 << c2)) | sum((1 << cs[j]) for j in range(3) if (b >> j) & 1) for b in range(8))
                vsA = tuple((((1 - b1) << c1) | (b2 << c2)) | sum((1 << cs[j]) for j in range(3) if (b >> j) & 1) for b in range(8))
                vsB = tuple(((b1 << c1) | ((1 - b2) << c2)) | sum((1 << cs[j]) for j in range(3) if (b >> j) & 1) for b in range(8))
                q5_q3s.append((vsC, vsA, vsB))

    def sp16(vs):
        return ([(j, v) for j, v in enumerate(vs) if v < 16], [(j, v - 16) for j, v in enumerate(vs) if v >= 16])

    q3_splits = [(sp16(a), sp16(b), sp16(c)) for a, b, c in q5_q3s]
    q3s_in_q4 = subcubes(4, 3)

    return {
        "q3_reps": q3_reps, "q3_to_rep": q3_to_rep, "q3_stabs": q3_stabs,
        "q4_canon": q4_canon, "q4_reps": q4_reps, "q4_stabs": q4_stabs,
        "pop_q4": pop_q4, "q4_spec_order": q4_spec_order, "q4_inc": q4_inc,
        "cross_facets": cross_facets, "q3_splits": q3_splits, "q3s_in_q4": q3s_in_q4,
    }


def gram_int(R_rows, nf):
    G = [[0] * nf for _ in range(nf)]
    for row in R_rows:
        assert len(row) == nf, f"Gram row length {len(row)} != {nf}"
        for x in row:
            assert isinstance(x, int) and not isinstance(x, bool), "Non-integer Gram entry"
        for i in range(nf):
            ri = row[i]
            if ri == 0:
                continue
            for j in range(i, nf):
                G[i][j] += ri * row[j]
    for i in range(nf):
        for j in range(i):
            G[i][j] = G[j][i]
    return G


def verify_cert(geo, cert_path):
    t0 = time.monotonic_ns()
    raw = pathlib.Path(cert_path).read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))

    name = cert["target"]
    d_tgt = cert["d"]
    s_tgt = cert["s"]
    D_g = cert["D_g"]
    D_u = cert["D_u"]
    assert isinstance(D_g, int) and D_g > 0
    assert isinstance(D_u, int) and D_u > 0
    bound = Fraction(cert["bound"][0], cert["bound"][1])

    S_flag = cert["S_flag"]
    S_enum = cert["S_enum"]
    q4_specs = [tuple(x) for x in cert["q4_specs"]]
    R4_list = cert["R4"]
    q3_tids = cert["q3_tids"]
    R3_list = cert["R3"]
    uF_int = cert["uF_int"]

    N4 = 402
    assert all(isinstance(c, int) and 0 <= c < N4 for c in S_flag), "Out-of-range S_flag"
    assert all(isinstance(c, int) and 0 <= c < N4 for c in S_enum), "Out-of-range S_enum"
    assert all(isinstance(t, int) and 0 <= t < 22 for t in q3_tids), "Out-of-range q3_tids"
    assert len(S_flag) == len(set(S_flag)) and len(S_enum) == len(set(S_enum))
    assert set(S_flag).issubset(set(S_enum))
    assert len(q4_specs) == len(set(q4_specs)) and len(q4_specs) == len(R4_list)
    assert len(q3_tids) == len(set(q3_tids)) and len(q3_tids) == len(R3_list)
    assert len(uF_int) == len(S_flag)
    assert all(isinstance(u, int) and u >= 0 for u in uF_int)

    q4_reps = geo["q4_reps"]
    q4_canon = geo["q4_canon"]
    q4_stabs = geo["q4_stabs"]
    q3_reps = geo["q3_reps"]
    q3_to_rep = geo["q3_to_rep"]
    q3_stabs = geo["q3_stabs"]
    pop_q4 = geo["pop_q4"]
    q4_inc = geo["q4_inc"]
    cross_facets = geo["cross_facets"]
    q3_splits = geo["q3_splits"]
    q3s_in_q4 = geo["q3s_in_q4"]

    if d_tgt == 3:
        B4_ex = [
            Fraction(sum(1 for sc in q3s_in_q4 if sum((Hc >> v) & 1 for v in sc) == s_tgt), 8)
            for Hc in q4_reps
        ]
    elif d_tgt == 4:
        B4_ex = [Fraction(1 if pop_q4[hid] == s_tgt else 0, 1) for hid in range(N4)]
    else:
        raise AssertionError(f"Unsupported d={d_tgt}")

    mu02 = Fraction(0)
    mu12 = Fraction(0)
    mu23 = Fraction(0)
    for spec, R4 in zip(q4_specs, R4_list):
        assert spec in q4_inc, f"Unknown Q4 block spec {spec}"
        nf, per_hid = q4_inc[spec]
        if not R4:
            continue
        G = gram_int(R4, nf)
        md = Fraction(max(G[i][i] for i in range(nf)), D_g)
        s_b, m_b, _ = spec
        if (s_b, m_b) == (0, 2) and md > mu02:
            mu02 = md
        elif (s_b, m_b) == (1, 2) and md > mu12:
            mu12 = md
        elif (s_b, m_b) == (2, 3) and md > mu23:
            mu23 = md
        for hid in range(N4):
            acc = 0
            for (fa, fb), cnt in per_hid[hid]:
                acc += cnt * G[fa][fb]
            if acc:
                B4_ex[hid] += Fraction(acc, 384 * D_g)

    sf_set = set(S_flag)
    se_set = set(S_enum)
    sf_pos = {cid: idx for idx, cid in enumerate(S_flag)}
    uF_ex = [Fraction(u, D_u) for u in uF_int]

    Q3bar_ex = []
    active_q3 = []
    blk_by_tid = {}
    mu34 = Fraction(0)
    for bi, (tid, R3) in enumerate(zip(q3_tids, R3_list)):
        rep = q3_reps[tid]
        wt = [w for w in range(256) if q4_canon[rep | (w << 8)] in sf_set]
        w2i = {w: i for i, w in enumerate(wt)}
        nf = len(wt)
        assert nf >= 2
        G = gram_int(R3, nf)
        perms = []
        for mp in q3_stabs[tid]:
            p = [0] * nf
            for idx, w in enumerate(wt):
                nw = 0
                x = w
                while x:
                    lsb = x & -x
                    nw |= 1 << mp[lsb.bit_length() - 1]
                    x ^= lsb
                p[idx] = w2i[nw]
            perms.append(p)
        ns = len(perms)
        Qb = [[Fraction(0)] * nf for _ in range(nf)]
        wcs = [sf_pos[q4_canon[rep | (w << 8)]] for w in wt]
        for i in range(nf):
            for j in range(i, nf):
                acc = sum(G[p[i]][p[j]] for p in perms)
                val = Fraction(acc, ns * D_g)
                Qb[i][j] = val
                Qb[j][i] = val
                if i == j and val > mu34:
                    mu34 = val
                assert 2 * val <= uF_ex[wcs[i]] + uF_ex[wcs[j]], (
                    f"Envelope failed in {name} Q3[{bi}]({i},{j})"
                )
        Q3bar_ex.append(Qb)
        blk_by_tid[tid] = bi
        active_q3.append((tid, rep, wt, w2i))

    # Verify finite-n K constants
    fk = cert["finite_n_K"]
    K02 = Fraction(fk["K02"][0], fk["K02"][1])
    K12 = Fraction(fk["K12"][0], fk["K12"][1])
    K23 = Fraction(fk["K23"][0], fk["K23"][1])
    K34 = Fraction(fk["K34"][0], fk["K34"][1])
    assert mu02 <= K02 and mu12 <= K12 and mu23 <= K23 and mu34 <= K34

    # Case-2 exact exhaustion
    S_mid = [i for i in S_enum if i not in sf_set]
    Out = [i for i in range(N4) if i not in se_set]
    out_by_p = {p: [i for i in Out if pop_q4[i] == p] for p in range(17)}
    mid_by_p = {p: [i for i in S_mid if pop_q4[i] == p] for p in range(17)}
    sf_by_p = {p: [idx for idx, cid in enumerate(S_flag) if pop_q4[cid] == p] for p in range(17)}
    out_ps = sorted(p for p, v in out_by_p.items() if v)
    mid_ps = sorted(p for p, v in mid_by_p.items() if v)
    sf_ps = sorted(p for p, v in sf_by_p.items() if v)

    M_out = {p: max(B4_ex[i] for i in out_by_p[p]) for p in out_ps}
    M_mid = {p: max(B4_ex[i] for i in mid_by_p[p]) for p in mid_ps}
    M_fl = {
        (mf, p): max(B4_ex[S_flag[k]] + Fraction(mf - 1, 8) * uF_ex[k] for k in sf_by_p[p])
        for mf in range(1, 6) for p in sf_ps
    }
    max_c2 = Fraction(-1000)
    n_c2 = 0
    for V in range(33):
        P_oo = max((M_out[p1] + M_out[V - p1] for p1 in out_ps if (V - p1) in M_out), default=None)
        P_mid = max((M_mid[p1] + M_out[V - p1] for p1 in mid_ps if (V - p1) in M_out), default=None)
        P_fl = {
            mf: max((M_fl[(mf, p1)] + M_out[V - p1] for p1 in sf_ps if (V - p1) in M_out), default=None)
            for mf in range(1, 6)
        }
        for mf in range(6):
            for me in range(6 - mf):
                mo = 5 - mf - me
                if (mo > 0 and P_oo is None) or (me > 0 and P_mid is None) or (mf > 0 and P_fl[mf] is None):
                    continue
                n_c2 += 1
                val = ((mo * P_oo if mo else Fraction(0))
                       + (me * P_mid if me else Fraction(0))
                       + (mf * P_fl[mf] if mf else Fraction(0))) * Fraction(1, 10)
                if val > max_c2:
                    max_c2 = val
    assert max_c2 <= bound, f"Case-2 exceeded bound for {name}: {max_c2} > {bound}"

    # Case-1 exact integer exhaustion over ALL Stab(c_0)-orbit representatives
    L_ALL = 384 * 48 * 40 * D_g
    B4_L = []
    for x in B4_ex:
        num = x * L_ALL
        assert num.denominator == 1 and num.numerator % 10 == 0
        B4_L.append(num.numerator // 10)
    Q3_L = []
    for Qb in Q3bar_ex:
        nf = len(Qb)
        mat = [[0] * nf for _ in range(nf)]
        for i in range(nf):
            for j in range(nf):
                num = Qb[i][j] * L_ALL
                assert num.denominator == 1 and num.numerator % 40 == 0
                mat[i][j] = num.numerator // 40
        Q3_L.append(mat)

    se_masks = [m for m in range(65536) if q4_canon[m] in se_set]
    se_idx = {m: i for i, m in enumerate(se_masks)}
    cf_lo = [[sum((1 << j) for j, v in lo if (m >> v) & 1) for m in se_masks] for lo, _ in cross_facets]
    cf_hi = [[sum((1 << j) for j, v in hi if (m >> v) & 1) for m in se_masks] for _, hi in cross_facets]
    q3_lo_C = [[sum((1 << j) for j, v in spC[0] if (m >> v) & 1) for m in se_masks] for spC, _, _ in q3_splits]
    q3_hi_C = [[sum((1 << j) for j, v in spC[1] if (m >> v) & 1) for m in se_masks] for spC, _, _ in q3_splits]
    q3_lo_A = [[sum((1 << j) for j, v in spA[0] if (m >> v) & 1) for m in se_masks] for _, spA, _ in q3_splits]
    q3_hi_A = [[sum((1 << j) for j, v in spA[1] if (m >> v) & 1) for m in se_masks] for _, spA, _ in q3_splits]
    q3_lo_B = [[sum((1 << j) for j, v in spB[0] if (m >> v) & 1) for m in se_masks] for _, _, spB in q3_splits]
    q3_hi_B = [[sum((1 << j) for j, v in spB[1] if (m >> v) & 1) for m in se_masks] for _, _, spB in q3_splits]

    m3_tbl = [None] * 256
    for mC in range(256):
        tid, inv = q3_to_rep[mC]
        bi = blk_by_tid.get(tid)
        if bi is None:
            continue
        w2i = active_q3[bi][3]
        comp = [-1] * 256
        for raw_w in range(256):
            nw = 0
            x = raw_w
            while x:
                lsb = x & -x
                nw |= 1 << inv[lsb.bit_length() - 1]
                x ^= lsb
            comp[raw_w] = w2i.get(nw, -1)
        m3_tbl[mC] = (bi, comp)

    n_c1 = 0
    max_c1_L = -10 ** 40
    for cid0 in S_enum:
        c0 = q4_reps[cid0]
        stab = q4_stabs[cid0]
        seen = set()
        i0 = se_idx[c0]
        for c1 in se_masks:
            if q4_canon[c1] < cid0 or c1 in seen:
                continue
            for mp in stab:
                nc = 0
                x = c1
                while x:
                    lsb = x & -x
                    nc |= 1 << mp[lsb.bit_length() - 1]
                    x ^= lsb
                seen.add(nc)
            n_c1 += 1
            i1 = se_idx[c1]
            tot = B4_L[cid0] + B4_L[q4_canon[c1]]
            for k in range(8):
                tot += B4_L[q4_canon[cf_lo[k][i0] | cf_hi[k][i1]]]
            for k in range(40):
                info = m3_tbl[q3_lo_C[k][i0] | q3_hi_C[k][i1]]
                if info is None:
                    continue
                bi, comp = info
                ia = comp[q3_lo_A[k][i0] | q3_hi_A[k][i1]]
                if ia < 0:
                    continue
                ib = comp[q3_lo_B[k][i0] | q3_hi_B[k][i1]]
                if ib < 0:
                    continue
                tot += Q3_L[bi][ia][ib]
            if tot > max_c1_L:
                max_c1_L = tot

    max_c1 = Fraction(max_c1_L, L_ALL)
    assert max_c1 <= bound, f"Case-1 exceeded bound for {name}: {max_c1} > {bound}"

    dt = time.monotonic_ns() - t0
    print(f"[PASS] ({d_tgt},{s_tgt}) CERTIFIED: <= {bound.numerator}/{bound.denominator} = {fmt_dec(bound)} ({fmt_ms(dt)})")
    print(f"       Cert SHA-256 = {sha} ({len(raw)} bytes, {len(q3_tids)} Q3 blocks)")
    print(f"       Case-1: {n_c1} reps -> max = {fmt_dec(max_c1)} | Case-2: {n_c2} tuples -> max = {fmt_dec(max_c2)}")
    print(f"       Finite-n diag: mu02={fmt_dec(mu02,6)}<={K02}, mu12={fmt_dec(mu12,6)}<={K12}, mu23={fmt_dec(mu23,6)}<={K23}, mu34={fmt_dec(mu34,6)}<={K34}")


def main():
    t_all = time.monotonic_ns()
    ast_audit_file(__file__)
    print("[PASS] Strict whitelist AST zero-float & pure-stdlib self-audit: 0 violations.")
    t_g = time.monotonic_ns()
    geo = build_geometry()
    print(f"[PASS] Exact Q3 (22 orbits) & Q4 (402 orbits) geometry built in {fmt_ms(time.monotonic_ns() - t_g)}.")
    root = pathlib.Path(__file__).resolve().parents[1]
    for fname in [
        "cert_stat_3_3.json",
        "cert_stat_4_1.json",
        "cert_stat_4_3.json",
        "cert_stat_4_5.json",
        "cert_stat_4_6.json",
        "cert_stat_4_7.json",
    ]:
        verify_cert(geo, root.joinpath("certs", fname))
    print(f"\nALL SIX HYPERCUBE STATISTICS CERTIFICATES 100% VERIFIED IN ZERO-FLOAT EXACT ARITHMETIC ({fmt_ms(time.monotonic_ns() - t_all)} total)!")


if __name__ == "__main__":
    main()
