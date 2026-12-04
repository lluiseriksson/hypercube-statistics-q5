"""
Fully Independent Zero-Float Cross-Checker, Lower-Bound Verifier, Burnside Auditor,
Exact Q_6 Flag-Algebra Identity Checker, and Aut(Q_5) / Case-2 Invariance Auditor.

IMPORTANT: Does NOT import verify_zero_float.py! Implements all Q_2/Q_3/Q_4/Q_5/Q_6
combinatorial geometry, Burnside orbit counting, Gram reconstruction, and exact
averaging completely independently in pure Python stdlib (zero floats, zero '/'
true-division, strict import whitelist AST-audited across BOTH verifier scripts).
"""
import ast
import itertools
import json
import pathlib
import random
import time
from fractions import Fraction

ALLOWED_IMPORTS = frozenset({"ast", "fractions", "hashlib", "itertools", "json", "pathlib", "random", "sys", "time"})


def ast_audit_script(path):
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
            violations.append(f"True-division '/' in {path}")
        elif isinstance(node, ast.Name) and node.id in {"float", "eval", "exec", "compile"}:
            violations.append(f"Disallowed builtin '{node.id}' at line {node.lineno}")
        elif isinstance(node, ast.Attribute) and node.attr == "time":
            violations.append(f"Disallowed '.time' at line {node.lineno}")
    assert not violations, f"AST audit failed on {path}: {violations}"


def fmt_dec(fr, digits=8):
    neg = fr < 0
    a = -fr if neg else fr
    scale = 10 ** digits
    scaled = (a.numerator * scale) // a.denominator
    whole = scaled // scale
    frac = scaled % scale
    return f"{'-' if neg else ''}{whole}.{frac:0{digits}d}"


def fmt_ms(ns):
    ms = ns // 1000000
    return f"{ms // 1000}.{ms % 1000:03d}s"


def perm_cycles(mp):
    vis = [False] * len(mp)
    cyc = 0
    for i in range(len(mp)):
        if not vis[i]:
            cyc += 1
            cur = i
            while not vis[cur]:
                vis[cur] = True
                cur = mp[cur]
    return cyc


def check_burnside():
    expected = {2: (8, 48, 6), 3: (48, 1056, 22), 4: (384, 154368, 402)}
    for d, (exp_g, exp_sum, exp_orb) in expected.items():
        n = 1 << d
        tot = 0
        cnt_g = 0
        for m in range(n):
            for p in itertools.permutations(range(d)):
                mp = [sum((1 << i) for i in range(d) if (v >> p[i]) & 1) ^ m for v in range(n)]
                tot += 1 << perm_cycles(mp)
                cnt_g += 1
        assert cnt_g == exp_g and tot == exp_sum and tot == exp_orb * exp_g
        print(f"[PASS] Burnside Q_{d}: sum_g |Fix(g)| = {tot}, |Aut(Q_{d})| = {cnt_g}, orbits = {exp_orb}")


def check_lower_bound_constructions():
    # 1. Exact (7,4)-Hamming-code 3-coset blowup for (4, 6): 264/343!
    T3 = {0, 1, 2}
    hits6 = 0
    tot = 0
    for c1 in range(1, 8):
        for c2 in range(1, 8):
            for c3 in range(1, 8):
                for c4 in range(1, 8):
                    for x0 in range(8):
                        cnt = 0
                        for m in range(16):
                            x = x0 ^ (c1 if m & 1 else 0) ^ (c2 if m & 2 else 0) ^ (c3 if m & 4 else 0) ^ (c4 if m & 8 else 0)
                            if x in T3:
                                cnt += 1
                        if cnt == 6:
                            hits6 += 1
                        tot += 1
    lb46 = Fraction(hits6, tot)
    assert lb46 == Fraction(264, 343), f"Expected 264/343, got {lb46}"
    assert lb46 > Fraction(315, 512)

    # 2. Exact (15,11)-Hamming-code rank-4 blowup for odd s in {1,3,5,7}: 448/1125!
    rk4 = 0
    tot15 = 15 ** 4
    for v1 in range(1, 16):
        for v2 in range(1, 16):
            if v2 == v1:
                continue
            s12 = {0, v1, v2, v1 ^ v2}
            for v3 in range(1, 16):
                if v3 in s12:
                    continue
                s123 = s12 | {u ^ v3 for u in s12}
                rk4 += 16 - len(s123)
    lb_odd = Fraction(rk4, tot15)
    assert lb_odd == Fraction(448, 1125), f"Expected 448/1125, got {lb_odd}"
    assert lb_odd > Fraction(315, 1024) and lb_odd > Fraction(7, 18)

    # 3. Exact Z_3 layer construction for (3,3) and (4,5): 2/3, and Z_5 layer for (4,1) and (4,7): 2/5!
    comb3 = [1, 3, 3, 1]
    comb4 = [1, 4, 6, 4, 1]
    assert Fraction(sum(1 for w0 in range(3) if sum(comb3[j] for j in range(4) if (w0 + j) % 3 == 0) == 3), 3) == Fraction(2, 3)
    assert Fraction(sum(1 for w0 in range(3) if sum(comb4[j] for j in range(5) if (w0 + j) % 3 == 0) == 5), 3) == Fraction(2, 3)
    assert Fraction(sum(1 for w0 in range(5) if sum(comb4[j] for j in range(5) if (w0 + j) % 5 == 0) == 1), 5) == Fraction(2, 5)
    assert Fraction(sum(1 for w0 in range(5) if sum(comb4[j] for j in range(5) if (w0 + j) % 5 in {0, 2}) == 7), 5) == Fraction(2, 5)
    print("[PASS] Lower-bound constructions verified exactly: (4,6) >= 264/343, odd-(4,s) >= 448/1125, (3,3)&(4,5) >= 2/3, (4,1)&(4,7) >= 2/5.")


def indep_cube_autos(d):
    n = 1 << d
    out = []
    for p in itertools.permutations(range(d)):
        for m in range(n):
            out.append(tuple(sum((1 << i) for i in range(d) if (v >> p[i]) & 1) ^ m for v in range(n)))
    return out


def indep_subcubes(d, k):
    out = []
    for cs in itertools.combinations(range(d), k):
        fixed = [c for c in range(d) if c not in cs]
        for fmask in range(1 << (d - k)):
            base = 0
            for idx, c in enumerate(fixed):
                if (fmask >> idx) & 1:
                    base |= 1 << c
            out.append(tuple(base | sum((1 << cs[j]) for j in range(k) if (b >> j) & 1) for b in range(1 << k)))
    return out


def indep_build_maps():
    a3 = indep_cube_autos(3)
    a4 = indep_cube_autos(4)
    q3_reps, q3_map = [], [None] * 256
    for c in range(256):
        if q3_map[c] is not None:
            continue
        tid = len(q3_reps)
        q3_reps.append(c)
        for mp in a3:
            nc = sum((1 << mp[v]) for v in range(8) if (c >> v) & 1)
            if q3_map[nc] is None:
                inv = [0] * 8
                for v in range(8):
                    inv[mp[v]] = v
                q3_map[nc] = (tid, tuple(inv))
    q3_stabs = [
        [mp for mp in a3 if sum((1 << mp[v]) for v in range(8) if (rep >> v) & 1) == rep]
        for rep in q3_reps
    ]
    q4_canon = [-1] * 65536
    q4_reps = []
    for c in range(65536):
        if q4_canon[c] != -1:
            continue
        cid = len(q4_reps)
        q4_reps.append(c)
        for mp in a4:
            nc = 0
            x = c
            while x:
                lsb = x & -x
                nc |= 1 << mp[lsb.bit_length() - 1]
                x ^= lsb
            q4_canon[nc] = cid
    return q3_reps, q3_map, q3_stabs, q4_canon, q4_reps


def load_cert_evaluator(cert_path, q3_reps, q3_map, q3_stabs, q4_canon, q4_reps):
    cert = json.loads(pathlib.Path(cert_path).read_text(encoding="utf-8"))
    d_tgt = cert["d"]
    s_tgt = cert["s"]
    D_g = cert["D_g"]
    D_u = cert["D_u"]
    bound = Fraction(cert["bound"][0], cert["bound"][1])
    S_flag = cert["S_flag"]
    S_enum = cert["S_enum"]
    sf_set = set(S_flag)
    se_set = set(S_enum)
    sf_pos = {cid: idx for idx, cid in enumerate(S_flag)}
    uF = [Fraction(u, D_u) for u in cert["uF_int"]]

    # Reconstruct exact Q4 matrices Q4[(s,m,t)] as Fraction 2D lists
    Q4 = {}
    for spec, R4 in zip(cert["q4_specs"], cert["R4"]):
        s, m, t = spec
        nf = 1 << ((1 << m) - (1 << s))
        M = [[Fraction(0)] * nf for _ in range(nf)]
        for row in R4:
            for i in range(nf):
                if row[i] == 0:
                    continue
                for j in range(nf):
                    M[i][j] += Fraction(row[i] * row[j], D_g)
        Q4[(s, m, t)] = M

    # Reconstruct exact stabilizer-averaged Q3bar[tid] as 256x256 sparse dict (wA, wB) -> Fraction
    Q3bar_full = {}
    for tid, R3 in zip(cert["q3_tids"], cert["R3"]):
        rep = q3_reps[tid]
        wt = [w for w in range(256) if q4_canon[rep | (w << 8)] in sf_set]
        w2i = {w: i for i, w in enumerate(wt)}
        nf = len(wt)
        G = [[0] * nf for _ in range(nf)]
        for row in R3:
            for i in range(nf):
                for j in range(nf):
                    G[i][j] += row[i] * row[j]
        perms = []
        for mp in q3_stabs[tid]:
            p = [w2i[sum((1 << mp[v]) for v in range(8) if (w >> v) & 1)] for w in wt]
            perms.append(p)
        ns = len(perms)
        mp_dict = {}
        for i, wa in enumerate(wt):
            for j, wb in enumerate(wt):
                val = Fraction(sum(G[p[i]][p[j]] for p in perms), ns * D_g)
                if val:
                    mp_dict[(wa, wb)] = val
        Q3bar_full[tid] = mp_dict

    # Precompute B4[cid] independently directly from Q4
    q3s_in_q4 = indep_subcubes(4, 3)
    B4 = []
    # Build ordered frames in Q_4
    frames_q4 = {}
    for s, m in [(0, 2), (1, 2), (2, 3)]:
        ns, nm = 1 << s, 1 << m
        flist = []
        for v0 in range(16):
            for sc in itertools.permutations(range(4), s):
                rem = [c for c in range(4) if c not in sc]
                for Ac in itertools.permutations(rem, m - s):
                    rem2 = [c for c in rem if c not in Ac]
                    for Bc in itertools.permutations(rem2, m - s):
                        vs = tuple(v0 ^ sum((1 << sc[j]) for j in range(s) if (b >> j) & 1) for b in range(ns))
                        cA = list(sc) + list(Ac)
                        cB = list(sc) + list(Bc)
                        vA = tuple(v0 ^ sum((1 << cA[j]) for j in range(m) if (b >> j) & 1) for b in range(ns, nm))
                        vB = tuple(v0 ^ sum((1 << cB[j]) for j in range(m) if (b >> j) & 1) for b in range(ns, nm))
                        flist.append((vs, vA, vB))
        frames_q4[(s, m)] = flist

    # Actually fast per-cid evaluation using Q4 reps
    for hid, Hc in enumerate(q4_reps):
        if d_tgt == 3:
            val = Fraction(sum(1 for sc in q3s_in_q4 if sum((Hc >> v) & 1 for v in sc) == s_tgt), 8)
        else:
            val = Fraction(1 if Hc.bit_count() == s_tgt else 0, 1)
        for (s, m), flist in frames_q4.items():
            for vs, vA, vB in flist:
                t = sum((1 << j) for j, v in enumerate(vs) if (Hc >> v) & 1)
                M = Q4.get((s, m, t))
                if M is None:
                    continue
                fa = sum((1 << j) for j, v in enumerate(vA) if (Hc >> v) & 1)
                fb = sum((1 << j) for j, v in enumerate(vB) if (Hc >> v) & 1)
                val += M[fa][fb] * Fraction(1, 384)
        B4.append(val)

    q5_facets = indep_subcubes(5, 4)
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

    def eval_psi_q5(mask32):
        f_acc = Fraction(0)
        for vs in q5_facets:
            fm = sum((1 << j) for j, v in enumerate(vs) if (mask32 >> v) & 1)
            f_acc += B4[q4_canon[fm]]
        q_acc = Fraction(0)
        for vsC, vsA, vsB in q5_q3s:
            mC = sum((1 << j) for j, v in enumerate(vsC) if (mask32 >> v) & 1)
            tid, inv = q3_map[mC]
            mp_dict = Q3bar_full.get(tid)
            if mp_dict is None:
                continue
            mA = sum((1 << j) for j, v in enumerate(vsA) if (mask32 >> v) & 1)
            mB = sum((1 << j) for j, v in enumerate(vsB) if (mask32 >> v) & 1)
            wa = sum((1 << inv[v]) for v in range(8) if (mA >> v) & 1)
            wb = sum((1 << inv[v]) for v in range(8) if (mB >> v) & 1)
            q_acc += mp_dict.get((wa, wb), Fraction(0))
        return f_acc * Fraction(1, 10) + q_acc * Fraction(1, 40)

    return cert, d_tgt, s_tgt, bound, S_flag, sf_set, se_set, sf_pos, uF, Q4, Q3bar_full, B4, q5_facets, eval_psi_q5


def check_target(cert_path, q3_reps, q3_map, q3_stabs, q4_canon, q4_reps, rng):
    t0 = time.monotonic_ns()
    cert, d_tgt, s_tgt, bound, S_flag, sf_set, se_set, sf_pos, uF, Q4, Q3bar_full, B4, q5_facets, eval_psi_q5 = (
        load_cert_evaluator(cert_path, q3_reps, q3_map, q3_stabs, q4_canon, q4_reps)
    )
    fk = cert["finite_n_K"]
    K02 = Fraction(fk["K02"][0], fk["K02"][1])
    K12 = Fraction(fk["K12"][0], fk["K12"][1])
    K23 = Fraction(fk["K23"][0], fk["K23"][1])
    K34 = Fraction(fk["K34"][0], fk["K34"][1])

    # 1. Exact Q_6 flag-algebra averaging identity + all 4 finite-n diagonal bounds!
    # Pick a nontrivial 64-vertex subset S6 (Hamming weight mod 3 == 0 plus a twist)
    S6 = set()
    for v in range(64):
        if (v.bit_count() + ((v >> 3) & 1)) % 3 == 0:
            S6.add(v)
    mask64 = sum(1 << v for v in S6)
    q5s_in_q6 = indep_subcubes(6, 5)
    assert len(q5s_in_q6) == 12
    lhs = sum(
        eval_psi_q5(sum((1 << j) for j, v in enumerate(sc) if (mask64 >> v) & 1))
        for sc in q5s_in_q6
    ) * Fraction(1, len(q5s_in_q6))

    # Direct target density on Q_6
    qds_in_q6 = indep_subcubes(6, d_tgt)
    dens6 = Fraction(sum(1 for sc in qds_in_q6 if sum((mask64 >> v) & 1 for v in sc) == s_tgt), len(qds_in_q6))

    # Direct family expectations E_{0,2}, E_{1,2}, E_{2,3}, E_{3,4} on Q_6!
    fam_E = {}
    for s, m in [(0, 2), (1, 2), (2, 3)]:
        ns, nm = 1 << s, 1 << m
        # Denominator on Q_6: 2^6 * P(6, 2m - s)
        k_len = 2 * m - s
        p6k = 1
        for i in range(k_len):
            p6k *= (6 - i)
        den6 = 64 * p6k
        acc = Fraction(0)
        for v0 in range(64):
            for sc in itertools.permutations(range(6), s):
                vs = tuple(v0 ^ sum((1 << sc[j]) for j in range(s) if (b >> j) & 1) for b in range(ns))
                t = sum((1 << j) for j, v in enumerate(vs) if (mask64 >> v) & 1)
                M = Q4.get((s, m, t))
                if M is None:
                    continue
                rem = [c for c in range(6) if c not in sc]
                for Ac in itertools.permutations(rem, m - s):
                    cA = list(sc) + list(Ac)
                    fa = sum((1 << (j - ns)) for j in range(ns, nm) if (mask64 >> (v0 ^ sum((1 << cA[u]) for u in range(m) if (j >> u) & 1))) & 1)
                    rem2 = [c for c in rem if c not in Ac]
                    for Bc in itertools.permutations(rem2, m - s):
                        cB = list(sc) + list(Bc)
                        fb = sum((1 << (j - ns)) for j in range(ns, nm) if (mask64 >> (v0 ^ sum((1 << cB[u]) for u in range(m) if (j >> u) & 1))) & 1)
                        acc += M[fa][fb]
        fam_E[(s, m)] = acc * Fraction(1, den6)

    # Family (3, 4) on Q_6: 160 Q_3's, each has 3*(3-1)=6 ordered disjoint pairs (A,B) -> 160*6 = 960
    acc34 = Fraction(0)
    q3_cnt6 = 0
    for cs in itertools.combinations(range(6), 3):
        rem = [c for c in range(6) if c not in cs]
        for fbits in range(8):
            base = sum((1 << rem[i]) for i in range(3) if (fbits >> i) & 1)
            vsC = tuple(base | sum((1 << cs[j]) for j in range(3) if (b >> j) & 1) for b in range(8))
            mC = sum((1 << j) for j, v in enumerate(vsC) if (mask64 >> v) & 1)
            tid, inv = q3_map[mC]
            mp_dict = Q3bar_full.get(tid)
            q3_cnt6 += 1
            if mp_dict is None:
                continue
            wings = []
            for c_ext in rem:
                vsW = tuple((v ^ (1 << c_ext)) for v in vsC)
                mW = sum((1 << j) for j, v in enumerate(vsW) if (mask64 >> v) & 1)
                wings.append(sum((1 << inv[v]) for v in range(8) if (mW >> v) & 1))
            for i in range(3):
                for j in range(3):
                    if i != j:
                        acc34 += mp_dict.get((wings[i], wings[j]), Fraction(0))
    assert q3_cnt6 == 160
    fam_E[(3, 4)] = acc34 * Fraction(1, 160 * 6)

    rhs = dens6 + fam_E[(0, 2)] + fam_E[(1, 2)] + fam_E[(2, 3)] + fam_E[(3, 4)]
    assert lhs == rhs, f"Q6 exact identity mismatch on ({d_tgt},{s_tgt}): {lhs} != {rhs}"

    # Verify all four finite-n lower bounds on Q_6 (n = 6)!
    assert fam_E[(0, 2)] >= -Fraction(4 * 6 - 6, (6 - 2) * (6 - 3)) * K02
    assert fam_E[(1, 2)] >= -Fraction(1, 6 - 2) * K12
    assert fam_E[(2, 3)] >= -Fraction(1, 6 - 3) * K23
    assert fam_E[(3, 4)] >= -Fraction(1, 6 - 4) * K34

    # 2. 20/20 Aut(Q_5) invariance checks!
    for _ in range(20):
        m32 = rng.randrange(1 << 32)
        p = list(range(5))
        rng.shuffle(p)
        xor_m = rng.randrange(32)
        m32_g = 0
        for v in range(32):
            if (m32 >> v) & 1:
                nv = sum((1 << i) for i in range(5) if (v >> p[i]) & 1) ^ xor_m
                m32_g |= 1 << nv
        assert eval_psi_q5(m32) == eval_psi_q5(m32_g), f"Aut(Q5) invariance failed on ({d_tgt},{s_tgt})!"

    # 3. 200/200 random Case-2 configurations verified directly against intermediate Case-2 bound!
    c2_checked = 0
    attempts = 0
    while c2_checked < 200 and attempts < 50000:
        attempts += 1
        m32 = rng.randrange(1 << 32)
        # Check if Case-2: every opposite pair of Q_4 facets has at least one facet in Out
        is_c2 = True
        mf = 0
        f_terms = Fraction(0)
        for coord in range(5):
            vs0 = [v for v in range(32) if ((v >> coord) & 1) == 0]
            vs1 = [v for v in range(32) if ((v >> coord) & 1) == 1]
            c0 = q4_canon[sum((1 << j) for j, v in enumerate(vs0) if (m32 >> v) & 1)]
            c1 = q4_canon[sum((1 << j) for j, v in enumerate(vs1) if (m32 >> v) & 1)]
            if c0 in se_set and c1 in se_set:
                is_c2 = False
                break
        if not is_c2:
            continue
        # Compute intermediate Case-2 bound: (1/10) sum_F B4(F) + (1/10) sum_{F in S_flag} ((mf-1)/8) uF(F)
        cids_10 = []
        for vs in q5_facets:
            cids_10.append(q4_canon[sum((1 << j) for j, v in enumerate(vs) if (m32 >> v) & 1)])
        sf_cids = [c for c in cids_10 if c in sf_set]
        mf = len(sf_cids)
        assert mf <= 5
        inter = sum(B4[c] for c in cids_10) * Fraction(1, 10)
        if mf >= 1:
            inter += sum(uF[sf_pos[c]] for c in sf_cids) * Fraction(mf - 1, 80)
        psi = eval_psi_q5(m32)
        assert psi <= inter and psi <= bound, f"Case-2 check failed: psi={psi}, inter={inter}, bound={bound}"
        c2_checked += 1
    assert c2_checked == 200
    print(
        f"[PASS] ({d_tgt},{s_tgt}): exact Q_6 identity ({fmt_dec(lhs)}), all 4 finite-n bounds, "
        f"20/20 Aut(Q_5) invariance, & 200/200 Case-2 intermediate bounds ({fmt_ms(time.monotonic_ns() - t0)})!"
    )


def main():
    t_all = time.monotonic_ns()
    root = pathlib.Path(__file__).resolve().parents[1]
    ast_audit_script(root.joinpath("verify", "verify_zero_float.py"))
    ast_audit_script(__file__)
    print("[PASS] Strict whitelist AST zero-float audit: 0 violations across BOTH verifier scripts.")
    check_burnside()
    check_lower_bound_constructions()
    q3_reps, q3_map, q3_stabs, q4_canon, q4_reps = indep_build_maps()
    rng = random.Random(20261204)
    for fname in [
        "cert_stat_3_3.json",
        "cert_stat_4_1.json",
        "cert_stat_4_3.json",
        "cert_stat_4_5.json",
        "cert_stat_4_6.json",
        "cert_stat_4_7.json",
    ]:
        check_target(root.joinpath("certs", fname), q3_reps, q3_map, q3_stabs, q4_canon, q4_reps, rng)
    print(f"\nALL INDEPENDENT CROSS-CHECKS, LOWER BOUNDS & INVARIANCE AUDITS PASSED ({fmt_ms(time.monotonic_ns() - t_all)} total)!")


if __name__ == "__main__":
    main()
