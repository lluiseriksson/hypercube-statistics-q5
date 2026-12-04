# Six-Crown Certified Full-$Q_5$ Flag-Algebra Bounds & Hamming-Code Blowup Lower Bounds for All Six Remaining Open $d \in \{3, 4\}$ Hypercube Statistics Constants

[![Verify Six-Crown Hypercube Statistics Certificates and Lean 4 Proofs](https://github.com/lluiseriksson/hypercube-statistics-q5/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/hypercube-statistics-q5/actions/workflows/verify.yml)

Public MIT repository of compact exact integer Gram flag-algebra certificates, two strict-import-whitelisted **100% independently implemented** zero-float pure-stdlib Python verifiers, and a **46-theorem Lean 4.31.0 formalization** (`0 sorry`, `0 admit`, `0 native_decide`, standard axioms only) establishing new certified full-$Q_5$ upper bounds—together with explicit finite-$n$ bounds valid for all $n \ge 5$ and new Hamming-code blowup lower bounds—for **all six remaining open $d \in \{3, 4\}$ hypercube statistics constants** $\lambda(d, s)$ of Alon–Axenovich–Goldwasser (`arXiv:2410.20498`) and Bodnár–Pikhurko (`arXiv:2503.03408v3`, Table 1).

Combined with our companion preprint [ARR-2026-3GVWFBGJHR8XS93W](https://airr.science/papers/ARR-2026-3GVWFBGJHR8XS93W/) (`lambda(2,1) <= 8,463,581/12,500,000` and `lambda(3,1) <= 29,233,361/50,000,000`), this completes a certified full-$Q_5$ sweep across **all eight open $d \le 4$ hypercube statistics constants**.

## Summary of Certified Results

| Target $(d, s)$ | Lower Bound | Prior $Q_4$ Bound (BP25 Table 1) | **New Certified Full-$Q_5$ Upper Bound** | Gap Closed | Sharp $n_0$ | Certificate |
|---|---|---|---|---|---|---|
| **$(3, 3)$** | $2/3$ ($\mathbb{Z}_3$ layer) | $0.6842325$ | **$\frac{8{,}422{,}139}{12{,}500{,}000} = 0.67377112 < \frac{27}{40}$** | **59.56%** | $2{,}518$ | `certs/cert_stat_3_3.json` (`40.7 KiB`) |
| **$(4, 1)$** | $2/5$ ($\mathbb{Z}_5$ layer) | $0.6025329$ | **$\frac{29{,}977{,}303}{50{,}000{,}000} = 0.59954606 < \frac{3}{5}$** | **1.47%** | $3{,}013$ | `certs/cert_stat_4_1.json` (`23.1 KiB`) |
| **$(4, 3)$** | **$\frac{448}{1125} \approx 0.39822$** (NEW: $(15,11)$-Hamming) | $0.6812635$ | **$\frac{63{,}133{,}623}{100{,}000{,}000} = 0.63133623 < \frac{16}{25}$** | **17.64%** (`+0.04993`) | $285$ | `certs/cert_stat_4_3.json` (`57.8 KiB`) |
| **$(4, 5)$** | $2/3$ ($\mathbb{Z}_3$ layer) | $0.7096421$ | **$\frac{6{,}893{,}013}{10{,}000{,}000} = 0.68930130 < \frac{69}{100}$** | **47.33%** | $1{,}140$ | `certs/cert_stat_4_5.json` (`55.0 KiB`) |
| **$(4, 6)$** | **$\frac{264}{343} \approx 0.76968$** (NEW: $(7,4)$-Hamming 3-coset) | $0.8540599$ | **$\frac{85{,}089{,}103}{100{,}000{,}000} = 0.85089103 < \frac{851}{1000}$** | **3.76%** | $12{,}983$ | `certs/cert_stat_4_6.json` (`33.7 KiB`) |
| **$(4, 7)$** | $2/5$ ($\mathbb{Z}_5$ layer) | $0.7270395$ | **$\frac{17{,}811{,}523}{25{,}000{,}000} = 0.71246092 < \frac{143}{200}$** | **4.46%** (`+0.01458`) | $1{,}728$ | `certs/cert_stat_4_7.json` (`36.0 KiB`) |

## Independent Verification (zero floats, strict stdlib whitelist, 100% independent cross-checker + Lean 4.31.0)

```bash
python3 verify/verify_zero_float.py
python3 verify/verify_cross_and_invariance.py
```

And Lean 4.31.0 formalization (`46` theorems, `0 sorry`, `0 admit`, `0 native_decide`, standard axioms only):

```bash
lake exe cache get
lake build HypercubeStatisticsQ5
lake env lean CheckAxioms.lean
```

## License

MIT License (code and certificates). Manuscript licensed under CC-BY-4.0.
