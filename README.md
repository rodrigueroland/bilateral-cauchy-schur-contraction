# Exact $q$-adic Cauchy–Schur Smith Normal Forms, Bilateral Finite Witnesses, and Node-Separated Elliptic Circuits for Boolean Tensor Contraction

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25330589.svg)](https://doi.org/10.5281/zenodo.25330589)
[![Verify Lean 4 & Python](https://github.com/rodrigueroland/bilateral-cauchy-schur-contraction/actions/workflows/verify.yml/badge.svg)](https://github.com/rodrigueroland/bilateral-cauchy-schur-contraction/actions/workflows/verify.yml)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0007--1319--7083-A6CE39?logo=orcid&logoColor=white)](https://orcid.org/0009-0007-1319-7083)
[![License: MIT / CC BY 4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC%20BY%204.0-blue.svg)](LICENSE)

**Author:** Rodrigue Roland (ORCID: `0009-0007-1319-7083`)  
**Date:** December 17, 2026  
**Companion to:**
- Paper 1: *Cauchy–Hermite Boolean tensor contraction: precision loss, dense factor bases and residual costs*, Zenodo DOI `10.5281/zenodo.24614957` (Nov 2026)
- Paper 2: *Subexponential Deterministic Evaluation of General Polynomial Exponential Sums via Linear-Wire Boolean Tensor Contraction*, Zenodo DOI `10.5281/zenodo.25324718` (Dec 2026)
- Bulgaru: *Hermite Tapers and Cauchy–Schur Smith Forms for Boolean Tensor Contraction*, Hexagon Math `2612.01335v1` / `v2` / `v3` & Zenodo verification archive `10.5281/zenodo.24977838` (Dec 2026)

## Scope & Contributions

1. **Exact $q$-adic Integral Cauchy–Schur LDU & Coset-Pair Objective (Section 2):** Alongside Bulgaru's Proposition 3.2 (present in v2/v3 for merged targets in a balanced full-digit model) and binary Theorem 4.1, we give an explicit integral LDU proof for a single non-canceling coset-pair block for every prime $q \ge 2$ and every shift $0 \le i < a$ over a DVR extension $\mathcal{O}'/\mathbb{Z}_q$ of ramification index $e \ge 1$ ($C \neq 0$, $v_q(C) \ge i$), handling all remainders $0 \le r < q^i$ via ultrametric cancellation and $q$-adic Kummer integrality of $\binom{b_x}{b_m}$. We prove $J_{\mathrm{CS}}^{\mathrm{pair}}(q,r)/J_{\mathrm{CS}}^{\mathrm{pair}}(2,r) > 10/3$ for the separately defined algebraic objective $J_{\mathrm{CS}}^{\mathrm{pair}}$ at all $q \ge 3, r \ge 3$ (without claiming a stronger bound on Bulgaru's objective), and include a $3\times 6$ counterexample ruling out a direct global-index extrapolation.
2. **Universal-$b$ Mode Bound & Conditional One-Step Witnesses (Section 3, metric M1):** Attributing the physical-block range ($c_0 \ge 12$, $b < 2^{c_0-2}$) to Bulgaru's Lemma 4.2, we give a pure Lean 4 proof for all $b \ge 0$ at $c_0 \ge 14$, and evaluate a rational upper estimate of the bilateral one-step bit-bound model across the degree regimes of Papers 1 & 2: sufficient witnesses $w = 425$ ($\Delta_L \le 3$), $450$ (1D Birch/Weyl), $661$ ($M^{2/3}$), $881$ ($M^{3/4}$), $2\,202$ ($M^{9/10}$), and $425$ (regular residual).
3. **Six-Instance Circuit Comparison (`NodeSepBalancedNTTS3BTN`, Section 4):** On six tested nonsingular benchmark instances ($m \in \{4,5\}$, $b \in \{256,\dots,8192\}$, with smaller limb widths also tested on three rows), node-local cluster separation and $R_1 \ge R_2$ aspect balancing yield lower combinatorial $\Delta_{\max}$ ($4.18\times$–$7.41\times$, `13,440 -> 2,400` at `(4,256)`) and lower rounded asymptotic model scores $E$ (`-14.9%` to `-24.6%`, `674,387 -> 508,499`), passing 4/4 planned positive fixtures and rejecting 10/10 planned adversarial tamperings.
4. **Model-Matched Deterministic DLP Envelopes & Diagnostics (Section 5):** Reports the same-family bilateral DLP leading-envelope proxy ($\log_2\log_2 b = 6\,197.08$ at $C_{\mathrm{EC}}=25\,000$, same-family ratio $3.97\times$ vs. Paper 1; $6\,190.07$ at $C_{\mathrm{mult}}=2\,200$, $3.97\times$), greedy $r=11$ diagnostic (`26,863.66`), and `secp256k1` score-to-target ratio (`3,972.65×`).

## Reproducibility

### 1. Python Verification
```bash
python scripts/verify_pass13_bilateral_cauchy_schur.py \
  --output data/bilateral_cauchy_schur_witnesses.json \
  --tex-output paper/bilateral_cauchy_schur_numbers.tex
```

### 2. Pure Lean 4.36.0 Verification (40 declarations: 36 universal $\mathbb{N}$-arithmetic + 4 regression checks; 0 Mathlib, 0 `sorry`, 0 custom axioms)
```bash
cd lean_cs
lake build
./.lake/build/bin/verify_axioms
lake env leanchecker BilateralCS
```

## Repository Layout

- `paper/bilateral_cauchy_schur_optimality.pdf` — Compiled 11-page manuscript (SHA-256 `088826242edca6fea4e7530a18e5a871f6e71ee3cc432b8f664175f534ebf7a2`)
- `paper/bilateral_cauchy_schur_optimality.tex`, `paper/bilateral_cauchy_schur_numbers.tex`, `paper/references_cs.bib` — Complete LaTeX sources
- `scripts/verify_pass13_bilateral_cauchy_schur.py` — Verification & benchmark suite (Python 3.11+ stdlib + `mpmath`)
- `data/bilateral_cauchy_schur_witnesses.json` — Machine-readable exact rational witnesses, 6-instance circuit metrics, and DLP evaluations
- `lean_cs/` — Pure Lean 4.36.0 formalization (`40` declarations: `36` universal + `4` regression checks; `0` Mathlib, `0` `sorry`, `0` custom axioms)
- `.github/workflows/verify.yml` — Continuous integration running the full Python verification, `lake build`, `verify_axioms`, and `leanchecker BilateralCS`
