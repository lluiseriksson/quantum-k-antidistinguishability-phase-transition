# Exact Quantum $k$-Antidistinguishability ($k$-State Exclusion): Cauchy–Binet Hypersimplex Criterion, Full-Spark Grassmannian Collapse, and the $(n, k)$ Phase Transition

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20%7C%2030%20Theorems%20%7C%200%20sorry-brightgreen.svg)](lean/QuantumKAntidistinguishability.lean)
[![Exact-Q Verification](https://img.shields.io/badge/Exact--Q%20AST--Pure-C01--C16%20ALL%20PASS-success.svg)](verify_k_antidistinguishability.py)

Companion formalization and exact rational verification artifact establishing the spectral, combinatorial, and asymptotic phase-transition theory of **quantum $k$-antidistinguishability** ($k$-state conclusive exclusion, interpolating between classical antidistinguishability at $k = 1$ and perfect distinguishability at $k = n - 1$).

## Main Results

1. **Theorem 1 (Triple Exact Characterization & Cauchy–Binet Hypersimplex Spectral Theorem):**
   - Exact equivalence between $k$-antidistinguishability, Gram-support decomposition $G = \sum_{|S|=k} X_S$ ($X_S \succeq 0$ supported on $S^c \times S^c$), and the scale-free orthogonal-complement dual $\Pi_{W_S} Z \Pi_{W_S} \preceq 0$ ($\operatorname{Tr}(Z) > 0$, $\operatorname{rank}(Z_+) \le k$).
   - **Cauchy–Binet Hypersimplex Criterion:** For every $n > k \ge 1$ and arbitrary Hilbert-space dimension $d$, if the average ensemble state $\rho = \frac{1}{n}\sum_{i=1}^n |\psi_i\rangle\langle\psi_i|$ satisfies $\lambda_{\max}(\rho) \le \frac{1}{k+1}$ ($\iff \lambda_{\max}(G) \le \frac{n}{k+1}$), then $\{|\psi_i\rangle\}_{i=1}^n$ is **$k$-antidistinguishable** via the explicit exterior-power POVM $M_S(B) = \det(V_S^\dagger B V_S)\, B^{1/2}(I_d - \Pi_{B^{1/2} S})B^{1/2}$ (with $B \succ 0$ obtained from the strictly coercive hypersimplex potential $\Phi(y) = \ln e_{k+1}(e^y) - (k+1)\sum_j \mu_j y_j$, including the boundary $\lambda_{\max}(\rho) = \frac{1}{k+1}$).
   - Corollaries: every tight frame in $\mathbb{C}^d$ ($d \ge k+1$) is $k$-antidistinguishable; universal linear threshold $c_{\mathrm{opt}}(n, k) \ge \frac{n-k-1}{(k+1)(n-1)}$; and a 3-line fourth-moment proof of $\operatorname{Tr}(\rho^2) \le \frac{1}{2} \implies 1$-antidistinguishable.
2. **Theorem 2 (Exact Closed-Form Laws & Small-$(n, k)$ Equiangular Shattering):**
   - Exact all-$n$ threshold at $k = n - 2$: $c_{\mathrm{opt}}^{\mathbb{R}}(n, n-2) = c_{\mathrm{opt}}^{\mathbb{C}}(n, n-2) = \frac{1}{n-1}$ for all $n \ge 3$.
   - Exact all-$(n, k)$ real equiangular cone threshold $c_{\mathrm{eq}}(n, k) = \frac{n-k-1}{n-1}$ and orthogonal-addition monotonicity $c_{\mathrm{opt}}^{\mathbb{F}}(n, k) \le c_{\mathrm{opt}}^{\mathbb{F}}(n - k + r, r)$.
   - Exact Woodbury cross-polytope law ($a^2 = \frac{D}{D+k}$) and 3-line weighted circulant shatterings of the equiangular cone at $k = 2$: $c_{\mathrm{opt}}^{\mathbb{C}}(5, 2) \le \frac{1}{\sqrt{5}} < \frac{1}{2}$ ($\mathbb{Z}_5$) and $c_{\mathrm{opt}}^{\mathbb{C}}(6, 2) \le \frac{1}{2} < \frac{3}{5}$ ($\mathbb{Z}_6$).
3. **Theorem 3 (Full-Spark Grassmannian Collapse & Exact $\mathrm{Beta}(1, k-1)$ Tube Bound):**
   - Universal collapse $c_{\mathrm{opt}}^{\mathbb{F}}(n, k) \le \mu_{\mathrm{Grass}}^{\mathbb{F}}(n, k)$ and zero-Gamma $\mathrm{Beta}(1, k-1)$ projective tube bound $c_{\mathrm{opt}}(n, k) \le \sqrt{1 - n^{-1/(k-1)}} \le \sqrt{\frac{\ln n}{k-1}}$ for all $n > k \ge 2$.
   - Exact algebraic full-spark certificates: Icosahedron ETF$(6,3)$ over $\mathbb{Z}[\sqrt{5}]$ (`20/20` minors), Complex Paley ETF$(12,6)$ over $\mathbb{Z}[\sqrt{11}, i]$ (`924/924` minors, $c_{\mathrm{opt}}(12,6) \le \frac{1}{\sqrt{11}} < \frac{5}{11}$), Real Paley ETF$(14,7)$ over $\mathbb{Z}[\sqrt{13}]$ (`3,432/3,432` minors, $c_{\mathrm{opt}}^{\mathbb{R}}(14,7) \le \frac{1}{\sqrt{13}} < \frac{6}{13}$), Hesse SIC$(9,3)$ ($c_{\mathrm{opt}}(9,3) \le \frac{1}{2} < \frac{5}{8}$), and infinite asymptotic separation via MUBs/SIC-POVMs ($\frac{1}{\sqrt{k+1}} \to 0$ vs. $1 - \frac{1}{k} \to 1$).
4. **Theorem 4 (Complete $(n, k)$ Phase Diagram & Critical Collapse Along $k - 1 = \gamma \ln n$):**
   - Maps all three regimes: subcritical ($k$ fixed: $\frac{1}{k+1} \le c_{\mathrm{opt}}(n,k) \le 1 - \frac{0.206833}{\ln n}(1-o(1))$), critical ($k - 1 = \gamma\ln n + O(1)$: $c_{\mathrm{opt}}(n,k) \le \sqrt{1 - e^{-1/\gamma}} < 1$), and supercritical ($k \gg \ln n$: $c_{\mathrm{opt}}(n,k) \le \sqrt{\frac{\ln n}{k-1}} \to 0$).

## Verification & Reproducibility

- **Lean 4.36.0 (`lean/QuantumKAntidistinguishability.lean`):** 30 constructive zero-import theorems (`0 sorry`, `0 Classical.choice`, `-DwarningAsError=true`).
- **AST-Pure Exact-$\mathbb{Q}$ (`verify_k_antidistinguishability.py`, `C01–C16`) + `pytest` (`tests/test_adversarial.py`, `78` checks):** Zero floating-point arithmetic, pure-$\mathbb{Z}$ Newton-identity full-spark certification of Paley ETF$(14,7)$ (`3,432` minors) and Complex Paley ETF$(12,6)$ (`924` minors), exact $\mathrm{LDL}^\top$ witnesses, and exact Cauchy–Binet hypersimplex identities.

## License

MIT License — see [LICENSE](LICENSE).
