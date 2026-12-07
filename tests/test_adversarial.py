#!/usr/bin/env python3
"""
Adversarial & Regression Pytest Suite for Cycle #8:
  Exact Quantum k-Antidistinguishability (k-State Exclusion):
  Cauchy-Binet Hypersimplex Criterion, Exact c_opt(n, n-2) = 1/(n-1),
  Full-Spark Grassmannian Collapse, and the Complete (n, k) Phase Transition.
"""

from fractions import Fraction
import math
import os
import sys
import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import verify_k_antidistinguishability as vk


class TestExactChecksC01ToC16:
    """Direct regression execution of every exact-Q check C01..C16."""

    def test_c01_equiangular_exact_law(self):
        ok, _ = vk.verify_c01_equiangular_exact_law()
        assert ok

    def test_c02_cauchy_binet_hypersimplex_exact(self):
        ok, _ = vk.verify_c02_cauchy_binet_hypersimplex_exact()
        assert ok

    def test_c03_three_line_purity_proof_k1(self):
        ok, _ = vk.verify_c03_three_line_purity_proof_k1()
        assert ok

    def test_c04_exact_k_equals_n_minus_2(self):
        ok, _ = vk.verify_c04_exact_k_equals_n_minus_2_theorem()
        assert ok

    def test_c05_orthogonal_addition_monotonicity(self):
        ok, _ = vk.verify_c05_orthogonal_addition_monotonicity()
        assert ok

    def test_c06_woodbury_cross_polytope_ldlt(self):
        ok, _ = vk.verify_c06_woodbury_cross_polytope_exact_ldlt()
        assert ok

    def test_c07_icosahedron_etf6_3_z_sqrt5(self):
        ok, info = vk.verify_c07_icosahedron_etf6_3_exact_z_sqrt5()
        assert ok
        assert info["full_spark_3x3_minors_nonzero"] == 20

    def test_c08_complex_paley_etf12_6_z_sqrt11_i(self):
        ok, info = vk.verify_c08_complex_paley_etf12_6_exact_z_sqrt11_i()
        assert ok
        assert info["full_spark_6x6_minors_nonzero"] == 924

    def test_c09_real_paley_etf14_7_z_sqrt13(self):
        ok, info = vk.verify_c09_real_paley_etf14_7_exact_z_sqrt13()
        assert ok
        assert info["full_spark_7x7_minors_nonzero"] == 3432

    def test_c10_hesse_sic_and_infinite_sep(self):
        ok, _ = vk.verify_c10_hesse_sic_and_infinite_separation()
        assert ok

    def test_c11_circulant_shattering_5_2_and_6_2(self):
        ok, _ = vk.verify_c11_exact_circulant_shattering_5_2_and_6_2()
        assert ok

    def test_c12_beta_tube_law_and_critical_curve(self):
        ok, _ = vk.verify_c12_beta_tube_law_and_critical_transition()
        assert ok

    def test_c13_universal_linear_lower_bound(self):
        ok, _ = vk.verify_c13_universal_linear_lower_bound()
        assert ok

    def test_c14_supercritical_collapse_rates(self):
        ok, _ = vk.verify_c14_supercritical_collapse_rates()
        assert ok

    def test_c15_hypersimplex_identity_and_boundary(self):
        ok, _ = vk.verify_c15_hypersimplex_identity_and_boundary()
        assert ok

    def test_c16_ast_purity_audit(self):
        ok, info = vk.verify_c16_ast_purity_audit()
        assert ok
        assert info["violations"] == []


class TestAdversarialFalsification:
    """Adversarial stress tests probing boundaries, scaling laws, and potential failure modes."""

    @pytest.mark.parametrize("n", [3, 4, 5, 6, 8, 12, 20, 50])
    def test_k_n_minus_2_exact_matching(self, n):
        """At k = n - 2, upper equiangular (n-k-1)/(n-1) equals lower 2x2 Gram bound 1/(n-1)."""
        k = n - 2
        assert Fraction(n - k - 1, n - 1) == Fraction(1, n - 1)

    @pytest.mark.parametrize("k", [2, 3, 4, 5, 8, 12, 20])
    @pytest.mark.parametrize("gamma_mult", [0.5, 1.0, 2.0, 4.0])
    def test_beta_tube_vs_log_upper_bound(self, k, gamma_mult):
        """For all n > k >= 2, sqrt(1 - n^{-1/(k-1)}) <= sqrt(ln(n)/(k-1)) (elementary 1 - e^{-x} <= x)."""
        n = max(k + 1, int(round(math.exp((k - 1) / gamma_mult))))
        beta_ub = math.sqrt(1.0 - (n ** (-1.0 / (k - 1))))
        log_ub = math.sqrt(math.log(n) / (k - 1))
        assert 0.0 < beta_ub <= log_ub + 1e-12

    @pytest.mark.parametrize("gamma", [0.25, 0.5, 1.0, 2.0, 5.0])
    def test_critical_curve_strictly_below_1(self, gamma):
        """Along k - 1 = gamma * ln n, sqrt(1 - e^{-1/gamma}) is strictly in (0, 1) and decreasing in gamma."""
        val = math.sqrt(1.0 - math.exp(-1.0 / gamma))
        assert 0.0 < val < 1.0
        if abs(gamma - 1.0) < 1e-12:
            assert 0.7950 < val < 0.7952

    @pytest.mark.parametrize("k", [3, 4, 5, 7, 10, 16, 32])
    def test_sic_and_mub_strictly_beat_equiangular_cone(self, k):
        """For all k >= 3, SIC-POVM (n=k^2) and MUB (n=k(k+1)) strictly beat equiangular cones."""
        c_sic = 1.0 / math.sqrt(k + 1)
        eq_sic = (k * k - k - 1) / (k * k - 1)
        assert c_sic < eq_sic
        c_mub = 1.0 / math.sqrt(k)
        eq_mub = (k * (k + 1) - k - 1) / (k * (k + 1) - 1)
        assert c_mub < eq_mub

    @pytest.mark.parametrize("D", [2, 3, 4, 6, 8, 12])
    def test_woodbury_cross_polytope_exact_law(self, D):
        """For n = 2D cross-polytope and k = 2, a^2 = D/(D+2) strictly beats equiangular (2D-3)/(2D-1) for all D >= 4."""
        c_cp = D / (D + 2.0)
        c_eq = (2 * D - 3) / (2 * D - 1.0)
        if D >= 4:
            assert c_cp < c_eq
        elif D == 3:
            assert abs(c_cp - c_eq) < 1e-12

    @pytest.mark.parametrize("d,k", [(3, 1), (4, 1), (4, 2), (5, 2), (5, 3), (6, 3)])
    def test_hypersimplex_potential_strict_coercivity(self, d, k):
        """Verify recession function max_{|T|=k+1} sum_{j in T} v_j - (k+1) sum mu_j v_j > 0 for interior mu."""
        import random
        rng = random.Random(100 * d + k)
        # Uniform interior mu = 1/d < 1/(k+1) since d >= k + 2 (or perturbed interior)
        if d <= k + 1:
            return
        mu = [1.0 / d] * d
        for _ in range(30):
            v = [rng.uniform(-1, 1) for _ in range(d)]
            mean_v = sum(v) / d
            v = [x - mean_v for x in v]
            if max(abs(x) for x in v) < 1e-6:
                continue
            top_sum = sum(sorted(v, reverse=True)[: k + 1])
            lin = (k + 1) * sum(m * x for m, x in zip(mu, v))
            assert top_sum - lin > 1e-9

    def test_three_line_S4_purity_adversarial_stress(self):
        """Adversarial stress test of p0^2 + sum x_j^4 > 1/2 whenever sum x_j^2 = 1-p0 and (sum x_j)^2 < p0."""
        import random
        rng = random.Random(2026)
        for _ in range(1000):
            D = rng.randint(1, 12)
            xs = [rng.uniform(0, 1) for _ in range(D)]
            s2 = sum(x * x for x in xs)
            s1 = sum(xs)
            # Scale xs so s2 = 1 - p0 and s1^2 < p0 => scale alpha s.t. alpha^2*(s1^2 + s2) < 1
            alpha = rng.uniform(0.01, 0.999) / math.sqrt(s1 * s1 + s2)
            xs = [alpha * x for x in xs]
            p0 = 1.0 - sum(x * x for x in xs)
            assert sum(xs) ** 2 < p0
            s4 = sum(x ** 4 for x in xs)
            assert p0 * p0 + s4 > 0.5

    def test_ldlt_rejects_violated_equiangular_dual(self):
        """Adversarial check: exact_ldlt_strict_pd MUST reject when dual margin is violated."""
        # Non-PD 2x2 matrix [[1, 2], [2, 1]]
        ok, _ = vk.exact_ldlt_strict_pd([[Fraction(1, 1), Fraction(2, 1)], [Fraction(2, 1), Fraction(1, 1)]])
        assert not ok
