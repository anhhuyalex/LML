/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.Data.Fintype.SumEquivExtend
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedIncrement
public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.CavityCoordinates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import LeanMachineLearning.SpinGlasses.OverlapNotation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Shift
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.AizenmanSimsStarr.OneCoordinateIncrement

/-!
# The spin distributions of systems with N and N + n spins

Let the energy of a system of `N` Ising spins be a centered Gaussian field with the covariance
`N ξ(R) + t_N χ_N(R)`, where `R` is the overlap, with the regularizing perturbation: a Poisson
number of terms `log cosh z_k` and of terms `y_k`, where `z_k` and `y_k` have the covariances
`ξ'(R)` and `θ(R) = R ξ'(R) - ξ(R)`. The mean `c_N` of the Poisson variables satisfies `c_N → ∞` and
`c_{N+1} - c_N → 0`. Then the law of the first `N` spins of finitely many replicas is
asymptotically the same for the systems with `N` and with `N + n` spins.

The term `t_N χ_N(R)`, with `t_{N+1} - t_N → 0`, is the covariance of the perturbation that gives
the Ghirlanda–Guerra identities. The book omits it. The function `χ_N` depends on the parameters of
the perturbation, so it is different for different `N`.

## Main declarations

* `SpinGlasses.eventually_abs_perturbedMean_sub_cavityMean_le`: any `n` of the `N + n` spins are
  cavity coordinates.
* `SpinGlasses.eventually_abs_perturbedMean_sub_perturbedMean_le`: the energies with the covariances
  `N ξ(R)` and `(N + n) ξ(N R / (N + n))` have the same spin distributions.
* `SpinGlasses.eventually_abs_perturbedMean_add_sub_le`: Theorem 4.1.
* `SpinGlasses.eventually_abs_perturbedMean_comp_sub_cavityMean_le`: the law of any `n` spins is the
  law of `n` cavity coordinates of the same system. With
  `SpinGlasses.exists_continuousMap_cavityMean_eq` this is Theorem 4.2: the law of the spins is a
  continuous function of the law of the overlaps.

## Notation

In the namespace `SpinGlasses.CavityPerturbation`:
* `joinSpins[e]` combines a configuration of `N` spins and one of `n` spins to one of `N + n`
  spins, at the positions given by `e`;
* `overlapCov[N, f]` is the matrix `f (R(σ, τ))` on the configurations of `N` spins.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 4.2, Theorems 4.1 and
  4.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal Matrix

namespace SpinGlasses

open scoped CavityPerturbation IsingPerturbation

/-- The configurations of `N + n` spins as pairs of a configuration of `N` spins and one of `n`
spins, for any choice of the positions. -/
scoped[CavityPerturbation] notation "joinSpins[" e "]" =>
  Equiv.trans (Equiv.symm (Equiv.sumArrowEquivProdArrow _ _ ℤˣ))
    (Equiv.arrowCongr e (Equiv.refl ℤˣ))

/-- The overlap of two joined configurations is the weighted mean of the overlaps of the parts. -/
theorem overlap_joinSpins {N n : ℕ} (e : Fin N ⊕ Fin n ≃ Fin (N + n))
    (x y : (Fin N → ℤˣ) × (Fin n → ℤˣ)) :
    overlap[N + n, joinSpins[e] x, joinSpins[e] y] =
      (N * overlap[N, x.1, y.1] + ∑ k, ((x.2 k : ℤ) : ℝ) * ((y.2 k : ℤ) : ℝ)) / (N + n) := by
  have h : (fun i => ((joinSpins[e] x i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((joinSpins[e] y i : ℤ) : ℝ)) =
      (fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ)) +
        ∑ k, ((x.2 k : ℤ) : ℝ) * ((y.2 k : ℤ) : ℝ) := by
    rw [dotProduct, ← e.sum_comp, Fintype.sum_sum_type]
    simp [dotProduct, Equiv.sumArrowEquivProdArrow]
  rw [h, Nat.cast_add, div_eq_inv_mul]
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [dotProduct]
  · rw [mul_inv_cancel_left₀ (by positivity)]

section Limit

/-- The covariance matrix `(f (R(σ, τ)))` on the configurations of `N` spins. -/
scoped[CavityPerturbation] notation "overlapCov[" N ", " f "]" =>
  Matrix.of fun σ τ : Fin N → ℤˣ => f overlap[N, σ, τ]

variable {R : Type*} [Fintype R] {ξ ξ' θ : ℝ → ℝ} {χ : ℕ → ℝ → ℝ} {L K : ℝ}
  (hξ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc (-1) 1) x)
  (hθ : ∀ x, θ x = x * ξ' x - ξ x)
  (hL : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, |ξ' x - ξ' y| ≤ L * |x - y|)
  (hχK : ∀ N, ∀ x ∈ Icc (-1 : ℝ) 1, |χ N x| ≤ K)
  (hχ : ∀ N, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, |χ N x - χ N y| ≤ K * |x - y|)
  (hA : ∀ N, overlapCov[N, ξ'].PosSemidef) (hB : ∀ N, overlapCov[N, θ].PosSemidef) {t : ℕ → ℝ}
  (ht0 : ∀ N, 0 ≤ t N) (ht : Tendsto (fun N => t (N + 1) - t N) atTop (𝓝 0)) {c : ℕ → ℝ≥0}
  (hc : Tendsto (fun N => (c (N + 1) : ℝ) - c N) atTop (𝓝 0)) {n : ℕ} (hn : 0 < n)
  {Ω Ω₁ Ω' : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] [∀ N, MeasurableSpace (Ω₁ N)]
  [∀ N, MeasurableSpace (Ω' N)] {P : ∀ N, Measure (Ω N)} {P₁ : ∀ N, Measure (Ω₁ N)}
  {P' : ∀ N, Measure (Ω' N)} {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ}
  {H₁ : ∀ N, Ω₁ N → (Fin (N + n) → ℤˣ) → ℝ} {H' : ∀ N, Ω' N → (Fin N → ℤˣ) → ℝ}
  (hH : ∀ N, 0 < N → HasGaussianLaw (H N) (P N))
  (hH₁ : ∀ N, 0 < N → HasGaussianLaw (H₁ N) (P₁ N))
  (hH' : ∀ N, 0 < N → HasGaussianLaw (H' N) (P' N))
  (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂P N = 0)
  (hH₁0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H₁ N ω σ ∂P₁ N = 0)
  (hH'0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H' N ω σ ∂P' N = 0)
  (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂P N =
    N * ξ overlap[N, σ, τ] + t N * χ N overlap[N, σ, τ])
  (hH₁c : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H₁ N ω σ * H₁ N ω τ ∂P₁ N =
    (N + n) * ξ overlap[N + n, σ, τ] + t (N + n) * χ N overlap[N + n, σ, τ])
  (hH'c : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H' N ω σ * H' N ω τ ∂P' N =
    (N + n) * ξ (N * overlap[N, σ, τ] / (N + n)) + t N * χ N overlap[N, σ, τ])
  (hξP : ∀ N, overlapCov[N, ξ].PosSemidef)
  (hξ'P : ∀ N : ℕ, overlapCov[N, fun x => (N + n) * ξ (N * x / (N + n))].PosSemidef)
  (hχP : ∀ M N, overlapCov[N, χ M].PosSemidef)

include hξ hθ hL in
/-- The moduli of continuity of `ξ'` and `θ` on the distance `2 n / (N + n)`. -/
private theorem abs_sub_le_of_abs_sub_le_div {N : ℕ} {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) (h : |x - y| ≤ 2 * n / (N + n)) :
    |ξ' x - ξ' y| ≤ 3 * L * (2 * n / (N + n)) ∧ |θ x - θ y| ≤ 3 * L * (2 * n / (N + n)) := by
  have hL0 : 0 ≤ L := by
    have := (abs_nonneg _).trans (hL 1 (by simp) (-1) (by simp))
    norm_num at this
    linarith
  have h1 := hL x hx y hy
  have h2 := abs_mul_deriv_sub_sub_le hξ hL hx hy
  have h3 := mul_le_mul_of_nonneg_left h hL0
  rw [← hθ, ← hθ] at h2
  exact ⟨by nlinarith [abs_nonneg (ξ' x - ξ' y)], by linarith⟩

include hξ hθ hL hn hHc hH'c in
/-- The covariances of the two Hamiltonians of the cavity method differ by `n θ(R)`, up to
`O(1 / N)`. -/
theorem abs_covariance_sub_covariance_sub_mul_le {N : ℕ} (hN : 0 < N) (σ τ : Fin N → ℤˣ) :
    |∫ ω, H N ω σ * H N ω τ ∂P N - ∫ ω, H' N ω σ * H' N ω τ ∂P' N -
      n * overlapCov[N, θ] σ τ| ≤ n * (3 * L * (2 * n / (N + n))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hR := overlap_mem_Icc σ τ
  have h := abs_mul_overlap_increment_sub_le N.cast_nonneg hn' hξ hR
    (w := n * overlap[N, σ, τ]) ⟨by nlinarith [hR.1], by nlinarith [hR.2]⟩ fun y hy h =>
      (abs_sub_le_of_abs_sub_le_div (N := N) (n := n) hξ hθ hL hy hR h).1
  have e : ((N : ℝ) * overlap[N, σ, τ] + n * overlap[N, σ, τ]) / (N + n) =
      overlap[N, σ, τ] := by
    rw [← add_mul, mul_div_cancel_left₀ _ (by positivity)]
  rw [e] at h
  rw [hHc N hN, hH'c N hN, Matrix.of_apply, hθ]
  exact (le_of_eq (congrArg abs (by ring))).trans h

/-- The errors of the comparison of the two Hamiltonians tend to `0`. -/
private theorem tendsto_comparison_error (hcT : Tendsto c atTop atTop) (k L : ℝ) (n : ℕ) :
    Tendsto (fun N : ℕ => k * (n * (3 * L * (2 * n / (N + n)))) + n * (1 / √(c N : ℝ)))
      atTop (𝓝 0) := by
  have hN : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h := (hN.const_mul (k * (6 * L * n ^ 2))).add ((tendsto_const_nhds (x := (1 : ℝ))
    |>.div_atTop (tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.2 hcT))).const_mul (n : ℝ))
  simp only [mul_zero, add_zero] at h
  exact h.congr fun N => by simp only [Function.comp_apply]; ring

include hξ hθ hL hχK hχ hA hB ht0 ht hc hn hH₁ hH' hH₁0 hH'0 hH₁c hH'c in
/-- **The cavity method for the spins of replicas.** Any `n` of the `N + n` spins of every replica
can be taken as cavity coordinates. -/
theorem eventually_abs_perturbedMean_sub_cavityMean_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (e : Fin N ⊕ Fin n ≃ Fin (N + n)) (Φ : (R → Fin (N + n) → ℤˣ) → ℝ),
      (∀ σ, |Φ σ| ≤ 1) →
      |cavityMean[P' N, H' N, overlapCov[N, ξ'], overlapCov[N, θ]; n, c N;
          fun σ : R → (Fin N → ℤˣ) × (Fin n → ℤˣ) => Φ fun r => joinSpins[e] (σ r)] -
        perturbedMean[P₁ N, H₁ N, overlapCov[N + n, ξ'], overlapCov[N + n, θ];
          c (N + n); Φ]| ≤ ε := by
  set k := (Fintype.card R : ℝ) * (2 * Fintype.card R + 1) with hk
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hχK 0 0 (by simp))
  obtain ⟨t1, t2⟩ := tendsto_add_sub_and_div_natCast_add ht n
  obtain ⟨c1, c2⟩ := tendsto_add_sub_and_div_natCast_add (u := fun N => (c N : ℝ)) hc n
  have hN : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun N : ℕ => k * (n * (3 * L * (2 * n / (N + n))) +
      (|t (N + n) - t N| * K + t N * (K * (2 * n / (N + n)))) + c N *
        (3 * L * (2 * n / (N + n)) + 3 * L * (2 * n / (N + n)))) +
      4 * |(c N : ℝ) - c (N + n)|) atTop (𝓝 0) := by
    have h := (((hN.const_mul (6 * L * n ^ 2)).add ((t1.abs.mul_const K).add
      (t2.const_mul (K * (2 * n))))).add (c2.const_mul (12 * L * n))).const_mul k |>.add
        (c1.abs.const_mul 4)
    simp only [abs_zero, mul_zero, zero_mul, add_zero] at h
    refine h.congr fun N => ?_
    rw [abs_sub_comm (c N : ℝ)]
    ring
  filter_upwards [hlim.eventually_le_const hε, eventually_gt_atTop 0] with N hNε hN0 e Φ hΦ
  have hmod := fun x hx y hy h => abs_sub_le_of_abs_sub_le_div (N := N) (n := n) hξ hθ hL
    (x := x) (y := y) hx hy h
  have h1 := abs_integral_poisson_cavity_sub_le hn (joinSpins[e]) (m := N)
    (g₀ := fun x => t N * χ N x) (g₁ := fun x => t (N + n) * χ N x)
    (η := |t (N + n) - t N| * K + t N * (K * (2 * n / (N + n))))
    overlap_mem_Icc N.cast_nonneg (overlap_joinSpins e) hξ (fun x hx y hy h => (hmod x hx y hy h).1)
    (fun x hx y hy h => (hmod x hx y hy h).2) (fun x hx y hy h => ?_) (hH' N hN0)
    (hH₁ N hN0) (hH'0 N hN0) (hH₁0 N hN0) (hA N) (hB N) (hA (N + n)) (hB (N + n)) (hH'c N hN0)
    (hH₁c N hN0)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hΦ (c N)
  · have := (hH₁ N hN0).isProbabilityMeasure
    have h2 := norm_integral_prod_poissonMeasure_sub_le (g := fun i j => ∫ ω, ∫ σ, Φ σ
      ∂(Measure.pi fun _ => Measure.count.tilted fun a => H₁ N (Prod.fst ω) a +
        regularizing(i, j, Prod.snd ω; a)) ∂((P₁ N).prod
          copies(overlapCov[N + n, ξ'], overlapCov[N + n, θ])))
      (fun i j => abs_integral_integral_le_of_forall_le _ _ _ hΦ) (c N) (c N) (c (N + n))
      (c (N + n))
    rw [← hk, mul_one] at h1
    exact ((abs_sub_le _ _ _).trans (add_le_add h1 (h2.trans_eq (by ring)))).trans hNε
  · calc _ = |(t (N + n) - t N) * χ N x + t N * (χ N x - χ N y)| := congrArg abs (by ring)
      _ ≤ _ := (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul (t N), abs_of_nonneg (ht0 N)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hχK N x hx) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left ((hχ N x hx y hy).trans (mul_le_mul_of_nonneg_left h hK0))
            (ht0 N)))

include hξ hθ hL hA hB hn hH hH' hH0 hH'0 hHc hH'c in
/-- **The two Hamiltonians of the cavity method have the same limits.** The covariances
`N ξ(R)` and `(N + n) ξ(N R / (N + n))` differ by `n θ(R)` up to `O(1 / N)`, and this is the
covariance of `n` more terms `y k` of the perturbation. -/
theorem eventually_abs_perturbedMean_sub_perturbedMean_le (hcT : Tendsto c atTop atTop) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ Φ : (R → Fin N → ℤˣ) → ℝ, (∀ σ, |Φ σ| ≤ 1) →
      |perturbedMean[P N, H N, overlapCov[N, ξ'], overlapCov[N, θ]; c N; Φ] -
        perturbedMean[P' N, H' N, overlapCov[N, ξ'], overlapCov[N, θ]; c N; Φ]| ≤ ε := by
  filter_upwards [(tendsto_comparison_error hcT (Fintype.card R * (2 * Fintype.card R + 1)) L
      n).eventually_le_const hε, eventually_gt_atTop 0,
    hcT.eventually_ne_atTop 0] with N hNε hN0 hcN Φ hΦ
  refine (abs_integral_poisson_sub_le_of_covariance_sub_mul (hH' N hN0) (hH N hN0) (hH'0 N hN0)
    (hH0 N hN0) (hA N) (hB N) n hcN
    (abs_covariance_sub_covariance_sub_mul_le hξ hθ hL hn hHc hH'c hN0) hΦ).trans ?_
  rwa [mul_one]

include hξ hθ hL hχK hχ hA hB ht0 ht hc hn hH hH₁ hH0 hH₁0 hHc hH₁c hξ'P hχP in
/-- **Stability of the spin distributions** (Panchenko, Theorem 4.1). The law of the first `N` spins
of finitely many replicas is asymptotically the same for the systems with `N` and with `N + n`
spins, in the total variation distance: the bound holds for all functions `|Φ| ≤ 1` of the `N`
spins of every replica.

The two systems have the energies `H N` and `H₁ N`. In the book `χ` does not depend on `N`, and
`H₁ N = H (N + n)`. -/
theorem eventually_abs_perturbedMean_add_sub_le (hcT : Tendsto c atTop atTop) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ Φ : (R → Fin N → ℤˣ) → ℝ, (∀ σ, |Φ σ| ≤ 1) →
      |perturbedMean[P₁ N, H₁ N, overlapCov[N + n, ξ'], overlapCov[N + n, θ]; c (N + n);
          fun σ : R → Fin (N + n) → ℤˣ => Φ fun r i => σ r (Fin.castAdd n i)] -
        perturbedMean[P N, H N, overlapCov[N, ξ'], overlapCov[N, θ]; c N; Φ]| ≤ ε := by
  have hε3 : 0 < ε / 3 := by positivity
  have hg := fun {N : ℕ} => hasGaussianLaw_ofLp_multivariateGaussian (κ := Fin N → ℤˣ)
  have hg0 := fun {N : ℕ} => TauCeti.Probability.integral_eval_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin N → ℤˣ))
  have hgc := fun {N : ℕ} {C : Matrix (Fin N → ℤˣ) (Fin N → ℤˣ) ℝ} (hC : C.PosSemidef) =>
    integral_mul_eval_multivariateGaussian hC
  let C' := fun N : ℕ => overlapCov[N, fun x => (N + n) * ξ (N * x / (N + n))] +
    t N • overlapCov[N, χ N]
  have hC' : ∀ N, (C' N).PosSemidef := fun N => (hξ'P N).add ((hχP N N).smul (ht0 N))
  have hlim : Tendsto (fun N : ℕ => n * (1 / √(c N : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop
      (tendsto_sqrt_atTop.comp (NNReal.tendsto_coe_atTop.2 hcT))).const_mul (n : ℝ)
    rwa [mul_zero] at h
  filter_upwards [eventually_abs_perturbedMean_sub_cavityMean_le (R := R)
      (H' := fun N ω σ => ω σ) (P' := fun N => multivariateGaussian 0 (C' N))
      hξ hθ hL hχK hχ hA hB ht0 ht hc hn hH₁ (fun N _ => hg _) hH₁0 (fun N _ => hg0 _) hH₁c
      (fun N _ => hgc (hC' N)) hε3,
    eventually_abs_perturbedMean_sub_perturbedMean_le (R := R)
      (H' := fun N ω σ => ω σ) (P' := fun N => multivariateGaussian 0 (C' N))
      hξ hθ hL hA hB hn hH (fun N _ => hg _) hH0 (fun N _ => hg0 _) hHc
      (fun N _ => hgc (hC' N)) hcT hε3,
    hlim.eventually_le_const hε3, eventually_gt_atTop 0,
    hcT.eventually_ne_atTop 0] with N h1 h2 h3 hN0 hcN Φ hΦ
  have k1 := h1 finSumFinEquiv (fun σ => Φ fun r i => σ r (Fin.castAdd n i)) fun σ => hΦ _
  have k2 := h2 Φ hΦ
  have k3 := (abs_integral_poisson_cavity_fst_sub_le
    (hg (C' N)) (hg0 _) (hA N) (hB N) n hcN hΦ).trans h3
  have e : (fun σ : R → (Fin N → ℤˣ) × (Fin n → ℤˣ) =>
      Φ fun r i => joinSpins[finSumFinEquiv] (σ r) (Fin.castAdd n i)) =
      fun σ => Φ fun r => (σ r).1 := by
    funext σ
    congr 1
    funext r i
    simp [Equiv.sumArrowEquivProdArrow]
  rw [e] at k1
  rw [abs_le] at k1 k2 k3 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

include hξ hθ hL hχK hχ hA hB ht0 ht hc hn hH hH0 hHc hξP hξ'P hχP in
/-- **The invariance of the spin distributions** (Panchenko, proof of Theorem 4.2). The law of any
`n` spins of finitely many replicas is asymptotically the law of `n` cavity coordinates of the same
system: signs `ε` with the energy `∑ k, ε k * z k`, where the fields `z k` with the covariance
`ξ'(R)` are independent of the system. The bound is uniform in the choice of the `n` spins and in
the function `|Ψ| ≤ 1`. -/
theorem eventually_abs_perturbedMean_comp_sub_cavityMean_le (hcT : Tendsto c atTop atTop) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (i : Fin n ↪ Fin N) (Ψ : (R → Fin n → ℤˣ) → ℝ), (∀ e, |Ψ e| ≤ 1) →
      |perturbedMean[P N, H N, overlapCov[N, ξ'], overlapCov[N, θ]; c N;
          fun σ : R → Fin N → ℤˣ => Ψ fun r k => σ r (i k)] -
        cavityMean[P N, H N, overlapCov[N, ξ'], overlapCov[N, θ]; n, c N;
          fun σ : R → (Fin N → ℤˣ) × (Fin n → ℤˣ) => Ψ fun r => (σ r).2]| ≤ ε := by
  have hε3 : 0 < ε / 3 := by positivity
  have hg := fun {N : ℕ} => hasGaussianLaw_ofLp_multivariateGaussian (κ := Fin N → ℤˣ)
  have hg0 := fun {N : ℕ} => TauCeti.Probability.integral_eval_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin N → ℤˣ))
  have hgc := fun {N : ℕ} {C : Matrix (Fin N → ℤˣ) (Fin N → ℤˣ) ℝ} (hC : C.PosSemidef) =>
    integral_mul_eval_multivariateGaussian hC
  let C' := fun N : ℕ => overlapCov[N, fun x => (N + n) * ξ (N * x / (N + n))] +
    t N • overlapCov[N, χ N]
  have hC' : ∀ N, (C' N).PosSemidef := fun N => (hξ'P N).add ((hχP N N).smul (ht0 N))
  let C₁ := fun N : ℕ => ((N : ℝ) + n) • overlapCov[N + n, ξ] + t (N + n) • overlapCov[N + n, χ N]
  have hC₁ : ∀ N, (C₁ N).PosSemidef := fun N =>
    ((hξP _).smul (by positivity)).add ((hχP N _).smul (ht0 _))
  filter_upwards [eventually_abs_perturbedMean_sub_cavityMean_le (R := R)
      (H' := fun N ω σ => ω σ) (P' := fun N => multivariateGaussian 0 (C' N))
      (H₁ := fun N ω σ => ω σ) (P₁ := fun N => multivariateGaussian 0 (C₁ N))
      hξ hθ hL hχK hχ hA hB ht0 ht hc hn (fun N _ => hg _) (fun N _ => hg _) (fun N _ => hg0 _)
      (fun N _ => hg0 _) (fun N _ => hgc (hC₁ N)) (fun N _ => hgc (hC' N)) hε3,
    eventually_abs_perturbedMean_add_sub_le (R := R)
      (H₁ := fun N ω σ => ω σ) (P₁ := fun N => multivariateGaussian 0 (C₁ N))
      hξ hθ hL hχK hχ hA hB ht0 ht hc hn hH (fun N _ => hg _) hH0 (fun N _ => hg0 _)
      hHc (fun N _ => hgc (hC₁ N)) hξ'P hχP hcT hε3,
    (tendsto_comparison_error hcT (Fintype.card R * (2 * Fintype.card R + 1)) L
      n).eventually_le_const hε3, eventually_gt_atTop 0,
    hcT.eventually_ne_atTop 0] with N h1 h2 h3 hN0 hcN i Ψ hΨ
  obtain ⟨e, he⟩ := (i.trans (Fin.castAddEmb n)).exists_sum_equiv_inr_eq (α := Fin N) (by simp)
  have k1 := h1 e (fun σ => Ψ fun r k => σ r (Fin.castAdd n (i k))) fun σ => hΨ _
  have k2 := h2 (fun σ => Ψ fun r k => σ r (i k)) fun σ => hΨ _
  have k3 := (abs_cavityMean_sub_le_of_covariance_sub_mul (hg (C' N)) (hH N hN0) (hg0 _)
    (hH0 N hN0) (hA N) (hB N) n n hcN
    (abs_covariance_sub_covariance_sub_mul_le
      (H' := fun N ω σ => ω σ) (P' := fun N => multivariateGaussian 0 (C' N)) hξ hθ hL hn hHc
      (fun N _ => hgc (hC' N)) hN0)
    (Φ := fun σ : R → (Fin N → ℤˣ) × (Fin n → ℤˣ) => Ψ fun r => (σ r).2) fun σ => hΨ _).trans
      ((le_of_eq (by rw [mul_one])).trans h3)
  have hj : (fun σ : R → (Fin N → ℤˣ) × (Fin n → ℤˣ) =>
      Ψ fun r k => joinSpins[e] (σ r) (Fin.castAdd n (i k))) = fun σ => Ψ fun r => (σ r).2 := by
    funext σ
    congr 1
    funext r k
    simp [← show e (.inr k) = Fin.castAdd n (i k) from he k, Equiv.sumArrowEquivProdArrow]
  rw [hj] at k1
  rw [abs_le] at k1 k2 k3 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2]

end Limit

end SpinGlasses
