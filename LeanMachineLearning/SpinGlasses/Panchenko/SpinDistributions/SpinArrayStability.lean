/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ParisiFormula
public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.CavityOverlapFunctional
public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.SpinArrayLimit
public import LeanMachineLearning.SpinGlasses.Panchenko.SpinDistributions.SpinStability
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Analysis.Calculus.SeriesWithinSet
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# The limit of the law of all spins does not change if spins are added

Let `μ` be a limit of the laws of the arrays of all spins of all replicas along systems with
`N k → ∞` spins. The energy is a mixed `p`-spin energy with the regularizing perturbation. Then `μ`
is also the limit along the systems with `N k + n` spins.

Weak convergence of the arrays means convergence of the probabilities of all patterns of finitely
many spins. For large `N` such a pattern only contains spins from the first `N` sites, and their law
is asymptotically the same for `N` and for `N + n` sites
(`SpinGlasses.eventually_abs_perturbedMean_add_sub_le`).

## Main result

* `SpinGlasses.tendsto_spinArray_add_mixed_pSpin`: Theorem 4.1 for the mixed `p`-spin models.
* `SpinGlasses.tendsto_spinArray_add`: the same for Gaussian energies whose covariance is a general
  function of the overlap.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 4.2, Theorem 4.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace SpinGlasses

open scoped CavityPerturbation IsingPerturbation SpinArray

/-- **The limit of the law of all spins does not depend on finitely many spins,** for covariances
that are general functions of the overlap. For the mixed `p`-spin models the analytic hypotheses
hold automatically, see `tendsto_spinArray_add_mixed_pSpin`. Let the energy of the system of `N`
spins be a centered Gaussian field with the covariance `N ξ(R) + t N χ(R)`, with the regularizing
perturbation. Let `Q N` be the law of a sequence of replicas. If the laws of the arrays of all spins
converge to `μ` along systems with `φ k → ∞` spins, then they also converge to `μ` along the systems
with `φ k + n` spins. -/
theorem tendsto_spinArray_add {ξ ξ' θ χ : ℝ → ℝ} {L K : ℝ}
    (hξ : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt ξ (ξ' x) (Icc (-1) 1) x)
    (hθ : ∀ x, θ x = x * ξ' x - ξ x)
    (hL : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, |ξ' x - ξ' y| ≤ L * |x - y|)
    (hχK : ∀ x ∈ Icc (-1 : ℝ) 1, |χ x| ≤ K)
    (hχ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, |χ x - χ y| ≤ K * |x - y|)
    (hA : ∀ N, overlapCov[N, ξ'].PosSemidef) (hB : ∀ N, overlapCov[N, θ].PosSemidef) {n : ℕ}
    (hξP : ∀ N : ℕ, overlapCov[N, fun x => (N + n) * ξ (N * x / (N + n))].PosSemidef)
    (hχP : ∀ N, overlapCov[N, χ].PosSemidef) {t : ℕ → ℝ} (ht0 : ∀ N, 0 ≤ t N)
    (ht : Tendsto (fun N => t (N + 1) - t N) atTop (𝓝 0)) {c : ℕ → ℝ≥0}
    (hcT : Tendsto c atTop atTop) (hc : Tendsto (fun N => (c (N + 1) : ℝ) - c N) atTop (𝓝 0))
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ} (hH : ∀ N, 0 < N → HasGaussianLaw (H N) (P N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂P N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂P N =
      N * ξ overlap[N, σ, τ] + t N * χ overlap[N, σ, τ])
    (e : ℤˣ) {Q : ∀ N, ProbabilityMeasure (ℕ → Fin N → ℤˣ)}
    (hQ : ∀ N, 0 < N → (Q N : Measure (ℕ → Fin N → ℤˣ)) =
      perturbedDisorder[P N, overlapCov[N, ξ'], overlapCov[N, θ]; c N].bind fun ω =>
        Measure.infinitePi fun _ => perturbedGibbs[H N; ω])
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure (ℕ × ℕ → ℤˣ)}
    (hlim : Tendsto (fun k => (Q (φ k)).map spinArray[φ k, e]) atTop (𝓝 μ)) :
    Tendsto (fun k => (Q (φ k + n)).map spinArray[φ k + n, e]) atTop (𝓝 μ) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · exact hlim
  rw [ProbabilityMeasure.tendsto_pi_iff_forall_tendsto_pattern] at hlim ⊢
  intro s a
  specialize hlim s a
  rw [← NNReal.tendsto_coe] at hlim ⊢
  obtain ⟨m, hm⟩ := (s.image Prod.fst).bddAbove
  obtain ⟨M, hM⟩ := (s.image Prod.snd).bddAbove
  have hm' : ∀ p ∈ s, p.1 < m + 1 := fun p hp =>
    Nat.lt_succ_of_le (hm (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp)))
  have hM' : ∀ p ∈ s, p.2 ≤ M := fun p hp => hM (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp))
  -- the probability of the pattern as a mean average
  let Φ : ∀ N, (Fin (m + 1) → Fin N → ℤˣ) → ℝ := fun N => indicator
    {σ | ∀ p ∈ s, ∀ (h₁ : p.1 < m + 1) (h₂ : p.2 < N), σ ⟨p.1, h₁⟩ ⟨p.2, h₂⟩ = a p} 1
  have key : ∀ N, M < N → (((Q N).map spinArray[N, e] {x | ∀ p ∈ s, x p = a p} : ℝ≥0) : ℝ) =
      perturbedMean[P N, H N, overlapCov[N, ξ'], overlapCov[N, θ]; c N; Φ N] := fun N hN => by
    have hN0 : 0 < N := (Nat.zero_le M).trans_lt hN
    have := (hH N hN0).isProbabilityMeasure
    rw [perturbedMean_eq_integral_bind_infinitePi (hH N hN0).aemeasurable _ _ _
      Fin.val_injective, ← hQ N hN0]
    have hs := measurable_spinArray N e
    have hA : MeasurableSet {x : ℕ × ℕ → ℤˣ | ∀ p ∈ s, x p = a p} :=
      MeasurableSet.pi (t := fun p => {a p}) s.countable_toSet fun p _ => measurableSet_singleton _
    have h1 : (fun σ : ℕ → Fin N → ℤˣ => Φ N fun r => σ r) =
        indicator (spinArray[N, e] ⁻¹' {x | ∀ p ∈ s, x p = a p}) 1 := funext fun σ =>
      indicator_eq_indicator (forall₂_congr fun p hp => by
        have h2 := (hM' p hp).trans_lt hN
        rw [spinArray_apply_of_lt e σ h2]
        simp [hm' p hp, h2]) rfl
    rw [h1, integral_indicator_one (hs hA)]
    exact congrArg ENNReal.toReal (Measure.map_apply hs hA)
  have hdiff : Tendsto (fun N => (((Q (N + n)).map spinArray[N + n, e]
      {x | ∀ p ∈ s, x p = a p} : ℝ≥0) : ℝ) - ((Q N).map spinArray[N, e]
        {x | ∀ p ∈ s, x p = a p} : ℝ≥0)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [eventually_gt_atTop M, eventually_abs_perturbedMean_add_sub_le
      (R := Fin (m + 1)) (χ := fun _ => χ) (P := P) (P₁ := fun N => P (N + n)) (H := H)
      (H₁ := fun N => H (N + n)) hξ hθ hL (fun _ => hχK) (fun _ => hχ) hA hB ht0 ht hc hn hH
      (fun N _ => hH (N + n) (by omega)) hH0 (fun N _ => hH0 (N + n) (by omega)) hHc
      (fun N _ σ τ => by simpa using hHc (N + n) (by omega) σ τ) hξP (fun _ => hχP) hcT
      (half_pos hε)] with N hN h
    have h1 : Φ (N + n) = fun σ => Φ N fun r i => σ r (Fin.castAdd n i) := funext fun σ =>
      indicator_eq_indicator (forall₂_congr fun p hp => by
        have h2 := (hM' p hp).trans_lt hN
        simp [hm' p hp, h2, h2.trans_le (N.le_add_right n)]) rfl
    refine (dist_zero_right _).trans_lt ?_
    rw [Real.norm_eq_abs, key _ (by omega), key _ hN, h1]
    exact (h (Φ N) fun σ => by
      simp only [Φ, indicator_apply]; split_ifs <;> simp).trans_lt (half_lt_self hε)
  simpa using (hdiff.comp hφ).add hlim

/-- **The limit of the law of all spins does not depend on finitely many spins** (Panchenko,
Theorem 4.1). Let `H N` be a mixed `p`-spin energy with the covariance `N ξ(R) + t N χ(R)`, where
`ξ(x) = ∑ₚ a p x^p` and `χ(x) = ∑ₚ b p x^p` with coefficients `a p, b p ≥ 0`. Add the regularizing
perturbation, with Poisson numbers of the mean `c N`, where `c N → ∞` and `c (N + 1) - c N → 0`. If
the laws `Q N` of all spins of all replicas converge to `μ` along systems with `φ k → ∞` spins, then
they also converge to `μ` along the systems with `φ k + n` spins.

The book omits the Gaussian perturbation, which is the case `t = 0`. With it, `t N` is the square of
the weight of the perturbation, and `b` contains its parameters. -/
theorem tendsto_spinArray_add_mixed_pSpin {a b : ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (ha0 : a 0 = 0)
    (has : Summable fun p : ℕ => (p : ℝ) ^ 2 * a p) (hb : ∀ p, 0 ≤ b p)
    (hbs : Summable fun p : ℕ => (p : ℝ) * b p) {ξ' θ : ℝ → ℝ}
    (hξ' : ∀ x, ξ' x = ∑' p : ℕ, p * a p * x ^ (p - 1))
    (hθ : ∀ x, θ x = x * ξ' x - ∑' p, a p * x ^ p) {t : ℕ → ℝ} (ht0 : ∀ N, 0 ≤ t N)
    (ht : Tendsto (fun N => t (N + 1) - t N) atTop (𝓝 0)) {c : ℕ → ℝ≥0}
    (hcT : Tendsto c atTop atTop) (hc : Tendsto (fun N => (c (N + 1) : ℝ) - c N) atTop (𝓝 0))
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {H : ∀ N, Ω N → (Fin N → ℤˣ) → ℝ} (hH : ∀ N, 0 < N → HasGaussianLaw (H N) (P N))
    (hH0 : ∀ N, 0 < N → ∀ σ, ∫ ω, H N ω σ ∂P N = 0)
    (hHc : ∀ N, 0 < N → ∀ σ τ, ∫ ω, H N ω σ * H N ω τ ∂P N =
      N * ∑' p, a p * overlap[N, σ, τ] ^ p + t N * ∑' p, b p * overlap[N, σ, τ] ^ p)
    (e : ℤˣ) {Q : ∀ N, ProbabilityMeasure (ℕ → Fin N → ℤˣ)}
    (hQ : ∀ N, 0 < N → (Q N : Measure (ℕ → Fin N → ℤˣ)) =
      perturbedDisorder[P N, overlapCov[N, ξ'], overlapCov[N, θ]; c N].bind fun ω =>
        Measure.infinitePi fun _ => perturbedGibbs[H N; ω])
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure (ℕ × ℕ → ℤˣ)}
    (hlim : Tendsto (fun k => (Q (φ k)).map spinArray[φ k, e]) atTop (𝓝 μ)) (n : ℕ) :
    Tendsto (fun k => (Q (φ k + n)).map spinArray[φ k + n, e]) atTop (𝓝 μ) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · exact hlim
  have has1 := summable_natCast_mul_of_summable_sq_mul ha has
  have hbs0 := summable_of_summable_natCast_mul hb hbs
  have hK0 : 0 ≤ ∑' p, b p := tsum_nonneg hb
  have hK1 : 0 ≤ ∑' p : ℕ, (p : ℝ) * b p := tsum_nonneg fun p => mul_nonneg p.cast_nonneg (hb p)
  have hpsd := fun N => (posSemidef_cavity_covariances ha ha0 has1 N).2
  exact tendsto_spinArray_add (ξ := fun x => ∑' p, a p * x ^ p) (χ := fun x => ∑' p, b p * x ^ p)
    (L := ∑' p : ℕ, (p : ℝ) ^ 2 * a p) (K := ∑' p, b p + ∑' p : ℕ, (p : ℝ) * b p)
    (fun x hx => hξ' x ▸ hasDerivWithinAt_tsum_mul_pow
      (by simpa only [abs_of_nonneg (ha _)] using has1) hx) hθ
    (fun x hx y hy => by
      rw [hξ', hξ']
      exact abs_tsum_natCast_mul_pow_pred_sub_le ha has hx hy)
    (fun x hx => (abs_tsum_mul_pow_le id hbs0 (fun p => (abs_of_nonneg (hb p)).le) hx).trans
      (le_add_of_nonneg_right hK1))
    (fun x hx y hy => (abs_tsum_mul_pow_sub_tsum_mul_pow_le (m := id) hbs
      (fun p => by rw [abs_of_nonneg (hb p)]; rfl) hbs0.abs hx hy).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK0) (abs_nonneg _)))
    (fun N => by simpa only [hξ'] using (hpsd N).1)
    (fun N => by simpa only [hθ, hξ'] using (hpsd N).2)
    (fun N => posSemidef_add_mul_tsum_overlap_div ha (summable_of_summable_natCast_mul ha has1) N
      (Nat.cast_pos.2 hn))
    (fun N => posSemidef_tsum_mul_overlap_pow hb hbs0 id N) ht0 ht hcT hc hH hH0 hHc e hQ hφ hlim

end SpinGlasses
