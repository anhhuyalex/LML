/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFreeEnergyIncrement
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SplitIndependentEnergyTerms
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreeEnergySubsequence
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinAverages
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinLowerBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.SpinGlasses.Basic

/-!
# Subsequential limits of the free energy with a teacher

The energy of the perceptron with a teacher contains the term `N (ψ(R) + x R)`, where `R` is the
overlap with the teacher and `x` is a real parameter. Along a subsequence, the free energies per
spin converge for all `x` at once. The limit does not change if one adds one spin and a fixed number
of patterns, because this changes the free energy by a bounded amount.

The concentration of `R` holds at the parameters `x` where the limit is differentiable. Since the
limit is the same for both systems, `R` concentrates at the same value in both.

## Main results

* `SpinGlasses.exists_forall_abs_teacher_free_energy_succ_patterns_sub_le`: one more spin and `m`
  more patterns change the free energy by a bounded amount, uniformly for `|x| ≤ T`.
* `SpinGlasses.exists_subseq_tendsto_teacher_free_energy`: one subsequence and one limit for all `x`
  and for both systems.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.5, compares the
  free energies for `N` and `N + 1` spins without a teacher. The version with a teacher is not in
  the book.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- **One more spin and `m` more patterns** change the free energy of the perceptron with a teacher
by a bounded amount. The bound is uniform for `|x| ≤ T`, for the pattern numbers `M ≤ r N`, for the
teacher and for the law of the activation. Here `ψ` is Lipschitz with the constant `L`, and by the
gap condition `hgap` the configurations with `|R| > ρ` have a small weight. -/
theorem exists_forall_abs_teacher_free_energy_succ_patterns_sub_le {R D K : ℝ}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hK : ∀ θ x, |f θ x| ≤ K) {r ρ L T : ℝ} (hr : 0 ≤ r) (hρ : ρ < 1) {ψ : ℝ → ℝ}
    (hψL : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ x' ∈ Set.Icc (-1 : ℝ) 1, |ψ x' - ψ x| ≤ L * |x' - x|)
    {s₀ : ℝ} (hs₀ : |s₀| < ρ) (hgap : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ρ < |x| →
      ψ x + (2 * (K * r) + Real.log 2 + 1 + 2 * T) ≤ ψ s₀) (m : ℕ) :
    ∃ C, ∃ N₀ : ℕ, ∀ x, |x| ≤ T → ∀ N M : ℕ, N₀ ≤ N → (M : ℝ) / N ≤ r → ∀ (τ : Fin N → ℤˣ)
      (z₀ : ℤˣ) (ν : Measure Θ) [IsProbabilityMeasure ν],
      |∫ z, Real.log (∑ σ : nonTeacher[N + 1, addSpin[τ, z₀]], Real.exp (
          residualEnergy[N + 1, f, addSpin[τ, z₀], z, σ.val] +
            (N + 1) * (ψ overlap[N + 1, addSpin[τ, z₀], σ.val] +
              x * overlap[N + 1, addSpin[τ, z₀], σ.val])))
          ∂(Measure.pi fun _ : Fin (M + m) => typedPatternLaw[ν, N + 1]) -
        ∫ z, Real.log (∑ σ : nonTeacher[N, τ], Real.exp (residualEnergy[N, f, τ, z, σ.val] +
          N * (ψ overlap[N, τ, σ.val] + x * overlap[N, τ, σ.val])))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_forall_abs_teacher_free_energy_succ_sub_le hfm hf hR hD hK
    (r := r) (ρ := ρ) (L := L + T) (B := |ψ 0| + L + T) hr hρ
  have hL := lipschitz_constant_nonneg hψL
  refine ⟨m * K + C, ⌈max (max (2 / (1 - ρ)) (2 / (ρ - |s₀|))) (8 * (L + T))⌉₊,
    fun x hx N M hN hMN τ z₀ ν _ => ?_⟩
  have hT := (abs_nonneg x).trans hx
  have hN := (Nat.ceil_le.1 hN)
  simp only [max_le_iff, div_le_iff₀' (sub_pos.2 hρ), div_le_iff₀' (sub_pos.2 hs₀)] at hN
  have hs0 := abs_nonneg s₀
  have hN0 : N ≠ 0 := by rintro rfl; norm_num at hN
  have hne := (nonempty_awayTeacher (hN.1.2.trans (mul_le_mul_of_nonneg_right
    (sub_le_self ρ hs0) N.cast_nonneg)) hρ τ).map Subtype.val
  have hne' := nonempty_nonTeacher_addSpin hN0 hne z₀
  have hx' {u : ℝ} (hu : |u| ≤ 1) : |x * u| ≤ T := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg x) hu).trans hx
  have h1 := h (fun u => ψ u + x * u) (fun u hu v hv => ?_) (fun u hu => ?_) s₀ (fun u hu hu' => ?_)
    N M hN.1.1 hN.1.2 hN.2 hMN τ z₀ ν
  · have h2 := abs_integral_log_sum_exp_add_terms_sub_le (S := nonTeacher[N + 1, addSpin[τ, z₀]])
      M m typedPatternLaw[ν, N + 1] (u := fun σ z => f z.1 residualField[N + 1, addSpin[τ, z₀],
        overlap[N + 1, addSpin[τ, z₀], σ.val], σ.val, z.2]) (fun σ => hfm.comp (g := uncurry f)
          (by fun_prop : Measurable fun z : Θ × (Fin (N + 1) → ℝ) => (z.1,
            residualField[N + 1, addSpin[τ, z₀], overlap[N + 1, addSpin[τ, z₀], σ.val], σ.val,
              z.2]))) (fun σ z => hK _ _)
        fun σ => (N + 1) * (ψ overlap[N + 1, addSpin[τ, z₀], σ.val] +
          x * overlap[N + 1, addSpin[τ, z₀], σ.val])
    exact (abs_sub_le _ _ _).trans (add_le_add h2 h1)
  · calc _ = |(ψ v - ψ u) + x * (v - u)| := by congr 1; ring
      _ ≤ L * |v - u| + T * |v - u| := (abs_add_le _ _).trans (add_le_add (hψL u hu v hv) (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)))
      _ = _ := by ring
  · have h2 := hψL 0 (by simp) u hu
    rw [sub_zero] at h2
    have h3 := h2.trans (mul_le_of_le_one_right hL (abs_le.2 hu))
    calc _ ≤ |ψ u| + |x * u| := abs_add_le _ _
      _ ≤ _ := add_le_add (by linarith [abs_sub_abs_le_abs_sub (ψ u) (ψ 0)]) (hx' (abs_le.2 hu))
  · linarith [hgap u hu hu', le_of_abs_le (hx' (abs_le.2 hu)),
      neg_le_of_abs_le (hx' (hs₀.le.trans hρ.le))]

/-- The free energy of the perceptron with a teacher is at most of the order of the number of
spins. -/
theorem abs_integral_log_sum_exp_nonTeacher_le {K r L : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K) {ψ : ℝ → ℝ} (hψ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |ψ x| ≤ L) {N M : ℕ}
    (hN : N ≠ 0) (hM : (M : ℝ) / N ≤ r) (τ : Fin N → ℤˣ) [Nonempty nonTeacher[N, τ]] :
    |∫ z, Real.log (∑ σ : nonTeacher[N, τ], Real.exp (residualEnergy[N, f, τ, z, σ.val] +
      N * ψ overlap[N, τ, σ.val])) ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])| ≤
        (Real.log 2 + (K * r + L)) * N := by
  have hN' : (0 : ℝ) < N := by positivity
  have h (z : Fin M → Θ × (Fin N → ℝ)) := abs_log_sum_exp_le_of_forall
      (M := M * K + N * L) (fun σ : nonTeacher[N, τ] =>
      residualEnergy[N, f, τ, z, σ.val] + N * ψ overlap[N, τ, σ.val]) fun σ =>
    (abs_add_le _ _).trans (add_le_add (abs_residualEnergy_le hK _ _ z) (by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (hψ _ (overlap_mem_Icc _ _)) hN'.le))
  obtain ⟨θ⟩ := ν.nonempty_of_neZero
  have hMK := mul_le_mul_of_nonneg_left ((div_le_iff₀ hN').1 hM) ((abs_nonneg _).trans (hK θ 0))
  have h1 := norm_integral_le_of_ae_norm_le (μ := Measure.pi fun _ : Fin M =>
    typedPatternLaw[ν, N]) (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (h z))
  exact h1.trans (by linarith [log_card_nonTeacher_le τ])

/-- **One limit for the systems with `N` and with `N + 1` spins.** Let `N k → ∞` and let
`M k / N k ≤ r` for large `k`. Along a subsequence, the free energies per spin of the perceptron
with a teacher and with the additional energy `N (ψ(R) + x R)` converge to a convex function `p x`,
for every `x`. For `|x| ≤ T` the free energies per spin of the systems with one more spin and `m`
more patterns converge to the same `p x`. Here `ψ` is Lipschitz with the constant `L`, and by the
gap condition `hgap` the configurations with `|R| > ρ` have a small weight. -/
theorem exists_subseq_tendsto_teacher_free_energy {R D K : ℝ}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hK : ∀ θ x, |f θ x| ≤ K) {r ρ L T : ℝ} (hρ : ρ < 1) {ψ : ℝ → ℝ}
    (hψL : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ x' ∈ Set.Icc (-1 : ℝ) 1, |ψ x' - ψ x| ≤ L * |x' - x|)
    {s₀ : ℝ} (hs₀ : |s₀| < ρ) (hgap : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ρ < |x| →
      ψ x + (2 * (K * r) + Real.log 2 + 1 + 2 * T) ≤ ψ s₀) (m : ℕ) {N M : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hM : ∀ᶠ k in atTop, (M k : ℝ) / N k ≤ r)
    (τ : ∀ k, Fin (N k) → ℤˣ) (z₀ : ℕ → ℤˣ) :
    ∃ (k : ℕ → ℕ) (p : ℝ → ℝ), StrictMono k ∧ ConvexOn ℝ Set.univ p ∧
      (∀ x, Tendsto (fun j => (∫ z, Real.log (∑ σ : nonTeacher[N (k j), τ (k j)], Real.exp (
        residualEnergy[N (k j), f, τ (k j), z, σ.val] + N (k j) * (
          ψ overlap[N (k j), τ (k j), σ.val] + x * overlap[N (k j), τ (k j), σ.val])))
            ∂(Measure.pi fun _ : Fin (M (k j)) => typedPatternLaw[ν, N (k j)])) / N (k j)) atTop
              (𝓝 (p x))) ∧
      ∀ x, |x| ≤ T → Tendsto (fun j =>
        (∫ z, Real.log (∑ σ : nonTeacher[N (k j) + 1, addSpin[τ (k j), z₀ (k j)]], Real.exp (
          residualEnergy[N (k j) + 1, f, addSpin[τ (k j), z₀ (k j)], z, σ.val] + (N (k j) + 1) * (
            ψ overlap[N (k j) + 1, addSpin[τ (k j), z₀ (k j)], σ.val] +
              x * overlap[N (k j) + 1, addSpin[τ (k j), z₀ (k j)], σ.val])))
                ∂(Measure.pi fun _ : Fin (M (k j) + m) => typedPatternLaw[ν, N (k j) + 1])) /
                  (N (k j) + 1)) atTop (𝓝 (p x)) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hM
  have hr : 0 ≤ r := le_trans (by positivity) (hk₀ k₀ le_rfl)
  have hρ0 : 0 < ρ := (abs_nonneg s₀).trans_lt hs₀
  obtain ⟨C, N₀, h⟩ := exists_forall_abs_teacher_free_energy_succ_patterns_sub_le hfm hf hR hD hK hr
    hρ hψL hs₀ hgap m
  -- a shift of the sequence such that all bounds hold for every index
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 (hM.and
    (hN.eventually_ge_atTop (max 1 (max N₀ ⌈2 / ρ⌉₊))))
  have hN1 (k) : 1 ≤ N (k + k₁) := (le_max_left _ _).trans (hk₁ _ le_add_self).2
  have hN0 (k) : N₀ ≤ N (k + k₁) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hk₁ _ le_add_self).2)
  have hne (k) : Nonempty nonTeacher[N (k + k₁), τ (k + k₁)] :=
    (nonempty_awayTeacher ((div_le_iff₀' hρ0).1 (Nat.ceil_le.1 ((le_max_right _ _).trans
      ((le_max_right _ _).trans (hk₁ _ le_add_self).2)))) hρ (τ (k + k₁))).map Subtype.val
  have hL := lipschitz_constant_nonneg hψL
  have hψ (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |ψ x| ≤ |ψ 0| + L := by
    have h2 := hψL 0 (by simp) x hx
    rw [sub_zero] at h2
    linarith [abs_sub_abs_le_abs_sub (ψ x) (ψ 0), h2.trans (mul_le_of_le_one_right hL
      (abs_le.2 hx))]
  obtain ⟨k, p, hk, hp, hlim⟩ := exists_subseq_convexOn_tendsto_integral_log_sum_exp_div
    (P := fun k => Measure.pi fun _ : Fin (M (k + k₁)) => typedPatternLaw[ν, N (k + k₁)])
    (X := fun k z (σ : nonTeacher[N (k + k₁), τ (k + k₁)]) =>
      residualEnergy[N (k + k₁), f, τ (k + k₁), z, σ.val] +
        N (k + k₁) * ψ overlap[N (k + k₁), τ (k + k₁), σ.val])
    (b := fun k _ σ => N (k + k₁) * overlap[N (k + k₁), τ (k + k₁), σ.val])
    (n := fun k => N (k + k₁)) (C := 1) (K := Real.log 2 + (K * r + (|ψ 0| + L)))
    (fun k σ => ((integrable_residualEnergy hfm hK ν _ _ σ.val).add
      (integrable_const _)).aemeasurable) (fun k σ => aemeasurable_const)
    (fun k => integrable_log_sum_exp fun σ => (integrable_residualEnergy hfm hK ν _ _ σ.val).add
      (integrable_const _)) (fun k => Nat.cast_pos.2 (hN1 k))
    (fun k z σ => by
      rw [abs_mul, Nat.abs_cast, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 (overlap_mem_Icc _ _)) (Nat.cast_nonneg _))
    fun k => abs_integral_log_sum_exp_nonTeacher_le hK hψ (Nat.one_le_iff_ne_zero.1 (hN1 k))
      (hk₁ _ le_add_self).1 _
  simp only [add_assoc, mul_left_comm _ (Nat.cast _ : ℝ), ← mul_add] at hlim
  have hNr : Tendsto (fun j => (N (k j + k₁) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp
    (hN.comp ((tendsto_add_atTop_nat k₁).comp hk.tendsto_atTop))
  refine ⟨fun j => k j + k₁, p, fun a b hab => Nat.add_lt_add_right (hk hab) k₁, hp, hlim,
    fun x hx =>
    ((hlim x).div_of_abs_sub_le hNr fun j => h x hx _ _ (hN0 _) (hk₁ _ le_add_self).1 _ _
      ν).div_add_const hNr 1⟩

end SpinGlasses
