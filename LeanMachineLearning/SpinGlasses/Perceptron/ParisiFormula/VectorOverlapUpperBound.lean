/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Group.EvenFunction
import LeanMachineLearning.ForMathlib.Analysis.Convex.EvenDeriv
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogSumExpShift
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IndependentEnergyConcentration
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionEvenCurvature
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionWeightComparison
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ContactPointUpperBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeEnrichedModel
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalVariation
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldPathExtension
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationFreeEnergy
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFieldUpperBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherPathHarnack
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherUpperBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ZeroTimeTruncation
import TauCeti.Probability.ProductMeasure

/-!
# The upper bound with an energy of the overlap with a vector

The patterns are Gaussian, the activation function `f` is bounded, and the energy of a configuration
`σ` has the additional term `N g (N⁻¹ v · σ)`, where `v` is a vector with `|v|² ≤ N`. For a vector
`v` with the entries `±1` the limit of the free energy is known: it is the supremum over the
overlaps `s` of `teacherParisiValue ν f α s + g s` (`TeacherParisiFormula.lean`). This file proves
that the same number is an upper bound for all vectors `v` with `|v|² ≤ N`, uniformly in `v`.

* The function `f` does not depend on `v`. So `v` enters the comparison argument of
  `ContactPointUpperBound.lean` only through the weights of the configurations.
* The configurations are covered by finitely many half-spaces `{σ | s (v · σ) ≥ N s²}` on which
  `g (N⁻¹ v · σ)` is at most `g s + ε`. In a half-space the weights are bounded by an exponential
  `exp (lam (v · σ - N s))`, where `lam` has the sign of `s`.
* Without patterns, the field `lam v i` acts on the spin `i`. The value of the recursion is a
  concave function of the square of the field (`RecursionEvenCurvature.lean`), so the mean over the
  sites is at most the value for the uniform field `lam`.

## Main results

* `SpinGlasses.sum_isingFieldFunctionalWithField_mul_le`: a uniform field is best.
* `SpinGlasses.eventually_forall_integral_log_sum_exp_add_vector_overlap_le`: the upper bound.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Eq. (2.34): the comparison of a random field with a uniform field.
  No source was found for the proof with half-spaces.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped Finset Matrix NNReal ENNReal

namespace SpinGlasses

open scoped IsingPerturbation

section Field

variable {k : ℕ} {ζ h : ℕ → ℝ}

/-- The field functional is an even function of the field. -/
theorem isingFieldFunctionalWithField_neg (k : ℕ) (ζ h : ℕ → ℝ) (e : ℝ) :
    isingFieldFunctionalWithField k ζ h (-e) = isingFieldFunctionalWithField k ζ h e := by
  simp only [isingFieldFunctionalWithField_def]
  rw [parisiRecursion_neg (fun x => by simp only [Real.cosh_neg]) k ζ _ e]

/-- **A field of a given size is best if it is constant.** If the mean square of the numbers `v i`
is at most `1`, then the mean of the field functionals with the fields `lam v i` is at most the
field functional with the field `lam`. -/
theorem sum_isingFieldFunctionalWithField_mul_le {ι : Type*} [Fintype ι] (hh : IsStepPath k ζ h)
    (lam : ℝ) {v : ι → ℝ} (hv : ∑ i, v i ^ 2 ≤ Fintype.card ι) :
    ∑ i, isingFieldFunctionalWithField k ζ h (lam * v i) ≤
      Fintype.card ι * isingFieldFunctionalWithField k ζ h lam := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨h1, h2, h3, h4⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2 h3 h4
  have heven : (fun x : ℝ => Real.log (Real.cosh x)).Even := fun x => by simp only [Real.cosh_neg]
  have hanti : AntitoneOn (deriv (deriv fun x : ℝ => Real.log (Real.cosh x))) (Ici 0) := by
    rw [Real.deriv_log_cosh, Real.deriv_tanh_eq]
    intro x hx y hy hxy
    have := Real.tanh_nonneg_iff.2 hx
    have := Real.tanh_strictMono.monotone hxy
    dsimp only
    gcongr
  have hζ : ∀ p < k, 0 ≤ ζ p := fun p hp => hh.weight_nonneg hp.le
  set δ : ℕ → ℝ := fun p => √(h (p + 1) - h p) with hδ
  set U := parisiRecursion (fun x => Real.log (Real.cosh x)) k ζ δ with hU
  have hUe : U.Even := parisiRecursion_neg heven k ζ δ
  have hc := concaveOn_parisiRecursion_sqrt h1 h2 h3 h4 heven hanti δ hζ
  have hconv : ConvexOn ℝ univ U :=
    (strictMono_deriv_parisiRecursion_log_cosh k ζ δ).monotone.convexOn_univ_of_deriv
      (deriv_parisiRecursion h1 h2 k ζ δ).1
  have hJ := hc.le_map_sum (t := Finset.univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i => (lam * v i) ^ 2) (fun _ _ => by positivity) (by simp [hn.ne'])
    fun _ _ => sq_nonneg _
  simp only [Real.sqrt_sq_eq_abs, smul_eq_mul, ← Finset.mul_sum, ← hU, hUe.apply_abs] at hJ
  have hle : U √((Fintype.card ι : ℝ)⁻¹ * ∑ i, (lam * v i) ^ 2) ≤ U lam := by
    refine hconv.le_of_abs_le_of_even hUe ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    simp only [mul_pow, ← Finset.mul_sum]
    rw [inv_mul_le_iff₀ hn, mul_comm (Fintype.card ι : ℝ)]
    gcongr
  have hmain := (inv_mul_le_iff₀ hn).1 (hJ.trans hle)
  simp only [isingFieldFunctionalWithField_def, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_sub]
  exact sub_le_sub_right hmain _

/-- The field functional is an increasing function of the size of the field. -/
theorem isingFieldFunctionalWithField_le_of_abs_le (k : ℕ) (ζ h : ℕ → ℝ) {e e' : ℝ}
    (he : |e| ≤ |e'|) :
    isingFieldFunctionalWithField k ζ h e ≤ isingFieldFunctionalWithField k ζ h e' := by
  obtain ⟨h1, h2, -⟩ := log_cosh_sub_const_derivative_bounds 0
  simp only [sub_zero] at h1 h2
  exact sub_le_sub_right (((strictMono_deriv_parisiRecursion_log_cosh k ζ
    _).monotone.convexOn_univ_of_deriv (deriv_parisiRecursion h1 h2 k ζ _).1).le_of_abs_le_of_even
      (parisiRecursion_neg (fun x => by simp only [Real.cosh_neg]) k ζ _) he) _

/-- For the magnetization `s`, the field can be chosen as a multiple of `s` with a nonnegative
factor. -/
theorem exists_isingFieldFunctionalWithField_sub_le (k : ℕ) (ζ h : ℕ → ℝ) (lam s : ℝ) :
    ∃ lam', |lam'| ≤ |lam| ∧ (∀ x, 0 ≤ s * x → 0 ≤ lam' * x) ∧
      isingFieldFunctionalWithField k ζ h lam' - lam' * s ≤
        isingFieldFunctionalWithField k ζ h lam - lam * s := by
  have hsign {a : ℝ} (hs : s ≠ 0) (ha : 0 ≤ a * s) (x : ℝ) (hx : 0 ≤ s * x) : 0 ≤ a * x := by
    refine nonneg_of_mul_nonneg_left (b := s ^ 2) ?_ (by positivity)
    linarith [mul_nonneg ha hx, show a * s * (s * x) = a * x * s ^ 2 by ring]
  rcases eq_or_ne s 0 with rfl | hs
  · refine ⟨0, by simp, by simp, ?_⟩
    simpa using isingFieldFunctionalWithField_le_of_abs_le k ζ h (e := 0) (e' := lam) (by simp)
  rcases le_total 0 (lam * s) with h0 | h0
  · exact ⟨lam, le_rfl, hsign hs h0, le_rfl⟩
  · refine ⟨-lam, (abs_neg lam).le, hsign hs (by linarith), ?_⟩
    rw [isingFieldFunctionalWithField_neg]
    linarith

end Field

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- **The model without patterns, for weights that are bounded by an exponential** of
`∑ i, v i σ i`, where `∑ i, v i ^ 2 ≤ N`. The bound is the one of the uniform field `lam`. -/
theorem cascadeTruncatedMeanLogPartition_zero_le_of_le_exp_mul_dotProduct {r N : ℕ} (hN : N ≠ 0)
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {L : Finset (Fin r → ℕ)} (hL : (fun _ => 0) ∈ L)
    {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]
    {U : (Fin N → ℤˣ) → 𝒳 → ℝ} (hU : ∀ σ, Measurable (U σ)) {C : ℝ≥0} (hC : ∀ σ y, |U σ y| ≤ C)
    {w : (Fin N → ℤˣ) → ℝ} (hw : (∀ σ, 0 < w σ) ∧ ∑ σ, w σ = 1) {v : Fin N → ℝ}
    (hv : ∑ i, v i ^ 2 ≤ N) {c lam : ℝ}
    (hle : ∀ σ, w σ ≤ Real.exp (c + lam * ∑ i, v i * ((σ i : ℤ) : ℝ)))
    {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0)
    (hm : Monotone h) :
    cascadeTruncatedMeanLogPartition ρ ζ L U w b 0 h 0 ≤
      c + N * Real.log 2 + N * isingFieldFunctionalWithField (r + 1) cascadePartition[r, ζ]
        (extendFieldPath h) lam +
      ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) := by
  have hh := isStepPath_extendFieldPath hζ0 hζ1 hmono h0 hm
  have hlast : extendFieldPath h (r + 1) = h (Fin.last r) := extendFieldPath_succ h (Fin.last r)
  refine (cascadeTruncatedMeanLogPartition_zero_t_zero_u_le_of_le_exp (ρ := ρ) hN hζ0 hζ1 hmono hL
    hU hC hw (c := c) (e := fun i => lam * v i)
    (fun σ => by simpa only [Finset.mul_sum, mul_assoc] using hle σ) hb hb0 h0 hm).trans ?_
  simp only [← isingFieldFunctionalWithField_eq_stepPathRecursion hh hlast.le]
  have := sum_isingFieldFunctionalWithField_mul_le hh lam (v := v) (by simpa using hv)
  rw [Fintype.card_fin] at this
  gcongr

/-- A bound that is known for every parameter, up to every `η > 0`, holds eventually for all
parameters in a compact interval, if the condition is monotone in the parameter. -/
private theorem eventually_forall_mem_Icc_le_add {P : ℕ → ℝ → Prop}
    (hP : ∀ N S S', S ≤ S' → P N S → P N S') {x : ℕ → ℝ}
    (h : ∀ S, ∀ η > 0, ∀ᶠ N in atTop, P N S → x N ≤ S + η) (a b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ S ∈ Icc a b, P N S → x N ≤ S + η := by
  refine isCompact_Icc.induction_on (p := fun t => ∀ᶠ N in atTop, ∀ S ∈ t, P N S → x N ≤ S + η)
    (by simp) (fun s t hst ht => ht.mono fun N hN S hS => hN S (hst hS))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with N h1 h2 S hS using hS.elim (h1 S) (h2 S)) fun S₀ _ => ?_
  refine ⟨Ioo (S₀ - η / 4) (S₀ + η / 4), mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
  filter_upwards [h (S₀ + η / 4) (η / 4) (by positivity)] with N hN S hS hPS
  linarith [hN (hP N S _ hS.2.le hPS), hS.1]

/-- The weight of a configuration in the comparison argument for the half-space
`s (v · σ) ≥ N s²`: it is `1 + exp (-K N)` in the half-space, and `exp (-K N)` elsewhere. -/
local notation "halfspaceWeight[" N ", " K ", " v ", " s ", " σ "]" =>
  (ite ((N : ℝ) * s ^ 2 ≤ s * ∑ i, v i * ((Units.val (σ i) : ℤ) : ℝ)) (1 : ℝ) 0 +
    Real.exp (-(K * (N : ℝ))))

/-- By the Cauchy–Schwarz inequality `|v · σ| ≤ N` if `∑ i, v i ^ 2 ≤ N`. -/
private theorem abs_sum_mul_units_le {N : ℕ} {v : Fin N → ℝ} (hv : ∑ i, v i ^ 2 ≤ N)
    (σ : Fin N → ℤˣ) : |∑ i, v i * ((σ i : ℤ) : ℝ)| ≤ N := by
  refine abs_le_of_sq_le_sq ?_ N.cast_nonneg
  have hσ (i : Fin N) : ((σ i : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq]
  simp only [sq] at hv
  gcongr

/-- The weights of the half-space are bounded by an exponential of `v · σ`, for every field with
the sign of `s` and with size at most `K / 2`. -/
private theorem halfspaceWeight_le_exp {N : ℕ} {v : Fin N → ℝ} (hv : ∑ i, v i ^ 2 ≤ N)
    {s lam Λ : ℝ} (hs : |s| ≤ 1) (hlam : |lam| ≤ Λ) (hsign : ∀ x, 0 ≤ s * x → 0 ≤ lam * x)
    (σ : Fin N → ℤˣ) : halfspaceWeight[N, 2 * Λ, v, s, σ] ≤
      Real.exp (Real.log 2 - lam * (N * s) + lam * ∑ i, v i * ((σ i : ℤ) : ℝ)) := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans hlam
  have hX := abs_sum_mul_units_le hv σ
  set X := ∑ i, v i * ((σ i : ℤ) : ℝ)
  have hexp : Real.exp (-(2 * Λ * N)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ 2 * Λ * N := by positivity
    linarith)
  split_ifs with h
  · have h0 : 0 ≤ lam * (X - N * s) := hsign _ (by linarith [show s * (N * s) = N * s ^ 2 by ring])
    calc 1 + Real.exp (-(2 * Λ * N)) ≤ Real.exp (Real.log 2) := by
          rw [Real.exp_log two_pos]
          linarith
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  · rw [zero_add]
    refine Real.exp_le_exp.2 ?_
    have h1 : |lam * (X - N * s)| ≤ Λ * (N + N) := by
      rw [abs_mul]
      refine mul_le_mul hlam ((abs_sub _ _).trans (add_le_add hX ?_)) (abs_nonneg _) hΛ
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right N.cast_nonneg hs
    linarith [(abs_le.1 h1).1, Real.log_nonneg one_le_two]

/-- For an activation without a teacher, the mean value of the residual path at the overlap `s` is
the mean value of the path. -/
private theorem integral_stepPathRecursion_extendFieldPath_residual
    {f : Θ → ℝ → ℝ} (hf : Measurable (uncurry f)) {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C) {r : ℕ}
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {q : Fin (r + 1) → ℝ} (hqm : Monotone q) {s : ℝ}
    (hs : s ^ 2 < 1) (q0 : s ^ 2 ≤ q 0) :
    ∫ θ, stepPathRecursion (fun y => f θ.1 (s * θ.2 + √(1 - s ^ 2) * y)) 1 (r + 1)
        cascadePartition[r, ζ] (extendFieldPath fun i => (q i - s ^ 2) / (1 - s ^ 2))
          ∂ν.prod (gaussianReal 0 1) =
      ∫ θ, stepPathRecursion (f θ) 1 (r + 1) cascadePartition[r, ζ] (extendFieldPath q) ∂ν := by
  have hst := isStepPath_extendFieldPath hζ0 hζ1 hmono ((sq_nonneg s).trans q0) hqm
  have hext : extendFieldPath (fun i => (q i - s ^ 2) / (1 - s ^ 2)) =
      fun i => if i = 0 then 0 else (extendFieldPath q i - s ^ 2) / (1 - s ^ 2) := by
    funext i
    simp only [extendFieldPath]
    split_ifs <;> rfl
  have hm := measurable_stepPathRecursion_left (f := fun (θ : Θ × ℝ) y =>
    f θ.1 (s * θ.2 + √(1 - s ^ 2) * y)) (hf.comp (by fun_prop : Measurable fun x : (Θ × ℝ) × ℝ =>
      (x.1.1, s * x.1.2 + √(1 - s ^ 2) * x.2))) 1 (r + 1) cascadePartition[r, ζ]
        (extendFieldPath fun i => (q i - s ^ 2) / (1 - s ^ 2))
  rw [integral_prod _ (.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun θ =>
    abs_stepPathRecursion_le (hf.of_uncurry_left.comp (by fun_prop)) (fun _ => hC _ _) _ _ _ _))]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp only [hext]
  exact integral_stepPathRecursion_residual hf.of_uncurry_left (hC θ) hst hs
    (q0.trans_eq (extendFieldPath_succ q 0).symm)

/-- The logarithm of the sum of the weights of a half-space. -/
private theorem log_sum_halfspaceWeight_mem_Icc {N : ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ) (v : Fin N → ℝ)
    (s : ℝ) : Real.log (∑ σ : Fin N → ℤˣ, halfspaceWeight[N, 2 * Λ, v, s, σ]) ∈
      Icc (N * Real.log 2 - 2 * Λ * N) (N * Real.log 2 + Real.log 2) := by
  have hcard : (#(Finset.univ : Finset (Fin N → ℤˣ)) : ℝ) = 2 ^ N := by simp
  have h1 : Real.exp (-(2 * Λ * N)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  constructor
  · have he : N * Real.log 2 - 2 * Λ * N = Real.log (2 ^ N * Real.exp (-(2 * Λ * N))) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
        sub_eq_add_neg]
    rw [he]
    refine Real.log_le_log (by positivity) (le_trans (by rw [nsmul_eq_mul, hcard])
      (Finset.card_nsmul_le_sum _ _ (Real.exp (-(2 * Λ * N))) fun σ _ => ?_))
    split_ifs <;> linarith
  · rw [← Real.log_pow, ← Real.log_mul (by positivity) two_ne_zero]
    refine Real.log_le_log (Finset.sum_pos (fun σ _ => by positivity) Finset.univ_nonempty)
      ((Finset.sum_le_card_nsmul _ _ 2 fun σ _ => ?_).trans_eq (by rw [nsmul_eq_mul, hcard]))
    split_ifs <;> linarith

/-- **Normalization of the weights** in the mean free energy. -/
private theorem integral_log_sum_mul_exp_eq_log_sum_add {Ω S : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype S] [Nonempty S] {w : S → ℝ}
    (hw : ∀ σ, 0 < w σ) {E : Ω → S → ℝ} (hE : ∀ σ, Integrable (fun x => E x σ) P) :
    ∫ x, Real.log (∑ σ, w σ * Real.exp (E x σ)) ∂P =
      ∫ x, Real.log (∑ σ, w σ / (∑ τ, w τ) * Real.exp (E x σ)) ∂P + Real.log (∑ σ, w σ) := by
  have hW : 0 < ∑ σ, w σ := Finset.sum_pos (fun σ _ => hw σ) Finset.univ_nonempty
  have h := integral_log_sum_exp_add_const (ν := P) (Finset.univ_nonempty (α := S))
    (H := fun x σ => Real.log (w σ / ∑ τ, w τ) + E x σ)
    (fun σ _ => (integrable_const _).add (hE σ)) (Real.log (∑ σ, w σ))
  simp only [Real.exp_add, Real.exp_log hW, Real.exp_log (div_pos (hw _) hW)] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => congrArg Real.log
    (Finset.sum_congr rfl fun σ _ => ?_))
  field_simp

/-- **The model without patterns, for the weights of a half-space.** Let every path `h` have a field
`lam` with `|lam| ≤ Λ` and `ℓ_lam(h) - lam s + ½ ∫₀¹ h q ≤ S`. For the normalized weights of the
half-space, the condition of the comparison argument holds with the number
`S + log 2 - N⁻¹ log W + N⁻¹ log 2`, where `W` is the sum of the weights. -/
private theorem cascadeTruncatedMeanLogPartition_zero_le_of_halfspaceWeight {r N : ℕ} (hN : N ≠ 0)
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {q : Fin (r + 1) → ℝ} {s S Λ : ℝ} (hs : |s| ≤ 1)
    (hΛ : ∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h → ∃ lam : ℝ, |lam| ≤ Λ ∧
      isingFieldFunctionalWithField (r + 1) cascadePartition[r, ζ] (extendFieldPath h) lam -
          lam * s +
        (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
          (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i ≤ S)
    {L : Finset (Fin r → ℕ)} (hL : (fun _ => 0) ∈ L)
    {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]
    {U : (Fin N → ℤˣ) → 𝒳 → ℝ} (hU : ∀ σ, Measurable (U σ)) {C : ℝ≥0} (hC : ∀ σ y, |U σ y| ≤ C)
    {v : Fin N → ℝ} (hv : ∑ i, v i ^ 2 ≤ N) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) :
    cascadeTruncatedMeanLogPartition ρ ζ L U (fun σ => halfspaceWeight[N, 2 * Λ, v, s, σ] /
        ∑ τ : Fin N → ℤˣ, halfspaceWeight[N, 2 * Λ, v, s, τ]) b 0 h 0 ≤
      N * (S + (Real.log 2 - (N : ℝ)⁻¹ * Real.log (∑ τ : Fin N → ℤˣ,
          halfspaceWeight[N, 2 * Λ, v, s, τ]) + (N : ℝ)⁻¹ * Real.log 2) -
        (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
          (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i) +
      ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) := by
  have hw (σ : Fin N → ℤˣ) : 0 < halfspaceWeight[N, 2 * Λ, v, s, σ] := by positivity
  have hW : 0 < ∑ τ : Fin N → ℤˣ, halfspaceWeight[N, 2 * Λ, v, s, τ] :=
    Finset.sum_pos (fun σ _ => hw σ) Finset.univ_nonempty
  set W := ∑ τ : Fin N → ℤˣ, halfspaceWeight[N, 2 * Λ, v, s, τ] with hWdef
  have hN1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  obtain ⟨lam₀, hlam₀, hle₀⟩ := hΛ h h0 hm
  obtain ⟨lam, hlam, hsign, hle⟩ := exists_isingFieldFunctionalWithField_sub_le (r + 1)
    cascadePartition[r, ζ] (extendFieldPath h) lam₀ s
  refine (cascadeTruncatedMeanLogPartition_zero_le_of_le_exp_mul_dotProduct hN hζ0 hζ1 hmono hL
    hU hC ⟨fun σ => div_pos (hw σ) hW, by rw [← Finset.sum_div, ← hWdef, div_self hW.ne']⟩ hv
    (c := Real.log 2 - lam * (N * s) - Real.log W) (lam := lam) (fun σ => ?_) hb hb0 h0 hm).trans ?_
  · rw [sub_add_eq_add_sub, Real.exp_sub, Real.exp_log hW]
    exact div_le_div_of_nonneg_right (halfspaceWeight_le_exp hv hs (hlam.trans hlam₀) hsign σ) hW.le
  · have h1 := mul_le_mul_of_nonneg_left ((add_le_add_left hle _).trans hle₀) N.cast_nonneg (α := ℝ)
    have h2 : N * ((N : ℝ)⁻¹ * Real.log W) = Real.log W := mul_inv_cancel_left₀ hN1 _
    have h3 : N * ((N : ℝ)⁻¹ * Real.log 2) = Real.log 2 := mul_inv_cancel_left₀ hN1 _
    gcongr
    linarith

/-- **The upper bound for the configurations in a half-space.** Let `f` be a bounded activation
function without a teacher, and `s ∈ (-1, 1)`. There is `K` such that for all vectors `v N` with
`∑ i, v N i ^ 2 ≤ N`: give the weight `1 + exp (-K N)` to the configurations `σ` with
`s (v · σ) ≥ N s²`, and the weight `exp (-K N)` to the other ones. Then the mean free energy per
spin is eventually at most `log 2` plus the variational value `teacherParisiValue` at the overlap
`s`, plus `η`. -/
private theorem exists_eventually_integral_log_sum_halfspace_le {f : Θ → ℝ → ℝ}
    (hf : Measurable (uncurry f)) {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C) {α : ℝ} (hα : 0 < α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {s : ℝ} (hs : s ^ 2 < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, ∀ v : ∀ N, Fin N → ℝ, (∀ N, ∑ i, v N i ^ 2 ≤ N) → ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, Real.log (∑ σ : Fin N → ℤˣ, halfspaceWeight[N, K, v N, s, σ] *
          Real.exp (∑ a : Fin (M N), typedEnergy[N, f] σ (x a)))
        ∂patternSeqLaw[typedPatternLaw[ν, N]] ≤
          Real.log 2 + teacherParisiValue ν (fun θ _ y => f θ y) α s + η := by
  have hs1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one s).1 hs)
  obtain ⟨r, ζ, q, S, hζ0, hζ1, hmono, q0, hqm, hql, hS, hval⟩ :=
    exists_cascadePartition_add_le_teacherParisiValue (ν := ν) (f := fun θ _ y => f θ y)
      (hf.comp (by fun_prop : Measurable fun x : Θ × ℝ × ℝ => (x.1, x.2.2)))
      (fun θ _ y => hC θ y) hs α (half_pos hη)
  rw [integral_stepPathRecursion_extendFieldPath_residual hf hC hζ0 hζ1 hmono hqm hs q0] at hval
  obtain ⟨Λ, hΛ⟩ := exists_abs_le_isingFieldFunctionalWithField_add_le hζ0 hζ1 hmono
    ((sq_nonneg s).trans q0) hqm hql hs1 hS
  have hΛ0 : 0 ≤ Λ := by
    obtain ⟨lam, h, -⟩ := hΛ 0 le_rfl fun _ _ _ => le_rfl
    exact (abs_nonneg _).trans h
  refine ⟨2 * Λ, fun v hv => ?_⟩
  have hw N (σ : Fin N → ℤˣ) : 0 < halfspaceWeight[N, 2 * Λ, v N, s, σ] := by positivity
  have hW N : 0 < ∑ σ : Fin N → ℤˣ, halfspaceWeight[N, 2 * Λ, v N, s, σ] :=
    Finset.sum_pos (fun σ _ => hw N σ) Finset.univ_nonempty
  -- the comparison argument, uniformly in the number that bounds the model without patterns
  have hmain := eventually_forall_mem_Icc_le_add (fun N S₁ S₂ h12 hN L hL b hb hb0 h h0 hm =>
      (hN L hL b hb hb0 h h0 hm).trans (by gcongr))
    (fun S' η' hη' => (eventually_integral_log_sum_mul_exp_le_cascade_stepPath (ν := ν) hζ0 hζ1
      hmono ((sq_nonneg s).trans q0) hqm hql hf hC (m₀ := fun N σ =>
        halfspaceWeight[N, 2 * Λ, v N, s, σ] / ∑ τ : Fin N → ℤˣ,
          halfspaceWeight[N, 2 * Λ, v N, s, τ]) (fun N => ⟨fun σ => div_pos (hw N σ) (hW N), by
        rw [← Finset.sum_div, div_self (hW N).ne']⟩) hα hM S' hη').mono fun N hN h =>
          sub_le_iff_le_add'.2 ((hN h).trans_eq (add_assoc _ _ _)))
      S (S + 2 * Λ + Real.log 2) (by positivity : 0 < η / 4)
  filter_upwards [hmain, eventually_ne_atTop 0, (tendsto_natCast_atTop_atTop (R :=
    ℝ)).inv_tendsto_atTop.mul_const (Real.log 2) |>.eventually (ge_mem_nhds
      (by linarith : 0 * Real.log 2 < η / 4))] with N hN hN0 hsmall
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  obtain ⟨hd2, hd1⟩ := log_sum_halfspaceWeight_mem_Icc hΛ0 (v N) s
  replace hd1 := (inv_mul_le_iff₀ hNpos).2 (hd1.trans_eq (by
    rw [mul_add, mul_inv_cancel_left₀ hNpos.ne'] :
      _ = N * (Real.log 2 + (N : ℝ)⁻¹ * Real.log 2)))
  replace hd2 := (le_inv_mul_iff₀ hNpos).2 ((by ring :
    N * (Real.log 2 - 2 * Λ) = _).trans_le hd2)
  have h2N : (N : ℝ)⁻¹ * Real.log 2 ≤ Real.log 2 := mul_le_of_le_one_left
    (Real.log_pos one_lt_two).le (inv_le_one_of_one_le₀
      (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hN0)))
  have hbound := hN _ ⟨by linarith, by linarith⟩ fun L hL b hb hb0 h h0 hm =>
    cascadeTruncatedMeanLogPartition_zero_le_of_halfspaceWeight hN0 hζ0 hζ1 hmono
      (abs_le.2 ⟨hs1.1.le, hs1.2.le⟩) hΛ hL (fun σ => measurable_typedEnergy hf σ)
        (fun _ _ => hC _ _) (hv N) hb hb0 h0 hm
  have hnorm := integral_log_sum_mul_exp_eq_log_sum_add
    (P := patternSeqLaw[typedPatternLaw[ν, N]]) (hw N)
    (E := fun x σ => ∑ a : Fin (M N), typedEnergy[N, f] σ (x a)) fun σ =>
      integrable_finsetSum _ fun a _ => .of_bound ((measurable_typedEnergy hf σ).comp
        (measurable_pi_apply _)).aestronglyMeasurable C (ae_of_all _ fun x => hC _ _)
  rw [hnorm, mul_add]
  simp only [Pi.inv_apply] at hsmall
  linarith

/-- **Finitely many half-spaces are sufficient.** For a continuous function `g` on `[-1, 1]` there
are finitely many points `s ∈ (-1, 1)` such that every `R ∈ [-1, 1]` satisfies `s² ≤ s R` and
`g R ≤ g s + ε` for one of them. -/
private theorem exists_finset_sq_le_mul_and_le_add {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset ℝ, (∀ s ∈ T, s ^ 2 < 1) ∧
      ∀ R ∈ Icc (-1 : ℝ) 1, ∃ s ∈ T, s ^ 2 ≤ s * R ∧ g R ≤ g s + ε := by
  refine isCompact_Icc.induction_on (p := fun t => ∃ T : Finset ℝ, (∀ s ∈ T, s ^ 2 < 1) ∧
    ∀ R ∈ t, ∃ s ∈ T, s ^ 2 ≤ s * R ∧ g R ≤ g s + ε) ⟨∅, by simp, by simp⟩
    (fun t t' h ⟨T, h1, h2⟩ => ⟨T, h1, fun R hR => h2 R (h hR)⟩)
    (fun t t' ⟨T, h1, h2⟩ ⟨T', h1', h2'⟩ => ⟨T ∪ T', fun s hs =>
      (Finset.mem_union.1 hs).elim (h1 s) (h1' s), fun R hR => ?_⟩) fun R₀ hR₀ => ?_
  · rcases hR with hR | hR
    · obtain ⟨s, hs, h⟩ := h2 R hR
      exact ⟨s, Finset.mem_union_left _ hs, h⟩
    · obtain ⟨s, hs, h⟩ := h2' R hR
      exact ⟨s, Finset.mem_union_right _ hs, h⟩
  -- a point `s` slightly closer to `0` than `R₀`
  obtain ⟨s, hs1, hs, hsg⟩ : ∃ s : ℝ, s ^ 2 < 1 ∧ (∀ᶠ R in 𝓝[Icc (-1) 1] R₀, s ^ 2 ≤ s * R) ∧
      g R₀ < g s + ε := by
    rcases eq_or_ne R₀ 0 with rfl | h0
    · exact ⟨0, by simp, by simp, by linarith⟩
    have hR1 : |R₀| ≤ 1 := abs_le.2 hR₀
    have hlim : Tendsto (fun c : ℝ => g (c * R₀)) (𝓝[<] 1) (𝓝 (g R₀)) := by
      refine (hg R₀ hR₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun c : ℝ => c * R₀) (𝓝 1) (𝓝 (1 * R₀)) := tendsto_id.mul_const R₀
        rw [one_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c hc
        refine abs_le.1 ?_
        rw [abs_mul, abs_of_pos hc.1]
        exact (mul_le_of_le_one_right hc.1.le hR1).trans hc.2.le
    obtain ⟨c, hcg, hc⟩ := ((hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))).and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
    have hsq : 0 < R₀ ^ 2 := by positivity
    refine ⟨c * R₀, ?_, ?_, by linarith⟩
    · rw [sq_lt_one_iff_abs_lt_one, abs_mul, abs_of_pos hc.1]
      exact (mul_le_of_le_one_right hc.1.le hR1).trans_lt hc.2
    · have h1 : (c * R₀) ^ 2 < c * R₀ * R₀ := by
        have := mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right hc.1 hc.2) hsq
        linarith
      exact nhdsWithin_le_nhds (((continuous_const_mul (c * R₀)).tendsto R₀).eventually
        (lt_mem_nhds h1) |>.mono fun _ h => h.le)
  refine ⟨_, hs.and ((hg R₀ hR₀).eventually (gt_mem_nhds hsg)), {s}, by simpa using hs1,
    fun R hR => ⟨s, Finset.mem_singleton_self s, hR.1, hR.2.le⟩⟩

/-- Every configuration lies in one of the half-spaces of `exists_finset_sq_le_mul_and_le_add`. -/
private theorem exists_le_log_halfspaceWeight_add {N : ℕ} (hN : N ≠ 0) {v : Fin N → ℝ}
    (hv : ∑ i, v i ^ 2 ≤ N) {g : ℝ → ℝ} {ε : ℝ} {T : Finset ℝ}
    (hT : ∀ R ∈ Icc (-1 : ℝ) 1, ∃ s ∈ T, s ^ 2 ≤ s * R ∧ g R ≤ g s + ε) (K : T → ℝ)
    (σ : Fin N → ℤˣ) : ∃ s : T, N * g ((N : ℝ)⁻¹ * ∑ i, v i * ((σ i : ℤ) : ℝ)) ≤
      Real.log halfspaceWeight[N, K s, v, s.val, σ] + N * g s.val + N * ε := by
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hR : (N : ℝ)⁻¹ * ∑ i, v i * ((σ i : ℤ) : ℝ) ∈ Icc (-1 : ℝ) 1 := by
    refine abs_le.1 ?_
    rw [abs_mul, abs_of_pos (inv_pos.2 hN1), inv_mul_le_iff₀ hN1, mul_one]
    exact abs_sum_mul_units_le hv σ
  obtain ⟨s, hsT, hs, hgs⟩ := hT _ hR
  refine ⟨⟨s, hsT⟩, ?_⟩
  have hin : N * s ^ 2 ≤ s * ∑ i, v i * ((σ i : ℤ) : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hs hN1.le).trans_eq ?_
    rw [mul_left_comm s, mul_inv_cancel_left₀ hN1.ne']
  have hlog0 : 0 ≤ Real.log halfspaceWeight[N, K ⟨s, hsT⟩, v, s, σ] := by
    rw [ite_eq_left hin]
    exact Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le)
  linarith [mul_le_mul_of_nonneg_left hgs hN1.le]

/-- The bound for a half-space, with finitely many patterns and the weights in the exponent. -/
private theorem exists_eventually_integral_log_sum_exp_halfspace_le {f : Θ → ℝ → ℝ}
    (hf : Measurable (uncurry f)) {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C) {α : ℝ} (hα : 0 < α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {s : ℝ} (hs : s ^ 2 < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, ∀ v : ∀ N, Fin N → ℝ, (∀ N, ∑ i, v N i ^ 2 ≤ N) → ∀ᶠ N : ℕ in atTop, ∀ c : ℝ,
      ∫ x, Real.log (∑ σ : Fin N → ℤˣ, Real.exp (Real.log halfspaceWeight[N, K, v N, s, σ] + c +
        ∑ a : Fin (M N), typedEnergy[N, f] σ (x a)))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) ≤
        N * (Real.log 2 + teacherParisiValue ν (fun θ _ y => f θ y) α s + η) + c := by
  obtain ⟨K, hK⟩ := exists_eventually_integral_log_sum_halfspace_le (ν := ν) hf hC hα hM hs hη
  refine ⟨K, fun v hv => ?_⟩
  filter_upwards [hK v hv, eventually_ne_atTop 0] with N hN hN0 c
  rw [inv_mul_le_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0))] at hN
  have hpos (σ : Fin N → ℤˣ) : 0 < halfspaceWeight[N, K, v N, s, σ] := by positivity
  have hE (σ : Fin N → ℤˣ) (a : Fin (M N)) : Measurable
      fun x : Fin (M N) → Θ × (Fin N → ℝ) => typedEnergy[N, f] σ (x a) :=
    (measurable_typedEnergy hf σ).comp (measurable_pi_apply a)
  have hshift := integral_log_sum_exp_add_const
    (ν := Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])
    (Finset.univ_nonempty (α := Fin N → ℤˣ)) (H := fun x σ =>
      Real.log halfspaceWeight[N, K, v N, s, σ] + ∑ a : Fin (M N), typedEnergy[N, f] σ (x a))
      (fun σ _ => (integrable_const _).add (integrable_finsetSum _ fun a _ =>
        .of_bound (hE σ a).aestronglyMeasurable C (ae_of_all _ fun x => hC _ _))) c
  simp only [add_right_comm _ c]
  rw [hshift]
  refine add_le_add_left (le_of_eq_of_le ?_ hN) c
  have hres := TauCeti.measurePreserving_infinitePi_pi_comp_of_injective
    (fun _ : ℕ => typedPatternLaw[ν, N]) (Fin.val_injective (n := M N))
  have hmp := hres.integral_comp_of_aestronglyMeasurable
      (g := fun x => Real.log (∑ σ : Fin N → ℤˣ, halfspaceWeight[N, K, v N, s, σ] *
        Real.exp (∑ a : Fin (M N), typedEnergy[N, f] σ (x a))))
      (Finset.measurable_sum _ fun σ _ =>
        ((Finset.measurable_sum _ fun a _ => hE σ a).exp.const_mul _)).log.aestronglyMeasurable
  simp only [Real.exp_add, Real.exp_log (hpos _)]
  exact hmp.symm

/-- **The upper bound with an energy of the overlap with a vector.** Let `f` be a bounded activation
function without a teacher, `M N / N → α > 0`, and let `g` be continuous on `[-1, 1]`. Let `B` be a
number with `teacherParisiValue ν f α s + g s ≤ B` for every `s ∈ (-1, 1)`. The energy of `σ` is the
energy of the `M N` patterns plus `N g (N⁻¹ ∑ i, v i σ i)`. Then for every `η > 0` the mean free
energy per spin is eventually at most `B + η`, uniformly over all vectors `v` with
`∑ i, v i ^ 2 ≤ N`. The number `B` is the one for `v = 1`. -/
theorem eventually_forall_integral_log_sum_exp_add_vector_overlap_le {f : Θ → ℝ → ℝ}
    (hf : Measurable (uncurry f)) {C : ℝ≥0} (hC : ∀ θ y, |f θ y| ≤ C) {α : ℝ} (hα : 0 < α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) {B : ℝ}
    (hB : ∀ s ∈ Ioo (-1 : ℝ) 1, teacherParisiValue ν (fun θ _ y => f θ y) α s + g s ≤ B)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ v : Fin N → ℝ, ∑ i, v i ^ 2 ≤ N →
      (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * g ((N : ℝ)⁻¹ * ∑ i, v i * ((σ i : ℤ) : ℝ)) +
          ∑ a, typedEnergy[N, f] σ (x a)))
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) ≤ B + η := by
  -- it is enough to consider one vector for every `N`
  have (N : ℕ) : Nonempty {v : Fin N → ℝ // ∑ i, v i ^ 2 ≤ N} := ⟨⟨0, by simp⟩⟩
  refine (eventually_forall_of_forall_choice
    (A := fun N : ℕ => {v : Fin N → ℝ // ∑ i, v i ^ 2 ≤ N}) (P := fun N v =>
      (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
        Real.exp (N * g ((N : ℝ)⁻¹ * ∑ i, v.val i * ((σ i : ℤ) : ℝ)) +
          ∑ a, typedEnergy[N, f] σ (x a)))
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N]) ≤ B + η) fun u => ?_).mono
          fun N h v hv => h ⟨v, hv⟩
  let v (N : ℕ) : Fin N → ℝ := (u N).val
  have hv N : ∑ i, v N i ^ 2 ≤ N := (u N).property
  obtain ⟨T, hT1, hT⟩ := exists_finset_sq_le_mul_and_le_add hg (by positivity : 0 < η / 4)
  have hTne : Nonempty T := let ⟨s, hs, _⟩ := hT 0 (by simp); ⟨⟨s, hs⟩⟩
  choose K hK using fun s : T => exists_eventually_integral_log_sum_exp_halfspace_le (ν := ν) hf hC
    hα hM (hT1 s.val s.property) (by positivity : 0 < η / 4)
  have hall := eventually_all.2 fun s : T => hK s v hv
  have hlog : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (Fintype.card T)) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const
      (Real.log (Fintype.card T))
  obtain ⟨t, ht0, ht1, ht⟩ := exists_eventually_div_add_mul_div_lt hlog
    (hM.mul_const ((C : ℝ) ^ 2)) (by positivity : 0 < η / 4)
  filter_upwards [hall, ht, eventually_ne_atTop 0] with N hN htN hN0
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  have h2 := integral_log_sum_exp_add_sum_le_of_cover (S := Fin N → ℤˣ)
    (μ := fun _ : Fin (M N) => typedPatternLaw[ν, N]) (g := fun _ => typedEnergy[N, f])
    (C := fun _ => (C : ℝ)) (v := M N * C ^ 2) (fun _ σ => measurable_typedEnergy hf σ)
    (fun _ _ _ => hC _ _) (by simp) (h' := fun (s : T) σ =>
      Real.log halfspaceWeight[N, K s, v N, s.val, σ] + (N * g s.val + N * (η / 4)))
    (fun σ => (exists_le_log_halfspaceWeight_add hN0 (hv N) hT K σ).imp fun _ h =>
      h.trans_eq (add_assoc _ _ _)) (B := N * (Real.log 2 + B + η / 2)) (fun s => by
        have hBs := mul_le_mul_of_nonneg_left
          (hB s.val (abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (hT1 _ s.property)))) hN1.le
        linarith [hN s (N * g s.val + N * (η / 4))]) ht0 ht1
  have h4 := mul_le_mul_of_nonneg_left htN.le hN1.le
  have h5 : (N : ℝ) * ((N : ℝ)⁻¹ * Real.log (Fintype.card T) / t + (M N : ℝ) / N * C ^ 2 * t / 2) =
      Real.log (Fintype.card T) / t + M N * C ^ 2 * t / 2 := by field_simp
  have h6 := integral_log_sum_exp_add_const
    (ν := Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])
    (Finset.univ_nonempty (α := Fin N → ℤˣ)) (H := fun x σ =>
      N * g ((N : ℝ)⁻¹ * ∑ i, v N i * ((σ i : ℤ) : ℝ)) + ∑ a, typedEnergy[N, f] σ (x a))
      (fun σ _ => (integrable_and_integral_add_sum_eval (fun _ σ => measurable_typedEnergy hf σ)
        (C := fun _ => (C : ℝ)) (fun _ _ _ => hC _ _) (fun σ => N * g ((N : ℝ)⁻¹ *
          ∑ i, v N i * ((σ i : ℤ) : ℝ))) σ).1) (-Real.log (2 ^ N))
  simp only [Real.exp_add _ (-Real.log (2 ^ N)), Real.exp_neg,
    Real.exp_log (by positivity : (0 : ℝ) < 2 ^ N), mul_comm _ ((2 : ℝ) ^ N)⁻¹,
    ← Finset.mul_sum] at h6
  rw [h6, inv_mul_le_iff₀ hN1, Real.log_pow]
  rw [h5] at h4
  push_cast at h2
  linarith [mul_pos hN1 hη]

end SpinGlasses
