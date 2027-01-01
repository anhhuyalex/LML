/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
import LeanMachineLearning.ForMathlib.Analysis.Convex.Legendre
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
import LeanMachineLearning.ForMathlib.Probability.Moments.BernsteinMomentEntropy
import LeanMachineLearning.ForMathlib.Probability.Moments.HerbstComparison
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Algebra.Order.BigOperators.BoundedDifferences
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Concentration.EntropyMethod.ModifiedLogSobolev
import TauCeti.Probability.Moments.Basic

/-!
# Functions of independent variables with sub-gamma increments

Bernstein's inequality says that a sum of independent centered variables with the moment bounds
`∑ i, 𝔼 |X i| ^ q ≤ q! v c ^ (q - 2) / 2` is sub-gamma with the variance factor `v` and the scale
parameter `c`. The entropy method gives the same bound for every function `f` of independent
variables whose increment in the coordinate `i` is at most `V i`, with the same moment bounds for
the functions `V i`. Examples are convex Lipschitz functions of a sum of independent centered
vectors of a Banach space, such as the norm, and suprema of weighted sums of independent centered
variables.

## Main results

* `ProbabilityTheory.hasSubgammaMGF_sub_integral_of_abs_sub_le`: general functions.
* `ConvexOn.hasSubgammaMGF_comp_sum_sub_integral`: convex functions of a sum of vectors.
* `ProbabilityTheory.hasSubgammaMGF_iSup_sum_mul_sub_integral`: suprema of weighted sums.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 12.5.
* O. Bousquet, *A Bennett concentration inequality and its application to suprema of empirical
  processes*, Comptes Rendus de l'Académie des Sciences de Paris 334 (2002), 495-500, for bounded
  variables.
-/

public section

open Function MeasureTheory Set Real TauCeti
open scoped ENNReal NNReal Nat

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} {f : (∀ i, α i) → ℝ}
  {g : ι → (∀ i, α i) → ℝ} {V : ∀ i, α i → ℝ} {v c : ℝ≥0} {t : ℝ}

/-- Let `g i` be independent of the coordinate `i`, and let `|f - g i|` be at most a function `V i`
of this coordinate. Then `f x` and `f y` differ by at most the sum of all `V i (x i) + V i (y i)`.
-/
theorem abs_sub_le_sum_add_sum_of_abs_sub_le (hgi : ∀ i x y, g i (update x i y) = g i x)
    (hfg : ∀ i x, |f x - g i x| ≤ V i (x i)) (x y : ∀ i, α i) :
    |f x - f y| ≤ ∑ i, (V i (x i) + V i (y i)) := by
  have hV (i : ι) (z : α i) : 0 ≤ V i z := by
    simpa using (abs_nonneg _).trans (hfg i (update x i z))
  have h := abs_sub_le_of_bounded_differences (fun i ↦ V i (x i) + V i (y i))
    (fun b : ι → Bool ↦ f fun i ↦ if b i then x i else y i) (fun i b b' hb ↦ ?_)
    (fun _ ↦ true) (fun _ ↦ false)
  · simpa using h
  set p : ∀ i, α i := fun i ↦ if b i then x i else y i
  set q : ∀ i, α i := fun i ↦ if b' i then x i else y i
  rcases Bool.eq_or_eq_not (b i) (b' i) with hi | hi
  · have hpq : p = q := funext fun j ↦ by
      rcases eq_or_ne j i with rfl | hj
      · simp only [p, q, hi]
      · simp only [p, q, hb j hj]
    rw [hpq, sub_self, abs_zero]
    exact add_nonneg (hV i _) (hV i _)
  · have hpq : g i p = g i q := by
      rw [← hgi i q (p i)]
      congr 1
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp only [update_of_ne hj, p, q, hb j hj]
    have h1 := hfg i p
    have h2 := hfg i q
    rw [hpq] at h1
    have h3 := abs_sub_le (f p) (g i q) (f q)
    rw [abs_sub_comm (g i q)] at h3
    have h4 : V i (p i) + V i (q i) = V i (x i) + V i (y i) := by
      cases hbi : b i <;> simp_all [p, q, add_comm]
    linarith

variable [∀ i, MeasurableSpace (α i)] {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)]

/-- The term of the coordinate `i` in the modified logarithmic Sobolev inequality. -/
private theorem lintegral_exp_mul_phi_le (hf : Measurable f) (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i x y, g i (update x i y) = g i x) (hfg : ∀ i x, |f x - g i x| ≤ V i (x i))
    (ht : 0 ≤ t) (i : ι) (hge : ∫⁻ x, ENNReal.ofReal (exp (t * g i x)) ∂Measure.pi P ≤
      ENNReal.ofReal (mgf f (Measure.pi P) t)) :
    ∫⁻ x, ENNReal.ofReal (exp (t * f x) * (exp (-(t * (f x - g i x))) + t * (f x - g i x) - 1))
      ∂Measure.pi P ≤ (∫⁻ y, ENNReal.ofReal (t * V i y * exp (t * V i y) - exp (t * V i y) + 1)
        ∂P i) * ENNReal.ofReal (mgf f (Measure.pi P) t) := by
  have hF : Measurable fun x ↦ ENNReal.ofReal (exp (t * f x) *
      (exp (-(t * (f x - g i x))) + t * (f x - g i x) - 1)) := by
    have := hg i
    fun_prop
  have hup := measurePreserving_update_prod_pi P i
  have hF' := hF.comp hup.measurable
  simp only [Function.comp_def] at hF'
  rw [← hup.lintegral_comp hF, lintegral_prod _ hF'.aemeasurable]
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (t * f (update x i y)) *
        (exp (-(t * (f (update x i y) - g i (update x i y)))) +
          t * (f (update x i y) - g i (update x i y)) - 1)) ∂P i ∂Measure.pi P
    _ ≤ ∫⁻ x, ENNReal.ofReal (exp (t * g i x)) * (∫⁻ y, ENNReal.ofReal
          (t * V i y * exp (t * V i y) - exp (t * V i y) + 1) ∂P i) ∂Measure.pi P := by
        refine lintegral_mono fun x ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y ↦ ?_
        rw [← ENNReal.ofReal_mul (exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hfg i (update x i y)
        rw [hgi, update_self] at h1
        have h2 := mul_exp_sub_exp_add_one_le_of_abs_le
          (a := t * (f (update x i y) - g i x)) (b := t * V i y)
          (by rw [abs_mul, abs_of_nonneg ht]; exact mul_le_mul_of_nonneg_left h1 ht)
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 (exp_pos (t * g i x)).le)
        have h3 : exp (t * f (update x i y)) =
            exp (t * g i x) * exp (t * (f (update x i y) - g i x)) := by
          rw [← exp_add]; ring_nf
        rw [hgi, h3, exp_neg]
        field_simp
        ring
    _ ≤ _ := by
        rw [lintegral_mul_const _ (by have := hg i; fun_prop), mul_comm]
        gcongr

/-- Exponential moments of `f` from those of the functions `V i` that bound its increments. -/
theorem integrable_exp_mul_of_abs_sub_update_le (hf : Measurable f)
    (hgi : ∀ i x y, g i (update x i y) = g i x) (hfg : ∀ i x, |f x - g i x| ≤ V i (x i))
    (hVi : ∀ i, Integrable (fun y ↦ exp (|t| * V i y)) (P i)) :
    Integrable (fun x ↦ exp (t * f x)) (Measure.pi P) := by
  have hne (i : ι) : Nonempty (α i) := (P i).nonempty_of_neZero
  let y : ∀ i, α i := fun i ↦ (hne i).some
  have h := (Integrable.fintype_prod_dep hVi).const_mul
    (exp (t * f y) * exp (|t| * ∑ i, V i (y i)))
  refine h.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_sum, ← exp_add, ← exp_add, exp_le_exp,
    ← Finset.mul_sum]
  have h1 := abs_sub_le_sum_add_sum_of_abs_sub_le hgi hfg x y
  rw [Finset.sum_add_distrib] at h1
  have h2 := (le_abs_self (t * (f x - f y))).trans_eq (abs_mul _ _)
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
  linarith

/-- By Jensen's inequality, `g i` has a smaller exponential moment than `f`. -/
private theorem lintegral_exp_mul_le_ofReal_mgf (hf : Measurable f)
    (hgi : ∀ i x y, g i (update x i y) = g i x) (hfg : ∀ i x, |f x - g i x| ≤ V i (x i))
    (hgf : ∀ i x, g i x ≤ ∫ y, f (update x i y) ∂P i) (ht : 0 < t) (i : ι)
    (hVi : Integrable (fun y ↦ exp (t * V i y)) (P i))
    (hfe : Integrable (fun x ↦ exp (t * f x)) (Measure.pi P)) :
    ∫⁻ x, ENNReal.ofReal (exp (t * g i x)) ∂Measure.pi P ≤
      ENNReal.ofReal (mgf f (Measure.pi P) t) := by
  have hup := measurePreserving_update_prod_pi P i
  have hm : Measurable fun x ↦ ENNReal.ofReal (exp (t * f x)) := by fun_prop
  have hm' := hm.comp hup.measurable
  simp only [Function.comp_def] at hm'
  rw [mgf, ofReal_integral_eq_lintegral_ofReal hfe (.of_forall fun _ ↦ (exp_pos _).le),
    ← hup.lintegral_comp hm, lintegral_prod _ hm'.aemeasurable]
  refine lintegral_mono fun x ↦ ?_
  have hfx : Measurable fun y ↦ f (update x i y) := hf.comp (measurable_update x)
  have hdiff (y : α i) : |f (update x i y) - g i x| ≤ V i y := by
    simpa [hgi] using hfg i (update x i y)
  have hi : Integrable (fun y ↦ f (update x i y)) (P i) := by
    refine ((hVi.const_mul t⁻¹).add (integrable_const |g i x|)).mono' hfx.aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    have h1 := abs_sub_abs_le_abs_sub (f (update x i y)) (g i x)
    have h2 : V i y ≤ t⁻¹ * exp (t * V i y) := by
      rw [le_inv_mul_iff₀ ht]
      linarith [add_one_le_exp (t * V i y)]
    rw [Real.norm_eq_abs, Pi.add_apply]
    linarith [hdiff y]
  have hi' : Integrable (fun y ↦ exp (t * f (update x i y))) (P i) := by
    refine (hVi.const_mul (exp (t * g i x))).mono' (hfx.const_mul t).exp.aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [(le_abs_self _).trans (hdiff y)]) ht.le
  dsimp only
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (.of_forall fun _ ↦ (exp_pos _).le)]
  exact ENNReal.ofReal_le_ofReal ((exp_le_exp.2 (mul_le_mul_of_nonneg_left (hgf i x) ht.le)).trans
    (exp_mul_integral_le_mgf hi hi'))

/-- **Bernstein's inequality for functions of independent variables.** Let `g i` be independent of
the coordinate `i`, let `|f - g i| ≤ V i` for a function `V i` of this coordinate, and let the mean
of `f` in the coordinate `i` be at least `g i`. If `∑ i, 𝔼 (V i) ^ q ≤ q! v c ^ (q - 2) / 2` for all
`q ≥ 2`, then `f` minus its mean is sub-gamma on the right with the variance factor `v` and the
scale parameter `c`, as a sum of independent variables with these moments. -/
theorem hasSubgammaMGF_sub_integral_of_abs_sub_le (hf : Measurable f) (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i x y, g i (update x i y) = g i x) (hfg : ∀ i x, |f x - g i x| ≤ V i (x i))
    (hgf : ∀ i x, g i x ≤ ∫ y, f (update x i y) ∂P i) (hV : ∀ i, Measurable (V i))
    (hq : ∀ q : ℕ, 2 ≤ q → ∑ i, ∫⁻ y, ENNReal.ofReal (V i y ^ q) ∂P i ≤
      ENNReal.ofReal (q ! * v * c ^ (q - 2) / 2)) :
    HasSubgammaMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi P) v c (Measure.pi P) := by
  have hne (i : ι) : Nonempty (α i) := (P i).nonempty_of_neZero
  have hV0 (i : ι) (z : α i) : 0 ≤ V i z := by
    simpa using (abs_nonneg _).trans (hfg i (update (fun i ↦ (hne i).some) i z))
  have hVe (i : ι) {t : ℝ} (ht : 0 ≤ t) (hct : c * t < 1) :
      Integrable (fun y ↦ exp (t * V i y)) (P i) :=
    integrable_exp_mul_of_moment_le (hV i).aemeasurable (.of_forall (hV0 i))
      (fun q h2 ↦ (Finset.single_le_sum (f := fun i ↦ ∫⁻ y, ENNReal.ofReal (V i y ^ q) ∂P i)
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans (hq q h2)) ht hct
  have hsub : {t : ℝ | c * |t| < 1} ⊆ integrableExpSet f (Measure.pi P) := fun t hct ↦
    integrable_exp_mul_of_abs_sub_update_le hf hgi hfg fun i ↦ hVe i (abs_nonneg t) hct
  have hint {t : ℝ} (hct : c * |t| < 1) : t ∈ interior (integrableExpSet f (Measure.pi P)) :=
    interior_maximal hsub (isOpen_lt (by fun_prop) continuous_const) hct
  have hent {t : ℝ} (ht : 0 < t) (hct : c * t < 1) :
      (Measure.pi P).entropy (fun x ↦ exp (t * f x)) ≤
        t ^ 2 / (2 * (1 - c * t) ^ 2) * ∫ x, (0 * f x + v) * exp (t * f x) ∂Measure.pi P := by
    have hct' : c * |t| < 1 := by rwa [abs_of_pos ht]
    have h1 := (entropy_exp_le_sum_lintegral (P := P) hf hg hgi (by
        simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet (hint hct') 1)).trans
      (Finset.sum_le_sum fun i _ ↦ lintegral_exp_mul_phi_le hf hg hgi hfg ht.le i
        (lintegral_exp_mul_le_ofReal_mgf hf hgi hfg hgf ht i (hVe i ht.le hct)
          (hsub hct')))
    rw [← Finset.sum_mul] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_right (sum_lintegral_mul_exp_sub_exp_add_one_le
      (s := Finset.univ) (fun i _ ↦ (hV i).aemeasurable) (fun i _ ↦ .of_forall (hV0 i)) hq ht.le
      hct) zero_le)
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (by positivity) mgf_nonneg)] at h2
    refine h2.trans_eq ?_
    simp only [zero_mul, zero_add, integral_const_mul, mgf]
    ring
  rw [hasSubgammaMGF_iff]
  intro t ht hct
  have hct' : c * |t| < 1 := by rwa [abs_of_nonneg ht]
  refine ⟨integrable_exp_mul_sub_const_iff.2 (hsub hct'), ?_⟩
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hlt {s : ℝ} (hs : s ∈ Ioo 0 t) : 0 < 1 - c * s := by
    linarith [mul_le_mul_of_nonneg_left hs.2.le c.coe_nonneg]
  have h := cgf_le_sq_div_of_entropy_le_mul_integral_affine_mul
    (integrable_of_mem_interior_integrableExpSet (hint (by simp))) ht (hsub hct') (a := 0) (b := v)
    c.coe_nonneg hct (fun s hs ↦ by linarith [hlt hs]) (.of_forall fun x ↦ by simp)
    (ρ := fun s ↦ s ^ 2 / (2 * (1 - c * s) ^ 2)) (fun s hs ↦ ?_)
    fun s hs ↦ hent hs.1 (sub_pos.1 (hlt hs))
  · rw [mgf_sub_const, ← exp_cgf (hsub hct'), ← exp_add, exp_le_exp, mul_div_assoc]
    simp only [zero_mul, zero_add] at h
    linarith
  · have h0 := (hlt hs).ne'
    refine le_of_eq ?_
    field_simp
    ring

omit [DecidableEq ι] [∀ i, IsProbabilityMeasure (P i)] in
/-- Bernstein's moment condition for `q = 2` gives integrability. -/
private theorem integrable_of_moment_le [∀ i, IsFiniteMeasure (P i)] {E : Type*}
    [NormedAddCommGroup E] {X : ∀ i, α i → E} (hX : ∀ i, AEStronglyMeasurable (X i) (P i))
    (hq : ∀ q : ℕ, 2 ≤ q → ∑ i, ∫⁻ y, ENNReal.ofReal (‖X i y‖ ^ q) ∂P i ≤
      ENNReal.ofReal (q ! * v * c ^ (q - 2) / 2)) (i : ι) : Integrable (X i) (P i) := by
  have h := (Finset.single_le_sum (f := fun i ↦ ∫⁻ y, ENNReal.ofReal (‖X i y‖ ^ 2) ∂P i)
    (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans (hq 2 le_rfl)
  refine MemLp.integrable (q := 2) one_le_two ((memLp_two_iff_integrable_sq_norm (hX i)).2
    ⟨(hX i).norm.pow 2, ?_⟩)
  exact (hasFiniteIntegral_iff_ofReal (.of_forall fun y ↦ by positivity)).2
    (h.trans_lt ENNReal.ofReal_lt_top)

omit [DecidableEq ι] in
/-- Bernstein's inequality for convex functions of sums, for strongly measurable vectors. -/
private theorem hasSubgammaMGF_comp_sum_of_stronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Φ : E → ℝ} (hΦ : ConvexOn ℝ univ Φ)
    (hL : LipschitzWith 1 Φ)
    {X : ∀ i, α i → E} (hX : ∀ i, StronglyMeasurable (X i)) (hX0 : ∀ i, ∫ y, X i y ∂P i = 0)
    (hq : ∀ q : ℕ, 2 ≤ q → ∑ i, ∫⁻ y, ENNReal.ofReal (‖X i y‖ ^ q) ∂P i ≤
      ENNReal.ofReal (q ! * v * c ^ (q - 2) / 2)) :
    HasSubgammaMGF (fun x ↦ Φ (∑ i, X i (x i)) - ∫ y, Φ (∑ i, X i (y i)) ∂Measure.pi P)
      v c (Measure.pi P) := by
  classical
  have hS (u : Finset ι) : StronglyMeasurable fun x : ∀ i, α i ↦ ∑ j ∈ u, X j (x j) := by
    have h := Finset.stronglyMeasurable_sum u fun j _ ↦
      (hX j).comp_measurable (measurable_pi_apply j)
    convert h using 1
    ext x
    simp [Finset.sum_apply]
  have hm (u : Finset ι) := (hL.continuous.comp_stronglyMeasurable (hS u)).measurable
  have hi := integrable_of_moment_le (fun i ↦ (hX i).aestronglyMeasurable) hq
  refine hasSubgammaMGF_sub_integral_of_abs_sub_le (V := fun i y ↦ ‖X i y‖) (hm _)
    (g := fun i x ↦ Φ (∑ j ∈ Finset.univ.erase i, X j (x j))) (fun i ↦ hm _) (fun i x y ↦ ?_)
    (fun i x ↦ ?_) (fun i x ↦ ?_) (fun i ↦ (hX i).norm.measurable) hq
  · rw [Finset.univ.sum_erase_apply_update X x y]
  · have h := hL.dist_le_mul (∑ i, X i (x i)) (∑ j ∈ Finset.univ.erase i, X j (x j))
    rw [← Finset.add_sum_erase _ (fun j ↦ X j (x j)) (Finset.mem_univ i)] at h ⊢
    simpa [dist_eq_norm] using h
  · simp only [Finset.univ.sum_apply_update (Finset.mem_univ i) X]
    set w := ∑ j ∈ Finset.univ.erase i, X j (x j)
    have hi' : Integrable (fun y ↦ X i y + w) (P i) := (hi i).add (integrable_const w)
    have h := hΦ.map_integral_le (μ := P i) hL.continuous.continuousOn isClosed_univ
      (.of_forall fun y ↦ mem_univ _) hi' ?_
    · rwa [integral_add (hi i) (integrable_const w), hX0, integral_const, probReal_univ, one_smul,
        zero_add] at h
    · exact hL.integrable_comp hi'

omit [DecidableEq ι] in
/-- **Bernstein's inequality for convex functions of a sum of independent vectors.** Let `Φ` be a
convex function with the Lipschitz constant `1` on a Banach space, for example the norm. Let `X i`
be independent centered vectors with `∑ i, 𝔼 ‖X i‖ ^ q ≤ q! v c ^ (q - 2) / 2` for all `q ≥ 2`. Then
`Φ (∑ i, X i)` minus its mean is sub-gamma on the right with the variance factor `v` and the scale
parameter `c`. -/
theorem _root_.ConvexOn.hasSubgammaMGF_comp_sum_sub_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {Φ : E → ℝ} (hΦ : ConvexOn ℝ univ Φ)
    (hL : LipschitzWith 1 Φ) {X : ∀ i, α i → E} (hX : ∀ i, AEStronglyMeasurable (X i) (P i))
    (hX0 : ∀ i, ∫ y, X i y ∂P i = 0)
    (hq : ∀ q : ℕ, 2 ≤ q → ∑ i, ∫⁻ y, ENNReal.ofReal (‖X i y‖ ^ q) ∂P i ≤
      ENNReal.ofReal (q ! * v * c ^ (q - 2) / 2)) :
    HasSubgammaMGF (fun x ↦ Φ (∑ i, X i (x i)) - ∫ y, Φ (∑ i, X i (y i)) ∂Measure.pi P)
      v c (Measure.pi P) := by
  classical
  have h := hasSubgammaMGF_comp_sum_of_stronglyMeasurable (v := v) (c := c) hΦ hL
    (fun i ↦ (hX i).stronglyMeasurable_mk)
    (fun i ↦ (integral_congr_ae (hX i).ae_eq_mk).symm.trans (hX0 i)) fun q h2 ↦ ?_
  · have he : (fun x ↦ Φ (∑ i, X i (x i))) =ᵐ[Measure.pi P]
        fun x ↦ Φ (∑ i, (hX i).mk (X i) (x i)) := by
      filter_upwards [Measure.ae_pi_of_ae fun i ↦ (hX i).ae_eq_mk] with x hx
      rw [Finset.sum_congr rfl fun i _ ↦ hx i]
    rw [integral_congr_ae he]
    have he' (t : ℝ) := he.fun_comp
      fun u ↦ exp (t * (u - ∫ y, Φ (∑ i, (hX i).mk (X i) (y i)) ∂Measure.pi P))
    exact ⟨fun t ht hct ↦ (h.integrable_exp_mul ht hct).congr (he' t).symm,
      fun t ht hct ↦ (integral_congr_ae (he' t)).trans_le (h.mgf_le ht hct)⟩
  · refine (Finset.sum_congr rfl fun i _ ↦ lintegral_congr_ae ?_).trans_le (hq q h2)
    filter_upwards [(hX i).ae_eq_mk] with y hy
    rw [hy]

omit [DecidableEq ι] in
/-- **Suprema of weighted sums of sub-gamma variables** (Boucheron, Lugosi and Massart, Exercise
12.5). Let `X i` be independent centered variables with `∑ i, 𝔼 |X i| ^ q ≤ q! v c ^ (q - 2) / 2`
for all `q ≥ 2`, and let `|a t i| ≤ 1`. Then `Z = ⨆ t, ∑ i, a t i * X i` minus its mean is sub-gamma
on the right with the variance factor `v` and the scale parameter `c`. The book has the larger
variance factor `v + 2 𝔼 Z`. The index set of the supremum is arbitrary. -/
theorem hasSubgammaMGF_iSup_sum_mul_sub_integral {T : Type*} [Nonempty T] {a : T → ι → ℝ}
    (ha : ∀ t i, |a t i| ≤ 1) {X : ∀ i, α i → ℝ} (hX : ∀ i, AEMeasurable (X i) (P i))
    (hX0 : ∀ i, ∫ y, X i y ∂P i = 0)
    (hq : ∀ q : ℕ, 2 ≤ q → ∑ i, ∫⁻ y, ENNReal.ofReal (|X i y| ^ q) ∂P i ≤
      ENNReal.ofReal (q ! * v * c ^ (q - 2) / 2)) :
    HasSubgammaMGF (fun x ↦ (⨆ t, ∑ i, a t i * X i (x i)) -
      ∫ y, ⨆ t, ∑ i, a t i * X i (y i) ∂Measure.pi P) v c (Measure.pi P) := by
  classical
  have hle (t : T) (z : PiLp 1 fun _ : ι ↦ ℝ) : |∑ i, a t i * z i| ≤ ‖z‖ := by
    rw [PiLp.norm_eq_of_L1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha t i)
  have hΦ : ConvexOn ℝ univ fun z : PiLp 1 (fun _ : ι ↦ ℝ) ↦ ⨆ t, ∑ i, a t i * z i := by
    refine convexOn_ciSup (fun t ↦ ⟨convex_univ, fun x _ y _ p q _ _ _ ↦ le_of_eq ?_⟩) fun z _ ↦
      ⟨‖z‖, forall_mem_range.2 fun t ↦ (le_abs_self _).trans (hle t z)⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hL : LipschitzWith 1 fun z : PiLp 1 (fun _ : ι ↦ ℝ) ↦ ⨆ t, ∑ i, a t i * z i := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm]
    refine abs_iSup_sub_iSup_le fun t ↦ ?_
    simpa only [PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib] using hle t (x - y)
  have hs (x : ∀ i, α i) (j : ι) : (∑ i, PiLp.single 1 i (X i (x i)) : PiLp 1 fun _ : ι ↦ ℝ) j =
      X j (x j) := by
    simp
  have hi := integrable_of_moment_le (fun i ↦ (hX i).aestronglyMeasurable) hq
  let l (i : ι) : ℝ →L[ℝ] PiLp 1 fun _ : ι ↦ ℝ :=
    (PiLp.continuousLinearEquiv 1 ℝ fun _ : ι ↦ ℝ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℝ (fun _ : ι ↦ ℝ) i
  have hl (i : ι) (r : ℝ) : PiLp.single 1 i r = l i r := rfl
  have h := hΦ.hasSubgammaMGF_comp_sum_sub_integral hL (P := P)
    (X := fun i y ↦ PiLp.single 1 i (X i y)) (fun i ↦ ?_) (fun i ↦ ?_)
    (v := v) (c := c) (by simpa only [PiLp.norm_single, Real.norm_eq_abs] using hq)
  · simpa only [hs] using h
  · exact (l i).continuous.comp_aestronglyMeasurable (hX i).aestronglyMeasurable
  · simp only [hl]
    rw [(l i).integral_comp_comm (hi i), hX0, map_zero]

end ProbabilityTheory
