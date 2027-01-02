/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Integration by parts of any order against a standard Gaussian vector

For a standard Gaussian vector `g` of a finite-dimensional inner product space, directions
`v i` and a smooth function `U` with bounded derivatives,
`E D^k U(g)(v₁, …, v_k) = E U(g) W(g)`, where `W` is the Wick polynomial of the directions. Since
`E W(g)^2 ≤ k! ∏ ‖v i‖^2`, the mean of the derivative is controlled by the size of `U`:
`|E D^k U(g)(v₁, …, v_k)| ≤ √(k!) ∏ ‖v i‖ sup |U|`. The constant does not depend on the dimension.

This is the analytic input of Section 9.4 of Talagrand, *Mean Field Models for Spin Glasses*,
Volume II, where the constant is not explicit; the present argument is not the one of the book.

## Main definitions

* `ProbabilityTheory.gaussianWick`: the Wick polynomial of a finite family of directions.

## Main results

* `ProbabilityTheory.integral_inner_mul_stdGaussian_eq_integral_fderiv`
* `ProbabilityTheory.integral_iteratedFDeriv_stdGaussian_eq_integral_mul_gaussianWick`
* `ProbabilityTheory.integral_gaussianWick_sq_le`
* `ProbabilityTheory.abs_integral_iteratedFDeriv_stdGaussian_le`
* `ProbabilityTheory.abs_integral_iteratedFDeriv_comp_stdGaussian_le`
* `ProbabilityTheory.abs_integral_iteratedFDeriv_stdGaussian_le_of_widelySpread`: Proposition 9.4.3
-/

public section

open MeasureTheory Finset
open scoped RealInnerProductSpace Nat

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **Wick polynomial** of the directions `v i`, `i ∈ s`, at the point `x`. The empty product
is `1`, and the largest index `m` of `s` is removed by
`W s = ⟪v m, x⟫ W (s \ {m}) - ∑ i ∈ s \ {m}, ⟪v m, v i⟫ W (s \ {m, i})`. -/
noncomputable def gaussianWick {ι : Type*} [LinearOrder ι] (v : ι → E) (s : Finset ι) (x : E) : ℝ :=
  if h : s.Nonempty then
    ⟪v (s.max' h), x⟫ * gaussianWick v (s.erase (s.max' h)) x -
      ∑ i ∈ (s.erase (s.max' h)).attach,
        ⟪v (s.max' h), v i⟫ * gaussianWick v ((s.erase (s.max' h)).erase i) x
  else 1
termination_by s.card
decreasing_by
  · exact card_erase_lt_of_mem (s.max'_mem h)
  · exact (card_erase_le).trans_lt (card_erase_lt_of_mem (s.max'_mem h))

variable {ι : Type*} [LinearOrder ι] {v : ι → E}

@[simp]
theorem gaussianWick_empty (x : E) : gaussianWick v ∅ x = 1 := by
  rw [gaussianWick, dite_eq_right Finset.not_nonempty_empty]

/-- The recursion of the Wick polynomials at the largest index. -/
theorem gaussianWick_of_isGreatest {s : Finset ι} {m : ι} (hm : m ∈ s) (h : ∀ i ∈ s, i ≤ m)
    (x : E) :
    gaussianWick v s x = ⟪v m, x⟫ * gaussianWick v (s.erase m) x -
      ∑ i ∈ s.erase m, ⟪v m, v i⟫ * gaussianWick v ((s.erase m).erase i) x := by
  have hs : s.Nonempty := ⟨m, hm⟩
  have he : s.max' hs = m := le_antisymm (s.max'_le hs m h) (s.le_max' m hm)
  rw [gaussianWick, dite_eq_left hs, he,
    sum_attach (s.erase m) fun i => ⟪v m, v i⟫ * gaussianWick v ((s.erase m).erase i) x]

/-- The derivative of a Wick polynomial: differentiating removes one direction. -/
theorem hasFDerivAt_gaussianWick (s : Finset ι) (x : E) :
    HasFDerivAt (gaussianWick v s) (∑ j ∈ s, gaussianWick v (s.erase j) x • innerSL ℝ (v j)) x := by
  induction s using Finset.strongInduction generalizing x with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [funext (gaussianWick_empty (v := v)), sum_empty]
    exact hasFDerivAt_const _ _
  set m := s.max' hs with hm
  have hms : m ∈ s := s.max'_mem hs
  have hmax : ∀ i ∈ s, i ≤ m := fun i hi => s.le_max' i hi
  set t := s.erase m with ht
  have hts : t ⊂ s := erase_ssubset hms
  have hfun : gaussianWick v s = fun y => ⟪v m, y⟫ * gaussianWick v t y -
      ∑ i ∈ t, ⟪v m, v i⟫ * gaussianWick v (t.erase i) y :=
    funext fun y => gaussianWick_of_isGreatest hms hmax y
  have h1 := (innerSL ℝ (v m)).hasFDerivAt.fun_mul (ih t hts x)
  have h2 := HasFDerivAt.fun_sum (u := t) fun i _ =>
    (ih (t.erase i) ((erase_subset _ _).trans_ssubset hts) x).const_mul ⟪v m, v i⟫
  rw [hfun]
  refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
  have hrec (j : ι) (hj : j ∈ t) : gaussianWick v (s.erase j) x =
      ⟪v m, x⟫ * gaussianWick v (t.erase j) x -
        ∑ i ∈ t.erase j, ⟪v m, v i⟫ * gaussianWick v ((t.erase j).erase i) x := by
    rw [gaussianWick_of_isGreatest (mem_erase.2 ⟨(ne_of_mem_erase hj).symm, hms⟩)
      (fun i hi => hmax i (mem_of_mem_erase hi)), erase_right_comm]
  have hswap : ∑ i ∈ t, ∑ j ∈ t.erase i,
        ⟪v m, v i⟫ * (gaussianWick v ((t.erase i).erase j) x * ⟪v j, a⟫) =
      ∑ j ∈ t, ∑ i ∈ t.erase j,
        ⟪v m, v i⟫ * (gaussianWick v ((t.erase j).erase i) x * ⟪v j, a⟫) := by
    rw [sum_comm' (t' := t) (s' := fun j => t.erase j) fun i j => by
      simp only [mem_erase]; tauto]
    simp only [erase_right_comm]
  simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, _root_.sum_apply,
    smul_eq_mul, innerSL_apply_apply]
  rw [← add_sum_erase s _ hms, ← ht,
    sum_congr rfl fun j hj => congrArg (· * ⟪v j, a⟫) (hrec j hj)]
  simp only [sub_mul, sum_mul, mul_sum, sum_sub_distrib, mul_assoc]
  rw [hswap]
  ring

/-- A Wick polynomial grows at most like the corresponding power of the norm. -/
theorem exists_abs_gaussianWick_le (s : Finset ι) :
    ∃ C, 0 ≤ C ∧ ∀ x : E, |gaussianWick v s x| ≤ C * (1 + ‖x‖) ^ s.card := by
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨1, zero_le_one, fun x => by simp⟩
  set m := s.max' hs
  have hms : m ∈ s := s.max'_mem hs
  set t := s.erase m with ht
  have hts : t ⊂ s := erase_ssubset hms
  have hcard : s.card = t.card + 1 := (card_erase_add_one hms).symm
  obtain ⟨C, hC0, hC⟩ := ih t hts
  choose! D hD0 hD using fun i (_ : i ∈ t) =>
    ih (t.erase i) ((erase_subset _ _).trans_ssubset hts)
  refine ⟨‖v m‖ * C + ∑ i ∈ t, |⟪v m, v i⟫| * D i,
    add_nonneg (by positivity) (sum_nonneg fun i hi => mul_nonneg (abs_nonneg _) (hD0 i hi)),
    fun x => ?_⟩
  have h1 : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [gaussianWick_of_isGreatest hms (fun i hi => s.le_max' i hi), ← ht, add_mul, sum_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i hi => ?_)))
  · rw [abs_mul, hcard, pow_succ']
    refine (mul_le_mul ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (by linarith : ‖x‖ ≤ 1 + ‖x‖) (norm_nonneg _))) (hC x) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  · rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hD i hi x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1 ?_) (hD0 i hi))) (abs_nonneg _)
    exact (card_erase_le).trans (card_le_card hts.subset)

section Integration

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integrable_of_abs_le_pow {F : E → ℝ} (hF : AEStronglyMeasurable F (stdGaussian E))
    {C : ℝ} {n : ℕ} (h : ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ n) : Integrable F (stdGaussian E) := by
  have hm : MemLp (fun x : E => 1 + ‖x‖) n (stdGaussian E) :=
    (memLp_const 1).add (IsGaussian.memLp_id (stdGaussian E) n (ENNReal.natCast_ne_top n)).norm
  have hi : Integrable (fun x : E => (1 + ‖x‖) ^ n) (stdGaussian E) :=
    hm.integrable_norm_pow'.congr (.of_forall fun x => by
      simp only [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖x‖)])
  exact (hi.const_mul C).mono' hF (.of_forall h)

/-- Functions of polynomial growth with a derivative of polynomial growth. -/
private def IsTempered (F : E → ℝ) : Prop :=
  Differentiable ℝ F ∧ (∃ C n, ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ n) ∧
    ∃ C n, ∀ x, ‖fderiv ℝ F x‖ ≤ C * (1 + ‖x‖) ^ n

/-- **Gaussian integration by parts** along a direction: `E ⟪a, g⟫ F(g) = E ∂ₐF(g)`, for `F` and
its derivative of polynomial growth. -/
theorem integral_inner_mul_stdGaussian_eq_integral_fderiv {F : E → ℝ} (hF : Differentiable ℝ F)
    {C C' : ℝ} {n n' : ℕ} (hC : ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ n)
    (hC' : ∀ x, ‖fderiv ℝ F x‖ ≤ C' * (1 + ‖x‖) ^ n') (a : E) :
    ∫ x, ⟪a, x⟫ * F x ∂stdGaussian E = ∫ x, fderiv ℝ F x a ∂stdGaussian E := by
  have hG : HasGaussianLaw (fun x : E => (⟪a, x⟫, x)) (stdGaussian E) :=
    IsGaussian.hasGaussianLaw_id.map ((innerSL ℝ a).prod (ContinuousLinearMap.id ℝ E))
  have hint : Integrable (fun x : E => ⟪a, x⟫ • x) (stdGaussian E) := by
    have hm : Continuous fun x : E => ⟪a, x⟫ • x := by fun_prop
    refine Integrable.mono' (g := fun x : E => ‖a‖ * (1 + ‖x‖) ^ 2) ?_ hm.aestronglyMeasurable
      (.of_forall fun x => ?_)
    · refine integrable_of_abs_le_pow (C := ‖a‖) (n := 2) (by fun_prop) fun x => ?_
      rw [abs_of_nonneg (by positivity)]
    · have h := abs_real_inner_le_norm a x
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_right h (norm_nonneg x)).trans ?_
      rw [mul_assoc, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) (norm_nonneg _)
        (by positivity)) (norm_nonneg _)
  have hmean : ∫ x, ⟪a, x⟫ • x ∂stdGaussian E = a := by
    refine ext_inner_left ℝ fun b => ?_
    rw [← integral_inner hint]
    simp only [real_inner_smul_right]
    rw [integral_inner_mul_inner_stdGaussian, real_inner_comm]
  have hWF : Integrable (fun x => ⟪a, x⟫ • F x) (stdGaussian E) := by
    refine integrable_of_abs_le_pow (C := ‖a‖ * C) (n := n + 1)
      ((continuous_const.inner continuous_id).mul hF.continuous).aestronglyMeasurable fun x => ?_
    rw [smul_eq_mul, abs_mul, pow_succ', mul_mul_mul_comm]
    exact mul_le_mul ((abs_real_inner_le_norm a x).trans (mul_le_mul_of_nonneg_left
      (by linarith) (norm_nonneg _))) (hC x) (abs_nonneg _) (by positivity)
  have hF' : Integrable (fun x => fderiv ℝ F x a) (stdGaussian E) := by
    refine integrable_of_abs_le_pow (C := C' * ‖a‖) (n := n')
      (measurable_fderiv_apply_const ℝ F a).aestronglyMeasurable fun x => ?_
    rw [← Real.norm_eq_abs, mul_right_comm]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC' x) (norm_nonneg _))
  have h := integral_smul_comp_eq_integral_fderiv_apply_of_integrable (P := stdGaussian E)
    (W := fun x => ⟪a, x⟫) (X := fun x : E => x) (F := F) hG
    (integral_strongDual_stdGaussian (innerSL ℝ a)) hF hWF (by rwa [hmean])
  rwa [hmean] at h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem isTempered_gaussianWick (s : Finset ι) : IsTempered (gaussianWick v s) := by
  obtain ⟨C, _, hC⟩ := exists_abs_gaussianWick_le (v := v) s
  refine ⟨fun x => (hasFDerivAt_gaussianWick s x).differentiableAt, ⟨C, _, hC⟩, ?_⟩
  choose D hD0 hD using fun j : ι => exists_abs_gaussianWick_le (v := v) (s.erase j)
  refine ⟨∑ j ∈ s, D j * ‖v j‖, s.card, fun x => ?_⟩
  rw [(hasFDerivAt_gaussianWick s x).fderiv, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ((hD j x).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) card_erase_le) (hD0 j)))
    (norm_nonneg _)

private theorem IsTempered.integrable_mul {F G : E → ℝ} (hF : IsTempered F) (hG : IsTempered G) :
    Integrable (fun x => F x * G x) (stdGaussian E) := by
  obtain ⟨hFd, ⟨C, n, hC⟩, -⟩ := hF
  obtain ⟨hGd, ⟨D, m, hD⟩, -⟩ := hG
  refine integrable_of_abs_le_pow (C := C * D) (n := n + m)
    (hFd.continuous.mul hGd.continuous).aestronglyMeasurable fun x => ?_
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

private theorem IsTempered.integrable_fderiv_mul {F G : E → ℝ} (hF : IsTempered F)
    (hG : IsTempered G) (a : E) :
    Integrable (fun x => fderiv ℝ F x a * G x) (stdGaussian E) := by
  obtain ⟨-, -, C, n, hC⟩ := hF
  obtain ⟨hGd, ⟨D, m, hD⟩, -⟩ := hG
  refine integrable_of_abs_le_pow (C := C * ‖a‖ * D) (n := n + m)
    ((measurable_fderiv_apply_const ℝ F a).mul
      hGd.continuous.measurable).aestronglyMeasurable fun x => ?_
  have h : |fderiv ℝ F x a| ≤ C * (1 + ‖x‖) ^ n * ‖a‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  rw [abs_mul, pow_add]
  exact (mul_le_mul h (hD x) (abs_nonneg _) ((abs_nonneg _).trans h)).trans_eq (by ring)

/-- The adjoint of the derivative along `a` is `F ↦ ⟪a, ·⟫ F - ∂ₐF`. -/
private theorem integral_sub_fderiv_mul {F G : E → ℝ} (hF : IsTempered F) (hG : IsTempered G)
    (a : E) : ∫ x, (⟪a, x⟫ * F x - fderiv ℝ F x a) * G x ∂stdGaussian E =
      ∫ x, fderiv ℝ G x a * F x ∂stdGaussian E := by
  have h1 := hF.integrable_fderiv_mul hG a
  have h2 := hG.integrable_fderiv_mul hF a
  have hF' := hF
  have hG' := hG
  obtain ⟨hFd, ⟨C, n, hC⟩, C', n', hC'⟩ := hF'
  obtain ⟨hGd, ⟨D, m, hD⟩, D', m', hD'⟩ := hG'
  have h0 (x : E) : (0 : ℝ) ≤ 1 + ‖x‖ := by positivity
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0)
  have hC'0 : 0 ≤ C' := by simpa using (norm_nonneg _).trans (hC' 0)
  have hD'0 : 0 ≤ D' := by simpa using (norm_nonneg _).trans (hD' 0)
  have h1' : 1 ≤ 1 + ‖(0 : E)‖ := by simp
  have hd (x : E) : fderiv ℝ (fun y => F y * G y) x = F x • fderiv ℝ G x + G x • fderiv ℝ F x :=
    fderiv_fun_mul (hFd x) (hGd x)
  have hFG (x : E) : |F x * G x| ≤ C * D * (1 + ‖x‖) ^ (n + m) := by
    rw [abs_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))
  have hFG' (x : E) : ‖fderiv ℝ (fun y => F y * G y) x‖ ≤
      (C * D' + D * C') * (1 + ‖x‖) ^ (n + m + n' + m') := by
    have h1x : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
    rw [hd, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
    · refine (mul_le_mul (hC x) (hD' x) (norm_nonneg _) ((abs_nonneg _).trans (hC x))).trans ?_
      rw [mul_mul_mul_comm, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1x (by omega)) (mul_nonneg hC0 hD'0)
    · refine (mul_le_mul (hD x) (hC' x) (norm_nonneg _) ((abs_nonneg _).trans (hD x))).trans ?_
      rw [mul_mul_mul_comm, ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1x (by omega)) (mul_nonneg hD0 hC'0)
  have h := integral_inner_mul_stdGaussian_eq_integral_fderiv (hFd.mul hGd) hFG hFG' a
  simp only [Pi.mul_apply] at h
  have h3 : ∫ x, fderiv ℝ (F * G) x a ∂stdGaussian E =
      (∫ x, fderiv ℝ G x a * F x ∂stdGaussian E) +
        ∫ x, fderiv ℝ F x a * G x ∂stdGaussian E := by
    rw [← integral_add h2 h1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change fderiv ℝ (fun y => F y * G y) x a = _
    rw [hd]
    simp [mul_comm]
  have hi : Integrable (fun x => ⟪a, x⟫ * (F x * G x)) (stdGaussian E) := by
    refine integrable_of_abs_le_pow (C := ‖a‖ * (C * D)) (n := n + m + 1)
      ((continuous_const.inner continuous_id).mul
        (hFd.continuous.mul hGd.continuous)).aestronglyMeasurable fun x => ?_
    rw [abs_mul, pow_succ', mul_mul_mul_comm]
    exact mul_le_mul ((abs_real_inner_le_norm a x).trans (mul_le_mul_of_nonneg_left
      (by linarith) (norm_nonneg _))) (hFG x) (abs_nonneg _) (mul_nonneg (norm_nonneg _) (h0 x))
  simp only [sub_mul, mul_assoc]
  rw [integral_sub hi h1, h, h3]
  ring

/-- The two terms of the second moment add up to `(k + 1)! ∏ ‖v i‖ ^ 2`. -/
private theorem add_sq_le_factorial_mul {s t : Finset ι} {m : ι} (hts : t ⊂ s) (hms : m ∈ s)
    (ht : t = s.erase m)
    (ih : ∀ u ⊂ s, ∫ x, gaussianWick v u x ^ 2 ∂stdGaussian E ≤ u.card ! * ∏ i ∈ u, ‖v i‖ ^ 2)
    (hder : ∀ (u : Finset ι) (x : E), fderiv ℝ (gaussianWick v u) x (v m) =
      ∑ j ∈ u, ⟪v j, v m⟫ * gaussianWick v (u.erase j) x)
    (hT : ∀ u : Finset ι, IsTempered (gaussianWick v u)) :
    ‖v m‖ ^ 2 * (∫ x, gaussianWick v t x ^ 2 ∂stdGaussian E) +
        ∫ x, fderiv ℝ (gaussianWick v t) x (v m) ^ 2 ∂stdGaussian E ≤
      s.card ! * ∏ i ∈ s, ‖v i‖ ^ 2 := by
  set P : ℝ := ∏ i ∈ t, ‖v i‖ ^ 2 with hP
  have hP0 : 0 ≤ P := prod_nonneg fun i _ => sq_nonneg _
  have hsq (u : Finset ι) : Integrable (fun x => gaussianWick v u x ^ 2) (stdGaussian E) := by
    simpa only [sq] using (hT u).integrable_mul (hT u)
  have hj (j : ι) (hj : j ∈ t) :
      ∫ x, (⟪v j, v m⟫ * gaussianWick v (t.erase j) x) ^ 2 ∂stdGaussian E ≤
        ‖v m‖ ^ 2 * ((t.card - 1)! * P) := by
    simp only [mul_pow]
    rw [integral_const_mul]
    have h1 : ⟪v j, v m⟫ ^ 2 ≤ ‖v m‖ ^ 2 * ‖v j‖ ^ 2 := by
      rw [← mul_pow, mul_comm, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    refine (mul_le_mul h1 (ih _ ((erase_subset _ _).trans_ssubset hts))
      (integral_nonneg fun _ => sq_nonneg _) (by positivity)).trans_eq ?_
    rw [hP, ← mul_prod_erase t _ hj, card_erase_of_mem hj]
    ring
  have h2 : ∫ x, fderiv ℝ (gaussianWick v t) x (v m) ^ 2 ∂stdGaussian E ≤
      t.card * (t.card ! * (‖v m‖ ^ 2 * P)) := by
    have hi (j : ι) : Integrable (fun x => (⟪v j, v m⟫ * gaussianWick v (t.erase j) x) ^ 2)
        (stdGaussian E) := by
      simpa only [mul_pow] using (hsq _).const_mul _
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      ((integrable_finsetSum t fun j _ => hi j).const_mul (t.card : ℝ))
      (.of_forall fun x => (hder t x).symm ▸ sq_sum_le_card_mul_sum_sq)).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun j _ => hi j]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum hj).trans ?_) (Nat.cast_nonneg _)
    rcases eq_or_ne t.card 0 with h0 | h0
    · rw [card_eq_zero.1 h0, sum_empty]
      positivity
    rw [sum_const, nsmul_eq_mul, ← Nat.mul_factorial_pred h0, Nat.cast_mul]
    exact le_of_eq (by ring)
  have hcard : s.card = t.card + 1 := by rw [ht, card_erase_add_one hms]
  have hprod : ∏ i ∈ s, ‖v i‖ ^ 2 = ‖v m‖ ^ 2 * P := by
    rw [hP, ht]
    exact (mul_prod_erase s (fun i => ‖v i‖ ^ 2) hms).symm
  refine (add_le_add (mul_le_mul_of_nonneg_left (ih t hts) (sq_nonneg _)) h2).trans_eq ?_
  rw [hcard, Nat.factorial_succ, hprod, ← hP]
  push_cast
  ring

/-- Removing the largest index `m` of `s`: the second moment of `W s` is that of `W t`, times
`‖v m‖ ^ 2`, plus that of the derivative of `W t` along `v m`. -/
private theorem integral_gaussianWick_sq_eq {s : Finset ι} {m : ι} (hms : m ∈ s)
    (hmax : ∀ i ∈ s, i ≤ m) :
    ∫ x, gaussianWick v s x ^ 2 ∂stdGaussian E =
      ‖v m‖ ^ 2 * (∫ x, gaussianWick v (s.erase m) x ^ 2 ∂stdGaussian E) +
        ∫ x, fderiv ℝ (gaussianWick v (s.erase m)) x (v m) ^ 2 ∂stdGaussian E := by
  set t := s.erase m with ht
  set a := v m with ha
  have hT (u : Finset ι) : IsTempered (gaussianWick v u) := isTempered_gaussianWick u
  have hder (u : Finset ι) (x : E) : fderiv ℝ (gaussianWick v u) x a =
      ∑ j ∈ u, ⟪v j, a⟫ * gaussianWick v (u.erase j) x := by
    rw [(hasFDerivAt_gaussianWick u x).fderiv]
    simp [mul_comm]
  have hrec (u : Finset ι) (hmu : m ∈ u) (hu : u ⊆ s) (x : E) : gaussianWick v u x =
      ⟪a, x⟫ * gaussianWick v (u.erase m) x - fderiv ℝ (gaussianWick v (u.erase m)) x a := by
    rw [gaussianWick_of_isGreatest hmu (fun i hi => hmax i (hu hi)), hder]
    simp only [← ha, real_inner_comm a]
  have h1 : ∫ x, gaussianWick v s x ^ 2 ∂stdGaussian E =
      ∫ x, ∑ j ∈ s, ⟪v j, a⟫ * (gaussianWick v (s.erase j) x * gaussianWick v t x)
        ∂stdGaussian E := by
    have h := integral_sub_fderiv_mul (hT t) (hT s) a
    have hr (x : E) : ⟪a, x⟫ * gaussianWick v t x - fderiv ℝ (gaussianWick v t) x a =
        gaussianWick v s x := (hrec s hms Subset.rfl x).symm
    simp only [hr, ← sq] at h
    rw [h]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hder s, sum_mul, mul_assoc]
  have h2 (j : ι) (hj : j ∈ t) :
      ∫ x, gaussianWick v (s.erase j) x * gaussianWick v t x ∂stdGaussian E =
        ∫ x, fderiv ℝ (gaussianWick v t) x a * gaussianWick v (t.erase j) x ∂stdGaussian E := by
    have h := integral_sub_fderiv_mul (hT (t.erase j)) (hT t) a
    have hmj : m ∈ s.erase j := mem_erase.2 ⟨(ne_of_mem_erase hj).symm, hms⟩
    rw [← h]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [hrec _ hmj (erase_subset _ _), erase_right_comm (a := j), ← ht]
  have hi (j : ι) : Integrable (fun x => ⟪v j, a⟫ *
      (gaussianWick v (s.erase j) x * gaussianWick v t x)) (stdGaussian E) :=
    ((hT _).integrable_mul (hT _)).const_mul _
  have h3 : ∫ x, fderiv ℝ (gaussianWick v t) x a ^ 2 ∂stdGaussian E =
      ∑ j ∈ t, ⟪v j, a⟫ * ∫ x, fderiv ℝ (gaussianWick v t) x a *
        gaussianWick v (t.erase j) x ∂stdGaussian E := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => ((hT t).integrable_fderiv_mul (hT _) a).const_mul _]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [sq]
    conv_lhs => arg 2; rw [hder t]
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h1, integral_finsetSum _ fun j _ => hi j, ← add_sum_erase s _ hms, ← ht, h3]
  congr 1
  · rw [integral_const_mul, ← ha, real_inner_self_eq_norm_sq]
    simp only [sq]
  · exact sum_congr rfl fun j hj => by rw [integral_const_mul, h2 j hj]

/-- **The second moment of a Wick polynomial** is at most `k! ∏ ‖v i‖ ^ 2`. -/
theorem integral_gaussianWick_sq_le (s : Finset ι) :
    ∫ x, gaussianWick v s x ^ 2 ∂stdGaussian E ≤ s.card ! * ∏ i ∈ s, ‖v i‖ ^ 2 := by
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  set m := s.max' hs
  have hms : m ∈ s := s.max'_mem hs
  set t := s.erase m with ht
  have hts : t ⊂ s := erase_ssubset hms
  set a := v m with ha
  have hT (u : Finset ι) : IsTempered (gaussianWick v u) := isTempered_gaussianWick u
  have hder (u : Finset ι) (x : E) : fderiv ℝ (gaussianWick v u) x a =
      ∑ j ∈ u, ⟪v j, a⟫ * gaussianWick v (u.erase j) x := by
    rw [(hasFDerivAt_gaussianWick u x).fderiv]
    simp [mul_comm]
  rw [integral_gaussianWick_sq_eq (v := v) hms (fun i hi => s.le_max' i hi), ← ht, ← ha]
  exact add_sq_le_factorial_mul hts hms ht ih hder (fun u => hT u)

/-- **Integration by parts of any order**: the derivative of order `k` of `U` along `v 0, …,
v (k - 1)` has the same mean as `U` times the Wick polynomial of these directions. -/
theorem integral_iteratedFDeriv_stdGaussian_eq_integral_mul_gaussianWick (w : ℕ → E) {k : ℕ}
    {U : E → ℝ} (hU : ContDiff ℝ k U) (hb : ∀ j ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j U x‖ ≤ C) :
    ∫ x, iteratedFDeriv ℝ k U x (fun i : Fin k => w i) ∂stdGaussian E =
      ∫ x, U x * gaussianWick w (range k) x ∂stdGaussian E := by
  induction k generalizing U with
  | zero => simp
  | succ k ih =>
    set L : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (w k) with hL
    have hdU : ContDiff ℝ k (fderiv ℝ U) := hU.fderiv_right (by exact_mod_cast le_rfl)
    have hd : ContDiff ℝ k fun y => fderiv ℝ U y (w k) := L.contDiff.comp hdU
    have hcomp (j : ℕ) (hj : j ≤ k) (x : E) :
        iteratedFDeriv ℝ j (fun y => fderiv ℝ U y (w k)) x =
          L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fderiv ℝ U) x) :=
      L.iteratedFDeriv_comp_left hdU.contDiffAt (by exact_mod_cast hj)
    have hbd (j : ℕ) (hj : j ≤ k) :
        ∃ C, ∀ x, ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ U y (w k)) x‖ ≤ C := by
      obtain ⟨C, hC⟩ := hb (j + 1) (by omega)
      refine ⟨‖L‖ * C, fun x => ?_⟩
      rw [hcomp j hj]
      exact (L.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_fderiv.trans_le (hC x)) (norm_nonneg _))
    have hstep (x : E) : iteratedFDeriv ℝ (k + 1) U x (fun i : Fin (k + 1) => w i) =
        iteratedFDeriv ℝ k (fun y => fderiv ℝ U y (w k)) x (fun i : Fin k => w i) := by
      rw [iteratedFDeriv_succ_apply_right, hcomp k le_rfl]
      rfl
    have hUd : Differentiable ℝ U := hU.differentiable (by exact_mod_cast Nat.succ_ne_zero k)
    obtain ⟨C₀, hC₀⟩ := hb 0 (Nat.zero_le _)
    obtain ⟨C₁, hC₁⟩ := hb 1 (by omega)
    have hUt : IsTempered U := by
      refine ⟨hUd, ⟨C₀, 0, fun x => ?_⟩, C₁, 0, fun x => ?_⟩
      · simpa using hC₀ x
      · rw [pow_zero, mul_one, ← norm_iteratedFDeriv_one]
        exact hC₁ x
    have hW := isTempered_gaussianWick (v := w) (E := E) (range k)
    simp only [hstep]
    rw [ih hd hbd]
    have h := integral_sub_fderiv_mul hW hUt (w k)
    have hrec (x : E) : ⟪w k, x⟫ * gaussianWick w (range k) x -
        fderiv ℝ (gaussianWick w (range k)) x (w k) = gaussianWick w (range (k + 1)) x := by
      have he : (range (k + 1)).erase k = range k := by
        rw [range_add_one, erase_insert notMem_range_self]
      rw [gaussianWick_of_isGreatest (self_mem_range_succ k)
        (fun i hi => Nat.le_of_lt_succ (mem_range.1 hi)), he,
        (hasFDerivAt_gaussianWick (range k) x).fderiv]
      simp [mul_comm, real_inner_comm (w k)]
    simp only [hrec] at h
    simp only [mul_comm (U _)]
    exact h.symm

/-- **The mean of a derivative is controlled by the size of the function**: for a standard Gaussian
vector, `|E D^k U(g)(v₁, …, v_k)| ≤ √(k!) ∏ ‖v i‖ sup |U|`, in every dimension. -/
theorem abs_integral_iteratedFDeriv_stdGaussian_le {k : ℕ} (v : Fin k → E) {U : E → ℝ}
    (hU : ContDiff ℝ k U) (hb : ∀ j ≤ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j U x‖ ≤ C) {B : ℝ}
    (hB : ∀ x, |U x| ≤ B) :
    |∫ x, iteratedFDeriv ℝ k U x v ∂stdGaussian E| ≤ √(k ! : ℝ) * (∏ i, ‖v i‖) * B := by
  set w : ℕ → E := fun n => if h : n < k then v ⟨n, h⟩ else 0 with hw
  have hwv : (fun i : Fin k => w i) = v := funext fun i => by simp [hw]
  have hprod : ∏ i ∈ range k, ‖w i‖ ^ 2 = (∏ i, ‖v i‖) ^ 2 := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => ‖w i‖ ^ 2), ← prod_pow, ← hwv]
  have hsq := integral_gaussianWick_sq_le (v := w) (E := E) (range k)
  rw [card_range, hprod] at hsq
  rw [← hwv, integral_iteratedFDeriv_stdGaussian_eq_integral_mul_gaussianWick w hU hb, hwv]
  have hW := isTempered_gaussianWick (v := w) (E := E) (range k)
  have hW2 : Integrable (fun x => gaussianWick w (range k) x ^ 2) (stdGaussian E) := by
    simpa only [sq] using hW.integrable_mul hW
  have hWi : Integrable (gaussianWick w (range k)) (stdGaussian E) := by
    obtain ⟨-, ⟨C, n, hC⟩, -⟩ := hW
    exact integrable_of_abs_le_pow
      (isTempered_gaussianWick (v := w) (E := E) (range k)).1.continuous.aestronglyMeasurable hC
  have hWm : MemLp (gaussianWick w (range k)) 2 (stdGaussian E) :=
    (memLp_two_iff_integrable_sq hWi.aestronglyMeasurable).2 hW2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hUm : MemLp U 2 (stdGaussian E) := MemLp.of_bound hU.continuous.aestronglyMeasurable B
    (.of_forall hB)
  have hUsq : ∫ x, U x ^ 2 ∂stdGaussian E ≤ B ^ 2 := by
    refine (integral_mono hUm.integrable_sq (integrable_const (B ^ 2)) fun x =>
      sq_le_sq' (abs_le.1 (hB x)).1 (abs_le.1 (hB x)).2).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  exact abs_integral_mul_le_of_integral_sq_le hUm hWm hB0 (by positivity) hUsq
    (by rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]) |>.trans_eq (mul_comm _ _)

/-- The bound `abs_integral_iteratedFDeriv_stdGaussian_le` for a function `V` of a linear image
`Φ g`, along directions `u i` which have preimages `e i`: only the norms of the preimages enter. -/
theorem abs_integral_iteratedFDeriv_comp_stdGaussian_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (Φ : E →L[ℝ] F) (e : Fin k → E) {u : Fin k → F}
    (he : ∀ i, Φ (e i) = u i) {V : F → ℝ} (hV : ContDiff ℝ k V)
    (hb : ∀ j ≤ k, ∃ C, ∀ y, ‖iteratedFDeriv ℝ j V y‖ ≤ C) {B : ℝ} (hB : ∀ y, |V y| ≤ B) :
    |∫ x, iteratedFDeriv ℝ k V (Φ x) u ∂stdGaussian E| ≤ √(k ! : ℝ) * (∏ i, ‖e i‖) * B := by
  have hcomp (j : ℕ) (hj : j ≤ k) (x : E) : iteratedFDeriv ℝ j (V ∘ Φ) x =
      (iteratedFDeriv ℝ j V (Φ x)).compContinuousLinearMap fun _ => Φ :=
    Φ.iteratedFDeriv_comp_right hV x (by exact_mod_cast hj)
  have hbd (j : ℕ) (hj : j ≤ k) : ∃ C, ∀ x, ‖iteratedFDeriv ℝ j (V ∘ Φ) x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb j hj
    refine ⟨C * ‖Φ‖ ^ j, fun x => ?_⟩
    rw [hcomp j hj]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
  refine le_of_eq_of_le (congrArg _ (integral_congr_ae (.of_forall fun x => ?_)))
    (abs_integral_iteratedFDeriv_stdGaussian_le e (hV.comp Φ.contDiff) hbd
      (B := B) fun x => hB (Φ x))
  rw [hcomp k le_rfl, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [he]

/-- **Integration by parts against a widely spread Gaussian family** (Talagrand, Volume II,
Proposition 9.4.3). The variables are `⟪x l, g⟫`, and for each `l` there is a direction `z l` of
  norm
at most `1`, orthogonal to the other vectors, with `δ ≤ ⟪x l, z l⟫`. The derivatives of a function
of the family are then controlled by its size, with a constant that does not depend on the number
of variables. The book takes `δ = 1 / 8`. -/
theorem abs_integral_iteratedFDeriv_stdGaussian_le_of_widelySpread {κ : Type*} [Fintype κ]
    [DecidableEq κ] {x z : κ → E} {δ : ℝ} (hδ : 0 < δ) (hz : ∀ l, ‖z l‖ ≤ 1)
    (hxz : ∀ l, δ ≤ ⟪x l, z l⟫) (horth : ∀ l l', l ≠ l' → ⟪x l', z l⟫ = 0) {k : ℕ}
    (m : Fin k → κ) {V : (κ → ℝ) → ℝ} (hV : ContDiff ℝ k V)
    (hb : ∀ j ≤ k, ∃ C, ∀ y, ‖iteratedFDeriv ℝ j V y‖ ≤ C) {B : ℝ} (hB : ∀ y, |V y| ≤ B) :
    |∫ g, iteratedFDeriv ℝ k V (fun l => ⟪x l, g⟫) (fun i => Pi.single (m i) 1)
        ∂stdGaussian E| ≤ √(k ! : ℝ) * δ⁻¹ ^ k * B := by
  set Φ : E →L[ℝ] κ → ℝ := ContinuousLinearMap.pi fun l => innerSL ℝ (x l) with hΦ
  set e : Fin k → E := fun i => ⟪x (m i), z (m i)⟫⁻¹ • z (m i) with he
  have hpos (l : κ) : 0 < ⟪x l, z l⟫ := hδ.trans_le (hxz l)
  have hΦe (i : Fin k) : Φ (e i) = Pi.single (m i) 1 := by
    funext l
    simp only [hΦ, he, ContinuousLinearMap.pi_apply, innerSL_apply_apply, real_inner_smul_right]
    rcases eq_or_ne l (m i) with rfl | hl
    · rw [Pi.single_eq_same, inv_mul_cancel₀ (hpos _).ne']
    · rw [Pi.single_eq_of_ne hl, horth _ _ hl.symm, mul_zero]
  have hnorm (i : Fin k) : ‖e i‖ ≤ δ⁻¹ := by
    rw [he, norm_smul, norm_inv, Real.norm_of_nonneg (hpos _).le]
    exact (mul_le_of_le_one_right (inv_nonneg.2 (hpos _).le) (hz _)).trans
      (inv_anti₀ hδ (hxz _))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine (abs_integral_iteratedFDeriv_comp_stdGaussian_le Φ e hΦe hV hb hB).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hB0
  refine (prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hnorm i).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin]

end Integration

/-- **The mean of an average of high derivatives over a random family of fields.** Let the fields be
`⟪x s l, g⟫` for a standard Gaussian vector `g`, where `s` has a finite law `μ`. Suppose that
outside a set `A` the family `x s` is widely spread. Then the mean over `g` of the `μ`-average of
`f s` times a derivative of order `k` of `V` is controlled by the size of `V`, up to the mass of `A`
times the size of the derivative. This is the estimate of (9.85)-(9.86) in Talagrand, *Mean Field
Models for Spin Glasses*, Volume II, without the perceptron model. -/
theorem abs_integral_integral_mul_iteratedFDeriv_le_of_widelySpread {κ S : Type*} [Fintype κ]
    [DecidableEq κ] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] {x : S → κ → E}
    (hx : Measurable x) {δ : ℝ} (hδ : 0 < δ) {A : Set S}
    (hA : ∀ s ∉ A, ∃ z : κ → E, (∀ l, ‖z l‖ ≤ 1) ∧ (∀ l, δ ≤ ⟪x s l, z l⟫) ∧
      ∀ l l', l ≠ l' → ⟪x s l', z l⟫ = 0)
    {k : ℕ} (m : Fin k → κ) {V : (κ → ℝ) → ℝ} (hV : ContDiff ℝ k V)
    (hb : ∀ j ≤ k, ∃ C, ∀ y, ‖iteratedFDeriv ℝ j V y‖ ≤ C) {B D : ℝ} (hB : ∀ y, |V y| ≤ B)
    (hD : ∀ y, ‖iteratedFDeriv ℝ k V y‖ ≤ D) {f : S → ℝ} (hf : Measurable f) {F : ℝ}
    (hF : ∀ s, |f s| ≤ F) :
    |∫ g, ∫ s, f s * iteratedFDeriv ℝ k V (fun l => ⟪x s l, g⟫) (fun i => Pi.single (m i) 1) ∂μ
        ∂stdGaussian E| ≤
      √(k ! : ℝ) * δ⁻¹ ^ k * B * ∫ s, |f s| ∂μ + F * D * μ.real A := by
  set H : S → E → ℝ := fun s g =>
    iteratedFDeriv ℝ k V (fun l => ⟪x s l, g⟫) (fun i => Pi.single (m i) 1) with hH
  have hHD (s : S) (g : E) : |H s g| ≤ D := by
    refine ((iteratedFDeriv ℝ k V _).le_opNorm _).trans ?_
    simpa [Pi.norm_single] using hD _
  have hHm : Measurable (Function.uncurry H) := by
    have hc : Continuous fun y => iteratedFDeriv ℝ k V y (fun i => Pi.single (m i) 1) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => κ → ℝ) ℝ _).continuous.comp
        (hV.continuous_iteratedFDeriv le_rfl)
    refine hc.measurable.comp (Measurable.of_eval fun l => ?_)
    exact continuous_inner.measurable2 ((measurable_pi_apply l).comp (hx.comp measurable_fst))
      measurable_snd
  have hint : Integrable (fun p : S × E => f p.1 * H p.1 p.2) (μ.prod (stdGaussian E)) := by
    refine .of_bound ((hf.comp measurable_fst).mul hHm).aestronglyMeasurable (F * D)
      (.of_forall fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul (hF _) (hHD _ _) (abs_nonneg _) ((abs_nonneg _).trans (hF p.1))
  rw [← integral_integral_swap (f := fun s g => f s * H s g) hint]
  have hfi : Integrable f μ := .of_bound hf.aestronglyMeasurable F (.of_forall hF)
  have hA' : Integrable ((toMeasurable μ A).indicator fun _ => F * D) μ :=
    (integrable_const _).indicator (measurableSet_toMeasurable _ _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hfi.abs.const_mul (√(k ! : ℝ) * δ⁻¹ ^ k * B)).add hA')
    (.of_forall fun s => ?_)).trans_eq ?_
  · rw [integral_const_mul, norm_mul, Real.norm_eq_abs (f s), Pi.add_apply, mul_comm (√(k ! : ℝ)
      * δ⁻¹ ^ k * B)]
    have hB0 : 0 ≤ √(k ! : ℝ) * δ⁻¹ ^ k * B :=
      mul_nonneg (by positivity) ((abs_nonneg _).trans (hB 0))
    have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF s)
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    by_cases hs : s ∈ toMeasurable μ A
    · rw [Set.indicator_of_mem hs]
      refine le_add_of_nonneg_of_le (mul_nonneg (abs_nonneg _) hB0)
        (mul_le_mul (hF s) ?_ (abs_nonneg _) hF0)
      refine (norm_integral_le_of_norm_le_const (.of_forall fun g => hHD s g)).trans_eq ?_
      rw [probReal_univ, mul_one]
    · obtain ⟨z, hz, hxz, horth⟩ := hA s fun h => hs (subset_toMeasurable _ _ h)
      rw [Set.indicator_of_notMem hs, add_zero]
      exact mul_le_mul_of_nonneg_left (abs_integral_iteratedFDeriv_stdGaussian_le_of_widelySpread
        hδ hz hxz horth m hV hb hB) (abs_nonneg _)
  · rw [integral_add' (hfi.abs.const_mul _) hA', integral_const_mul,
      integral_indicator_const _ (measurableSet_toMeasurable _ _), measureReal_def,
      measure_toMeasurable, ← measureReal_def, smul_eq_mul, mul_comm (μ.real A)]

end ProbabilityTheory
