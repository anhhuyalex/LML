/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import TauCeti.Probability.Moments.Variance

/-!
# Self-overlap and overlap under concentration of Lipschitz functions

Let `G` be a probability measure on a Euclidean space such that every function `f` with Lipschitz
constant `1` satisfies `∫ exp (β (f - ∫ f)²) dG ≤ 4`. Let `m = ∫ σ dG` and `S = ∫ ‖σ‖² dG`. Then
`‖σ‖²` is close to `S`, and for two independent points `⟪σ, σ'⟫` is not much larger than `‖m‖²`.
The gap between the two values is `S - ‖m‖² = ∫ ‖σ - m‖² dG`.

## Main declarations

* `MeasureTheory.measureReal_le_abs_sub_integral_le_exp`: the tail bound for a Lipschitz function.
* `MeasureTheory.one_sub_le_measureReal_norm_sq_mem`: concentration of `‖σ‖²`.
* `MeasureTheory.one_sub_le_measureReal_prod_inner_le`: the upper bound for `⟪σ, σ'⟫`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 8.2, proof of
  Theorem 8.2.7. The book estimates high moments; here the exponential square integrability is used.
-/

@[expose] public section

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {G : Measure E} [IsProbabilityMeasure G] {β : ℝ}

omit [NormedAddCommGroup E] [BorelSpace E] in
/-- If `∫ exp (β (f - ∫ f)²) ≤ 4`, then `|f - ∫ f| ≥ r` with probability at most
`4 exp (-β r²)`. -/
theorem measureReal_le_abs_sub_integral_le_exp (hβ : 0 ≤ β) {f : E → ℝ}
    (hf : Integrable (fun x => Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2)) G ∧
      ∫ x, Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2) ∂G ≤ 4) {r : ℝ} (hr : 0 ≤ r) :
    G.real {x | r ≤ |f x - ∫ y, f y ∂G|} ≤ 4 * Real.exp (-(β * r ^ 2)) := by
  have h1 := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => (Real.exp_pos _).le) hf.1
    (Real.exp (β * r ^ 2))).trans hf.2
  have h2 : G.real {x | r ≤ |f x - ∫ y, f y ∂G|} ≤
      G.real {x | Real.exp (β * r ^ 2) ≤ Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2)} := by
    refine measureReal_mono fun x hx => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hβ)
    exact (pow_le_pow_left₀ hr hx 2).trans_eq (sq_abs _)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans h1

/-- The mean square deviation of a function with Lipschitz constant `1` is at most `3 / β`, and the
function is square integrable. -/
theorem memLp_two_and_integral_sq_sub_le_of_exp_sq (hβ : 0 < β) {f : E → ℝ}
    (hfl : LipschitzWith 1 f)
    (hf : Integrable (fun x => Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2)) G ∧
      ∫ x, Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2) ∂G ≤ 4) :
    MemLp f 2 G ∧ ∫ x, (f x - ∫ y, f y ∂G) ^ 2 ∂G ≤ 3 / β := by
  have hle (x : E) : β * (f x - ∫ y, f y ∂G) ^ 2 ≤ Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2) - 1 := by
    linarith [Real.add_one_le_exp (β * (f x - ∫ y, f y ∂G) ^ 2)]
  have hm : AEStronglyMeasurable (fun x => f x - ∫ y, f y ∂G) G :=
    (hfl.continuous.measurable.sub_const _).aestronglyMeasurable
  have hi : Integrable (fun x => β * (f x - ∫ y, f y ∂G) ^ 2) G :=
    (hf.1.sub (integrable_const 1)).mono' ((hm.pow 2).const_mul β) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle x)
  have hi2 : Integrable (fun x => (f x - ∫ y, f y ∂G) ^ 2) G := by
    simpa [← mul_assoc, inv_mul_cancel₀ hβ.ne'] using hi.const_mul β⁻¹
  constructor
  · refine (((memLp_two_iff_integrable_sq hm).2 hi2).add (memLp_const (∫ y, f y ∂G))).congr_norm
      hfl.continuous.measurable.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Pi.add_apply, sub_add_cancel]
  · have h1 := integral_mono hi (hf.1.sub (integrable_const 1)) hle
    rw [integral_const_mul, Pi.sub_def, integral_sub hf.1 (integrable_const 1), integral_const,
      probReal_univ, one_smul] at h1
    rw [le_div_iff₀ hβ]
    linarith [hf.2]

/-- **Concentration of the squared norm.** With `S = ∫ ‖σ‖² dG`, the bounds
`S - 3 / β - 2 r √S ≤ ‖σ‖² ≤ (√S + r)²` hold with probability at least `1 - 4 exp (-β r²)`. -/
theorem one_sub_le_measureReal_norm_sq_mem (hβ : 0 < β)
    (hG : Integrable (fun x : E => Real.exp (β * (‖x‖ - ∫ y, ‖y‖ ∂G) ^ 2)) G ∧
      ∫ x, Real.exp (β * (‖x‖ - ∫ y, ‖y‖ ∂G) ^ 2) ∂G ≤ 4) {r : ℝ} (hr : 0 ≤ r) :
    1 - 4 * Real.exp (-(β * r ^ 2)) ≤ G.real {σ | (∫ x, ‖x‖ ^ 2 ∂G) - 3 / β -
        2 * r * √(∫ x, ‖x‖ ^ 2 ∂G) ≤ ‖σ‖ ^ 2 ∧ ‖σ‖ ≤ √(∫ x, ‖x‖ ^ 2 ∂G) + r} := by
  obtain ⟨hL, hvar⟩ := memLp_two_and_integral_sq_sub_le_of_exp_sq hβ lipschitzWith_one_norm hG
  set M := ∫ y, ‖y‖ ∂G
  set S := ∫ x, ‖x‖ ^ 2 ∂G
  have hM0 : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hSM : ∫ x, (‖x‖ - M) ^ 2 ∂G = S - M ^ 2 := by
    have h1 := ProbabilityTheory.variance_eq_sub hL
    rw [ProbabilityTheory.variance_eq_integral measurable_norm.aemeasurable] at h1
    exact h1
  have hMS : M ≤ √S := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith [integral_nonneg (μ := G) fun x : E => sq_nonneg (‖x‖ - M)]
  have hcover : Set.univ ⊆ {σ : E | S - 3 / β - 2 * r * √S ≤ ‖σ‖ ^ 2 ∧ ‖σ‖ ≤ √S + r} ∪
      {σ | r ≤ |‖σ‖ - M|} := by
    intro σ _
    refine or_iff_not_imp_right.2 fun h => ?_
    obtain ⟨h1, h2⟩ : -r < ‖σ‖ - M ∧ ‖σ‖ - M < r := abs_lt.1 (not_le.1 h)
    refine ⟨?_, by linarith⟩
    have h3 : 2 * r * M ≤ 2 * r * √S := mul_le_mul_of_nonneg_left hMS (by linarith)
    have h4 : M ^ 2 - 2 * r * M ≤ ‖σ‖ ^ 2 := by
      rcases le_total r M with h5 | h5
      · linarith [pow_le_pow_left₀ (sub_nonneg.2 h5) (by linarith : M - r ≤ ‖σ‖) 2, sq_nonneg r]
      · linarith [mul_le_mul_of_nonneg_right h5 hM0, mul_nonneg hr hM0, sq_nonneg ‖σ‖]
    linarith
  have h1 := (measureReal_mono (μ := G) hcover).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h1
  linarith [measureReal_le_abs_sub_integral_le_exp hβ.le hG hr]

/-- The upper tail of the norm: `‖σ‖ > √S + r` with probability at most `4 exp (-β r²)`. -/
theorem measureReal_sqrt_add_lt_norm_le_exp (hβ : 0 < β)
    (hG : Integrable (fun x : E => Real.exp (β * (‖x‖ - ∫ y, ‖y‖ ∂G) ^ 2)) G ∧
      ∫ x, Real.exp (β * (‖x‖ - ∫ y, ‖y‖ ∂G) ^ 2) ∂G ≤ 4) {r : ℝ} (hr : 0 ≤ r) :
    G.real {σ : E | √(∫ x, ‖x‖ ^ 2 ∂G) + r < ‖σ‖} ≤ 4 * Real.exp (-(β * r ^ 2)) := by
  have h1 := one_sub_le_measureReal_norm_sq_mem hβ hG hr
  have h2 : {σ : E | √(∫ x, ‖x‖ ^ 2 ∂G) + r < ‖σ‖}ᶜ = {σ | ‖σ‖ ≤ √(∫ x, ‖x‖ ^ 2 ∂G) + r} := by
    ext σ
    simp
  have h3 := probReal_compl_eq_one_sub (μ := G)
    (measurableSet_lt (measurable_const (a := √(∫ x, ‖x‖ ^ 2 ∂G) + r)) (measurable_norm (E := E)))
  rw [h2] at h3
  have h4 : G.real {σ : E | (∫ x, ‖x‖ ^ 2 ∂G) - 3 / β - 2 * r * √(∫ x, ‖x‖ ^ 2 ∂G) ≤ ‖σ‖ ^ 2 ∧
      ‖σ‖ ≤ √(∫ x, ‖x‖ ^ 2 ∂G) + r} ≤ G.real {σ | ‖σ‖ ≤ √(∫ x, ‖x‖ ^ 2 ∂G) + r} :=
    measureReal_mono fun σ hσ => hσ.2
  linarith

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The tail bound for a linear form `σ ↦ ⟪v, σ⟫` with `‖v‖ ≤ R`. -/
theorem measureReal_inner_integral_add_le_le_exp (hβ : 0 < β)
    (hG : ∀ f : E → ℝ, LipschitzWith 1 f →
      Integrable (fun x => Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2)) G ∧
        ∫ x, Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2) ∂G ≤ 4) {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    {v : E} (hv : ‖v‖ ≤ R) :
    G.real {σ | inner ℝ v (∫ x, x ∂G) + r * R ≤ inner ℝ v σ} ≤ 4 * Real.exp (-(β * r ^ 2)) := by
  have hid : Integrable (fun x : E => x) G := (integrable_norm_iff (by fun_prop)).1
    ((memLp_two_and_integral_sq_sub_le_of_exp_sq hβ lipschitzWith_one_norm
      (hG _ lipschitzWith_one_norm)).1.integrable one_le_two)
  have hL : LipschitzWith 1 fun x : E => R⁻¹ * inner ℝ v x := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, ← mul_sub, ← inner_sub_right, abs_mul, abs_inv, abs_of_pos hR, dist_eq_norm,
      NNReal.coe_one, one_mul, inv_mul_le_iff₀ hR]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  refine le_trans (measureReal_mono fun σ hσ => ?_)
    (measureReal_le_abs_sub_integral_le_exp hβ.le (hG _ hL) hr)
  have hmean : ∫ y, R⁻¹ * inner ℝ v y ∂G = R⁻¹ * inner ℝ v (∫ x, x ∂G) := by
    rw [integral_const_mul, integral_inner hid]
  change r ≤ |_|
  rw [hmean, ← mul_sub]
  refine le_trans ?_ (le_abs_self _)
  rw [le_inv_mul_iff₀ hR]
  have h1 : inner ℝ v (∫ x, x ∂G) + r * R ≤ inner ℝ v σ := hσ
  linarith

/-- The tail bound for `⟪σ, σ'⟫ - ⟪σ, m⟫` for two independent points, on the event `‖σ‖ ≤ R`. -/
theorem measureReal_prod_inner_integral_add_le_le_exp (hβ : 0 < β)
    (hG : ∀ f : E → ℝ, LipschitzWith 1 f →
      Integrable (fun x => Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2)) G ∧
        ∫ x, Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2) ∂G ≤ 4) {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    (G.prod G).real {q | ‖q.1‖ ≤ R ∧ inner ℝ q.1 (∫ x, x ∂G) + r * R ≤ inner ℝ q.1 q.2} ≤
      4 * Real.exp (-(β * r ^ 2)) := by
  set m := ∫ x, x ∂G
  have hDm : MeasurableSet {q : E × E | ‖q.1‖ ≤ R ∧ inner ℝ q.1 m + r * R ≤ inner ℝ q.1 q.2} :=
    (measurableSet_le (f := fun q : E × E => ‖q.1‖) (by fun_prop) measurable_const).inter
      (measurableSet_le (f := fun q : E × E => inner ℝ q.1 m + r * R)
        (g := fun q => inner ℝ q.1 q.2) (by fun_prop) (by fun_prop))
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [Measure.prod_apply hDm]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (4 * Real.exp (-(β * r ^ 2))))
    fun σ => ?_).trans_eq (by simp)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hσ : ‖σ‖ ≤ R
  · refine le_trans (measureReal_mono (s₂ := {σ' | inner ℝ σ m + r * R ≤ inner ℝ σ σ'})
      fun σ' h => ?_) (measureReal_inner_integral_add_le_le_exp hβ hG hR hr hσ)
    exact And.right (show ‖σ‖ ≤ R ∧ inner ℝ σ m + r * R ≤ inner ℝ σ σ' from h)
  · have h1 : Prod.mk σ ⁻¹' {q : E × E | ‖q.1‖ ≤ R ∧ inner ℝ q.1 m + r * R ≤ inner ℝ q.1 q.2} =
        ∅ := Set.eq_empty_of_forall_notMem fun σ' h =>
      hσ (show ‖σ‖ ≤ R ∧ inner ℝ σ m + r * R ≤ inner ℝ σ σ' from h).1
    rw [h1, measureReal_empty]
    positivity

/-- **Upper bound for the overlap of two independent points.** With `m = ∫ σ dG`,
`S = ∫ ‖σ‖² dG` and `R = √S + r`, the bound `⟪σ, σ'⟫ ≤ ‖m‖² + 2 r R` holds with
`G ⊗ G`-probability at least `1 - 12 exp (-β r²)`. -/
theorem one_sub_le_measureReal_prod_inner_le (hβ : 0 < β)
    (hG : ∀ f : E → ℝ, LipschitzWith 1 f →
      Integrable (fun x => Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2)) G ∧
        ∫ x, Real.exp (β * (f x - ∫ y, f y ∂G) ^ 2) ∂G ≤ 4) {r : ℝ} (hr : 0 < r) :
    1 - 12 * Real.exp (-(β * r ^ 2)) ≤ (G.prod G).real {q | inner ℝ q.1 q.2 ≤
        ‖∫ x, x ∂G‖ ^ 2 + 2 * r * (√(∫ x, ‖x‖ ^ 2 ∂G) + r)} := by
  have hGn := hG _ lipschitzWith_one_norm
  have hL := (memLp_two_and_integral_sq_sub_le_of_exp_sq hβ lipschitzWith_one_norm hGn).1
  set m := ∫ x, x ∂G
  set S := ∫ x, ‖x‖ ^ 2 ∂G
  set R := √S + r
  have hR : 0 < R := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hr
  have hmR : ‖m‖ ≤ R := by
    have h1 : ‖m‖ ≤ ∫ x, ‖x‖ ∂G := norm_integral_le_integral_norm _
    have h2 : (∫ x, ‖x‖ ∂G) ^ 2 ≤ S := by
      simpa using ProbabilityTheory.variance_nonneg (fun x : E => ‖x‖) G |>.trans_eq
        (ProbabilityTheory.variance_eq_sub hL)
    linarith [Real.le_sqrt_of_sq_le h2]
  -- the exceptional set of the first point, and the exceptional set of pairs
  set B : Set E := {σ | R < ‖σ‖} ∪ {σ | inner ℝ m m + r * R ≤ inner ℝ m σ}
  set D : Set (E × E) := {q | ‖q.1‖ ≤ R ∧ inner ℝ q.1 m + r * R ≤ inner ℝ q.1 q.2}
  have hB : G.real B ≤ 8 * Real.exp (-(β * r ^ 2)) := by
    linarith [measureReal_union_le (μ := G) {σ : E | R < ‖σ‖}
      {σ | inner ℝ m m + r * R ≤ inner ℝ m σ}, measureReal_sqrt_add_lt_norm_le_exp hβ hGn hr.le,
      measureReal_inner_integral_add_le_le_exp hβ hG hR hr.le hmR]
  have hD : (G.prod G).real D ≤ 4 * Real.exp (-(β * r ^ 2)) :=
    measureReal_prod_inner_integral_add_le_le_exp hβ hG hR hr.le
  have hcover : Set.univ ⊆ {q : E × E | inner ℝ q.1 q.2 ≤ ‖m‖ ^ 2 + 2 * r * R} ∪
      (B ×ˢ Set.univ ∪ D) := by
    intro q _
    refine or_iff_not_imp_right.2 fun h => ?_
    simp only [B, D, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq,
      not_or, not_lt, not_le, not_and] at h
    have h1 := h.2 h.1.1
    have h2 := h.1.2
    rw [real_inner_comm, real_inner_self_eq_norm_sq] at h2
    change inner ℝ q.1 q.2 ≤ _
    linarith
  have h1 := (measureReal_mono (μ := G.prod G) hcover).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [probReal_univ, measureReal_prod_prod, probReal_univ, mul_one] at h1
  linarith

end MeasureTheory
