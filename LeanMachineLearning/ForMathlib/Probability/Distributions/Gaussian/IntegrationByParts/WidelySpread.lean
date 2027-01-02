/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Independent samples of a spread-out measure are widely spread

Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Proposition 9.4.4, without the
perceptron model. A family of vectors `x l` is *widely spread* if for each `l` there is a vector `z`
of norm at most `1`, orthogonal to the other members, with `δ ≤ ⟪x l, z⟫`; this is the hypothesis of
`abs_integral_iteratedFDeriv_stdGaussian_le_of_widelySpread`. If a measure `G` gives every ball of
radius `2 δ` a mass of at most `η`, then `n + 1` independent samples of a family of vectors of norm
at most `1` fail to be widely spread with probability at most `(n + 1) (3 + 2 / δ) ^ n η`.

## Main results

* `MeasureTheory.exists_dual_of_le_norm_sub_sum`
* `MeasureTheory.measureReal_pi_not_widelySpread_le`
* `MeasureTheory.exists_dual_add_orthonormal`: adding independent directions (Proposition 9.4.6).
-/

public section

open Set Metric Module
open scoped RealInnerProductSpace

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector at distance at least `δ` from the linear combinations with rational coefficients of a
finite family has a dual direction: a vector of norm at most `1`, orthogonal to the family, with
inner product at least `δ` with the vector. -/
theorem exists_dual_of_le_norm_sub_sum {κ : Type*} [Fintype κ] {x : E} {y : κ → E} {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ c : κ → ℚ, δ ≤ ‖x - ∑ i, (c i : ℝ) • y i‖) :
    ∃ z : E, ‖z‖ ≤ 1 ∧ δ ≤ ⟪x, z⟫ ∧ ∀ i, ⟪y i, z⟫ = 0 := by
  have hR (c : κ → ℝ) : δ ≤ ‖x - ∑ i, c i • y i‖ := by
    refine DenseRange.induction_on (p := fun c : κ → ℝ => δ ≤ ‖x - ∑ i, c i • y i‖)
      (DenseRange.piMap fun _ : κ => Rat.denseRange_cast (𝕜 := ℝ)) c
      (isClosed_le continuous_const (by fun_prop)) fun q => h q
  set W : Submodule ℝ E := Submodule.span ℝ (range y) with hW
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (finite_range y)
  set r : E := x - W.starProjection x with hr
  have hrW : r ∈ Wᗮ := W.sub_starProjection_mem_orthogonal x
  have hrδ : δ ≤ ‖r‖ := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (W.starProjection_apply_mem x)
    rw [hr, ← hc]
    exact hR c
  have hr0 : 0 < ‖r‖ := hδ.trans_le hrδ
  have hxr : ⟪x, r⟫ = ‖r‖ ^ 2 := by
    have h0 : ⟪W.starProjection x, r⟫ = 0 :=
      hrW _ (W.starProjection_apply_mem x)
    have h1 : ⟪r, r⟫ = ⟪x, r⟫ - ⟪W.starProjection x, r⟫ := by rw [← inner_sub_left, ← hr]
    rw [← real_inner_self_eq_norm_sq, h1, h0, sub_zero]
  refine ⟨‖r‖⁻¹ • r, (norm_smul_inv_norm (norm_pos_iff.1 hr0)).le, ?_, fun i => ?_⟩
  · rw [real_inner_smul_right, hxr, sq, inv_mul_cancel_left₀ hr0.ne']
    exact hrδ
  · rw [real_inner_smul_right, hrW _ (Submodule.subset_span (mem_range_self i)), mul_zero]

/-- The mass of the points `σ t` which are within `δ` of the span of `y` is small, if every ball of
radius `2 δ` has a small mass. -/
private theorem measureReal_exists_norm_sub_sum_lt_le {T : Type*} [MeasurableSpace T]
    {G : Measure T} [IsFiniteMeasure G] {σ : T → E} (hσ : ∀ t, ‖σ t‖ ≤ 1) {δ η : ℝ} (hδ : 0 < δ)
    (hball : ∀ y : E, G.real {t | ‖σ t - y‖ ≤ 2 * δ} ≤ η) {n : ℕ} (y : Fin n → E) :
    G.real {t | ∃ c : Fin n → ℚ, ‖σ t - ∑ i, (c i : ℝ) • y i‖ < δ} ≤ (3 + 2 / δ) ^ n * η := by
  have hη : 0 ≤ η := measureReal_nonneg.trans (hball 0)
  set W : Submodule ℝ E := Submodule.span ℝ (range y) with hW
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (finite_range y)
  have hdim : finrank ℝ W ≤ n := (finrank_range_le_card y).trans_eq (Fintype.card_fin n)
  obtain ⟨A, -, hA, hAc⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall (E := W) (x := 0)
    (r := (1 + δ).toNNReal) (ε := δ.toNNReal) (by simpa using hδ) Subset.rfl
  have hsub : {t | ∃ c : Fin n → ℚ, ‖σ t - ∑ i, (c i : ℝ) • y i‖ < δ} ⊆
      ⋃ a ∈ A, {t | ‖σ t - (a : E)‖ ≤ 2 * δ} := by
    rintro t ⟨c, hc⟩
    set p : W := ∑ i, (c i : ℝ) • ⟨y i, Submodule.subset_span (mem_range_self i)⟩ with hp
    have hpE : (p : E) = ∑ i, (c i : ℝ) • y i := by simp [hp]
    have hpn : p ∈ closedBall (0 : W) ((1 + δ).toNNReal) := by
      rw [mem_closedBall_zero_iff, Real.coe_toNNReal _ (by positivity), ← Submodule.norm_coe, hpE]
      have h := norm_le_norm_add_norm_sub (σ t) (∑ i, (c i : ℝ) • y i)
      linarith [hσ t]
    obtain ⟨a, ha, hpa⟩ := hA hpn
    refine mem_biUnion ha ?_
    have h1 : ‖(p : E) - (a : E)‖ ≤ δ := by
      rw [← Submodule.coe_sub, Submodule.norm_coe, ← dist_eq_norm]
      simpa [edist_dist, ENNReal.ofReal_le_ofReal_iff hδ.le, ENNReal.ofNNReal_toNNReal] using hpa
    calc ‖σ t - (a : E)‖ ≤ ‖σ t - p‖ + ‖(p : E) - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * δ := by rw [hpE] at h1 ⊢; linarith
  have hcard : (A.card : ℝ) ≤ (3 + 2 / δ) ^ n := by
    have h1 : (1 : ℝ) ≤ 3 + 2 / δ := by linarith [show 0 ≤ 2 / δ by positivity]
    refine le_trans ?_ (pow_le_pow_right₀ h1 hdim)
    refine hAc.trans_eq ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hδ.le]
    congr 1
    field_simp
    ring
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul A _ η fun a _ => hball (a : E)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard hη

/-- **Independent samples are widely spread** (Talagrand, Volume II, Proposition 9.4.4). -/
theorem measureReal_pi_not_widelySpread_le [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {T : Type*} [MeasurableSpace T] {G : Measure T}
    [IsProbabilityMeasure G] {σ : T → E} (hσm : Measurable σ) (hσ : ∀ t, ‖σ t‖ ≤ 1) {δ η : ℝ}
    (hδ : 0 < δ) (hball : ∀ y : E, G.real {t | ‖σ t - y‖ ≤ 2 * δ} ≤ η) (n : ℕ) :
    (Measure.pi fun _ : Fin (n + 1) => G).real
        {ts | ¬ ∀ l, ∃ z : E, ‖z‖ ≤ 1 ∧ δ ≤ ⟪σ (ts l), z⟫ ∧ ∀ l', l' ≠ l → ⟪σ (ts l'), z⟫ = 0} ≤
      (n + 1) * (3 + 2 / δ) ^ n * η := by
  set P : Measure (Fin (n + 1) → T) := Measure.pi fun _ : Fin (n + 1) => G
  set B : Fin (n + 1) → Set (Fin (n + 1) → T) := fun l =>
    {ts | ∃ c : Fin n → ℚ, ‖σ (ts l) - ∑ i, (c i : ℝ) • σ (ts (l.succAbove i))‖ < δ} with hB
  have hsub : {ts : Fin (n + 1) → T | ¬ ∀ l, ∃ z : E, ‖z‖ ≤ 1 ∧ δ ≤ ⟪σ (ts l), z⟫ ∧
      ∀ l', l' ≠ l → ⟪σ (ts l'), z⟫ = 0} ⊆ ⋃ l, B l := by
    intro ts hts
    by_contra hB'
    refine hts fun l => ?_
    have h (c : Fin n → ℚ) : δ ≤ ‖σ (ts l) - ∑ i, (c i : ℝ) • σ (ts (l.succAbove i))‖ :=
      not_lt.1 fun hc => hB' (mem_iUnion.2 ⟨l, c, hc⟩)
    obtain ⟨z, hz1, hz2, hz3⟩ := exists_dual_of_le_norm_sub_sum hδ h
    refine ⟨z, hz1, hz2, fun l' hl' => ?_⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hl'
    exact hz3 i
  have hBl (l : Fin (n + 1)) : P.real (B l) ≤ (3 + 2 / δ) ^ n * η := by
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => T) l with he
    set C : Set (T × (Fin n → T)) :=
      {p | ∃ c : Fin n → ℚ, ‖σ p.1 - ∑ i, (c i : ℝ) • σ (p.2 i)‖ < δ} with hC
    have hCm : MeasurableSet C := by
      simp only [hC, ofPred_exists]
      refine MeasurableSet.iUnion fun c => measurableSet_lt ?_ measurable_const
      refine ((hσm.comp measurable_fst).sub (Finset.measurable_fun_sum _ fun i _ => ?_)).norm
      exact (hσm.comp ((measurable_pi_apply i).comp measurable_snd)).const_smul _
    have hBC : B l = e ⁻¹' C := rfl
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => G) l
    rw [hBC, measureReal_def, hmp.measure_preimage hCm.nullMeasurableSet,
      Measure.prod_apply_symm hCm]
    have hη : 0 ≤ η := measureReal_nonneg.trans (hball 0)
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    have hf (s : Fin n → T) : G.real ((fun t => (t, s)) ⁻¹' C) ≤ (3 + 2 / δ) ^ n * η :=
      measureReal_exists_norm_sub_sum_lt_le hσ hδ hball fun i => σ (s i)
    refine (lintegral_mono fun s => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (by positivity)).2 (hf s)).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_sum fun l _ => hBl l).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one,
    mul_assoc]

/-- **A widely spread family stays widely spread after adding independent directions** (Talagrand,
*Mean Field Models for Spin Glasses*, Volume II, Proposition 9.4.6). Let `z` be dual to `x` at
level `δ`, let `e` be orthonormal and orthogonal to `x` and `z`, and let the noise `y` be
orthogonal to `z` and `e`. Then the family `a e l + b x l + y l` has the dual family
`a' e l + b' z l` at level `a a' + b b' δ`. -/
theorem exists_dual_add_orthonormal {κ : Type*} {x y z e : κ → E} {δ a a' b b' : ℝ}
    (hz : ∀ l, ‖z l‖ ≤ 1) (hxz : ∀ l, δ ≤ ⟪x l, z l⟫)
    (horth : ∀ l l', l ≠ l' → ⟪x l', z l⟫ = 0) (he : Orthonormal ℝ e)
    (hex : ∀ l l', ⟪e l, x l'⟫ = 0) (hez : ∀ l l', ⟪e l, z l'⟫ = 0)
    (hyz : ∀ l l', ⟪y l, z l'⟫ = 0) (hye : ∀ l l', ⟪y l, e l'⟫ = 0)
    (hbb : 0 ≤ b * b') (hab : a' ^ 2 + b' ^ 2 ≤ 1) :
    ∃ g : κ → E, (∀ l, ‖g l‖ ≤ 1) ∧
      (∀ l, a * a' + b * b' * δ ≤ ⟪a • e l + b • x l + y l, g l⟫) ∧
      ∀ l l', l ≠ l' → ⟪a • e l' + b • x l' + y l', g l⟫ = 0 := by
  have hinner (l l' : κ) : ⟪a • e l' + b • x l' + y l', a' • e l + b' • z l⟫ =
      a * a' * ⟪e l', e l⟫ + b * b' * ⟪x l', z l⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hez, hyz, hye, real_inner_comm (e l) (x l'), hex]
    ring
  refine ⟨fun l => a' • e l + b' • z l, fun l => ?_, fun l => ?_, fun l l' h => ?_⟩
  · refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      hez, he.1, mul_zero, mul_zero, mul_zero, add_zero, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, one_pow, mul_one]
    refine (add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _) ?_)).trans hab
    exact pow_le_one₀ (norm_nonneg _) (hz l)
  · rw [hinner, real_inner_self_eq_norm_sq, he.1, one_pow, mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hxz l) hbb)
  · rw [hinner, he.2 h.symm, horth l l' h, mul_zero, mul_zero, add_zero]

end MeasureTheory
