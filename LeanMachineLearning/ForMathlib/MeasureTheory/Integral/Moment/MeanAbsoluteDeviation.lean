/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-!
# Mean absolute deviations

The mean absolute deviation of a function of two independent variables is at most the mean of its
deviation for a fixed first variable plus the deviation of the conditional mean. If a function has
mean zero, its integral over a set is at most half of its mean absolute value. A perturbation by at
most `c` changes the mean absolute deviation by at most `2 c`. The mean distance `∫ ‖F - c‖` to a
constant is Lipschitz in `F`, for the norm of `L¹`, and in `c`. The mean absolute deviation is at
most twice the mean distance to any point. The mean absolute deviation is continuous under bounded
almost-everywhere convergence. Convergence in mean to a constant is stable under approximation, also
if the probability spaces vary, and it follows from an upper bound for the functions and a lower
bound for their integrals. If every approximation converges in mean and the errors tend to zero,
then the limits of the approximations converge to the limit in mean. A shift of a symmetric law does
not decrease the mean norm. The means of the two one-sided deviations from the mean are equal.
-/

@[expose] public section

namespace MeasureTheory

/-- **The mean absolute deviation on a product space** is at most the mean of the deviations of the
sections plus the deviation of the means of the sections. -/
theorem integral_norm_sub_integral_prod_le {S Ω E : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure S} {ν : Measure Ω} [IsFiniteMeasure μ]
    [IsProbabilityMeasure ν] {f : S × Ω → E} (hf : Integrable f (μ.prod ν)) (c : E) :
    ∫ x, ‖f x - c‖ ∂(μ.prod ν) ≤
      ∫ s, ∫ ω, ‖f (s, ω) - ∫ ω', f (s, ω') ∂ν‖ ∂ν ∂μ + ∫ s, ‖∫ ω, f (s, ω) ∂ν - c‖ ∂μ := by
  have h1 : Integrable (fun x : S × Ω => f x - ∫ ω', f (x.1, ω') ∂ν) (μ.prod ν) :=
    hf.sub (hf.integral_prod_left.comp_fst ν)
  have h2 : Integrable (fun s => ∫ ω, f (s, ω) ∂ν - c) μ :=
    hf.integral_prod_left.sub (integrable_const c)
  rw [← integral_prod (fun x : S × Ω => ‖f x - ∫ ω', f (x.1, ω') ∂ν‖) h1.norm,
    show ∫ s, ‖∫ ω, f (s, ω) ∂ν - c‖ ∂μ = ∫ x : S × Ω, ‖∫ ω, f (x.1, ω) ∂ν - c‖ ∂(μ.prod ν) by
      simpa using (integral_fun_fst (μ := μ) (ν := ν) fun s => ‖∫ ω, f (s, ω) ∂ν - c‖).symm,
    ← integral_add h1.norm (h2.norm.comp_fst ν)]
  exact integral_mono (hf.sub (integrable_const c)).norm (h1.norm.add (h2.norm.comp_fst ν))
    fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- **Integrability on a product space from the mean absolute deviations of the sections.** If the
sections of `f` are integrable, and their integrals and a bound of their mean absolute deviations
are integrable functions of the first variable, then `f` is integrable. -/
theorem integrable_prod_of_integral_norm_sub_integral_le {S Ω E : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure S} {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : S × Ω → E} (hf : AEStronglyMeasurable f (μ.prod ν))
    (hfi : ∀ᵐ s ∂μ, Integrable (fun ω => f (s, ω)) ν) {g : S → ℝ} (hg : Integrable g μ)
    (hfg : ∀ᵐ s ∂μ, ∫ ω, ‖f (s, ω) - ∫ ω', f (s, ω') ∂ν‖ ∂ν ≤ g s)
    (hm : Integrable (fun s => ∫ ω, f (s, ω) ∂ν) μ) : Integrable f (μ.prod ν) := by
  refine (integrable_prod_iff hf).2
    ⟨hfi, (hg.add hm.norm).mono' hf.norm.integral_prod_right' ?_⟩
  filter_upwards [hfi, hfg] with s hs hsg
  have h : Integrable (fun ω => ‖f (s, ω) - ∫ ω', f (s, ω') ∂ν‖) ν :=
    (hs.sub (integrable_const _)).norm
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine (integral_mono hs.norm (h.add (integrable_const _)) fun ω =>
    norm_le_norm_sub_add _ (∫ ω', f (s, ω') ∂ν)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h (integrable_const _)]
  simpa using hsg

/-- If a function has the integral zero, then its integral over a set is at most half of its norm in
`L¹`: the integrals over the set and over the complement have the same norm. -/
theorem two_mul_norm_setIntegral_le {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : α → E} (hr : Integrable r μ)
    (h0 : ∫ x, r x ∂μ = 0) {A : Set α} (hA : MeasurableSet A) :
    2 * ‖∫ x in A, r x ∂μ‖ ≤ ∫ x, ‖r x‖ ∂μ := by
  have h1 : ‖∫ x in A, r x ∂μ‖ = ‖∫ x in Aᶜ, r x ∂μ‖ := by
    rw [← norm_neg, ← zero_sub, ← h0, ← integral_add_compl hA hr, add_sub_cancel_left]
  rw [two_mul, ← integral_add_compl hA hr.norm]
  nth_rewrite 2 [h1]
  exact add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)

/-- **The two one-sided mean deviations are equal**, each being half the mean absolute deviation. -/
theorem integral_max_sub_integral_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Integrable Z μ) :
    ∫ ω, max (Z ω - ∫ ω, Z ω ∂μ) 0 ∂μ = (∫ ω, |Z ω - ∫ ω, Z ω ∂μ| ∂μ) / 2 ∧
      ∫ ω, max (∫ ω, Z ω ∂μ - Z ω) 0 ∂μ = (∫ ω, |Z ω - ∫ ω, Z ω ∂μ| ∂μ) / 2 := by
  set m := ∫ ω, Z ω ∂μ with hm
  have hi : Integrable (fun ω ↦ Z ω - m) μ := hZ.sub (integrable_const m)
  have h0 : ∫ ω, (Z ω - m) ∂μ = 0 := by
    rw [integral_sub hZ (integrable_const m)]
    simp [hm]
  have h1 (ω : Ω) : max (Z ω - m) 0 = (|Z ω - m| + (Z ω - m)) / 2 := by
    rcases le_total (Z ω - m) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]
      ring
    · rw [max_eq_left h, abs_of_nonneg h]
      ring
  have h2 (ω : Ω) : max (m - Z ω) 0 = (|Z ω - m| - (Z ω - m)) / 2 := by
    rcases le_total (Z ω - m) 0 with h | h
    · rw [max_eq_left (by linarith), abs_of_nonpos h]
      ring
    · rw [max_eq_right (by linarith), abs_of_nonneg h]
      ring
  simp only [h1, h2, integral_div, integral_add hi.abs hi, integral_sub hi.abs hi, h0, add_zero,
    sub_zero, and_self]

/-- **The mean absolute deviation on a product space** is at most the sum of the means of the
deviations in each of the two variables, for the other variable fixed. -/
theorem integral_abs_sub_integral_prod_le_add {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {μ : Measure S} {ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : S × Ω → ℝ} (hf : Integrable f (μ.prod ν)) :
    ∫ x, |f x - ∫ y, f y ∂(μ.prod ν)| ∂(μ.prod ν) ≤
      ∫ s, ∫ ω, |f (s, ω) - ∫ ω', f (s, ω') ∂ν| ∂ν ∂μ +
        ∫ ω, ∫ s, |f (s, ω) - ∫ s', f (s', ω) ∂μ| ∂μ ∂ν := by
  refine (integral_norm_sub_integral_prod_le hf _).trans (add_le_add le_rfl ?_)
  have h1 : Integrable (fun x : S × Ω => f x - ∫ s', f (s', x.2) ∂μ) (μ.prod ν) :=
    hf.sub (hf.integral_prod_right.comp_snd μ)
  rw [← integral_integral_swap (f := fun s ω => |f (s, ω) - ∫ s', f (s', ω) ∂μ|) h1.abs]
  refine integral_mono_ae (hf.integral_prod_left.sub (integrable_const _)).abs
    h1.abs.integral_prod_left ?_
  filter_upwards [hf.prod_right_ae] with s hs
  rw [integral_prod_symm f hf, ← integral_sub hs hf.integral_prod_right]
  exact abs_integral_le_integral_abs

/-- **The mean absolute deviation under a bounded perturbation:** if `|X - Y| ≤ c` almost surely,
then `𝔼 |X - 𝔼 X| ≤ 𝔼 |Y - 𝔼 Y| + 2 c`. -/
theorem integral_abs_sub_integral_le_of_ae_abs_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Integrable X μ)
    (hY : Integrable Y μ) {c : ℝ} (hXY : ∀ᵐ ω ∂μ, |X ω - Y ω| ≤ c) :
    ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ∂μ ≤ ∫ ω, |Y ω - ∫ ω', Y ω' ∂μ| ∂μ + 2 * c := by
  have hmean : |∫ ω, X ω ∂μ - ∫ ω, Y ω ∂μ| ≤ c := by
    have h := norm_integral_le_of_ae_norm_le (μ := μ) (f := fun ω => X ω - Y ω)
      (hXY.mono fun ω h => (Real.norm_eq_abs _).trans_le h)
    rwa [integral_sub hX hY, Real.norm_eq_abs] at h
  have hdev : Integrable (fun ω => |Y ω - ∫ ω', Y ω' ∂μ|) μ :=
    (hY.sub (integrable_const _)).abs
  calc ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ∂μ
      ≤ ∫ ω, (|Y ω - ∫ ω', Y ω' ∂μ| + 2 * c) ∂μ := by
        refine integral_mono_ae (hX.sub (integrable_const _)).abs
          (hdev.add (integrable_const _)) (hXY.mono fun ω h => ?_)
        have h3 := abs_add_three (Y ω - ∫ ω', Y ω' ∂μ) (X ω - Y ω)
          (∫ ω', Y ω' ∂μ - ∫ ω', X ω' ∂μ)
        rw [abs_sub_comm (∫ ω', Y ω' ∂μ)] at h3
        have h4 : Y ω - ∫ ω', Y ω' ∂μ + (X ω - Y ω) + (∫ ω', Y ω' ∂μ - ∫ ω', X ω' ∂μ) =
            X ω - ∫ ω', X ω' ∂μ := by ring
        rw [h4] at h3
        linarith
    _ = ∫ ω, |Y ω - ∫ ω', Y ω' ∂μ| ∂μ + 2 * c := by
        rw [integral_add hdev (integrable_const _), integral_const, probReal_univ, one_smul]

/-- **The mean distance to a constant is Lipschitz** in the function, for the norm of `L¹`, and in
the constant: `|∫ ‖F - c‖ - ∫ ‖G - d‖| ≤ ∫ ‖F - G‖ + ‖c - d‖ μ(Ω)`. -/
theorem abs_integral_norm_sub_sub_integral_norm_sub_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ] {F G : Ω → E}
    (hF : Integrable F μ) (hG : Integrable G μ) (c d : E) :
    |∫ ω, ‖F ω - c‖ ∂μ - ∫ ω, ‖G ω - d‖ ∂μ| ≤
      ∫ ω, ‖F ω - G ω‖ ∂μ + ‖c - d‖ * μ.real Set.univ := by
  have h1 : Integrable (fun ω => ‖F ω - c‖) μ := (hF.sub (integrable_const c)).norm
  have h2 : Integrable (fun ω => ‖G ω - d‖) μ := (hG.sub (integrable_const d)).norm
  have h3 : Integrable (fun ω => ‖F ω - G ω‖) μ := (hF.sub hG).norm
  rw [← integral_sub h1 h2]
  refine (abs_integral_le_integral_abs.trans (integral_mono (h1.sub h2).abs
    (h3.add (integrable_const ‖c - d‖)) fun ω => ?_)).trans_eq ?_
  · refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_comm]
    exact norm_sub_le _ _
  · refine (integral_add h3 (integrable_const _)).trans ?_
    rw [integral_const, smul_eq_mul, mul_comm]

/-- The mean distance of a function to a point changes by at most the distance of the points. -/
theorem integral_norm_sub_le_add_norm_sub {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] {ρ : Measure A} [IsProbabilityMeasure ρ] {X : A → E}
    {p : E} (hX : Integrable (fun ω => X ω - p) ρ) (q : E) :
    ∫ ω, ‖X ω - q‖ ∂ρ ≤ ∫ ω, ‖X ω - p‖ ∂ρ + ‖p - q‖ := by
  refine (integral_mono_of_nonneg (.of_forall fun ω => norm_nonneg _)
    (hX.norm.add (integrable_const ‖p - q‖)) (.of_forall fun ω =>
      norm_sub_le_norm_sub_add_norm_sub _ _ _)).trans_eq
        ((integral_add hX.norm (integrable_const _)).trans ?_)
  simp

/-- **The mean absolute deviation from the mean** is at most twice the mean distance to any
point. -/
theorem integral_norm_sub_integral_le_two_mul {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {ρ : Measure A}
    [IsProbabilityMeasure ρ] {X : A → E} (hX : Integrable X ρ) (p : E) :
    ∫ ω, ‖X ω - ∫ ω', X ω' ∂ρ‖ ∂ρ ≤ 2 * ∫ ω, ‖X ω - p‖ ∂ρ := by
  have hp : Integrable (fun ω => X ω - p) ρ := hX.sub (integrable_const p)
  refine (integral_norm_sub_le_add_norm_sub hp _).trans ?_
  rw [two_mul, norm_sub_rev]
  refine add_le_add le_rfl ?_
  have e : ∫ ω, X ω ∂ρ - p = ∫ ω, (X ω - p) ∂ρ := by
    rw [integral_sub hX (integrable_const p), integral_const, probReal_univ, one_smul]
  exact e ▸ norm_integral_le_integral_norm _

open Filter Topology in
/-- **Convergence in mean to a constant is stable under approximation,** on probability spaces that
may vary with `i`. Suppose that for every `ε > 0` there are functions `Y i` that converge in mean to
a point `q` with `‖q - p‖ ≤ ε`, and that `∫ ‖X i - Y i‖ ≤ ε` for almost all `i`. Then `X i`
converges in mean to `p`. -/
theorem tendsto_integral_norm_sub_of_forall_exists {ι E : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [NormedAddCommGroup E] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι} {X : ∀ i, Ω i → E} {p : E}
    (h : ∀ ε > 0, ∃ (Y : ∀ i, Ω i → E) (q : E), ‖q - p‖ ≤ ε ∧
      Tendsto (fun i => ∫ ω, ‖Y i ω - q‖ ∂P i) l (𝓝 0) ∧
      ∀ᶠ i in l, Integrable (Y i) (P i) ∧ Integrable (fun ω => X i ω - Y i ω) (P i) ∧
        ∫ ω, ‖X i ω - Y i ω‖ ∂P i ≤ ε) :
    Tendsto (fun i => ∫ ω, ‖X i ω - p‖ ∂P i) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨Y, q, hq, hY, hXY⟩ := h (η / 4) (by positivity)
  filter_upwards [hY.eventually_lt_const (by positivity : 0 < η / 4), hXY] with i h1 h2
  obtain ⟨hYi, hD, h3⟩ := h2
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hYq : Integrable (fun ω => ‖Y i ω - q‖) (P i) := (hYi.sub (integrable_const q)).norm
  have hX : Integrable (fun ω => X i ω - q) (P i) :=
    (hD.add (hYi.sub (integrable_const q))).congr (.of_forall fun ω => by simp)
  have h4 : ∫ ω, ‖X i ω - q‖ ∂P i ≤ ∫ ω, ‖X i ω - Y i ω‖ ∂P i + ∫ ω, ‖Y i ω - q‖ ∂P i :=
    (integral_mono hX.norm (hD.norm.add hYq) fun ω =>
      norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq (integral_add hD.norm hYq)
  linarith [integral_norm_sub_le_add_norm_sub hX p]

open Filter Topology in
/-- **Existence of a limit in mean from approximations,** on probability spaces that may vary with
`i`. For every `j` let `Y j i` converge in mean to `p j`, and let `∫ ‖X i - Y j i‖ ≤ ε j` for almost
all `i`. If `ε j → 0`, then the points `p j` converge, and `X i` converges in mean to their limit.
-/
theorem exists_tendsto_integral_norm_sub_of_forall {ι J E : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [NormedAddCommGroup E] [CompleteSpace E] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι} [l.NeBot] {k : Filter J} [k.NeBot]
    {X : ∀ i, Ω i → E} {Y : J → ∀ i, Ω i → E} {p : J → E} {ε : J → ℝ} (hε : Tendsto ε k (𝓝 0))
    (hY : ∀ j, Tendsto (fun i => ∫ ω, ‖Y j i ω - p j‖ ∂P i) l (𝓝 0))
    (h : ∀ j, ∀ᶠ i in l, Integrable (Y j i) (P i) ∧ Integrable (fun ω => X i ω - Y j i ω) (P i) ∧
      ∫ ω, ‖X i ω - Y j i ω‖ ∂P i ≤ ε j) :
    ∃ q, Tendsto p k (𝓝 q) ∧ Tendsto (fun i => ∫ ω, ‖X i ω - q‖ ∂P i) l (𝓝 0) := by
  -- the distance of `X i` to the constant `p j`
  have hX (j : J) : ∀ᶠ i in l, Integrable (fun ω => X i ω - p j) (P i) ∧
      ∫ ω, ‖X i ω - p j‖ ∂P i ≤ ε j + ∫ ω, ‖Y j i ω - p j‖ ∂P i := (h j).mono fun i hi => by
    have hYp := hi.1.sub (integrable_const (p j))
    refine ⟨(hi.2.1.add hYp).congr (.of_forall fun ω => sub_add_sub_cancel _ _ _), ?_⟩
    exact (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hi.2.1.norm.add hYp.norm)
      (.of_forall fun ω => norm_sub_le_norm_sub_add_norm_sub _ _ _)).trans
        ((integral_add hi.2.1.norm hYp.norm).trans_le (add_le_add_left hi.2.2 _))
  have hp (j j' : J) : ‖p j - p j'‖ ≤ ε j + ε j' := by
    have h0 := ((hY j).const_add (ε j)).add ((hY j').const_add (ε j'))
    rw [add_zero, add_zero] at h0
    refine ge_of_tendsto h0 ?_
    filter_upwards [hX j, hX j'] with i h1 h2
    have h3 := integral_mono (μ := P i) (integrable_const ‖p j - p j'‖) (h1.1.norm.add h2.1.norm)
      fun ω => by simpa [norm_sub_rev (p j)] using norm_sub_le_norm_sub_add_norm_sub (p j) (X i ω) _
    rw [integral_const, probReal_univ, one_smul, integral_add' h1.1.norm h2.1.norm] at h3
    exact h3.trans (add_le_add h1.2 h2.2)
  have hc : Cauchy (map p k) := Metric.cauchy_iff.2 ⟨inferInstance, fun η hη =>
    ⟨p '' {j | ε j < η / 2}, image_mem_map (hε.eventually_lt_const (half_pos hη)), by
      rintro _ ⟨j, hj, rfl⟩ _ ⟨j', hj', rfl⟩
      rw [dist_eq_norm]
      linarith [hp j j', Set.mem_ofPred_eq ▸ hj, Set.mem_ofPred_eq ▸ hj']⟩⟩
  obtain ⟨q, hq⟩ := CompleteSpace.complete hc
  refine ⟨q, hq, tendsto_integral_norm_sub_of_forall_exists fun η hη => ?_⟩
  obtain ⟨j, h1, h2⟩ := ((hε.eventually_le_const hη).and
    ((tendsto_iff_norm_sub_tendsto_zero.1 hq).eventually_le_const hη)).exists
  exact ⟨Y j, p j, h2, hY j, (h j).mono fun i hi => ⟨hi.1, hi.2.1, hi.2.2.trans h1⟩⟩

open Filter Topology in
/-- **Convergence in mean to a constant from an upper bound for the functions and a lower bound for
the integrals,** on probability spaces that may vary with `i`. Suppose that for every `ε > 0` there
are functions `Y i ≥ X i` that converge in mean to a number `q ≤ p + ε`, and that the integral of
`X i` is eventually at least `p - ε`. Then `X i` converges in mean to `p`. No lower bound for the
functions `X i` is needed. -/
theorem tendsto_integral_abs_sub_of_forall_exists_le {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {l : Filter ι} {X : ∀ i, Ω i → ℝ} {p : ℝ} (hX : ∀ᶠ i in l, Integrable (X i) (P i))
    (hp : ∀ ε > 0, ∀ᶠ i in l, p - ε ≤ ∫ ω, X i ω ∂P i)
    (h : ∀ ε > 0, ∃ (Y : ∀ i, Ω i → ℝ) (q : ℝ), q ≤ p + ε ∧
      Tendsto (fun i => ∫ ω, |Y i ω - q| ∂P i) l (𝓝 0) ∧
      ∀ᶠ i in l, Integrable (Y i) (P i) ∧ X i ≤ᵐ[P i] Y i) :
    Tendsto (fun i => ∫ ω, |X i ω - p| ∂P i) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨Y, q, hq, hY, hXY⟩ := h (η / 8) (by positivity)
  filter_upwards [hX, hp (η / 8) (by positivity), hXY,
    hY.eventually_lt_const (by positivity : 0 < η / 8)] with i hXi h1 ⟨hYi, hle⟩ h2
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hYq : Integrable (fun ω => 2 * |Y i ω - q|) (P i) :=
    (hYi.sub (integrable_const q)).abs.const_mul 2
  have hXc : Integrable (fun ω => 2 * (η / 8) + p - X i ω) (P i) := (integrable_const _).sub hXi
  -- the distance is at most `2 |Y - q| + 2 (q - p)⁺ + p - X`
  have h3 : ∫ ω, |X i ω - p| ∂P i ≤ ∫ ω, (2 * |Y i ω - q| + (2 * (η / 8) + p - X i ω)) ∂P i := by
    refine integral_mono_ae (hXi.sub (integrable_const p)).abs
      (hYq.add hXc) (hle.mono fun ω hω => ?_)
    have h4 := le_abs_self (Y i ω - q)
    have h5 := abs_nonneg (Y i ω - q)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [integral_add hYq hXc, integral_const_mul, integral_sub (integrable_const _) hXi] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  linarith

open Filter Topology in
/-- **The mean distance to a constant is continuous in `L¹`:** if `F i → G` in `L¹` and `c i → d`,
then `∫ ‖F i - c i‖ → ∫ ‖G - d‖`. -/
theorem tendsto_integral_norm_sub_of_tendsto {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι}
    {F : ι → Ω → E} {G : Ω → E} {c : ι → E} {d : E} (hF : ∀ᶠ i in l, Integrable (F i) μ)
    (hG : Integrable G μ) (h : Tendsto (fun i => ∫ ω, ‖F i ω - G ω‖ ∂μ) l (𝓝 0))
    (hc : Tendsto c l (𝓝 d)) :
    Tendsto (fun i => ∫ ω, ‖F i ω - c i‖ ∂μ) l (𝓝 (∫ ω, ‖G ω - d‖ ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 := h.add ((tendsto_iff_norm_sub_tendsto_zero.1 hc).mul_const (μ.real Set.univ))
  rw [zero_mul, add_zero] at h0
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hF.mono fun i hi =>
    abs_integral_norm_sub_sub_integral_norm_sub_le hi hG (c i) d) h0

open Filter Topology in
/-- **Bounded convergence of the mean absolute deviation**: if `X i → Y` almost everywhere along a
countably generated filter and eventually `‖X i‖ ≤ B` almost everywhere, then
`∫ ‖X i - ∫ X i‖ → ∫ ‖Y - ∫ Y‖` for a finite measure. -/
theorem tendsto_integral_norm_sub_integral_of_ae_tendsto {Ω ι E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ] {l : Filter ι}
    [l.IsCountablyGenerated] {X : ι → Ω → E} {Y : Ω → E} {B : ℝ}
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (X i) μ) (hB : ∀ᶠ i in l, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ B)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun i => X i ω) l (𝓝 (Y ω))) :
    Tendsto (fun i => ∫ ω, ‖X i ω - ∫ ω', X i ω' ∂μ‖ ∂μ) l (𝓝 (∫ ω, ‖Y ω - ∫ ω', Y ω' ∂μ‖ ∂μ)) := by
  have hmean : Tendsto (fun i => ∫ ω, X i ω ∂μ) l (𝓝 (∫ ω, Y ω ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => B) hm hB (integrable_const B) hlim
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B + B * μ.real Set.univ)
    (hm.mono fun i hi => (hi.sub aestronglyMeasurable_const).norm) ?_ (integrable_const _)
    (hlim.mono fun ω hω => (hω.sub hmean).norm)
  filter_upwards [hB] with i hi
  have hmi := norm_integral_le_of_norm_le_const (μ := μ) (C := B) hi
  filter_upwards [hi] with ω hω
  rw [norm_norm]
  exact (norm_sub_le _ _).trans (add_le_add hω hmi)

/-- **A shift does not decrease the mean norm of a symmetric law:** `∫ ‖x‖ ≤ ∫ ‖c + x‖`. -/
theorem integral_norm_le_integral_norm_const_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    [μ.IsNegInvariant] (hμ : Integrable (fun x => x) μ) (c : E) :
    ∫ x, ‖x‖ ∂μ ≤ ∫ x, ‖c + x‖ ∂μ := by
  have h1 : Integrable (fun x => ‖c + x‖) μ := ((integrable_const c).add hμ).norm
  have h2 : Integrable (fun x => ‖c + -x‖) μ := ((integrable_const c).add hμ.neg).norm
  have h3 : ∫ x, ‖c + -x‖ ∂μ = ∫ x, ‖c + x‖ ∂μ := integral_neg_eq_self (fun x => ‖c + x‖) μ
  have h4 : ∫ x, 2 * ‖x‖ ∂μ ≤ ∫ x, (‖c + x‖ + ‖c + -x‖) ∂μ :=
    integral_mono (hμ.norm.const_mul 2) (h1.add h2) fun x => by
      have h5 := norm_sub_le (c + x) (c + -x)
      rwa [add_sub_add_left_eq_sub, sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_two] at h5
  rw [integral_const_mul, integral_add h1 h2, h3] at h4
  linarith

end MeasureTheory
