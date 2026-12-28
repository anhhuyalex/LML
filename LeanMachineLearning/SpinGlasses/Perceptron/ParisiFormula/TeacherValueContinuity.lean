/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherLocalIntegrability
import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RestrictedIncrement
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# The variational value is a continuous function of the overlap with the teacher

The Parisi formula with a teacher contains the variational value `teacherParisiValue ν f α s` at
each overlap `s ∈ (-1, 1)` with the teacher. This file shows that it is continuous in `s`, also if
the activation function `f` is discontinuous. The two halves of the proof are different.

* *Lower semicontinuity.* The energy of one pattern is continuous in the mean as a function of the
  overlap, because the field of a configuration has a density. The infimum over the paths is lower
  semicontinuous by a compactness argument.
* *Upper semicontinuity.* The value at `t` is the limit of the free energy of the configurations
  with an overlap in `[t, t + 2 / N]`. If the values at `t → s` stayed above the value at `s`, then
  this would hold for some `t N → s` at the size `N`. This contradicts the upper bound for the free
  energy of the configurations with an overlap near `s`.

Continuity gives the limit of the free energy for a fixed set of overlaps, for example an interval,
and a large deviation formula for the overlap with the teacher under the Gibbs measure.

## Main results

* `SpinGlasses.IsTeacherActivation.continuousAt_teacherParisiValue`: continuity at one overlap.
* `SpinGlasses.IsTeacherActivation.tendsto_integral_log_sum_exp_mem`: the limit of the free energy
  of the configurations with an overlap in a set.
* `SpinGlasses.IsTeacherActivation.tendsto_integral_log_gibbs_overlap_mem`: the large deviation
  formula.

## References

* No source is known for these statements. The formula without a teacher is in OpenAI, *The free
  energy of the Ising random perceptron*, 2026, Theorem 2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix NNReal

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f : Θ → ℝ → ℝ → ℝ} {C : ℝ≥0} {α s : ℝ}

/-- **The energy of one pattern is continuous in the mean as a function of the overlap.** The type
`θ`, the field `z` of the teacher and the residual field `y` are fixed, and the overlap `t` tends to
`s ∈ (-1, 1)`. The bounded function `f` need not be continuous. -/
theorem tendsto_integral_abs_teacher_sub
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hs : s ∈ Ioo (-1) 1) :
    Tendsto (fun t => ∫ θ, ∫ y, |f θ.1 θ.2 (t * θ.2 + √(1 - t ^ 2) * y) -
      f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)| ∂gaussianReal 0 1 ∂ν.prod (gaussianReal 0 1))
        (𝓝 s) (𝓝 0) := by
  have hs0 : √(1 - s ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (sub_pos.2 ((sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs)))).ne'
  have hb (θ : Θ × ℝ) (t y : ℝ) : ‖|f θ.1 θ.2 (t * θ.2 + √(1 - t ^ 2) * y) -
      f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)|‖ ≤ C + C := by
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hC _ _ _) (hC _ _ _))
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν.prod (gaussianReal 0 1))
    (l := 𝓝 s) (f := fun _ => 0) (fun _ => (C : ℝ) + C)
    (F := fun t θ => ∫ y, |f θ.1 θ.2 (t * θ.2 + √(1 - t ^ 2) * y) -
      f θ.1 θ.2 (s * θ.2 + √(1 - s ^ 2) * y)| ∂gaussianReal 0 1)
    (.of_forall fun t => (continuous_abs.measurable.comp ((measurable_uncurry_overlap hf t).sub
      (measurable_uncurry_overlap hf s))).stronglyMeasurable
        |>.integral_prod_right'.aestronglyMeasurable)
    (.of_forall fun t => ae_of_all _ fun θ => by
      simpa using norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1) (ae_of_all _ (hb θ t)))
    (integrable_const _) (ae_of_all _ fun θ => ?_)
  · simpa using h
  · refine tendsto_integral_abs_comp_add_mul_sub_gaussianReal
      ((tendsto_id (x := 𝓝 s)).mul_const θ.2) ?_ hs0 (g := f θ.1 θ.2)
        (hf.comp (by fun_prop : Measurable fun x : ℝ => (θ.1, θ.2, x))) (hC _ _)
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id.pow 2)).sqrt

/-- Lower semicontinuity of the variational value for bounded activation functions. The density `α`
is arbitrary. -/
private theorem eventually_teacherParisiValue_sub_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hs : s ∈ Ioo (-1) 1) (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s, teacherParisiValue ν f α s - ε ≤ teacherParisiValue ν f α t := by
  have hFm (t : ℝ) := measurable_uncurry_overlap hf t
  obtain ⟨ρ, hρ, -, h⟩ := exists_pos_forall_le_stepPathConjugate_magnetization
    ((isPathContinuous_integral_monotonePathRecursion (ν := ν.prod (gaussianReal 0 1)) (hFm s)
      fun θ y => hC θ.1 θ.2 _).const_mul α) (abs_lt.2 hs) (c := teacherParisiValue ν f α s)
    (fun q hq => by
      rw [EReal.coe_sub]
      refine (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).2 ?_
      rw [(coe_teacherParisiValue_and_mem_Icc (ν := ν) (α := α) hf hC hs).1, add_comm]
      exact iInf₂_le q hq) (half_pos hε)
  have h0 := ((tendsto_integral_abs_teacher_sub (ν := ν) hf hC hs).const_mul
    (|α| * Real.exp (2 * C))).eventually_le_const (u := ε / 2) (by simpa using half_pos hε)
  filter_upwards [Metric.closedBall_mem_nhds s hρ, h0, isOpen_Ioo.mem_nhds hs] with t ht hd ht1
  rw [← EReal.coe_le_coe_iff, (coe_teacherParisiValue_and_mem_Icc (ν := ν) hf hC ht1).1]
  refine le_iInf₂ fun q hq => ?_
  have hq' := hq.max_sub_div ((sq_lt_one_iff_abs_lt_one t).2 (abs_lt.2 ht1))
  have hrep := isActivationReplacement_of_abs_le (ν := ν.prod (gaussianReal 0 1)) (hFm t) (hFm s)
    (fun p y => hC _ _ _) (fun p y => hC _ _ _)
  have h1 := hrep.abs_integral_monotonePathRecursion_sub_le (.of_abs_le (hFm t) fun p y => hC _ _ _)
    (.of_abs_le (hFm s) fun p y => hC _ _ _) hq'
  rw [integral_prod _ hrep.integrable] at h1
  simp only [uncurry_apply_pair, integral_const_mul] at h1
  have h2 := (mul_le_mul_of_nonneg_left h1 (abs_nonneg α)).trans_eq (mul_assoc _ _ _).symm
  rw [← abs_mul, mul_sub] at h2
  rw [add_comm]
  refine (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 ?_
  rw [← EReal.coe_sub]
  refine le_trans (EReal.coe_le_coe_iff.2 ?_) (h t ht q hq)
  linarith [(abs_le.1 (h2.trans hd)).2]

/-- Upper semicontinuity of the variational value for bounded activation functions. If the values
at overlaps `t → s` were larger than the value at `s`, then for a sequence `t N → s` the free energy
of the configurations with an overlap in `[t N, t N + 2 / N]` would be larger than the upper bound
at `s`. -/
private theorem eventually_teacherParisiValue_le_add
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hs : s ∈ Ioo (-1) 1) (hα : 0 < α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s, teacherParisiValue ν f α t ≤ teacherParisiValue ν f α s + ε := by
  by_contra hcon
  let l := 𝓝 s ⊓ 𝓟 {t | ¬ teacherParisiValue ν f α t ≤ teacherParisiValue ν f α s + ε}
  have : l.NeBot := frequently_mem_iff_neBot.1 (not_eventually.1 hcon)
  have hM := (tendsto_nat_floor_mul_div_atTop hα.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd (t : ℝ) : Tendsto (fun N : ℕ => t + 2 / (N : ℝ)) atTop (𝓝 t) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add t
  have key : ∀ᶠ p in l.curry atTop, p ∈ {p : ℝ × ℕ |
    Real.log 2 + teacherParisiValue ν f α p.1 - ε / 2 ≤
      (p.2 : ℝ)⁻¹ * ∫ x, Real.log (∑ σ : overlapSlice[p.2, fun _ => 1, p.1, p.1 + 2 / p.2],
        Real.exp (∑ i, teacherEnergy[p.2, f, fun _ => 1] σ.val (x i)))
          ∂Measure.pi (fun _ : Fin ⌊α * p.2⌋₊ => typedPatternLaw[ν, p.2])} := by
    refine eventually_curry_iff.2 ?_
    filter_upwards [mem_inf_of_left (isOpen_Ioo.mem_nhds hs)] with t ht
    exact (tendsto_integral_log_sum_exp_overlap_mem_Icc (ν := ν) hf hC hα hM ht
      tendsto_const_nhds (hd t) (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_rfl)
        fun _ => 1).eventually_const_le (sub_lt_self _ (half_pos hε))
  obtain ⟨t, ht, h⟩ := (tendsto_principal.2 key).exists_seq_tendsto_of_curry
    (F := fun t N => (t, N))
  obtain ⟨ht1, ht2⟩ := tendsto_inf.1 ht
  have hI : Tendsto (fun N : ℕ => Icc (t N) (t N + 2 / N)) atTop (𝓝ˢ {s}).smallSets := by
    rw [nhdsSet_singleton]
    exact ht1.Icc (by simpa using ht1.add (hd 0))
  obtain ⟨N, h1, h2, h3, h4, hN⟩ := ((tendsto_principal.1 h).and ((tendsto_principal.1 ht2).and
    ((eventually_integral_log_sum_exp_mem_teacher_le (ν := ν) (B := teacherParisiValue ν f α s) hf
      hC hα hM isClosed_singleton (singleton_subset_iff.2 hs) hI (fun t ht => ht ▸ le_rfl)
        (half_pos hε)).and ((ht1.eventually (isOpen_Ioo.mem_nhds hs)).and
          (eventually_ne_atTop 0))))).exists
  obtain ⟨σ, hσ⟩ := exists_overlap_mem_Icc hN (fun _ => 1) (Ioo_subset_Icc_self h4)
  have h5 : Real.log 2 + teacherParisiValue ν f α (t N) - ε / 2 ≤ _ := h1.trans (h3 _ ⟨σ, hσ⟩)
  exact h2 (by linarith)

/-- **The variational value is continuous in the overlap.** Let `f` satisfy the conditions of
`IsTeacherActivation` near `s ∈ (-1, 1)`, for example let `f` be bounded and measurable. Then
`t ↦ teacherParisiValue ν f α t` is continuous at `s`, for `α > 0`. -/
theorem IsTeacherActivation.continuousAt_teacherParisiValue
    (hf : IsTeacherActivation ν f (𝓝 s)) (hα : 0 < α) (hs : s ∈ Ioo (-1) 1) :
    ContinuousAt (teacherParisiValue ν f α) s := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨g, φ, C, -, hg, hC, hφ, hr⟩ := hf.exists_replacement (ε / (4 * α)) (by positivity)
  have hP : ∀ᶠ t in 𝓝 s, |teacherParisiValue ν g α t - teacherParisiValue ν f α t| ≤ ε / 4 := by
    filter_upwards [hr, hf.eventually_isIntegrableActivation, isOpen_Ioo.mem_nhds hs]
      with t h1 h2 ht
    refine (abs_teacherParisiValue_sub_le h2 (.of_abs_le (measurable_uncurry_overlap hg t)
      fun _ _ => hC _ _ _) h1.1 h1.2 ht hα.le).trans_eq ?_
    field_simp
  filter_upwards [hP, eventually_teacherParisiValue_sub_le (ν := ν) hg hC hs α
    (by positivity : 0 < ε / 4), eventually_teacherParisiValue_le_add (ν := ν) hg hC hs hα
      (by positivity : 0 < ε / 4)] with t h1 h2 h3
  have h0 := hP.self_of_nhds
  rw [abs_le] at h0 h1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

/-- The variational value is continuous on the open interval of the overlaps, if one bounded
function approximates the activation function at all overlaps, for example if `f` is bounded. -/
theorem IsTeacherActivation.continuousOn_teacherParisiValue (hf : IsTeacherActivation ν f)
    (hα : 0 < α) : ContinuousOn (teacherParisiValue ν f α) (Ioo (-1) 1) := fun _ hs =>
  ((hf.mono (le_principal_iff.2 (Icc_mem_nhds hs.1 hs.2))).continuousAt_teacherParisiValue hα
    hs).continuousWithinAt

/-- For large `N` a neighbourhood `I` of `s ∈ (-1, 1)` contains `[s, s + 2 / N]`, and this interval
contains an overlap with the teacher. -/
theorem eventually_overlapSlice_nonempty_of_mem_nhds (hs : s ∈ Ioo (-1) 1) {I : Set ℝ}
    (hI : I ∈ 𝓝 s) : ∀ᶠ N : ℕ in atTop, Icc s (s + 2 / N) ⊆ I ∧
      ∀ τ : Fin N → ℤˣ, Nonempty overlapSlice[N, τ, s, s + 2 / N] := by
  have hd : Tendsto (fun N : ℕ => s + 2 / (N : ℝ)) atTop (𝓝 s) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add s
  filter_upwards [(tendsto_const_nhds.Icc hd).eventually (eventually_smallSets.2
    ⟨I, hI, fun _ h => h⟩), eventually_ne_atTop 0] with N hN hN0
  exact ⟨hN, fun τ => let ⟨σ, hσ⟩ := exists_overlap_mem_Icc hN0 τ (Ioo_subset_Icc_self hs); ⟨σ, hσ⟩⟩

/-- The limit for a fixed set of overlaps, for bounded activation functions. -/
private theorem tendsto_integral_log_sum_exp_mem_of_abs_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {I : Set ℝ}
    [DecidablePred (· ∈ I)] (hI : closure I ⊆ Ioo (-1) 1) (hI' : I ⊆ closure (interior I))
    (hne : I.Nonempty) (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log (
      ∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ N, σ] ∈ I},
        Real.exp (∑ i, teacherEnergy[N, f, τ N] σ.val (x i)))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
            (𝓝 (Real.log 2 + ⨆ s : I, teacherParisiValue ν f α s)) := by
  have hcont := (IsTeacherActivation.of_abs_le (ν := ν) hf hC).continuousOn_teacherParisiValue hα
  have : Nonempty I := hne.to_subtype
  have hbdd : BddAbove (range fun s : I => teacherParisiValue ν f α s) :=
    ⟨|α| * C, forall_mem_range.2 fun s =>
      (coe_teacherParisiValue_and_mem_Icc hf hC (hI (subset_closure s.property))).2.2⟩
  have hB : ∀ s ∈ closure I, teacherParisiValue ν f α s ≤ ⨆ s : I, teacherParisiValue ν f α s :=
    fun s hs => ((hcont s (hI hs)).mono (subset_closure.trans hI)).closure_le hs
      continuousWithinAt_const fun t ht => le_ciSup hbdd ⟨t, ht⟩
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨s, hs⟩ := exists_lt_of_lt_ciSup (sub_lt_iff_lt_add'.2 hc)
    have hs' := hI (subset_closure s.property)
    obtain ⟨t, ht, htI⟩ := mem_closure_iff_nhds.1 (hI' s.property) _
      ((hcont.continuousAt (isOpen_Ioo.mem_nhds hs')).eventually_const_lt hs)
    have hlim := tendsto_integral_log_sum_exp_overlap_mem_Icc (ν := ν) hf hC hα hM
      (hI (subset_closure (interior_subset htI))) (a := fun _ => t) (b := fun N => t + 2 / N)
      tendsto_const_nhds
      (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add t)
      (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_rfl) τ
    filter_upwards [hlim.eventually_const_lt (sub_lt_iff_lt_add'.1 ht),
      eventually_overlapSlice_nonempty_of_mem_nhds (hI (subset_closure (interior_subset htI)))
        (mem_interior_iff_mem_nhds.1 htI)] with N hN ⟨hN1, hN2⟩
    have := hN2 (τ N)
    exact hN.trans_le (mul_le_mul_of_nonneg_left (integral_log_sum_exp_mem_mono
      (fun σ _ => integrable_sum_teacherEnergy hf hC (M N) (τ N) σ) hN1)
        (inv_nonneg.2 N.cast_nonneg))
  · obtain ⟨s, hs⟩ := closure_nonempty_iff.1 (hne.mono hI')
    filter_upwards [eventually_integral_log_sum_exp_mem_teacher_le (ν := ν) hf hC hα hM
      isClosed_closure hI (I := fun _ => I) (tendsto_smallSets_iff.2 fun U hU => .of_forall fun _ =>
        subset_closure.trans (subset_of_mem_nhdsSet hU)) hB (half_pos (sub_pos.2 hc)),
      eventually_overlapSlice_nonempty_of_mem_nhds (hI (subset_closure (interior_subset hs)))
        (mem_interior_iff_mem_nhds.1 hs)] with N hN ⟨hN1, hN2⟩
    obtain ⟨σ⟩ := hN2 (τ N)
    linarith [hN (τ N) ⟨σ.val, hN1 σ.property⟩]

/-- **The limit of the free energy for a set of overlaps with the teacher.** Let `I` be a nonempty
set with `closure I ⊆ (-1, 1)` in which every point is a limit of interior points, for example an
interval `[a, b]` with `-1 < a < b < 1`. Let `f` satisfy the conditions of `IsTeacherActivation` on
`I`, and let `M N / N → α > 0`. Then the mean free energy per spin of the configurations with an
overlap in `I` converges to `log 2` plus the supremum of `teacherParisiValue ν f α s` over `s ∈ I`,
for all teachers `τ N`. -/
theorem IsTeacherActivation.tendsto_integral_log_sum_exp_mem {I : Set ℝ} [DecidablePred (· ∈ I)]
    (hf : IsTeacherActivation ν f (𝓟 I)) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hI : closure I ⊆ Ioo (-1) 1)
    (hI' : I ⊆ closure (interior I)) (hne : I.Nonempty) (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log (
      ∑ σ : {σ : Fin N → ℤˣ // overlap[N, τ N, σ] ∈ I},
        Real.exp (∑ i, teacherEnergy[N, f, τ N] σ.val (x i)))
          ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
            (𝓝 (Real.log 2 + ⨆ s : I, teacherParisiValue ν f α s)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨g, φ, C, -, hg, hC, hφ, hr⟩ := hf.exists_replacement (ε / (4 * (α + 1))) (by positivity)
  have hr := eventually_principal.1 hr
  have : Nonempty I := hne.to_subtype
  have hδ : (α + 1) * (ε / (4 * (α + 1))) = ε / 4 := by field_simp
  have h1 := abs_iSup_sub_iSup_le fun s : I =>
    abs_teacherParisiValue_sub_le (eventually_principal.1 hf.eventually_isIntegrableActivation s
      s.property) (.of_abs_le (measurable_uncurry_overlap hg s) fun _ _ => hC _ _ _)
        (hr s s.property).1 (hr s s.property).2 (hI (subset_closure s.property)) hα.le
  replace h1 := h1.trans
    ((mul_le_mul_of_nonneg_right (lt_add_one α).le (by positivity)).trans_eq hδ)
  obtain ⟨s₀, hs₀⟩ := hne
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_integral_log_sum_exp_mem_of_abs_le (ν := ν) hg hC
    hα hM hI hI' ⟨s₀, hs₀⟩ τ) (ε / 4) (by positivity), eventually_ne_atTop 0,
      hM.eventually_le_const (lt_add_one α)] with N h2 hN hMN
  have h3 := (abs_inv_mul_integral_log_sum_exp_mem_teacher_sub_le hf.measurable hg hC hφ hs₀
    (hI (subset_closure hs₀)) hr hN (τ N) (M N) fun _ h => h).trans
      ((mul_le_mul_of_nonneg_right hMN (by positivity)).trans_eq hδ)
  rw [Real.dist_eq, abs_lt] at h2 ⊢
  rw [abs_le] at h1 h3
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **A large deviation formula for the overlap with the teacher.** Let `I` be a nonempty set with
`closure I ⊆ (-1, 1)` in which every point is a limit of interior points. Let `f` satisfy the
conditions of `IsTeacherActivation`, and let `M N / N → α > 0`. Let `L` be the limit of the free
energy per spin in the Parisi formula with a teacher. Then the mean of `N⁻¹ log G_N(I)`, where
`G_N(I)` is the Gibbs mass of the configurations with an overlap in `I`, converges to the supremum
of `teacherParisiValue ν f α s - L` over `s ∈ I`, for all teachers `τ N`. -/
theorem IsTeacherActivation.tendsto_integral_log_gibbs_overlap_mem {I : Set ℝ}
    (hf : IsTeacherActivation ν f) (hα : 0 < α) {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) (hI : closure I ⊆ Ioo (-1) 1)
    (hI' : I ⊆ closure (interior I)) (hne : I.Nonempty) (τ : ∀ N, Fin N → ℤˣ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, Real.log ((Measure.count.tilted fun σ =>
      ∑ i, teacherEnergy[N, f, τ N] σ (x i)).real {σ | overlap[N, τ N, σ] ∈ I})
        ∂Measure.pi (fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop
          (𝓝 ((⨆ s : I, teacherParisiValue ν f α s) -
            max (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s)
              (max (α * ∫ θ, f θ.1 θ.2 θ.2 ∂ν.prod (gaussianReal 0 1) - Real.log 2)
                (α * ∫ θ, f θ.1 θ.2 (-θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2)))) := by
  classical
  have h1 := (hf.mono (principal_mono.2 ((subset_closure.trans hI).trans
    Ioo_subset_Icc_self))).tendsto_integral_log_sum_exp_mem hα hM hI hI' hne τ
  have h2 := hf.tendsto_integral_abs_freeEnergy_sub hα hM τ
  set L := max (⨆ s : Ioo (-1 : ℝ) 1, teacherParisiValue ν f α s) _
  obtain ⟨s, hs⟩ := closure_nonempty_iff.1 (hne.mono hI')
  have hF : ∀ᶠ N : ℕ in atTop, Integrable (fun x => isingPatternFreeEnergy teacherEnergy[N, f, τ N]
      x) (Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) :=
    (eventually_ne_atTop 0).mono fun N hN => hf.integrable_freeEnergy hN (τ N) (M N)
  have h3 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, isingPatternFreeEnergy teacherEnergy[N, f, τ N] x
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N])) atTop (𝓝 L) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (hF.mono fun N hN => ?_) h2)
    refine le_trans (le_of_eq ?_) abs_integral_le_integral_abs
    rw [integral_sub (hN.const_mul _) (integrable_const _), integral_const_mul]
    simp
  have h4 := (h1.sub h3).sub_const (Real.log 2)
  rw [add_sub_assoc, add_sub_cancel_left] at h4
  refine h4.congr' ?_
  filter_upwards [hF, eventually_ne_atTop 0, eventually_overlapSlice_nonempty_of_mem_nhds
    (hI (subset_closure (interior_subset hs))) (mem_interior_iff_mem_nhds.1 hs)]
      with N hFN hN ⟨hN1, hN2⟩
  obtain ⟨σ₀⟩ := hN2 (τ N)
  have : Nonempty {σ : Fin N → ℤˣ // overlap[N, τ N, σ] ∈ I} := ⟨⟨σ₀.val, hN1 σ₀.property⟩⟩
  have hE (σ : Fin N → ℤˣ) := integrable_sum_teacherEnergy_of_integrable (ν := ν) hf.measurable hN
    (M N) (τ N) σ (hf.isIntegrableActivation _ (abs_le.1
      (abs_inv_mul_units_dotProduct_le_one (c := (N : ℝ)) (by simp) (τ N) σ))).integrable
  have h5 : ∫ x, Real.log (∑ σ, Real.exp (∑ i, teacherEnergy[N, f, τ N] σ (x i)))
      ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) =
        ∫ x, isingPatternFreeEnergy teacherEnergy[N, f, τ N] x
          ∂(Measure.pi fun _ : Fin (M N) => typedPatternLaw[ν, N]) + N * Real.log 2 := by
    simp only [isingPatternFreeEnergy_eq_log_sum_exp, add_comm (-Real.log (2 ^ N)),
      Finset.log_sum_exp_add_const _ Finset.univ_nonempty]
    rw [integral_add (integrable_log_sum_exp hE) (integrable_const _)]
    simp
  rw [integral_log_real_count_tilted_setOf hE, h5]
  field_simp
  ring

end SpinGlasses
