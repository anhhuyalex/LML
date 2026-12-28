/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.CauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.ConvexOrder
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.Product
import LeanMachineLearning.ForMathlib.Probability.Moments.ConvexDomination
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumTail
import TauCeti.MeasureTheory.Constructions.Pi.SwapCoords
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Self-normalized sums

A sum of independent centered variables has a Gaussian tail without any assumption on the tails of
the variables, if it is divided by a random quantity in place of its standard deviation.

## Main results

* `MeasureTheory.measureReal_mul_sqrt_sum_sq_le_sum_le_exp`: a random vector whose law is invariant
  under changes of the signs of the coordinates satisfies
  `ℙ(t √(∑ i, X i ^ 2) ≤ ∑ i, X i, X ≠ 0) ≤ exp (-t ^ 2 / 2)`.
* `MeasureTheory.measureReal_dirac_zero_mul_sqrt_sum_sq_le_sum`: the event `X ≠ 0` is needed.
* `MeasureTheory.measure_sqrt_mul_condExp_le_condExp_le`: a bound for the tail of `X / √Y` passes to
  the conditional expectations of `X` and `Y`.
* `ProbabilityTheory.iIndepFun.measureReal_mul_sqrt_sum_le_sum_le_exp`: the self-normalized
  inequality for independent centered variables with finite variances.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.3.
-/

public section

open MeasureTheory ProbabilityTheory Set
open Real (exp)

namespace MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- **Self-normalized sums of symmetric variables**: if the law `μ` of the random vector `x` is
invariant under changes of the signs of the coordinates, then
`ℙ(t √(∑ i, x i ^ 2) ≤ ∑ i, x i, x ≠ 0) ≤ exp (-t ^ 2 / 2)` for `t ≥ 0`. The coordinates need not
be independent, and no moment is assumed. -/
theorem measureReal_mul_sqrt_sum_sq_le_sum_le_exp {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
    (hμ : ∀ s : ι → ℤˣ, MeasurePreserving (fun x i => (s i : ℤ) • x i) μ μ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t * √(∑ i, x i ^ 2) ≤ ∑ i, x i ∧ 0 < ∑ i, x i ^ 2} ≤ exp (-t ^ 2 / 2) := by
  set A := {x : ι → ℝ | t * √(∑ i, x i ^ 2) ≤ ∑ i, x i ∧ 0 < ∑ i, x i ^ 2} with hA
  set U : Measure (ι → ℤˣ) := uniformOn univ
  have hAm : MeasurableSet A := by
    refine (measurableSet_le (f := fun x : ι → ℝ => t * √(∑ i, x i ^ 2)) ?_ ?_).inter
      (measurableSet_lt (f := fun _ : ι → ℝ => (0 : ℝ)) ?_ ?_) <;> fun_prop
  have hm : Measurable fun p : (ι → ℤˣ) × (ι → ℝ) => fun i => (p.1 i : ℤ) • p.2 i := by
    refine Measurable.of_eval fun i => ?_
    simp only [zsmul_eq_mul]
    fun_prop
  have hint : Integrable (fun p : (ι → ℤˣ) × (ι → ℝ) =>
      A.indicator (fun _ => (1 : ℝ)) fun i => (p.1 i : ℤ) • p.2 i) (U.prod μ) :=
    (integrable_const (1 : ℝ)).indicator (hm hAm)
  have h1 (s : ι → ℤˣ) :
      ∫ x, A.indicator (fun _ => (1 : ℝ)) (fun i => (s i : ℤ) • x i) ∂μ = μ.real A := by
    rw [← (hμ s).measureReal_preimage hAm.nullMeasurableSet,
      ← integral_indicator_one ((hμ s).measurable hAm)]
    rfl
  have h2 (x : ι → ℝ) :
      ∫ s, A.indicator (fun _ => (1 : ℝ)) (fun i => (s i : ℤ) • x i) ∂U ≤ exp (-t ^ 2 / 2) := by
    have hsq (s : ι → ℤˣ) : ∑ i, ((s i : ℤ) • x i) ^ 2 = ∑ i, x i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by
        rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
    rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (x i)).eq_or_lt with h0 | h0
    · simp only [hA, indicator_apply, mem_ofPred_eq, hsq, ← h0, lt_irrefl, and_false, ite_false,
        integral_zero]
      positivity
    · have h := measureReal_uniformOn_le_sum_units_mul_le x
        (mul_nonneg ht (Real.sqrt_nonneg (∑ i, x i ^ 2))) h0 le_rfl
      rw [mul_pow, Real.sq_sqrt h0.le, ← neg_mul, mul_div_mul_right _ _ h0.ne'] at h
      refine le_of_eq_of_le ?_ h
      rw [← integral_indicator_one (.of_discrete)]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [hA, indicator_apply, mem_ofPred_eq, hsq, h0, and_true]
      simp only [zsmul_eq_mul]
      rfl
  calc μ.real A = ∫ s, ∫ x, A.indicator (fun _ => (1 : ℝ)) (fun i => (s i : ℤ) • x i) ∂μ ∂U := by
        simp only [h1]
        simp [U]
    _ = ∫ x, ∫ s, A.indicator (fun _ => (1 : ℝ)) (fun i => (s i : ℤ) • x i) ∂U ∂μ :=
        integral_integral_swap hint
    _ ≤ ∫ _, exp (-t ^ 2 / 2) ∂μ := integral_mono hint.integral_prod_right (integrable_const _) h2
    _ = exp (-t ^ 2 / 2) := by simp

/-- If `ℙ(√(t Y) < X)` decays exponentially in `t`, then `X ≤ 0` almost surely where `Y = 0`. -/
theorem ae_nonpos_of_eq_zero_of_exponential_tail {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {X Y : Ω → ℝ} {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (htail : ∀ t, 0 < t → μ {ω | √(t * Y ω) < X ω} ≤ ENNReal.ofReal (c₁ * exp (-c₂ * t))) :
    ∀ᵐ ω ∂μ, Y ω = 0 → X ω ≤ 0 := by
  have h0 : μ {ω | Y ω = 0 ∧ 0 < X ω} = 0 := by
    refine le_antisymm (ge_of_tendsto (x := Filter.atTop) (f := fun t : ℝ =>
      ENNReal.ofReal (c₁ * exp (-c₂ * t))) ?_ ?_) zero_le
    · have h1 : Filter.Tendsto (fun t : ℝ => c₁ * exp (-c₂ * t)) Filter.atTop (nhds 0) := by
        simpa using ((Real.tendsto_exp_atBot.comp
          (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hc₂))).const_mul c₁)
      simpa using ENNReal.tendsto_ofReal h1
    · filter_upwards [Filter.eventually_gt_atTop 0] with t ht
      refine (measure_mono fun ω hω => ?_).trans (htail t ht)
      simpa [hω.1] using hω.2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω h h1
  exact not_lt.1 fun h2 => h ⟨h1, h2⟩

/-- In `measureReal_mul_sqrt_sum_sq_le_sum_le_exp` the event `x ≠ 0` cannot be omitted: if all
variables vanish, then `t √(∑ i, x i ^ 2) ≤ ∑ i, x i` holds with probability one. -/
theorem measureReal_dirac_zero_mul_sqrt_sum_sq_le_sum (t : ℝ) :
    (Measure.dirac (0 : ι → ℝ)).real {x | t * √(∑ i, x i ^ 2) ≤ ∑ i, x i} = 1 := by
  rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_le (by fun_prop) (by fun_prop))]
  simp

/-- **A tail bound for `X / √Y` passes to conditional expectations**: if `Y ≥ 0` and
`ℙ(√(t Y) < X) ≤ c₁ e^{-c₂ t}` for `t > 0`, then
`ℙ(√(t 𝔼[Y | m]) ≤ 𝔼[X | m], 0 < 𝔼[X | m]) ≤ c₁ e^{1 - c₂ t}` for every `t`. -/
theorem measure_sqrt_mul_condExp_le_condExp_le {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀) {X Y : Ω → ℝ} {c₁ c₂ : ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ) (hY0 : 0 ≤ᵐ[μ] Y) (hc₁ : 1 ≤ c₁) (hc₂ : 0 < c₂)
    (htail : ∀ t, 0 < t → μ {ω | √(t * Y ω) < X ω} ≤ ENNReal.ofReal (c₁ * exp (-c₂ * t))) (t : ℝ) :
    μ {ω | √(t * μ[Y | m] ω) ≤ μ[X | m] ω ∧ 0 < μ[X | m] ω} ≤
      ENNReal.ofReal (c₁ * exp (1 - c₂ * t)) := by
  set V : Ω → ℝ := fun ω => max (X ω) 0 ^ 2 / Y ω with hV
  have hV0 : 0 ≤ᵐ[μ] V := by
    filter_upwards [hY0] with ω h using div_nonneg (sq_nonneg _) h
  have hVtail (u : ℝ) (hu : 0 < u) : μ {ω | u < V ω} ≤ ENNReal.ofReal (c₁ * exp (-c₂ * u)) := by
    refine (measure_mono_ae ?_).trans (htail u hu)
    filter_upwards [hY0] with ω h hω
    change u < V ω at hω
    have hY1 : 0 < Y ω := h.lt_of_ne fun h0 => by simp [hV, ← h0, hu.not_gt] at hω
    have h1 : u * Y ω < max (X ω) 0 ^ 2 := (lt_div_iff₀ hY1).1 hω
    have h2 : √(u * Y ω) < max (X ω) 0 := (Real.sqrt_lt' (by
      refine (le_max_right _ _).lt_of_ne fun h0 => ?_
      rw [← h0] at h1
      nlinarith [mul_pos hu hY1])).2 h1
    exact (lt_max_iff.1 h2).resolve_right (Real.sqrt_nonneg _).not_gt
  have hVi : Integrable V μ := by
    refine ⟨((hX.aemeasurable.max aemeasurable_const).pow_const 2).div hY.aemeasurable
      |>.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hV0]
    have h := lintegral_ofReal_sub_le_of_exponential_tail (s := 0) hc₂ (ν := μ) (Y := V)
      (c₁ := c₁) (by simpa only [zero_add] using hVtail)
    simp only [sub_zero] at h
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hXp : Integrable (fun ω => max (X ω) 0) μ := hX.pos_part
  have hCS := sq_condExp_le_condExp_mul_condExp (m := m) hXp hY hVi hY0 hV0 (by
    filter_upwards [ae_nonpos_of_eq_zero_of_exponential_tail hc₂ htail] with ω h
    rcases eq_or_ne (Y ω) 0 with h0 | h0
    · simp [h0, h h0]
    · exact (div_mul_cancel₀ _ h0).ge)
  refine (measure_mono_ae ?_).trans (measure_ge_le_of_lintegral_ofReal_sub_le (s := t)
    (integrable_condExp (m := m) (f := V)).aemeasurable hc₁ hc₂
    (fun t _ => lintegral_ofReal_condExp_sub_le hm hVi t) hVtail)
  filter_upwards [hCS, condExp_nonneg (m := m) hY0,
    condExp_mono (m := m) hX hXp (ae_of_all _ fun ω => le_max_left _ _)] with ω h1 h2 h3 hω
  obtain ⟨h4, h5⟩ := hω
  have h6 : 0 < μ[Y | m] ω := h2.lt_of_ne fun h0 => by
    rw [← h0, Pi.zero_apply, mul_zero] at h1
    nlinarith
  have h7 := (Real.sqrt_le_left h5.le).1 h4
  exact le_of_mul_le_mul_right (h7.trans ((pow_le_pow_left₀ h5.le h3 2).trans h1)) h6

/-- The law of the difference of two independent copies of a family of independent variables is
invariant under changes of the signs of the coordinates. -/
theorem measurePreserving_units_zsmul_map_sub_pi {E : Type*} [MeasurableSpace E] [AddCommGroup E]
    [MeasurableSub₂ E] [MeasurableNeg E] (μ : ι → Measure E) [∀ i, SigmaFinite (μ i)]
    (s : ι → ℤˣ) :
    MeasurePreserving (fun (x : ι → E) i => (s i : ℤ) • x i)
      (((Measure.pi μ).prod (Measure.pi μ)).map fun p => p.1 - p.2)
      (((Measure.pi μ).prod (Measure.pi μ)).map fun p => p.1 - p.2) := by
  have hd : Measurable fun p : (ι → E) × (ι → E) => p.1 - p.2 :=
    Measurable.of_eval fun i => by simp only [Pi.sub_apply]; fun_prop
  have hs : Measurable fun (x : ι → E) i => (s i : ℤ) • x i := Measurable.of_eval fun i => by
    rcases Int.units_eq_one_or (s i) with h | h
    · simp only [h, Units.val_one, one_zsmul]
      fun_prop
    · simp only [h, Units.val_neg, Units.val_one, neg_zsmul, one_zsmul]
      fun_prop
  refine ⟨hs, ?_⟩
  have h := (TauCeti.measurePreserving_swapCoordsEquiv μ fun i => decide (s i = 1)).map_eq
  rw [Measure.map_map hs hd]
  conv_rhs => rw [← h, Measure.map_map hd (MeasurableEquiv.measurable _)]
  congr 1
  funext p i
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]

section Pi

variable {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]

/-- For a random vector `y` with independent centered coordinates,
`𝔼 ∑ i, (x i - y i) = ∑ i, x i`. -/
theorem integral_pi_sum_sub (h1 : ∀ i, Integrable id (μ i)) (h0 : ∀ i, ∫ y, y ∂μ i = 0)
    (x : ι → ℝ) : ∫ y, ∑ i, (x i - y i) ∂Measure.pi μ = ∑ i, x i := by
  have hi (i : ι) : Integrable (fun y : ι → ℝ => y i) (Measure.pi μ) :=
    integrable_comp_eval (μ := μ) (i := i) (f := id) (h1 i)
  have he (i : ι) : ∫ y, y i ∂Measure.pi μ = 0 :=
    (integral_comp_eval (μ := μ) (i := i) (f := id) aestronglyMeasurable_id).trans (h0 i)
  refine (integral_finsetSum _ fun i _ => (integrable_const _).sub (hi i)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  simp [integral_sub (integrable_const _) (hi i), he]

/-- For a random vector `y` with independent centered coordinates of finite variance,
`𝔼 ∑ i, (x i - y i) ^ 2 = ∑ i, (x i ^ 2 + 𝔼 (y i ^ 2))`. -/
theorem integral_pi_sum_sub_sq (h2 : ∀ i, MemLp id 2 (μ i)) (h0 : ∀ i, ∫ y, y ∂μ i = 0)
    (x : ι → ℝ) :
    ∫ y, ∑ i, (x i - y i) ^ 2 ∂Measure.pi μ = ∑ i, (x i ^ 2 + ∫ y, y ^ 2 ∂μ i) := by
  have h1 (i : ι) : Integrable id (μ i) := (h2 i).integrable one_le_two
  have h3 (i : ι) : MemLp (fun y => x i - y) 2 (μ i) := (memLp_const _).sub (h2 i)
  refine (integral_finsetSum _ fun i _ => integrable_comp_eval (μ := μ) (i := i)
    (f := fun y => (x i - y) ^ 2) (h3 i).integrable_sq).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_comp_eval (μ := μ) (i := i) (f := fun y => (x i - y) ^ 2) (by fun_prop)]
  have h4 : Integrable (fun y => x i ^ 2 - 2 * x i * y) (μ i) :=
    (integrable_const _).sub ((h1 i).const_mul _)
  simp only [sub_sq]
  refine (integral_add h4 (h2 i).integrable_sq).trans ?_
  refine congrArg (· + _) ((integral_sub (integrable_const _) ((h1 i).const_mul _)).trans ?_)
  have h5 : ∫ y, 2 * x i * y ∂μ i = 0 := by rw [integral_const_mul, h0, mul_zero]
  simp [h5]

/-- The self-normalized inequality for the difference of two independent copies of a family of
independent variables. No moment is assumed. -/
theorem measure_pi_prod_sqrt_mul_sum_sub_sq_lt_le {u : ℝ} (hu : 0 ≤ u) :
    ((Measure.pi μ).prod (Measure.pi μ))
        {p | √(u * ∑ i, (p.1 i - p.2 i) ^ 2) < ∑ i, (p.1 i - p.2 i)} ≤
      ENNReal.ofReal (exp (-u / 2)) := by
  have hd : Measurable fun p : (ι → ℝ) × (ι → ℝ) => p.1 - p.2 := by fun_prop
  have := (Measure.isProbabilityMeasure_map_iff (μ := (Measure.pi μ).prod (Measure.pi μ))
    hd.aemeasurable).2 inferInstance
  have h := measureReal_mul_sqrt_sum_sq_le_sum_le_exp
    (measurePreserving_units_zsmul_map_sub_pi μ) (Real.sqrt_nonneg u)
  rw [Real.sq_sqrt hu, ← ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _), ofReal_measureReal] at h
  refine le_trans ((measure_mono fun p hp => ?_).trans (Measure.le_map_apply hd.aemeasurable _)) h
  have hp' : √(u * ∑ i, (p.1 i - p.2 i) ^ 2) < ∑ i, (p.1 i - p.2 i) := hp
  have hY0 : 0 ≤ ∑ i, (p.1 i - p.2 i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨by simpa [Real.sqrt_mul hu] using hp'.le, hY0.lt_of_ne fun h1 => ?_⟩
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h1.symm
  refine ((Real.sqrt_nonneg _).trans_lt hp').ne' (Finset.sum_eq_zero fun i hi => ?_)
  exact pow_eq_zero_iff two_ne_zero |>.1 (h4 i hi)

/-- **The self-normalized inequality on a product space**: if the laws `μ i` are centered with
finite second moments `σ i ^ 2`, then
`ℙ(t √(∑ i, (x i ^ 2 + σ i ^ 2)) ≤ ∑ i, x i, 0 < ∑ i, (x i ^ 2 + σ i ^ 2))` is at most
`exp (1 - t ^ 2 / 2)`. -/
theorem measureReal_pi_mul_sqrt_sum_le_sum_le_exp (h2 : ∀ i, MemLp id 2 (μ i))
    (h0 : ∀ i, ∫ x, x ∂μ i = 0) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t * √(∑ i, (x i ^ 2 + ∫ y, y ^ 2 ∂μ i)) ≤ ∑ i, x i ∧
      0 < ∑ i, (x i ^ 2 + ∫ y, y ^ 2 ∂μ i)} ≤ exp (1 - t ^ 2 / 2) := by
  rcases ht.eq_or_lt with rfl | ht0
  · exact measureReal_le_one.trans (Real.one_le_exp (by norm_num))
  set ν := Measure.pi μ
  have hL2 (i : ι) : MemLp (fun p : (ι → ℝ) × (ι → ℝ) => p.1 i - p.2 i) 2 (ν.prod ν) := by
    have h := (h2 i).comp_measurePreserving (measurePreserving_eval μ i)
    exact (h.comp_fst ν).sub (h.comp_snd ν)
  have hX : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => ∑ i, (p.1 i - p.2 i)) (ν.prod ν) :=
    integrable_finsetSum _ fun i _ => (hL2 i).integrable one_le_two
  have hY : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => ∑ i, (p.1 i - p.2 i) ^ 2) (ν.prod ν) :=
    integrable_finsetSum _ fun i _ => (hL2 i).integrable_sq
  have h := measure_sqrt_mul_condExp_le_condExp_le
    (measurable_fst (α := ι → ℝ) (β := ι → ℝ)).comap_le hX hY
    (ae_of_all _ fun p => Finset.sum_nonneg fun i _ => sq_nonneg _) le_rfl one_half_pos
    (fun u hu => (measure_pi_prod_sqrt_mul_sum_sub_sq_lt_le hu.le).trans_eq (by ring_nf)) (t ^ 2)
  rw [show exp (1 - t ^ 2 / 2) = 1 * exp (1 - 1 / 2 * t ^ 2) by ring_nf]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ h)
  have hS : MeasurableSet {x : ι → ℝ | t * √(∑ i, (x i ^ 2 + ∫ y, y ^ 2 ∂μ i)) ≤ ∑ i, x i ∧
      0 < ∑ i, (x i ^ 2 + ∫ y, y ^ 2 ∂μ i)} := by measurability
  rw [← (measurePreserving_fst (μ := ν) (ν := ν)).measure_preimage hS.nullMeasurableSet]
  refine measure_mono_ae ?_
  filter_upwards [condExp_prod_comap_fst hX, condExp_prod_comap_fst hY] with p h5 h6 hp
  obtain ⟨h7, h8⟩ := hp
  rw [h5, h6, integral_pi_sum_sub (fun i => (h2 i).integrable one_le_two) h0,
    integral_pi_sum_sub_sq h2 h0]
  simp only [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  exact ⟨h7, (mul_pos ht0 (Real.sqrt_pos.2 h8)).trans_le h7⟩

end Pi

end MeasureTheory

namespace ProbabilityTheory

variable {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The self-normalized inequality for sums of independent variables**: if the `X i` are
independent with `𝔼 (X i) = 0` and `𝔼 (X i ^ 2) = σ i ^ 2 < ∞`, then
`ℙ(t √(∑ i, (X i ^ 2 + σ i ^ 2)) ≤ ∑ i, X i) ≤ exp (1 - t ^ 2 / 2)` for `t ≥ 0`, on the event that
the normalization is not zero. No assumption is made on the tails of the variables. -/
theorem iIndepFun.measureReal_mul_sqrt_sum_le_sum_le_exp {X : ι → Ω → ℝ} (hind : iIndepFun X μ)
    (h2 : ∀ i, MemLp (X i) 2 μ) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t * √(∑ i, (X i ω ^ 2 + ∫ ω', X i ω' ^ 2 ∂μ)) ≤ ∑ i, X i ω ∧
      0 < ∑ i, (X i ω ^ 2 + ∫ ω', X i ω' ^ 2 ∂μ)} ≤ exp (1 - t ^ 2 / 2) := by
  have := hind.isProbabilityMeasure
  have hm (i : ι) : AEMeasurable (X i) μ := (h2 i).aestronglyMeasurable.aemeasurable
  have (i : ι) := (Measure.isProbabilityMeasure_map_iff (hm i)).2 inferInstance
  have h := measureReal_pi_mul_sqrt_sum_le_sum_le_exp (μ := fun i => μ.map (X i))
    (fun i => (memLp_map_measure_iff aestronglyMeasurable_id (hm i)).2 (h2 i))
    (fun i => (integral_map (hm i) aestronglyMeasurable_id).trans (h0 i)) ht
  rw [← (iIndepFun_iff_map_fun_eq_pi_map hm).1 hind] at h
  have h3 (i : ι) : ∫ y, y ^ 2 ∂μ.map (X i) = ∫ ω, X i ω ^ 2 ∂μ :=
    integral_map (hm i) (by fun_prop)
  simp only [h3] at h
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _)
    (Measure.le_map_apply (AEMeasurable.of_eval hm)
      {x | t * √(∑ i, (x i ^ 2 + ∫ ω, X i ω ^ 2 ∂μ)) ≤ ∑ i, x i ∧
        0 < ∑ i, (x i ^ 2 + ∫ ω, X i ω ^ 2 ∂μ)})) h

end ProbabilityTheory
