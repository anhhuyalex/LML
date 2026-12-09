/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TotalVariationCountable
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.UniformOn

/-!
# Low-temperature finite Gibbs measures via `Measure.tilted`

For an energy `U : S → ℝ` on a finite space and inverse temperature `β : ℝ`, this file studies
the low-temperature (`β → ∞`) behavior of Mathlib's `Measure.count.tilted fun x => -(β * U x)`:

* **Concentration in total variation:** the point masses converge to the uniform law on the
  global minimizers `{z | ∀ y, U z ≤ U y}`, so `tvDist` converges to `0`
  (`tendsto_tvDist_count_tilted_neg_mul_uniformOn`), and the mean energy converges to `⨅ y, U y`
  (`tendsto_sum_count_tilted_neg_mul_real_singleton_mul`).
* **Monotonicity & Lipschitz regularity:** the point mass of a global minimizer increases
  monotonically in `β` (`monotone_count_tilted_neg_mul_real_singleton`), while every non-minimizer
  eventually decreases (`exists_antitoneOn_count_tilted_neg_mul_real_singleton`), and every point
  mass is `(b - a)`-Lipschitz when `U` ranges in `[a, b]`
  (`lipschitzWith_count_tilted_neg_mul_real_singleton`).
* **Maximization (`exp (β H x)`) counterparts:** corollaries for
  `Measure.count.tilted fun x => β * H x` concentrating on `{z | ∀ y, H y ≤ H z}`.

Adapted from `TauCeti/Probability/Distributions/Gibbs/Basic.lean` and `LowTemperature.lean`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {S : Type*}

private theorem sum_exp_neg_mul_pos [Fintype S] (U : S → ℝ) (β : ℝ) (x : S) :
    0 < ∑ y, exp (-(β * U y)) :=
  Finset.sum_pos (fun _ _ => exp_pos _) ⟨x, Finset.mem_univ x⟩

section Finite

variable [MeasurableSpace S] [Finite S] [MeasurableSingletonClass S]

omit [Finite S] in
/-- Point mass under `Measure.count.tilted (fun y => -(β * U y))`. -/
theorem count_tilted_neg_mul_singleton (U : S → ℝ) (β : ℝ) (x : S) :
    (Measure.count.tilted fun y => -(β * U y)) {x} =
      ENNReal.ofReal (exp (-(β * U x)) / ∫ y, exp (-(β * U y)) ∂Measure.count) := by
  simp [tilted_apply' _ _ (measurableSet_singleton x), Measure.restrict_singleton]

/-- Real point mass under `Measure.count.tilted (fun y => -(β * U y))`. -/
theorem count_tilted_neg_mul_real_singleton (U : S → ℝ) (β : ℝ) (x : S) :
    (Measure.count.tilted fun y => -(β * U y)).real {x} =
      exp (-(β * U x)) / ∫ y, exp (-(β * U y)) ∂Measure.count := by
  have : Nonempty S := ⟨x⟩
  have : Fintype S := Fintype.ofFinite S
  have hZ : 0 < ∫ y, exp (-(β * U y)) ∂Measure.count := by
    rw [integral_fintype]
    · simpa [measureReal_def] using sum_exp_neg_mul_pos U β x
    · exact .of_finite
  rw [measureReal_def, count_tilted_neg_mul_singleton,
    ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le hZ.le)]

/-- `Fintype` sum formula for `count_tilted_neg_mul_real_singleton`. -/
theorem count_tilted_neg_mul_real_singleton_fintype [Fintype S] (U : S → ℝ) (β : ℝ) (x : S) :
    (Measure.count.tilted fun y => -(β * U y)).real {x} =
      exp (-(β * U x)) / ∑ y, exp (-(β * U y)) := by
  rw [count_tilted_neg_mul_real_singleton, integral_fintype]
  · simp [measureReal_def]
  · exact .of_finite

/-- Positivity of point masses under `Measure.count.tilted (fun y => -(β * U y))`. -/
theorem count_tilted_neg_mul_real_singleton_pos (U : S → ℝ) (β : ℝ) (x : S) :
    0 < (Measure.count.tilted fun y => -(β * U y)).real {x} := by
  have : Fintype S := Fintype.ofFinite S
  rw [count_tilted_neg_mul_real_singleton_fintype]
  exact div_pos (exp_pos _) (sum_exp_neg_mul_pos U β x)

/-- Shifting `U` by a constant leaves `Measure.count.tilted (fun x => -(β * U x))` unchanged. -/
theorem count_tilted_neg_mul_add_const (U : S → ℝ) (c β : ℝ) :
    (Measure.count.tilted fun x => -(β * (U x + c))) =
      Measure.count.tilted fun x => -(β * U x) := by
  have : Fintype S := Fintype.ofFinite S
  refine Measure.ext_iff_singleton.2 fun x => ?_
  rw [count_tilted_neg_mul_singleton, count_tilted_neg_mul_singleton]
  have he (y : S) : exp (-(β * (U y + c))) = exp (-(β * c)) * exp (-(β * U y)) := by
    rw [← exp_add]; ring_nf
  have hZ : ∫ y, exp (-(β * (U y + c))) ∂Measure.count =
      exp (-(β * c)) * ∫ y, exp (-(β * U y)) ∂Measure.count := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => he y)
  rw [he x, hZ, mul_div_mul_left _ _ (exp_pos _).ne']

/-- Derivative of a point mass with respect to the inverse temperature `β`. -/
theorem hasDerivAt_count_tilted_neg_mul_real_singleton [Fintype S] (U : S → ℝ) (β : ℝ) (x : S) :
    HasDerivAt (fun t => (Measure.count.tilted fun y => -(t * U y)).real {x})
      ((Measure.count.tilted fun y => -(β * U y)).real {x} *
        (∑ y, (Measure.count.tilted fun z => -(β * U z)).real {y} * U y - U x)) β := by
  have he (y : S) : HasDerivAt (fun t => exp (-(t * U y))) (exp (-(β * U y)) * -U y) β := by
    simpa using ((hasDerivAt_mul_const (U y)).neg).exp
  have hZ := HasDerivAt.fun_sum (u := Finset.univ) fun y _ => he y
  have hZ₀ := (sum_exp_neg_mul_pos U β x).ne'
  simp_rw [count_tilted_neg_mul_real_singleton_fintype]
  convert HasDerivAt.fun_div (he x) hZ hZ₀ using 1
  have hmean : ∑ y, exp (-(β * U y)) / (∑ z, exp (-(β * U z))) * U y =
      (∑ y, exp (-(β * U y)) * U y) / ∑ z, exp (-(β * U z)) := by
    simp_rw [div_mul_eq_mul_div, Finset.sum_div]
  simp_rw [hmean, mul_neg, Finset.sum_neg_distrib]
  field_simp
  ring

/-- If `U` takes values in `[a, b]`, then the `β`-derivative of every point mass has absolute
value at most `b - a`. -/
theorem abs_deriv_count_tilted_neg_mul_real_singleton_le {U : S → ℝ} {a b : ℝ}
    (ha : ∀ y, a ≤ U y) (hb : ∀ y, U y ≤ b) (β : ℝ) (x : S) :
    |deriv (fun t => (Measure.count.tilted fun y => -(t * U y)).real {x}) β| ≤ b - a := by
  have : Fintype S := Fintype.ofFinite S
  rw [(hasDerivAt_count_tilted_neg_mul_real_singleton U β x).deriv]
  have : Nonempty S := ⟨x⟩
  set μ : Measure S := Measure.count.tilted fun y => -(β * U y)
  have hμ (y : S) : 0 ≤ μ.real {y} := (count_tilted_neg_mul_real_singleton_pos U β y).le
  have hsum : ∑ y, μ.real {y} = 1 := by
    simp only [μ, count_tilted_neg_mul_real_singleton_fintype, ← Finset.sum_div]
    exact div_self (sum_exp_neg_mul_pos U β x).ne'
  obtain ⟨hlo, hhi⟩ : ∑ y, μ.real {y} * U y ∈ Set.Icc a b :=
    (convex_Icc a b).sum_mem (fun y _ => hμ y) hsum fun y _ => ⟨ha y, hb y⟩
  have hdiff : |∑ y, μ.real {y} * U y - U x| ≤ b - a :=
    abs_sub_le_iff.2 ⟨by linarith [ha x], by linarith [hb x]⟩
  rw [abs_mul, abs_of_nonneg (hμ x)]
  calc μ.real {x} * |∑ y, μ.real {y} * U y - U x| ≤ 1 * (b - a) :=
        mul_le_mul measureReal_le_one hdiff (abs_nonneg _) zero_le_one
    _ = b - a := one_mul _

/-- If `U` takes values in `[a, b]`, then each point mass is `(b - a)`-Lipschitz in `β`. -/
theorem lipschitzWith_count_tilted_neg_mul_real_singleton {U : S → ℝ} {a b : ℝ}
    (ha : ∀ y, a ≤ U y) (hb : ∀ y, U y ≤ b) (x : S) :
    LipschitzWith (b - a).toNNReal
      fun β => (Measure.count.tilted fun y => -(β * U y)).real {x} := by
  have : Fintype S := Fintype.ofFinite S
  refine lipschitzWith_of_nnnorm_deriv_le
    (fun β => (hasDerivAt_count_tilted_neg_mul_real_singleton U β x).differentiableAt) fun β => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal']
  exact (abs_deriv_count_tilted_neg_mul_real_singleton_le ha hb β x).trans (le_max_left _ _)

/-- **Point masses at zero temperature.** As `β → ∞`, the mass of each point under
`Measure.count.tilted (fun y => -(β * U y))` converges to its mass under `uniformOn` of the
global minimizers `{z | ∀ y, U z ≤ U y}`. -/
theorem tendsto_count_tilted_neg_mul_real_singleton (U : S → ℝ) (x : S) :
    Tendsto (fun β => (Measure.count.tilted fun y => -(β * U y)).real {x}) atTop
      (𝓝 ((uniformOn {z | ∀ y, U z ≤ U y}).real {x})) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have : Nonempty S := ⟨x⟩
  obtain ⟨z, hz⟩ := Finite.exists_min U
  set M := Finset.univ.filter fun w => ∀ y, U w ≤ U y
  have hMs : {w | ∀ y, U w ≤ U y} = (M : Set S) := by ext; simp [M]
  have he (y : S) : Tendsto (fun β => exp (-(β * (U y + -U z)))) atTop
      (𝓝 (if y ∈ M then 1 else 0)) := by
    by_cases hy : y ∈ M
    · have h0 : U y + -U z = 0 := by
        have := (Finset.mem_filter.1 hy).2 z
        linarith [hz y]
      simp [hy, h0]
    · have hlt : 0 < U y + -U z := by
        simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hy
        obtain ⟨w, hw⟩ := hy
        linarith [hz w]
      simp only [hy, ↓reduceIte]
      exact tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hlt)
  have hsum : ∑ y, (if y ∈ M then (1 : ℝ) else 0) = M.card := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcard : (M.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨z, by simp [M, hz]⟩).ne'
  have hfun : (fun β => (Measure.count.tilted fun y => -(β * U y)).real {x}) =
      fun β => exp (-(β * (U x + -U z))) / ∑ y, exp (-(β * (U y + -U z))) := by
    ext β
    rw [← count_tilted_neg_mul_add_const U (-U z) β, count_tilted_neg_mul_real_singleton_fintype]
  rw [hfun, hMs]
  convert (he x).div (tendsto_finsetSum Finset.univ fun y _ => he y) (hsum ▸ hcard) using 2
  rw [hsum, measureReal_def, show ({x} : Set S) = (({x} : Finset S) : Set S) by simp,
    uniformOn_apply_finset]
  by_cases hx : x ∈ M
  · simp [hx, ENNReal.toReal_inv]
  · simp [hx]

/-- **Total variation convergence at zero temperature.** As `β → ∞`, the finite Gibbs law
`Measure.count.tilted (fun y => -(β * U y))` converges in total variation to the uniform measure
on the global minimizers of `U`. -/
theorem tendsto_tvDist_count_tilted_neg_mul_uniformOn (U : S → ℝ) :
    Tendsto (fun β => tvDist (Measure.count.tilted fun y => -(β * U y))
      (uniformOn {x | ∀ y, U x ≤ U y})) atTop (𝓝 0) := by
  rcases isEmpty_or_nonempty S with hS | _
  · simp only [Measure.eq_zero_of_isEmpty, tvDist_self]
    exact tendsto_const_nhds
  exact tendsto_tvDist_of_tendsto_measureReal_singleton
    (tendsto_count_tilted_neg_mul_real_singleton U)

/-- **Zero-temperature limit of the mean energy.** On a finite space, the mean energy tends to
`⨅ y, U y` as `β → ∞`. -/
theorem tendsto_sum_count_tilted_neg_mul_real_singleton_mul [Fintype S] (U : S → ℝ) :
    Tendsto (fun β => ∑ y, (Measure.count.tilted fun z => -(β * U z)).real {y} * U y) atTop
      (𝓝 (⨅ y, U y)) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · have : IsEmpty S := hS
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.iInf_of_isEmpty]
    exact tendsto_const_nhds
  obtain ⟨z, hz⟩ := Finite.exists_min U
  convert tendsto_finsetSum Finset.univ fun y _ =>
    (tendsto_count_tilted_neg_mul_real_singleton U y).mul_const (U y) using 2
  set u := uniformOn {w | ∀ y, U w ≤ U y}
  have : IsProbabilityMeasure u := isProbabilityMeasure_uniformOn (toFinite _) ⟨z, hz⟩
  have hterm (y : S) : u.real {y} * U y = u.real {y} * ⨅ w, U w := by
    by_cases hy : ∀ w, U y ≤ U w
    · rw [le_antisymm (le_ciInf hy) (ciInf_le (Set.finite_range U).bddBelow y)]
    · have h0 : u {y} = 0 :=
        (uniformOn_eq_zero_iff (toFinite _)).2 (inter_singleton_eq_empty.2 hy)
      simp [measureReal_def, h0]
  simp_rw [hterm, ← Finset.sum_mul, sum_measureReal_singleton, Finset.coe_univ, probReal_univ,
    one_mul]

/-- **The mass of a global minimizer grows with `β`.** If `U x` is the least value of `U`, then
`β ↦ (Measure.count.tilted (fun y => -(β * U y))).real {x}` is nondecreasing on `ℝ`. -/
theorem monotone_count_tilted_neg_mul_real_singleton {U : S → ℝ} {x : S} (hx : ∀ y, U x ≤ U y) :
    Monotone fun β => (Measure.count.tilted fun y => -(β * U y)).real {x} := by
  have : Fintype S := Fintype.ofFinite S
  have : Nonempty S := ⟨x⟩
  refine monotone_of_deriv_nonneg
    (fun β => (hasDerivAt_count_tilted_neg_mul_real_singleton U β x).differentiableAt)
    fun β => ?_
  rw [(hasDerivAt_count_tilted_neg_mul_real_singleton U β x).deriv]
  refine mul_nonneg (count_tilted_neg_mul_real_singleton_pos U β x).le (sub_nonneg.2 ?_)
  have hsum : ∑ y, (Measure.count.tilted fun z => -(β * U z)).real {y} = 1 := by
    simp only [count_tilted_neg_mul_real_singleton_fintype, ← Finset.sum_div]
    exact div_self (sum_exp_neg_mul_pos U β x).ne'
  exact (convex_Ici (U x)).sum_mem (t := Finset.univ)
    (fun y _ => (count_tilted_neg_mul_real_singleton_pos U β y).le) hsum fun y _ => hx y

/-- **The mass of a non-minimizer eventually decreases.** If `U x` is not the minimum of `U`, then
`β ↦ (Measure.count.tilted (fun y => -(β * U y))).real {x}` is antitone on `[b, ∞)` for some `b`. -/
theorem exists_antitoneOn_count_tilted_neg_mul_real_singleton {U : S → ℝ} {x : S}
    (hx : ¬∀ y, U x ≤ U y) :
    ∃ b, AntitoneOn (fun β => (Measure.count.tilted fun y => -(β * U y)).real {x}) (Ici b) := by
  have : Fintype S := Fintype.ofFinite S
  obtain ⟨w, hw⟩ := not_forall.1 hx
  rw [not_le] at hw
  have hlt : ⨅ y, U y < U x := (ciInf_le (Set.finite_range U).bddBelow w).trans_lt hw
  obtain ⟨b, hb⟩ := eventually_atTop.1
    ((tendsto_sum_count_tilted_neg_mul_real_singleton_mul U).eventually (gt_mem_nhds hlt))
  have hd : Differentiable ℝ fun β =>
      (Measure.count.tilted fun y => -(β * U y)).real {x} :=
    fun β => (hasDerivAt_count_tilted_neg_mul_real_singleton U β x).differentiableAt
  refine ⟨b, antitoneOn_of_deriv_nonpos (convex_Ici b) hd.continuous.continuousOn
    hd.differentiableOn fun β hβ => ?_⟩
  rw [interior_Ici] at hβ
  rw [(hasDerivAt_count_tilted_neg_mul_real_singleton U β x).deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (count_tilted_neg_mul_real_singleton_pos U β x).le
    (sub_nonpos.2 (hb β (le_of_lt hβ)).le)

/-! ### Spin-glass (`+β * H`) maximization counterparts -/

/-- Total variation convergence of `Measure.count.tilted (fun y => β * H y)` to `uniformOn` on
the global maximizers `{z | ∀ y, H y ≤ H z}` as `β → ∞`. -/
theorem tendsto_tvDist_count_tilted_mul_uniformOn (H : S → ℝ) :
    Tendsto (fun β => tvDist (Measure.count.tilted fun y => β * H y)
      (uniformOn {x | ∀ y, H y ≤ H x})) atTop (𝓝 0) := by
  simpa only [Pi.neg_apply, mul_neg, neg_neg, neg_le_neg_iff] using
    tendsto_tvDist_count_tilted_neg_mul_uniformOn (-H)

/-- If `H x` is a global maximum of `H`, then `β ↦ (Measure.count.tilted (fun y => β * H y)).real
{x}` is nondecreasing on `ℝ`. -/
theorem monotone_count_tilted_mul_real_singleton {H : S → ℝ} {x : S} (hx : ∀ y, H y ≤ H x) :
    Monotone fun β => (Measure.count.tilted fun y => β * H y).real {x} := by
  simpa only [Pi.neg_apply, mul_neg, neg_neg] using
    monotone_count_tilted_neg_mul_real_singleton (U := -H) (x := x) fun y =>
      neg_le_neg (hx y)

end Finite

end ProbabilityTheory
