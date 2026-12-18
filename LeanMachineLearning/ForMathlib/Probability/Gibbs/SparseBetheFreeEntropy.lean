/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhAddition
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TanhSecondDifference
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.CouplingQuadratic
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCost
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.CompoundPoissonVariation

/-!
# The Bethe free entropy of the sparse Ising ferromagnet

In the incoming-field variables `u` (the cavity biases `artanh (tanh J tanh w)`, `w` a cavity field)
the Bethe free entropy per vertex of the Ising ferromagnet with coupling `J` and fields `f ω` on a
Poisson(`c`) graph is, for a law `ν` of `u`,
`Φ (J, ν) = 𝔼 log 2 cosh (f + ∑_{k<K} u_k) + (c / 2) log cosh J - c 𝔼 log cosh u
  - (c / 2) 𝔼 log (1 + tanh u tanh u' / tanh J)`,
`K ∼ Poisson c`, `u, u', u_k ∼ ν` i.i.d. (Krzakala–Zdeborová, Section 4.3). It is stationary at the
invariant law `ν = 𝒯 ν`, and `abs_sparseBetheFreeEntropy_sub_le` is the quantitative version: two
laws coupled by `π` have `|Φ (J, ν') - Φ (J, ν)| ≤ K (𝔼_π |u' - u|)²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped NNReal

namespace SimpleGraph

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] {f : Ω → ℝ}

/-- **The Bethe free entropy of the sparse Ising ferromagnet** at the law `ν` of the incoming
fields. -/
noncomputable def sparseBetheFreeEntropy (c : ℝ≥0) (ρ : Measure Ω) (f : Ω → ℝ) (J : ℝ)
    (ν : Measure ℝ) : ℝ :=
  ∫ w, Real.log (2 * Real.cosh w) ∂compoundLaw c ρ f ν + c / 2 * Real.log (Real.cosh J) -
    c * ∫ u, Real.log (Real.cosh u) ∂ν -
    c / 2 * ∫ z, Real.log (1 + tanh z.1 * tanh z.2 / tanh J) ∂ν.prod ν

/-- **Stationarity at an invariant law**: if `ν = 𝒯 ν`, the cavity field `w` of law
`compoundLaw ν` satisfies, for every `v`,
`𝔼 log 2 cosh (w + v) - log cosh v - 𝔼 log (1 + tanh v tanh u / tanh J) = 𝔼 log 2 cosh w`, so the
first variation of `Φ (J, ·)` vanishes. -/
theorem integral_log_two_mul_cosh_add_sub_eq {c : ℝ≥0} (hf : Measurable f) (hfi : Integrable f ρ)
    {J : ℝ} (hJ : 0 < J) {ν : Measure ℝ} [IsProbabilityMeasure ν] {b : ℝ} (hν : ∀ᵐ u ∂ν, |u| ≤ b)
    (hfix : (compoundLaw c ρ f ν).map (fun w => artanh (tanh J * tanh w)) = ν) (v : ℝ) :
    ∫ w, Real.log (2 * Real.cosh (w + v)) ∂compoundLaw c ρ f ν - Real.log (Real.cosh v) -
        ∫ u, Real.log (1 + tanh v * tanh u / tanh J) ∂ν =
      ∫ w, Real.log (2 * Real.cosh w) ∂compoundLaw c ρ f ν := by
  have htJ : 0 < tanh J := Real.tanh_pos hJ
  have := isProbabilityMeasure_compoundLaw (r := c) (ρ := ρ) hf ν
  have hψ := Real.lipschitzWith_log_two_mul_cosh
  have hψv := Real.lipschitzWith_log_two_mul_cosh_add v
  have hi := integrable_compoundLaw_of_lipschitz (r := c) (ρ := ρ) hf hfi hψ hν
  have hiv := integrable_compoundLaw_of_lipschitz (r := c) (ρ := ρ) hf hfi hψv hν
  have hL : Integrable (fun w => Real.log (1 + tanh w * tanh v)) (compoundLaw c ρ f ν) := by
    have h0 : Integrable (fun w => Real.log (2 * Real.cosh (w + v)) -
        Real.log (2 * Real.cosh w) - Real.log (Real.cosh v)) (compoundLaw c ρ f ν) :=
      (hiv.sub hi).sub (integrable_const _)
    refine h0.congr (.of_forall fun w => ?_)
    simp only [Real.log_two_mul_cosh_add w v]
    ring
  have hF : ∫ u, Real.log (1 + tanh v * tanh u / tanh J) ∂ν =
      ∫ w, Real.log (1 + tanh w * tanh v) ∂compoundLaw c ρ f ν := by
    conv_lhs => rw [← hfix]
    have hm : Measurable fun u : ℝ => Real.log (1 + tanh v * tanh u / tanh J) :=
      Real.measurable_log.comp (by fun_prop)
    rw [integral_map (φ := fun w => artanh (tanh J * tanh w))
      (measurable_artanh.comp (by fun_prop)).aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun w => ?_)
    beta_reduce
    rw [Real.tanh_artanh (mul_tanh_mem_Ioo (abs_tanh_lt_one J).le w)]
    congr 2
    field_simp
  have key : ∀ w, Real.log (2 * Real.cosh (w + v)) - Real.log (Real.cosh v) -
      Real.log (1 + tanh w * tanh v) = Real.log (2 * Real.cosh w) := fun w => by
    rw [Real.log_two_mul_cosh_add w v]; ring
  rw [hF]
  have h2 := integral_congr_ae (μ := compoundLaw c ρ f ν) (.of_forall key)
  have h3 : ∫ w, (Real.log (2 * Real.cosh (w + v)) - Real.log (Real.cosh v) -
      Real.log (1 + tanh w * tanh v)) ∂compoundLaw c ρ f ν =
      ∫ w, Real.log (2 * Real.cosh (w + v)) ∂compoundLaw c ρ f ν - Real.log (Real.cosh v) -
        ∫ w, Real.log (1 + tanh w * tanh v) ∂compoundLaw c ρ f ν := by
    have h4 : Integrable (fun w => Real.log (2 * Real.cosh (w + v)) - Real.log (Real.cosh v))
        (compoundLaw c ρ f ν) := hiv.sub (integrable_const _)
    rw [integral_sub h4 hL, integral_sub hiv (integrable_const _)]
    simp
  rw [← h3]
  exact h2

/-- **The site term to second order**: `𝔼 log 2 cosh` of the cavity field changes, between two
coupled laws of the incoming fields, by `c` times the first variation up to `(c² / 2) (𝔼 |Δu|)²`. -/
theorem abs_integral_site_sub_le {c : ℝ≥0} (hf : Measurable f) (hfi : Integrable f ρ)
    {γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure γ] {b : ℝ} (hd : ∀ᵐ y ∂γ, |y.2 - y.1| ≤ b)
    (hν0 : ∀ᵐ u ∂γ.map Prod.fst, |u| ≤ b) (hν1 : ∀ᵐ u ∂γ.map Prod.snd, |u| ≤ b) :
    |∫ w, Real.log (2 * Real.cosh w) ∂compoundLaw c ρ f (γ.map Prod.snd) -
        ∫ w, Real.log (2 * Real.cosh w) ∂compoundLaw c ρ f (γ.map Prod.fst) -
      c * ∫ y, ∫ w, (Real.log (2 * Real.cosh (w + y.2)) - Real.log (2 * Real.cosh (w + y.1)))
        ∂compoundLaw c ρ f (γ.map Prod.fst) ∂γ| ≤ (c : ℝ) ^ 2 / 2 * (∫ y, |y.2 - y.1| ∂γ) ^ 2 := by
  have h0 : IsProbabilityMeasure (γ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have h1 : IsProbabilityMeasure (γ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hψ := Real.lipschitzWith_log_two_mul_cosh
  have hψc := Real.continuous_log_two_mul_cosh
  have hi0 := integrable_compoundLaw_of_lipschitz (r := c) (ρ := ρ) hf hfi hψ hν0
  have hi1 := integrable_compoundLaw_of_lipschitz (r := c) (ρ := ρ) hf hfi hψ hν1
  have hA := abs_integral_compoundLaw_sub_le (r := c) hf hψ (M := 1) zero_le_one
    (fun s a b => Real.abs_log_two_mul_cosh_second_difference_le s a b) hd hi0 hi1
  have := isProbabilityMeasure_compoundLaw (r := c) (ρ := ρ) hf (γ.map Prod.fst)
  have hhm : Measurable fun z : ℝ × (ℝ × ℝ) =>
      Real.log (2 * Real.cosh (z.1 + z.2.2)) - Real.log (2 * Real.cosh (z.1 + z.2.1)) := by
    have := hψc.measurable
    fun_prop
  have hhb : ∀ᵐ z ∂(compoundLaw c ρ f (γ.map Prod.fst)).prod γ,
      |Real.log (2 * Real.cosh (z.1 + z.2.2)) - Real.log (2 * Real.cosh (z.1 + z.2.1))| ≤ b := by
    have := (measurePreserving_snd (μ := compoundLaw c ρ f (γ.map Prod.fst)) (ν := γ)
      ).quasiMeasurePreserving.ae hd
    filter_upwards [this] with z hz
    refine (Real.abs_log_two_mul_cosh_sub_le _ _).trans (le_of_eq_of_le ?_ hz)
    congr 1
    ring
  have hswap := integral_integral_swap (μ := compoundLaw c ρ f (γ.map Prod.fst)) (ν := γ)
    (f := fun w y => Real.log (2 * Real.cosh (w + y.2)) - Real.log (2 * Real.cosh (w + y.1)))
    (.of_bound hhm.aestronglyMeasurable b (hhb.mono fun z hz => by rwa [Real.norm_eq_abs]))
  rw [← hswap]
  rwa [mul_one] at hA

/-- **The edge term to second order**: the quadratic functional `ν ↦ 𝔼 log (1 + tanh u tanh u' / t)`
on laws on `[0, b]` changes between two coupled laws by twice its first variation up to
`t⁻¹ (𝔼 |Δu|)²`. -/
theorem abs_integral_edge_sub_le {t : ℝ} (ht : 0 < t) {γ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure γ] {b : ℝ} (hb : ∀ᵐ y ∂γ, y.1 ∈ Icc 0 b ∧ y.2 ∈ Icc 0 b) :
    |∫ z, Real.log (1 + tanh z.1 * tanh z.2 / t) ∂(γ.map Prod.snd).prod (γ.map Prod.snd) -
        ∫ z, Real.log (1 + tanh z.1 * tanh z.2 / t) ∂(γ.map Prod.fst).prod (γ.map Prod.fst) -
      2 * ∫ y, (∫ u, Real.log (1 + tanh y.2 * tanh u / t) ∂γ.map Prod.fst -
        ∫ u, Real.log (1 + tanh y.1 * tanh u / t) ∂γ.map Prod.fst) ∂γ| ≤
    t⁻¹ * (∫ y, |y.2 - y.1| ∂γ) ^ 2 := by
  have hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ tanh x := fun x hx => Real.tanh_nonneg hx
  refine abs_integral_prod_sub_sub_le (F := fun a b => Real.log (1 + tanh a * tanh b / t))
    (T := Icc 0 b) (C := Real.log (1 + t⁻¹)) (M := t⁻¹)
    (Real.measurable_log.comp (by fun_prop)) (fun a b => by rw [mul_comm]) hb ?_ ?_
    (.of_bound (by fun_prop) b (hb.mono fun y hy => ?_))
  · intro a ha a' ha'
    have h1 : 0 ≤ tanh a * tanh a' / t := div_nonneg (mul_nonneg (hnn a ha.1) (hnn a' ha'.1)) ht.le
    have h2 : tanh a * tanh a' / t ≤ t⁻¹ := by
      rw [div_eq_mul_inv]
      have e1 := (abs_lt.1 (Real.abs_tanh_lt_one a)).2
      have e2 := (abs_lt.1 (Real.abs_tanh_lt_one a')).2
      have e3 := hnn a ha.1
      have e4 := hnn a' ha'.1
      exact mul_le_of_le_one_left (inv_nonneg.2 ht.le) (by nlinarith)
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact Real.log_le_log (by linarith) (by linarith)
  · intro a ha a' ha' b' hb' b'' hb''
    exact Real.abs_log_one_add_tanh_mul_tanh_second_difference_le ht ha.1 ha'.1 hb'.1 hb''.1
  · rw [Real.norm_eq_abs, abs_abs, abs_le]
    constructor <;> linarith [hy.1.1, hy.1.2, hy.2.1, hy.2.2]

/-- **The first variation of the site term at an invariant law**: along a coupling `γ`, the
variation of `𝔼 log 2 cosh w` is the sum of the variations of the vertex term `log cosh u` and of
the edge term `𝔼 log (1 + tanh u tanh u' / tanh J)`. -/
theorem integral_site_variation_eq {c : ℝ≥0} (hf : Measurable f) (hfi : Integrable f ρ)
    {J : ℝ} (hJ : 0 < J) {γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure γ] {b : ℝ}
    (hd : ∀ᵐ y ∂γ, |y.2 - y.1| ≤ b) (hν0 : ∀ᵐ u ∂γ.map Prod.fst, |u| ≤ b)
    (hfix : (compoundLaw c ρ f (γ.map Prod.fst)).map (fun w => artanh (tanh J * tanh w)) =
      γ.map Prod.fst) :
    ∫ y, ∫ w, (Real.log (2 * Real.cosh (w + y.2)) - Real.log (2 * Real.cosh (w + y.1)))
        ∂compoundLaw c ρ f (γ.map Prod.fst) ∂γ =
      ∫ y, (Real.log (Real.cosh y.2) - Real.log (Real.cosh y.1)) ∂γ +
      ∫ y, (∫ u, Real.log (1 + tanh y.2 * tanh u / tanh J) ∂γ.map Prod.fst -
        ∫ u, Real.log (1 + tanh y.1 * tanh u / tanh J) ∂γ.map Prod.fst) ∂γ := by
  have h0 : IsProbabilityMeasure (γ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hμ := isProbabilityMeasure_compoundLaw (r := c) (ρ := ρ) hf (γ.map Prod.fst)
  have hψc := Real.continuous_log_two_mul_cosh
  have hlc := Real.lipschitzWith_log_cosh
  have hint : ∀ v : ℝ, Integrable (fun w => Real.log (2 * Real.cosh (w + v)))
      (compoundLaw c ρ f (γ.map Prod.fst)) := fun v =>
    integrable_compoundLaw_of_lipschitz (r := c) (ρ := ρ) hf hfi
      (Real.lipschitzWith_log_two_mul_cosh_add v) hν0
  have hpt : ∀ y : ℝ × ℝ, ∫ w, (Real.log (2 * Real.cosh (w + y.2)) -
      Real.log (2 * Real.cosh (w + y.1))) ∂compoundLaw c ρ f (γ.map Prod.fst) =
      (Real.log (Real.cosh y.2) - Real.log (Real.cosh y.1)) +
      (∫ u, Real.log (1 + tanh y.2 * tanh u / tanh J) ∂γ.map Prod.fst -
        ∫ u, Real.log (1 + tanh y.1 * tanh u / tanh J) ∂γ.map Prod.fst) := fun y => by
    have e2 := integral_log_two_mul_cosh_add_sub_eq hf hfi hJ hν0 hfix y.2
    have e1 := integral_log_two_mul_cosh_add_sub_eq hf hfi hJ hν0 hfix y.1
    rw [integral_sub (hint y.2) (hint y.1)]
    linarith
  have hAm : StronglyMeasurable fun y : ℝ × ℝ => ∫ w, (Real.log (2 * Real.cosh (w + y.2)) -
      Real.log (2 * Real.cosh (w + y.1))) ∂compoundLaw c ρ f (γ.map Prod.fst) := by
    refine StronglyMeasurable.integral_prod_left
      (f := fun (w : ℝ) (y : ℝ × ℝ) => Real.log (2 * Real.cosh (w + y.2)) -
        Real.log (2 * Real.cosh (w + y.1))) ?_
    have := hψc.measurable
    exact (by fun_prop : Measurable fun z : ℝ × (ℝ × ℝ) =>
      Real.log (2 * Real.cosh (z.1 + z.2.2)) - Real.log (2 * Real.cosh (z.1 + z.2.1))
      ).stronglyMeasurable
  have hAi : Integrable (fun y : ℝ × ℝ => ∫ w, (Real.log (2 * Real.cosh (w + y.2)) -
      Real.log (2 * Real.cosh (w + y.1))) ∂compoundLaw c ρ f (γ.map Prod.fst)) γ := by
    refine .of_bound hAm.aestronglyMeasurable b (hd.mono fun y hy => ?_)
    have := norm_integral_le_of_norm_le_const
      (μ := compoundLaw c ρ f (γ.map Prod.fst)) (C := b)
      (f := fun w => Real.log (2 * Real.cosh (w + y.2)) - Real.log (2 * Real.cosh (w + y.1)))
      (.of_forall fun w => by
        rw [Real.norm_eq_abs]
        refine (Real.abs_log_two_mul_cosh_sub_le _ _).trans (le_of_eq_of_le ?_ hy)
        congr 1
        ring)
    rwa [probReal_univ, mul_one] at this
  have hlci : Integrable (fun y : ℝ × ℝ => Real.log (Real.cosh y.2) - Real.log (Real.cosh y.1))
      γ := by
    have hm : Measurable fun y : ℝ × ℝ => Real.log (Real.cosh y.2) - Real.log (Real.cosh y.1) := by
      have := hlc.continuous.measurable
      fun_prop
    refine .of_bound hm.aestronglyMeasurable b (hd.mono fun y hy => ?_)
    have := hlc.dist_le_mul y.2 y.1
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at this
    rw [Real.norm_eq_abs]
    exact this.trans hy
  have hFi : Integrable (fun y : ℝ × ℝ => ∫ u, Real.log (1 + tanh y.2 * tanh u / tanh J)
      ∂γ.map Prod.fst - ∫ u, Real.log (1 + tanh y.1 * tanh u / tanh J) ∂γ.map Prod.fst) γ := by
    have e : (fun y : ℝ × ℝ => ∫ u, Real.log (1 + tanh y.2 * tanh u / tanh J)
        ∂γ.map Prod.fst - ∫ u, Real.log (1 + tanh y.1 * tanh u / tanh J) ∂γ.map Prod.fst) =
        fun y => (∫ w, (Real.log (2 * Real.cosh (w + y.2)) -
          Real.log (2 * Real.cosh (w + y.1))) ∂compoundLaw c ρ f (γ.map Prod.fst)) -
          (Real.log (Real.cosh y.2) - Real.log (Real.cosh y.1)) :=
      funext fun y => by rw [hpt y]; ring
    rw [e]
    exact hAi.sub hlci
  rw [← integral_add hlci hFi]
  exact integral_congr_ae (.of_forall hpt)

/-- **The Bethe free entropy is stationary at an invariant law, to second order**: if `ν = 𝒯 ν` and
`ν'` is coupled to `ν` by `γ`, with all coordinates in `[0, b]`, then
`|Φ (J, ν') - Φ (J, ν)| ≤ (c² / 2 + (c / 2) / tanh J) (𝔼_γ |u' - u|)²`. -/
theorem abs_sparseBetheFreeEntropy_sub_le {c : ℝ≥0} (hf : Measurable f) (hfi : Integrable f ρ)
    {J : ℝ} (hJ : 0 < J) {γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure γ] {b : ℝ}
    (hb : ∀ᵐ y ∂γ, y.1 ∈ Icc 0 b ∧ y.2 ∈ Icc 0 b)
    (hfix : (compoundLaw c ρ f (γ.map Prod.fst)).map (fun w => artanh (tanh J * tanh w)) =
      γ.map Prod.fst) :
    |sparseBetheFreeEntropy c ρ f J (γ.map Prod.snd) -
        sparseBetheFreeEntropy c ρ f J (γ.map Prod.fst)| ≤
      ((c : ℝ) ^ 2 / 2 + c / 2 * (tanh J)⁻¹) * (∫ y, |y.2 - y.1| ∂γ) ^ 2 := by
  have htJ : 0 < tanh J := Real.tanh_pos hJ
  have h0 : IsProbabilityMeasure (γ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have h1 : IsProbabilityMeasure (γ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hd : ∀ᵐ y ∂γ, |y.2 - y.1| ≤ b := by
    filter_upwards [hb] with y hy
    rw [abs_le]
    constructor <;> linarith [hy.1.1, hy.1.2, hy.2.1, hy.2.2]
  have hν0 : ∀ᵐ u ∂γ.map Prod.fst, |u| ≤ b := by
    rw [ae_map_iff measurable_fst.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
    filter_upwards [hb] with y hy
    rw [abs_of_nonneg hy.1.1]
    exact hy.1.2
  have hν1 : ∀ᵐ u ∂γ.map Prod.snd, |u| ≤ b := by
    rw [ae_map_iff measurable_snd.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
    filter_upwards [hb] with y hy
    rw [abs_of_nonneg hy.2.1]
    exact hy.2.2
  have hlc := Real.lipschitzWith_log_cosh
  have hlcb : ∀ u : ℝ, |Real.log (Real.cosh u)| ≤ |u| := fun u => by
    rw [abs_of_nonneg (Real.log_nonneg (Real.one_le_cosh u))]
    exact Real.log_cosh_le_abs u
  have hl0 : Integrable (fun y : ℝ × ℝ => Real.log (Real.cosh y.1)) γ := by
    have hm : Measurable fun y : ℝ × ℝ => Real.log (Real.cosh y.1) := by
      have := hlc.continuous.measurable
      fun_prop
    refine .of_bound hm.aestronglyMeasurable b (hb.mono fun y hy => ?_)
    rw [Real.norm_eq_abs]
    exact (hlcb _).trans (by rw [abs_of_nonneg hy.1.1]; exact hy.1.2)
  have hl1 : Integrable (fun y : ℝ × ℝ => Real.log (Real.cosh y.2)) γ := by
    have hm : Measurable fun y : ℝ × ℝ => Real.log (Real.cosh y.2) := by
      have := hlc.continuous.measurable
      fun_prop
    refine .of_bound hm.aestronglyMeasurable b (hb.mono fun y hy => ?_)
    rw [Real.norm_eq_abs]
    exact (hlcb _).trans (by rw [abs_of_nonneg hy.2.1]; exact hy.2.2)
  have hlcm : ∫ u, Real.log (Real.cosh u) ∂γ.map Prod.snd -
      ∫ u, Real.log (Real.cosh u) ∂γ.map Prod.fst =
      ∫ y, (Real.log (Real.cosh y.2) - Real.log (Real.cosh y.1)) ∂γ := by
    rw [integral_map measurable_snd.aemeasurable hlc.continuous.measurable.aestronglyMeasurable,
      integral_map measurable_fst.aemeasurable hlc.continuous.measurable.aestronglyMeasurable,
      integral_sub hl1 hl0]
  have hvar := integral_site_variation_eq hf hfi hJ hd hν0 hfix
  have hX := abs_integral_site_sub_le (c := c) hf hfi hd hν0 hν1
  have hY := abs_integral_edge_sub_le htJ hb
  have hc : (0 : ℝ) ≤ c := c.2
  have htinv : 0 ≤ (tanh J)⁻¹ := inv_nonneg.2 htJ.le
  have hE : 0 ≤ (∫ y, |y.2 - y.1| ∂γ) ^ 2 := sq_nonneg _
  have h1 := congrArg (fun x => (c : ℝ) * x) hvar
  have h2 := congrArg (fun x => (c : ℝ) * x) hlcm
  beta_reduce at h1 h2
  rw [mul_add] at h1
  rw [abs_le] at hX hY ⊢
  have h3 := mul_le_mul_of_nonneg_left hY.1 hc
  have h4 := mul_le_mul_of_nonneg_left hY.2 hc
  unfold sparseBetheFreeEntropy
  constructor <;> nlinarith

/-- The edge integrand `log (1 + tanh u tanh u' / tanh x)` is bounded, hence integrable, for laws of
nonnegative incoming fields and a positive coupling. -/
theorem integrable_log_one_add_tanh_mul_tanh_div {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ u ∂ν, 0 ≤ u) {x : ℝ} (hx : 0 < x) :
    Integrable (fun z : ℝ × ℝ => Real.log (1 + tanh z.1 * tanh z.2 / tanh x)) (ν.prod ν) := by
  have htx : 0 < tanh x := Real.tanh_pos hx
  have hm : Measurable fun z : ℝ × ℝ => Real.log (1 + tanh z.1 * tanh z.2 / tanh x) :=
    Real.measurable_log.comp (by fun_prop)
  have h1 := (measurePreserving_fst (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hν
  have h2 := (measurePreserving_snd (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hν
  refine .of_bound hm.aestronglyMeasurable (tanh x)⁻¹ ?_
  filter_upwards [h1, h2] with z hz1 hz2
  have e1 : 0 ≤ tanh z.1 := Real.tanh_nonneg hz1
  have e2 : 0 ≤ tanh z.2 := Real.tanh_nonneg hz2
  have e3 := (abs_lt.1 (Real.abs_tanh_lt_one z.1)).2
  have e4 := (abs_lt.1 (Real.abs_tanh_lt_one z.2)).2
  have h3 : 0 ≤ tanh z.1 * tanh z.2 / tanh x := div_nonneg (mul_nonneg e1 e2) htx.le
  have h4 : tanh z.1 * tanh z.2 / tanh x ≤ (tanh x)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 htx.le) (by nlinarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + tanh z.1 * tanh z.2 / tanh x)]

omit [IsProbabilityMeasure ρ] in
/-- **The coupling derivative of the Bethe free entropy at a fixed law**: for a law `ν` of
nonnegative incoming fields, `x ↦ Φ (x, ν)` has at `J > 0` the derivative
`(c / 2) 𝔼 (m m' + tanh J) / (1 + m m' tanh J)`, `m m' = tanh u tanh u' / tanh J ^ 2`, the
integrand of the thermodynamic integration. -/
theorem hasDerivAt_sparseBetheFreeEntropy {c : ℝ≥0} {J : ℝ} (hJ : 0 < J) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ u ∂ν, 0 ≤ u) :
    HasDerivAt (fun x => sparseBetheFreeEntropy c ρ f x ν)
      (c / 2 * ∫ z, (tanh z.1 * tanh z.2 / tanh J ^ 2 + tanh J) /
        (1 + tanh z.1 * tanh z.2 / tanh J ^ 2 * tanh J) ∂ν.prod ν) J := by
  have htJ : 0 < tanh J := Real.tanh_pos hJ
  have ht0 : 0 < tanh (J / 2) := Real.tanh_pos (half_pos hJ)
  have h1 := (measurePreserving_fst (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hν
  have h2 := (measurePreserving_snd (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hν
  have hint : ∀ x : ℝ, 0 < x → Integrable (fun z : ℝ × ℝ =>
      (Real.log (Real.cosh x) - Real.log (1 + tanh z.1 * tanh z.2 / tanh x)) / 2) (ν.prod ν) :=
    fun x hx => ((integrable_const _).sub
      (integrable_log_one_add_tanh_mul_tanh_div hν hx)).div_const 2
  have hm : ∀ x : ℝ, Measurable fun z : ℝ × ℝ =>
      (Real.log (Real.cosh x) - Real.log (1 + tanh z.1 * tanh z.2 / tanh x)) / 2 := fun x =>
    (measurable_const.sub (Real.measurable_log.comp (by fun_prop))).div_const 2
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν.prod ν)
    (F := fun (x : ℝ) (z : ℝ × ℝ) =>
      (Real.log (Real.cosh x) - Real.log (1 + tanh z.1 * tanh z.2 / tanh x)) / 2)
    (F' := fun (x : ℝ) (z : ℝ × ℝ) => (tanh z.1 * tanh z.2 / tanh x ^ 2 + tanh x) /
      (1 + tanh z.1 * tanh z.2 / tanh x ^ 2 * tanh x) / 2)
    (s := Ioi (J / 2)) (Ioi_mem_nhds (half_lt_self hJ))
    (.of_forall fun x => (hm x).aestronglyMeasurable) (hint J hJ)
    (by
      refine Measurable.aestronglyMeasurable ?_
      fun_prop)
    (bound := fun _ => ((tanh (J / 2))⁻¹ ^ 2 + 1) / 2)
    ?_ (integrable_const _) ?_
  · have hF : ∀ x, J / 2 < x → ∫ z, (Real.log (Real.cosh x) -
        Real.log (1 + tanh z.1 * tanh z.2 / tanh x)) / 2 ∂ν.prod ν =
        (Real.log (Real.cosh x) - ∫ z, Real.log (1 + tanh z.1 * tanh z.2 / tanh x) ∂ν.prod ν) / 2 :=
      fun x hx => by
        rw [integral_div, integral_sub (integrable_const _)
          (integrable_log_one_add_tanh_mul_tanh_div hν (by linarith [half_pos hJ])),
          integral_const]
        simp
    refine (((key.2).const_mul (c : ℝ)).const_add
      (∫ w, Real.log (2 * Real.cosh w) ∂compoundLaw c ρ f ν -
        c * ∫ u, Real.log (Real.cosh u) ∂ν)).congr_of_eventuallyEq ?_ |>.congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds (half_lt_self hJ)] with x hx
      unfold sparseBetheFreeEntropy
      rw [hF x hx]
      ring
    · rw [integral_div]
      ring
  · filter_upwards [h1, h2] with z hz1 hz2 x hx
    have hx' : J / 2 < x := hx
    have htx : tanh (J / 2) ≤ tanh x := Real.strictMono_tanh.monotone hx'.le
    have htx1 := (abs_lt.1 (Real.abs_tanh_lt_one x)).2
    have e1 : 0 ≤ tanh z.1 := Real.tanh_nonneg hz1
    have e2 : 0 ≤ tanh z.2 := Real.tanh_nonneg hz2
    have e3 := (abs_lt.1 (Real.abs_tanh_lt_one z.1)).2
    have e4 := (abs_lt.1 (Real.abs_tanh_lt_one z.2)).2
    have htx0 : 0 < tanh x := ht0.trans_le htx
    have hp0 : 0 ≤ tanh z.1 * tanh z.2 := mul_nonneg e1 e2
    have hp1 : tanh z.1 * tanh z.2 ≤ 1 := by nlinarith
    have hm0 : 0 ≤ tanh z.1 * tanh z.2 / tanh x ^ 2 := div_nonneg hp0 (sq_nonneg _)
    have hm1 : tanh z.1 * tanh z.2 / tanh x ^ 2 ≤ (tanh (J / 2))⁻¹ ^ 2 :=
      calc tanh z.1 * tanh z.2 / tanh x ^ 2 ≤ 1 / tanh x ^ 2 :=
            div_le_div_of_nonneg_right hp1 (sq_nonneg _)
        _ = (tanh x)⁻¹ ^ 2 := by rw [inv_pow, one_div]
        _ ≤ (tanh (J / 2))⁻¹ ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.2 htx0.le) (inv_anti₀ ht0 htx) 2
    have hden : 1 ≤ 1 + tanh z.1 * tanh z.2 / tanh x ^ 2 * tanh x := by
      nlinarith [mul_nonneg hm0 htx0.le]
    have hq : (tanh z.1 * tanh z.2 / tanh x ^ 2 + tanh x) /
        (1 + tanh z.1 * tanh z.2 / tanh x ^ 2 * tanh x) ≤
        (tanh (J / 2))⁻¹ ^ 2 + 1 :=
      (div_le_self (by linarith) hden).trans (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (div_nonneg (by linarith)
      (by linarith)) zero_le_two)]
    linarith
  · filter_upwards [h1, h2] with z hz1 hz2 x hx
    have hx' : J / 2 < x := hx
    have htx0 : 0 < tanh x := by simpa using Real.strictMono_tanh (hx'.trans' (half_pos hJ))
    have e1 : 0 ≤ tanh z.1 := Real.tanh_nonneg hz1
    have e2 : 0 ≤ tanh z.2 := Real.tanh_nonneg hz2
    exact hasDerivAt_log_cosh_sub_log_one_add_div_tanh (hx'.trans' (half_pos hJ)).ne'
      (by have := div_nonneg (mul_nonneg e1 e2) htx0.le; linarith)

/-- **The Bethe free entropy at small coupling**: for a law `ν` of incoming fields in `[0, x]`,
`|Φ (x, ν) - 𝔼 log 2 cosh f| ≤ 3 c x`, the free entropy of the decoupled model. -/
theorem abs_sparseBetheFreeEntropy_sub_le_of_support {c : ℝ≥0} (hf : Measurable f)
    (hfi : Integrable f ρ) {x : ℝ} (hx : 0 < x) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ u ∂ν, u ∈ Icc 0 x) :
    |sparseBetheFreeEntropy c ρ f x ν - ∫ ω, Real.log (2 * Real.cosh (f ω)) ∂ρ| ≤ 3 * c * x := by
  have htx : 0 < tanh x := Real.tanh_pos hx
  have hb : ∀ᵐ u ∂ν, |u| ≤ x := hν.mono fun u hu => by
    rw [abs_of_nonneg hu.1]
    exact hu.2
  have h1 := abs_integral_compoundLaw_sub_le_of_lipschitz (r := c) (ρ := ρ) hf hfi
    Real.lipschitzWith_log_two_mul_cosh hb
  rw [NNReal.coe_one, one_mul] at h1
  have hlcn : ∀ u : ℝ, 0 ≤ Real.log (Real.cosh u) := fun u =>
    Real.log_nonneg (Real.one_le_cosh u)
  have hlc : |Real.log (Real.cosh x)| ≤ x := by
    rw [abs_of_nonneg (hlcn x)]
    exact (Real.log_cosh_le_abs x).trans_eq (abs_of_pos hx)
  have h2 : ‖∫ u, Real.log (Real.cosh u) ∂ν‖ ≤ x * ν.real univ := by
    refine norm_integral_le_of_norm_le_const (hν.mono fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hlcn u)]
    exact (Real.log_cosh_le_abs u).trans (by rw [abs_of_nonneg hu.1]; exact hu.2)
  have hν1 := (measurePreserving_fst (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hν
  have hν2 := (measurePreserving_snd (μ := ν) (ν := ν)).quasiMeasurePreserving.ae hν
  have h3 : ‖∫ z, Real.log (1 + tanh z.1 * tanh z.2 / tanh x) ∂ν.prod ν‖ ≤
      tanh x * (ν.prod ν).real univ := by
    refine norm_integral_le_of_norm_le_const ?_
    filter_upwards [hν1, hν2] with z hz1 hz2
    have e1 : 0 ≤ tanh z.1 := Real.tanh_nonneg hz1.1
    have e2 : 0 ≤ tanh z.2 := Real.tanh_nonneg hz2.1
    have e3 : tanh z.1 ≤ tanh x := Real.strictMono_tanh.monotone hz1.2
    have e4 : tanh z.2 ≤ tanh x := Real.strictMono_tanh.monotone hz2.2
    have e5 : tanh z.1 * tanh z.2 / tanh x ≤ tanh x := by
      rw [div_le_iff₀ htx]
      nlinarith [mul_le_mul e3 e4 e2 htx.le]
    have e6 : 0 ≤ tanh z.1 * tanh z.2 / tanh x := div_nonneg (mul_nonneg e1 e2) htx.le
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + tanh z.1 * tanh z.2 / tanh x)]
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h2
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h3
  have htx' : tanh x ≤ x :=
    (le_abs_self _).trans ((Real.abs_tanh_le_abs x).trans_eq (abs_of_pos hx))
  have hlcx : Real.log (Real.cosh x) ≤ x := (le_abs_self _).trans hlc
  have hc : (0 : ℝ) ≤ c := c.2
  have h4 := mul_le_mul_of_nonneg_left (abs_le.1 h2).2 hc
  have h5 := mul_le_mul_of_nonneg_left (abs_le.1 h2).1 hc
  have h6 := mul_le_mul_of_nonneg_left (abs_le.1 h3).2 hc
  have h7 := mul_le_mul_of_nonneg_left (abs_le.1 h3).1 hc
  have h8 := mul_le_mul_of_nonneg_left hlcx hc
  have h9 := mul_nonneg hc (hlcn x)
  rw [abs_le] at h1 ⊢
  unfold sparseBetheFreeEntropy
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left htx' hc]

/-- **The Bethe free entropy is stationary at an invariant law, in transport distance**: if `ν₀` is
invariant under the recursion at coupling `a` and `ν₁` is within transport cost `D` of `ν₀`, both
laws living on `[0, b]`, then `|Φ (a, ν₁) - Φ (a, ν₀)| ≤ (c² / 2 + (c / 2) / tanh a) D²`. -/
theorem abs_sparseBetheFreeEntropy_sub_le_of_transportCost {c : ℝ≥0} (hf : Measurable f)
    (hfi : Integrable f ρ) {a : ℝ} (ha : 0 < a) {b : ℝ} {ν₀ ν₁ : Measure ℝ}
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (hν₀ : ν₀ (Icc 0 b) = 1)
    (hν₁ : ν₁ (Icc 0 b) = 1)
    (hfix : (compoundLaw c ρ f ν₀).map (fun w => artanh (tanh a * tanh w)) = ν₀) {D : ℝ}
    (hD : 0 ≤ D) (hW : transportCost (fun x y => edist x y) ν₀ ν₁ ≤ ENNReal.ofReal D) :
    |sparseBetheFreeEntropy c ρ f a ν₁ - sparseBetheFreeEntropy c ρ f a ν₀| ≤
      ((c : ℝ) ^ 2 / 2 + c / 2 * (tanh a)⁻¹) * D ^ 2 := by
  have htJ : 0 < tanh a := Real.tanh_pos ha
  have hK : 0 ≤ (c : ℝ) ^ 2 / 2 + c / 2 * (tanh a)⁻¹ := by positivity
  have hε : ∀ ε : ℝ, 0 < ε → |sparseBetheFreeEntropy c ρ f a ν₁ -
      sparseBetheFreeEntropy c ρ f a ν₀| ≤
        ((c : ℝ) ^ 2 / 2 + c / 2 * (tanh a)⁻¹) * (D + ε) ^ 2 := fun ε hε => by
    obtain ⟨γ, h₁, h₂, hlt⟩ := exists_coupling_lt_of_transportCost_lt
      (t := ENNReal.ofReal (D + ε))
      (hW.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)))
    have hγ : IsProbabilityMeasure γ := ⟨by rw [← Measure.fst_univ, h₁]; exact measure_univ⟩
    have e₀ : γ.map Prod.fst = ν₀ := h₁
    have e₁ : γ.map Prod.snd = ν₁ := h₂
    have hb : ∀ᵐ y ∂γ, y.1 ∈ Icc 0 b ∧ y.2 ∈ Icc 0 b := by
      have a₀ : ∀ᵐ u ∂γ.map Prod.fst, u ∈ Icc 0 b :=
        e₀ ▸ (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hν₀
      have a₁ : ∀ᵐ u ∂γ.map Prod.snd, u ∈ Icc 0 b :=
        e₁ ▸ (mem_ae_iff_prob_eq_one measurableSet_Icc).2 hν₁
      filter_upwards [ae_of_ae_map measurable_fst.aemeasurable a₀,
        ae_of_ae_map measurable_snd.aemeasurable a₁] with y h0 h1
      exact ⟨h0, h1⟩
    have hmain := abs_sparseBetheFreeEntropy_sub_le hf hfi ha hb (e₀ ▸ hfix)
    rw [e₀, e₁] at hmain
    have hE : ∫ y, |y.2 - y.1| ∂γ ≤ D + ε := by
      have hbd : Integrable (fun y : ℝ × ℝ => |y.2 - y.1|) γ := by
        refine .of_bound (by fun_prop : Measurable fun y : ℝ × ℝ => |y.2 - y.1|
          ).aestronglyMeasurable b (hb.mono fun y hy => ?_)
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        constructor <;> linarith [hy.1.1, hy.1.2, hy.2.1, hy.2.2]
      rw [← ENNReal.ofReal_le_ofReal_iff (by linarith),
        ofReal_integral_eq_lintegral_ofReal hbd (.of_forall fun y => abs_nonneg _)]
      refine le_of_eq_of_le ?_ hlt.le
      refine lintegral_congr fun y => ?_
      rw [edist_dist, Real.dist_eq, abs_sub_comm]
    refine hmain.trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact pow_le_pow_left₀ (integral_nonneg fun y => abs_nonneg _) hE 2
  have hlim : Filter.Tendsto (fun ε : ℝ => ((c : ℝ) ^ 2 / 2 + c / 2 * (tanh a)⁻¹) * (D + ε) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (((c : ℝ) ^ 2 / 2 + c / 2 * (tanh a)⁻¹) * D ^ 2)) := by
    have : Continuous fun ε : ℝ => ((c : ℝ) ^ 2 / 2 + c / 2 * (tanh a)⁻¹) * (D + ε) ^ 2 := by
      fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε' => hε ε hε')

end SimpleGraph
