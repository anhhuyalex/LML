/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
import LeanMachineLearning.ForMathlib.Probability.LargeDeviationsRandomMeasure
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyAlmostSure
public import Mathlib.Probability.HasLawExists
public import TauCeti.Analysis.Normed.Group.Real
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
public import TauCeti.Probability.LargeDeviations.Varadhan
public import TauCeti.Probability.Moments.SubGaussian.LinearForms
public import TauCeti.Probability.Moments.SubGaussian.Vector
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.LargeDeviations.Weak
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.GartnerEllisTestFunctions
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreeEnergyLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PressureDifferentiability
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Large deviations of the empirical distribution of the pattern fields

Let `x b`, `b < M`, be patterns in `ℝ^N`, let `σ` be uniform on `{-1, 1}^N`, and let `L` be the
empirical distribution of the `M` fields `N ^ (-1/2) ∑ i, x b i * σ i`. For almost every sequence of
random patterns with `M / N → α > 0`, the law of `L` satisfies the large deviation principle in the
weak topology with the speed `M` and the good rate function
`I(ν) = sup_g (∫ g dν - 𝒫(g) / α)`, over the bounded continuous functions `g`, where `𝒫(g)` is the
limit of the free energy per spin (`SpinGlasses.perceptronParisiValue`). The exceptional event does
not depend on anything but the patterns. At the speed `N` the rate function is `α I`.

The exponential moments of `M ∫ g dL` are the partition functions of the perceptron, so the theorem
is a Gärtner–Ellis theorem for the space of the bounded continuous functions
(`ProbabilityTheory.hasLDP_probabilityMeasure`). It uses three facts: the free energy per spin
converges for all `g` on one event, `𝒫` is differentiable, and the free energy for the function
`|·|` is of order `M`, which gives exponential tightness.

The patterns may have any laws with independent rows for which the mean free energy has the limit
`𝒫(g)` and the fields have a uniform exponential moment. Independent sub-Gaussian entries of
variance `1` satisfy this, in particular Gaussian entries and random signs.

The empirical distribution of no points is not a probability measure, so the numbers `M N` are
assumed to be nonzero. For `M / N → α > 0` this excludes only finitely many `N`.

## Main definitions

* `SpinGlasses.patternFieldEmpiricalLaw`: the law of the empirical distribution of the fields.
* `SpinGlasses.patternFieldRate`: the rate function.

## Main results

* `SpinGlasses.hasLDP_patternFieldEmpiricalLaw`: the principle for a fixed sequence of patterns.
* `SpinGlasses.hasLDP_map_integral_patternFieldEmpiricalLaw`: the principle for the means of
  finitely many bounded continuous functions.
* `SpinGlasses.ae_hasLDP_patternFieldEmpiricalLaw`: the principle for almost every sequence of
  random patterns; with `_of_hasSubgaussianMGF`, `_gaussian` and `_rademacher` for the entries.
* `SpinGlasses.isGoodRateFunction_patternFieldRate`: the rate function is good.
* `SpinGlasses.coe_perceptronParisiValue_div_eq_iSup`: `𝒫(g) / α = sup_ν (∫ g dν - I(ν))`.

## References

* Fu and Sohn, *Parisi formula for Ising and Spherical Perceptrons*, 2026, Theorem 1.5.
  The supremum there is over the bounded Lipschitz functions. The proof here does not use their
  bound of the operator norm of the matrix of the patterns.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction Set
open TauCeti.Probability
open scoped NNReal ENNReal

namespace SpinGlasses

variable {M N : ℕ} {α : ℝ}

/-- **The law of the empirical distribution of the fields** `patternField[N, σ, x b]`, `b < M`, for
fixed patterns `x` and a uniform spin configuration `σ` in `{-1, 1}^N`. -/
noncomputable def patternFieldEmpiricalLaw [NeZero M] (x : Fin M → Fin N → ℝ) :
    Measure (ProbabilityMeasure ℝ) :=
  (uniformOn (univ : Set (Fin N → ℤˣ))).map fun σ =>
    empiricalMeasureOfFintype fun b => patternField[N, σ, x b]

theorem patternFieldEmpiricalLaw_def [NeZero M] (x : Fin M → Fin N → ℝ) :
    patternFieldEmpiricalLaw x = (uniformOn (univ : Set (Fin N → ℤˣ))).map fun σ =>
      empiricalMeasureOfFintype fun b => patternField[N, σ, x b] := rfl

instance isProbabilityMeasure_patternFieldEmpiricalLaw [NeZero M] (x : Fin M → Fin N → ℝ) :
    IsProbabilityMeasure (patternFieldEmpiricalLaw x) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance

/-- **The rate function of the fields:** `ν ↦ sup_g (∫ g dν - 𝒫(g) / α)`, over the bounded
continuous functions `g`, where `𝒫(g)` is the limit of the free energy per spin for the activation
function `g` and `α` is the number of patterns per spin. -/
noncomputable def patternFieldRate (α : ℝ) (ν : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ⨆ g : ℝ →ᵇ ℝ, ENNReal.ofReal (∫ y, g y ∂(ν : Measure ℝ) - perceptronParisiValue g α / α)

theorem patternFieldRate_def (α : ℝ) (ν : ProbabilityMeasure ℝ) : patternFieldRate α ν =
    ⨆ g : ℝ →ᵇ ℝ, ENNReal.ofReal (∫ y, g y ∂(ν : Measure ℝ) - perceptronParisiValue g α / α) := rfl

/-- The exponential moment of `M ∫ g dν` under the law of the empirical distribution is the
exponential of the free energy with the activation function `g`. -/
theorem lintegral_exp_patternFieldEmpiricalLaw [NeZero M] (x : Fin M → Fin N → ℝ) (g : ℝ →ᵇ ℝ) :
    ∫⁻ ν, ENNReal.ofReal (Real.exp ((∫ y, g y ∂(ν : Measure ℝ)) / ((M : ℝ≥0)⁻¹ : ℝ≥0)))
      ∂patternFieldEmpiricalLaw x = ENNReal.ofReal (Real.exp (perceptronFreeEnergy g x)) := by
  have hcont : Continuous fun ν : ProbabilityMeasure ℝ => ∫ y, g y ∂(ν : Measure ℝ) :=
    (continuous_apply g).comp ProbabilityMeasure.isInducing_integral.continuous
  have hM : (M : ℝ) ≠ 0 := NeZero.ne _
  have hmeas := (Real.measurable_exp.comp
    (hcont.measurable.div_const (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ))).ennreal_ofReal
  simp only [Function.comp_apply] at hmeas
  rw [patternFieldEmpiricalLaw_def, lintegral_map hmeas
    (measurable_of_finite _), perceptronFreeEnergy_eq_log_integral_uniformOn]
  rw [Real.exp_log (integral_exp_pos .of_finite),
    ofReal_integral_eq_lintegral_ofReal .of_finite (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  refine lintegral_congr fun σ => ?_
  rw [integral_empiricalMeasureOfFintype_of_measurableSingletonClass]
  congr 2
  simp only [Fintype.card_fin, smul_eq_mul, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
  field_simp

/-- **The first moment of the empirical distribution of the fields** is at least `r` with
probability at most `exp (F - M r)`, where `F` is the free energy for the function `|·|`. -/
theorem patternFieldEmpiricalLaw_lt_lintegral_le [NeZero M] (x : Fin M → Fin N → ℝ) (r : ℝ≥0) :
    patternFieldEmpiricalLaw x {ν | r < ∫⁻ y, ‖y‖ₑ ∂(ν : Measure ℝ)} ≤
      ENNReal.ofReal (Real.exp (perceptronFreeEnergy (fun y => |y|) x - M * r)) := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hs : MeasurableSet {ν : ProbabilityMeasure ℝ | r < ∫⁻ y, ‖y‖ₑ ∂(ν : Measure ℝ)} :=
    measurableSet_lt measurable_const
      ((Measure.measurable_lintegral measurable_eNorm).comp measurable_subtypeVal)
  rw [patternFieldEmpiricalLaw_def, Measure.map_apply (measurable_of_finite _) hs,
    ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (le_trans (measureReal_mono fun σ hσ => ?_)
    ((measure_ge_le_exp_mul_mgf (X := fun σ : Fin N → ℤˣ => ∑ b, |patternField[N, σ, x b]|)
      (M * r) zero_le_one .of_finite).trans_eq ?_))
  · have h : (r : ℝ≥0∞) < ENNReal.ofReal ((M : ℝ)⁻¹ * ∑ b, |patternField[N, σ, x b]|) := by
      refine (mem_ofPred.1 (mem_preimage.1 hσ)).trans_eq ?_
      rw [lintegral_empiricalMeasureOfFintype measurable_eNorm, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos hM, ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      simp only [ENNReal.ofReal_natCast, Fintype.card_fin, Real.eNorm_eq_ofReal_abs]
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg,
      lt_inv_mul_iff₀ hM] at h
    exact h.le
  · rw [perceptronFreeEnergy_eq_log_integral_uniformOn, Real.exp_sub,
      Real.exp_log (integral_exp_pos .of_finite)]
    simp only [mgf, neg_one_mul, Real.exp_neg, one_mul]
    ring

/-- **Exponential tightness:** if the free energy for the function `|·|` is at most `c M`, then the
laws of the empirical distribution of the fields are exponentially tight with the speed `M`. -/
theorem isExponentiallyTight_patternFieldEmpiricalLaw {M : ℕ → ℕ} [∀ N, NeZero (M N)]
    {x : ∀ N, Fin (M N) → Fin N → ℝ} {c : ℝ}
    (hc : ∀ᶠ N in atTop, perceptronFreeEnergy (fun y => |y|) (x N) ≤ c * M N) :
    IsExponentiallyTight atTop (fun N => (M N : ℝ≥0)⁻¹)
      fun N => patternFieldEmpiricalLaw (x N) := by
  have hMpos (N : ℕ) : (0 : ℝ) < M N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  refine isExponentiallyTight_of_lintegral measurable_eNorm (fun r => ⟨Metric.closedBall 0 r,
    isCompact_closedBall _ _, fun y hy => ?_⟩) fun L => ⟨(L + c).toNNReal, ?_⟩
  · simpa [eNorm_le_coe, ← NNReal.coe_le_coe] using hy
  refine limsup_le_of_le (by isBoundedDefault) (hc.mono fun N hN => ?_)
  refine (mul_le_mul_of_nonneg_left (ENNReal.log_le_log_iff.2
    (patternFieldEmpiricalLaw_lt_lintegral_le (x N) _)) (EReal.coe_nonneg.2 NNReal.zero_le_coe)
    ).trans ?_
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul, ← EReal.coe_neg]
  rw [EReal.coe_le_coe_iff, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (hMpos N)]
  nlinarith [hMpos N, Real.le_coe_toNNReal (L + c)]

/-- If `M N / N` has a positive limit, then the inverse speed `1 / M N` tends to `0`. -/
private theorem tendsto_inv_of_tendsto_div_natCast {M : ℕ → ℕ} (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N => (M N : ℝ≥0)⁻¹) atTop (𝓝 0) := by
  have hMtop : Tendsto (fun N => (M N : ℝ)) atTop atTop := by
    refine (hM.pos_mul_atTop hα tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN using by field_simp
  exact tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_iff.2 (tendsto_natCast_atTop_iff.1 hMtop))

/-- The scaled logarithmic moment of `∫ g dν` under the law of the empirical distribution of the
fields converges to `𝒫(g) / α`, if the free energy per spin converges to `𝒫(g)`. -/
theorem tendsto_log_lintegral_exp_patternFieldEmpiricalLaw {M : ℕ → ℕ} [∀ N, NeZero (M N)]
    {x : ∀ N, Fin (M N) → Fin N → ℝ} (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {g : ℝ →ᵇ ℝ}
    (hlim : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * perceptronFreeEnergy g (x N)) atTop
      (𝓝 (perceptronParisiValue g α))) :
    Tendsto (fun N => (((M N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
      ENNReal.log (∫⁻ ν, ENNReal.ofReal (Real.exp ((∫ y, g y ∂(ν : Measure ℝ)) /
        ((M N : ℝ≥0)⁻¹ : ℝ≥0))) ∂patternFieldEmpiricalLaw (x N))) atTop
          (𝓝 ((perceptronParisiValue g α / α : ℝ) : EReal)) := by
  simp only [lintegral_exp_patternFieldEmpiricalLaw, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
    Real.log_exp, ← EReal.coe_mul]
  refine EReal.tendsto_coe.2 ((hlim.div hM hα.ne').congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with N hN
  have : (M N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  simp only [NNReal.coe_inv, NNReal.coe_natCast, Pi.div_apply]
  field_simp

/-- The variational value of the zero function is at most `0`. -/
private theorem perceptronParisiValue_zero_div_le {M : ℕ → ℕ} {x : ∀ N, Fin (M N) → Fin N → ℝ}
    (hlim : ∀ g : ℝ →ᵇ ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * perceptronFreeEnergy g (x N)) atTop
      (𝓝 (perceptronParisiValue g α))) :
    perceptronParisiValue (0 : ℝ →ᵇ ℝ) α / α ≤ 0 := by
  have h : (fun N : ℕ => (N : ℝ)⁻¹ * perceptronFreeEnergy (0 : ℝ →ᵇ ℝ) (x N)) = fun _ => 0 := by
    simp [perceptronFreeEnergy_eq_log_integral_uniformOn]
  rw [tendsto_nhds_unique (hlim 0) (h ▸ tendsto_const_nhds), zero_div]

private theorem differentiableAt_perceptronParisiValue_div (hα : 0 ≤ α) (g h : ℝ →ᵇ ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => perceptronParisiValue (g + t • h : ℝ →ᵇ ℝ) α / α) 0 :=
  ((lipschitzSmoothWith_perceptronParisiValue_boundedContinuousFunction hα).1.differentiable.comp
    ((differentiable_const g).add (differentiable_id.smul_const h)) 0).div_const α

/-- **Large deviations of the fields for a sequence of patterns.** Let `M N / N → α > 0`, let the
free energy per spin converge to the variational value for every bounded continuous activation
function, and let the free energy for the function `|·|` be at most `c M`. Then the empirical
distribution of the fields satisfies the large deviation principle in the weak topology, with the
speed `M` and the rate function `patternFieldRate α`. -/
theorem hasLDP_patternFieldEmpiricalLaw {M : ℕ → ℕ} [∀ N, NeZero (M N)]
    {x : ∀ N, Fin (M N) → Fin N → ℝ} (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hlim : ∀ g : ℝ →ᵇ ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * perceptronFreeEnergy g (x N)) atTop
      (𝓝 (perceptronParisiValue g α))) {c : ℝ}
    (hc : ∀ᶠ N in atTop, perceptronFreeEnergy (fun y => |y|) (x N) ≤ c * M N) :
    HasLDP atTop (fun N => (M N : ℝ≥0)⁻¹) (fun N => patternFieldEmpiricalLaw (x N))
      (patternFieldRate α) :=
  hasLDP_probabilityMeasure (isExponentiallyTight_patternFieldEmpiricalLaw hc)
    (tendsto_inv_of_tendsto_div_natCast hα hM) (perceptronParisiValue_zero_div_le hlim)
    (fun g => tendsto_log_lintegral_exp_patternFieldEmpiricalLaw hα hM (hlim g))
    (differentiableAt_perceptronParisiValue_div hα.le)

/-- **Large deviations of the means of finitely many functions of the fields.** Under the hypotheses
of `SpinGlasses.hasLDP_patternFieldEmpiricalLaw`, the vector of the means `M⁻¹ ∑ b, g j (field b)`
satisfies the principle in `ℝ^J` with the speed `M` and the rate function
`z ↦ sup_t (∑ j, t j * z j - 𝒫(∑ j, t j • g j) / α)`. -/
theorem hasLDP_map_integral_patternFieldEmpiricalLaw {M : ℕ → ℕ} [∀ N, NeZero (M N)]
    {x : ∀ N, Fin (M N) → Fin N → ℝ} (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hlim : ∀ g : ℝ →ᵇ ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * perceptronFreeEnergy g (x N)) atTop
      (𝓝 (perceptronParisiValue g α))) {c : ℝ}
    (hc : ∀ᶠ N in atTop, perceptronFreeEnergy (fun y => |y|) (x N) ≤ c * M N)
    {J : Type*} [Fintype J] (g : J → ℝ →ᵇ ℝ) :
    HasLDP atTop (fun N => (M N : ℝ≥0)⁻¹)
      (fun N => (patternFieldEmpiricalLaw (x N)).map fun (ν : ProbabilityMeasure ℝ) j =>
        ∫ y, g j y ∂(ν : Measure ℝ))
      fun z => ⨆ t : J → ℝ, ENNReal.ofReal
        (∑ j, t j * z j - perceptronParisiValue (∑ j, t j • g j : ℝ →ᵇ ℝ) α / α) :=
  hasLDP_map_iSup_ofReal_sub (φ := ProbabilityMeasure.integralLinearMap)
    (Λ := fun g : ℝ →ᵇ ℝ => perceptronParisiValue g α / α)
    (isExponentiallyTight_patternFieldEmpiricalLaw hc) (tendsto_inv_of_tendsto_div_natCast hα hM)
    (fun g => (continuous_apply g).comp ProbabilityMeasure.isInducing_integral.continuous)
    (perceptronParisiValue_zero_div_le hlim)
    (fun g => tendsto_log_lintegral_exp_patternFieldEmpiricalLaw hα hM (hlim g))
    (differentiableAt_perceptronParisiValue_div hα.le) g

/-! ### Random patterns -/

section RandomPatterns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : ℕ → ℕ} [∀ N, NeZero (M N)]
  {X : ∀ N, Ω → Fin (M N) → Fin N → ℝ}

/-- **Large deviations of the fields for almost every sequence of random patterns.** For every `N`
the `M N` patterns are independent with laws `ν N a` on `ℝ^N`; the patterns for different `N` may
have any joint law. If the mean free energy per spin converges to the variational value for every
bounded continuous activation function, and if `𝔼 exp |field|` is at most `exp c` for one pattern,
uniformly in `N` and `σ`, then the principle holds on one event of probability one. -/
theorem ae_hasLDP_patternFieldEmpiricalLaw {ν : ∀ N, Fin (M N) → Measure (Fin N → ℝ)}
    [∀ N a, IsProbabilityMeasure (ν N a)] (hX : ∀ N, HasLaw (X N) (Measure.pi (ν N)) P)
    (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hlim : ∀ g : ℝ →ᵇ ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy g x
      ∂(Measure.pi (ν N))) atTop (𝓝 (perceptronParisiValue g α))) {c : ℝ}
    (hc : ∀ᶠ N in atTop, ∀ a (σ : Fin N → ℤˣ),
      ∫⁻ y, ENNReal.ofReal (Real.exp |patternField[N, σ, y]|) ∂ν N a ≤
        ENNReal.ofReal (Real.exp c)) :
    ∀ᵐ ω ∂P, HasLDP atTop (fun N => (M N : ℝ≥0)⁻¹) (fun N => patternFieldEmpiricalLaw (X N ω))
      (patternFieldRate α) := by
  filter_upwards [ae_forall_tendsto_perceptronFreeEnergy hX hM hlim,
    ae_eventually_perceptronFreeEnergy_le (f := fun y => |y|) hX (by fun_prop) hα hM hc]
    with ω h1 h2
  exact hasLDP_patternFieldEmpiricalLaw hα hM h1 h2

/-- For independent sub-Gaussian entries with the parameter `v`, the exponential moment of the
absolute value of a field is at most `2 exp (v / 2)`. -/
theorem lintegral_exp_abs_patternField_le {μ : Fin N → Measure ℝ}
    [∀ i, IsProbabilityMeasure (μ i)] {v : ℝ≥0} (hμ : ∀ i, HasSubgaussianMGF id v (μ i))
    (hN : N ≠ 0) (σ : Fin N → ℤˣ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp |patternField[N, σ, y]|) ∂(Measure.pi μ) ≤
      ENNReal.ofReal (Real.exp (Real.log 2 + v / 2)) := by
  have hind : iIndepFun (fun (i : Fin N) (y : Fin N → ℝ) => y i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ : Fin N => (id : ℝ → ℝ)) fun _ => aemeasurable_id
  have hsub := hind.hasSubgaussianMGF_dotProduct (K := fun _ => v) (fun i =>
    HasSubgaussianMGF.of_map (Y := fun y : Fin N → ℝ => y i) (X := id)
      (measurable_pi_apply i).aemeasurable
      (by simpa only [(measurePreserving_eval μ i).map_eq] using hμ i))
    fun i => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)
  have hσ (i : Fin N) : ‖(√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)‖₊ ^ 2 * v = (N : ℝ≥0)⁻¹ * v := by
    refine congrArg (· * v) (NNReal.eq ?_)
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
  simp only [hσ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsub
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hN)] at hsub
  have h := (hsub.congr (Y := fun y => patternField[N, σ, y])
    (ae_of_all _ fun y => dotProduct_comm _ _)).integral_exp_abs_mul_le 1
  simp only [one_mul, one_pow, mul_one] at h
  rw [← ofReal_integral_eq_lintegral_ofReal h.1 (ae_of_all _ fun _ => (Real.exp_pos _).le),
    Real.exp_add, Real.exp_log two_pos]
  exact ENNReal.ofReal_le_ofReal h.2

/-- **Large deviations of the fields for patterns with independent sub-Gaussian entries** of
variance `1`. The entry `i` of the pattern `a` has the law `μ N a i`, and all laws have the same
sub-Gaussian parameter `v`. This contains Gaussian entries and random signs. -/
theorem ae_hasLDP_patternFieldEmpiricalLaw_of_hasSubgaussianMGF {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ}
    [∀ N a i, IsProbabilityMeasure (μ N a i)] {v : ℝ≥0}
    (hμ : ∀ N a i, HasSubgaussianMGF id v (μ N a i))
    (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hX : ∀ N, HasLaw (X N) (Measure.pi fun a : Fin (M N) => Measure.pi (μ N a)) P) (hα : 0 < α)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    ∀ᵐ ω ∂P, HasLDP atTop (fun N => (M N : ℝ≥0)⁻¹) (fun N => patternFieldEmpiricalLaw (X N ω))
      (patternFieldRate α) :=
  ae_hasLDP_patternFieldEmpiricalLaw hX hα hM (fun g =>
    tendsto_integral_perceptronFreeEnergy_of_moments
      (fun N a i => ((hμ N a i).integral_pow_abs_le 3 1).1)
      (fun N a i => by simpa using ((hμ N a i).integral_pow_abs_le 3 1).2)
      (fun N a i => (hμ N a i).integral_eq_zero) h2
      g.continuous.measurable g.norm_coe_le_norm (ae_of_all _ fun _ => g.continuous.continuousAt)
      hα.le hM)
    ((eventually_ne_atTop 0).mono fun N hN a => lintegral_exp_abs_patternField_le (hμ N a) hN)

/-- **Large deviations of the fields for Gaussian patterns** (Fu and Sohn, Theorem 1.5, for the
Ising prior). For almost every sequence of patterns, the empirical distribution of the `M` fields of
a uniform spin configuration satisfies the large deviation principle in the weak topology with the
speed `M` and the rate function `ν ↦ sup_g (∫ g dν - 𝒫(g) / α)`. -/
theorem ae_hasLDP_patternFieldEmpiricalLaw_gaussian
    (hX : ∀ N : ℕ, HasLaw (X N) patternLaw[M N, N] P)
    (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    ∀ᵐ ω ∂P, HasLDP atTop (fun N => (M N : ℝ≥0)⁻¹) (fun N => patternFieldEmpiricalLaw (X N ω))
      (patternFieldRate α) :=
  ae_hasLDP_patternFieldEmpiricalLaw_of_hasSubgaussianMGF (μ := fun _ _ _ => gaussianReal 0 1)
    (fun _ _ _ => hasSubgaussianMGF_id_gaussianReal 1)
    (fun _ _ _ => integral_sq_gaussianReal_zero_one) hX hα hM

/-- **Large deviations of the fields for patterns with random signs,** with the same rate function
as for Gaussian patterns. -/
theorem ae_hasLDP_patternFieldEmpiricalLaw_rademacher
    (hX : ∀ N, HasLaw (X N) (Measure.pi fun _ => Measure.pi fun _ => rademacherMeasure) P)
    (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    ∀ᵐ ω ∂P, HasLDP atTop (fun N => (M N : ℝ≥0)⁻¹) (fun N => patternFieldEmpiricalLaw (X N ω))
      (patternFieldRate α) := by
  refine ae_hasLDP_patternFieldEmpiricalLaw_of_hasSubgaussianMGF
    (μ := fun _ _ _ => rademacherMeasure)
    (fun _ _ _ => hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -1) (b := 1)
      aemeasurable_id ?_ ?_)
    (fun _ _ _ => by simp [integral_pow_rademacherMeasure]) hX hα hM
  · filter_upwards [ae_eq_one_or_eq_neg_one_rademacherMeasure] with x hx
    rcases hx with rfl | rfl <;> simp
  · exact integral_id_rademacherMeasure

end RandomPatterns

/-! ### The rate function -/

/-- For every `α > 0` there is a sequence of patterns, with `M N / N → α`, for which the free energy
per spin converges to the variational value for every bounded continuous activation function and the
free energy for the function `|·|` is at most of order `M`. -/
private theorem exists_patterns_forall_tendsto_perceptronFreeEnergy (hα : 0 < α) :
    ∃ M : ℕ → ℕ, (∀ N, NeZero (M N)) ∧ Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) ∧
      ∃ x : ∀ N, Fin (M N) → Fin N → ℝ, ∃ c : ℝ,
        (∀ g : ℝ →ᵇ ℝ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * perceptronFreeEnergy g (x N)) atTop
          (𝓝 (perceptronParisiValue g α))) ∧
        ∀ᶠ N in atTop, perceptronFreeEnergy (fun y => |y|) (x N) ≤ c * M N := by
  have hM : Tendsto (fun N : ℕ => ((⌈α * N⌉₊ + 1 : ℕ) : ℝ) / N) atTop (𝓝 α) := by
    refine (tendsto_natCeil_mul_natCast_div hα.le).div_of_abs_sub_le tendsto_natCast_atTop_atTop
      (R := 1) fun N => ?_
    simp
  obtain ⟨Ω, _, P, X, -, hX, -, hP⟩ := exists_hasLaw_indepFun
    (fun N : ℕ => Fin (⌈α * N⌉₊ + 1) → Fin N → ℝ) fun N => patternLaw[⌈α * N⌉₊ + 1, N]
  have hmean (g : ℝ →ᵇ ℝ) := tendsto_integral_perceptronFreeEnergy g.continuous.measurable
    (isBigO_one_add_abs_of_forall_abs_le g.norm_coe_le_norm) hα.le hM
  obtain ⟨ω, h1, h2⟩ := ((ae_forall_tendsto_perceptronFreeEnergy hX hM hmean).and
    (ae_eventually_perceptronFreeEnergy_le (f := fun y => |y|) hX (by fun_prop) hα hM
      ((eventually_ne_atTop 0).mono fun N hN _ =>
        lintegral_exp_abs_patternField_le
          (fun _ => hasSubgaussianMGF_id_gaussianReal 1) hN))).exists
  exact ⟨fun N => ⌈α * N⌉₊ + 1, fun N => inferInstance, hM, fun N => X N ω, _, h1, h2⟩

/-- **The rate function of the fields is good:** it is lower semicontinuous in the weak topology and
its sublevel sets are compact. -/
theorem isGoodRateFunction_patternFieldRate (hα : 0 < α) :
    IsGoodRateFunction (patternFieldRate α) := by
  obtain ⟨M, _, hM, x, c, hlim, hc⟩ := exists_patterns_forall_tendsto_perceptronFreeEnergy hα
  have h := hasLDP_patternFieldEmpiricalLaw hα hM hlim hc
  exact (isExponentiallyTight_patternFieldEmpiricalLaw hc).isGoodRateFunction
    h.lowerSemicontinuous h.lower_bound

/-- **Duality:** the variational value of a bounded continuous activation function `g` is recovered
from the rate function by `𝒫(g) / α = sup_ν (∫ g dν - I(ν))`. This is Varadhan's lemma. -/
theorem coe_perceptronParisiValue_div_eq_iSup (hα : 0 < α) (g : ℝ →ᵇ ℝ) :
    ((perceptronParisiValue g α / α : ℝ) : EReal) = ⨆ ν : ProbabilityMeasure ℝ,
      (((∫ y, g y ∂(ν : Measure ℝ) : ℝ) : EReal) - patternFieldRate α ν) := by
  obtain ⟨M, _, hM, x, c, hlim, hc⟩ := exists_patterns_forall_tendsto_perceptronFreeEnergy hα
  let Ψ : ProbabilityMeasure ℝ →ᵇ ℝ := .ofNormedAddCommGroup
    (fun ν => ∫ y, g y ∂(ν : Measure ℝ))
    ((continuous_apply g).comp ProbabilityMeasure.isInducing_integral.continuous) ‖g‖
    fun ν => g.norm_integral_le_norm _
  exact tendsto_nhds_unique (tendsto_log_lintegral_exp_patternFieldEmpiricalLaw hα hM (hlim g))
    (((hasLDP_patternFieldEmpiricalLaw hα hM hlim hc).laplacePrinciple
      (tendsto_inv_of_tendsto_div_natCast hα hM)).tendsto Ψ)

end SpinGlasses
