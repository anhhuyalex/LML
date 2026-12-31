/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.SignAverage
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.SimpleFuncJensen
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SublinearJensen
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import TauCeti.Statistics.Learning.Risk.Basic

/-!
# Sublinear functionals of symmetric random variables and of random signs

Let `g i`, `i : ι`, be finitely many independent integrable real variables with symmetric laws, let
`σ` be uniform signs, and let `F : (ι → ℝ) → ℝ` be sublinear, that is, subadditive and positively
homogeneous. The main example is `F u = 𝔼 ⨆ t, ∑ i, u i * a t i`, for fixed or random coefficients
`a`. This file bounds `𝔼 F(g)` by means of `F` at random signs.

## Main results

* `ProbabilityTheory.integral_pi_eq_integral_average_labelSign_mul_abs`: conditionally on the
  `|g i|`, the signs of the `g i` are uniform.
* `ConvexOn.integral_pi_le_integral_average_labelSign_mul_norm`: for convex `F`, the mean `𝔼 F(g)`
  is at most `𝔼 F((σ i max_j |g j|)ᵢ)`.
* `ProbabilityTheory.integral_pi_le_integral_norm_mul_average_labelSign`: for sublinear `F`,
  `𝔼 F(g) ≤ 𝔼 max_i |g i| * 𝔼 F(σ)`.
* `ProbabilityTheory.integral_pi_le_integral_average_labelSign_indicator`: for sublinear `F`,
  `𝔼 F(g) ≤ ∫₀^∞ 𝔼 F((σ i 1_{x ≤ |g i|})ᵢ) dx`.
* `ProbabilityTheory.integral_pi_le_integral_concaveOn`: if `𝔼 F((σ i 1_{i ∈ s})ᵢ) ≤ φ |s|` for all
  `s` with `φ` concave, then `𝔼 F(g) ≤ ∫₀^∞ φ (∑ i, ℙ(x ≤ |g i|)) dx`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.1.
-/

public section

open MeasureTheory Set TauCeti

variable {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

/-- Multiplying the coordinates by signs preserves a product of symmetric laws. -/
theorem ProbabilityTheory.measurePreserving_labelSign_mul [∀ i, (ν i).IsNegInvariant]
    (σ : ι → Bool) :
    MeasurePreserving (fun g i => labelSign (σ i) * g i) (Measure.pi ν) (Measure.pi ν) := by
  convert measurePreserving_units_zsmul_pi ν (fun i => bif σ i then 1 else -1) using 1
  funext g i
  cases σ i <;> simp [labelSign_true, labelSign_false]

section SignAverage

variable [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] {F : (ι → ℝ) → E}

/-- If `F(g)` is integrable, so is the sum of `F((σ i |g i|)ᵢ)` over all sign vectors `σ`. -/
theorem MeasureTheory.Integrable.sum_comp_labelSign_mul_abs [∀ i, (ν i).IsNegInvariant]
    (hF : Integrable F (Measure.pi ν)) :
    Integrable (fun g => ∑ σ : ι → Bool, F (fun i => labelSign (σ i) * |g i|)) (Measure.pi ν) := by
  refine (integrable_finsetSum Finset.univ fun σ _ =>
    (ProbabilityTheory.measurePreserving_labelSign_mul σ).integrable_comp_of_integrable hF).congr
      (ae_of_all _ fun g => ?_)
  exact Finset.sum_comp_labelSign_mul_eq_of_abs_eq F fun i => (abs_abs (g i)).symm

/-- **The signs of independent symmetric variables are uniform given the absolute values**: the mean
of `F(g)` is the mean of the average of `F((σ i |g i|)ᵢ)` over all sign vectors `σ`. -/
theorem ProbabilityTheory.integral_pi_eq_integral_average_labelSign_mul_abs [NormedSpace ℝ E]
    [∀ i, (ν i).IsNegInvariant] (hF : Integrable F (Measure.pi ν)) :
    ∫ g, F g ∂Measure.pi ν = ∫ g, ((2 : ℝ) ^ Fintype.card ι)⁻¹ •
      ∑ σ : ι → Bool, F (fun i => labelSign (σ i) * |g i|) ∂Measure.pi ν := by
  have heq (σ : ι → Bool) :
      ∫ g, F (fun i => labelSign (σ i) * g i) ∂Measure.pi ν = ∫ g, F g ∂Measure.pi ν := by
    have hσ := measurePreserving_labelSign_mul (ν := ν) σ
    conv_rhs => rw [← hσ.map_eq]
    exact (integral_map hσ.aemeasurable
      (hσ.map_eq.symm ▸ hF.aestronglyMeasurable)).symm
  simp only [Finset.sum_comp_labelSign_mul_eq_of_abs_eq F fun i => abs_abs (_ : ℝ)]
  have hi (σ : ι → Bool) : Integrable (fun g => F (fun i => labelSign (σ i) * g i))
      (Measure.pi ν) := (measurePreserving_labelSign_mul σ).integrable_comp_of_integrable hF
  rw [integral_smul, integral_finsetSum _ fun σ _ => hi σ]
  simp [heq, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

end SignAverage

/-- For convex `F` and independent symmetric `g i`, the mean of `F(g)` is at most the mean of `F` at
the vector of random signs times `max_i |g i|`. -/
theorem ConvexOn.integral_pi_le_integral_average_labelSign_mul_norm [DecidableEq ι]
    [∀ i, (ν i).IsNegInvariant] {F : (ι → ℝ) → ℝ} (hF : ConvexOn ℝ univ F)
    (hint : Integrable F (Measure.pi ν)) (hint' : Integrable
      (fun g : ι → ℝ => ∑ σ : ι → Bool, F (fun i => labelSign (σ i) * ‖g‖)) (Measure.pi ν)) :
    ∫ g, F g ∂Measure.pi ν ≤ ∫ g, ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ σ : ι → Bool, F (fun i => labelSign (σ i) * ‖g‖) ∂Measure.pi ν := by
  rw [ProbabilityTheory.integral_pi_eq_integral_average_labelSign_mul_abs hint]
  refine integral_mono (hint.sum_comp_labelSign_mul_abs.const_mul _) (hint'.const_mul _) fun g => ?_
  refine mul_le_mul_of_nonneg_left (hF.sum_comp_labelSign_mul_le_of_abs_le fun i => ?_)
    (by positivity)
  simpa using norm_le_pi_norm g i

namespace ProbabilityTheory

variable {F : (ι → ℝ) → ℝ}

/-- The identity is integrable for a product of integrable laws. -/
theorem integrable_id_pi (hν : ∀ i, Integrable (fun x => x) (ν i)) :
    Integrable (fun g : ι → ℝ => g) (Measure.pi ν) :=
  Integrable.of_eval fun i => integrable_comp_eval (μ := ν) (i := i) (f := fun x : ℝ => x) (hν i)

variable [DecidableEq ι]

/-- The average of a sublinear functional over all sign vectors is nonnegative. -/
theorem average_labelSign_nonneg (hsmul : ∀ c : ℝ, 0 < c → ∀ x, F (c • x) = c * F x)
    (hadd : ∀ x y, F (x + y) ≤ F x + F y) :
    0 ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, F (fun i => labelSign (σ i)) := by
  have h := (convexOn_univ_of_sublinear hsmul hadd).sum_comp_labelSign_mul_le_of_abs_le
    (a := 0) (b := 1) fun i => by simp
  have h0 : F (fun _ => 0) = 0 := map_zero_of_sublinear hsmul
  simp only [Pi.zero_apply, mul_zero, Pi.one_apply, mul_one, h0, Finset.sum_const_zero] at h
  positivity

variable [∀ i, (ν i).IsNegInvariant]

/-- **The Gaussian average is at most the expected maximum times the Rademacher average**, for any
independent symmetric `g i` and any sublinear `F`: `𝔼 F(g) ≤ 𝔼 max_i |g i| * 𝔼 F(σ)`. -/
theorem integral_pi_le_integral_norm_mul_average_labelSign
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, F (c • x) = c * F x) (hadd : ∀ x y, F (x + y) ≤ F x + F y)
    (hν : ∀ i, Integrable (fun x => x) (ν i)) :
    ∫ g, F g ∂Measure.pi ν ≤ (∫ g, ‖g‖ ∂Measure.pi ν) *
      (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, F (fun i => labelSign (σ i))) := by
  have hF := continuous_of_sublinear hsmul hadd
  have hg := integrable_id_pi hν
  have h (g : ι → ℝ) (σ : ι → Bool) :
      F (fun i => labelSign (σ i) * ‖g‖) = ‖g‖ * F (fun i => labelSign (σ i)) := by
    rcases (norm_nonneg g).eq_or_lt with h | h
    · simp only [← h, zero_mul, mul_zero]
      exact map_zero_of_sublinear hsmul
    · rw [← hsmul _ h]
      exact congrArg F (funext fun i => mul_comm _ _)
  refine ((convexOn_univ_of_sublinear hsmul hadd).integral_pi_le_integral_average_labelSign_mul_norm
    (hg.comp_of_sublinear hF hsmul) ?_).trans_eq ?_
  · simp only [h, ← Finset.mul_sum]
    exact hg.norm.mul_const _
  · simp only [h, ← Finset.mul_sum, mul_left_comm _ ‖_‖]
    exact integral_mul_const _ _

/-- The layers of a real number `a` with sign `c`: `c |a| = ∫₀^∞ c 1_{x ≤ |a|} dx`. -/
private lemma integrable_and_integral_ite_le_abs (a c : ℝ) :
    Integrable (fun x : ℝ => if x ≤ |a| then c else 0) (volume.restrict (Ioi 0)) ∧
      ∫ x in Ioi (0 : ℝ), (if x ≤ |a| then c else 0) = c * |a| := by
  have h : (fun x : ℝ => if x ≤ |a| then c else 0) = (Iic |a|).indicator fun _ => c := by
    funext x
    simp [indicator_apply]
  rw [h]
  constructor
  · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict
      measurableSet_Iic, Iic_inter_Ioi]
    exact integrableOn_const measure_Ioc_lt_top.ne
  · rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, setIntegral_const]
    simp [mul_comm]

omit [DecidableEq ι] [∀ i, (ν i).IsNegInvariant] in
/-- The layers of the coordinates are jointly integrable. -/
private lemma integrable_prod_ite_le_abs (hν : ∀ i, Integrable (fun x => x) (ν i)) (c : ι → ℝ) :
    Integrable (fun p : (ι → ℝ) × ℝ => fun i => if p.2 ≤ |p.1 i| then c i else 0)
      ((Measure.pi ν).prod (volume.restrict (Ioi 0))) := by
  refine Integrable.of_eval fun i => ?_
  have hm : Measurable fun p : (ι → ℝ) × ℝ => if p.2 ≤ |p.1 i| then c i else 0 :=
    Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
  refine (integrable_prod_iff hm.aestronglyMeasurable).2
    ⟨ae_of_all _ fun g => (integrable_and_integral_ite_le_abs (g i) (c i)).1, ?_⟩
  have h (g : ι → ℝ) : ∫ x in Ioi (0 : ℝ), ‖if x ≤ |g i| then c i else 0‖ = |c i| * |g i| := by
    rw [← (integrable_and_integral_ite_le_abs (g i) |c i|).2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    split_ifs <;> simp
  simp only [h]
  exact ((integrable_id_pi hν).eval i).abs.const_mul _

omit [∀ i, (ν i).IsNegInvariant] in
/-- The average over the signs of a sublinear functional of the layers is jointly integrable. -/
private lemma integrable_average_labelSign_ite
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, F (c • x) = c * F x) (hadd : ∀ x y, F (x + y) ≤ F x + F y)
    (hν : ∀ i, Integrable (fun x => x) (ν i)) :
    Integrable (fun p : (ι → ℝ) × ℝ => ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ σ : ι → Bool, F (fun i => if p.2 ≤ |p.1 i| then labelSign (σ i) else 0))
      ((Measure.pi ν).prod (volume.restrict (Ioi 0))) :=
  (integrable_finsetSum _ fun σ _ => (integrable_prod_ite_le_abs hν fun i =>
    labelSign (σ i)).comp_of_sublinear (continuous_of_sublinear hsmul hadd) hsmul).const_mul _

/-- **Symmetric variables and random signs, layer by layer**: for independent symmetric integrable
`g i` and a sublinear `F`, `𝔼 F(g) ≤ ∫₀^∞ 𝔼 F((σ i 1_{x ≤ |g i|})ᵢ) dx`. -/
theorem integral_pi_le_integral_average_labelSign_indicator
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, F (c • x) = c * F x) (hadd : ∀ x y, F (x + y) ≤ F x + F y)
    (hν : ∀ i, Integrable (fun x => x) (ν i)) :
    ∫ g, F g ∂Measure.pi ν ≤ ∫ x in Ioi (0 : ℝ), ∫ g, ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ σ : ι → Bool, F (fun i => if x ≤ |g i| then labelSign (σ i) else 0) ∂Measure.pi ν := by
  have hF := continuous_of_sublinear hsmul hadd
  have hFi := (integrable_id_pi hν).comp_of_sublinear hF hsmul
  have hJ := integrable_average_labelSign_ite hsmul hadd hν
  rw [integral_pi_eq_integral_average_labelSign_mul_abs hFi, ← integral_integral_swap hJ]
  refine integral_mono (hFi.sum_comp_labelSign_mul_abs.const_mul _) hJ.integral_prod_left
    fun g => ?_
  have hi (σ : ι → Bool) : Integrable (fun x : ℝ => fun i =>
      if x ≤ |g i| then labelSign (σ i) else 0) (volume.restrict (Ioi 0)) :=
    Integrable.of_eval fun i => (integrable_and_integral_ite_le_abs (g i) (labelSign (σ i))).1
  simp only [smul_eq_mul]
  rw [integral_const_mul, integral_finsetSum _ fun σ _ => (hi σ).comp_of_sublinear hF hsmul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
  refine le_of_eq_of_le (congrArg F (funext fun i => ?_))
    (map_integral_le_integral_of_sublinear hF hsmul hadd (hi σ))
  rw [eval_integral fun i => (hi σ).eval i]
  exact (integrable_and_integral_ite_le_abs (g i) (labelSign (σ i))).2.symm

/-- **From random signs to symmetric variables with the same rate.** Let `F` be sublinear and let
`φ` be concave on `[0, ∞)` with `𝔼 F((σ i 1_{i ∈ s})ᵢ) ≤ φ |s|` for every set `s` of indices. Then
`𝔼 F(g) ≤ ∫₀^∞ φ (∑ i, ℙ(x ≤ |g i|)) dx` for independent symmetric integrable `g i`. -/
theorem integral_pi_le_integral_concaveOn
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, F (c • x) = c * F x) (hadd : ∀ x y, F (x + y) ≤ F x + F y)
    (hν : ∀ i, Integrable (fun x => x) (ν i)) {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Ici 0) φ)
    (hFφ : ∀ s : Finset ι, ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ σ : ι → Bool, F (fun i => if i ∈ s then labelSign (σ i) else 0) ≤ φ s.card)
    (hint : IntegrableOn (fun x => φ (∑ i, (ν i).real {y | x ≤ |y|})) (Ioi 0)) :
    ∫ g, F g ∂Measure.pi ν ≤ ∫ x in Ioi (0 : ℝ), φ (∑ i, (ν i).real {y | x ≤ |y|}) := by
  have hJ := integrable_average_labelSign_ite hsmul hadd hν
  refine (integral_pi_le_integral_average_labelSign_indicator hsmul hadd hν).trans
    (integral_mono_ae hJ.integral_prod_right hint ?_)
  filter_upwards [hJ.swap.prod_right_ae] with x hx
  have hm (i : ι) : MeasurableSet {g : ι → ℝ | x ≤ |g i|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hN (g : ι → ℝ) : ∑ i, {g : ι → ℝ | x ≤ |g i|}.indicator (fun _ => (1 : ℝ)) g =
      (Finset.univ.filter fun i => x ≤ |g i|).card := by
    simp [indicator_apply]
  let N : SimpleFunc (ι → ℝ) ℝ :=
    { toFun := fun g => ∑ i, {g : ι → ℝ | x ≤ |g i|}.indicator (fun _ => (1 : ℝ)) g
      measurableSet_fiber' := fun y => (Finset.measurable_sum _ fun i _ =>
        measurable_const.indicator (hm i)) (measurableSet_singleton y)
      finite_range' := (finite_range fun s : Finset ι => (s.card : ℝ)).subset
        (range_subset_iff.2 fun g => ⟨_, (hN g).symm⟩) }
  have hNint : ∫ g, N g ∂Measure.pi ν = ∑ i, (ν i).real {y | x ≤ |y|} := by
    refine (integral_finsetSum _ fun i _ => (integrable_const _).indicator (hm i)).trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [integral_indicator_const _ (hm i), smul_eq_mul, mul_one]
    exact (measurePreserving_eval ν i).measureReal_preimage
      (measurableSet_le measurable_const continuous_abs.measurable).nullMeasurableSet
  rw [← hNint]
  refine le_trans (integral_mono hx (SimpleFunc.integrable_of_isFiniteMeasure (N.map φ))
    fun g => ?_) (hφ.integral_simpleFunc_le_map N fun g => ?_)
  · have h := hFφ (Finset.univ.filter fun i => x ≤ |g i|)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hN] at h
    exact h
  · exact (Nat.cast_nonneg _).trans_eq (hN g).symm

end ProbabilityTheory
