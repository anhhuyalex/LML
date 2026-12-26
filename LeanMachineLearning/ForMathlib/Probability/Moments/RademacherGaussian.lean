/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.Legendre
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
public import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Random signs are dominated by symmetric random variables

Let `g i`, `i : ι`, be finitely many independent integrable real variables with symmetric laws, and
`σ` uniform signs. For every convex `F : (ι → ℝ) → ℝ`,

`𝔼 F((σ i 𝔼|g i|)ᵢ) ≤ 𝔼 F((g i)ᵢ)`.

For standard Gaussians `𝔼|g i| = √(2 / π)`, which compares Rademacher and Gaussian averages.

## Main results

* `ConvexOn.inv_two_pow_mul_sum_comp_labelSign_le_integral_pi`
* `ProbabilityTheory.inv_two_pow_mul_sum_iSup_le_sqrt_mul_integral_iSup_gaussian`: the Rademacher
  average of a bounded countable class of vectors is at most `√(π / 2)` times its Gaussian average.
* `ProbabilityTheory.integral_iSup_sum_sub_integral_le_sqrt_mul_integral_iSup_gaussian`: Gaussian
  symmetrization of an empirical process, with the factor `√(2 π)`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 7.4.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces* (1991), Lemma 4.5.
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti

variable {ι : Type*} [Fintype ι]

/-- Multiplying the coordinates by signs preserves a product of symmetric laws. -/
private lemma measurePreserving_labelSign_mul (ν : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, (ν i).IsNegInvariant] (σ : ι → Bool) :
    MeasurePreserving (fun g i => labelSign (σ i) * g i) (Measure.pi ν) (Measure.pi ν) := by
  convert measurePreserving_units_zsmul_pi ν (fun i => bif σ i then 1 else -1) using 1
  funext g i
  cases σ i <;> simp [labelSign_true, labelSign_false]

/-- Summed over all signs, `F` of the signed absolute values is `F` of the signed values. -/
private lemma sum_comp_labelSign_mul_abs [DecidableEq ι] (F : (ι → ℝ) → ℝ) (g : ι → ℝ) :
    ∑ σ : ι → Bool, F (fun i => labelSign (σ i) * |g i|) =
      ∑ σ : ι → Bool, F (fun i => labelSign (σ i) * g i) := by
  set e : (ι → Bool) ≃ (ι → Bool) := Equiv.piCongrRight fun i =>
    if 0 ≤ g i then Equiv.refl Bool else Function.Involutive.toPerm _ Bool.involutive_not with he
  refine Fintype.sum_equiv e _ _ fun σ => congrArg F (funext fun i => ?_)
  by_cases h : 0 ≤ g i
  · simp [he, h, abs_of_nonneg h]
  · cases hσ : σ i <;>
      simp [he, h, hσ, labelSign_true, labelSign_false, abs_of_neg (not_le.1 h)]

/-- **Random signs are dominated by symmetric variables**: for independent integrable real
variables `g i` with symmetric laws `ν i` and convex `F`, the mean of `F` at the signed mean
absolute values `σ i 𝔼|g i|` over uniform signs `σ` is at most `𝔼 F(g)`. -/
theorem ConvexOn.inv_two_pow_mul_sum_comp_labelSign_le_integral_pi [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : ConvexOn ℝ univ F) (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, (ν i).IsNegInvariant]
    (hν : ∀ i, Integrable (fun x => x) (ν i)) (hint : Integrable F (Measure.pi ν)) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ σ : ι → Bool, F (fun i => labelSign (σ i) * ∫ x, |x| ∂ν i) ≤
      ∫ g, F g ∂Measure.pi ν := by
  have hFc : Continuous F := continuousOn_univ.1 (hF.continuousOn isOpen_univ)
  have hmp (σ : ι → Bool) := measurePreserving_labelSign_mul ν σ
  have hint' (σ : ι → Bool) :
      Integrable (fun g => F (fun i => labelSign (σ i) * g i)) (Measure.pi ν) :=
    (hmp σ).integrable_comp_of_integrable hint
  have heq (σ : ι → Bool) :
      ∫ g, F (fun i => labelSign (σ i) * g i) ∂Measure.pi ν = ∫ g, F g ∂Measure.pi ν := by
    conv_rhs => rw [← (hmp σ).map_eq]
    exact (integral_map (hmp σ).aemeasurable hFc.aestronglyMeasurable).symm
  have habs (σ : ι → Bool) :
      Integrable (fun g => F (fun i => labelSign (σ i) * |g i|)) (Measure.pi ν) := by
    refine (integrable_finsetSum Finset.univ fun τ _ => (hint' τ).abs).mono'
      (hFc.comp (continuous_pi fun i => by fun_prop)).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    refine le_trans ?_ (sum_comp_labelSign_mul_abs (fun u => abs (F u)) g).le
    exact Finset.single_le_sum (f := fun τ : ι → Bool => abs (F fun i => labelSign (τ i) * |g i|))
      (fun τ _ => abs_nonneg _) (Finset.mem_univ σ)
  have hg (i : ι) : Integrable (fun g : ι → ℝ => |g i|) (Measure.pi ν) :=
    integrable_comp_eval (i := i) (hν i).abs
  have hJ (σ : ι → Bool) : F (fun i => labelSign (σ i) * ∫ x, |x| ∂ν i) ≤
      ∫ g, F (fun i => labelSign (σ i) * |g i|) ∂Measure.pi ν := by
    have hv (i : ι) : Integrable (fun g : ι → ℝ => labelSign (σ i) * |g i|) (Measure.pi ν) :=
      (hg i).const_mul _
    have hmean : ∫ g, (fun i => labelSign (σ i) * |g i|) ∂Measure.pi ν =
        fun i => labelSign (σ i) * ∫ x, |x| ∂ν i := by
      funext i
      rw [eval_integral hv, integral_const_mul,
        integral_comp_eval (μ := ν) (f := fun x : ℝ => |x|) (by fun_prop)]
    rw [← hmean]
    exact hF.map_integral_le hFc.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _)
      (Integrable.of_eval hv) (habs σ)
  rw [inv_mul_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun σ _ => hJ σ).trans_eq ?_
  rw [← integral_finsetSum _ fun σ _ => habs σ]
  simp only [sum_comp_labelSign_mul_abs]
  rw [integral_finsetSum _ fun σ _ => hint' σ]
  simp [heq]

namespace ProbabilityTheory

variable {T : Type*} [Countable T] [Nonempty T]

omit [Nonempty T] in
/-- The supremum of the sums with coefficients `g i` over a bounded countable class is integrable
under a product of integrable probability laws of the `g i`. -/
private lemma integrable_iSup_sum_mul {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {a : T → ι → Ω → ℝ} {g B : ι → Ω → ℝ} (ham : ∀ t i, Measurable (a t i))
    (ha : ∀ᵐ ω ∂ρ, ∀ t i, |a t i ω| ≤ B i ω) (hgm : ∀ i, Measurable (g i))
    (hg : ∀ i, Integrable (fun ω => |g i ω| * B i ω) ρ) :
    Integrable (fun ω => ⨆ t, ∑ i, g i ω * a t i ω) ρ := by
  refine integrable_iSup_of_abs_le (fun t => Measurable.aemeasurable (by have := ham t; fun_prop))
    (integrable_finsetSum Finset.univ fun i _ => hg i) ?_
  filter_upwards [ha] with ω hω t
  refine Finset.univ.abs_sum_le_sum_of_abs_le fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hω t i) (abs_nonneg _)

private lemma integrable_eval_pi_gaussianReal (i : ι) :
    Integrable (fun g : ι → ℝ => g i) (Measure.pi fun _ : ι => gaussianReal 0 1) :=
  integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) (f := fun x : ℝ => x)
    ((memLp_id_gaussianReal 1).integrable le_rfl)

/-- **Rademacher averages are dominated by Gaussian averages**: for a countable bounded class of
vectors `a t`, the mean of `⨆ t, ∑ i, σ i a t i` over uniform signs is at most `√(π / 2)` times
the mean of `⨆ t, ∑ i, g i a t i` for independent standard Gaussians `g i`. -/
theorem inv_two_pow_mul_sum_iSup_le_sqrt_mul_integral_iSup_gaussian [DecidableEq ι]
    {a : T → ι → ℝ} {C : ℝ} (ha : ∀ t i, |a t i| ≤ C) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ⨆ t, ∑ i, labelSign (σ i) * a t i ≤
      √(π / 2) * ∫ g, ⨆ t, ∑ i, g i * a t i ∂Measure.pi fun _ : ι => gaussianReal 0 1 := by
  set F : (ι → ℝ) → ℝ := fun u => √(π / 2) * ⨆ t, ∑ i, u i * a t i with hF
  have hbdd (u : ι → ℝ) : BddAbove (range fun t => ∑ i, u i * a t i) :=
    bddAbove_range_of_abs_le (C := ∑ i, |u i| * C) fun t =>
      Finset.univ.abs_sum_le_sum_of_abs_le fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (ha t i) (abs_nonneg _)
  have hconv : ConvexOn ℝ univ F := by
    refine (convexOn_ciSup (fun t => ?_) fun u _ => hbdd u).smul (sqrt_nonneg _)
    exact ((∑ i, a t i • LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).convexOn convex_univ).congr
      fun u _ => by simp [mul_comm]
  have hint : Integrable F (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    (integrable_iSup_sum_mul (a := fun t i _ => a t i) (g := fun i (u : ι → ℝ) => u i)
      (B := fun _ _ => C) (fun _ _ => measurable_const) (ae_of_all _ fun _ => ha)
      measurable_pi_apply fun i => (integrable_eval_pi_gaussianReal i).abs.mul_const C).const_mul _
  have h := hconv.inv_two_pow_mul_sum_comp_labelSign_le_integral_pi
    (fun _ => gaussianReal 0 1) (fun _ => (memLp_id_gaussianReal 1).integrable le_rfl) hint
  have hone : √(π / 2) * √(2 / π) = 1 := by
    have h1 : π / 2 * (2 / π) = 1 := by field_simp
    rw [← sqrt_mul (by positivity), h1, sqrt_one]
  have hsig (σ : ι → Bool) : F (fun i => labelSign (σ i) * ∫ x, |x| ∂gaussianReal 0 1) =
      ⨆ t, ∑ i, labelSign (σ i) * a t i := by
    have hm : ∫ x, |x| ∂gaussianReal 0 1 = √(2 / π) := by
      simpa using TauCeti.Probability.integral_abs_gaussianReal 1
    have hsum (t : T) : ∑ i, labelSign (σ i) * √(2 / π) * a t i =
        √(2 / π) * ∑ i, labelSign (σ i) * a t i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [hF, hm, hsum]
    rw [← mul_iSup_of_nonneg (sqrt_nonneg _), ← mul_assoc, hone, one_mul]
  simp only [hsig] at h
  exact h.trans_eq (integral_const_mul _ _)

/-- **Gaussian symmetrization**: for a countable family with integrable envelopes and independent
samples, the expected supremum of the centered sums is at most `√(2 π)` times the expected supremum
of the sums with independent standard Gaussian weights. -/
theorem integral_iSup_sum_sub_integral_le_sqrt_mul_integral_iSup_gaussian {Z : Type*}
    [MeasurableSpace Z] {f : T → ι → Z → ℝ} {F : ι → Z → ℝ} (μ : ι → Measure Z)
    [∀ i, IsProbabilityMeasure (μ i)] (hfm : ∀ t i, Measurable (f t i))
    (hF : ∀ i, Integrable (F i) (μ i)) (hf : ∀ i, ∀ᵐ x ∂μ i, ∀ t, |f t i x| ≤ F i x) :
    ∫ z, (⨆ t, ∑ i, (f t i (z i) - ∫ x, f t i x ∂μ i)) ∂Measure.pi μ ≤
      √(2 * π) * ∫ z, ∫ g, (⨆ t, ∑ i, g i * f t i (z i))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ∂Measure.pi μ := by
  classical
  have hS := integrable_iSup_sum_labelSign_mul μ hfm hF hf
  have h := integral_comp_iSup_sum_sub_integral_le μ hfm hF hf (convexOn_id convex_univ)
    monotone_id fun σ => (hS σ).const_mul 2
  set γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1 with hγ
  have hb : ∀ᵐ z ∂Measure.pi μ, ∀ t i, |f t i (z i)| ≤ F i (z i) :=
    (Filter.eventually_all.2 fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually (hf i)).mono
      fun _ hz t i => hz i t
  have hg (i : ι) : Integrable (fun p : (ι → Z) × (ι → ℝ) => |p.2 i| * F i (p.1 i))
      ((Measure.pi μ).prod γ) :=
    ((integrable_comp_eval (hF i)).mul_prod (integrable_eval_pi_gaussianReal i).abs).congr
      (ae_of_all _ fun _ => mul_comm _ _)
  have ham (t : T) (i : ι) : Measurable fun p : (ι → Z) × (ι → ℝ) => f t i (p.1 i) :=
    (hfm t i).comp ((measurable_pi_apply i).comp measurable_fst)
  have hprod : Integrable (fun p : (ι → Z) × (ι → ℝ) => ⨆ t, ∑ i, p.2 i * f t i (p.1 i))
      ((Measure.pi μ).prod γ) :=
    integrable_iSup_sum_mul (ρ := (Measure.pi μ).prod γ) (a := fun t i p => f t i (p.1 i))
      (g := fun i p => p.2 i) (B := fun i p => F i (p.1 i)) ham
      (Measure.quasiMeasurePreserving_fst.ae hb)
      (fun i => (measurable_pi_apply i).comp measurable_snd) hg
  have hsqrt : (2 : ℝ) * √(π / 2) = √(2 * π) := by
    rw [show (2 : ℝ) * π = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by positivity),
      sqrt_sq two_pos.le]
  simp only [id_eq, integral_const_mul] at h
  refine h.trans ?_
  have hsum : ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        2 * ∫ z, (⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) ∂Measure.pi μ =
      2 * ∫ z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        (⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) ∂Measure.pi μ := by
    rw [integral_const_mul, integral_finsetSum _ fun σ _ => hS σ, ← Finset.mul_sum]
    ring
  have hle : ∀ᵐ z ∂Measure.pi μ, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        (⨆ t, ∑ i, labelSign (σ i) * f t i (z i)) ≤
      √(π / 2) * ∫ g, (⨆ t, ∑ i, g i * f t i (z i)) ∂γ := by
    filter_upwards [hb] with z hz
    have h0 (i : ι) : 0 ≤ F i (z i) :=
      (abs_nonneg _).trans (hz (Classical.arbitrary T) i)
    exact inv_two_pow_mul_sum_iSup_le_sqrt_mul_integral_iSup_gaussian (C := ∑ i, F i (z i))
      fun t i => (hz t i).trans (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i))
  calc _ = _ := hsum
    _ ≤ 2 * ∫ z, √(π / 2) * ∫ g, (⨆ t, ∑ i, g i * f t i (z i)) ∂γ ∂Measure.pi μ :=
        mul_le_mul_of_nonneg_left
          (integral_mono_ae ((integrable_finsetSum _ fun σ _ => hS σ).const_mul _)
            (hprod.integral_prod_left.const_mul _) hle) two_pos.le
    _ = _ := by rw [integral_const_mul, ← mul_assoc, hsqrt]

end ProbabilityTheory
