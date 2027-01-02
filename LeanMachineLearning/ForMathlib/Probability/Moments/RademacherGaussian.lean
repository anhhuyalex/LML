/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Moments.SymmetricSublinear
public import Mathlib.Probability.Distributions.Gaussian.Real

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiNeg
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SublinearJensen
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SupNormMean
import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import TauCeti.Statistics.Learning.Risk.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Distributions.Rademacher.Int
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds

/-!
# Random signs are dominated by symmetric random variables

Let `g i`, `i : ι`, be finitely many independent integrable real variables with symmetric laws, and
`σ` uniform signs. For every convex `F : (ι → ℝ) → ℝ`,

`𝔼 F((σ i 𝔼|g i|)ᵢ) ≤ 𝔼 F((g i)ᵢ)`.

For standard Gaussians `𝔼|g i| = √(2 / π)`, which compares Rademacher and Gaussian averages.

## Main results

* `ConvexOn.inv_two_pow_mul_sum_comp_labelSign_le_integral_pi`
* `ConvexOn.integral_sqrt_smul_pi_rademacherMeasure_le_integral_gaussian`: the same for standard
  Gaussians, as an inequality between integrals.
* `ProbabilityTheory.average_labelSign_le_sqrt_mul_integral_gaussian`,
  `ProbabilityTheory.integral_gaussian_le_sqrt_mul_average_labelSign`: for a sublinear functional of
  `n` variables, the Rademacher and the Gaussian averages agree up to the factors `√(π / 2)` and
  `√(2 log (2 n))`.
* `ProbabilityTheory.inv_two_pow_mul_sum_iSup_le_sqrt_mul_integral_iSup_gaussian`: the Rademacher
  average of a bounded class of vectors is at most `√(π / 2)` times its Gaussian average.
* `ProbabilityTheory.integral_iSup_gaussian_le_sqrt_mul_inv_two_pow_mul_sum_iSup`: the converse,
  with the factor `√(2 log (2 n))`.
* `ProbabilityTheory.inv_two_pow_mul_sum_iSup_le_sqrt_mul_integral_iSup_gaussian_add`: the same for
  a class within a given `ℓ¹` distance of a class with a small Gaussian average.
* `ProbabilityTheory.inv_two_pow_mul_sum_iSup_l1_ball_eq_one`: the unit ball of `ℓ¹`, for which the
  factor `√(2 log n)` is needed.
* `ProbabilityTheory.integral_iSup_sum_sub_integral_le_sqrt_mul_integral_iSup_gaussian`: Gaussian
  symmetrization of an empirical process, with the factor `√(2 π)`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Lemma 7.4 and
  Problem 7.1.
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces* (1991), Lemma 4.5.
-/

public section

open MeasureTheory ProbabilityTheory Real Set TauCeti

variable {ι : Type*} [Fintype ι]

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
  have habs (σ : ι → Bool) :
      Integrable (fun g => F (fun i => labelSign (σ i) * |g i|)) (Measure.pi ν) := by
    refine hint.abs.sum_comp_labelSign_mul_abs.mono'
      (hFc.comp (continuous_pi fun i => by fun_prop)).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    exact Finset.single_le_sum (f := fun τ : ι → Bool => |F (fun i => labelSign (τ i) * |g i|)|)
      (fun τ _ => abs_nonneg _) (Finset.mem_univ σ)
  have hJ (σ : ι → Bool) : F (fun i => labelSign (σ i) * ∫ x, |x| ∂ν i) ≤
      ∫ g, F (fun i => labelSign (σ i) * |g i|) ∂Measure.pi ν := by
    have hv (i : ι) : Integrable (fun g : ι → ℝ => labelSign (σ i) * |g i|) (Measure.pi ν) :=
      (integrable_comp_eval (i := i) (hν i).abs).const_mul _
    have hmean : ∫ g, (fun i => labelSign (σ i) * |g i|) ∂Measure.pi ν =
        fun i => labelSign (σ i) * ∫ x, |x| ∂ν i := by
      funext i
      rw [eval_integral hv, integral_const_mul,
        integral_comp_eval (μ := ν) (f := fun x : ℝ => |x|) (by fun_prop)]
    rw [← hmean]
    exact hF.map_integral_le hFc.continuousOn isClosed_univ (ae_of_all _ fun _ => mem_univ _)
      (Integrable.of_eval hv) (habs σ)
  rw [ProbabilityTheory.integral_pi_eq_integral_average_labelSign_mul_abs hint, integral_smul,
    integral_finsetSum _ fun σ _ => habs σ]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hJ σ) (by positivity)

/-- **Random signs are dominated by Gaussians**: `𝔼 F(√(2/π) ε) ≤ 𝔼 F(g)` for every convex `F`,
independent random signs `ε` and independent standard Gaussians `g`. -/
theorem ConvexOn.integral_sqrt_smul_pi_rademacherMeasure_le_integral_gaussian
    {F : (ι → ℝ) → ℝ} (hF : ConvexOn ℝ univ F)
    (hint : Integrable F (Measure.pi fun _ : ι => gaussianReal 0 1)) :
    ∫ x, F (√(2 / π) • x) ∂(Measure.pi fun _ : ι => TauCeti.Probability.rademacherMeasure) ≤
      ∫ g, F g ∂Measure.pi fun _ : ι => gaussianReal 0 1 := by
  classical
  have h := hF.inv_two_pow_mul_sum_comp_labelSign_le_integral_pi (fun _ => gaussianReal 0 1)
    (fun _ => (memLp_id_gaussianReal 1).integrable le_rfl) hint
  have hm : ∫ x, |x| ∂gaussianReal 0 1 = √(2 / π) := by
    simpa using TauCeti.Probability.integral_abs_gaussianReal 1
  let e : Bool ≃ ℤˣ :=
    { toFun := fun b => if b then 1 else -1
      invFun := fun u => decide (u = 1)
      left_inv := by decide
      right_inv := by decide }
  have he (b : Bool) : (((e b : ℤˣ) : ℤ) : ℝ) = labelSign b := by
    cases b <;> simp [e, labelSign_def]
  rw [TauCeti.Probability.integral_pi_rademacherMeasure, smul_eq_mul,
    ← (Equiv.piCongrRight fun _ : ι => e).sum_comp]
  refine le_of_eq_of_le ?_ h
  congr 1
  refine Finset.sum_congr rfl fun σ _ => congrArg F (funext fun i => ?_)
  simp [he, hm, mul_comm]

namespace ProbabilityTheory

section Sublinear

variable [DecidableEq ι] {F : (ι → ℝ) → ℝ}

/-- **The Rademacher average is at most `√(π / 2)` times the Gaussian average**, for every sublinear
functional `F`: `𝔼 F(σ) ≤ √(π / 2) 𝔼 F(g)` for uniform signs `σ` and standard Gaussians `g`. -/
theorem average_labelSign_le_sqrt_mul_integral_gaussian
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, F (c • x) = c * F x) (hadd : ∀ x y, F (x + y) ≤ F x + F y) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, F (fun i => labelSign (σ i)) ≤
      √(π / 2) * ∫ g, F g ∂Measure.pi fun _ : ι => gaussianReal 0 1 := by
  have hconv := convexOn_univ_of_sublinear hsmul hadd
  have hF : Continuous F := continuousOn_univ.1 (hconv.continuousOn isOpen_univ)
  have hid : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint : Integrable F (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    (Integrable.of_eval fun i => integrable_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i)
      (f := fun x : ℝ => x) hid).comp_of_sublinear hF hsmul
  have h := hconv.inv_two_pow_mul_sum_comp_labelSign_le_integral_pi (fun _ => gaussianReal 0 1)
    (fun _ => hid) hint
  have hm : ∫ x, |x| ∂gaussianReal 0 1 = √(2 / π) := by
    simpa using TauCeti.Probability.integral_abs_gaussianReal 1
  have hpos : 0 < √(2 / π) := by positivity
  have hσ (σ : ι → Bool) : F (fun i => labelSign (σ i) * √(2 / π)) =
      √(2 / π) * F fun i => labelSign (σ i) := by
    rw [← hsmul _ hpos]
    exact congrArg F (funext fun i => mul_comm _ _)
  have hone : √(π / 2) * √(2 / π) = 1 := by
    rw [← sqrt_mul (by positivity), show π / 2 * (2 / π) = 1 by field_simp, sqrt_one]
  simp only [hm, hσ, ← Finset.mul_sum] at h
  rw [mul_left_comm] at h
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h (sqrt_nonneg (π / 2)))
  rw [← mul_assoc, hone, one_mul]

/-- **The Gaussian average is at most `√(2 log (2 n))` times the Rademacher average**, for every
sublinear functional `F` of `n` variables. -/
theorem integral_gaussian_le_sqrt_mul_average_labelSign
    (hsmul : ∀ c : ℝ, 0 < c → ∀ x, F (c • x) = c * F x) (hadd : ∀ x y, F (x + y) ≤ F x + F y) :
    ∫ g, F g ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤ √(2 * log (2 * Fintype.card ι)) *
      (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, F (fun i => labelSign (σ i))) := by
  refine (integral_pi_le_integral_norm_mul_average_labelSign hsmul hadd fun _ =>
    (memLp_id_gaussianReal 1).integrable le_rfl).trans
      (mul_le_mul_of_nonneg_right (integral_norm_pi_gaussianReal_le ι)
        (average_labelSign_nonneg hsmul hadd))

end Sublinear

section Supremum

variable {T : Type*} {a : T → ι → ℝ} {C : ℝ}

/-- The supremum over a class of vectors is positively homogeneous. -/
theorem iSup_sum_smul_mul (a : T → ι → ℝ) {c : ℝ} (hc : 0 < c) (u : ι → ℝ) :
    ⨆ t, ∑ i, (c • u) i * a t i = c * ⨆ t, ∑ i, u i * a t i := by
  simp only [mul_iSup_of_nonneg hc.le, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The sums over a bounded class of vectors are bounded above. -/
theorem bddAbove_range_sum_mul (ha : ∀ t i, |a t i| ≤ C) (u : ι → ℝ) :
    BddAbove (range fun t => ∑ i, u i * a t i) :=
  bddAbove_range_of_abs_le (C := ∑ i, |u i| * C) fun t =>
    Finset.univ.abs_sum_le_sum_of_abs_le fun i _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (ha t i) (abs_nonneg _)

/-- The supremum over a bounded class of vectors is subadditive. -/
theorem iSup_sum_add_mul_le (ha : ∀ t i, |a t i| ≤ C) (u v : ι → ℝ) :
    ⨆ t, ∑ i, (u + v) i * a t i ≤ (⨆ t, ∑ i, u i * a t i) + ⨆ t, ∑ i, v i * a t i := by
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  refine ciSup_le fun t => ?_
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  exact add_le_add (le_ciSup (bddAbove_range_sum_mul ha u) t)
    (le_ciSup (bddAbove_range_sum_mul ha v) t)

variable [DecidableEq ι]

/-- **Rademacher averages are dominated by Gaussian averages**: for a bounded class of vectors
`a t`, the mean of `⨆ t, ∑ i, σ i a t i` over uniform signs is at most `√(π / 2)` times the mean of
`⨆ t, ∑ i, g i a t i` for independent standard Gaussians `g i`. -/
theorem inv_two_pow_mul_sum_iSup_le_sqrt_mul_integral_iSup_gaussian (ha : ∀ t i, |a t i| ≤ C) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ⨆ t, ∑ i, labelSign (σ i) * a t i ≤
      √(π / 2) * ∫ g, ⨆ t, ∑ i, g i * a t i ∂Measure.pi fun _ : ι => gaussianReal 0 1 :=
  average_labelSign_le_sqrt_mul_integral_gaussian (F := fun u => ⨆ t, ∑ i, u i * a t i)
    (fun _ hc u => iSup_sum_smul_mul a hc u) (iSup_sum_add_mul_le ha)

/-- **Gaussian averages are at most `√(2 log (2 n))` times Rademacher averages**, for a bounded
class of vectors in dimension `n`. -/
theorem integral_iSup_gaussian_le_sqrt_mul_inv_two_pow_mul_sum_iSup (ha : ∀ t i, |a t i| ≤ C) :
    ∫ g, ⨆ t, ∑ i, g i * a t i ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      √(2 * log (2 * Fintype.card ι)) *
        (((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ⨆ t, ∑ i, labelSign (σ i) * a t i) :=
  integral_gaussian_le_sqrt_mul_average_labelSign (F := fun u => ⨆ t, ∑ i, u i * a t i)
    (fun _ hc u => iSup_sum_smul_mul a hc u) (iSup_sum_add_mul_le ha)

/-- **Small Rademacher averages from an approximating class**: if every vector `a t` is within `ℓ¹`
distance `r` of some vector `b s` of a bounded class, the Rademacher average of the class `a` is at
most `√(π / 2)` times the Gaussian average of the class `b`, plus `r`. -/
theorem inv_two_pow_mul_sum_iSup_le_sqrt_mul_integral_iSup_gaussian_add [Nonempty T] {S : Type*}
    {b : S → ι → ℝ} (hb : ∀ s i, |b s i| ≤ C) {r : ℝ}
    (hab : ∀ t, ∃ s, ∑ i, |a t i - b s i| ≤ r) :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ⨆ t, ∑ i, labelSign (σ i) * a t i ≤
      √(π / 2) * (∫ g, ⨆ s, ∑ i, g i * b s i ∂Measure.pi fun _ : ι => gaussianReal 0 1) + r := by
  have h (σ : ι → Bool) : ⨆ t, ∑ i, labelSign (σ i) * a t i ≤
      (⨆ s, ∑ i, labelSign (σ i) * b s i) + r := by
    refine ciSup_le fun t => ?_
    obtain ⟨s, hs⟩ := hab t
    have h1 : ∑ i, labelSign (σ i) * (a t i - b s i) ≤ r := (Finset.sum_le_sum fun i _ => by
      refine (le_abs_self _).trans_eq ?_
      cases σ i <;> simp [abs_sub_comm]).trans hs
    have h2 := le_ciSup (bddAbove_range_sum_mul hb fun i => labelSign (σ i)) s
    simp only [mul_sub, Finset.sum_sub_distrib] at h1
    linarith
  refine le_trans ?_ (add_le_add_left (inv_two_pow_mul_sum_iSup_le_sqrt_mul_integral_iSup_gaussian
    hb) r)
  rw [inv_mul_le_iff₀ (by positivity), mul_add, mul_inv_cancel_left₀ (by positivity)]
  refine (Finset.sum_le_sum fun σ _ => h σ).trans_eq ?_
  simp [Finset.sum_add_distrib]

omit [DecidableEq ι] in
/-- **Duality of `ℓ¹` and `ℓ^∞`**: the supremum of `∑ i, u i t i` over the unit ball of `ℓ¹` is the
largest absolute value of a coordinate of `u`. -/
theorem iSup_sum_mul_eq_norm (u : ι → ℝ) :
    ⨆ t : {t : ι → ℝ // ∑ i, |t i| ≤ 1}, ∑ i, u i * t.val i = ‖u‖ := by
  classical
  have : Nonempty {t : ι → ℝ // ∑ i, |t i| ≤ 1} := ⟨⟨0, by simp⟩⟩
  have hle (t : {t : ι → ℝ // ∑ i, |t i| ≤ 1}) : ∑ i, u i * t.val i ≤ ‖u‖ := by
    calc ∑ i, u i * t.val i ≤ ∑ i, ‖u‖ * |t.val i| := Finset.sum_le_sum fun i _ =>
          (le_abs_self _).trans ((abs_mul _ _).trans_le
            (mul_le_mul_of_nonneg_right (norm_le_pi_norm u i) (abs_nonneg _)))
      _ ≤ ‖u‖ := by
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right (norm_nonneg _) t.property
  refine le_antisymm (ciSup_le hle) ((pi_norm_le_iff_of_nonneg ?_).2 fun i => ?_)
  · exact (le_ciSup ⟨‖u‖, forall_mem_range.2 hle⟩ ⟨0, by simp⟩).trans' (by simp)
  · refine le_trans ?_ (le_ciSup ⟨‖u‖, forall_mem_range.2 hle⟩
      ⟨Pi.single i (SignType.sign (u i) : ℝ), ?_⟩)
    · simp [Pi.single_apply, Real.norm_eq_abs]
    · rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same]
      rcases lt_trichotomy (u i) 0 with h | h | h <;> simp [h]

/-- **The Rademacher average of the unit ball of `ℓ¹` is `1`.** Its Gaussian average is
`𝔼 max_i |g i|`, by `iSup_sum_mul_eq_norm`, and this is asymptotic to `√(2 log n)`. -/
theorem inv_two_pow_mul_sum_iSup_l1_ball_eq_one [Nonempty ι] :
    ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
      ⨆ t : {t : ι → ℝ // ∑ i, |t i| ≤ 1}, ∑ i, labelSign (σ i) * t.val i = 1 := by
  have h (σ : ι → Bool) : ‖fun i => labelSign (σ i)‖ = 1 := by
    have h1 (i : ι) : ‖labelSign (σ i)‖ = 1 := by cases σ i <;> simp
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (h1 i).le) ?_
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (h1 i).ge.trans (norm_le_pi_norm (fun i => labelSign (σ i)) i)
  simp only [iSup_sum_mul_eq_norm, h]
  simp

end Supremum

variable {T : Type*} [Countable T] [Nonempty T]

omit [Nonempty T] in
/-- The supremum of the sums with coefficients `g i` over a bounded countable class is integrable
under a product of integrable probability laws of the `g i`. -/
theorem integrable_iSup_sum_mul {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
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
