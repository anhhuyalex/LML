/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.MaximumSecondMoment
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.LipschitzNetRealLine
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Bochner.Domination

/-!
# The bounded Lipschitz distance of a random measure to its mean

Let `κ` be a random probability measure on the line. If `∫ f dκ` is sub-Gaussian with the variance
proxy `c` for every `1`-Lipschitz function `f` with `|f| ≤ 1`, then the bounded Lipschitz distance
between `κ` and its mean, the supremum of `|∫ f dκ - E ∫ f dκ|` over these `f`, has a mean of the
order `c ^ (1 / 4)`. The constant depends on the first absolute moment of the mean measure only.

For an empirical measure of `n` variables with `c` of the order `1 / n ^ 2`, as for the eigenvalues
of a random matrix, this gives the order `1 / √n`.

## Main results

* `ProbabilityTheory.integral_iSup_abs_integral_sub_le_of_hasSubgaussianMGF`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 5.34.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- The integrals of two functions with `|f - g| ≤ s + 2 s h`. -/
private theorem abs_integral_sub_integral_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f g h : α → ℝ} {s : ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hh : Integrable h ν) (hfg : ∀ᵐ x ∂ν, |f x - g x| ≤ s + 2 * s * h x) :
    |∫ x, f x ∂ν - ∫ x, g x ∂ν| ≤ s + 2 * s * ∫ x, h x ∂ν := by
  have h1 : ∫ x, (s + 2 * s * h x) ∂ν = s + 2 * s * ∫ x, h x ∂ν := by
    rw [integral_add (integrable_const _) (hh.const_mul _), integral_const_mul]
    simp
  exact (hf.aestronglyMeasurable.norm_integral_sub_integral_le_of_norm_sub_le
    hg.aestronglyMeasurable ((integrable_const _).add (hh.const_mul _)) hfg).trans_eq h1

/-- The integral of a function with values in `[-1, 1]`. -/
private theorem abs_integral_le_one {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂ν| ≤ 1 := by
  simpa using norm_integral_le_of_norm_le_const (μ := ν)
    (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hf x))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {κ : Kernel Ω ℝ} [IsMarkovKernel κ]

/-- The bounded Lipschitz distance is at most the largest deviation in a finite net, up to the
error of the net. -/
private theorem ae_iSup_abs_integral_sub_le {s : ℝ} (hi : Integrable (fun x ↦ x) (κ ∘ₘ μ))
    {C : Finset (ℝ → ℝ)} (hC : ∀ g ∈ C, LipschitzWith 1 g ∧ ∀ x, |g x| ≤ 1)
    (hnet : ∀ f : ℝ → ℝ, LipschitzWith 1 f → (∀ x, |f x| ≤ 1) →
      ∃ g ∈ C, ∀ x, |f x - g x| ≤ s + 2 * s * |x|) :
    ∀ᵐ ω ∂μ, ⨆ f : {f : ℝ → ℝ // LipschitzWith 1 f ∧ ∀ x, |f x| ≤ 1},
      |∫ x, f.val x ∂κ ω - ∫ ω', ∫ x, f.val x ∂κ ω' ∂μ| ≤
        ‖fun g : C ↦ ∫ x, g.val x ∂κ ω - ∫ ω', ∫ x, g.val x ∂κ ω' ∂μ‖ +
          (2 * s + 2 * s * ∫ ω, ∫ x, |x| ∂κ ω ∂μ) + 2 * s * ∫ x, |x| ∂κ ω := by
  have hi1 := Measure.ae_integrable_of_integrable_comp hi
  have hi2 : Integrable (fun ω ↦ ∫ x, |x| ∂κ ω) μ := by
    simpa only [Real.norm_eq_abs] using Measure.integrable_integral_norm_of_integrable_comp hi
  have hfi {f : ℝ → ℝ} (hf : LipschitzWith 1 f ∧ ∀ x, |f x| ≤ 1) (ω : Ω) : Integrable f (κ ω) :=
    .of_bound hf.1.continuous.aestronglyMeasurable 1
      (.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hf.2 x))
  have hmi {f : ℝ → ℝ} (hf : LipschitzWith 1 f ∧ ∀ x, |f x| ≤ 1) :
      Integrable (fun ω ↦ ∫ x, f x ∂κ ω) μ :=
    .of_bound hf.1.continuous.stronglyMeasurable.integral_kernel.aestronglyMeasurable 1
      (.of_forall fun ω ↦ (Real.norm_eq_abs _).trans_le (abs_integral_le_one hf.2))
  have : Nonempty {f : ℝ → ℝ // LipschitzWith 1 f ∧ ∀ x, |f x| ≤ 1} :=
    ⟨0, LipschitzWith.const' 0, by simp⟩
  filter_upwards [hi1] with ω hω
  refine ciSup_le fun f ↦ ?_
  obtain ⟨g, hg, hfg⟩ := hnet f.val f.property.left f.property.right
  have a1 := abs_le.1 (abs_integral_sub_integral_le (hfi f.property ω) (hfi (hC g hg) ω) hω.abs
    (.of_forall hfg))
  have a2 := abs_le.1 (abs_integral_sub_integral_le (hmi f.property) (hmi (hC g hg)) hi2
    (hi1.mono fun ω' hω' ↦ abs_integral_sub_integral_le (hfi f.property ω') (hfi (hC g hg) ω')
      hω'.abs (.of_forall hfg)))
  have a3 := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le
    (norm_le_pi_norm (fun g : C ↦ ∫ x, g.val x ∂κ ω - ∫ ω', ∫ x, g.val x ∂κ ω' ∂μ) ⟨g, hg⟩))
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- **The mean bounded Lipschitz distance of a random measure to its mean:** let `κ` be a random
probability measure on the line so that `∫ f dκ` is sub-Gaussian with the variance proxy `c ≤ s ^ 4`
for every `1`-Lipschitz function `f` with `|f| ≤ 1`. Then the mean of
`sup |∫ f dκ - E ∫ f dκ|` over these `f` is at most `(8 + 4 E ∫ |x| dκ) s`. -/
theorem integral_iSup_abs_integral_sub_le_of_hasSubgaussianMGF {c : ℝ≥0} {s : ℝ} (hs : 0 < s)
    (hc : c ≤ s ^ 4) (hi : Integrable (fun x ↦ x) (κ ∘ₘ μ))
    (h : ∀ f : ℝ → ℝ, LipschitzWith 1 f → (∀ x, |f x| ≤ 1) →
      HasSubgaussianMGF (fun ω ↦ ∫ x, f x ∂κ ω - ∫ ω', ∫ x, f x ∂κ ω' ∂μ) c μ) :
    ∫ ω, ⨆ f : {f : ℝ → ℝ // LipschitzWith 1 f ∧ ∀ x, |f x| ≤ 1},
        |∫ x, f.val x ∂κ ω - ∫ ω', ∫ x, f.val x ∂κ ω' ∂μ| ∂μ ≤
      (8 + 4 * ∫ ω, ∫ x, |x| ∂κ ω ∂μ) * s := by
  have hM0 : 0 ≤ ∫ ω, ∫ x, |x| ∂κ ω ∂μ :=
    integral_nonneg fun ω ↦ integral_nonneg fun x ↦ abs_nonneg x
  have hsup0 : 0 ≤ᵐ[μ] fun ω ↦ ⨆ f : {f : ℝ → ℝ // LipschitzWith 1 f ∧ ∀ x, |f x| ≤ 1},
      |∫ x, f.val x ∂κ ω - ∫ ω', ∫ x, f.val x ∂κ ω' ∂μ| :=
    .of_forall fun ω ↦ Real.iSup_nonneg fun f ↦ abs_nonneg _
  rcases lt_or_ge 1 s with h1 | hs1
  · -- For `s > 1` the trivial bound `2` suffices.
    refine (integral_mono_of_nonneg hsup0 (integrable_const (2 : ℝ)) (.of_forall fun ω ↦
      Real.iSup_le (fun f ↦ (abs_sub _ _).trans ?_) zero_le_two)).trans ?_
    · linarith [abs_integral_le_one (ν := κ ω) f.property.right,
        abs_integral_le_one (ν := μ) fun ω ↦ abs_integral_le_one (ν := κ ω) f.property.right]
    · simp only [integral_const, probReal_univ, one_smul]
      nlinarith
  obtain ⟨C, hC, hlog, hnet⟩ := Real.exists_finset_lipschitzWith_abs_sub_le hs hs1
  have hi2 : Integrable (fun ω ↦ ∫ x, |x| ∂κ ω) μ := by
    simpa only [Real.norm_eq_abs] using Measure.integrable_integral_norm_of_integrable_comp hi
  have hX (g : C) := h g.val (hC _ g.property).left (hC _ g.property).right
  have hXi := (Integrable.of_eval fun g ↦ (hX g).integrable).norm
  have hsq : √(2 * c * Real.log (2 * Fintype.card C)) ≤ 6 * s := by
    rw [Fintype.card_coe]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc 2 * c * Real.log (2 * C.card) ≤ 2 * c * (15 / s ^ 2) := by gcongr
      _ ≤ 2 * s ^ 4 * (15 / s ^ 2) := by gcongr
      _ = 30 * s ^ 2 := by field_simp; ring
      _ ≤ (6 * s) ^ 2 := by linarith [sq_nonneg s, mul_pow 6 s 2]
  refine (integral_mono_of_nonneg hsup0 ((hXi.add (integrable_const _)).add (hi2.const_mul _))
    (ae_iSup_abs_integral_sub_le hi hC hnet)).trans ?_
  rw [integral_add' (hXi.add (integrable_const _)) (hi2.const_mul _),
    integral_add' hXi (integrable_const _), integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  linarith [(integral_norm_le_of_hasSubgaussianMGF hX).trans hsq]

end ProbabilityTheory
