/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Convergence of random measures against unbounded functions

Let `m k` be random probability measures and `ρ` a probability measure, with
`E |∫ g dm k - ∫ g dρ| → 0` for every bounded continuous function `g`. Let `V ≥ 0` be a function with
`E ∫ V dm k ≤ C`. Then the convergence also holds for every continuous function `f` that is small
compared with `V`: for every `ε > 0` there is an `a` with `|f| ≤ a + ε V`. An example is
`V x = |x|` and `f x = log (|x| + c)` for the spectral measures of random matrices.

The proof replaces `f` by its truncation to `[-a, a]`, with an error of at most `ε V`.

## Main declarations

* `MeasureTheory.abs_sub_max_min_le`: the error of the truncation.
* `MeasureTheory.tendsto_integral_abs_integral_sub_of_le_add_mul`: the convergence in `L¹`.
* `MeasureTheory.tendsto_integral_integral_of_le_add_mul`: the convergence of the means.
-/

@[expose] public section

open Filter Topology

namespace MeasureTheory

/-- If `|y| ≤ a + b` with `a, b ≥ 0`, then `y` and its truncation to `[-a, a]` differ by at most
`b`. -/
theorem abs_sub_max_min_le {y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |y| ≤ a + b) :
    |y - max (-a) (min y a)| ≤ b := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [abs_le]
  rcases le_total y a with h3 | h3
  · rw [min_eq_left h3]
    rcases le_total (-a) y with h4 | h4
    · rw [max_eq_right h4]
      constructor <;> linarith
    · rw [max_eq_left h4]
      constructor <;> linarith
  · rw [min_eq_right h3, max_eq_right (by linarith)]
    constructor <;> linarith

/-- The integral of a measurable function is a measurable function of the measure. -/
theorem aestronglyMeasurable_integral_of_measurable {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {m : Ω → Measure X}
    [∀ ω, IsZeroOrProbabilityMeasure (m ω)] (hm : Measurable m) {f : X → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable (fun ω => ∫ x, f x ∂m ω) P := by
  let κ : ProbabilityTheory.Kernel Ω X := ⟨m, hm⟩
  have : ProbabilityTheory.IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun ω => prob_le_one⟩
  exact (hf.stronglyMeasurable.integral_kernel (κ := κ)).aestronglyMeasurable

variable {K X : Type*} {l : Filter K} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {m : ∀ k, Ω k → Measure X}
  [∀ k ω, IsZeroOrProbabilityMeasure (m k ω)] (hm : ∀ k, Measurable (m k)) {V : X → ℝ}
  (hVm : ∀ k, ∀ᵐ ω ∂P k, Integrable V (m k ω))
  (hVP : ∀ k, Integrable (fun ω => ∫ x, V x ∂m k ω) (P k))
  {f : X → ℝ} (hf : Continuous f) (hfV : ∀ ε > 0, ∃ a, ∀ x, |f x| ≤ a + ε * V x)

include hm hVm hVP hf hfV

/-- If `|f| ≤ a + V`, then the integral of `f` for a random measure is integrable. -/
theorem integrable_integral_of_le_add_mul (k : K) :
    Integrable (fun ω => ∫ x, f x ∂m k ω) (P k) := by
  obtain ⟨a, ha⟩ := hfV 1 one_pos
  simp only [one_mul] at ha
  refine ((integrable_const |a|).add (hVP k)).mono'
    (aestronglyMeasurable_integral_of_measurable (hm k) hf.measurable) ((hVm k).mono fun ω hω => ?_)
  refine (norm_integral_le_of_norm_le ((integrable_const a).add hω)
    (Eventually.of_forall ha)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const a) hω, integral_const, smul_eq_mul]
  refine add_le_add_left ((le_abs_self _).trans ?_) _
  rw [abs_mul, abs_of_nonneg measureReal_nonneg]
  exact mul_le_of_le_one_left (abs_nonneg a) measureReal_le_one

variable {ρ : Measure X} [IsProbabilityMeasure ρ] (hV0 : ∀ x, 0 ≤ V x) (hVρ : Integrable V ρ)
  {C : ℝ} (hC : ∀ᶠ k in l, ∫ ω, ∫ x, V x ∂m k ω ∂P k ≤ C)
  (hlim : ∀ g : X → ℝ, Continuous g → ∀ B, (∀ x, |g x| ≤ B) →
    Tendsto (fun k => ∫ ω, |∫ x, g x ∂m k ω - ∫ x, g x ∂ρ| ∂P k) l (𝓝 0))

include hV0 hVρ hC hlim

/-- **Convergence of random measures against unbounded functions.** Suppose that
`E |∫ g dm k - ∫ g dρ| → 0` for every bounded continuous `g`, and that `E ∫ V dm k` is bounded.
If `f` is continuous and for every `ε > 0` there is an `a` with `|f| ≤ a + ε V`, then
`E |∫ f dm k - ∫ f dρ| → 0`. -/
theorem tendsto_integral_abs_integral_sub_of_le_add_mul :
    Tendsto (fun k => ∫ ω, |∫ x, f x ∂m k ω - ∫ x, f x ∂ρ| ∂P k) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun k => ha.trans_le
    (integral_nonneg fun ω => abs_nonneg _), fun δ hδ => ?_⟩
  -- the truncation level for `ε`
  set D := |C| + ∫ x, V x ∂ρ + 1 with hD
  have hD0 : 0 < D := by 
    have : 0 ≤ ∫ x, V x ∂ρ := integral_nonneg fun x => hV0 x
    positivity
  obtain ⟨a, ha⟩ := hfV (δ / (2 * D)) (by positivity)
  set ε := δ / (2 * D) with hε
  have hε0 : 0 < ε := by positivity
  let g : X → ℝ := fun x => max (-|a|) (min (f x) |a|)
  have hgc : Continuous g := by fun_prop
  have hgB : ∀ x, |g x| ≤ |a| := fun x =>
    abs_le.2 ⟨le_max_left _ _, max_le (by linarith [abs_nonneg a]) (min_le_right _ _)⟩
  have hfg : ∀ x, |f x - g x| ≤ ε * V x := fun x => abs_sub_max_min_le (abs_nonneg a)
    (mul_nonneg hε0.le (hV0 x)) ((ha x).trans (add_le_add_left (le_abs_self a) _))
  have hdiff : ∀ (ν : Measure X) [IsZeroOrProbabilityMeasure ν], Integrable V ν →
      |∫ x, f x ∂ν - ∫ x, g x ∂ν| ≤ ε * ∫ x, V x ∂ν := fun ν _ hν => by
    have hg : Integrable g ν := .of_bound hgc.measurable.aestronglyMeasurable _ (.of_forall hgB)
    have hfg' : Integrable (fun x => f x - g x) ν := (hν.const_mul ε).mono'
      (hf.sub hgc).measurable.aestronglyMeasurable (.of_forall hfg)
    have hfν : Integrable f ν := (hfg'.add hg).congr (.of_forall fun x => sub_add_cancel _ _)
    rw [← integral_sub hfν hg, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (f := fun x => f x - g x) (hν.const_mul ε) (.of_forall hfg)
  filter_upwards [hC, (hlim g hgc _ hgB).eventually_lt_const (half_pos hδ)] with k hk hgk
  have hVk : Integrable (fun ω => ε * ∫ x, V x ∂m k ω + ε * ∫ x, V x ∂ρ) (P k) :=
    ((hVP k).const_mul ε).add (integrable_const _)
  have hgi : Integrable (fun ω => |∫ x, g x ∂m k ω - ∫ x, g x ∂ρ|) (P k) :=
    ((integrable_integral_of_le_add_mul hm hVm hVP hgc (fun ε hε => ⟨|a|, fun x => (hgB x).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le (hV0 x)))⟩) k).sub (integrable_const _)).abs
  calc ∫ ω, |∫ x, f x ∂m k ω - ∫ x, f x ∂ρ| ∂P k
      ≤ ∫ ω, (|∫ x, g x ∂m k ω - ∫ x, g x ∂ρ| + (ε * ∫ x, V x ∂m k ω + ε * ∫ x, V x ∂ρ)) ∂P k :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
          (hgi.add hVk) ((hVm k).mono fun ω hω => by
            have h1 := abs_le.1 (hdiff (m k ω) hω)
            have h2 := abs_le.1 (hdiff ρ hVρ)
            have h3 := abs_le.1 (le_refl |∫ x, g x ∂m k ω - ∫ x, g x ∂ρ|)
            exact abs_le.2 ⟨by linarith [h1.1, h2.2, h3.1], by linarith [h1.2, h2.1, h3.2]⟩)
    _ = ∫ ω, |∫ x, g x ∂m k ω - ∫ x, g x ∂ρ| ∂P k +
          ε * (∫ ω, ∫ x, V x ∂m k ω ∂P k + ∫ x, V x ∂ρ) := by
        rw [integral_add hgi hVk,
          integral_add ((hVP k).const_mul ε) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul, mul_add]
    _ < δ / 2 + ε * D := by
        refine add_lt_add hgk (mul_lt_mul_of_pos_left ?_ hε0)
        linarith [le_abs_self C]
    _ = δ := by rw [hε]; field_simp; ring

/-- The means of the integrals of `f` converge, under the same assumptions. -/
theorem tendsto_integral_integral_of_le_add_mul :
    Tendsto (fun k => ∫ ω, ∫ x, f x ∂m k ω ∂P k) l (𝓝 (∫ x, f x ∂ρ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
    (tendsto_integral_abs_integral_sub_of_le_add_mul hm hVm hVP hf hfV hV0 hVρ hC hlim))
  have h := integrable_integral_of_le_add_mul hm hVm hVP hf hfV k
  calc ‖∫ ω, ∫ x, f x ∂m k ω ∂P k - ∫ x, f x ∂ρ‖
      = ‖∫ ω, (∫ x, f x ∂m k ω - ∫ x, f x ∂ρ) ∂P k‖ := by
        rw [integral_sub h (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ _ := norm_integral_le_integral_norm _

end MeasureTheory
