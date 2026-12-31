/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Convergence of random measures against unbounded functions

Let `m k` be random probability measures and `ρ` a probability measure, with
`E ‖∫ g dm k - ∫ g dρ‖ → 0` for every bounded continuous function `g`. Let `V ≥ 0` be a function
with `E ∫ V dm k ≤ C`. Then the convergence also holds for every continuous function `f` that is
small compared with `V`: for every `ε > 0` there is an `a` with `‖f‖ ≤ a + ε V`. An example is
`V x = |x|` and `f x = log (|x| + c)` for the spectral measures of random matrices.

The proof replaces `f` by its radial retraction to the ball of radius `a`, with an error of at most
`ε V`. The functions take values in a normed space.

## Main declarations

* `MeasureTheory.tendsto_integral_norm_integral_sub_of_le_add_mul`: the convergence in `L¹`.
* `MeasureTheory.tendsto_integral_integral_of_le_add_mul`: the convergence of the means.
-/

@[expose] public section

open Filter Topology

namespace MeasureTheory

variable {K X : Type*} {l : Filter K} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {Ω : K → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
  [∀ k, IsProbabilityMeasure (P k)] {m : ∀ k, Ω k → Measure X}
  [∀ k ω, IsZeroOrProbabilityMeasure (m k ω)] (hm : ∀ k, Measurable (m k)) {V : X → ℝ}
  (hVm : ∀ k, ∀ᵐ ω ∂P k, Integrable V (m k ω))
  (hVP : ∀ k, Integrable (fun ω => ∫ x, V x ∂m k ω) (P k))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopologyEither X E]
  {f : X → E} (hf : Continuous f) (hfV : ∀ ε > 0, ∃ a, ∀ x, ‖f x‖ ≤ a + ε * V x)

include hm hVm hVP hf hfV

/-- If `‖f‖ ≤ a + V`, then the integral of `f` for a random measure is integrable. -/
theorem integrable_integral_of_le_add_mul (k : K) :
    Integrable (fun ω => ∫ x, f x ∂m k ω) (P k) := by
  obtain ⟨a, ha⟩ := hfV 1 one_pos
  simp only [one_mul] at ha
  refine ((integrable_const |a|).add (hVP k)).mono'
    (StronglyMeasurable.integral_of_measurable (hm k) (f := fun _ => f)
      (hf.stronglyMeasurable.comp_measurable measurable_snd)).aestronglyMeasurable
    ((hVm k).mono fun ω hω => ?_)
  refine (norm_integral_le_of_norm_le ((integrable_const a).add hω)
    (Eventually.of_forall ha)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const a) hω, integral_const, smul_eq_mul]
  refine add_le_add_left ((le_abs_self _).trans ?_) _
  rw [abs_mul, abs_of_nonneg measureReal_nonneg]
  exact mul_le_of_le_one_left (abs_nonneg a) measureReal_le_one

variable {ρ : Measure X} [IsProbabilityMeasure ρ] (hV0 : ∀ x, 0 ≤ V x) (hVρ : Integrable V ρ)
  {C : ℝ} (hC : ∀ᶠ k in l, ∫ ω, ∫ x, V x ∂m k ω ∂P k ≤ C)
  (hlim : ∀ g : X → E, Continuous g → ∀ B, (∀ x, ‖g x‖ ≤ B) →
    Tendsto (fun k => ∫ ω, ‖∫ x, g x ∂m k ω - ∫ x, g x ∂ρ‖ ∂P k) l (𝓝 0))

include hV0 hVρ hC hlim

/-- **Convergence of random measures against unbounded functions.** Suppose that
`E ‖∫ g dm k - ∫ g dρ‖ → 0` for every bounded continuous `g`, and that `E ∫ V dm k` is bounded.
If `f` is continuous and for every `ε > 0` there is an `a` with `‖f‖ ≤ a + ε V`, then
`E ‖∫ f dm k - ∫ f dρ‖ → 0`. -/
theorem tendsto_integral_norm_integral_sub_of_le_add_mul :
    Tendsto (fun k => ∫ ω, ‖∫ x, f x ∂m k ω - ∫ x, f x ∂ρ‖ ∂P k) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun k => ha.trans_le
    (integral_nonneg fun ω => norm_nonneg _), fun δ hδ => ?_⟩
  -- the truncation level for `ε`
  set D := |C| + ∫ x, V x ∂ρ + 1 with hD
  have hV : 0 ≤ ∫ x, V x ∂ρ := integral_nonneg fun x => hV0 x
  have hD0 : 0 < D := by positivity
  obtain ⟨a, ha⟩ := hfV (δ / (2 * D)) (by positivity)
  set ε := δ / (2 * D) with hε
  have hε0 : 0 < ε := by positivity
  let g : X → E := fun x => TauCeti.radialRetraction |a| (f x)
  have hgc : Continuous g := continuous_const.radialRetraction (fun _ => .inr (abs_nonneg a)) hf
  have hgB : ∀ x, ‖g x‖ ≤ |a| := fun x =>
    (TauCeti.norm_radialRetraction (abs_nonneg a) _).trans_le (min_le_right _ _)
  have hfg : ∀ x, ‖f x - g x‖ ≤ ε * V x := fun x => by
    rw [TauCeti.norm_sub_radialRetraction (abs_nonneg a)]
    exact max_le (by linarith [ha x, le_abs_self a]) (mul_nonneg hε0.le (hV0 x))
  have hdiff : ∀ (ν : Measure X) [IsZeroOrProbabilityMeasure ν], Integrable V ν →
      ‖∫ x, f x ∂ν - ∫ x, g x ∂ν‖ ≤ ε * ∫ x, V x ∂ν := fun ν _ hν => by
    have hg : Integrable g ν := .of_bound hgc.aestronglyMeasurable _ (.of_forall hgB)
    have hfg' : Integrable (fun x => f x - g x) ν := (hν.const_mul ε).mono'
      (hf.sub hgc).aestronglyMeasurable (.of_forall hfg)
    have hfν : Integrable f ν := (hfg'.add hg).congr (.of_forall fun x => sub_add_cancel _ _)
    rw [← integral_sub hfν hg, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (f := fun x => f x - g x) (hν.const_mul ε) (.of_forall hfg)
  filter_upwards [hC, (hlim g hgc _ hgB).eventually_lt_const (half_pos hδ)] with k hk hgk
  have hVk : Integrable (fun ω => ε * ∫ x, V x ∂m k ω + ε * ∫ x, V x ∂ρ) (P k) :=
    ((hVP k).const_mul ε).add (integrable_const _)
  have hgi : Integrable (fun ω => ‖∫ x, g x ∂m k ω - ∫ x, g x ∂ρ‖) (P k) :=
    ((integrable_integral_of_le_add_mul hm hVm hVP hgc (fun ε hε => ⟨|a|, fun x => (hgB x).trans
      (le_add_of_nonneg_right (mul_nonneg hε.le (hV0 x)))⟩) k).sub (integrable_const _)).norm
  calc ∫ ω, ‖∫ x, f x ∂m k ω - ∫ x, f x ∂ρ‖ ∂P k
      ≤ ∫ ω, (‖∫ x, g x ∂m k ω - ∫ x, g x ∂ρ‖ + (ε * ∫ x, V x ∂m k ω + ε * ∫ x, V x ∂ρ)) ∂P k :=
        integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
          (hgi.add hVk) ((hVm k).mono fun ω hω => by
            have h1 := dist_triangle4 (∫ x, f x ∂m k ω) (∫ x, g x ∂m k ω) (∫ x, g x ∂ρ)
              (∫ x, f x ∂ρ)
            rw [dist_comm (∫ x, g x ∂ρ)] at h1
            simp only [dist_eq_norm] at h1
            linarith [hdiff (m k ω) hω, hdiff ρ hVρ])
    _ = ∫ ω, ‖∫ x, g x ∂m k ω - ∫ x, g x ∂ρ‖ ∂P k +
          ε * (∫ ω, ∫ x, V x ∂m k ω ∂P k + ∫ x, V x ∂ρ) := by
        have h : ∫ ω, (ε * ∫ x, V x ∂m k ω + ε * ∫ x, V x ∂ρ) ∂P k =
            ε * (∫ ω, ∫ x, V x ∂m k ω ∂P k + ∫ x, V x ∂ρ) := by
          simp [integral_add ((hVP k).const_mul ε) (integrable_const _), integral_const_mul,
            mul_add]
        rw [integral_add hgi hVk, h]
    _ < δ / 2 + ε * D := by
        refine add_lt_add hgk (mul_lt_mul_of_pos_left ?_ hε0)
        linarith [le_abs_self C]
    _ = δ := by rw [hε]; field_simp; ring

/-- The means of the integrals of `f` converge, under the same assumptions. -/
theorem tendsto_integral_integral_of_le_add_mul :
    Tendsto (fun k => ∫ ω, ∫ x, f x ∂m k ω ∂P k) l (𝓝 (∫ x, f x ∂ρ)) := by
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE, tendsto_const_nhds]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
    (tendsto_integral_norm_integral_sub_of_le_add_mul hm hVm hVP hf hfV hV0 hVρ hC hlim))
  have h := integrable_integral_of_le_add_mul hm hVm hVP hf hfV k
  calc ‖∫ ω, ∫ x, f x ∂m k ω ∂P k - ∫ x, f x ∂ρ‖
      = ‖∫ ω, (∫ x, f x ∂m k ω - ∫ x, f x ∂ρ) ∂P k‖ := by
        rw [integral_sub h (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ _ := norm_integral_le_integral_norm _

end MeasureTheory
