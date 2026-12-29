/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# A Gibbs measure with a random energy and one linear parameter

Let `e ω x` be a random energy, `q x` a function of the state, and `κ` a real parameter. The Gibbs
measure at `κ` is the tilt by `e ω - κ q`. Let `F(κ)` be the mean of the logarithm of its partition
function and `S(κ) = 𝔼⟨q⟩` the mean of `q`. Formally `F' = -S`, and `F` is convex. This file proves
the facts which do not need a derivative: `(κ - κ') S(κ) ≤ F(κ') - F(κ)`, with a strict inequality
if `q` is not almost everywhere constant. Hence `S` is strictly decreasing. If `q ≥ 0`, then `⟨q⟩`
is integrable in the disorder as soon as the logarithms of the partition functions are.

## Main results

* `MeasureTheory.integral_tilted_lt_log_integral_exp_add_sub_log_integral_exp`: the strict Gibbs
  variational inequality.
* `ProbabilityTheory.sub_mul_integral_integral_tilted_le` and
  `ProbabilityTheory.sub_mul_integral_integral_tilted_lt`: the integrated derivative.
* `ProbabilityTheory.strictAntiOn_integral_integral_tilted`: `S` is strictly decreasing.
* `ProbabilityTheory.integrable_integral_tilted_of_log_partition`: integrability in the disorder.
-/

@[expose] public section

open Filter

namespace MeasureTheory

/-- **Strict Gibbs variational inequality.** If the perturbation `a` is not almost everywhere
constant, then its tilted average is strictly less than the increment of the logarithm of the
partition function. -/
theorem integral_tilted_lt_log_integral_exp_add_sub_log_integral_exp {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [NeZero μ] {e a : α → ℝ}
    (he : Integrable (fun x => Real.exp (e x)) μ)
    (hea : Integrable (fun x => Real.exp (e x + a x)) μ) (ha : Integrable a (μ.tilted e))
    (hconst : ∀ c : ℝ, ¬ a =ᵐ[μ] fun _ => c) :
    ∫ x, a x ∂(μ.tilted e) <
      Real.log (∫ x, Real.exp (e x + a x) ∂μ) - Real.log (∫ x, Real.exp (e x) ∂μ) := by
  rw [log_integral_exp_add_sub_log_integral_exp he hea]
  have : IsProbabilityMeasure (μ.tilted e) := isProbabilityMeasure_tilted he
  have hexp : Integrable (fun x => Real.exp (a x)) (μ.tilted e) := by
    rw [integrable_tilted_iff he]
    simpa only [smul_eq_mul, ← Real.exp_add] using hea
  rcases strictConvexOn_exp.ae_eq_const_or_map_average_lt Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun x => Set.mem_univ (a x)) ha hexp with h | h
  · exact (hconst _ (absolutelyContinuous_tilted he h)).elim
  · rw [average_eq_integral, average_eq_integral] at h
    exact (Real.lt_log_iff_exp_lt (integral_exp_pos hexp)).2 h

end MeasureTheory

open MeasureTheory

namespace ProbabilityTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} {μ : Measure α}
  [NeZero μ] {e : Ω → α → ℝ} {q : α → ℝ} {κ κ' : ℝ}

/-- **The derivative in the parameter, integrated form:** `(κ - κ') 𝔼⟨q⟩_κ ≤ F(κ') - F(κ)`, where
`F` is the mean of the logarithm of the partition function. Both signs of `κ - κ'` are allowed. -/
theorem sub_mul_integral_integral_tilted_le
    (hκ : ∀ᵐ ω ∂P, Integrable (fun x => Real.exp (e ω x - κ * q x)) μ)
    (hκ' : ∀ᵐ ω ∂P, Integrable (fun x => Real.exp (e ω x - κ' * q x)) μ)
    (hq : ∀ᵐ ω ∂P, Integrable q (μ.tilted fun x => e ω x - κ * q x))
    (hF : Integrable (fun ω => Real.log (∫ x, Real.exp (e ω x - κ * q x) ∂μ)) P)
    (hF' : Integrable (fun ω => Real.log (∫ x, Real.exp (e ω x - κ' * q x) ∂μ)) P)
    (hS : Integrable (fun ω => ∫ x, q x ∂μ.tilted fun x => e ω x - κ * q x) P) :
    (κ - κ') * ∫ ω, ∫ x, q x ∂μ.tilted (fun x => e ω x - κ * q x) ∂P ≤
      (∫ ω, Real.log (∫ x, Real.exp (e ω x - κ' * q x) ∂μ) ∂P) -
        ∫ ω, Real.log (∫ x, Real.exp (e ω x - κ * q x) ∂μ) ∂P := by
  rw [← integral_const_mul, ← integral_sub hF' hF]
  refine integral_mono_ae (hS.const_mul _) (hF'.sub hF) ?_
  filter_upwards [hκ, hκ', hq] with ω h h' hω
  have e1 (x : α) : e ω x - κ * q x + (κ - κ') * q x = e ω x - κ' * q x := by ring
  have h1 := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp h
    (a := fun x => (κ - κ') * q x) (by simpa only [e1] using h') (hω.const_mul _)
  simpa only [e1, integral_const_mul] using h1

/-- The inequality `sub_mul_integral_integral_tilted_le` is strict if `κ ≠ κ'` and `q` is not almost
everywhere constant. -/
theorem sub_mul_integral_integral_tilted_lt [NeZero P] (hne : κ ≠ κ')
    (hκ : ∀ᵐ ω ∂P, Integrable (fun x => Real.exp (e ω x - κ * q x)) μ)
    (hκ' : ∀ᵐ ω ∂P, Integrable (fun x => Real.exp (e ω x - κ' * q x)) μ)
    (hq : ∀ᵐ ω ∂P, Integrable q (μ.tilted fun x => e ω x - κ * q x))
    (hF : Integrable (fun ω => Real.log (∫ x, Real.exp (e ω x - κ * q x) ∂μ)) P)
    (hF' : Integrable (fun ω => Real.log (∫ x, Real.exp (e ω x - κ' * q x) ∂μ)) P)
    (hS : Integrable (fun ω => ∫ x, q x ∂μ.tilted fun x => e ω x - κ * q x) P)
    (hconst : ∀ c : ℝ, ¬ q =ᵐ[μ] fun _ => c) :
    (κ - κ') * ∫ ω, ∫ x, q x ∂μ.tilted (fun x => e ω x - κ * q x) ∂P <
      (∫ ω, Real.log (∫ x, Real.exp (e ω x - κ' * q x) ∂μ) ∂P) -
        ∫ ω, Real.log (∫ x, Real.exp (e ω x - κ * q x) ∂μ) ∂P := by
  have hκ0 : κ - κ' ≠ 0 := sub_ne_zero.2 hne
  rw [← integral_const_mul, ← integral_sub hF' hF]
  have key : ∀ᵐ ω ∂P, (κ - κ') * ∫ x, q x ∂μ.tilted (fun x => e ω x - κ * q x) <
      Real.log (∫ x, Real.exp (e ω x - κ' * q x) ∂μ) -
        Real.log (∫ x, Real.exp (e ω x - κ * q x) ∂μ) := by
    filter_upwards [hκ, hκ', hq] with ω h h' hω
    have e1 (x : α) : e ω x - κ * q x + (κ - κ') * q x = e ω x - κ' * q x := by ring
    have h1 := integral_tilted_lt_log_integral_exp_add_sub_log_integral_exp h
      (a := fun x => (κ - κ') * q x) (by simpa only [e1] using h') (hω.const_mul _)
      fun c hc => hconst ((κ - κ')⁻¹ * c) (hc.mono fun x hx => by
        exact (eq_inv_mul_iff_mul_eq₀ hκ0).2 hx)
    simpa only [e1, integral_const_mul] using h1
  exact integral_lt_integral_of_ae_lt (hS.const_mul _) (hF'.sub hF) key

/-- **The mean of `q` is strictly decreasing in the parameter**, on every set of parameters where
the partition functions are finite and the means exist. -/
theorem strictAntiOn_integral_integral_tilted [NeZero P] {s : Set ℝ}
    (hs : ∀ κ ∈ s, ∀ᵐ ω ∂P, Integrable (fun x => Real.exp (e ω x - κ * q x)) μ)
    (hq : ∀ κ ∈ s, ∀ᵐ ω ∂P, Integrable q (μ.tilted fun x => e ω x - κ * q x))
    (hF : ∀ κ ∈ s, Integrable (fun ω => Real.log (∫ x, Real.exp (e ω x - κ * q x) ∂μ)) P)
    (hS : ∀ κ ∈ s, Integrable (fun ω => ∫ x, q x ∂μ.tilted fun x => e ω x - κ * q x) P)
    (hconst : ∀ c : ℝ, ¬ q =ᵐ[μ] fun _ => c) :
    StrictAntiOn (fun κ => ∫ ω, ∫ x, q x ∂μ.tilted (fun x => e ω x - κ * q x) ∂P) s := by
  intro κ hκ κ' hκ' hlt
  have h1 := sub_mul_integral_integral_tilted_lt hlt.ne (hs κ hκ) (hs κ' hκ') (hq κ hκ) (hF κ hκ)
    (hF κ' hκ') (hS κ hκ) hconst
  have h2 := sub_mul_integral_integral_tilted_lt hlt.ne' (hs κ' hκ') (hs κ hκ) (hq κ' hκ')
    (hF κ' hκ') (hF κ hκ) (hS κ' hκ') hconst
  refine lt_of_mul_lt_mul_left ?_ (sub_pos.2 hlt).le
  linarith only [h1, h2]

/-- **Integrability of a Gibbs average in the disorder.** For `q ≥ 0`, the average `⟨q⟩_κ` is at
most the increment of the logarithm of the partition function from `κ` to a smaller `κ'`, divided by
`κ - κ'`. No bound for the disorder is needed. -/
theorem integrable_integral_tilted_of_log_partition (hlt : κ' < κ) (hq0 : ∀ x, 0 ≤ q x)
    (hm : AEStronglyMeasurable (fun ω => ∫ x, q x ∂μ.tilted fun x => e ω x - κ * q x) P)
    (hκ : ∀ᵐ ω ∂P, Integrable (fun x => Real.exp (e ω x - κ * q x)) μ)
    (hκ' : ∀ᵐ ω ∂P, Integrable (fun x => Real.exp (e ω x - κ' * q x)) μ)
    (hq : ∀ᵐ ω ∂P, Integrable q (μ.tilted fun x => e ω x - κ * q x))
    (hF : Integrable (fun ω => Real.log (∫ x, Real.exp (e ω x - κ * q x) ∂μ)) P)
    (hF' : Integrable (fun ω => Real.log (∫ x, Real.exp (e ω x - κ' * q x) ∂μ)) P) :
    Integrable (fun ω => ∫ x, q x ∂μ.tilted fun x => e ω x - κ * q x) P := by
  refine ((hF'.sub hF).const_mul (κ - κ')⁻¹).mono' hm ?_
  filter_upwards [hκ, hκ', hq] with ω h h' hω
  have e1 (x : α) : e ω x - κ * q x + (κ - κ') * q x = e ω x - κ' * q x := by ring
  have h1 := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp h
    (a := fun x => (κ - κ') * q x) (by simpa only [e1] using h') (hω.const_mul _)
  simp only [e1, integral_const_mul] at h1
  rw [Real.norm_of_nonneg (integral_nonneg hq0), Pi.sub_apply, le_inv_mul_iff₀ (sub_pos.2 hlt)]
  exact h1

end ProbabilityTheory
