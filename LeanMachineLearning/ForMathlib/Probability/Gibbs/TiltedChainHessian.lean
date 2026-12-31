/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMean
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LipschitzHessian
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted

/-!
# The second derivatives along a recursion of Parisi type

Let `V 0, …, V n` be functions on a normed space with
`V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i)`, where the steps `A i z` have
exponential moments of every order. If `V n` has a bounded first derivative and a bounded and
Lipschitz second derivative, then so do all the functions `V i`.

In the Parisi formula the second derivative `B i` of `V i` in the field is the response of the
conditional mean of the spins to the field. The conditional covariance `C i` of the spins satisfies
a similar recursion without the weight `ζ i`. This gives `ζ i C i ≤ B i ≤ C i`.

## Main results

* `ProbabilityTheory.exists_hasLipschitzHessian_of_recursion`: the regularity of all levels.
* `ProbabilityTheory.fderiv_recursion_eq`, `ProbabilityTheory.fderiv_fderiv_recursion_eq`: the
  recursions of the derivatives.
* `ProbabilityTheory.fderiv_fderiv_recursion_nonneg`: convexity.
* `ProbabilityTheory.mul_sub_sq_le_fderiv_fderiv_recursion`,
  `ProbabilityTheory.fderiv_fderiv_recursion_le_sub_sq`: the bounds `ζ i C i ≤ B i ≤ C i`.
* `ProbabilityTheory.fderiv_recursion_eq_tiltedChainMean`: the first derivatives are level means.
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

variable {n : ℕ} {T : Fin n → Type*} [∀ i, MeasurableSpace (T i)] {ν : ∀ i, Measure (T i)}
  [∀ i, IsProbabilityMeasure (ν i)] {A : ∀ i, T i → E} {ζ : ℕ → ℝ} {V : ℕ → E → ℝ} {D : ℝ≥0}
  (hA : ∀ i, Measurable (A i))
  (hexp : ∀ i r, Integrable (fun z => Real.exp (r * ‖A i z‖)) (ν i))
  (hV : ∀ (i : Fin n) x, V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i))
  (hn : ∃ D₂ K, HasLipschitzHessian D D₂ K (V n))

include hA hexp in
omit [NormedSpace ℝ E] [∀ i, IsProbabilityMeasure (ν i)] in
private theorem integrable_step (i : Fin n) : Integrable (A i) (ν i) :=
  (hexp i 1).mono' (hA i).aestronglyMeasurable (ae_of_all _ fun z => by
    linarith [Real.add_one_le_exp (1 * ‖A i z‖)])

include hA hexp in
private theorem integrable_of_hasLipschitzHessian {U : E → ℝ} {D₂ K : ℝ≥0}
    (h : HasLipschitzHessian D D₂ K U) (i : Fin n) (t : ℝ) (x : E) :
    Integrable (fun z => U (x + A i z)) (ν i) ∧
      Integrable (fun z => Real.exp (t * U (x + A i z))) (ν i) :=
  ⟨h.lipschitzWith_self.integrable_comp ((integrable_const x).add (integrable_step hA hexp i)),
    h.lipschitzWith_self.integrable_exp_mul_comp_add (hexp i _) (hA i).aestronglyMeasurable x⟩

include hA hexp hV hn in
/-- **All levels of a recursion of Parisi type have bounded derivatives:** if the last function has
a first derivative of norm at most `D` and a bounded and Lipschitz second derivative, then the same
holds for the function of every level, with the same `D`. -/
theorem exists_hasLipschitzHessian_of_recursion {j : ℕ} (hj : j ≤ n) :
    ∃ D₂ K, HasLipschitzHessian D D₂ K (V j) := by
  induction hj using Nat.decreasingInduction with
  | self => exact hn
  | of_succ j hj ih =>
    obtain ⟨D₂, K, h⟩ := ih
    rw [show V j = _ from funext (hV ⟨j, hj⟩)]
    exact h.logMeanExp_comp_add (hA ⟨j, hj⟩).aemeasurable
      (fun _ x => (integrable_of_hasLipschitzHessian hA hexp h _ 0 x).1)
      fun x => (integrable_of_hasLipschitzHessian hA hexp h _ _ x).2

include hA hexp hV hn in
/-- The functions of all levels of a recursion of Parisi type are measurable. -/
theorem measurable_recursion (j : ℕ) (hj : j ≤ n) : Measurable (V j) := by
  obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn hj
  exact h.differentiable.continuous.measurable

include hA hexp hV hn in
/-- The density of a step has a finite integral. -/
theorem integrable_exp_mul_recursion (i : Fin n) (x : E) :
    Integrable (fun z => Real.exp (ζ i * V (i + 1) (x + A i z))) (ν i) := by
  obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn i.isLt
  exact (integrable_of_hasLipschitzHessian hA hexp h i _ x).2

include hA hexp hV hn in
/-- **The first derivative at a level** is the mean of the one at the next level, for the tilted law
of the step. -/
theorem fderiv_recursion_eq (i : Fin n) (x : E) : fderiv ℝ (V i) x =
    ∫ z, fderiv ℝ (V (i + 1)) (x + A i z) ∂(ν i).tilted fun z => ζ i * V (i + 1) (x + A i z) := by
  obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn i.isLt
  rw [show V i = _ from funext (hV i)]
  exact h.fderiv_logMeanExp_comp_add (hA i).aemeasurable
    (fun _ x => (integrable_of_hasLipschitzHessian hA hexp h i 0 x).1)
    (fun x => (integrable_of_hasLipschitzHessian hA hexp h i _ x).2) x

include hA hexp hV hn in
/-- The first derivative at a level in a fixed direction. -/
theorem fderiv_recursion_apply (i : Fin n) (x u : E) : fderiv ℝ (V i) x u =
    ∫ z, fderiv ℝ (V (i + 1)) (x + A i z) u
      ∂(ν i).tilted fun z => ζ i * V (i + 1) (x + A i z) := by
  obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn i.isLt
  have := isProbabilityMeasure_tilted (integrable_exp_mul_recursion hA hexp hV hn i x)
  have i1 : Integrable (fun z => fderiv ℝ (V (i + 1)) (x + A i z))
      ((ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) :=
    .of_bound (h.differentiable_fderiv.continuous.stronglyMeasurable.comp_measurable
      ((hA i).const_add x)).aestronglyMeasurable D (ae_of_all _ fun _ => h.norm_fderiv_le _)
  rw [fderiv_recursion_eq hA hexp hV hn, ContinuousLinearMap.integral_apply i1]

include hA hexp hV hn in
/-- The derivative of a level of the recursion is the level mean of the derivative of the last
function. -/
theorem fderiv_recursion_eq_tiltedChainMean {j : ℕ} (hj : j ≤ n) (x u : E) :
    fderiv ℝ (V j) x u = tiltedChainMean A ν ζ V (fun x => fderiv ℝ (V n) x u) j x :=
  congrFun (eq_tiltedChainMean (g := fun j x => fderiv ℝ (V j) x u) rfl
    (fun i x => fderiv_recursion_apply hA hexp hV hn i x u) hj) x

include hA hexp hV hn in
/-- **The second derivative at a level** is the mean of the one at the next level, for the tilted
law of the step, plus `ζ i` times the covariance of the first derivative at the next level. -/
theorem fderiv_fderiv_recursion_eq (i : Fin n) (x u v : E) : fderiv ℝ (fderiv ℝ (V i)) x u v =
    (∫ z, fderiv ℝ (fderiv ℝ (V (i + 1))) (x + A i z) u v
      ∂(ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) +
      ζ i * ((∫ z, fderiv ℝ (V (i + 1)) (x + A i z) u * fderiv ℝ (V (i + 1)) (x + A i z) v
          ∂(ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) -
        (∫ z, fderiv ℝ (V (i + 1)) (x + A i z) u
          ∂(ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) *
          ∫ z, fderiv ℝ (V (i + 1)) (x + A i z) v
            ∂(ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) := by
  obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn i.isLt
  rw [show V i = _ from funext (hV i)]
  exact h.fderiv_fderiv_logMeanExp_comp_add (hA i).aemeasurable
    (fun _ x => (integrable_of_hasLipschitzHessian hA hexp h i 0 x).1)
    (fun x => (integrable_of_hasLipschitzHessian hA hexp h i _ x).2) x u v

include hA hexp hV hn in
/-- Bounded continuous functions are integrable for the tilted law of a step. -/
private theorem integrable_tilted_step {f : E → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) (i : Fin n) (x : E) : Integrable (fun z => f (x + A i z))
      ((ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) := by
  have := isProbabilityMeasure_tilted (integrable_exp_mul_recursion hA hexp hV hn i x)
  exact .of_bound (hf.comp ((hA i).const_add x)).aestronglyMeasurable C
    (ae_of_all _ fun _ => hC _)

include hA hexp hV hn in
/-- The first derivative in a direction, along a step: it is integrable, its square is integrable,
and the square of the mean is at most the mean of the square. -/
private theorem step_facts (i : Fin n) (x u : E) :
    Integrable (fun z => fderiv ℝ (V (i + 1)) (x + A i z) u ^ 2)
      ((ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) ∧
    Integrable (fun z => fderiv ℝ (fderiv ℝ (V (i + 1))) (x + A i z) u u)
      ((ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) ∧
    fderiv ℝ (V i) x u = (∫ z, fderiv ℝ (V (i + 1)) (x + A i z) u
      ∂(ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) ∧
    fderiv ℝ (V i) x u ^ 2 ≤ ∫ z, fderiv ℝ (V (i + 1)) (x + A i z) u ^ 2
      ∂(ν i).tilted fun z => ζ i * V (i + 1) (x + A i z) := by
  obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn i.isLt
  have := isProbabilityMeasure_tilted (integrable_exp_mul_recursion hA hexp hV hn i x)
  have hc := h.differentiable_fderiv.continuous
  have hb (y : E) : ‖fderiv ℝ (V (i + 1)) y u‖ ≤ D * ‖u‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (h.norm_fderiv_le y) u
  have i2 : Integrable (fun z => fderiv ℝ (V (i + 1)) (x + A i z) u ^ 2)
      ((ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) :=
    integrable_tilted_step hA hexp hV hn (f := fun y => fderiv ℝ (V (i + 1)) y u ^ 2)
      (by fun_prop) (C := (D * ‖u‖) ^ 2) (fun y => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb y) 2) i x
  have e := fderiv_recursion_apply hA hexp hV hn i x u
  have hm := (h.continuous_fderiv_fderiv_apply u u).measurable
  refine ⟨i2, integrable_tilted_step hA hexp hV hn hm
    (h.norm_fderiv_fderiv_apply_le · u u) i x, e, ?_⟩
  rw [e]
  exact sq_integral_le_integral_sq i2

include hA hexp hV hn in
/-- **Convexity along a recursion of Parisi type:** if the last function has a nonnegative second
derivative and the weights are nonnegative, then this holds for the function of every level. -/
theorem fderiv_fderiv_recursion_nonneg (hζ : ∀ i < n, 0 ≤ ζ i)
    (hpos : ∀ x u, 0 ≤ fderiv ℝ (fderiv ℝ (V n)) x u u) {j : ℕ} (hj : j ≤ n) (x u : E) :
    0 ≤ fderiv ℝ (fderiv ℝ (V j)) x u u := by
  induction hj using Nat.decreasingInduction generalizing x with
  | self => exact hpos x u
  | of_succ j hj ih =>
    obtain ⟨-, -, h3, h4⟩ := step_facts hA hexp hV hn ⟨j, hj⟩ x u
    rw [fderiv_fderiv_recursion_eq hA hexp hV hn ⟨j, hj⟩]
    refine add_nonneg (integral_nonneg fun z => ih _) (mul_nonneg (hζ j hj) ?_)
    simp only [← h3, ← pow_two]
    exact sub_nonneg.2 h4

/-! ### Comparison with the conditional covariance -/

variable {S : ℕ → E → ℝ} {u : E} {C : ℝ} (hSm : ∀ j ≤ n, Measurable (S j))
  (hSC : ∀ j ≤ n, ∀ x, |S j x| ≤ C)
  (hS : ∀ (i : Fin n) x, S i x =
    ∫ z, S (i + 1) (x + A i z) ∂(ν i).tilted fun z => ζ i * V (i + 1) (x + A i z))

include hA hexp hV hn hSm hSC hS

/-- **The response is at least the weight times the conditional variance.** Let `S j` be the
conditional second moments, that is, functions with the recursion of the conditional means, and
write `B j` for the second derivative of `V j` in the direction `u`. If
`ζ n (S n - (V n)' ^ 2) ≤ B n`, and if the weights are increasing, then
`ζ j (S j - (V j)' ^ 2) ≤ B j` for every level. -/
theorem mul_sub_sq_le_fderiv_fderiv_recursion (hζ : ∀ i < n, ζ i ≤ ζ (i + 1))
    (hSn : ∀ x, fderiv ℝ (V n) x u ^ 2 ≤ S n x)
    (hle : ∀ x, ζ n * (S n x - fderiv ℝ (V n) x u ^ 2) ≤ fderiv ℝ (fderiv ℝ (V n)) x u u)
    {j : ℕ} (hj : j ≤ n) (x : E) : fderiv ℝ (V j) x u ^ 2 ≤ S j x ∧
      ζ j * (S j x - fderiv ℝ (V j) x u ^ 2) ≤ fderiv ℝ (fderiv ℝ (V j)) x u u := by
  induction hj using Nat.decreasingInduction generalizing x with
  | self => exact ⟨hSn x, hle x⟩
  | of_succ j hj ih =>
    obtain ⟨h1, h2, h3, h4⟩ := step_facts hA hexp hV hn ⟨j, hj⟩ x u
    have i1 := integrable_tilted_step hA hexp hV hn (hSm (j + 1) hj) (hSC (j + 1) hj) ⟨j, hj⟩ x
    have h5 := integral_mono h1 i1 fun z => (ih _).1
    rw [← hS ⟨j, hj⟩] at h5
    refine ⟨h4.trans h5, ?_⟩
    have h6 := integral_mono ((i1.sub h1).const_mul (ζ j)) h2 fun z =>
      (mul_le_mul_of_nonneg_right (hζ j hj) (sub_nonneg.2 (ih _).1)).trans (ih _).2
    simp only [Pi.sub_apply] at h6
    rw [integral_const_mul, integral_sub i1 h1, ← hS ⟨j, hj⟩] at h6
    rw [fderiv_fderiv_recursion_eq hA hexp hV hn ⟨j, hj⟩]
    simp only [← h3, ← pow_two]
    linarith

/-- **The response is at most the conditional variance.** Let `S j` be the conditional second
moments, and write `B j` for the second derivative of `V j` in the direction `u`. If
`B n ≤ S n - (V n)' ^ 2`, and if the weights are at most `1`, then `B j ≤ S j - (V j)' ^ 2` for
every level. -/
theorem fderiv_fderiv_recursion_le_sub_sq (hζ : ∀ i < n, ζ i ≤ 1)
    (hle : ∀ x, fderiv ℝ (fderiv ℝ (V n)) x u u ≤ S n x - fderiv ℝ (V n) x u ^ 2)
    {j : ℕ} (hj : j ≤ n) (x : E) :
    fderiv ℝ (fderiv ℝ (V j)) x u u ≤ S j x - fderiv ℝ (V j) x u ^ 2 := by
  induction hj using Nat.decreasingInduction generalizing x with
  | self => exact hle x
  | of_succ j hj ih =>
    obtain ⟨h1, h2, h3, h4⟩ := step_facts hA hexp hV hn ⟨j, hj⟩ x u
    have i1 := integrable_tilted_step hA hexp hV hn (hSm (j + 1) hj) (hSC (j + 1) hj) ⟨j, hj⟩ x
    have h6 := integral_mono h2 (i1.sub h1) fun z => ih _
    simp only [Pi.sub_apply] at h6
    rw [integral_sub i1 h1, ← hS ⟨j, hj⟩] at h6
    rw [fderiv_fderiv_recursion_eq hA hexp hV hn ⟨j, hj⟩]
    simp only [← h3, ← pow_two]
    have := mul_le_mul_of_nonneg_right (hζ j hj) (sub_nonneg.2 h4)
    linarith

end ProbabilityTheory
