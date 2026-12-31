/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedMeasurable
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# Tilted chains

Let `y 0, …, y (n - 1)` be independent random variables and let
`X j = ∑ i < j, A i (y i)` be the position of a walk after `j` steps. Let `V 0, …, V n` be functions
of the position with `V j x = logMeanExp (fun z => V (j + 1) (x + A j z)) (ν j) (ζ j)`: this is a
recursion of Parisi type with the weights `ζ j`. The tilted chain is the walk under the law of the
steps with the density
`exp (∑ i < n, ζ i (V (i + 1) (X (i + 1)) - V i (X i)))`.
The recursion says exactly that every factor of this density has the conditional mean `1`. So the
chain is Markov, and its step from the position `x` at the time `j` has the law `ν j` tilted by
`ζ j V (j + 1) (x + A j z)`.

No property of the laws of the steps is used, except that the exponential means are finite. For
Gaussian steps this is the chain of the Parisi formula: two replicas of a spin system whose paths
separate at the level `j` are independent given `X j`.

## Main definitions

* `ProbabilityTheory.tiltedChainPosition`: the position `X j`.
* `ProbabilityTheory.tiltedChainLogDensity`: the logarithm of the density of the first `j` steps.

## Main results

* `MeasureTheory.integral_tilted_add_eq_integral_integral_update`: a factor of a density with
  conditional mean `1` in one coordinate changes only the law of this coordinate.
* `ProbabilityTheory.integral_tilted_tiltedChainLogDensity_eq_of_dependsOn`: the law of the first
  `j` steps does not depend on the length of the chain.
* `ProbabilityTheory.integral_tiltedChain_step`: the Markov property.
* `ProbabilityTheory.exists_logMeanExp_recursion`: a recursion of Parisi type has a solution with
  any given last function.
-/

@[expose] public section

open MeasureTheory Filter Function

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → Type*} [∀ i, MeasurableSpace (T i)]
  {ν : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (ν i)] {i : ι} {Φ W : (∀ i, T i) → ℝ}

/-- **A factor of a density with conditional mean `1`,** integrability: if `Φ` does not depend on
the coordinate `i` and the mean of `exp W` over this coordinate is `1`, then `exp (Φ + W)` is
integrable whenever `exp Φ` is. -/
theorem integrable_exp_add_of_integral_update_eq_one (hΦm : Measurable Φ) (hWm : Measurable W)
    (hΦ : ∀ y z, Φ (update y i z) = Φ y)
    (hW : ∀ y, ∫ z, Real.exp (W (update y i z)) ∂ν i = 1)
    (hi : Integrable (fun y => Real.exp (Φ y)) (Measure.pi ν)) :
    Integrable (fun y => Real.exp (Φ y + W y)) (Measure.pi ν) := by
  have hmp := TauCeti.measurePreserving_update_prod_pi ν i
  have hm : Measurable fun y => Real.exp (Φ y + W y) := by fun_prop
  refine (hmp.integrable_comp hm.aestronglyMeasurable).1 ?_
  refine (integrable_prod_iff (hm.comp hmp.measurable).aestronglyMeasurable).2
    ⟨.of_forall fun y => ?_, ?_⟩
  · simpa only [comp_apply, Real.exp_add, hΦ] using
      (integrable_of_integral_eq_one (hW y)).const_mul (Real.exp (Φ y))
  · simpa only [comp_apply, Real.exp_add, hΦ, norm_mul, Real.norm_eq_abs, Real.abs_exp,
      integral_const_mul, hW, mul_one] using hi

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem integral_exp_add_smul_eq (hΦm : Measurable Φ) (hWm : Measurable W)
    (hΦ : ∀ y z, Φ (update y i z) = Φ y)
    (hW : ∀ y, ∫ z, Real.exp (W (update y i z)) ∂ν i = 1)
    (hi : Integrable (fun y => Real.exp (Φ y)) (Measure.pi ν)) {H : (∀ i, T i) → F}
    (hH : StronglyMeasurable H) {C : ℝ} (hC : ∀ y, ‖H y‖ ≤ C) :
    ∫ y, Real.exp (Φ y + W y) • H y ∂Measure.pi ν = ∫ y, Real.exp (Φ y) •
      ∫ z, H (update y i z) ∂(ν i).tilted (fun z => W (update y i z)) ∂Measure.pi ν := by
  have hmp := TauCeti.measurePreserving_update_prod_pi ν i
  have hint : Integrable (fun y => Real.exp (Φ y + W y) • H y) (Measure.pi ν) :=
    (integrable_exp_add_of_integral_update_eq_one hΦm hWm hΦ hW hi).smul_bdd C
      hH.aestronglyMeasurable (ae_of_all _ hC)
  have hint' : Integrable (fun q : (∀ j, T j) × T i => Real.exp (Φ (update q.1 i q.2) +
      W (update q.1 i q.2)) • H (update q.1 i q.2)) ((Measure.pi ν).prod (ν i)) :=
    (hmp.integrable_comp hint.aestronglyMeasurable).2 hint
  rw [← hmp.integral_comp_of_aestronglyMeasurable hint.aestronglyMeasurable,
    integral_prod _ hint']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hΦ, Real.exp_add, mul_smul, integral_smul, integral_tilted, hW, div_one]

/-- A factor of a density with conditional mean `1` in one coordinate does not change the total
mass. -/
theorem integral_exp_add_eq_of_integral_update_eq_one (hΦm : Measurable Φ) (hWm : Measurable W)
    (hΦ : ∀ y z, Φ (update y i z) = Φ y)
    (hW : ∀ y, ∫ z, Real.exp (W (update y i z)) ∂ν i = 1)
    (hi : Integrable (fun y => Real.exp (Φ y)) (Measure.pi ν)) :
    ∫ y, Real.exp (Φ y + W y) ∂Measure.pi ν = ∫ y, Real.exp (Φ y) ∂Measure.pi ν := by
  have hP (y : ∀ i, T i) := isProbabilityMeasure_tilted (integrable_of_integral_eq_one (hW y))
  simpa using integral_exp_add_smul_eq hΦm hWm hΦ hW hi (H := fun _ => (1 : ℝ))
    stronglyMeasurable_const (fun _ => norm_one.le)

/-- **A factor of a density with conditional mean `1` changes only the law of one coordinate.** Let
`Φ` not depend on the coordinate `i`, and let the mean of `exp W` over this coordinate be `1`. Then
the mean of a bounded function `H` under the product measure tilted by `Φ + W` is computed in two
steps: first the mean over the coordinate `i`, for its law tilted by `W`, and then the mean over the
product measure tilted by `Φ`. -/
theorem integral_tilted_add_eq_integral_integral_update (hΦm : Measurable Φ) (hWm : Measurable W)
    (hΦ : ∀ y z, Φ (update y i z) = Φ y)
    (hW : ∀ y, ∫ z, Real.exp (W (update y i z)) ∂ν i = 1)
    (hi : Integrable (fun y => Real.exp (Φ y)) (Measure.pi ν)) {H : (∀ i, T i) → F}
    (hH : StronglyMeasurable H) {C : ℝ} (hC : ∀ y, ‖H y‖ ≤ C) :
    ∫ y, H y ∂(Measure.pi ν).tilted (fun y => Φ y + W y) =
      ∫ y, ∫ z, H (update y i z) ∂(ν i).tilted (fun z => W (update y i z))
        ∂(Measure.pi ν).tilted Φ := by
  rw [integral_tilted_eq_inv_smul, integral_tilted_eq_inv_smul,
    integral_exp_add_smul_eq hΦm hWm hΦ hW hi hH hC,
    integral_exp_add_eq_of_integral_update_eq_one hΦm hWm hΦ hW hi]

end MeasureTheory

namespace ProbabilityTheory

variable {n : ℕ} {T : Fin n → Type*} {E : Type*} [AddCommMonoid E]

/-- **The position of a walk** after `j` of its `n` steps `A i (y i)`, starting at `0`. -/
def tiltedChainPosition (A : ∀ i, T i → E) (j : ℕ) (y : ∀ i, T i) : E :=
  ∑ i : Fin n with i.val < j, A i (y i)

theorem tiltedChainPosition_def (A : ∀ i, T i → E) (j : ℕ) (y : ∀ i, T i) :
    tiltedChainPosition A j y = ∑ i : Fin n with i.val < j, A i (y i) := rfl

/-- **The logarithm of the density of the first `j` steps of a tilted chain,** for the functions
`V i` of the position and the weights `ζ i`. -/
noncomputable def tiltedChainLogDensity (A : ∀ i, T i → E) (ζ : ℕ → ℝ) (V : ℕ → E → ℝ) (j : ℕ)
    (y : ∀ i, T i) : ℝ :=
  ∑ i : Fin n with i.val < j, ζ i * (V (i + 1) (tiltedChainPosition A (i + 1) y) -
    V i (tiltedChainPosition A i y))

theorem tiltedChainLogDensity_def (A : ∀ i, T i → E) (ζ : ℕ → ℝ) (V : ℕ → E → ℝ) (j : ℕ)
    (y : ∀ i, T i) : tiltedChainLogDensity A ζ V j y =
      ∑ i : Fin n with i.val < j, ζ i * (V (i + 1) (tiltedChainPosition A (i + 1) y) -
        V i (tiltedChainPosition A i y)) := rfl

/-- A sum over the first `j + 1` elements of `Fin n`. -/
private theorem sum_filter_val_lt_succ {M : Type*} [AddCommMonoid M] (f : Fin n → M) (j : Fin n) :
    ∑ i : Fin n with i.val < j.val + 1, f i = ∑ i : Fin n with i.val < j.val, f i + f j := by
  have h : Finset.univ.filter (fun i : Fin n => i.val < j.val + 1) =
      insert j (Finset.univ.filter fun i => i.val < j.val) := by
    ext i
    simp [Fin.ext_iff]
    omega
  rw [h, Finset.sum_insert (by simp), add_comm]

variable (A : ∀ i, T i → E) (ζ : ℕ → ℝ) (V : ℕ → E → ℝ)

@[simp]
theorem tiltedChainPosition_zero (y : ∀ i, T i) : tiltedChainPosition A 0 y = 0 := by
  simp [tiltedChainPosition_def]

theorem tiltedChainPosition_succ (j : Fin n) (y : ∀ i, T i) :
    tiltedChainPosition A (j + 1) y = tiltedChainPosition A j y + A j (y j) :=
  sum_filter_val_lt_succ _ j

@[simp]
theorem tiltedChainLogDensity_zero (y : ∀ i, T i) : tiltedChainLogDensity A ζ V 0 y = 0 := by
  simp [tiltedChainLogDensity_def]

theorem tiltedChainLogDensity_succ (j : Fin n) (y : ∀ i, T i) :
    tiltedChainLogDensity A ζ V (j + 1) y = tiltedChainLogDensity A ζ V j y +
      ζ j * (V (j + 1) (tiltedChainPosition A (j + 1) y) - V j (tiltedChainPosition A j y)) :=
  sum_filter_val_lt_succ _ j

/-- The position after `j` steps depends only on these steps. -/
theorem dependsOn_tiltedChainPosition (j : ℕ) :
    DependsOn (tiltedChainPosition A j) {i | i.val < j} := fun _ _ h =>
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_filter_univ i |>.1 hi)]

/-- The density of the first `j` steps depends only on these steps. -/
theorem dependsOn_tiltedChainLogDensity (j : ℕ) :
    DependsOn (tiltedChainLogDensity A ζ V j) {i | i.val < j} := fun x y h => by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i.val < j := (Finset.mem_filter_univ i).1 hi
  rw [dependsOn_tiltedChainPosition A (i + 1) fun k (hk : k.val < i + 1) => h k (by
      simp only [Set.mem_ofPred_eq]; omega),
    dependsOn_tiltedChainPosition A i fun k (hk : k.val < i) => h k (hk.trans hij)]

variable {A} in
/-- The position after `j` steps does not change if a later step is replaced. -/
theorem tiltedChainPosition_update_of_le {j : ℕ} {i : Fin n} (hj : j ≤ i) (y : ∀ i, T i) (z : T i) :
    tiltedChainPosition A j (update y i z) = tiltedChainPosition A j y :=
  dependsOn_tiltedChainPosition A j fun k (hk : k.val < j) =>
    update_of_ne (fun h => by subst h; omega) _ _

variable {A} in
/-- The step `i` moves the position from `X i` to `X i + A i z`. -/
theorem tiltedChainPosition_succ_update (i : Fin n) (y : ∀ i, T i) (z : T i) :
    tiltedChainPosition A (i + 1) (update y i z) = tiltedChainPosition A i y + A i z := by
  rw [tiltedChainPosition_succ, tiltedChainPosition_update_of_le le_rfl, update_self]

variable {A ζ V} in
private theorem tiltedChainLogDensity_update (i : Fin n) (y : ∀ i, T i) (z : T i) :
    tiltedChainLogDensity A ζ V i (update y i z) = tiltedChainLogDensity A ζ V i y :=
  dependsOn_tiltedChainLogDensity A ζ V i fun _ hk =>
    update_of_ne (Fin.ne_of_lt hk) _ _

variable {A ζ V} [∀ i, MeasurableSpace (T i)] [MeasurableSpace E] [MeasurableAdd₂ E]
  {ν : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (ν i)]

@[fun_prop]
theorem measurable_tiltedChainPosition (hA : ∀ i, Measurable (A i)) (j : ℕ) :
    Measurable (tiltedChainPosition A j) :=
  Finset.measurable_fun_sum _ fun _ _ => (hA _).comp (measurable_pi_apply _)

private theorem measurable_logDensity_step (hA : ∀ i, Measurable (A i))
    (hV : ∀ j ≤ n, Measurable (V j)) (i : Fin n) :
    Measurable fun y : ∀ i, T i => ζ i * (V (i + 1) (tiltedChainPosition A (i + 1) y) -
      V i (tiltedChainPosition A i y)) :=
  (((hV _ i.isLt).comp (measurable_tiltedChainPosition hA _)).sub
    ((hV _ i.isLt.le).comp (measurable_tiltedChainPosition hA _))).const_mul _

theorem measurable_tiltedChainLogDensity (hA : ∀ i, Measurable (A i))
    (hV : ∀ j ≤ n, Measurable (V j)) (j : ℕ) : Measurable (tiltedChainLogDensity A ζ V j) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_logDensity_step hA hV i

section Chain

variable (hA : ∀ i, Measurable (A i)) (hVm : ∀ j ≤ n, Measurable (V j))
  (hi : ∀ (i : Fin n) x, Integrable (fun z => Real.exp (ζ i * V (i + 1) (x + A i z))) (ν i))
  (hV : ∀ (i : Fin n) x, V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i))

include hi hV in
omit [MeasurableSpace E] [MeasurableAdd₂ E] in
/-- The recursion says that the conditional mean of a factor of the density is `1`. -/
private theorem integral_exp_step_eq_one (i : Fin n) (y : ∀ i, T i) :
    ∫ z, Real.exp (ζ i * (V (i + 1) (tiltedChainPosition A (i + 1) (update y i z)) -
      V i (tiltedChainPosition A i (update y i z)))) ∂ν i = 1 := by
  have h := exp_mul_logMeanExp (hi i (tiltedChainPosition A i y))
  rw [← hV] at h
  simp only [tiltedChainPosition_succ_update, tiltedChainPosition_update_of_le le_rfl, mul_sub,
    Real.exp_sub, integral_div, ← h]
  exact div_self (Real.exp_pos _).ne'

include hA hVm hi hV in
/-- **The density of the first `j` steps is integrable, and its total mass is `1`.** -/
theorem integrable_and_integral_exp_tiltedChainLogDensity {j : ℕ} (hj : j ≤ n) :
    Integrable (fun y => Real.exp (tiltedChainLogDensity A ζ V j y)) (Measure.pi ν) ∧
      ∫ y, Real.exp (tiltedChainLogDensity A ζ V j y) ∂Measure.pi ν = 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hΦ := tiltedChainLogDensity_update (A := A) (ζ := ζ) (V := V) ⟨j, hj⟩
    have hΦm := measurable_tiltedChainLogDensity (ζ := ζ) hA hVm j
    have hWm := measurable_logDensity_step (ζ := ζ) hA hVm ⟨j, hj⟩
    have hW := integral_exp_step_eq_one hi hV ⟨j, hj⟩
    simp only [tiltedChainLogDensity_succ A ζ V ⟨j, hj⟩]
    exact ⟨integrable_exp_add_of_integral_update_eq_one hΦm hWm hΦ hW h1,
      (integral_exp_add_eq_of_integral_update_eq_one hΦm hWm hΦ hW h1).trans h2⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : (∀ i, T i) → F} {C : ℝ}

include hA hVm hi hV in
private theorem integral_tilted_tiltedChainLogDensity_succ (i : Fin n) (hH : StronglyMeasurable H)
    (hC : ∀ y, ‖H y‖ ≤ C) :
    ∫ y, H y ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V (i + 1)) =
      ∫ y, ∫ z, H (update y i z)
        ∂(ν i).tilted (fun z => ζ i * V (i + 1) (tiltedChainPosition A i y + A i z))
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V i) := by
  have e : tiltedChainLogDensity A ζ V (i + 1) = fun y => tiltedChainLogDensity A ζ V i y +
      ζ i * (V (i + 1) (tiltedChainPosition A (i + 1) y) - V i (tiltedChainPosition A i y)) :=
    funext (tiltedChainLogDensity_succ A ζ V i)
  rw [e, integral_tilted_add_eq_integral_integral_update
    (measurable_tiltedChainLogDensity hA hVm i) (measurable_logDensity_step hA hVm i)
    (tiltedChainLogDensity_update i) (integral_exp_step_eq_one hi hV i)
    (integrable_and_integral_exp_tiltedChainLogDensity hA hVm hi hV i.isLt.le).1 hH hC]
  simp only [tiltedChainPosition_succ_update, tiltedChainPosition_update_of_le le_rfl, mul_sub]
  simp only [sub_eq_add_neg, Measure.tilted_add_const]

include hi in
omit [MeasurableSpace E] [MeasurableAdd₂ E] in
private theorem isProbabilityMeasure_step (i : Fin n) (x : E) :
    IsProbabilityMeasure ((ν i).tilted fun z => ζ i * V (i + 1) (x + A i z)) :=
  isProbabilityMeasure_tilted (hi i x)

include hA hVm hi hV in
/-- **The law of the first `j` steps does not depend on the length of the chain:** if a bounded
function `H` depends only on the first `j` steps, then its mean is the same for the chain of length
`j` and for every longer chain. -/
theorem integral_tilted_tiltedChainLogDensity_eq_of_dependsOn {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ n)
    (hH : StronglyMeasurable H) (hC : ∀ y, ‖H y‖ ≤ C) (hHj : DependsOn H {i | i.val < j}) :
    ∫ y, H y ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V k) =
      ∫ y, H y ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V j) := by
  by_cases hF : CompleteSpace F
  swap
  · simp only [integral_of_not_completeSpace hF]
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hjk ih =>
    have hP (x : E) := isProbabilityMeasure_step hi ⟨k, hk⟩ x
    have hu (y : ∀ i, T i) (z : T ⟨k, hk⟩) : H (update y ⟨k, hk⟩ z) = H y :=
      hHj fun i (hi : i.val < j) => update_of_ne (fun h => by subst h; simp at hi; omega) _ _
    rw [← ih (by omega), integral_tilted_tiltedChainLogDensity_succ hA hVm hi hV ⟨k, hk⟩ hH hC]
    simp only [hu, integral_const, probReal_univ, one_smul]

include hA hVm hi hV in
/-- **The Markov property of a tilted chain.** If a bounded function `H` depends only on the first
`i + 1` steps, then its mean is computed by first taking the mean over the step `i`, for the law
`ν i` tilted by `ζ i V (i + 1) (X i + A i z)`, where `X i` is the position before the step. -/
theorem integral_tiltedChain_step (i : Fin n) (hH : StronglyMeasurable H) (hC : ∀ y, ‖H y‖ ≤ C)
    (hHi : DependsOn H {k | k.val < i.val + 1}) :
    ∫ y, H y ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) =
      ∫ y, ∫ z, H (update y i z)
        ∂(ν i).tilted (fun z => ζ i * V (i + 1) (tiltedChainPosition A i y + A i z))
        ∂(Measure.pi ν).tilted (tiltedChainLogDensity A ζ V n) := by
  rw [integral_tilted_tiltedChainLogDensity_eq_of_dependsOn hA hVm hi hV i.isLt le_rfl hH hC hHi,
    integral_tilted_tiltedChainLogDensity_succ hA hVm hi hV i hH hC]
  refine (integral_tilted_tiltedChainLogDensity_eq_of_dependsOn hA hVm hi hV i.isLt.le le_rfl
    (C := C) ?_ (fun y => ?_) fun y y' h => ?_).symm
  · have h1 : Measurable fun p : (∀ i, T i) × T i => tiltedChainPosition A i p.1 + A i p.2 :=
      ((measurable_tiltedChainPosition hA i).comp measurable_fst).add ((hA i).comp measurable_snd)
    exact stronglyMeasurable_integral_tilted_dep (((hVm _ i.isLt).comp h1).const_mul _)
      (hH.comp_measurable measurable_update')
  · exact norm_integral_tilted_le_of_ae_norm_le (hi i _) (ae_of_all _ fun z => hC _)
  · have h2 (z : T i) : H (update y i z) = H (update y' i z) := hHi fun k hk => by
      rcases eq_or_ne k i with rfl | hki
      · simp
      · rw [update_of_ne hki, update_of_ne hki]
        exact h k (lt_of_le_of_ne (Nat.lt_succ_iff.1 hk) fun h => hki (Fin.ext h))
    simp only [h2, dependsOn_tiltedChainPosition A i h]

end Chain

/-- **A recursion of Parisi type has a solution** for every last function `f`: there are functions
`V 0, …, V n` with `V n = f` and `V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i)`
for `i < n`. -/
theorem exists_logMeanExp_recursion {n : ℕ} {T : Fin n → Type*} [∀ i, MeasurableSpace (T i)]
    {E : Type*} [Add E] (A : ∀ i, T i → E) (ν : ∀ i, Measure (T i)) (ζ : ℕ → ℝ) (f : E → ℝ) :
    ∃ V : ℕ → E → ℝ, V n = f ∧
      ∀ (i : Fin n) x, V i x = logMeanExp (fun z => V (i + 1) (x + A i z)) (ν i) (ζ i) := by
  induction n generalizing ζ with
  | zero => exact ⟨fun _ => f, rfl, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨V, hn, hV⟩ := ih (fun i => A i.succ) (fun i => ν i.succ) fun j => ζ (j + 1)
    exact ⟨fun j => Nat.casesOn j (fun x => logMeanExp (fun z => V 0 (x + A 0 z)) (ν 0) (ζ 0)) V,
      hn, Fin.cases (fun _ => rfl) hV⟩

end ProbabilityTheory
