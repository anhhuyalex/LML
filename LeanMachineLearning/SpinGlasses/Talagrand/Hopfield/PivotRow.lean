/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.QuadraticFormBound
public import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignExpMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.UniformPatternArray
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The rows of the pattern matrix as independent copies of one random vector

In this chapter the first pattern is identically one and the other entries of the pattern matrix
are independent uniform signs. So the rows are independent copies of the random vector
`pivotRow k₀ e`, where `e` is a uniform sign vector: the entry at `k₀` is replaced by one. This form
is convenient for arguments that integrate over one row at a time.

## Main results

* `SpinGlasses.pivotRow`: the vector with entry one at `k₀` and the signs `e k` elsewhere.
* `SpinGlasses.integral_exp_inner_pivotRow_le`: `𝔼 exp ⟪pivotRow k₀ e, u⟫ ≤ exp (‖u‖ + ‖u‖² / 2)`.
* `SpinGlasses.integral_exp_inner_map_pivotRow_le`: the same for the image of the row under a linear
  contraction.
* `SpinGlasses.integral_comp_pivot_rows_eq`: the mean of a function of the rows is an integral over
  independent uniform sign vectors.
* `SpinGlasses.measureReal_pivot_rows_mem_eq`: the same for the probability of an event.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Section 4.1.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SpinGlasses

variable {Ω ι κ : Type*} [DecidableEq κ]

/-- The row of the pattern matrix with entry one at `k₀` and the signs `e k` in the other places. -/
@[expose] noncomputable def pivotRow (k₀ : κ) (e : κ → ℤˣ) : EuclideanSpace ℝ κ :=
  WithLp.toLp 2 fun k => if k = k₀ then 1 else ((e k : ℤ) : ℝ)

/-- The entries of `pivotRow`. -/
@[simp]
theorem pivotRow_apply (k₀ : κ) (e : κ → ℤˣ) (k : κ) :
    pivotRow k₀ e k = if k = k₀ then 1 else ((e k : ℤ) : ℝ) := rfl

/-- **The exponential moment of a row**, with a bound that does not depend on the number of
patterns. -/
theorem integral_exp_inner_pivotRow_le [Fintype κ] (k₀ : κ) (u : EuclideanSpace ℝ κ) :
    ∫ e, Real.exp ⟪pivotRow k₀ e, u⟫ ∂Measure.pi (fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) ≤
      Real.exp (‖u‖ + ‖u‖ ^ 2 / 2) := by
  have h := integral_pi_uniformOn_exp_sum_mul_le {k₀} (fun _ => 1) (fun k => u k) (by simp)
  calc _ = ∫ e : κ → ℤˣ, Real.exp (∑ k, (if k ∈ ({k₀} : Finset κ) then 1 else ((e k : ℤ) : ℝ)) * u
      k)
        ∂Measure.pi (fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) := by
        simp [PiLp.inner_apply, mul_comm]
    _ ≤ _ := h
    _ ≤ _ := by
        rw [Finset.sum_singleton, EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
        gcongr
        exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le u k₀)

/-- The bound of `integral_exp_inner_pivotRow_le` holds for the image of the row under any linear
contraction. -/
theorem integral_exp_inner_map_pivotRow_le [Fintype κ] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (k₀ : κ) {A : EuclideanSpace ℝ κ →L[ℝ] F}
    (hA : ‖A‖ ≤ 1) (u : F) :
    ∫ e, Real.exp ⟪A (pivotRow k₀ e), u⟫ ∂Measure.pi
        (fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) ≤ Real.exp (‖u‖ + ‖u‖ ^ 2 / 2) := by
  have h := ContinuousLinearMap.norm_adjoint_apply_le_of_opNorm_le_one hA u
  simp only [← ContinuousLinearMap.adjoint_inner_right]
  refine (integral_exp_inner_pivotRow_le k₀ _).trans ?_
  gcongr

omit [DecidableEq κ] in
/-- **A model of the pattern matrix.** On the space of sign arrays with the uniform law, replace the
column `k₀` by one. -/
theorem exists_pivot_array [Fintype ι] [Fintype κ] (k₀ : κ) :
    ∃ ζ : ι × κ → (ι × κ → ℤˣ) → ℤˣ, (∀ i a, ζ (i, k₀) a = 1) ∧
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val)
        (Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ)) ∧
      ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ))
        (Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ)) := by
  classical
  have hcongr : ∀ q : {p : ι × κ // p.2 ≠ k₀},
      (fun a : ι × κ → ℤˣ => if q.val.2 = k₀ then 1 else a q.val) = fun a => a q.val :=
    fun q => funext fun a => ite_eq_right q.property
  refine ⟨fun p a => if p.2 = k₀ then 1 else a p, fun i a => by simp, ?_, fun q => ?_⟩
  · simp only [hcongr]
    exact (iIndepFun_pi (μ := fun _ : ι × κ => uniformOn (Set.univ : Set ℤˣ))
      (X := fun _ => id) fun _ => aemeasurable_id).precomp Subtype.val_injective
  · simp only [hcongr]
    exact (measurePreserving_eval (fun _ : ι × κ => uniformOn (Set.univ : Set ℤˣ)) _).hasLaw

/-- **The rows are independent copies of `pivotRow`.** Let the column `k₀` of the pattern matrix be
one and the other entries independent uniform signs. Then the mean of a function of the rows is its
mean for the rows `pivotRow k₀ (e i)`, where the `e i` are independent uniform sign vectors. -/
theorem integral_comp_pivot_rows_eq {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Fintype ι]
    [Fintype κ] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (ι → EuclideanSpace ℝ κ) → F) :
    ∫ ω, f (fun i => WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ)) ∂P =
      ∫ e, f (fun i => pivotRow k₀ (e i)) ∂Measure.pi fun _ : ι =>
        Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ) := by
  let g : ({p : ι × κ // p.2 ≠ k₀} → ℤˣ) → F := fun y => f fun i => WithLp.toLp 2 fun k =>
    if hk : k = k₀ then 1 else ((y ⟨(i, k), hk⟩ : ℤ) : ℝ)
  have hleft : ∀ ω, f (fun i => WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ)) =
      g fun q => ζ q.val ω := fun ω => by
    refine congrArg f (funext fun i => congrArg _ (funext fun k => ?_))
    by_cases hk : k = k₀
    · simp [hk, hpiv]
    · simp [hk]
  have hright : ∀ a : κ × ι → ℤˣ, f (fun i => pivotRow k₀ fun k => a (k, i)) =
      g fun q => a (q.val.2, q.val.1) := fun a => rfl
  have hinj : Function.Injective fun q : {p : ι × κ // p.2 ≠ k₀} => (q.val.2, q.val.1) :=
    fun p q h => Subtype.ext (Prod.ext (Prod.ext_iff.1 h).2 (Prod.ext_iff.1 h).1)
  have hpi := (iIndepFun_pi (μ := fun _ : κ × ι => uniformOn (Set.univ : Set ℤˣ))
    (X := fun _ => id) fun _ => aemeasurable_id).precomp hinj
  have hpl : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw
      (fun a : κ × ι → ℤˣ => a (q.val.2, q.val.1)) (uniformOn (Set.univ : Set ℤˣ))
      (Measure.pi fun _ : κ × ι => uniformOn (Set.univ : Set ℤˣ)) := fun q =>
    (measurePreserving_eval (fun _ : κ × ι => uniformOn (Set.univ : Set ℤˣ)) _).hasLaw
  rw [← integral_pi_prod_eq_integral_pi_columns fun e : ι → κ → ℤˣ => f fun i => pivotRow k₀ (e i)]
  simp only [hleft, hright]
  exact ((hind.hasLaw_pi hlaw).integral_comp (f := g) .of_discrete).trans
    ((hpi.hasLaw_pi hpl).integral_comp (f := g) .of_discrete).symm

/-- **The law of the rows**, as a statement about events. -/
theorem measureReal_pivot_rows_mem_eq {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [Fintype ι] [Fintype κ] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (S : Set (ι → EuclideanSpace ℝ κ)) :
    P.real {ω | (fun i => WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ)) ∈ S} =
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)).real
        {e | (fun i => pivotRow k₀ (e i)) ∈ S} := by
  have h := integral_comp_pivot_rows_eq k₀ hpiv hind hlaw (S.indicator fun _ => (1 : ℝ))
  have hA := aemeasurable_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  have hS : NullMeasurableSet
      {ω | (fun i => WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ)) ∈ S} P :=
    hA.nullMeasurable (s := {a : ι × κ → ℤˣ |
      (fun i => WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ)) ∈ S}) (Set.toFinite _).measurableSet
  calc _ = ∫ ω, {ω | (fun i => WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ)) ∈ S}.indicator
          (fun _ => (1 : ℝ)) ω ∂P := by rw [integral_indicator₀ hS]; simp
    _ = _ := h
    _ = _ := integral_indicator_one (s := {e : ι → κ → ℤˣ | (fun i => pivotRow k₀ (e i)) ∈ S})
        (Set.toFinite _).measurableSet

end SpinGlasses
