/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpLaw
public import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Mean-field flows on the Wasserstein space

Let `b : E → P_p(E) → E` be a drift which is Lipschitz in the position and in the law. The
mean-field equation `X_t' = b (X_t, law X_t)`, for a random variable `X_t` with a finite `p`-moment,
is an ordinary differential equation with a Lipschitz right-hand side in the Banach space `Lᵖ`. The
law of its solution at time `t` depends only on the law at time `0`. This defines a flow on the
Wasserstein space `P_p(E)`, and the solution of the equation depends on the initial law in a
Lipschitz manner. The last statement is Dobrushin's estimate.

The probability space is arbitrary. On a finite set with the uniform measure the mean-field equation
is a system of interacting particles, see
`LeanMachineLearning.ForMathlib.Dynamics.MeanField.PropagationOfChaos`.

## Main definitions

* `MeasureTheory.meanFieldField`: the vector field `X ↦ b (X, law X)` on `Lᵖ(π; E)`.
* `MeasureTheory.meanFieldFlow`: the flow of the mean-field equation on `P_p(E)`.

## Main statements

* `MeasureTheory.law_globalSolution_meanFieldField`: the law of a solution depends only on the law
  of the initial condition.
* `MeasureTheory.lipschitzWith_meanFieldFlow`: Dobrushin's estimate, in every Wasserstein distance
  of exponent `1 ≤ p ≤ ∞`.
* `MeasureTheory.meanFieldFlow_add`: the flow property.
* `MeasureTheory.lipschitzWith_integral_kernel_left`,
  `MeasureTheory.lipschitzWith_integral_kernel_right`: drifts `b x μ = ∫ K x y ∂μ` given by a
  Lipschitz kernel satisfy the hypotheses.

## References

* F. Golse, *On the dynamics of large particle systems in the mean field limit*, arXiv:1301.5494,
  Theorem 1.3.2 (the flow) and Theorem 1.4.3 (Dobrushin's estimate), for a kernel on `ℝᵈ`, `p = 1`.
* R. L. Dobrushin, *Vlasov equations*, Funct. Anal. Appl. 13 (1979), 115–123 (cited through Golse).
-/

@[expose] public section

open ODE TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory

variable {S E : Type*} [MeasurableSpace S] {π : Measure S} [IsProbabilityMeasure π]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {p : ℝ≥0∞}
  {b : E → WassersteinSpace p E → E} {L₁ L₂ : ℝ≥0}

omit [BorelSpace E] [SecondCountableTopology E] in
/-- The random variable `s ↦ b (X s) μ` has a finite `p`-moment if `X` has. -/
theorem memLp_drift (hb : ∀ μ, LipschitzWith L₁ fun x => b x μ) (μ : WassersteinSpace p E)
    (X : Lp E p π) : MemLp (fun s => b (X s) μ) p π := by
  have h : LipschitzWith L₁ fun x => b x μ - b 0 μ := by simpa using (hb μ).sub (.const (b 0 μ))
  have := (h.comp_memLp (by simp) (Lp.memLp X)).add (memLp_const (b 0 μ))
  simpa [Function.comp_def, Pi.add_def] using this

/-- The vector field `X ↦ b (X, law X)` of the mean-field equation, on the space `Lᵖ(π; E)`. -/
noncomputable def meanFieldField (b : E → WassersteinSpace p E → E)
    (hb : ∀ μ, LipschitzWith L₁ fun x => b x μ) (π : Measure S) [IsProbabilityMeasure π]
    (X : Lp E p π) : Lp E p π :=
  (memLp_drift hb (Lp.law X) X).toLp

theorem coeFn_meanFieldField (hb : ∀ μ, LipschitzWith L₁ fun x => b x μ) (X : Lp E p π) :
    meanFieldField b hb π X =ᵐ[π] fun s => b (X s) (Lp.law X) :=
  MemLp.coeFn_toLp _

/-- The mean-field vector field commutes with measure preserving maps. -/
theorem meanFieldField_compMeasurePreserving {S' : Type*} [MeasurableSpace S'] {π' : Measure S'}
    [IsProbabilityMeasure π'] (hb : ∀ μ, LipschitzWith L₁ fun x => b x μ) {f : S' → S}
    (hf : MeasurePreserving f π' π) (X : Lp E p π) :
    meanFieldField b hb π' (Lp.compMeasurePreserving f hf X) =
      Lp.compMeasurePreserving f hf (meanFieldField b hb π X) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_meanFieldField hb (Lp.compMeasurePreserving f hf X),
    Lp.coeFn_compMeasurePreserving X hf,
    Lp.coeFn_compMeasurePreserving (meanFieldField b hb π X) hf,
    hf.quasiMeasurePreserving.ae_eq_comp (coeFn_meanFieldField hb X)] with s h1 h2 h3 h4
  rw [h1, h3, h4, h2, Lp.law_compMeasurePreserving hf]
  rfl

variable [NormedSpace ℝ E] [CompleteSpace E] [Fact (1 ≤ p)]

omit [NormedSpace ℝ E] in
/-- The mean-field vector field is Lipschitz on `Lᵖ`. -/
theorem lipschitzWith_meanFieldField (hb₁ : ∀ μ, LipschitzWith L₁ fun x => b x μ)
    (hb₂ : ∀ x, LipschitzWith L₂ (b x)) (π : Measure S) [IsProbabilityMeasure π] :
    LipschitzWith (L₁ + L₂) (meanFieldField b hb₁ π) := by
  refine .of_dist_le_mul fun X Y => ?_
  set Z : Lp E p π := (memLp_drift hb₁ (Lp.law Y) X).toLp with hZ
  have hZc : Z =ᵐ[π] fun s => b (X s) (Lp.law Y) := MemLp.coeFn_toLp _
  have h1 : dist (meanFieldField b hb₁ π X) Z ≤ L₂ * dist X Y := by
    rw [dist_eq_norm]
    refine (Lp.norm_le_of_ae_bound (C := L₂ * dist X Y) (by positivity) ?_).trans_eq
      (by simp [measureUnivNNReal])
    filter_upwards [Lp.coeFn_sub (meanFieldField b hb₁ π X) Z, coeFn_meanFieldField hb₁ X, hZc]
      with s hs h1 h2
    rw [hs, Pi.sub_apply, h1, h2, ← dist_eq_norm]
    refine ((hb₂ _).dist_le_mul _ _).trans ?_
    gcongr
    simpa using Lp.lipschitzWith_law.dist_le_mul X Y
  have h2 : dist Z (meanFieldField b hb₁ π Y) ≤ L₁ * dist X Y := by
    rw [dist_eq_norm, dist_eq_norm X Y]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub Z (meanFieldField b hb₁ π Y), coeFn_meanFieldField hb₁ Y, hZc,
      Lp.coeFn_sub X Y] with s hs h1 h2 h3
    rw [hs, h3, Pi.sub_apply, Pi.sub_apply, h1, h2, ← dist_eq_norm, ← dist_eq_norm]
    exact (hb₁ _).dist_le_mul _ _
  calc _ ≤ _ := dist_triangle _ Z _
    _ ≤ L₂ * dist X Y + L₁ * dist X Y := add_le_add h1 h2
    _ = _ := by push_cast; ring

/-- The flow of the mean-field equation `X_t' = b (X_t, law X_t)` on the Wasserstein space: the law
at time `t` of the solution whose initial condition has law `μ`. -/
noncomputable def meanFieldFlow (b : E → WassersteinSpace p E → E)
    (hb₁ : ∀ μ, LipschitzWith L₁ fun x => b x μ) (hb₂ : ∀ x, LipschitzWith L₂ (b x)) (t : ℝ)
    (μ : WassersteinSpace p E) : WassersteinSpace p E :=
  Lp.law (globalSolution _ (lipschitzWith_meanFieldField hb₁ hb₂
    ((μ : ProbabilityMeasure E) : Measure E)) μ.idLp t)

variable (hb₁ : ∀ μ, LipschitzWith L₁ fun x => b x μ) (hb₂ : ∀ x, LipschitzWith L₂ (b x))

/-- **Uniqueness in law.** The law at time `t` of a solution of the mean-field equation, on an
arbitrary probability space, is the image of the initial law under the mean-field flow. -/
theorem law_globalSolution_meanFieldField (X : Lp E p π) (t : ℝ) :
    Lp.law (globalSolution _ (lipschitzWith_meanFieldField hb₁ hb₂ π) X t) =
      meanFieldFlow b hb₁ hb₂ t (Lp.law X) := by
  set hX := Lp.measurePreserving_law X
  set Φ := globalSolution _ (lipschitzWith_meanFieldField hb₁ hb₂
    ((Lp.law X : ProbabilityMeasure E) : Measure E)) (Lp.law X).idLp with hΦ
  have hsol : (fun t => Lp.compMeasurePreserving X hX (Φ t)) =
      globalSolution _ (lipschitzWith_meanFieldField hb₁ hb₂ π) X := by
    have h := eq_globalSolution _ (lipschitzWith_meanFieldField hb₁ hb₂ π)
      (γ := fun t => Lp.compMeasurePreserving X hX (Φ t)) fun t => by
        rw [meanFieldField_compMeasurePreserving]
        exact ((Lp.compMeasurePreservingₗᵢ ℝ X hX).toContinuousLinearMap.hasFDerivAt
          (x := Φ t)).comp_hasDerivAt t (hasDerivAt_globalSolution _ _ _ t)
    rw [h]
    congr 1
    rw [hΦ, globalSolution_zero, WassersteinSpace.compMeasurePreserving_idLp]
  rw [← hsol, Lp.law_compMeasurePreserving, meanFieldFlow]

@[simp]
theorem meanFieldFlow_zero (μ : WassersteinSpace p E) : meanFieldFlow b hb₁ hb₂ 0 μ = μ := by
  rw [meanFieldFlow, globalSolution_zero, WassersteinSpace.law_idLp]

/-- The flow property of the mean-field equation. -/
theorem meanFieldFlow_add (t s : ℝ) (μ : WassersteinSpace p E) :
    meanFieldFlow b hb₁ hb₂ (t + s) μ =
      meanFieldFlow b hb₁ hb₂ s (meanFieldFlow b hb₁ hb₂ t μ) := by
  rw [meanFieldFlow, globalSolution_add, law_globalSolution_meanFieldField, ← meanFieldFlow]

/-- The laws of a solution of the mean-field equation are continuous in time. -/
theorem continuous_meanFieldFlow (μ : WassersteinSpace p E) :
    Continuous fun t => meanFieldFlow b hb₁ hb₂ t μ :=
  Lp.lipschitzWith_law.continuous.comp (continuous_globalSolution_apply _ _ _)

/-- **Dobrushin's estimate.** The mean-field flow at time `t` is Lipschitz on the Wasserstein space
with constant `exp ((L₁ + L₂) |t|)`, where `L₁` and `L₂` are the Lipschitz constants of the drift in
the position and in the law. -/
theorem lipschitzWith_meanFieldFlow (t : ℝ) :
    LipschitzWith (Real.exp ((L₁ + L₂) * |t|)).toNNReal (meanFieldFlow b hb₁ hb₂ t) := by
  intro μ ν
  have hK : ((Real.exp ((L₁ + L₂) * |t|)).toNNReal : ℝ≥0∞) ≠ 0 := by
    simpa using Real.exp_pos _
  rw [mul_comm, ← ENNReal.div_le_iff hK ENNReal.coe_ne_top]
  refine WassersteinSpace.le_edist fun π _ X Y hX hY => ?_
  rw [ENNReal.div_le_iff hK ENNReal.coe_ne_top, ← hX, ← hY,
    ← law_globalSolution_meanFieldField hb₁ hb₂, ← law_globalSolution_meanFieldField hb₁ hb₂]
  refine (Lp.lipschitzWith_law _ _).trans ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, ENNReal.ofNNReal_toNNReal,
    ← ENNReal.ofReal_mul dist_nonneg]
  refine ENNReal.ofReal_le_ofReal ((dist_globalSolution_le _ _ _ _ _).trans_eq ?_)
  push_cast
  rfl

section Kernel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : E → E → F}

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The drift given by a Lipschitz interaction kernel is Lipschitz in the position. -/
theorem lipschitzWith_integral_kernel_left (hK₁ : ∀ y, LipschitzWith L₁ fun x => K x y)
    (hK₂ : ∀ x, LipschitzWith L₂ (K x)) (μ : WassersteinSpace p E) :
    LipschitzWith L₁ fun x => ∫ y, K x y ∂((μ : ProbabilityMeasure E) : Measure E) := by
  refine .of_dist_le_mul fun x x' => ?_
  rw [dist_eq_norm, ← integral_sub (μ.integrable_of_lipschitzWith (hK₂ x))
    (μ.integrable_of_lipschitzWith (hK₂ x'))]
  refine (norm_integral_le_of_norm_le_const (C := L₁ * dist x x') (.of_forall fun y => ?_)).trans_eq
    (by simp)
  rw [← dist_eq_norm]
  exact (hK₁ y).dist_le_mul x x'

omit [NormedSpace ℝ E] in
/-- The drift given by a Lipschitz interaction kernel is Lipschitz in the law. -/
theorem lipschitzWith_integral_kernel_right (hK₂ : ∀ x, LipschitzWith L₂ (K x)) (x : E) :
    LipschitzWith L₂ fun μ : WassersteinSpace p E =>
      ∫ y, K x y ∂((μ : ProbabilityMeasure E) : Measure E) :=
  WassersteinSpace.lipschitzWith_integral (hK₂ x)

end Kernel

end MeasureTheory
