/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryCurvature
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ReplicaSymmetryQuadraticGrowth
import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.GaussianField
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionEvenCurvature
import Mathlib.Probability.Moments.Tilted
import TauCeti.Analysis.Calculus.Deriv.Parity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingOscillation
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EvenActivationInstability

/-!
# Replica symmetry for symmetric hidden units: the exact condition

Let `X` be a bounded symmetric random variable, and let the Ising perceptron have the activation
`f x = log 𝔼 exp (β x X)`. This is a restricted Boltzmann machine whose hidden units are independent
copies of `X`. Suppose that the second derivative of the cumulant generating function of `X`
decreases on `[0, ∞)`, the property of Griffiths, Hurst and Sherman. Put

  `m = 𝔼[X² exp (β² X² / 2)] / 𝔼[exp (β² X² / 2)]`.

A constant path attains the infimum in the variational formula if and only if `α (β² m)² ≤ 1`. In
that case the variational value is the annealed value `α log 𝔼 exp (β² X² / 2)`.

The curvature of every function in the recursion of `f` is largest at `0`, and it is largest for the
weight `1` at all levels (`SpinGlasses.abs_deriv_deriv_parisiRecursion_le_of_even`). There it is
`β²` times the second moment of `X` for the law with the density proportional to
`exp (β² v X² / 2)`, where `v` is the total variance of the levels. This moment increases with `v`,
so `v = 1` gives the bound.

## Main results

* `SpinGlasses.perceptronParisiValue_cgf_of_antitoneOn`: the annealed value.
* `SpinGlasses.exists_const_minimizer_cgf_iff_of_antitoneOn`: the exact condition.
* `SpinGlasses.IsMonotonePath.ae_eq_zero_cgf_of_antitoneOn`: uniqueness of the minimizer.
* `SpinGlasses.hasCurvatureBound_cgf_mul_add_of_variance_tilted_le`: a curvature bound from a bound
  of the tilted variances, for units that need not be symmetric.
* `SpinGlasses.perceptronParisiValue_cgf_of_variance_tilted_le`: the annealed value for symmetric
  units that may be unbounded, from a bound `v` of the variances for all exponential tilts.
* `SpinGlasses.IsMonotonePath.ae_eq_zero_cgf_of_variance_tilted_le`: uniqueness for these units.

## References

* R. S. Ellis, J. L. Monroe, C. M. Newman, *The GHS and other correlation inequalities for a class
  of even ferromagnets*, Communications in Mathematical Physics 46 (1976).
* A. Barra, G. Genovese, P. Sollich, D. Tantari, *Phase diagram of restricted Boltzmann machines and
  generalised Hopfield networks with arbitrary priors*, arXiv:1702.05882, equations (2.3)–(2.5), for
  the condition as a prediction of the replica method.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [NeZero μ] {X : Ω → ℝ}
  {α β B : ℝ}

/-- The data of the constant path `c`, with one interval. -/
local macro "κ[" c:term "]" : term => `(fun p : ℕ => if p = 0 then (0 : ℝ) else $c)

/-- The second moment of `X` for the law with the density proportional to `exp (β² X² / 2)`. -/
local notation "𝔪[" X ", " μ ", " β "]" =>
  ∫ ω, X ω ^ 2 ∂Measure.tilted μ fun ω => β ^ 2 / 2 * X ω ^ 2

omit [IsFiniteMeasure μ] [NeZero μ] in
/-- The activation of a symmetric unit is even. -/
private theorem even_cgf_mul (hsymm : IdentDistrib X (fun ω => -X ω) μ μ) (β : ℝ) :
    (fun x => cgf X μ (β * x)).Even := fun x => by
  dsimp only
  rw [mul_neg, ← cgf_neg]
  simp only [cgf, mgf_congr_identDistrib hsymm]
  rfl

/-- **The curvature for a symmetric unit.** Let `X` be symmetric and bounded, and let the second
derivative of its cumulant generating function decrease on `[0, ∞)`. Every function in the
recursions with a total variance of at most `1` that start from `x ↦ log 𝔼 exp (β x X)` has a second
derivative of absolute value at most `β² 𝔼[X² exp (β² X² / 2)] / 𝔼[exp (β² X² / 2)]`. -/
theorem abs_deriv_deriv_parisiRecursion_cgf_le (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ B)
    (hsymm : IdentDistrib X (fun ω => -X ω) μ μ)
    (hanti : AntitoneOn (deriv (deriv (cgf X μ))) (Ici 0)) {r : ℕ} {ζ δ : ℕ → ℝ}
    (hζ : ∀ p < r, ζ p ∈ Icc (0 : ℝ) 1) (hδ : ∑ p ∈ Finset.range r, δ p ^ 2 ≤ 1) (x : ℝ) :
    |deriv (deriv (parisiRecursion (fun x => cgf X μ (β * x)) r ζ δ)) x| ≤ β ^ 2 * 𝔪[X, μ, β] := by
  have hb' : ∀ᵐ ω ∂μ, X ω ∈ Icc (-B) B := hb.mono fun _ h => abs_le.1 h
  obtain ⟨h1, h2, h3, h4, -⟩ := curvature_cgf_mul_add hX hb' β 0
  simp only [add_zero] at h1 h2 h3 h4
  have hsq : ∀ᵐ ω ∂μ, X ω ^ 2 ∈ Icc 0 (B ^ 2) := hb.mono fun ω h =>
    ⟨sq_nonneg _, sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2⟩
  have heK : (cgf X μ).Even := by simpa only [one_mul] using even_cgf_mul hsymm 1
  have he2 (x : ℝ) : deriv (deriv (cgf X μ)) |x| = deriv (deriv (cgf X μ)) x := by
    rcases abs_choice x with h | h <;> rw [h]
    exact TauCeti.deriv_neg_eq_of_eventually_odd (.of_forall fun z =>
      TauCeti.deriv_neg_eq_neg_of_eventually_even (.of_forall heK))
  have e : deriv (deriv fun x => cgf X μ (β * x)) =
      fun x => β ^ 2 * deriv (deriv (cgf X μ)) (|β| * |x|) := funext fun x => by
    rw [← abs_mul, he2, funext fun x => deriv_comp_mul_left β (cgf X μ) x]
    simp only [smul_eq_mul, deriv_const_mul_field, deriv_comp_mul_left β (deriv (cgf X μ))]
    ring
  refine abs_deriv_deriv_parisiRecursion_le_of_even h1 h2 h3 h4 (even_cgf_mul hsymm β) ?_
    (fun v hv => ?_) δ hζ hδ x
  · intro x hx y hy hxy
    rw [e]
    dsimp only
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
    exact mul_le_mul_of_nonneg_left (hanti (mul_nonneg (abs_nonneg β) hx)
      (mul_nonneg (abs_nonneg β) hy) (mul_le_mul_of_nonneg_left hxy (abs_nonneg β))) (sq_nonneg β)
  · rw [deriv_deriv_log_integral_exp_cgf_gaussianReal hX hb' hsymm]
    refine mul_le_mul_of_nonneg_left (monotone_integral_tilted_mul_self (hX.pow_const 2) hsq ?_)
      (sq_nonneg β)
    rw [mul_pow, Real.sq_sqrt hv.1]
    linarith [mul_le_mul_of_nonneg_left hv.2 (sq_nonneg β)]

/-- **The annealed value for a symmetric unit.** Let `X` be symmetric and bounded, let the second
derivative of its cumulant generating function decrease on `[0, ∞)`, and let `α (β² m)² ≤ 1` for
`m = 𝔼[X² exp (β² X² / 2)] / 𝔼[exp (β² X² / 2)]`. Then the variational value of the Ising perceptron
with the activation `x ↦ log 𝔼 exp (β x X)` is `α log 𝔼 exp (β² X² / 2)`. -/
theorem perceptronParisiValue_cgf_of_antitoneOn (hX : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, |X ω| ≤ B) (hsymm : IdentDistrib X (fun ω => -X ω) μ μ)
    (hanti : AntitoneOn (deriv (deriv (cgf X μ))) (Ici 0)) (hα : 0 ≤ α)
    (hαβ : α * (β ^ 2 * 𝔪[X, μ, β]) ^ 2 ≤ 1) :
    perceptronParisiValue (fun x => cgf X μ (β * x)) α =
      α * Real.log (∫ ω, Real.exp (β ^ 2 / 2 * X ω ^ 2) ∂μ) := by
  have hb' : ∀ᵐ ω ∂μ, X ω ∈ Icc (-B) B := hb.mono fun _ h => abs_le.1 h
  obtain ⟨h1, h2, h3, h4, -⟩ := curvature_cgf_mul_add hX hb' β 0
  simp only [add_zero] at h1 h2 h3 h4
  rw [(HasCurvatureBound.of_abs_deriv_le h1 h2 h3 fun r ζ δ hζ hδ x =>
    abs_deriv_deriv_parisiRecursion_cgf_le hX hb hsymm hanti hζ hδ x).perceptronParisiValue_eq
      (even_cgf_mul hsymm β) hα hαβ]
  have h := integral_exp_cgf_add_mul_gaussianReal hX
    (integrable_exp_mul_add_mul_sq_of_mem_Icc hX hb' 0 (β ^ 2 / 2))
  simp only [zero_add, zero_mul] at h
  rw [h]

/-- **The exact condition for a symmetric unit.** Let `X` be symmetric and bounded, and let the
second derivative of its cumulant generating function decrease on `[0, ∞)`. A constant path attains
the infimum in the variational formula of the Ising perceptron with the activation
`x ↦ log 𝔼 exp (β x X)` if and only if `α (β² m)² ≤ 1`, where
`m = 𝔼[X² exp (β² X² / 2)] / 𝔼[exp (β² X² / 2)]`. -/
theorem exists_const_minimizer_cgf_iff_of_antitoneOn (hX : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, |X ω| ≤ B) (hsymm : IdentDistrib X (fun ω => -X ω) μ μ)
    (hanti : AntitoneOn (deriv (deriv (cgf X μ))) (Ici 0)) (hα : 0 ≤ α) :
    (∃ c ∈ Icc (0 : ℝ) 1, (perceptronParisiValue (fun x => cgf X μ (β * x)) α : EReal) =
      ((α * stepPathRecursion (fun x => cgf X μ (β * x)) 1 1 (fun p => p) κ[c] : ℝ) : EReal) +
        isingEntropy (stepPath 1 (fun p => p) κ[c])) ↔ α * (β ^ 2 * 𝔪[X, μ, β]) ^ 2 ≤ 1 := by
  have hb' : ∀ᵐ ω ∂μ, X ω ∈ Icc (-B) B := hb.mono fun _ h => abs_le.1 h
  obtain ⟨h1, h2, h3, h4, -⟩ := curvature_cgf_mul_add hX hb' β 0
  simp only [add_zero] at h1 h2 h3 h4
  refine ⟨fun ⟨c, hc, h⟩ => ?_, fun h => (HasCurvatureBound.of_abs_deriv_le h1 h2
    h3 fun r ζ δ hζ hδ x => abs_deriv_deriv_parisiRecursion_cgf_le hX hb hsymm hanti hζ hδ
      x).exists_const_minimizer hα h⟩
  by_contra! hlt
  refine (perceptronParisiValue_lt_const_of_even h1.continuous.measurable
    (h1.lipschitzWith_of_abs_deriv_le h2).abs_sub_le_mul_one_add_abs_sub (even_cgf_mul hsymm β) hα
    hc fun _ => ?_).ne h
  have h5 := deriv_deriv_log_integral_exp_cgf_gaussianReal hX hb' hsymm β 1
  simp only [one_mul, mul_one] at h5
  rwa [h5]

/-- **The annealed value is exact only under the condition for a symmetric unit.** Let `X` be
symmetric and bounded, let the second derivative of its cumulant generating function decrease on
`[0, ∞)`, and let `α ≥ 0`. The variational value for the activation `x ↦ log 𝔼 exp (β x X)` is
`α log 𝔼 exp (β² X² / 2)` if and only if `α (β² m)² ≤ 1`, where
`m = 𝔼[X² exp (β² X² / 2)] / 𝔼[exp (β² X² / 2)]`. -/
theorem perceptronParisiValue_cgf_eq_iff_of_antitoneOn (hX : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, |X ω| ≤ B) (hsymm : IdentDistrib X (fun ω => -X ω) μ μ)
    (hanti : AntitoneOn (deriv (deriv (cgf X μ))) (Ici 0)) (hα : 0 ≤ α) :
    perceptronParisiValue (fun x => cgf X μ (β * x)) α =
      α * Real.log (∫ ω, Real.exp (β ^ 2 / 2 * X ω ^ 2) ∂μ) ↔
        α * (β ^ 2 * 𝔪[X, μ, β]) ^ 2 ≤ 1 := by
  refine ⟨fun h => ?_, perceptronParisiValue_cgf_of_antitoneOn hX hb hsymm hanti hα⟩
  refine (exists_const_minimizer_cgf_iff_of_antitoneOn hX hb hsymm hanti hα).1
    ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  have h1 := integral_exp_cgf_add_mul_gaussianReal hX
    (integrable_exp_mul_add_mul_sq_of_mem_Icc hX (hb.mono fun _ h => abs_le.1 h) 0 (β ^ 2 / 2))
  simp only [zero_add, zero_mul] at h1
  simp only [ite_self, stepPath_const_zero, isingEntropy_zero, add_zero,
    stepPathRecursion_zero_path]
  rw [h, h1]

/-- **Uniqueness for a symmetric unit.** In the setting of
`SpinGlasses.exists_const_minimizer_cgf_iff_of_antitoneOn`, let `α (β² m)² < 1`. The constant path
`0` is the only monotone path that attains the infimum in the variational formula. -/
theorem IsMonotonePath.ae_eq_zero_cgf_of_antitoneOn (hX : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, |X ω| ≤ B) (hsymm : IdentDistrib X (fun ω => -X ω) μ μ)
    (hanti : AntitoneOn (deriv (deriv (cgf X μ))) (Ici 0)) (hα : 0 ≤ α)
    (hαβ : α * (β ^ 2 * 𝔪[X, μ, β]) ^ 2 < 1) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q)
    (hqP : ((α * monotonePathRecursion (fun x => cgf X μ (β * x)) 1 q : ℝ) : EReal) +
      isingEntropy q = perceptronParisiValue (fun x => cgf X μ (β * x)) α) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = 0 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := curvature_cgf_mul_add hX (hb.mono fun _ h => abs_le.1 h) β 0
  simp only [add_zero] at h1 h2 h3 h4
  exact (HasCurvatureBound.of_abs_deriv_le h1 h2 h3 fun r ζ δ hζ hδ x =>
    abs_deriv_deriv_parisiRecursion_cgf_le hX hb hsymm hanti hζ hδ x).ae_eq_zero
      (even_cgf_mul hsymm β) hα hαβ hq hqP

/-! ### Units with bounded tilted variances -/

omit [IsFiniteMeasure μ] [NeZero μ] in
/-- **The curvature bound from the tilted variances.** Let `X` have all exponential moments, and let
its variance be at most `v` for all exponential tilts. If `β² v < 1`, then `β² v / (1 - β² v)` is a
curvature bound for the activation `x ↦ log 𝔼 exp ((β x + b) X)`. The variable `X` may be unbounded,
and it need not be symmetric. By `HasCurvatureBound.exists_const_minimizer`, a constant path attains
the infimum in the variational formula if `α (β² v / (1 - β² v))² ≤ 1`. -/
theorem hasCurvatureBound_cgf_mul_add_of_variance_tilted_le {v : ℝ}
    (hset : integrableExpSet X μ = univ) (hv : ∀ t, Var[X; μ.tilted fun ω => t * X ω] ≤ v)
    (hβ : β ^ 2 * v < 1) (b : ℝ) :
    HasCurvatureBound (fun x => cgf X μ (β * x + b)) (β ^ 2 * v / (1 - β ^ 2 * v)) := by
  have ht (t : ℝ) : t ∈ interior (integrableExpSet X μ) := by simp [hset]
  have hK (t : ℝ) := analyticAt_cgf (ht t)
  have h (x : ℝ) : HasDerivAt (fun x => β * x + b) β x := by
    simpa using ((hasDerivAt_id x).const_mul β).add_const b
  have h1 (x : ℝ) : HasDerivAt (fun x => cgf X μ (β * x + b)) (deriv (cgf X μ) (β * x + b) * β) x :=
    (hK _).differentiableAt.hasDerivAt.comp x (h x)
  have e1 : (deriv fun x => cgf X μ (β * x + b)) = fun x => deriv (cgf X μ) (β * x + b) * β :=
    funext fun x => (h1 x).deriv
  have h2 (x : ℝ) : HasDerivAt (fun x => deriv (cgf X μ) (β * x + b) * β)
      (deriv (deriv (cgf X μ)) (β * x + b) * β * β) x :=
    ((hK _).deriv.differentiableAt.hasDerivAt.comp x (h x)).mul_const β
  refine .of_abs_deriv_deriv_le (fun x => (h1 x).differentiableAt)
    (e1 ▸ fun x => (h2 x).differentiableAt) (fun x => ?_) hβ
  have hvar := variance_tilted_mul (ht (β * x + b))
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hvar
  have e2 : deriv (deriv (cgf X μ)) (β * x + b) * β * β =
      β ^ 2 * deriv (deriv (cgf X μ)) (β * x + b) := by ring
  rw [e1, (h2 x).deriv, e2, ← hvar]
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg β) (variance_nonneg _ _))]
  exact mul_le_mul_of_nonneg_left (hv _) (sq_nonneg β)

omit [IsFiniteMeasure μ] in
/-- **A Gaussian exponential moment from the tilted variances.** Let `X` have all exponential
moments, and let its variance be at most `v` for all exponential tilts. If `β² v < 1`, then
`exp (b X + β² X² / 2)` is integrable for every `b`. -/
theorem integrable_exp_mul_add_sq_of_variance_tilted_le [SFinite μ] {v : ℝ} (hX : AEMeasurable X μ)
    (hset : integrableExpSet X μ = univ) (hv : ∀ t, Var[X; μ.tilted fun ω => t * X ω] ≤ v)
    (hβ : β ^ 2 * v < 1) (b : ℝ) :
    Integrable (fun ω => Real.exp (b * X ω + β ^ 2 / 2 * X ω ^ 2)) μ := by
  refine integrable_exp_add_mul_sq_of_integrable_exp_cgf hX
    (fun y => (hset.symm ▸ mem_univ _ : b + β * y ∈ integrableExpSet X μ)) ?_
  simpa only [add_comm b] using
    (hasCurvatureBound_cgf_mul_add_of_variance_tilted_le hset hv hβ b).integrable_exp

omit [IsFiniteMeasure μ] in
/-- **The annealed value for a symmetric unit with bounded tilted variances.** Let `X` be symmetric
with all exponential moments, and let its variance be at most `v` for all exponential tilts. If
`β² v < 1` and `α (β² v / (1 - β² v))² ≤ 1`, then the variational value of the Ising perceptron with
the activation `x ↦ log 𝔼 exp (β x X)` is `α log 𝔼 exp (β² X² / 2)`. The variable `X` may be
unbounded. For a standard Gaussian variable `v = 1`, and the condition is then also necessary. -/
theorem perceptronParisiValue_cgf_of_variance_tilted_le [SFinite μ] {v : ℝ} (hX : AEMeasurable X μ)
    (hset : integrableExpSet X μ = univ) (hsymm : IdentDistrib X (fun ω => -X ω) μ μ)
    (hv : ∀ t, Var[X; μ.tilted fun ω => t * X ω] ≤ v) (hβ : β ^ 2 * v < 1) (hα : 0 ≤ α)
    (hαβ : α * (β ^ 2 * v / (1 - β ^ 2 * v)) ^ 2 ≤ 1) :
    perceptronParisiValue (fun x => cgf X μ (β * x)) α =
      α * Real.log (∫ ω, Real.exp (β ^ 2 / 2 * X ω ^ 2) ∂μ) := by
  have hf := hasCurvatureBound_cgf_mul_add_of_variance_tilted_le hset hv hβ 0
  simp only [add_zero] at hf
  rw [hf.perceptronParisiValue_eq (even_cgf_mul hsymm β) hα hαβ]
  have h := integral_exp_cgf_add_mul_gaussianReal (x := 0) (s := β) hX
    (integrable_exp_mul_add_sq_of_variance_tilted_le hX hset hv hβ 0)
  simp only [zero_mul, zero_add] at h
  rw [h]

omit [IsFiniteMeasure μ] [NeZero μ] in
/-- **Uniqueness of the minimizer for a symmetric unit with bounded tilted variances.** In the
setting of `perceptronParisiValue_cgf_of_variance_tilted_le` let `α (β² v / (1 - β² v))² < 1`. Then
the constant path `0` is the only minimizer of the variational formula, up to null sets. -/
theorem IsMonotonePath.ae_eq_zero_cgf_of_variance_tilted_le {v : ℝ}
    (hset : integrableExpSet X μ = univ) (hsymm : IdentDistrib X (fun ω => -X ω) μ μ)
    (hv : ∀ t, Var[X; μ.tilted fun ω => t * X ω] ≤ v) (hβ : β ^ 2 * v < 1) (hα : 0 ≤ α)
    (hαβ : α * (β ^ 2 * v / (1 - β ^ 2 * v)) ^ 2 < 1) {q : ℝ → ℝ} (hq : IsMonotonePath 1 q)
    (hqP : ((α * monotonePathRecursion (fun x => cgf X μ (β * x)) 1 q : ℝ) : EReal) +
      isingEntropy q = perceptronParisiValue (fun x => cgf X μ (β * x)) α) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = 0 := by
  have hf := hasCurvatureBound_cgf_mul_add_of_variance_tilted_le hset hv hβ 0
  simp only [add_zero] at hf
  exact hf.ae_eq_zero (even_cgf_mul hsymm β) hα hαβ hq hqP

end SpinGlasses
