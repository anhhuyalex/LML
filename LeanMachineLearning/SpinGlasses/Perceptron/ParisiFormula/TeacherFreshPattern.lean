/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AffineCompositionInMean
import LeanMachineLearning.ForMathlib.Probability.ReplicaArrayLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPatternImageOverlap
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternRestoration
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherResidualField
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.IndependentLinearForms
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SplitIndependentEnergyTerms
import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableLogIntegralExp
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LipschitzInMean
import LeanMachineLearning.SpinGlasses.Basic

/-!
# The free energy of a fresh pattern in the presence of a teacher

Let `s` be the limit in probability of the overlap of the configurations `σ` with the teacher `τ`.
The residual field `g(σ)` of a pattern is the part of the field of `σ` that is orthogonal to the
field `z` of the teacher, with the variance `1`. The covariance of `g(σ)` and `g(σ')` is
asymptotically `(R - s²) / (1 - s²)`, where `R` is the overlap of `σ` and `σ'`. So the mean free
energy of one more pattern, whose energy depends on `g(σ)` and on a random type, has a limit that is
given by the image of the quantile path of the overlaps under `x ↦ (x - s²) / (1 - s²)`.

If all configurations have the same overlap `s` with the teacher, the field of `σ` is
`s z + √(1 - s²) g(σ)`, and the type contains `z`. In the application to the upper bound this holds
only up to a set with a small Gibbs mass, and `s` depends on `N`.

## Main results

* `SpinGlasses.tendsto_overlap_sub_mul_div_sub`: the covariance of `g` is asymptotically a function
  of the overlap.
* `SpinGlasses.tendsto_integral_log_integral_exp_residualField`: the limit for one energy.
* `SpinGlasses.tendsto_integral_log_integral_exp_typedResidualField`: the limit for a random type.
* `SpinGlasses.tendsto_integral_log_sum_exp_succ_residualField_sub`: the increment of the mean free
  energy for one more pattern, with any additional energy that is independent of the patterns.
* `SpinGlasses.tendsto_integral_log_integral_exp_teacherField`: the case of a fixed overlap with the
  teacher.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set Asymptotics
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The residual fields of the configurations `x` with the spins `spin x`, as functions of a pattern
with a type. The type is the first component of `y`. -/
scoped notation "teacherField[" N ", " τ ", " spin "]" => fun x y =>
  residualField[N, τ, overlap[N, τ, spin x], spin x, Prod.snd y]

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {s : ι → ℝ} {s₀ : ℝ} {S : ι → Type} {A : ι → Type*}
  [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (A i)] {μ : ∀ i, Measure (A i)}
  [∀ i, IsProbabilityMeasure (μ i)] {G : ∀ i, A i → Measure (S i)}
  [∀ i a, IsProbabilityMeasure (G i a)] {spin spin' : ∀ i, S i → Fin (N i) → ℤˣ}
  {τ : ∀ i, Fin (N i) → ℤˣ}

/-- **The covariance of the residual fields is asymptotically a function of the overlap.** Here the
spins `spin' i x` are equal to `spin i x` except on a set whose mean mass tends to zero, and their
overlap with the teacher converges to `s₀` in probability. -/
theorem tendsto_overlap_sub_mul_div_sub (hs₀ : s₀ ^ 2 < 1) (hG : ∀ i, Measurable (G i))
    (hm : ∀ i, MeasurableSet {x | spin' i x ≠ spin i x})
    (hmass : Tendsto (fun i => ∫ a, (G i a).real {x | spin' i x ≠ spin i x} ∂μ i) l (𝓝 0))
    (hτ : ∀ k, Tendsto (fun x : Σ i, ℕ → S i => overlap[N x.1, τ x.1, spin' x.1 (x.2 k)])
      (asymptoticallyLikely l fun i => (μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a)
      (𝓝 s₀)) (k k' : ℕ) : Tendsto (fun x : Σ i, ℕ → S i =>
      (overlap[N x.1, spin' x.1 (x.2 k), spin' x.1 (x.2 k')] -
        overlap[N x.1, τ x.1, spin' x.1 (x.2 k)] * overlap[N x.1, τ x.1, spin' x.1 (x.2 k')]) /
          (√(1 - overlap[N x.1, τ x.1, spin' x.1 (x.2 k)] ^ 2) *
            √(1 - overlap[N x.1, τ x.1, spin' x.1 (x.2 k')] ^ 2)) -
        (overlap[N x.1, spin x.1 (x.2 k), spin x.1 (x.2 k')] - s₀ ^ 2) / (1 - s₀ ^ 2))
      (asymptoticallyLikely l fun i => (μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a)
      (𝓝 0) := by
  have hev := eventually_asymptoticallyLikely_eval_notMem hG hm hmass (T := ℕ)
  refine (tendsto_residual_covariance_sub hs₀ (r := fun x : Σ i, ℕ → S i =>
    overlap[N x.1, spin' x.1 (x.2 k), spin' x.1 (x.2 k')]) (C := 1) (.of_forall fun x =>
      abs_inv_mul_units_dotProduct_le_one (by simp) _ _) (hτ k) (hτ k')).congr' ?_
  filter_upwards [hev k, hev k'] with x h1 h2
  rw [← not_not.1 h1, ← not_not.1 h2]

variable [∀ i, Finite (S i)] [∀ i, MeasurableSingletonClass (S i)]
  {Λ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {Γ : ProbabilityMeasure (ℕ → ℕ → ℝ)} {p : ℝ → ℝ}

/-- **A fresh pattern whose energy depends on the residual field.** Let `G i a` be random
probability measures on finite sets of points `x` with spins `spin i x`. Let the overlaps of the
spins `spin' i x` with the teacher `τ i` be different from `±1` and converge in probability to `s₀`
with `|s₀| < 1`, and let `spin' i x = spin i x` except on a set whose mean mass tends to zero.
Suppose that the laws of the spin overlaps converge to a Ghirlanda–Guerra law with the quantile path
`p`. Then the mean free energy of a fresh pattern converges to the value of the recursion with the
terminal function `h` at the path `max ((p - s₀²) / (1 - s₀²)) 0`. -/
theorem tendsto_integral_log_integral_exp_residualField (hN : ∀ i, N i ≠ 0) (hs₀ : s₀ ^ 2 < 1)
    {h : ℝ → ℝ} (hh : Measurable h) (hO : h =O[⊤] fun x => 1 + |x|) (hG : ∀ i, Measurable (G i))
    (hspin' : ∀ i x, overlap[N i, τ i, spin' i x] ^ 2 < 1)
    (hmass : Tendsto (fun i => ∫ a, (G i a).real {x | spin' i x ≠ spin i x} ∂μ i) l (𝓝 0))
    (hτ : ∀ k, Tendsto (fun x : Σ i, ℕ → S i => overlap[N x.1, τ x.1, spin' x.1 (x.2 k)])
      (asymptoticallyLikely l fun i => (μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a)
      (𝓝 s₀))
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => overlap[N i, spin i (σ k), spin i (σ k')])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ a, ∫ y, Real.log (∫ x, Real.exp
        (h residualField[N i, τ i, overlap[N i, τ i, spin' i x], spin' i x, y]) ∂G i a)
          ∂(Measure.pi fun _ : Fin (N i) => gaussianReal 0 1) ∂μ i) l
      (𝓝 (monotonePathRecursion h 1 fun u => max ((p u - s₀ ^ 2) / (1 - s₀ ^ 2)) 0)) := by
  have hd₀ : 0 < 1 - s₀ ^ 2 := by linarith
  have hq1 (i : ι) (x : S i) := residual_covariance_self (hN i) (hspin' i x) (spin' i x)
  have hcov := tendsto_overlap_sub_mul_div_sub hs₀ hG (fun i => (Set.toFinite _).measurableSet)
    hmass hτ
  have hgm (i : ι) : Measurable (uncurry fun (x : S i) (y : Fin (N i) → ℝ) =>
      residualField[N i, τ i, overlap[N i, τ i, spin' i x], spin' i x, y]) :=
    measurable_from_prod_countable_right fun x => by simp only [uncurry]; fun_prop
  exact tendsto_integral_log_integral_exp_monotonePathRecursion_of_tendsto_sub hh hO hG
    (R := fun i x x' => overlap[N i, spin i x, spin i x'])
    (q := fun i x x' => (overlap[N i, spin' i x, spin' i x'] -
      overlap[N i, τ i, spin' i x] * overlap[N i, τ i, spin' i x']) /
        (√(1 - overlap[N i, τ i, spin' i x] ^ 2) * √(1 - overlap[N i, τ i, spin' i x'] ^ 2)))
    (fun _ => measurable_of_finite _) (fun _ => measurable_of_finite _) hq1
    (κ := fun r => (r - s₀ ^ 2) / (1 - s₀ ^ 2)) (by fun_prop)
    (fun r r' hr => div_le_div_of_nonneg_right (sub_le_sub_right hr _) hd₀.le)
    (div_self hd₀.ne') hcov hgm (fun i => isGaussianProcess_dotProduct_pi_gaussianReal _)
    (fun i x => integral_dotProduct_pi_gaussianReal _)
    (fun i x x' => (integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _).trans
      (residualField_dotProduct (hN i) rfl rfl)) hΛ hlim hΓ hp

/-- **One more pattern with a random type.** In the situation of
`tendsto_integral_log_integral_exp_residualField`, let the energy `u t` of the fresh pattern depend
on a type `t` with the law `ν`. For a teacher the type contains the label noise and the field of the
teacher. The mean free energy converges to the mean of the values of the recursion with the terminal
functions `u t`. -/
theorem tendsto_integral_log_integral_exp_typedResidualField [l.IsCountablyGenerated]
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν] (hN : ∀ i, N i ≠ 0)
    (hs₀ : s₀ ^ 2 < 1)
    {u : Θ → ℝ → ℝ} (hu : Measurable (uncurry u)) {C : ℝ} (hC : ∀ t x, |u t x| ≤ C)
    (hG : ∀ i, Measurable (G i)) (hspin' : ∀ i x, overlap[N i, τ i, spin' i x] ^ 2 < 1)
    (hmass : Tendsto (fun i => ∫ a, (G i a).real {x | spin' i x ≠ spin i x} ∂μ i) l (𝓝 0))
    (hτ : ∀ k, Tendsto (fun x : Σ i, ℕ → S i => overlap[N x.1, τ x.1, spin' x.1 (x.2 k)])
      (asymptoticallyLikely l fun i => (μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a)
      (𝓝 s₀))
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => overlap[N i, spin i (σ k), spin i (σ k')])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ a, ∫ y, Real.log (∫ x, Real.exp
        (u y.1 residualField[N i, τ i, overlap[N i, τ i, spin' i x], spin' i x, y.2]) ∂G i a)
          ∂typedPatternLaw[ν, N i] ∂μ i) l
      (𝓝 (∫ t, monotonePathRecursion (u t) 1
        (fun r => max ((p r - s₀ ^ 2) / (1 - s₀ ^ 2)) 0) ∂ν)) :=
  tendsto_integral_log_integral_exp_prod hG
    (u := fun i x (y : Θ × (Fin (N i) → ℝ)) =>
      u y.1 residualField[N i, τ i, overlap[N i, τ i, spin' i x], spin' i x, y.2])
    (fun i => measurable_from_prod_countable_right fun x => hu.comp (by fun_prop :
      Measurable fun y : Θ × (Fin (N i) → ℝ) =>
        (y.1, residualField[N i, τ i, overlap[N i, τ i, spin' i x], spin' i x, y.2])))
    (fun _ _ _ => hC _ _) (ae_of_all _ fun t =>
      tendsto_integral_log_integral_exp_residualField hN hs₀ (hu.comp measurable_prodMk_left)
        (isBigO_one_add_abs_of_forall_abs_le (hC t)) hG hspin' hmass hτ hΛ hlim hΓ hp)

/-- **The increment of the free energy for one more pattern, in the presence of a teacher.** The
configurations `x` have the spins `spin i x`, whose overlaps with the teacher are different from
`±1`. The energy is the sum of `u t` of the residual fields of `M i` patterns with random types `t`
and of any energy `H i` that is independent of the patterns. If the overlap with the teacher
converges to `s₀` in probability, and the laws of the spin overlaps converge to a Ghirlanda–Guerra
law with the quantile path `p`, then the increment for one more pattern converges to the mean of the
values of the recursion at the path `max ((p - s₀²) / (1 - s₀²)) 0`. -/
theorem tendsto_integral_log_sum_exp_succ_residualField_sub [l.IsCountablyGenerated]
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {S : ι → Type} [∀ i, Fintype (S i)]
    [∀ i, Nonempty (S i)] [∀ i, MeasurableSpace (S i)] [∀ i, DiscreteMeasurableSpace (S i)]
    {spin : ∀ i, S i → Fin (N i) → ℤˣ} (hN : ∀ i, N i ≠ 0) (hs₀ : s₀ ^ 2 < 1) {u : Θ → ℝ → ℝ}
    (hu : Measurable (uncurry u)) {C : ℝ} (hC : ∀ t x, |u t x| ≤ C) {M : ι → ℕ} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {Q : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (Q i)]
    {H : ∀ i, Ω i → S i → ℝ} (hHm : ∀ i x, Measurable fun z => H i z x)
    (hH : ∀ i x, Integrable (fun z => H i z x) (Q i))
    (hspin : ∀ i x, overlap[N i, τ i, spin i x] ^ 2 < 1)
    (hτ : ∀ k, Tendsto (fun x : Σ i, ℕ → S i => overlap[N x.1, τ x.1, spin x.1 (x.2 k)])
      (asymptoticallyLikely l fun i => ((Measure.pi fun _ : Fin (M i) =>
        typedPatternLaw[ν, N i]).prod (Q i)).bind fun b => Measure.infinitePi fun _ : ℕ =>
          typedGibbs[u, Prod.fst, teacherField[N i, τ i, spin i], H i, b]) (𝓝 s₀))
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      (((Measure.pi fun _ : Fin (M i) => typedPatternLaw[ν, N i]).prod (Q i)).bind fun b =>
        Measure.infinitePi fun _ : ℕ =>
          typedGibbs[u, Prod.fst, teacherField[N i, τ i, spin i], H i, b]).map
            fun σ k k' => overlap[N i, spin i (σ k), spin i (σ k')])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i =>
      ∫ b, Real.log (∑ x, Real.exp (∑ a, u (b.1 a).1 residualField[N i, τ i,
          overlap[N i, τ i, spin i x], spin i x, (b.1 a).2] + H i b.2 x))
        ∂((Measure.pi fun _ : Fin (M i + 1) => typedPatternLaw[ν, N i]).prod (Q i)) -
      ∫ b, Real.log (∑ x, Real.exp (∑ a, u (b.1 a).1 residualField[N i, τ i,
          overlap[N i, τ i, spin i x], spin i x, (b.1 a).2] + H i b.2 x))
        ∂((Measure.pi fun _ : Fin (M i) => typedPatternLaw[ν, N i]).prod (Q i))) l
      (𝓝 (∫ t, monotonePathRecursion (u t) 1
        (fun r => max ((p r - s₀ ^ 2) / (1 - s₀ ^ 2)) 0) ∂ν)) := by
  have hgm (i : ι) (x : S i) : Measurable (teacherField[N i, τ i, spin i] x :
      Θ × (Fin (N i) → ℝ) → ℝ) := by fun_prop
  have hGm (i : ι) := measurable_typedGibbs (I := Fin (M i)) (θ := Prod.fst) hu measurable_fst
    (hgm i) (hHm i)
  have (i : ι) (b : (Fin (M i) → Θ × (Fin (N i) → ℝ)) × Ω i) : IsProbabilityMeasure
      typedGibbs[u, Prod.fst, teacherField[N i, τ i, spin i], H i, b] :=
    isProbabilityMeasure_tilted .of_finite
  refine (tendsto_integral_log_integral_exp_typedResidualField (spin := spin) (spin' := spin) hN hs₀
    hu hC hGm hspin (by simpa using tendsto_const_nhds) hτ hΛ hlim hΓ hp).congr fun i => ?_
  exact (integral_log_sum_exp_succ_sub (M i) typedPatternLaw[ν, N i] (Q i)
    (u := fun x y => u y.1 (teacherField[N i, τ i, spin i] x y))
    (fun x => .of_bound (hu.comp (measurable_fst.prodMk (hgm i x))).aestronglyMeasurable C
      (ae_of_all _ fun y => hC _ _)) (hH i)).symm

/-- **A fresh pattern at a fixed overlap with the teacher, for a given field of the teacher.** This
is `tendsto_integral_log_integral_exp_residualField` for the energy `h (s i z + √(1 - (s i)²) g)`,
if all spins `spin' i x` have the overlap `s i` with the teacher and `s i → s₀`. The terminal
function is `y ↦ h (s₀ z + √(1 - s₀²) y)`. -/
private theorem tendsto_integral_log_integral_exp_teacherField_const [l.IsCountablyGenerated]
    (hN : ∀ i, N i ≠ 0) (hs : ∀ i, s i ^ 2 < 1) (hs₀ : s₀ ^ 2 < 1) (hlims : Tendsto s l (𝓝 s₀))
    {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) (z : ℝ)
    (hG : ∀ i, Measurable (G i))
    (hspin' : ∀ i x, overlap[N i, τ i, spin' i x] = s i)
    (hmass : Tendsto (fun i => ∫ a, (G i a).real {x | spin' i x ≠ spin i x} ∂μ i) l (𝓝 0))
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => overlap[N i, spin i (σ k), spin i (σ k')])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ a, ∫ y, Real.log (∫ x, Real.exp (h (s i * z +
        (patternField[N i, spin' i x, y] - s i * patternField[N i, τ i, y]))) ∂G i a)
          ∂(Measure.pi fun _ : Fin (N i) => gaussianReal 0 1) ∂μ i) l
      (𝓝 (monotonePathRecursion (fun y => h (s₀ * z + √(1 - s₀ ^ 2) * y)) 1
        fun u => max ((p u - s₀ ^ 2) / (1 - s₀ ^ 2)) 0)) := by
  have hbase := tendsto_integral_log_integral_exp_residualField hN hs₀
    (h := fun y => h (s₀ * z + √(1 - s₀ ^ 2) * y)) (hh.comp (by fun_prop))
    (isBigO_one_add_abs_of_forall_abs_le fun _ => hC _) hG
    (fun i x => (hspin' i x).symm ▸ hs i) hmass
    (fun k => (hlims.comp tendsto_fst_asymptoticallyLikely).congr fun x =>
      (hspin' x.1 (x.2 k)).symm) hΛ hlim hΓ hp
  simp only [hspin'] at hbase
  have hlaw (i : ι) (x : S i) : MeasurePreserving
      (fun y => residualField[N i, τ i, s i, spin' i x, y])
      (Measure.pi fun _ : Fin (N i) => gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, map_dotProduct_pi_gaussianReal_of_dotProduct_self
      ((residualField_dotProduct (hN i) (hspin' i x) (hspin' i x)).trans
        (residual_covariance_self (hN i) (hs i) _))⟩
  refine (tendsto_integral_log_integral_exp_comp_of_tendsto_integral_abs_sub hG
    (fun i => measurable_from_prod_countable_right fun x => by simp only [uncurry]; fun_prop) hlaw
    (u := fun i y => h (s i * z + √(1 - s i ^ 2) * y)) (fun i => hh.comp (by fun_prop))
    (hh.comp (by fun_prop)) (fun _ _ => hC _) (fun _ => hC _)
    (tendsto_integral_abs_comp_add_mul_sub_gaussianReal (hlims.mul_const z)
      (tendsto_const_nhds.sub (hlims.pow 2)).sqrt (Real.sqrt_pos.2 (by linarith)).ne' hh hC)
        hbase).congr fun i => ?_
  simp only [sqrt_mul_residualField (hs i)]

/-- **A fresh pattern at a fixed overlap with the teacher** (the mean over the type `θ` and the
field `z` of the teacher). Let all spins `spin' i x` have the overlap `s i` with the teacher, and
let `s i → s₀` with `|s₀| < 1`. Under the other hypotheses of
`tendsto_integral_log_integral_exp_residualField`, the mean free energy converges to the mean of the
values of the recursion with the terminal functions `y ↦ f θ z (s₀ z + √(1 - s₀²) y)`. -/
theorem tendsto_integral_log_integral_exp_teacherField [l.IsCountablyGenerated]
    {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν] (hN : ∀ i, N i ≠ 0)
    (hs : ∀ i, s i ^ 2 < 1)
    (hs₀ : s₀ ^ 2 < 1) (hlims : Tendsto s l (𝓝 s₀)) {f : Θ → ℝ → ℝ → ℝ}
    (hf : Measurable fun q : Θ × ℝ × ℝ => f q.1 q.2.1 q.2.2) {C : ℝ}
    (hC : ∀ θ z x, |f θ z x| ≤ C) (hG : ∀ i, Measurable (G i))
    (hspin' : ∀ i x, overlap[N i, τ i, spin' i x] = s i)
    (hmass : Tendsto (fun i => ∫ a, (G i a).real {x | spin' i x ≠ spin i x} ∂μ i) l (𝓝 0))
    (hΛ : ∀ i, (Λ i : Measure (ℕ → ℕ → ℝ)) =
      ((μ i).bind fun a => Measure.infinitePi fun _ : ℕ => G i a).map
        fun σ k k' => overlap[N i, spin i (σ k), spin i (σ k')])
    (hlim : Tendsto Λ l (𝓝 Γ)) (hΓ : IsGhirlandaGuerraOverlapLaw 1 (Γ : Measure (ℕ → ℕ → ℝ)))
    (hp : IsQuantilePath (Γ : Measure (ℕ → ℕ → ℝ)) p) :
    Tendsto (fun i => ∫ a, ∫ y, Real.log (∫ x, Real.exp (f y.1.1 y.1.2 (s i * y.1.2 +
        (patternField[N i, spin' i x, y.2] - s i * patternField[N i, τ i, y.2]))) ∂G i a)
          ∂typedPatternLaw[ν.prod (gaussianReal 0 1), N i] ∂μ i) l
      (𝓝 (∫ θ, monotonePathRecursion (fun y => f θ.1 θ.2 (s₀ * θ.2 + √(1 - s₀ ^ 2) * y)) 1
        (fun u => max ((p u - s₀ ^ 2) / (1 - s₀ ^ 2)) 0) ∂ν.prod (gaussianReal 0 1))) :=
  tendsto_integral_log_integral_exp_prod hG
    (u := fun i x (y : (Θ × ℝ) × (Fin (N i) → ℝ)) => f y.1.1 y.1.2 (s i * y.1.2 +
      (patternField[N i, spin' i x, y.2] - s i * patternField[N i, τ i, y.2])))
    (fun i => measurable_from_prod_countable_right fun x => hf.comp (by fun_prop :
      Measurable fun y : (Θ × ℝ) × (Fin (N i) → ℝ) => (y.1.1, y.1.2, s i * y.1.2 +
        (patternField[N i, spin' i x, y.2] - s i * patternField[N i, τ i, y.2]))))
    (fun _ _ _ => hC _ _ _) (ae_of_all _ fun θ =>
      tendsto_integral_log_integral_exp_teacherField_const hN hs hs₀ hlims (h := f θ.1 θ.2)
        (hf.comp (by fun_prop : Measurable fun x : ℝ => (θ.1, θ.2, x))) (hC _ _) θ.2 hG hspin'
        hmass hΛ hlim hΓ hp)

end SpinGlasses
