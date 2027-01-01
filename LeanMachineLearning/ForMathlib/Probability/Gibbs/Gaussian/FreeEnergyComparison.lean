/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.InterpolationReplica
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted

/-!
# Comparison of the free energies of two Gaussian fields

Let `X` and `Y` be centered Gaussian fields on a finite set with covariances `A` and `B`, possibly
on different probability spaces, and let `h` be a bias.  If they are realized independently, the
free energy `𝔼 log ∑ₐ exp (· + h)` of `cos s X + sin s Y` has derivative
`sin s cos s 𝔼 ⟨(B - A)(σ¹, σ¹) - (B - A)(σ¹, σ²)⟩_s`, so an upper bound on the bracket bounds the
difference of the two free energies.  The bound may hold at
every pair of configurations or only on average over the interpolating Gibbs measures; the second
form is what Guerra's bound needs, where the bracket is at most a multiple of the negative part
of the overlap.

## Main declarations

* `ProbabilityTheory.integral_log_sum_exp_sub_le_of_forall_integral_le`: the comparison when the
  bracket is at most `e(σ¹, σ²)` and the average of `e` is at most `δ` along the path.  The bias may
  be random, independent of the two fields.
* `ProbabilityTheory.integral_log_sum_exp_sub_le_half_of_covariance`: the case of a constant bound
  `δ`.
* `ProbabilityTheory.integral_log_sum_exp_eq_of_covariance_sub_eq`: the free energy depends only on
  the variances of the increments.
* `ProbabilityTheory.abs_integral_log_sum_exp_sub_le_of_covariance`: if the covariances differ by at
  most `δ`, the free energies differ by at most `δ`.
* `ProbabilityTheory.integral_log_sum_exp_multivariateGaussian_eq`: the free energy is determined by
  the covariance.
* `ProbabilityTheory.abs_integral_log_sum_exp_sub_le_of_covariance_of_bias`: the same for two biases
  that differ by at most `ε`, with the bound `δ + ε`.
* `ProbabilityTheory.abs_integral_log_sum_exp_replicas_sub_le_of_covariance_of_bias`: the same for
  several interacting replicas in one disorder.
* `ProbabilityTheory.integral_log_sum_exp_le_of_covariance_le`: the case `δ = 0`, the smooth form of
  Slepian's inequality used by the Guerra–Toninelli theorem.
* `ProbabilityTheory.integral_log_sum_exp_add_sub_le_half_of_covariance`,
  `ProbabilityTheory.integral_log_sum_exp_add_le_of_covariance_sub_le` and
  `ProbabilityTheory.integral_log_sum_exp_add_le_of_covariance_le`: the superadditive form,
  comparing a field on `α × β` with the independent sum of fields on `α` and on `β`, with a bias
  and an error term, with a bias, and without one.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.2, §3.5.
* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, §1.3.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

section Comparison

variable {α Ω₀ Ω₁ Ω₂ : Type*} [Fintype α] [Nonempty α] [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
  [MeasurableSpace Ω₂] {P₀ : Measure Ω₀} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : α → Ω₁ → ℝ}
  {Y : α → Ω₂ → ℝ} {δ : ℝ}

/-- **Comparison along a rotation of two uncorrelated fields**: the case of
`integral_log_sum_exp_sub_le_of_forall_integral_le` in which `X` and `Y` live on one probability
space and are jointly Gaussian with `𝔼 X(a) Y(b) = 0`. -/
private theorem integral_log_sum_exp_sub_le_of_uncorrelated [IsProbabilityMeasure P₀]
    [MeasurableSpace α] [MeasurableSingletonClass α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : α → Ω → ℝ} (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P = 0) (hY0 : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) {B : Ω₀ → α → ℝ}
    (hB : ∀ a, Integrable (fun η => B η a) P₀) {e : α → α → ℝ}
    (he : ∀ a b, (∫ ω, Y a ω * Y a ω ∂P - ∫ ω, X a ω * X a ω ∂P) -
      (∫ ω, Y a ω * Y b ω ∂P - ∫ ω, X a ω * X b ω ∂P) ≤ e a b)
    (hδ : ∀ s ∈ Set.Icc 0 (Real.pi / 2), ∫ x, ∫ σ, e (σ 0) (σ 1) ∂(Measure.pi fun _ : Fin 2 =>
      Measure.count.tilted fun a => Real.cos s * X a x.2 + Real.sin s * Y a x.2 + B x.1 a)
        ∂(P₀.prod P) ≤ δ) :
    ∫ η, ∫ ω, Real.log (∑ a, Real.exp (Y a ω + B η a)) ∂P ∂P₀ -
      ∫ η, ∫ ω, Real.log (∑ a, Real.exp (X a ω + B η a)) ∂P ∂P₀ ≤ δ / 2 := by
  have := hXY.isProbabilityMeasure
  let d : α → α → ℝ := fun a b => (∫ ω, Y a ω * Y a ω ∂P - ∫ ω, X a ω * X a ω ∂P) -
    (∫ ω, Y a ω * Y b ω ∂P - ∫ ω, X a ω * X b ω ∂P)
  let E : ℝ → Ω₀ × Ω → α → ℝ := fun s x a =>
    Real.cos s * X a x.2 + Real.sin s * Y a x.2 + B x.1 a
  have hE (s : ℝ) (a : α) : Integrable (fun x => E s x a) (P₀.prod P) :=
    ((((hXY.eval (Sum.inl a)).integrable.comp_snd P₀).const_mul _).add
      (((hXY.eval (Sum.inr a)).integrable.comp_snd P₀).const_mul _)).add ((hB a).comp_fst _)
  have hI (s : ℝ) (f : α → α → ℝ) : Integrable (fun x => ∫ σ, f (σ 0) (σ 1)
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E s x))) (P₀.prod P) := by
    obtain ⟨M, hM⟩ := Finite.exists_le fun σ : Fin 2 → α => |f (σ 0) (σ 1)|
    exact (memLp_integral_pi_count_tilted_of_bound 1 _ (fun a => (hE s a).aemeasurable)
      (fun _ (σ : Fin 2 → α) => f (σ 0) (σ 1)) (fun _ => aemeasurable_const) M
        (ae_of_all _ fun _ => hM)).integrable le_rfl
  have key := Real.sub_le_half_of_deriv_le (K := δ)
    (fun s => hasDerivAt_integral_conditional_log_sum_exp_trig P₀ hXY hX0 hY0 h0 B hB s)
    fun s hs => by
      have hsc : 0 ≤ Real.sin s * Real.cos s :=
        (Real.sin_nonneg_and_cos_nonneg_of_mem_Icc hs).elim mul_nonneg
      have hd : ∀ x, ∫ p : α × α, d p.1 p.2 ∂((Measure.count.tilted (E s x)).prod
          (Measure.count.tilted (E s x))) = ∫ σ, d (σ 0) (σ 1)
            ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E s x)) := fun x =>
        (integral_pi_fin_two_eq_integral_prod _ fun p : α × α => d p.1 p.2).symm
      calc _ = Real.sin s * Real.cos s * ∫ x, ∫ σ, d (σ 0) (σ 1)
            ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E s x)) ∂(P₀.prod P) := by
            rw [integral_prod _ (hI s d)]
            simp_rw [← hd, integral_const_mul]
            rfl
        _ ≤ Real.sin s * Real.cos s * δ := by
            refine mul_le_mul_of_nonneg_left (le_trans ?_ (hδ s hs)) hsc
            exact integral_mono (hI s d) (hI s e) fun x =>
              integral_mono Integrable.of_finite Integrable.of_finite fun σ => he _ _
        _ = δ * (Real.sin s * Real.cos s) := mul_comm _ _
  simpa only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero, zero_mul,
    one_mul, zero_add, add_zero] using key

/-- **Comparison of two free energies with an error term.**  Let `X` and `Y` be centered Gaussian
fields on a finite set, on two probability spaces, and let `B η` be a random bias on a third one.
Suppose that `(𝔼 Y(a)² - 𝔼 X(a)²) - (𝔼 Y(a) Y(b) - 𝔼 X(a) X(b)) ≤ e a b` and that, for every
`s ∈ [0, π/2]`, the average of `e(σ¹, σ²)` over two replicas from the Gibbs measure of
`cos s X + sin s Y + B`, on the product of the three spaces, is at most `δ`.  Then
`𝔼 log ∑ₐ exp (Y(a) + B(a)) ≤ 𝔼 log ∑ₐ exp (X(a) + B(a)) + δ / 2`. -/
theorem integral_log_sum_exp_sub_le_of_forall_integral_le [IsProbabilityMeasure P₀]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (hX : HasGaussianLaw (fun ω a => X a ω) P₁) (hY : HasGaussianLaw (fun ω a => Y a ω) P₂)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P₁ = 0) (hY0 : ∀ a, ∫ ω, Y a ω ∂P₂ = 0) {B : Ω₀ → α → ℝ}
    (hB : ∀ a, Integrable (fun η => B η a) P₀) {e : α → α → ℝ}
    (he : ∀ a b, (∫ ω, Y a ω * Y a ω ∂P₂ - ∫ ω, X a ω * X a ω ∂P₁) -
      (∫ ω, Y a ω * Y b ω ∂P₂ - ∫ ω, X a ω * X b ω ∂P₁) ≤ e a b)
    (hδ : ∀ s ∈ Set.Icc 0 (Real.pi / 2), ∫ x, ∫ σ, e (σ 0) (σ 1) ∂(Measure.pi fun _ : Fin 2 =>
      Measure.count.tilted fun a => Real.cos s * X a x.2.1 + Real.sin s * Y a x.2.2 + B x.1 a)
        ∂(P₀.prod (P₁.prod P₂)) ≤ δ) :
    ∫ x, Real.log (∑ a, Real.exp (Y a x.2 + B x.1 a)) ∂(P₀.prod P₂) -
      ∫ x, Real.log (∑ a, Real.exp (X a x.2 + B x.1 a)) ∂(P₀.prod P₁) ≤ δ / 2 := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have hXY : HasGaussianLaw (fun ω s => Sum.elim (fun a (ω : Ω₁ × Ω₂) => X a ω.1)
      (fun a ω => Y a ω.2) s ω) (P₁.prod P₂) := by
    convert hX.sumElim_prod_of_independent hY using 1
    ext ω (a | a) <;> rfl
  have hfst (f : Ω₁ → ℝ) : ∫ ω, f ω.1 ∂(P₁.prod P₂) = ∫ ω, f ω ∂P₁ := by simp [integral_fun_fst]
  have hsnd (f : Ω₂ → ℝ) : ∫ ω, f ω.2 ∂(P₁.prod P₂) = ∫ ω, f ω ∂P₂ := by simp [integral_fun_snd]
  have key := integral_log_sum_exp_sub_le_of_uncorrelated hXY (fun a => (hfst _).trans (hX0 a))
    (fun a => (hsnd _).trans (hY0 a))
    (fun a b => by rw [integral_prod_mul (X a) (Y b), hX0, zero_mul]) hB
    (fun a b => (congrArg₂ _
      (congrArg₂ _ (hsnd fun ω => Y a ω * Y a ω) (hfst fun ω => X a ω * X a ω))
      (congrArg₂ _ (hsnd fun ω => Y a ω * Y b ω) (hfst fun ω => X a ω * X b ω))).trans_le
        (he a b)) hδ
  have hY' := integrable_log_sum_exp (H := fun (x : Ω₀ × Ω₂) a => Y a x.2 + B x.1 a) fun a =>
    ((hY.eval a).integrable.comp_snd P₀).add ((hB a).comp_fst P₂)
  have hX' := integrable_log_sum_exp (H := fun (x : Ω₀ × Ω₁) a => X a x.2 + B x.1 a) fun a =>
    ((hX.eval a).integrable.comp_snd P₀).add ((hB a).comp_fst P₁)
  rw [integral_prod _ hX', integral_prod _ hY']
  refine le_of_eq_of_le (congrArg₂ _ ?_ ?_) key <;>
    refine integral_congr_ae (ae_of_all _ fun η => ?_)
  · exact (hsnd fun ω => Real.log (∑ a, Real.exp (Y a ω + B η a))).symm
  · exact (hfst fun ω => Real.log (∑ a, Real.exp (X a ω + B η a))).symm

/-- **Comparison of two free energies with a constant error.**  Let `X` and `Y` be centered Gaussian
fields on a finite set, possibly on different probability spaces.  If the bracket
`(𝔼 Y(a)² - 𝔼 X(a)²) - (𝔼 Y(a) Y(b) - 𝔼 X(a) X(b))` is at most `δ` for all `a, b`, then the free
energy of `Y` exceeds that of `X` by at most `δ / 2`, for every bias `h`. -/
theorem integral_log_sum_exp_sub_le_half_of_covariance
    (hX : HasGaussianLaw (fun ω a => X a ω) P₁) (hY : HasGaussianLaw (fun ω a => Y a ω) P₂)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P₁ = 0) (hY0 : ∀ a, ∫ ω, Y a ω ∂P₂ = 0)
    (hδ : ∀ a b, (∫ ω, Y a ω * Y a ω ∂P₂ - ∫ ω, X a ω * X a ω ∂P₁) -
      (∫ ω, Y a ω * Y b ω ∂P₂ - ∫ ω, X a ω * X b ω ∂P₁) ≤ δ) (h : α → ℝ) :
    ∫ ω, Real.log (∑ a, Real.exp (Y a ω + h a)) ∂P₂ -
      ∫ ω, Real.log (∑ a, Real.exp (X a ω + h a)) ∂P₁ ≤ δ / 2 := by
  let _ : MeasurableSpace α := ⊤
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have key := integral_log_sum_exp_sub_le_of_forall_integral_le (P₀ := Measure.dirac ()) (δ := δ)
    hX hY hX0 hY0 (B := fun _ => h) (fun _ => integrable_const _) hδ fun s _ => by simp
  rwa [integral_fun_snd fun ω => Real.log (∑ a, Real.exp (Y a ω + h a)),
    integral_fun_snd fun ω => Real.log (∑ a, Real.exp (X a ω + h a)), probReal_univ, one_smul,
    one_smul] at key

/-- **The free energy of a Gaussian field depends only on the variances of the increments.** Let `X`
and `Y` be centered Gaussian fields on a finite set, possibly on different probability spaces. If
`𝔼 Y(a)² - 𝔼 Y(a) Y(b) = 𝔼 X(a)² - 𝔼 X(a) X(b)` for all `a, b`, then the two free energies are
equal, for every bias `h`. The condition holds if the covariances differ by a constant. -/
theorem integral_log_sum_exp_eq_of_covariance_sub_eq
    (hX : HasGaussianLaw (fun ω a => X a ω) P₁) (hY : HasGaussianLaw (fun ω a => Y a ω) P₂)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P₁ = 0) (hY0 : ∀ a, ∫ ω, Y a ω ∂P₂ = 0)
    (hc : ∀ a b, (∫ ω, Y a ω * Y a ω ∂P₂) - ∫ ω, Y a ω * Y b ω ∂P₂ =
      (∫ ω, X a ω * X a ω ∂P₁) - ∫ ω, X a ω * X b ω ∂P₁) (h : α → ℝ) :
    ∫ ω, Real.log (∑ a, Real.exp (Y a ω + h a)) ∂P₂ =
      ∫ ω, Real.log (∑ a, Real.exp (X a ω + h a)) ∂P₁ := by
  have h1 := integral_log_sum_exp_sub_le_half_of_covariance (δ := 0) hX hY hX0 hY0
    (fun a b => by linarith [hc a b]) h
  have h2 := integral_log_sum_exp_sub_le_half_of_covariance (δ := 0) hY hX hY0 hX0
    (fun a b => by linarith [hc a b]) h
  linarith

/-- **The free energy of a Gaussian field is Lipschitz in the covariance.**  Let `X` and `Y` be
centered Gaussian fields on a finite set, possibly on different probability spaces.  If their
covariances differ by at most `δ`, then their free energies differ by at most `δ`, for every bias
`h`. -/
theorem abs_integral_log_sum_exp_sub_le_of_covariance
    (hX : HasGaussianLaw (fun ω a => X a ω) P₁) (hY : HasGaussianLaw (fun ω a => Y a ω) P₂)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P₁ = 0) (hY0 : ∀ a, ∫ ω, Y a ω ∂P₂ = 0)
    (hδ : ∀ a b, |∫ ω, Y a ω * Y b ω ∂P₂ - ∫ ω, X a ω * X b ω ∂P₁| ≤ δ) (h : α → ℝ) :
    |∫ ω, Real.log (∑ a, Real.exp (Y a ω + h a)) ∂P₂ -
      ∫ ω, Real.log (∑ a, Real.exp (X a ω + h a)) ∂P₁| ≤ δ := by
  have h1 := integral_log_sum_exp_sub_le_half_of_covariance (δ := 2 * δ) hX hY hX0 hY0
    (fun a b => by linarith [abs_le.1 (hδ a a), abs_le.1 (hδ a b)]) h
  have h2 := integral_log_sum_exp_sub_le_half_of_covariance (δ := 2 * δ) hY hX hY0 hX0
    (fun a b => by linarith [abs_le.1 (hδ a a), abs_le.1 (hδ a b)]) h
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The free energy of a centered Gaussian field is determined by the covariance:** it is the free
energy of the coordinates of the Gaussian vector with the same covariance matrix. -/
theorem integral_log_sum_exp_multivariateGaussian_eq [DecidableEq α] {M : Matrix α α ℝ}
    (hM : M.PosSemidef) (hX : HasGaussianLaw (fun ω a => X a ω) P₁)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P₁ = 0) (hXM : ∀ a b, ∫ ω, X a ω * X b ω ∂P₁ = M a b) :
    ∫ ω, Real.log (∑ a, Real.exp (ω a)) ∂multivariateGaussian 0 M =
      ∫ ω, Real.log (∑ a, Real.exp (X a ω)) ∂P₁ := by
  simpa only [add_zero] using integral_log_sum_exp_eq_of_covariance_sub_eq
    (Y := fun a (ω : EuclideanSpace ℝ α) => ω a) hX (hasGaussianLaw_ofLp_multivariateGaussian M)
    hX0 (TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
    (fun a b => by simp only [hXM, integral_mul_eval_multivariateGaussian hM]) fun _ => 0

/-- **The free energy of a Gaussian field is Lipschitz in the covariance and in the bias.** If the
covariances of `X` and `Y` differ by at most `δ` and the biases `h` and `h'` by at most `ε`, then
the free energies differ by at most `δ + ε`. -/
theorem abs_integral_log_sum_exp_sub_le_of_covariance_of_bias
    (hX : HasGaussianLaw (fun ω a => X a ω) P₁) (hY : HasGaussianLaw (fun ω a => Y a ω) P₂)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P₁ = 0) (hY0 : ∀ a, ∫ ω, Y a ω ∂P₂ = 0)
    (hδ : ∀ a b, |∫ ω, Y a ω * Y b ω ∂P₂ - ∫ ω, X a ω * X b ω ∂P₁| ≤ δ) {h h' : α → ℝ} {ε : ℝ}
    (hε : ∀ a, |h' a - h a| ≤ ε) :
    |∫ ω, Real.log (∑ a, Real.exp (Y a ω + h' a)) ∂P₂ -
      ∫ ω, Real.log (∑ a, Real.exp (X a ω + h a)) ∂P₁| ≤ δ + ε := by
  have := hX.isProbabilityMeasure
  have hi (b : α → ℝ) : Integrable (fun ω => Real.log (∑ a, Real.exp (X a ω + b a))) P₁ :=
    integrable_log_sum_exp fun a => (hX.eval a).integrable.add (integrable_const _)
  refine (abs_sub_le _ _ _).trans
    (add_le_add (abs_integral_log_sum_exp_sub_le_of_covariance hX hY hX0 hY0 hδ h') ?_)
  rw [← integral_sub (hi h') (hi h)]
  have h1 := norm_integral_le_of_ae_norm_le (μ := P₁) (C := ε)
    (f := fun ω => Real.log (∑ a, Real.exp (X a ω + h' a)) - Real.log (∑ a, Real.exp (X a ω + h a)))
    (.of_forall fun ω => by
      simpa only [add_zero, Real.norm_eq_abs] using abs_log_sum_exp_sub_le_of_forall (fun _ => 0)
        (fun a => X a ω + h' a) (fun a => X a ω + h a) fun a => by
          rw [add_sub_add_left_eq_sub]; exact hε a)
  exact h1

/-- **Gaussian comparison for the free energy** (the smooth form of Slepian's inequality).
Let `X` and `Y` be centered Gaussian fields on a finite set, possibly on different probability
spaces, with equal variances `𝔼 X(a)² = 𝔼 Y(a)²` and `𝔼 X(a) X(b) ≤ 𝔼 Y(a) Y(b)`.  Then for every
bias `h`, `𝔼 log ∑ₐ exp (Y(a) + h(a)) ≤ 𝔼 log ∑ₐ exp (X(a) + h(a))`. -/
theorem integral_log_sum_exp_le_of_covariance_le
    (hX : HasGaussianLaw (fun ω a => X a ω) P₁) (hY : HasGaussianLaw (fun ω a => Y a ω) P₂)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P₁ = 0) (hY0 : ∀ a, ∫ ω, Y a ω ∂P₂ = 0)
    (hdiag : ∀ a, ∫ ω, Y a ω * Y a ω ∂P₂ = ∫ ω, X a ω * X a ω ∂P₁)
    (hle : ∀ a b, ∫ ω, X a ω * X b ω ∂P₁ ≤ ∫ ω, Y a ω * Y b ω ∂P₂) (h : α → ℝ) :
    ∫ ω, Real.log (∑ a, Real.exp (Y a ω + h a)) ∂P₂ ≤
      ∫ ω, Real.log (∑ a, Real.exp (X a ω + h a)) ∂P₁ := by
  have key := integral_log_sum_exp_sub_le_half_of_covariance hX hY hX0 hY0 (δ := 0)
    (fun a b => by linarith [hdiag a, hle a b]) h
  linarith

end Comparison

section Superadditivity

/-- **The free energy of the sum of two independent fields on a product set** is the sum of the free
energies. -/
theorem integral_log_sum_exp_add_prod {α β Ω₁ Ω₂ : Type*} [Fintype α] [Fintype β] [Nonempty α]
    [Nonempty β] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] {Y₁ : α → Ω₁ → ℝ} {Y₂ : β → Ω₂ → ℝ}
    (h₁ : ∀ a, Integrable (Y₁ a) P₁) (h₂ : ∀ b, Integrable (Y₂ b) P₂) :
    ∫ ω, Real.log (∑ p : α × β, Real.exp (Y₁ p.1 ω.1 + Y₂ p.2 ω.2)) ∂(P₁.prod P₂) =
      ∫ ω, Real.log (∑ a, Real.exp (Y₁ a ω)) ∂P₁ + ∫ ω, Real.log (∑ b, Real.exp (Y₂ b ω)) ∂P₂ := by
  have hpos₁ (f : α → ℝ) : ∑ a, Real.exp (f a) ≠ 0 := by positivity
  have hpos₂ (f : β → ℝ) : ∑ b, Real.exp (f b) ≠ 0 := by positivity
  simp only [Real.exp_add, Fintype.sum_prod_type, ← Finset.sum_mul_sum,
    Real.log_mul (hpos₁ _) (hpos₂ _)]
  rw [integral_add ((integrable_log_sum_exp h₁).comp_fst P₂)
    ((integrable_log_sum_exp h₂).comp_snd P₁),
    integral_fun_fst (μ := P₁) (ν := P₂) fun ω => Real.log (∑ a, Real.exp (Y₁ a ω)),
    integral_fun_snd (μ := P₁) (ν := P₂) fun ω => Real.log (∑ b, Real.exp (Y₂ b ω))]
  simp

/-- **Superadditivity with an external bias and an error term, from Gaussian comparison.**  Let `Y₁`
(indexed by `α`) and `Y₂` (indexed by `β`) be centered Gaussian fields and let `X` be a centered
Gaussian field indexed by `α × β`.  Let `D(p, q)` be the covariance at `(p, q)` of the independent
sum `Y₁(a) + Y₂(b)` minus the covariance of `X`.  If `D(p, p) - D(p, q) ≤ δ` for all `p, q`, then
for all biases `b₁`, `b₂`
`𝔼 log ∑ₐ exp (Y₁(a) + b₁(a)) + 𝔼 log ∑_b exp (Y₂(b) + b₂(b)) ≤`
`𝔼 log ∑_{(a, b)} exp (X(a, b) + b₁(a) + b₂(b)) + δ / 2`. -/
theorem integral_log_sum_exp_add_sub_le_half_of_covariance {α β Ω Ω₁ Ω₂ : Type*} [Fintype α]
    [Fintype β] [Nonempty α] [Nonempty β] [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P : Measure Ω} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : α × β → Ω → ℝ} {Y₁ : α → Ω₁ → ℝ} {Y₂ : β → Ω₂ → ℝ} {δ : ℝ}
    (hX : HasGaussianLaw (fun ω p => X p ω) P) (hY₁ : HasGaussianLaw (fun ω a => Y₁ a ω) P₁)
    (hY₂ : HasGaussianLaw (fun ω b => Y₂ b ω) P₂) (hX0 : ∀ p, ∫ ω, X p ω ∂P = 0)
    (hY₁0 : ∀ a, ∫ ω, Y₁ a ω ∂P₁ = 0) (hY₂0 : ∀ b, ∫ ω, Y₂ b ω ∂P₂ = 0)
    (hle : ∀ p q, (∫ ω, Y₁ p.1 ω * Y₁ p.1 ω ∂P₁ + ∫ ω, Y₂ p.2 ω * Y₂ p.2 ω ∂P₂ -
        ∫ ω, X p ω * X p ω ∂P) -
      (∫ ω, Y₁ p.1 ω * Y₁ q.1 ω ∂P₁ + ∫ ω, Y₂ p.2 ω * Y₂ q.2 ω ∂P₂ -
        ∫ ω, X p ω * X q ω ∂P) ≤ δ) (b₁ : α → ℝ) (b₂ : β → ℝ) :
    ∫ ω, Real.log (∑ a, Real.exp (Y₁ a ω + b₁ a)) ∂P₁ +
        ∫ ω, Real.log (∑ b, Real.exp (Y₂ b ω + b₂ b)) ∂P₂ -
      ∫ ω, Real.log (∑ p, Real.exp (X p ω + (b₁ p.1 + b₂ p.2))) ∂P ≤ δ / 2 := by
  have := hY₁.isProbabilityMeasure
  have := hY₂.isProbabilityMeasure
  obtain ⟨hY, hY0, hcov⟩ :=
    hY₁.add_prod_of_centered hY₂ hY₁0 hY₂0 (κ := α × β) Prod.fst Prod.snd
  refine le_of_eq_of_le (congrArg (· - _) ?_) (integral_log_sum_exp_sub_le_half_of_covariance hX hY
    hX0 hY0 (fun p q => by rw [hcov, hcov]; linarith [hle p q]) fun p => b₁ p.1 + b₂ p.2)
  refine (integral_log_sum_exp_add_prod (Y₁ := fun a ω => Y₁ a ω + b₁ a)
    (Y₂ := fun b ω => Y₂ b ω + b₂ b) (fun a => (hY₁.eval a).integrable.add (integrable_const _))
    fun b => (hY₂.eval b).integrable.add (integrable_const _)).symm.trans ?_
  simp only [add_add_add_comm]

/-- **Superadditivity with an external bias, from Gaussian comparison.**  Let `Y₁` (indexed by `α`)
and `Y₂` (indexed by `β`) be centered Gaussian fields and let `X` be a centered Gaussian field
indexed by `α × β`.  Let `D(p, q)` be the covariance at `(p, q)` of the independent sum
`Y₁(a) + Y₂(b)` minus the covariance of `X`.  If `D(p, p) ≤ D(p, q)` for all `p, q`, then for all
biases `b₁`, `b₂`
`𝔼 log ∑ₐ exp (Y₁(a) + b₁(a)) + 𝔼 log ∑_b exp (Y₂(b) + b₂(b)) ≤`
`𝔼 log ∑_{(a, b)} exp (X(a, b) + b₁(a) + b₂(b))`.
The variances of the two fields need not agree.  This is the case `δ = 0` of
`integral_log_sum_exp_add_sub_le_half_of_covariance`. -/
theorem integral_log_sum_exp_add_le_of_covariance_sub_le {α β Ω Ω₁ Ω₂ : Type*} [Fintype α]
    [Fintype β] [Nonempty α] [Nonempty β] [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P : Measure Ω} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : α × β → Ω → ℝ} {Y₁ : α → Ω₁ → ℝ} {Y₂ : β → Ω₂ → ℝ}
    (hX : HasGaussianLaw (fun ω p => X p ω) P) (hY₁ : HasGaussianLaw (fun ω a => Y₁ a ω) P₁)
    (hY₂ : HasGaussianLaw (fun ω b => Y₂ b ω) P₂) (hX0 : ∀ p, ∫ ω, X p ω ∂P = 0)
    (hY₁0 : ∀ a, ∫ ω, Y₁ a ω ∂P₁ = 0) (hY₂0 : ∀ b, ∫ ω, Y₂ b ω ∂P₂ = 0)
    (hle : ∀ p q, (∫ ω, Y₁ p.1 ω * Y₁ p.1 ω ∂P₁ + ∫ ω, Y₂ p.2 ω * Y₂ p.2 ω ∂P₂ -
        ∫ ω, X p ω * X p ω ∂P) ≤
      (∫ ω, Y₁ p.1 ω * Y₁ q.1 ω ∂P₁ + ∫ ω, Y₂ p.2 ω * Y₂ q.2 ω ∂P₂ -
        ∫ ω, X p ω * X q ω ∂P)) (b₁ : α → ℝ) (b₂ : β → ℝ) :
    ∫ ω, Real.log (∑ a, Real.exp (Y₁ a ω + b₁ a)) ∂P₁ +
        ∫ ω, Real.log (∑ b, Real.exp (Y₂ b ω + b₂ b)) ∂P₂ ≤
      ∫ ω, Real.log (∑ p, Real.exp (X p ω + (b₁ p.1 + b₂ p.2))) ∂P := by
  have key := integral_log_sum_exp_add_sub_le_half_of_covariance (δ := 0) hX hY₁ hY₂ hX0 hY₁0 hY₂0
    (fun p q => sub_nonpos.2 (hle p q)) b₁ b₂
  linarith

/-- **Superadditivity of the expected log-partition function from Gaussian comparison.**  Let `Y₁`
(indexed by `α`, on `(Ω₁, P₁)`) and `Y₂` (indexed by `β`, on `(Ω₂, P₂)`) be centered Gaussian
fields, and let `X` (indexed by `α × β`, on `(Ω, P)`) be a centered Gaussian field with the same
variances as the independent sum `Y₁(a) + Y₂(b)` and a smaller covariance:
`𝔼 X(p) X(q) ≤ 𝔼 Y₁(p₁) Y₁(q₁) + 𝔼 Y₂(p₂) Y₂(q₂)`.  Then
`𝔼 log ∑ₐ exp Y₁(a) + 𝔼 log ∑_b exp Y₂(b) ≤ 𝔼 log ∑_{(a, b)} exp X(a, b)`.
This is `integral_log_sum_exp_add_le_of_covariance_sub_le` without bias. -/
theorem integral_log_sum_exp_add_le_of_covariance_le {α β Ω Ω₁ Ω₂ : Type*} [Fintype α]
    [Fintype β] [Nonempty α] [Nonempty β] [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P : Measure Ω} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X : α × β → Ω → ℝ} {Y₁ : α → Ω₁ → ℝ} {Y₂ : β → Ω₂ → ℝ}
    (hX : HasGaussianLaw (fun ω p => X p ω) P) (hY₁ : HasGaussianLaw (fun ω a => Y₁ a ω) P₁)
    (hY₂ : HasGaussianLaw (fun ω b => Y₂ b ω) P₂) (hX0 : ∀ p, ∫ ω, X p ω ∂P = 0)
    (hY₁0 : ∀ a, ∫ ω, Y₁ a ω ∂P₁ = 0) (hY₂0 : ∀ b, ∫ ω, Y₂ b ω ∂P₂ = 0)
    (hdiag : ∀ p, ∫ ω, X p ω * X p ω ∂P =
      ∫ ω, Y₁ p.1 ω * Y₁ p.1 ω ∂P₁ + ∫ ω, Y₂ p.2 ω * Y₂ p.2 ω ∂P₂)
    (hle : ∀ p q, ∫ ω, X p ω * X q ω ∂P ≤
      ∫ ω, Y₁ p.1 ω * Y₁ q.1 ω ∂P₁ + ∫ ω, Y₂ p.2 ω * Y₂ q.2 ω ∂P₂) :
    ∫ ω, Real.log (∑ a, Real.exp (Y₁ a ω)) ∂P₁ + ∫ ω, Real.log (∑ b, Real.exp (Y₂ b ω)) ∂P₂ ≤
      ∫ ω, Real.log (∑ p, Real.exp (X p ω)) ∂P := by
  simpa only [add_zero] using integral_log_sum_exp_add_le_of_covariance_sub_le hX hY₁ hY₂ hX0 hY₁0
    hY₂0 (fun p q => by linarith [hdiag p, hle p q]) (fun _ => 0) fun _ => 0

end Superadditivity

/-- **The free energy of several interacting replicas is Lipschitz in the covariance and in the
bias.** Let `X` and `Y` be centered Gaussian fields on a finite set, whose covariances differ by at
most `δ`. The configurations `u k r`, `r ∈ R`, of the replicas are indexed by `k`, and the biases
`h`, `h'` may couple the replicas. If the biases differ by at most `ε`, then the free energies
differ by at most `|R|² δ + ε`. -/
theorem abs_integral_log_sum_exp_replicas_sub_le_of_covariance_of_bias {α κ R Ω₁ Ω₂ : Type*}
    [Finite α] [Fintype κ] [Nonempty κ] [Fintype R] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : α → Ω₁ → ℝ} {Y : α → Ω₂ → ℝ} {δ : ℝ}
    (hX : HasGaussianLaw (fun ω a => X a ω) P₁) (hY : HasGaussianLaw (fun ω a => Y a ω) P₂)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P₁ = 0) (hY0 : ∀ a, ∫ ω, Y a ω ∂P₂ = 0)
    (hδ : ∀ a b, |∫ ω, Y a ω * Y b ω ∂P₂ - ∫ ω, X a ω * X b ω ∂P₁| ≤ δ) (u : κ → R → α)
    {h h' : κ → ℝ} {ε : ℝ} (hε : ∀ k, |h' k - h k| ≤ ε) :
    |∫ ω, Real.log (∑ k, Real.exp (∑ r, Y (u k r) ω + h' k)) ∂P₂ -
      ∫ ω, Real.log (∑ k, Real.exp (∑ r, X (u k r) ω + h k)) ∂P₁| ≤
        Fintype.card R ^ 2 * δ + ε := by
  obtain ⟨gX, zX, cX⟩ := hX.sum_comp_of_centered hX0 u
  obtain ⟨gY, zY, cY⟩ := hY.sum_comp_of_centered hY0 u
  refine abs_integral_log_sum_exp_sub_le_of_covariance_of_bias gX gY zX zY (fun k k' => ?_) hε
  rw [cX, cY]
  simp only [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ r : R, ∑ s : R, δ := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun r _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun s _ => hδ _ _))
    _ = _ := by simp [sq, mul_assoc]

end ProbabilityTheory
