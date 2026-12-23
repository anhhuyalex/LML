/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableConcentration

/-!
# Gibbs averages and free energies as functions of the covariance

Let `X` be a centered Gaussian field on a finite set. The mean free energy
`𝔼 log ∑ₐ exp (X a + h a)` and the mean Gibbs averages depend only on the covariance of `X`. The
results of this file say how regular this dependence is, with constants that do not depend on the
size of the finite set.

If the covariance is `C₀ + t² K`, then the derivative in `t` of the free energy is
`t 𝔼⟨K(σ¹, σ¹) - K(σ¹, σ²)⟩`, by Gaussian integration by parts. The average is bounded, and it is
Lipschitz in the covariance, so the derivative of the free energy minus a multiple of `t` is
nonincreasing.

## Main declarations

* `ProbabilityTheory.abs_integral_pi_count_tilted_sub_le_of_covariance`: mean Gibbs averages of a
  bounded function of several replicas are Lipschitz in the covariance.
* `ProbabilityTheory.integral_pi_count_tilted_eq_of_covariance`: they depend only on the covariance.
* `ProbabilityTheory.convexOn_and_hasDerivAt_integral_log_sum_exp_of_covariance`: for the
  covariances `C + t² K` the mean free energy is convex in `t`, and its derivative is
  `t 𝔼⟨K(σ¹, σ¹) - K(σ¹, σ²)⟩`.
* `ProbabilityTheory.hasDerivWithinAt_Ici_integral_log_sum_exp_of_covariance`,
  `ProbabilityTheory.hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance`: right
  derivative at `0` along `C + a K` (`a ≥ 0`) for a deterministic or random bias;
  `ProbabilityTheory.hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance_of_diag`:
  the same when `K` has a constant diagonal `c`, with the derivative `½ (c - 𝔼⟨K(σ¹, σ²)⟩)`.
* `ProbabilityTheory.concaveOn_integral_log_sum_exp_sub_of_covariance`: it is semiconcave in `t`.
* `ProbabilityTheory.tendsto_mul_integral_covariance_sub_deriv`: if the free energies converge to a
  differentiable function, then `t 𝔼⟨K(σ¹, σ¹) - K(σ¹, σ²)⟩` converges to its derivative.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.7.
-/

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped Real

namespace ProbabilityTheory

section Lipschitz

variable {α Ω₁ Ω₂ : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
  {P₂ : Measure Ω₂} {X : α → Ω₁ → ℝ} {Y : α → Ω₂ → ℝ} {δ : ℝ}

/-- **Replica averages are Lipschitz in the covariance.**  Let `X` and `Y` be centered Gaussian
fields on a finite set, possibly on different probability spaces, whose covariances differ by at
most `δ`. Then the mean Gibbs averages of an observable `|Φ| ≤ M` of `n` replicas under the energies
`X + h` and `Y + h` differ by at most `n (2 n + 1) M δ`. -/
theorem abs_integral_pi_count_tilted_sub_le_of_covariance {R : Type*} [Fintype R]
    (hX : HasGaussianLaw (fun ω a => X a ω) P₁) (hY : HasGaussianLaw (fun ω a => Y a ω) P₂)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P₁ = 0) (hY0 : ∀ a, ∫ ω, Y a ω ∂P₂ = 0)
    (hδ : ∀ a b, |∫ ω, Y a ω * Y b ω ∂P₂ - ∫ ω, X a ω * X b ω ∂P₁| ≤ δ) (h : α → ℝ)
    {Φ : (R → α) → ℝ} {M : ℝ} (hΦ : ∀ σ, |Φ σ| ≤ M) :
    |∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => Y a ω + h a) ∂P₂ -
      ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => X a ω + h a) ∂P₁| ≤
      Fintype.card R * (2 * Fintype.card R + 1) * M * δ := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have hXY : HasGaussianLaw (fun ω s => Sum.elim (fun a (ω : Ω₁ × Ω₂) => X a ω.1)
      (fun a ω => Y a ω.2) s ω) (P₁.prod P₂) := by
    convert hX.sumElim_prod_of_independent hY using 1
    ext ω (a | a) <;> rfl
  have hfst : ∀ f : Ω₁ → ℝ, ∫ ω, f ω.1 ∂(P₁.prod P₂) = ∫ ω, f ω ∂P₁ := fun f => by
    simp [integral_fun_fst]
  have hsnd : ∀ f : Ω₂ → ℝ, ∫ ω, f ω.2 ∂(P₁.prod P₂) = ∫ ω, f ω ∂P₂ := fun f => by
    simp [integral_fun_snd]
  let U : α → α → ℝ := fun a b => ∫ ω, Y a ω * Y b ω ∂P₂ - ∫ ω, X a ω * X b ω ∂P₁
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΦ fun _ => Classical.arbitrary α)
  have key := Real.abs_sub_le_half_of_exists_hasDerivAt
    (K := M * (2 * Fintype.card R * (2 * Fintype.card R + 1) * δ)) fun s =>
      ⟨_, hasDerivAt_integral_replica_trig hXY (fun a => (hfst _).trans (hX0 a))
        (fun a => (hsnd _).trans (hY0 a))
        (fun a b => by rw [integral_prod_mul (X a) (Y b), hX0, zero_mul]) U
        (fun a b => (congrArg₂ (· - ·) (hsnd fun ω => Y a ω * Y b ω)
          (hfst fun ω => X a ω * X b ω)).symm) h Φ s,
        fun _ => abs_integral_integral_le_of_forall_le _ _ _ fun τ => by
          rw [abs_mul]
          refine mul_le_mul (hΦ _) ?_ (abs_nonneg _) hM
          have h1 : |∑ r, ∑ r', U (τ (some (some r))) (τ (some (some r')))| ≤
              Fintype.card R * (Fintype.card R * δ) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
              (Fintype.card R * δ) fun r _ => (Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_card_nsmul _ _ δ fun r' _ => hδ _ _).trans_eq ?_)).trans_eq ?_) <;>
            simp
          have h2 : |∑ r, U (τ (some (some r))) (τ (some none))| ≤ Fintype.card R * δ := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ δ
              fun r' _ => hδ _ _).trans_eq ?_)
            simp
          have h3 := hδ (τ (some none)) (τ (some none))
          have h4 := hδ (τ (some none)) (τ none)
          have hn : (0 : ℝ) ≤ Fintype.card R := Nat.cast_nonneg _
          have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two hn)
          have h3' := mul_le_mul_of_nonneg_left h3 hn
          have h4' := mul_le_mul_of_nonneg_left h4 (mul_nonneg hn (add_nonneg hn zero_le_one))
          rw [← abs_of_nonneg (mul_nonneg zero_le_two hn), ← abs_mul] at h2'
          rw [← abs_of_nonneg hn, ← abs_mul, abs_of_nonneg hn] at h3'
          rw [← abs_of_nonneg (mul_nonneg hn (add_nonneg hn zero_le_one)), ← abs_mul] at h4'
          refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
            ((abs_sub _ _).trans (add_le_add h1 h2')) h3')) h4').trans_eq ?_)
          rw [abs_of_nonneg (mul_nonneg zero_le_two hn),
            abs_of_nonneg (mul_nonneg hn (add_nonneg hn zero_le_one))]
          ring⟩
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero, zero_mul,
    one_mul, zero_add, add_zero] at key
  rw [hsnd fun ω => ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => Y a ω + h a),
    hfst fun ω => ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => X a ω + h a)]
    at key
  linarith

/-- **The mean Gibbs averages depend only on the covariance** of the Gaussian field. -/
theorem integral_pi_count_tilted_eq_of_covariance {R : Type*} [Fintype R]
    (hX : HasGaussianLaw (fun ω a => X a ω) P₁) (hY : HasGaussianLaw (fun ω a => Y a ω) P₂)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P₁ = 0) (hY0 : ∀ a, ∫ ω, Y a ω ∂P₂ = 0)
    (hc : ∀ a b, ∫ ω, Y a ω * Y b ω ∂P₂ = ∫ ω, X a ω * X b ω ∂P₁) (h : α → ℝ)
    (Φ : (R → α) → ℝ) :
    ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => Y a ω + h a) ∂P₂ =
      ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun a => X a ω + h a) ∂P₁ := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun σ => |Φ σ|
  have key := abs_integral_pi_count_tilted_sub_le_of_covariance (δ := 0) hX hY hX0 hY0
    (fun a b => by rw [hc, sub_self, abs_zero]) h hM
  rwa [mul_zero, abs_nonpos_iff, sub_eq_zero] at key

end Lipschitz

section Path

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
  {Ω : ℝ → Type*} [∀ t, MeasurableSpace (Ω t)] {P : ∀ t, Measure (Ω t)} {Z : ∀ t, α → Ω t → ℝ}
  {C K : Matrix α α ℝ}

/-- **The free energy along a path of covariances.** Let `Z t` be centered Gaussian fields with the
covariances `C + t² K`, where `C` and `K` are positive semidefinite. Then the mean free energy
`𝔼 log ∑ₐ exp (Z t a + h a)` is convex in `t`, and its derivative is
`t 𝔼⟨K(σ¹, σ¹) - K(σ¹, σ²)⟩`. -/
theorem convexOn_and_hasDerivAt_integral_log_sum_exp_of_covariance (hC : C.PosSemidef)
    (hK : K.PosSemidef) (hZ : ∀ t, HasGaussianLaw (fun ω a => Z t a ω) (P t))
    (hZ0 : ∀ t a, ∫ ω, Z t a ω ∂P t = 0)
    (hZc : ∀ t a b, ∫ ω, Z t a ω * Z t b ω ∂P t = C a b + t ^ 2 * K a b) (h : α → ℝ) :
    ConvexOn ℝ univ (fun t => ∫ ω, Real.log (∑ a, Real.exp (Z t a ω + h a)) ∂P t) ∧
      ∀ t, HasDerivAt (fun t => ∫ ω, Real.log (∑ a, Real.exp (Z t a ω + h a)) ∂P t)
        (t * ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1)) ∂(Measure.pi fun _ : Fin 2 =>
          Measure.count.tilted fun a => Z t a ω + h a) ∂P t) t := by
  classical
  -- independent Gaussian vectors with the covariances `K` and `C`
  let μ := (multivariateGaussian 0 K).prod (multivariateGaussian 0 C)
  let X : α → EuclideanSpace ℝ α × EuclideanSpace ℝ α → ℝ := fun a ω => ω.1 a
  let Y : α → EuclideanSpace ℝ α × EuclideanSpace ℝ α → ℝ := fun a ω => ω.2 a
  have hG : ∀ S : Matrix α α ℝ, HasGaussianLaw (fun (x : EuclideanSpace ℝ α) a => x a)
      (multivariateGaussian 0 S) := hasGaussianLaw_ofLp_multivariateGaussian
  have hG2 : ∀ (S : Matrix α α ℝ) a, MemLp (fun x : EuclideanSpace ℝ α => x a) 2
      (multivariateGaussian 0 S) := fun S a => ((hG S).eval a).memLp_two
  have hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) μ := by
    convert (hG K).sumElim_prod_of_independent (hG C) using 1
    ext ω (a | a) <;> rfl
  have hX0 : ∀ a, ∫ ω, X a ω ∂μ = 0 := fun a => by
    simp [X, μ, integral_fun_fst (f := fun x : EuclideanSpace ℝ α => x a),
      TauCeti.Probability.integral_eval_multivariateGaussian, PiLp.zero_apply]
  have hX : ∀ a, MemLp (X a) 2 μ := fun a => (hXY.eval (Sum.inl a)).memLp_two
  have hY : ∀ a, MemLp (Y a) 2 μ := fun a => (hXY.eval (Sum.inr a)).memLp_two
  have hW : ∀ t : ℝ, HasGaussianLaw (fun ω s => Sum.elim X (fun a ω => t * X a ω + Y a ω) s ω) μ :=
    fun t => by
      convert hXY.map_fun (ContinuousLinearMap.pi fun s : α ⊕ α => Sum.elim
        (fun a => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ⊕ α => ℝ) (Sum.inl a))
        (fun a => t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ⊕ α => ℝ) (Sum.inl a) +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ⊕ α => ℝ) (Sum.inr a)) s) using 1
      ext ω (a | a) <;> simp
  have hW' : ∀ t : ℝ, HasGaussianLaw (fun ω a => t * X a ω + Y a ω) μ := fun t =>
    (hW t).map_fun (ContinuousLinearMap.pi fun a =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ⊕ α => ℝ) (Sum.inr a))
  have hmul : ∀ (s t : ℝ) (u : ℝ) a b, ∫ ω, (s * X a ω + u * Y a ω) * (t * X b ω + Y b ω) ∂μ =
      s * t * K a b + u * C a b := fun s t u a b => by
    refine (integral_add_mul_add_prod ((hG2 K a).const_mul s) ((hG2 K b).const_mul t)
      ((hG2 C a).const_mul u) (hG2 C b) ?_
      (TauCeti.Probability.integral_eval_multivariateGaussian 0 _ _)).trans ?_
    · rw [integral_const_mul, TauCeti.Probability.integral_eval_multivariateGaussian,
        PiLp.zero_apply, mul_zero]
    · simp_rw [mul_mul_mul_comm s, mul_assoc u, integral_const_mul]
      rw [integral_mul_eval_multivariateGaussian hK, integral_mul_eval_multivariateGaussian hC]
  have hW0 : ∀ (t : ℝ) a, ∫ ω, (t * X a ω + Y a ω) ∂μ = 0 := fun t a => by
    refine (integral_add_prod (((hG2 K a).integrable one_le_two).const_mul t)
      ((hG2 C a).integrable one_le_two)).trans ?_
    rw [integral_const_mul, TauCeti.Probability.integral_eval_multivariateGaussian, PiLp.zero_apply,
      TauCeti.Probability.integral_eval_multivariateGaussian, PiLp.zero_apply, mul_zero, add_zero]
  have hcov : ∀ (t : ℝ) a b, ∫ ω, (t * X a ω + Y a ω) * (t * X b ω + Y b ω) ∂μ =
      ∫ ω, Z t a ω * Z t b ω ∂P t := fun t a b => by
    have := hmul t t 1 a b
    simp only [one_mul] at this
    rw [this, hZc, ← sq, add_comm]
  -- the free energy and the Gibbs averages depend only on the covariance
  have hfree : ∀ t, ∫ ω, Real.log (∑ a, Real.exp (Z t a ω + h a)) ∂P t =
      ∫ ω, Real.log (∑ a, Real.exp (Y a ω + h a + t * X a ω)) ∂μ := fun t => by
    have := abs_integral_log_sum_exp_sub_le_of_covariance (hZ t) (hW' t) (hZ0 t) (hW0 t)
      (fun a b => by rw [hcov, sub_self, abs_zero]) h
    simpa only [add_comm (t * _), add_right_comm _ (_ * _)] using
      (sub_eq_zero.1 (abs_nonpos_iff.1 this)).symm
  have hgibbs := fun t => integral_pi_count_tilted_eq_of_covariance (hZ t) (hW' t) (hZ0 t) (hW0 t)
    (hcov t) h fun σ : Fin 2 → α => K (σ 0) (σ 0) - K (σ 0) (σ 1)
  have hXm : ∀ a, AEMeasurable (fun ω => Y a ω + h a) μ := fun a =>
    (hY a).aestronglyMeasurable.aemeasurable.add_const _
  have hXi : ∀ a, Integrable (fun ω => X a ω) μ := fun a => (hX a).integrable one_le_two
  have hZi : Integrable (fun ω => Real.log (∑ a, Real.exp (Y a ω + h a))) μ :=
    integrable_log_sum_exp fun a => ((hY a).integrable one_le_two).add (integrable_const _)
  beta_reduce at hgibbs
  simp only [hfree, ← hgibbs]
  refine ⟨convexOn_integral_log_sum_exp_add_mul hXm hXi hZi, fun t => ?_⟩
  convert (hasDerivAt_integral_log_sum_exp_add_mul_random hXm hXi hZi t).2 using 1
  have key := integral_gibbs_average_gaussian X (fun a ω => t * X a ω + Y a ω) (hW t) hX0
    (fun a b => t * K a b) (fun a b => by simpa using (hmul 1 t 0 a b).symm) h
  simp only [add_comm (Y _ _ + _), ← add_assoc, key, ← mul_sub, integral_const_mul]
  refine congrArg (t * ·) (integral_congr_ae (ae_of_all _ fun ω => ?_))
  exact (integral_pi_fin_two _ fun a b => K a a - K a b).trans
    (integral_prod (fun p : α × α => K p.1 p.1 - K p.1 p.2) .of_finite).symm

/-- **The mean free energy is semiconcave along a path of covariances.**  Let `Z t` be centered
Gaussian fields with the covariances `C + t² K`, where `C` and `K` are positive semidefinite and
`|K a b| ≤ κ`. Then `t ↦ 𝔼 log ∑ₐ exp (Z t a + h a) - (κ + 20 κ² T²) t²` is concave on `[-T, T]`.
The constant depends neither on the finite set nor on `C` and `h`. -/
theorem concaveOn_integral_log_sum_exp_sub_of_covariance (hC : C.PosSemidef)
    (hK : K.PosSemidef) (hZ : ∀ t, HasGaussianLaw (fun ω a => Z t a ω) (P t))
    (hZ0 : ∀ t a, ∫ ω, Z t a ω ∂P t = 0)
    (hZc : ∀ t a b, ∫ ω, Z t a ω * Z t b ω ∂P t = C a b + t ^ 2 * K a b) {κ : ℝ}
    (hκ : ∀ a b, |K a b| ≤ κ) (h : α → ℝ) (T : ℝ) :
    ConcaveOn ℝ (Icc (-T) T) fun t => ∫ ω, Real.log (∑ a, Real.exp (Z t a ω + h a)) ∂P t -
      (κ + 20 * κ ^ 2 * T ^ 2) * t ^ 2 := by
  have hΦ : ∀ σ : Fin 2 → α, |K (σ 0) (σ 0) - K (σ 0) (σ 1)| ≤ 2 * κ := fun σ =>
    (abs_sub _ _).trans ((add_le_add (hκ _ _) (hκ _ _)).trans_eq (two_mul κ).symm)
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, ∀ t, D t = ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1))
    ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a => Z t a ω + h a) ∂P t :=
      ⟨_, fun _ => rfl⟩
  have hDle : ∀ t, |D t| ≤ 2 * κ := fun t => by
    have := (hZ t).isProbabilityMeasure
    have h1 := norm_integral_le_of_norm_le_const (μ := P t) (ae_of_all _ fun ω =>
      (Real.norm_eq_abs _).trans_le (abs_integral_pi_count_tilted_le (fun a => Z t a ω + h a) hΦ))
    rwa [probReal_univ, mul_one, Real.norm_eq_abs, ← hD] at h1
  have hDsub : ∀ s t, |D t - D s| ≤ 20 * κ ^ 2 * |t ^ 2 - s ^ 2| := fun s t => by
    rw [hD, hD]
    refine (abs_integral_pi_count_tilted_sub_le_of_covariance (hZ s) (hZ t) (hZ0 s) (hZ0 t)
      (δ := |t ^ 2 - s ^ 2| * κ) (fun a b => ?_) h hΦ).trans_eq ?_
    · rw [hZc, hZc, add_sub_add_left_eq_sub, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hκ a b) (abs_nonneg _)
    · simp only [Fintype.card_fin]
      push_cast
      ring
  have hderiv : ∀ t, HasDerivAt (fun t => ∫ ω, Real.log (∑ a, Real.exp (Z t a ω + h a)) ∂P t -
      (κ + 20 * κ ^ 2 * T ^ 2) * t ^ 2) (t * D t - (κ + 20 * κ ^ 2 * T ^ 2) * (2 * t)) t :=
    fun t => by
      simpa [hD] using ((convexOn_and_hasDerivAt_integral_log_sum_exp_of_covariance hC hK hZ hZ0 hZc
        h).2 t).fun_sub ((hasDerivAt_pow 2 t).const_mul (κ + 20 * κ ^ 2 * T ^ 2))
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) fun s hs t ht hst => ?_
  rw [(hderiv s).deriv, (hderiv t).deriv]
  rw [interior_Icc] at hs ht
  have hsT : |s| ≤ T := (abs_lt.2 hs).le
  have htT : |t| ≤ T := (abs_lt.2 ht).le
  have hst' := sub_nonneg.2 hst
  have h1 : (t - s) * D t ≤ (t - s) * (2 * κ) :=
    mul_le_mul_of_nonneg_left (abs_le.1 (hDle t)).2 hst'
  have h2 : s * (D t - D s) ≤ (t - s) * (40 * κ ^ 2 * T ^ 2) := by
    calc s * (D t - D s) ≤ |s| * |D t - D s| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ T * (20 * κ ^ 2 * ((t - s) * (T + T))) := by
        gcongr
        · exact (abs_nonneg _).trans hsT
        · refine (hDsub s t).trans ?_
          rw [sq_sub_sq, abs_mul, abs_of_nonneg hst', mul_comm |t + s|]
          gcongr
          exact (abs_add_le _ _).trans (add_le_add htT hsT)
      _ = _ := by ring
  linarith

/-- **Right derivative of the free energy in a linear covariance increment** (OpenAI, (5.7) for
one deterministic bias `h`): if `Z a` are centered Gaussian fields with covariance `C + a K` for
`a ≥ 0` (with `C, K` positive semidefinite), then
`a ↦ 𝔼 log ∑_σ exp (Z a σ + h σ)` has right derivative at `0` equal to
`½ 𝔼⟨K(σ¹, σ¹) - K(σ¹, σ²)⟩` under `Z 0`. -/
theorem hasDerivWithinAt_Ici_integral_log_sum_exp_of_covariance (hC : C.PosSemidef)
    (hK : K.PosSemidef) (hZ : ∀ a ≥ 0, HasGaussianLaw (fun ω s => Z a s ω) (P a))
    (hZ0 : ∀ a ≥ 0, ∀ s, ∫ ω, Z a s ω ∂P a = 0)
    (hZc : ∀ a ≥ 0, ∀ s s', ∫ ω, Z a s ω * Z a s' ω ∂P a = C s s' + a * K s s') (h : α → ℝ) :
    HasDerivWithinAt (fun a => ∫ ω, Real.log (∑ s, Real.exp (Z a s ω + h s)) ∂P a)
      ((2 : ℝ)⁻¹ * ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1)) ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun s => Z 0 s ω + h s) ∂P 0) (Ici 0) 0 := by
  let Z' : ∀ t : ℝ, α → Ω (t ^ 2) → ℝ := fun t => Z (t ^ 2)
  have hmain := convexOn_and_hasDerivAt_integral_log_sum_exp_of_covariance hC hK
    (P := fun t => P (t ^ 2)) (Z := Z')
    (fun t => hZ (t ^ 2) (sq_nonneg t))
    (fun t => hZ0 (t ^ 2) (sq_nonneg t))
    (fun t => hZc (t ^ 2) (sq_nonneg t)) h
  set F : ℝ → ℝ := fun a => ∫ ω, Real.log (∑ s, Real.exp (Z a s ω + h s)) ∂P a
  set G : ℝ → ℝ := fun a => (2 : ℝ)⁻¹ * ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1))
    ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun s => Z a s ω + h s) ∂P a
  have hderiv_pos : ∀ a : ℝ, 0 < a → HasDerivAt F (G a) a := by
    intro a ha
    have hGeq : G (Real.sqrt a ^ 2) = G a := congrArg G (Real.sq_sqrt ha.le)
    have hcomp : HasDerivAt (fun x => F (Real.sqrt x ^ 2))
        ((Real.sqrt a * (2 * G a)) * (1 / (2 * Real.sqrt a))) a := by
      have hd1 := hmain.2 (Real.sqrt a)
      have h2G : ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1)) ∂(Measure.pi fun _ : Fin 2 =>
          Measure.count.tilted fun s => Z' (Real.sqrt a) s ω + h s) ∂P (Real.sqrt a ^ 2) =
          2 * G a := by
        rw [← hGeq]; simp only [G, Z']; ring
      rw [h2G] at hd1
      exact hd1.comp a (Real.hasDerivAt_sqrt ha.ne')
    have hval : (Real.sqrt a * (2 * G a)) * (1 / (2 * Real.sqrt a)) = G a := by
      have hsq : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
      field_simp [hsq]
    rw [hval] at hcomp
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ha] with x hx
    exact (congrArg F (Real.sq_sqrt hx.le)).symm
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : α × α => |K p.1 p.2|
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (Classical.arbitrary _, Classical.arbitrary _))
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (M + 1), div_pos hε (by linarith), fun a ha hdist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ha] at hdist
    rw [Real.dist_eq]
    have hlip := abs_integral_log_sum_exp_sub_le_of_covariance (δ := a * M)
      (hZ 0 le_rfl) (hZ a ha) (hZ0 0 le_rfl) (hZ0 a ha)
      (fun s s' => by
        rw [hZc a ha s s', hZc 0 le_rfl s s']
        simp only [zero_mul, add_zero, add_sub_cancel_left, abs_mul, abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left (hM (s, s')) ha) h
    calc |F a - F 0| ≤ a * M := hlip
      _ ≤ a * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) ha
      _ < ε := (lt_div_iff₀ (by linarith)).1 hdist
  have hG_tendsto : Tendsto G (nhdsWithin 0 (Ici 0)) (𝓝 (G 0)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let L : ℝ := 2 * (2 * 2 + 1) * (2 * M) * M + 1
    have hL : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL, fun a ha hdist => ?_⟩
    have ha0 : 0 ≤ a := ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ha0] at hdist
    rw [Real.dist_eq]
    have hlip := abs_integral_pi_count_tilted_sub_le_of_covariance (R := Fin 2)
      (Φ := fun σ : Fin 2 → α => K (σ 0) (σ 0) - K (σ 0) (σ 1)) (M := 2 * M) (δ := a * M)
      (hZ 0 le_rfl) (hZ a ha0) (hZ0 0 le_rfl) (hZ0 a ha0)
      (fun s s' => by
        rw [hZc a ha0 s s', hZc 0 le_rfl s s']
        simp only [zero_mul, add_zero, add_sub_cancel_left, abs_mul, abs_of_nonneg ha0]
        exact mul_le_mul_of_nonneg_left (hM (s, s')) ha0) h
      (fun σ => (abs_sub _ _).trans (by linarith [hM (σ 0, σ 0), hM (σ 0, σ 1)]))
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hlip
    have hGdiff : |G a - G 0| ≤ (2 : ℝ)⁻¹ * (2 * (2 * 2 + 1) * (2 * M) * (a * M)) := by
      have : G a - G 0 = (2 : ℝ)⁻¹ * (∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1))
            ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun s => Z a s ω + h s) ∂P a -
          ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1))
            ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun s => Z 0 s ω + h s) ∂P 0) := by
        simp only [G]; ring
      rw [this, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hlip (by positivity)
    calc |G a - G 0|
        ≤ (2 : ℝ)⁻¹ * (2 * (2 * 2 + 1) * (2 * M) * (a * M)) := hGdiff
      _ ≤ a * L := by
          have hnn : 0 ≤ 2 * (2 * 2 + 1) * (2 * M) * (a * M) := by positivity
          have h1 : (2 : ℝ)⁻¹ * (2 * (2 * 2 + 1) * (2 * M) * (a * M)) ≤
              a * (2 * (2 * 2 + 1) * (2 * M) * M) := by linarith
          have h2 : a * (2 * (2 * 2 + 1) * (2 * M) * M) ≤ a * L :=
            mul_le_mul_of_nonneg_left (by simp only [L]; linarith) ha0
          exact h1.trans h2
      _ < ε := (lt_div_iff₀ hL).1 hdist
  change HasDerivWithinAt F (G 0) (Ici 0) 0
  exact hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun x hx => (hderiv_pos x hx).differentiableAt.differentiableWithinAt)
    (hF_cont.mono Ioi_subset_Ici_self) self_mem_nhdsWithin
    ((hG_tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr'
      (eventually_nhdsWithin_of_forall fun x hx => (hderiv_pos x hx).deriv.symm))

/-- **Random-bias right derivative of the free energy in a linear covariance increment**
(OpenAI, (5.7)): for a random bias `B : Ω₀ → α → ℝ` independent of the centered Gaussian fields
`Z a` with covariance `C + a K` (`a ≥ 0`), if `ω₀ ↦ ∫ log ∑ exp (Z 0 + B ω₀)` is integrable, then
`a ↦ ∫ ω₀, ∫ ω, log ∑_s exp (Z a s ω + B ω₀ s) ∂P a ∂P₀` has right derivative at `0` equal to
`½ ∫ ω₀, ∫ ω, ⟨K(σ¹, σ¹) - K(σ¹, σ²)⟩ ∂P 0 ∂P₀`. -/
theorem hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (hC : C.PosSemidef) (hK : K.PosSemidef)
    (hZ : ∀ a ≥ 0, HasGaussianLaw (fun ω s => Z a s ω) (P a))
    (hZ0 : ∀ a ≥ 0, ∀ s, ∫ ω, Z a s ω ∂P a = 0)
    (hZc : ∀ a ≥ 0, ∀ s s', ∫ ω, Z a s ω * Z a s' ω ∂P a = C s s' + a * K s s')
    {B : Ω₀ → α → ℝ} (hBm : ∀ s, Measurable (fun ω₀ => B ω₀ s))
    (hB0 : Integrable (fun ω₀ => ∫ ω, Real.log (∑ s, Real.exp (Z 0 s ω + B ω₀ s)) ∂P 0) P₀) :
    HasDerivWithinAt
      (fun a => ∫ ω₀, ∫ ω, Real.log (∑ s, Real.exp (Z a s ω + B ω₀ s)) ∂P a ∂P₀)
      ((2 : ℝ)⁻¹ * ∫ ω₀, ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1)) ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) ∂P 0 ∂P₀) (Ici 0) 0 := by
  let f : ℝ → Ω₀ → ℝ := fun a ω₀ => ∫ ω, Real.log (∑ s, Real.exp (Z a s ω + B ω₀ s)) ∂P a
  let g : Ω₀ → ℝ := fun ω₀ => (2 : ℝ)⁻¹ * ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1))
    ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) ∂P 0
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : α × α => |K p.1 p.2|
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (Classical.arbitrary _, Classical.arbitrary _))
  have hlip : ∀ a ≥ 0, ∀ ω₀, |f a ω₀ - f 0 ω₀| ≤ a * M := fun a ha ω₀ =>
    abs_integral_log_sum_exp_sub_le_of_covariance (δ := a * M)
      (hZ 0 le_rfl) (hZ a ha) (hZ0 0 le_rfl) (hZ0 a ha)
      (fun s s' => by
        rw [hZc a ha s s', hZc 0 le_rfl s s']
        simp only [zero_mul, add_zero, add_sub_cancel_left, abs_mul, abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left (hM (s, s')) ha) (B ω₀)
  have hfm : ∀ a ≥ 0, AEStronglyMeasurable (f a) P₀ := fun a ha => by
    have := (hZ a ha).isProbabilityMeasure
    have hjoint : AEStronglyMeasurable (fun p : Ω₀ × Ω a =>
        Real.log (∑ s, Real.exp (Z a s p.2 + B p.1 s))) (P₀.prod (P a)) :=
      (Finset.aemeasurable_fun_sum _ fun s _ =>
        (((hZ a ha).aemeasurable.eval s).comp_snd.add
          (hBm s).aemeasurable.comp_fst).exp).log.aestronglyMeasurable
    exact hjoint.integral_prod_right'
  have hfi : ∀ a ≥ 0, Integrable (f a) P₀ := fun a ha => by
    have hdiff : Integrable (fun ω₀ => f a ω₀ - f 0 ω₀) P₀ :=
      (integrable_const (a * M)).mono' ((hfm a ha).sub (hfm 0 le_rfl))
        (ae_of_all _ fun ω₀ => by rw [Real.norm_eq_abs]; exact hlip a ha ω₀)
    exact (hdiff.add hB0).congr (ae_of_all _ fun ω₀ => sub_add_cancel (f a ω₀) (f 0 ω₀))
  have hpt : ∀ ω₀, Tendsto (fun a => (f a ω₀ - f 0 ω₀) / a) (nhdsWithin 0 (Ioi 0)) (𝓝 (g ω₀)) := by
    intro ω₀
    have hd := hasDerivWithinAt_Ici_integral_log_sum_exp_of_covariance hC hK hZ hZ0 hZc (B ω₀)
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    rw [Ici_sdiff_left] at hd
    refine hd.congr fun a => ?_
    simp only [slope_def_field, sub_zero, f]
  have hdom : ∀ᶠ a in nhdsWithin (0 : ℝ) (Ioi 0), ∀ᵐ ω₀ ∂P₀,
      ‖(f a ω₀ - f 0 ω₀) / a‖ ≤ M := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    refine ae_of_all _ fun ω₀ => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ha]
    exact (div_le_iff₀ ha).2 (by linarith [hlip a ha.le ω₀])
  have hmeas_slope : ∀ᶠ a in nhdsWithin (0 : ℝ) (Ioi 0),
      AEStronglyMeasurable (fun ω₀ => (f a ω₀ - f 0 ω₀) / a) P₀ := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    simpa only [div_eq_mul_inv, Pi.sub_apply] using ((hfm a ha.le).sub (hfm 0 le_rfl)).mul_const a⁻¹
  have htend := tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    hmeas_slope hdom (integrable_const M) (ae_of_all _ hpt)
  have hslope_eq : ∀ᶠ a in nhdsWithin (0 : ℝ) (Ioi 0),
      (∫ ω₀, (f a ω₀ - f 0 ω₀) / a ∂P₀) =
        ((∫ ω₀, f a ω₀ ∂P₀) - ∫ ω₀, f 0 ω₀ ∂P₀) / a := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [integral_div, integral_sub (hfi a ha.le) (hfi 0 le_rfl)]
  have hgoal : Tendsto (fun a => ((∫ ω₀, f a ω₀ ∂P₀) - ∫ ω₀, f 0 ω₀ ∂P₀) / a)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ ω₀, g ω₀ ∂P₀)) :=
    htend.congr' hslope_eq
  rw [hasDerivWithinAt_iff_tendsto_slope]
  rw [Ici_sdiff_left]
  have hconst : ∫ ω₀, g ω₀ ∂P₀ = (2 : ℝ)⁻¹ * ∫ ω₀, ∫ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1))
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) ∂P 0 ∂P₀ :=
    integral_const_mul _ _
  rw [← hconst]
  refine hgoal.congr fun a => ?_
  simp only [slope_def_field, sub_zero, f]

/-- **Random-bias right derivative for an increment with a constant diagonal**: if, in
`hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance`, moreover `K s s = c` for
every `s`, then the right derivative at `0` is `½ (c - ∫ ω₀, ∫ ω, ⟨K(σ¹, σ²)⟩ ∂P 0 ∂P₀)`. -/
theorem hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance_of_diag
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (hC : C.PosSemidef) (hK : K.PosSemidef)
    (hZ : ∀ a ≥ 0, HasGaussianLaw (fun ω s => Z a s ω) (P a))
    (hZ0 : ∀ a ≥ 0, ∀ s, ∫ ω, Z a s ω ∂P a = 0)
    (hZc : ∀ a ≥ 0, ∀ s s', ∫ ω, Z a s ω * Z a s' ω ∂P a = C s s' + a * K s s')
    {B : Ω₀ → α → ℝ} (hBm : ∀ s, Measurable (fun ω₀ => B ω₀ s))
    (hB0 : Integrable (fun ω₀ => ∫ ω, Real.log (∑ s, Real.exp (Z 0 s ω + B ω₀ s)) ∂P 0) P₀)
    {c : ℝ} (hKdiag : ∀ s, K s s = c) :
    HasDerivWithinAt
      (fun a => ∫ ω₀, ∫ ω, Real.log (∑ s, Real.exp (Z a s ω + B ω₀ s)) ∂P a ∂P₀)
      ((2 : ℝ)⁻¹ * (c - ∫ ω₀, ∫ ω, ∫ σ, K (σ 0) (σ 1) ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) ∂P 0 ∂P₀)) (Ici 0) 0 := by
  refine (hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance P₀ hC hK hZ hZ0 hZc
    hBm hB0).congr_deriv ?_
  have := (hZ 0 le_rfl).isProbabilityMeasure
  have hZm := (hZ 0 le_rfl).aemeasurable
  have hinner : ∀ ω₀ ω, ∫ σ, (K (σ 0) (σ 0) - K (σ 0) (σ 1)) ∂(Measure.pi fun _ : Fin 2 =>
      Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) = c - ∫ σ, K (σ 0) (σ 1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) :=
    fun ω₀ ω => by
      have : IsProbabilityMeasure (Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) :=
        isProbabilityMeasure_tilted .of_finite
      simp_rw [hKdiag]
      rw [integral_sub (integrable_const _) .of_finite, integral_const, probReal_univ, one_smul]
  have houter : ∀ ω₀, ∫ ω, (c - ∫ σ, K (σ 0) (σ 1) ∂(Measure.pi fun _ : Fin 2 =>
      Measure.count.tilted fun s => Z 0 s ω + B ω₀ s)) ∂P 0 = c - ∫ ω, ∫ σ, K (σ 0) (σ 1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) ∂P 0 :=
    fun ω₀ => by
      rw [integral_sub (integrable_const _) (integrable_integral_pi_count_tilted_det
        (fun s => (hZm.eval s).add_const (B ω₀ s)) _), integral_const, probReal_univ, one_smul]
  have hint : Integrable (fun ω₀ => ∫ ω, ∫ σ, K (σ 0) (σ 1) ∂(Measure.pi fun _ : Fin 2 =>
      Measure.count.tilted fun s => Z 0 s ω + B ω₀ s) ∂P 0) P₀ :=
    (integrable_integral_pi_count_tilted_det (P := P₀.prod (P 0))
      (fun s => (hZm.eval s).comp_snd.add (hBm s).aemeasurable.comp_fst)
      fun σ : Fin 2 → α => K (σ 0) (σ 1)).integral_prod_left
  simp_rw [hinner, houter]
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul]

end Path

/-- **The Gibbs averages of the covariance are determined by the limiting free energy** (Panchenko,
Eqs. (3.96) and (3.98)). Consider centered Gaussian fields on finite sets with the covariances
`D i + x² n i C i`, where `n i > 0`. Let their mean free energies, divided by `n i`, converge to
`p x` for every `x`. If `p` is differentiable at `t`, then `t 𝔼⟨C i (σ¹, σ¹) - C i (σ¹, σ²)⟩`
converges to `p' t`, for the Gibbs measures of every Gaussian field `H i` with the covariance
`D i + t² n i C i`. -/
theorem tendsto_mul_integral_covariance_sub_deriv {ι : Type*} {l : Filter ι} {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
    {D C : ∀ i, Matrix (α i) (α i) ℝ} (hD : ∀ i, (D i).PosSemidef) (hC : ∀ i, (C i).PosSemidef)
    {n : ι → ℝ} (hn : ∀ᶠ i in l, 0 < n i) {p : ℝ → ℝ}
    (hp : ∀ x, Tendsto (fun i => (∫ ω, Real.log (∑ a, Real.exp (ω a))
      ∂multivariateGaussian 0 (D i + (x ^ 2 * n i) • C i)) / n i) l (𝓝 (p x))) {t : ℝ}
    (hd : DifferentiableAt ℝ p t) {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} {H : ∀ i, Ω i → α i → ℝ}
    (hH : ∀ᶠ i in l, HasGaussianLaw (fun ω a => H i ω a) (μ i))
    (hH0 : ∀ᶠ i in l, ∀ a, ∫ ω, H i ω a ∂μ i = 0)
    (hHc : ∀ᶠ i in l, ∀ a b, ∫ ω, H i ω a * H i ω b ∂μ i = D i a b + t ^ 2 * n i * C i a b) :
    Tendsto (fun i => t * ∫ ω, ∫ σ, (C i (σ 0) (σ 0) - C i (σ 0) (σ 1))
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (H i ω)) ∂μ i) l (𝓝 (deriv p t)) := by
  have key : ∀ i, 0 < n i → _ := fun i hi =>
    convexOn_and_hasDerivAt_integral_log_sum_exp_of_covariance (hD i) ((hC i).smul hi.le)
      (P := fun x => multivariateGaussian 0 (D i + (x ^ 2 * n i) • C i))
      (Z := fun _ a (ω : EuclideanSpace ℝ (α i)) => ω a)
      (fun x => hasGaussianLaw_ofLp_multivariateGaussian _)
      (fun x => TauCeti.Probability.integral_eval_multivariateGaussian 0 _)
      (fun x a b => (integral_mul_eval_multivariateGaussian ((hD i).add ((hC i).smul
        (by positivity))) a b).trans (by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc])) fun _ => 0
  simp only [add_zero] at key
  refine tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo (a := t - 1) (b := t + 1)
    (f := fun i x => (∫ ω, Real.log (∑ a, Real.exp (ω a))
      ∂multivariateGaussian 0 (D i + (x ^ 2 * n i) • C i)) / n i)
    ⟨by linarith, by linarith⟩ ?_ ?_ (fun s _ => hp s) hd
  · filter_upwards [hn] with i hi
    simp only [div_eq_inv_mul]
    exact ((key i hi).1.smul (inv_nonneg.2 hi.le)).subset (Set.subset_univ _) (convex_Ioo _ _)
  · filter_upwards [hn, hH, hH0, hHc] with i hi hH hH0 hHc
    convert ((key i hi).2 t).div_const (n i) using 1
    have h := integral_pi_count_tilted_eq_of_covariance (X := fun a ω => H i ω a) hH
      (hasGaussianLaw_ofLp_multivariateGaussian (D i + (t ^ 2 * n i) • C i)) hH0
      (TauCeti.Probability.integral_eval_multivariateGaussian 0 _) (fun a b => by
        rw [integral_mul_eval_multivariateGaussian ((hD i).add ((hC i).smul (by positivity))),
          hHc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]) (fun _ => 0)
      fun σ : Fin 2 → α i => C i (σ 0) (σ 0) - C i (σ 0) (σ 1)
    simp only [add_zero] at h
    simp only [Matrix.smul_apply, smul_eq_mul, ← mul_sub, integral_const_mul, h]
    field_simp

end ProbabilityTheory
