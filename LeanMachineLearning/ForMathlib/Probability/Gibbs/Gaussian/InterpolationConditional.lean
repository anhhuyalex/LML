/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.InterpolationReplica
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Replica derivative averaged over independent base disorder

Talagrand's Lemma 1.4.2 conditionally on a random base energy `B η`: the derivative of the
iterated average `𝔼_η 𝔼_ω ⟨Φ⟩` along the trigonometric path is the average of the conditional
derivative. If the two covariances differ by at most a constant, Grönwall's inequality bounds the
average of a nonnegative observable along the path by its value at the start.
-/

@[expose] public section

open MeasureTheory Filter Finset Function

namespace ProbabilityTheory

/-- **Lemma 1.4.2 with a random base energy.**  The base energy `B η` is part of the Gibbs
weight and depends on independent disorder `η ∼ P₀`; the Gaussian fields `X, Y` are independent
of it.  Only a.e. measurability of the base energy is needed: on a finite configuration set every
replica observable is bounded, so the conditional derivative has a constant bound. -/
theorem hasDerivAt_integral_conditional_replica_trig
    {Ω₀ Ω α R : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] [Nonempty α] [Fintype R]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {P : Measure Ω} {X Y : α → Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) (U : α → α → ℝ)
    (hU : ∀ a b, U a b = ∫ ω, Y a ω * Y b ω ∂P - ∫ ω, X a ω * X b ω ∂P)
    (B : Ω₀ → α → ℝ) (hB : ∀ a, AEMeasurable (fun η => B η a) P₀) (Φ : (R → α) → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∫ η, ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R =>
        Measure.count.tilted fun a => Real.cos s * X a ω + Real.sin s * Y a ω + B η a) ∂P ∂P₀)
      (∫ η, Real.sin t * Real.cos t * ∫ ω, ∫ τ : Option (Option R) → α,
        Φ (fun r => τ (some (some r))) *
          ((∑ r, ∑ r', U (τ (some (some r))) (τ (some (some r')))) -
            2 * Fintype.card R * ∑ r, U (τ (some (some r))) (τ (some none)) -
            Fintype.card R * U (τ (some none)) (τ (some none)) +
            Fintype.card R * (Fintype.card R + 1) * U (τ (some none)) (τ none))
        ∂(Measure.pi fun _ : Option (Option R) =>
          Measure.count.tilted fun a => Real.cos t * X a ω + Real.sin t * Y a ω + B η a)
        ∂P ∂P₀) t := by
  have hP := hXY.isProbabilityMeasure
  obtain ⟨M, hM⟩ := (Set.finite_range fun σ => |Φ σ|).bddAbove
  have hF (s : ℝ) : Integrable (fun η => ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R =>
      Measure.count.tilted fun a => Real.cos s * X a ω + Real.sin s * Y a ω + B η a) ∂P) P₀ :=
    ((memLp_integral_pi_count_tilted_of_bound (μ := P₀.prod P) 1
      (fun x a => Real.cos s * X a x.2 + Real.sin s * Y a x.2 + B x.1 a)
      (fun a => (((hXY.eval (Sum.inl a)).aemeasurable.comp_snd.const_mul _).add
        ((hXY.eval (Sum.inr a)).aemeasurable.comp_snd.const_mul _)).add (hB a).comp_fst)
      (fun _ => Φ) (fun _ => aemeasurable_const) M
      (ae_of_all _ fun _ σ => hM ⟨σ, rfl⟩)).integrable le_rfl).integral_prod_left
  obtain ⟨D, hD⟩ := Real.exists_forall_abs_sin_mul_cos_mul_le fun τ : Option (Option R) → α =>
    Φ (fun r => τ (some (some r))) *
      ((∑ r, ∑ r', U (τ (some (some r))) (τ (some (some r')))) -
        2 * Fintype.card R * ∑ r, U (τ (some (some r))) (τ (some none)) -
        Fintype.card R * U (τ (some none)) (τ (some none)) +
        Fintype.card R * (Fintype.card R + 1) * U (τ (some none)) (τ none))
  refine hasDerivAt_integral_of_norm_deriv_le_const (μ := P₀) D (fun s => (hF s).1) (hF t)
    (ae_of_all _ fun η s => ?_)
    (ae_of_all _ fun η s => hasDerivAt_integral_replica_trig hXY hX hY h0 U hU (B η) Φ s)
  simp only [← integral_const_mul]
  exact abs_integral_integral_le_of_forall_le P _ _ (hD s)

/-- **Uniform bound on the replica covariance combination** of the Gaussian interpolation formula:
for a kernel bounded by `C` and `n` replicas it is at most `2 n (2 n + 1) C`. -/
theorem abs_replica_covariance_combination_le {R α : Type*} [Fintype R]
    (U : α → α → ℝ) (C : ℝ)
    (hU : ∀ a b, |U a b| ≤ C) (τ : Option (Option R) → α) :
    |(∑ r : R, ∑ r' : R, U (τ (some (some r))) (τ (some (some r')))) -
        2 * (Fintype.card R : ℝ) *
          (∑ r : R, U (τ (some (some r))) (τ (some none))) -
        (Fintype.card R : ℝ) * U (τ (some none)) (τ (some none)) +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
          U (τ (some none)) (τ none)| ≤
      2 * (Fintype.card R : ℝ) * (2 * (Fintype.card R : ℝ) + 1) * C := by
  let n : ℝ := Fintype.card R
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hsum : ∀ r : R,
      |∑ r' : R, U (τ (some (some r))) (τ (some (some r')))| ≤ n * C := fun _ =>
    Finset.abs_sum_le_card_mul_of_abs_le _ fun _ => hU _ _
  have hdouble :
      |∑ r : R, ∑ r' : R, U (τ (some (some r))) (τ (some (some r')))| ≤
        n * (n * C) := Finset.abs_sum_le_card_mul_of_abs_le _ hsum
  have hsingle : |∑ r : R, U (τ (some (some r))) (τ (some none))| ≤ n * C :=
    Finset.abs_sum_le_card_mul_of_abs_le _ fun _ => hU _ _
  calc
    _ ≤ |∑ r : R, ∑ r' : R, U (τ (some (some r))) (τ (some (some r')))| +
        |2 * n * ∑ r : R, U (τ (some (some r))) (τ (some none))| +
        |n * U (τ (some none)) (τ (some none))| +
        |n * (n + 1) * U (τ (some none)) (τ none)| := by
          have h1 := abs_add_le
            ((∑ r : R, ∑ r' : R,
                U (τ (some (some r))) (τ (some (some r')))) -
              2 * n * ∑ r : R, U (τ (some (some r))) (τ (some none)) -
              n * U (τ (some none)) (τ (some none)))
            (n * (n + 1) * U (τ (some none)) (τ none))
          have h2 := abs_sub
            ((∑ r : R, ∑ r' : R,
                U (τ (some (some r))) (τ (some (some r')))) -
              2 * n * ∑ r : R, U (τ (some (some r))) (τ (some none)))
            (n * U (τ (some none)) (τ (some none)))
          have h3 := abs_sub
            (∑ r : R, ∑ r' : R, U (τ (some (some r))) (τ (some (some r'))))
            (2 * n * ∑ r : R, U (τ (some (some r))) (τ (some none)))
          dsimp [n] at h1 h2 h3 ⊢
          linarith
    _ ≤ n * (n * C) + (2 * n) * (n * C) + n * C + (n * (n + 1)) * C := by
          simp only [abs_mul, abs_of_nonneg hn,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ n + 1)]
          gcongr
          · exact hU _ _
          · exact hU _ _
    _ = _ := by dsimp [n]; ring

/-- **Grönwall bound for a replica average along a Gaussian rotation.**  Let `X` and `Y` be
independent centered Gaussian fields whose covariances differ by at most `C`, and let `B η` be a
random base energy. For an observable `Φ ≥ 0` of `n` replicas, the average of `⟨Φ⟩` at the energy
`cos s * X + sin s * Y + B η` is at most `exp (n (2 n + 1) C sin² s)` times the average at
`X + B η`. -/
theorem integral_conditional_replica_trig_le
    {Ω₀ Ω α R : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] [Nonempty α] [Fintype R]
    (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀] {P : Measure Ω} {X Y : α → Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ a, ∫ ω, X a ω ∂P = 0) (hY : ∀ a, ∫ ω, Y a ω ∂P = 0)
    (h0 : ∀ a b, ∫ ω, X a ω * Y b ω ∂P = 0) {C : ℝ}
    (hC : ∀ a b, |∫ ω, Y a ω * Y b ω ∂P - ∫ ω, X a ω * X b ω ∂P| ≤ C)
    (B : Ω₀ → α → ℝ) (hB : ∀ a, AEMeasurable (fun η => B η a) P₀) {Φ : (R → α) → ℝ}
    (hΦ : ∀ σ, 0 ≤ Φ σ) {s : ℝ} (hs : s ∈ Set.Icc 0 (Real.pi / 2)) :
    (∫ η, ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R =>
        Measure.count.tilted fun a => Real.cos s * X a ω + Real.sin s * Y a ω + B η a) ∂P ∂P₀) ≤
      Real.exp (Fintype.card R * (2 * Fintype.card R + 1) * C * Real.sin s ^ 2) *
        ∫ η, ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R =>
          Measure.count.tilted fun a => X a ω + B η a) ∂P ∂P₀ := by
  have hP := hXY.isProbabilityMeasure
  set n : ℝ := (Fintype.card R : ℝ)
  set E : ℝ → Ω₀ → Ω → α → ℝ := fun s η ω a =>
    Real.cos s * X a ω + Real.sin s * Y a ω + B η a with hE
  set φ : ℝ → ℝ := fun s => ∫ η, ∫ ω, ∫ σ, Φ σ
    ∂(Measure.pi fun _ : R => Measure.count.tilted (E s η ω)) ∂P ∂P₀ with hφ
  have hd (s : ℝ) : ∃ d, HasDerivAt φ d s ∧ (s ∈ Set.Icc 0 (Real.pi / 2) →
      d ≤ 2 * (n * (2 * n + 1) * C) * (Real.sin s * Real.cos s) * φ s) := by
    refine ⟨_, hasDerivAt_integral_conditional_replica_trig P₀ hXY hX hY h0 _ (fun _ _ => rfl) B hB
      Φ s, fun hs => ?_⟩
    have hsc : 0 ≤ Real.sin s * Real.cos s :=
      (Real.sin_nonneg_and_cos_nonneg_of_mem_Icc hs).elim mul_nonneg
    set H : (Option (Option R) → α) → ℝ := fun τ =>
      Φ (fun r => τ (some (some r))) * (2 * n * (2 * n + 1) * C)
    obtain ⟨M, hM⟩ := (Set.finite_range fun τ => |H τ|).bddAbove
    have hXs (a : α) : AEMeasurable (fun ω => Real.cos s * X a ω + Real.sin s * Y a ω) P :=
      ((hXY.eval (Sum.inl a)).aemeasurable.const_mul _).add
        ((hXY.eval (Sum.inr a)).aemeasurable.const_mul _)
    have hmarg (η : Ω₀) (ω : Ω) : ∫ τ, H τ
        ∂(Measure.pi fun _ : Option (Option R) => Measure.count.tilted (E s η ω)) =
        (∫ σ, Φ σ ∂(Measure.pi fun _ : R => Measure.count.tilted (E s η ω))) *
          (2 * n * (2 * n + 1) * C) :=
      (integral_mul_const _ _).trans (congrArg (· * _) (integral_pi_comp_injective _
        ((Option.some_injective _).comp (Option.some_injective _)) Φ
        (measurable_of_finite _).aestronglyMeasurable))
    have hnest := abs_integral_integral_integral_le P₀ P
      (fun η ω => Measure.pi fun _ : Option (Option R) => Measure.count.tilted (E s η ω))
      (H := fun _ _ => H)
      (fun _ _ τ => abs_mul_le_mul_of_abs_le (abs_of_nonneg (hΦ _)).le
        (abs_replica_covariance_combination_le _ C hC τ))
      (fun _ _ => Integrable.of_finite)
      (fun η => (memLp_integral_pi_count_tilted_of_bound 1 (E s η)
        (fun a => (hXs a).add_const _) (fun _ => H) (fun _ => aemeasurable_const) M
        (ae_of_all _ fun _ σ => hM ⟨σ, rfl⟩)).integrable le_rfl)
      (((memLp_integral_pi_count_tilted_of_bound (μ := P₀.prod P) 1 (fun x => E s x.1 x.2)
        (fun a => (hXs a).comp_snd.add (hB a).comp_fst) (fun _ => H) (fun _ => aemeasurable_const) M
        (ae_of_all _ fun _ σ => hM ⟨σ, rfl⟩)).integrable le_rfl).integral_prod_left)
    simp_rw [hmarg, integral_mul_const] at hnest
    rw [integral_const_mul]
    calc _ ≤ Real.sin s * Real.cos s * (φ s * (2 * n * (2 * n + 1) * C)) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hnest) hsc
      _ = _ := by ring
  have h := Real.le_exp_mul_sin_sq_of_exists_hasDerivAt hd hs
  have hzero : φ 0 = ∫ η, ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R =>
      Measure.count.tilted fun a => X a ω + B η a) ∂P ∂P₀ := by
    simp only [hφ, hE, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
  rw [hzero] at h
  refine h.trans_eq ?_
  congr 2
  ring

end ProbabilityTheory
