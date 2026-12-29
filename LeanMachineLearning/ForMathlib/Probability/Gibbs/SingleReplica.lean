/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiUnique
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaComparison
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Expected single-replica Gibbs averages

Basic facts on quantities `∫ ω, ∫ a, F ω a ∂(μ.tilted (E ω)) ∂P`: the expected Gibbs average of a
bounded observable (one replica), for a random energy `E ω`. They are the one-replica versions of
the statements of `ReplicaComparison`, `ReplicaEquivariance` and `ReplicaProduct`.

* `MeasureTheory.integrable_integral_tilted_of_abs_le`: a bounded jointly measurable observable has
  an integrable Gibbs average;
* `MeasureTheory.integral_integral_sq_le_of_abs_le`: the second moment of a bounded observable is
  between `0` and the square of its bound;
* `MeasureTheory.integral_tilted_le_exp_mul_of_abs_sub_le`,
  `MeasureTheory.integral_tilted_prod_comp_snd_le`: the same comparison for a fixed energy and an
  observable that need not be bounded, and the case of an energy on a product space that almost
  does not depend on the second coordinate;
* `MeasureTheory.integral_integral_tilted_le_exp_mul_of_abs_sub_le`: comparison of the Gibbs
  averages of a nonnegative observable for two energies at distance at most `C` (factor
  `exp (2 C)`);
* `MeasureTheory.integral_integral_tilted_le_add`: a pointwise inequality `F ≤ G + b` of bounded
  observables passes to the expected Gibbs averages;
* `MeasureTheory.integral_integral_tilted_comp_equiv`: the expected Gibbs average is invariant under
  a joint symmetry of the environment, the base measure and the energy (the one-replica case of
  `integral_integral_pi_tilted_comp_equiv`).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- **A bounded observable has an integrable Gibbs average.** If `E` and `Y` are jointly
measurable and `|Y| ≤ M`, then `ω ↦ ∫ a, Y ω a ∂(μ.tilted (E ω))` is integrable for every finite
measure on the environments. No normalization is needed: each `μ.tilted (E ω)` is zero or a
probability measure. -/
theorem integrable_integral_tilted_of_abs_le {μ : Measure α} {E Y : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) (hY : Measurable fun p : Ω × α => Y p.1 p.2)
    {M : ℝ} (hM : ∀ ω a, |Y ω a| ≤ M) {P : Measure Ω} [IsFiniteMeasure P] :
    Integrable (fun ω => ∫ a, Y ω a ∂(μ.tilted (E ω))) P :=
  Integrable.of_bound (measurable_integral_tilted_dep hE hY).aestronglyMeasurable |M|
    (Filter.Eventually.of_forall fun ω => norm_integral_le_of_forall_norm_le
      (abs_nonneg M) fun a => by rw [Real.norm_eq_abs]; exact (hM ω a).trans (le_abs_self M))

/-- **Second moment of a bounded observable.** For random laws `ν ω` and a law `P` of the
environment, each zero or a probability measure, `0 ≤ ∫ ω, ∫ a, F ω a ^ 2 ∂ν ω ∂P ≤ C ^ 2` when
`|F| ≤ C`. -/
theorem integral_integral_sq_le_of_abs_le {ν : Ω → Measure α}
    [∀ ω, IsZeroOrProbabilityMeasure (ν ω)] {P : Measure Ω} [IsZeroOrProbabilityMeasure P]
    {F : Ω → α → ℝ} {C : ℝ} (hC : ∀ ω a, |F ω a| ≤ C) :
    0 ≤ ∫ ω, ∫ a, F ω a ^ 2 ∂ν ω ∂P ∧ ∫ ω, ∫ a, F ω a ^ 2 ∂ν ω ∂P ≤ C ^ 2 := by
  refine ⟨integral_nonneg fun ω => integral_nonneg fun a => sq_nonneg _, ?_⟩
  have hin (ω : Ω) : ∫ a, F ω a ^ 2 ∂ν ω ≤ C ^ 2 := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs] using norm_integral_le_of_forall_norm_le (ρ := ν ω)
      (Y := fun a => F ω a ^ 2) (sq_nonneg C) fun a => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC ω a) 2
  refine (le_abs_self _).trans ?_
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_forall_norm_le (ρ := P)
    (Y := fun ω => ∫ a, F ω a ^ 2 ∂ν ω) (sq_nonneg C) fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun a => sq_nonneg _)]
      exact hin ω

section Comparison

variable {μ : Measure α} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
/-- **Comparison of one-replica averages, without randomness.** If `|E₁ - E₀| ≤ C`, the average
of a nonnegative function under `μ.tilted E₁` is at most `exp (2 C)` times its average under
`μ.tilted E₀`. The function need not be bounded. -/
theorem integral_tilted_le_exp_mul_of_abs_sub_le [NeZero μ] {E₀ E₁ : α → ℝ}
    (h0 : Integrable (fun a => Real.exp (E₀ a)) μ) (hm : Measurable fun a => E₁ a - E₀ a)
    {C : ℝ} (hC : ∀ a, |E₁ a - E₀ a| ≤ C) {f : α → ℝ} (hf0 : ∀ a, 0 ≤ f a)
    (hf : Integrable f (μ.tilted E₀)) :
    ∫ a, f a ∂(μ.tilted E₁) ≤ Real.exp (2 * C) * ∫ a, f a ∂(μ.tilted E₀) := by
  have : IsProbabilityMeasure (μ.tilted E₀) := isProbabilityMeasure_tilted h0
  have h := integral_pi_tilted_le_exp_mul_of_abs_sub_le (ι := Unit) h0 hm hC
    (Y := fun σ => f (σ ())) (fun σ => hf0 _) (integrable_comp_eval (i := ()) hf)
  simpa only [integral_pi_unique (ι := Unit), Fintype.card_unit, Nat.cast_one, mul_one] using h

/-- **The second coordinate under an almost decoupled energy.** Let `E` be an energy on a product
space that differs by at most `C` from an energy `E₀` of the first coordinate alone. Then the
Gibbs average of a nonnegative function of the second coordinate is at most `exp (2 C)` times its
average under the reference measure `ν`. The function need not be bounded. -/
theorem integral_tilted_prod_comp_snd_le {β : Type*} [MeasurableSpace β] [NeZero μ]
    {ν : Measure β} [IsProbabilityMeasure ν] {E₀ : α → ℝ} {E : α × β → ℝ}
    (hE₀ : Measurable E₀) (h0 : Integrable (fun a => Real.exp (E₀ a)) μ) (hE : Measurable E)
    {C : ℝ} (hC : ∀ p, |E p - E₀ p.1| ≤ C) {f : β → ℝ} (hf0 : ∀ b, 0 ≤ f b)
    (hf : Integrable f ν) :
    ∫ p, f p.2 ∂((μ.prod ν).tilted E) ≤ Real.exp (2 * C) * ∫ b, f b ∂ν := by
  have : IsProbabilityMeasure (μ.tilted E₀) := isProbabilityMeasure_tilted h0
  have h := integral_tilted_le_exp_mul_of_abs_sub_le (μ := μ.prod ν) (E₀ := fun p => E₀ p.1)
    (h0.comp_fst ν) (hE.sub (hE₀.comp measurable_fst)) hC (f := fun p => f p.2) (fun _ => hf0 _)
    (by rw [tilted_prod_comp_fst]; exact hf.comp_snd _)
  rwa [tilted_prod_comp_fst, integral_prod_fun_snd_of_isProbabilityMeasure] at h

/-- **Comparison of one-replica Gibbs averages.** For jointly measurable random energies
`E₀, E₁` bounded above with `|E₁ - E₀| ≤ C` and a jointly measurable observable `0 ≤ G ≤ M`
(which may depend on the environment), the expected Gibbs average under `E₁` is at most
`exp (2 C)` times that under `E₀`. This is the case of one replica of
`integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le`. -/
theorem integral_integral_tilted_le_exp_mul_of_abs_sub_le [NeZero μ] {E₀ E₁ : Ω → α → ℝ}
    (hE₀ : Measurable fun p : Ω × α => E₀ p.1 p.2) (hE₁ : Measurable fun p : Ω × α => E₁ p.1 p.2)
    {B : Ω → ℝ} (hB₀ : ∀ ω a, E₀ ω a ≤ B ω) {C : ℝ}
    (hC : ∀ ω a, |E₁ ω a - E₀ ω a| ≤ C) {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → α → ℝ} (hG : Measurable fun p : Ω × α => G p.1 p.2) {M : ℝ}
    (hG0 : ∀ ω a, 0 ≤ G ω a) (hGb : ∀ ω a, G ω a ≤ M) :
    ∫ ω, ∫ a, G ω a ∂(μ.tilted (E₁ ω)) ∂P ≤
      Real.exp (2 * C) * ∫ ω, ∫ a, G ω a ∂(μ.tilted (E₀ ω)) ∂P := by
  have h := integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le (ι := Unit) (μ := μ) hE₀ hE₁ hB₀
    hC (P := P) (G := fun ω σ => G ω (σ ()))
    (hG.comp (measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd))) (M := M)
    (fun ω σ => hG0 ω _) (fun ω σ => hGb ω _)
  simp only [integral_pi_unique (ι := Unit), Fintype.card_unit, Nat.cast_one, mul_one] at h
  exact h

end Comparison

section Monotone

variable {μ : Measure α} {E : Ω → α → ℝ}

/-- **Monotonicity of the expected Gibbs average with an additive constant.** If `F ≤ G + b`
pointwise for bounded jointly measurable observables, and the Gibbs laws are probability measures,
the same inequality holds for the expected Gibbs averages. -/
theorem integral_integral_tilted_le_add (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Ω → α → ℝ} (hF : Measurable fun p : Ω × α => F p.1 p.2)
    (hG : Measurable fun p : Ω × α => G p.1 p.2) {MF MG : ℝ} (hFb : ∀ ω a, |F ω a| ≤ MF)
    (hGb : ∀ ω a, |G ω a| ≤ MG) {b : ℝ} (h : ∀ ω a, F ω a ≤ G ω a + b) :
    ∫ ω, ∫ a, F ω a ∂(μ.tilted (E ω)) ∂P ≤ ∫ ω, ∫ a, G ω a ∂(μ.tilted (E ω)) ∂P + b := by
  have hsl {H : Ω → α → ℝ} (hH : Measurable fun p : Ω × α => H p.1 p.2) (ω : Ω) :
      Measurable (H ω) := hH.comp (f := fun a : α => (ω, a)) (measurable_const.prodMk measurable_id)
  have hint {H : Ω → α → ℝ} (hH : Measurable fun p : Ω × α => H p.1 p.2) {M : ℝ}
      (hb : ∀ ω a, |H ω a| ≤ M) (ω : Ω) : Integrable (H ω) (μ.tilted (E ω)) := by
    exact integrable_of_measurable_bound (hsl hH ω) (hb ω)
  have hin (ω : Ω) : ∫ a, F ω a ∂(μ.tilted (E ω)) ≤ ∫ a, G ω a ∂(μ.tilted (E ω)) + b := by
    calc _ ≤ ∫ a, (G ω a + b) ∂(μ.tilted (E ω)) :=
          integral_mono (hint hF hFb ω) ((hint hG hGb ω).add (integrable_const b)) (h ω)
      _ = _ := by rw [integral_add (hint hG hGb ω) (integrable_const b)]; simp
  calc _ ≤ ∫ ω, (∫ a, G ω a ∂(μ.tilted (E ω)) + b) ∂P :=
        integral_mono (integrable_integral_tilted_of_abs_le hE hF hFb)
          ((integrable_integral_tilted_of_abs_le hE hG hGb).add (integrable_const b)) hin
    _ = _ := by
        rw [integral_add (integrable_integral_tilted_of_abs_le hE hG hGb)
          (integrable_const b)]
        simp

/-- If two bounded observables differ by at most `δ`, their squared Gibbs averages differ
in the indicated direction by at most `(MF + MG) * δ`. -/
theorem integral_integral_tilted_sq_le_add_of_abs_sub_le
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Ω → α → ℝ} (hF : Measurable fun p : Ω × α => F p.1 p.2)
    (hG : Measurable fun p : Ω × α => G p.1 p.2) {MF MG δ : ℝ}
    (hFb : ∀ ω a, |F ω a| ≤ MF) (hGb : ∀ ω a, |G ω a| ≤ MG)
    (hδ : ∀ ω a, |F ω a - G ω a| ≤ δ) :
    ∫ ω, ∫ a, F ω a ^ 2 ∂(μ.tilted (E ω)) ∂P ≤
      (∫ ω, ∫ a, G ω a ^ 2 ∂(μ.tilted (E ω)) ∂P) + (MF + MG) * δ := by
  refine integral_integral_tilted_le_add hE hprob (hF.pow_const 2) (hG.pow_const 2)
    (fun ω a => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hFb ω a) 2)
    (fun ω a => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hGb ω a) 2)
    (fun ω a => ?_)
  have hdiff : F ω a ^ 2 - G ω a ^ 2 ≤ (MF + MG) * δ := by
    rw [sq_sub_sq]
    refine (le_abs_self _).trans ?_
    exact abs_mul_le_mul_of_abs_le ((abs_add_le _ _).trans (add_le_add (hFb ω a) (hGb ω a)))
      (hδ ω a)
  linarith

end Monotone

section Equivariance

variable {μ : Measure α} {E : Ω → α → ℝ} {P : Measure Ω}

/-- **Invariance of the expected Gibbs average under a symmetry.** Let `φ` and `ψ` be measurable
equivalences of the environment and of the configuration space preserving `P` and `μ`, and leaving
the energy invariant: `E (φ ω) (ψ a) = E ω a`. Then two observables with
`H (φ ω) (ψ a) = H' ω a` have the same expected Gibbs average. -/
theorem integral_integral_tilted_comp_equiv (φ : Ω ≃ᵐ Ω) (ψ : α ≃ᵐ α)
    (hP : MeasurePreserving φ P P) (hμ : MeasurePreserving ψ μ μ)
    (hE : ∀ ω a, E (φ ω) (ψ a) = E ω a) {H H' : Ω → α → ℝ}
    (hH : ∀ ω a, H (φ ω) (ψ a) = H' ω a) :
    ∫ ω, ∫ a, H ω a ∂(μ.tilted (E ω)) ∂P = ∫ ω, ∫ a, H' ω a ∂(μ.tilted (E ω)) ∂P := by
  have h := integral_integral_pi_tilted_comp_equiv (R := Unit) (μ := μ) (P := P) (E := E) φ ψ hP hμ
    hE (H := fun ω σ => H ω (σ default)) (H' := fun ω σ => H' ω (σ default))
    fun ω σ => hH ω (σ default)
  simpa only [integral_pi_unique] using h

end Equivariance

end MeasureTheory
