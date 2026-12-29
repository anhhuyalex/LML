/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TrigSquareParam
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CavityRotation
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.Calculus.TiltedDerivBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedPi
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.TiltedRotationBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.TiltedSteinRatio
import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedReplicaAverage
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct

/-!
# Interpolation between two new Gaussian fields

An old system with the Gibbs laws `μ.tilted (E ω)` receives one new term `u (S)` in its energy,
where `S = √v (X ⬝ᵥ w + X' ⬝ᵥ ξ) + √(1 - v) (Y ⬝ᵥ w + Y' ⬝ᵥ ξ)` interpolates between two Gaussian
fields.
The coefficients depend on a label of the old state, which takes finitely many values. The standard
Gaussian vector `w` is shared by the replicas, and every replica has its own `ξ`. This file has the
derivative in `v` of the averages of `f ∏ r, ψ r (S r)`, where `f` depends on the old states of `n`
replicas. This is the form of the derivatives (2.41) and (2.40) in Talagrand, Lemma 2.3.2.

The proofs use the angle `s` with `√v = cos s` and `√(1 - v) = sin s`, and
`HasDerivAt.sqrt_sqrt_one_sub_of_cos_sin` goes back to `v`.

## Main declarations

* `MeasureTheory.integrable_and_abs_integral_integral_pi_tilted_prod_le`: the replica averages of an
  old observable times an integrable function of the new coordinates.
* `ProbabilityTheory.hasDerivAt_integral_prod_comp_cavity_field`: the derivative before the
  integration by parts.
* `ProbabilityTheory.hasDerivAt_integral_prod_comp_cavity_field_ibp`: the derivative after the
  integration by parts, for independent fields with the same variance.
* `ProbabilityTheory.exists_hasDerivAt_integral_prod_comp_cavity_field_abs_le`: a bound for the
  derivative, if the covariances of the two fields are close.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace MeasureTheory

/-- **Old observables times functions of the new coordinates.** An old system has the Gibbs laws
`μ.tilted (E ω)`. Every replica gets new independent coordinates with the law `γ`, and the energy
gets a term `V w` with `|V w| ≤ B`, where `w` is new disorder with the law `ρ`. Let `J` be bounded
by the product of an old observable `f`, whose average of `|f|` is integrable, and of an integrable
function `g` of `w` and of the new coordinates. Then the replica average of `J` is integrable, and
for every `ω` with `f ω` integrable its integral over `w` is at most `exp (2 |κ| B) ∫ g` times the
old average of `|f ω|`. -/
theorem integrable_and_abs_integral_integral_pi_tilted_prod_le {Ω W α β R κ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace α] [MeasurableSpace β] [Fintype R]
    [Fintype κ] (P : Measure Ω) (ρ : Measure W) [SFinite ρ] (μ : Measure α)
    [IsFiniteMeasure μ] [NeZero μ] (γ : Measure β) [IsProbabilityMeasure γ] {E : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hEi : ∀ ω, Integrable (fun a => Real.exp (E ω a)) μ) {f : Ω → (R → α) → ℝ}
    (hfi : ∀ᵐ ω ∂P, Integrable (f ω) (Measure.pi fun _ : R => μ.tilted (E ω)))
    (hfi₁ : Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ.tilted (E ω))) P)
    {V : W → α × β → ℝ} (hV : Measurable fun p : W × (α × β) => V p.1 p.2) {B : ℝ}
    (hB : ∀ w x, |V w x| ≤ B) {e : R → κ} (he : Function.Injective e) {g : W → (κ → β) → ℝ}
    (hg : Integrable (fun p : W × (κ → β) => g p.1 p.2) (ρ.prod (Measure.pi fun _ => γ)))
    {J : Ω × W → (κ → α × β) → ℝ}
    (hJ : Measurable fun p : (Ω × W) × (κ → α × β) => J p.1 p.2)
    (hJg : ∀ p a, |J p a| ≤ |f p.1 fun r => (a (e r)).1| * g p.2 fun k => (a k).2) :
    Integrable (fun p : Ω × W => ∫ a, J p a
        ∂(Measure.pi fun _ : κ => ((μ.tilted (E p.1)).prod γ).tilted (V p.2))) (P.prod ρ) ∧
      ∀ ω, Integrable (f ω) (Measure.pi fun _ : R => μ.tilted (E ω)) → |∫ w, ∫ a, J (ω, w) a
          ∂(Measure.pi fun _ : κ => ((μ.tilted (E ω)).prod γ).tilted (V w)) ∂ρ| ≤
        Real.exp (2 * (Fintype.card κ : ℝ) * B) *
          (∫ p : W × (κ → β), g p.1 p.2 ∂(ρ.prod (Measure.pi fun _ => γ))) *
          ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) := by
  have hμ ω : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hEi ω)
  have hle ω (hω : Integrable (f ω) (Measure.pi fun _ : R => μ.tilted (E ω))) w
      (hw : Integrable (g w) (Measure.pi fun _ => γ)) :
      |∫ a, J (ω, w) a ∂(Measure.pi fun _ : κ => ((μ.tilted (E ω)).prod γ).tilted (V w))| ≤
        Real.exp (2 * (Fintype.card κ : ℝ) * B) *
          ((∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ.tilted (E ω))) *
            ∫ η, g w η ∂(Measure.pi fun _ : κ => γ)) := by
    have hp := measurePreserving_pi_comp_injective (μ.tilted (E ω)) he
    have hp₂ := measurePreserving_arrowProdEquivProdArrow α β κ (fun _ => μ.tilted (E ω)) fun _ => γ
    have hi := (hp.integrable_comp_of_integrable hω.abs).mul_prod hw
    have hVw : Measurable (V w) := hV.comp measurable_prodMk_left
    have hK := exp_le_exp_div_mul_integral_exp (μ := (μ.tilted (E ω)).prod γ) hVw.aemeasurable
      (ae_of_all _ (hB w))
    rw [probReal_univ, div_one] at hK
    rw [pi_tilted_eq_tilted_pi]
    refine (abs_integral_tilted_le_mul_integral_of_exp_le_mul (A := Fintype.card κ * B)
      (fun a => (Finset.sum_le_sum fun i _ => le_of_abs_le (hB w (a i))).trans_eq (by simp))
      (K := Real.exp (2 * (Fintype.card κ : ℝ) * B)) ?_ (hp₂.integrable_comp_of_integrable hi)
      (hJg (ω, w))).trans_eq (congrArg _ ?_)
    · have hexp : Real.exp (2 * (Fintype.card κ : ℝ) * B) = Real.exp (2 * B) ^ Fintype.card κ := by
        rw [mul_right_comm, mul_comm _ (Fintype.card κ : ℝ), Real.exp_natCast_mul]
      rw [integral_pi_exp_sum, hexp, Real.exp_natCast_mul, ← mul_pow]
      exact pow_le_pow_left₀ (Real.exp_pos B).le hK _
    · refine (hp₂.integral_comp' (g := fun p : (κ → α) × (κ → β) =>
        |f ω fun r => p.1 (e r)| * g w p.2)).trans ((integral_prod_mul (fun a : κ → α =>
          |f ω fun r => a (e r)|) (g w)).trans (congrArg (· * _) ?_))
      rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
        (hp.map_eq ▸ hω.abs.aestronglyMeasurable)]
  have hgw := hg.prod_right_ae
  refine ⟨((hfi₁.mul_prod hg.integral_prod_left).const_mul
    (Real.exp (2 * (Fintype.card κ : ℝ) * B))).mono'
    (measurable_integral_pi_tilted_prod_tilted μ γ hE hEi (V := fun p => V p.2)
      (hV.comp (by fun_prop : Measurable fun p : (Ω × W) × (α × β) => (p.1.2, p.2)))
        hJ).aestronglyMeasurable ?_, fun ω hω => ?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hfi,
      Measure.quasiMeasurePreserving_snd.ae hgw] with p hp hw using hle p.1 hp p.2 hw
  · refine (abs_integral_le_const_mul_integral ρ hg.integral_prod_left
      (K := Real.exp (2 * (Fintype.card κ : ℝ) * B) *
        ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ.tilted (E ω)))
      (hgw.mono fun w hw => (hle ω hω w hw).trans_eq (mul_assoc _ _ _).symm)).trans_eq ?_
    rw [integral_prod _ hg]
    exact mul_right_comm _ _ _

end MeasureTheory

namespace ProbabilityTheory

/-- The standard Gaussian law of a vector with the index set `K`. -/
local notation "γ[" K "]" => Measure.pi fun _ : K => gaussianReal 0 1

/-- The integral of the four groups of covariance terms. -/
private theorem integral_neg_groups {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F G H : Ω → ℝ} (hF : Integrable F P) (hG : Integrable G P) (hH : Integrable H P) (n m : ℝ) :
    ∫ ω, (-F ω - -(n * G ω) - -(n * G ω) + -(m * H ω)) ∂P =
      -∫ ω, F ω ∂P + 2 * n * ∫ ω, G ω ∂P - m * ∫ ω, H ω ∂P := by
  have h₁ : Integrable (fun ω => -F ω) P := hF.neg
  have h₂ : Integrable (fun ω => 2 * n * G ω) P := hG.const_mul _
  have hadd := integral_add h₁ h₂
  have hsub := integral_sub (h₁.add h₂) (hH.const_mul m)
  simp only [Pi.add_apply, integral_neg, integral_const_mul] at hadd hsub
  rw [hadd] at hsub
  exact (integral_congr_ae (ae_of_all _ fun ω => by ring)).trans hsub

/-- The average of a finite sum of partial integrals is the sum of the integrals over the product
space. -/
private theorem integral_sum_integral_prod {Ω W ι : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} [SFinite P] {ρ : Measure W} [SFinite ρ] (s : Finset ι) {F : ι → Ω × W → ℝ}
    (hF : ∀ i ∈ s, Integrable (F i) (P.prod ρ)) :
    ∫ ω, ∑ i ∈ s, ∫ w, F i (ω, w) ∂ρ ∂P = ∑ i ∈ s, ∫ p, F i p ∂(P.prod ρ) :=
  (integral_finsetSum _ fun i hi => (hF i hi).integral_prod_left).trans
    (Finset.sum_congr rfl fun i hi => (integral_prod _ (hF i hi)).symm)

section Derivatives

variable {Ω α L K₁ K₂ R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Finite L]
  [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype K₁] [Fintype K₂] [Fintype R]
  [DecidableEq R] (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) [IsFiniteMeasure μ]
  [NeZero μ] {E : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
  (hEi : ∀ ω, Integrable (fun a => Real.exp (E ω a)) μ) {π : α → L} (hπ : Measurable π)
  (X Y : L → K₁ → ℝ) (X' Y' : L → K₂ → ℝ) {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : Differentiable ℝ u)
  (hB : ∀ x, |u x| ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁) {ψ : R → ℝ → ℝ} {M₀ M₁ M₂ : R → ℝ}
  (hψd : ∀ r, Differentiable ℝ (ψ r)) (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r)
  (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁ r) {f : Ω → (R → α) → ℝ}
  (hf : Measurable fun p : Ω × (R → α) => f p.1 p.2)
  (hfi : ∀ᵐ ω ∂P, Integrable (f ω) (Measure.pi fun _ : R => μ.tilted (E ω)))
  (hfi₁ : Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ.tilted (E ω))) P)

/-- The combination `x (X ⬝ᵥ w + X' ⬝ᵥ ξ) + y (Y ⬝ᵥ w + Y' ⬝ᵥ ξ)` of the two new fields, with the
shared Gaussian vector `w` and the state `a`. -/
local notation "S[" x ", " y ", " w ", " a "]" =>
  x * (X (π (Prod.fst a)) ⬝ᵥ w + X' (π (Prod.fst a)) ⬝ᵥ Prod.snd a) +
    y * (Y (π (Prod.fst a)) ⬝ᵥ w + Y' (π (Prod.fst a)) ⬝ᵥ Prod.snd a)

/-- The Gibbs law of one replica, with the new term `u (S)` in the energy. -/
local notation "ν[" x ", " y ", " p "]" =>
  Measure.tilted (Measure.prod (Measure.tilted μ (E (Prod.fst p))) γ[K₂])
    fun a : α × (K₂ → ℝ) => u (S[x, y, Prod.snd p, a])

/-- The derivative of `ψ r * exp u` relative to `exp u`. -/
local notation "ψ₁[" r ", " x "]" => deriv (ψ r) x + ψ r x * deriv u x

omit [Fintype R] [DecidableEq R] in
include hπ in
private theorem measurable_two_field (x y : ℝ) :
    Measurable fun p : (K₁ → ℝ) × (α × (K₂ → ℝ)) => S[x, y, p.1, p.2] :=
  ((measurable_dotProduct_label_add_dotProduct_label hπ X X').const_mul x).add
    ((measurable_dotProduct_label_add_dotProduct_label hπ Y Y').const_mul y)

omit [IsProbabilityMeasure P] in
include hE hEi hπ hu hB hf hfi hfi₁ in
omit [DecidableEq R] in
/-- The velocity of the rotated field times a bounded function of the new fields and an old
observable: integrability, and a bound for a fixed old system that is uniform in the angle. -/
private theorem exists_integrable_integral_velocity_mul_and_abs_le {κ : Type*} [Fintype κ]
    {e : R → κ} (he : Function.Injective e) (k : κ) {C : ℝ}
    {H : ℝ → (K₁ → ℝ) → (κ → α × (K₂ → ℝ)) → ℝ}
    (hH : ∀ s, Measurable fun p : (K₁ → ℝ) × (κ → α × (K₂ → ℝ)) => H s p.1 p.2)
    (hHC : ∀ s w a, |H s w a| ≤ C) :
    ∃ K, ∀ s, Integrable (fun p : Ω × (K₁ → ℝ) => ∫ a : κ → α × (K₂ → ℝ),
        f p.1 (fun r => (a (e r)).1) * S[-Real.sin s, Real.cos s, p.2, a k] * H s p.2 a
          ∂(Measure.pi fun _ : κ => ν[Real.cos s, Real.sin s, p])) (P.prod γ[K₁]) ∧
      ∀ ω, Integrable (f ω) (Measure.pi fun _ : R => μ.tilted (E ω)) →
        |∫ w, ∫ a : κ → α × (K₂ → ℝ),
          f ω (fun r => (a (e r)).1) * S[-Real.sin s, Real.cos s, w, a k] * H s w a
            ∂(Measure.pi fun _ : κ => ν[Real.cos s, Real.sin s, (ω, w)]) ∂γ[K₁]| ≤
        K * ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ.tilted (E ω)) := by
  have := Fintype.ofFinite L
  let g (w : K₁ → ℝ) (η : κ → K₂ → ℝ) : ℝ :=
    (∑ m, ∑ j, (|X m j| + |Y m j|) * |w j| + ∑ m, ∑ j, (|X' m j| + |Y' m j|) * |η k j|) * C
  have hg : Integrable (fun p : (K₁ → ℝ) × (κ → K₂ → ℝ) => g p.1 p.2)
      (γ[K₁].prod (Measure.pi fun _ : κ => γ[K₂])) :=
    (((integrable_sum_sum_mul_abs_pi_gaussianReal X Y).comp_fst _).add
      ((integrable_comp_eval (μ := fun _ : κ => γ[K₂]) (i := k)
        (integrable_sum_sum_mul_abs_pi_gaussianReal X' Y')).comp_snd _)).mul_const C
  refine ⟨_, fun s => integrable_and_abs_integral_integral_pi_tilted_prod_le P γ[K₁] μ γ[K₂] hE
    hEi hfi hfi₁ (V := fun w a => u (S[Real.cos s, Real.sin s, w, a]))
      (hu.continuous.measurable.comp (measurable_two_field hπ X Y X' Y' _ _)) (fun _ _ => hB _) he
      (g := g) hg (J := fun p a => f p.1 (fun r => (a (e r)).1) *
        S[-Real.sin s, Real.cos s, p.2, a k] * H s p.2 a) ?_ fun p a => ?_⟩
  · refine ((hf.comp (by fun_prop : Measurable fun p : (Ω × (K₁ → ℝ)) × (κ → α × (K₂ → ℝ)) =>
      (p.1.1, fun r => (p.2 (e r)).1))).mul ((measurable_two_field hπ X Y X' Y' _ _).comp
        (by fun_prop : Measurable fun p : (Ω × (K₁ → ℝ)) × (κ → α × (K₂ → ℝ)) =>
          (p.1.2, p.2 k)))).mul ((hH s).comp (by fun_prop :
          Measurable fun p : (Ω × (K₁ → ℝ)) × (κ → α × (K₂ → ℝ)) => (p.1.2, p.2)))
  · rw [mul_assoc]
    exact abs_mul_le_mul_of_abs_le le_rfl (abs_mul_le_mul_of_abs_le
      (abs_neg_sin_mul_add_cos_mul_dotProduct_le X Y X' Y' s _ p.2 _) (hHC s _ _))

include hE hEi hπ hu hB hD₁ hψd hM₀ hM₁ hf hfi hfi₁ in
/-- The derivative in the angle, before the integration by parts. -/
private theorem hasDerivAt_integral_prod_comp_rotation (s₀ : ℝ) :
    HasDerivAt (fun s => ∫ p, ∫ a : R → α × (K₂ → ℝ),
        f p.1 (fun r => (a r).1) * ∏ r, ψ r (S[Real.cos s, Real.sin s, p.2, a r])
          ∂(Measure.pi fun _ : R => ν[Real.cos s, Real.sin s, p]) ∂(P.prod γ[K₁]))
      (∑ i, ∫ p, ∫ a : R → α × (K₂ → ℝ),
          f p.1 (fun r => (a r).1) * S[-Real.sin s₀, Real.cos s₀, p.2, a i] *
            (ψ₁[i, S[Real.cos s₀, Real.sin s₀, p.2, a i]] *
              ∏ r ∈ Finset.univ.erase i, ψ r (S[Real.cos s₀, Real.sin s₀, p.2, a r]))
          ∂(Measure.pi fun _ : R => ν[Real.cos s₀, Real.sin s₀, p]) ∂(P.prod γ[K₁]) -
        Fintype.card R * ∫ p, ∫ a : Option R → α × (K₂ → ℝ),
          f p.1 (fun r => (a (some r)).1) * S[-Real.sin s₀, Real.cos s₀, p.2, a none] *
            ((∏ r, ψ r (S[Real.cos s₀, Real.sin s₀, p.2, a (some r)])) *
              deriv u (S[Real.cos s₀, Real.sin s₀, p.2, a none]))
          ∂(Measure.pi fun _ : Option R => ν[Real.cos s₀, Real.sin s₀, p])
          ∂(P.prod γ[K₁])) s₀ := by
  have hμ ω : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hEi ω)
  obtain ⟨-, hprod, hprod_i, -⟩ := abs_prod_tiltedDeriv_le hM₀ hM₁ hD₁
  have hψ r := (hψd r).continuous.measurable
  have hum := hu.continuous.measurable
  have hS {κ : Type _} [Fintype κ] (k : κ) (s : ℝ) := (measurable_two_field hπ X Y X' Y'
    (Real.cos s) (Real.sin s)).comp (by fun_prop :
      Measurable fun p : (K₁ → ℝ) × (κ → α × (K₂ → ℝ)) => (p.1, p.2 k))
  choose K hK using fun i : R => exists_integrable_integral_velocity_mul_and_abs_le P μ hE hEi hπ X
    Y X' Y' hu hB hf hfi hfi₁ Function.injective_id i
    (H := fun s w a => ψ₁[i, S[Real.cos s, Real.sin s, w, a i]] *
      ∏ r ∈ Finset.univ.erase i, ψ r (S[Real.cos s, Real.sin s, w, a r]))
    (fun s => ((((measurable_deriv _).comp (hS i s)).add (((hψ i).comp (hS i s)).mul
      ((measurable_deriv u).comp (hS i s))))).mul (Finset.measurable_prod _ fun r _ =>
        (hψ r).comp (hS r s))) fun s w a => hprod_i i fun r => S[Real.cos s, Real.sin s, w, a r]
  simp only [id_eq] at hK
  obtain ⟨K', hK'⟩ := exists_integrable_integral_velocity_mul_and_abs_le P μ hE hEi hπ X Y
    X' Y' hu hB hf hfi hfi₁ (Option.some_injective R) none
    (H := fun s w a => (∏ r, ψ r (S[Real.cos s, Real.sin s, w, a (some r)])) *
      deriv u (S[Real.cos s, Real.sin s, w, a none]))
    (fun s => (Finset.measurable_prod _ fun r _ => (hψ r).comp (hS (some r) s)).mul
      ((measurable_deriv u).comp (hS none s))) fun s w a =>
        abs_mul_le_mul_of_abs_le (hprod fun r => S[Real.cos s, Real.sin s, w, a (some r)]) (hD₁ _)
  have hF s := (measurable_and_integrable_integral_pi_tilted_prod_mul_prod_comp P γ[K₁] μ
    γ[K₂] hE hEi hf hfi hfi₁ (S := fun w a => S[Real.cos s, Real.sin s, w, a])
    (measurable_two_field hπ X Y X' Y' _ _) hum hB hψ hM₀).2
  have hd : ∀ᵐ ω ∂P, ∀ s, HasDerivAt (fun s => ∫ w, ∫ a : R → α × (K₂ → ℝ),
      f ω (fun r => (a r).1) * ∏ r, ψ r (S[Real.cos s, Real.sin s, w, a r])
        ∂(Measure.pi fun _ : R => ν[Real.cos s, Real.sin s, (ω, w)]) ∂γ[K₁]) _ s :=
    hfi.mono fun ω hω s => hasDerivAt_integral_gaussian_tilted_rotation (μ.tilted (E ω)) π hπ X Y X'
      Y' hu hB hD₁ ψ hψd hM₀ hM₁ hω s
  simp only [mul_assoc _ (∏ r, ψ r _) (deriv u _)] at hd
  refine ((hasDerivAt_integral_of_dominated_loc_of_hasDerivAt (μ := P) Filter.univ_mem
    (.of_forall fun s => (hF s).integral_prod_left.1) (hF s₀).integral_prod_left
    (bound := fun ω => (∑ i, K i + Fintype.card R * K') * ∫ a, |f ω a|
      ∂(Measure.pi fun _ : R => μ.tilted (E ω))) ?_ (hfi₁.const_mul _)
    (hd.mono fun _ h s _ => h s)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => integral_prod _ (hF s))).congr_deriv ?_
  · refine hfi.mono fun ω hω s _ => ?_
    rw [Real.norm_eq_abs, add_mul, Finset.sum_mul, mul_assoc]
    refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (hK i s).2 ω hω)) ?_)
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left ((hK' s).2 ω hω) (Nat.cast_nonneg _)
  · have hi (i : R) := (hK i s₀).1
    rw [integral_sub (integrable_finsetSum _ fun i _ => (hi i).integral_prod_left)
      ((hK' s₀).1.integral_prod_left.const_mul _), integral_finsetSum _ fun i _ =>
        (hi i).integral_prod_left, integral_const_mul, integral_prod _ (hK' s₀).1]
    exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => (integral_prod _ (hi i)).symm)

include hE hEi hπ hu hB hD₁ hψd hM₀ hM₁ hf hfi hfi₁ in
/-- **Derivative of the interpolation between two new fields, before the integration by parts.** An
old system with the Gibbs laws `μ.tilted (E ω)` receives the new term `u (S)` in its energy, where
`S = √v (X ⬝ᵥ w + X' ⬝ᵥ ξ) + √(1 - v) (Y ⬝ᵥ w + Y' ⬝ᵥ ξ)` and `0 < v < 1`. The coefficients depend
on a label of the old state, the standard Gaussian vector `w` is shared by the replicas and `ξ` is
not.
Let `S'` be the derivative of `S` in `v`. The average of `f ∏ r, ψ r (S r)`, for an old observable
`f` of `n` replicas, has a derivative with one term for each replica `i`, in which `ψ i (S i)` is
replaced by `S' i (ψ i' + ψ i u') (S i)`, and with `-n` times the average of
`f ∏ r, ψ r (S r) S' u' (S)`, where the last two fields belong to a fresh replica. -/
theorem hasDerivAt_integral_prod_comp_cavity_field {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v => ∫ p, ∫ a : R → α × (K₂ → ℝ),
        f p.1 (fun r => (a r).1) * ∏ r, ψ r (S[√v, √(1 - v), p.2, a r])
          ∂(Measure.pi fun _ : R => ν[√v, √(1 - v), p]) ∂(P.prod γ[K₁]))
      (∑ i, ∫ p, ∫ a : R → α × (K₂ → ℝ),
          f p.1 (fun r => (a r).1) * S[1 / (2 * √v), -(1 / (2 * √(1 - v))), p.2, a i] *
            (ψ₁[i, S[√v, √(1 - v), p.2, a i]] *
              ∏ r ∈ Finset.univ.erase i, ψ r (S[√v, √(1 - v), p.2, a r]))
          ∂(Measure.pi fun _ : R => ν[√v, √(1 - v), p]) ∂(P.prod γ[K₁]) -
        Fintype.card R * ∫ p, ∫ a : Option R → α × (K₂ → ℝ),
          f p.1 (fun r => (a (some r)).1) *
            S[1 / (2 * √v), -(1 / (2 * √(1 - v))), p.2, a none] *
            ((∏ r, ψ r (S[√v, √(1 - v), p.2, a (some r)])) * deriv u (S[√v, √(1 - v), p.2, a none]))
          ∂(Measure.pi fun _ : Option R => ν[√v, √(1 - v), p]) ∂(P.prod γ[K₁])) v := by
  have hcos := Real.cos_arccos (by linarith [Real.sqrt_nonneg v]) (Real.sqrt_le_one.2 hv.2.le)
  have hsin : Real.sin (Real.arccos √v) = √(1 - v) := by rw [Real.sin_arccos, Real.sq_sqrt hv.1.le]
  have h := hasDerivAt_integral_prod_comp_rotation P μ hE hEi hπ X Y X' Y' hu hB hD₁ hψd hM₀ hM₁ hf
    hfi hfi₁ (Real.arccos √v)
  simp only [hcos, hsin] at h
  have hx : √v ≠ 0 := (Real.sqrt_pos.2 hv.1).ne'
  have hy : √(1 - v) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hv.2)).ne'
  have hS (F A A' G : ℝ) : F * (1 / (2 * √v) * A + -(1 / (2 * √(1 - v))) * A') * G =
      -(1 / (√(1 - v) * √v)) / 2 * (F * (-√(1 - v) * A + √v * A') * G) := by
    field_simp
    ring
  refine (HasDerivAt.sqrt_sqrt_one_sub_of_cos_sin (Φ := fun x y => ∫ p, ∫ a : R → α × (K₂ → ℝ),
    f p.1 (fun r => (a r).1) * ∏ r, ψ r (S[x, y, p.2, a r])
      ∂(Measure.pi fun _ : R => ν[x, y, p]) ∂(P.prod γ[K₁])) hv h).congr_deriv ?_
  simp only [hS, integral_const_mul, ← Finset.mul_sum]
  ring

variable (hXY : ∀ l l', X l ⬝ᵥ Y l' = 0) (hXY' : ∀ l l', X' l ⬝ᵥ Y' l' = 0)
  (hvar : ∀ l, X l ⬝ᵥ X l + X' l ⬝ᵥ X' l = Y l ⬝ᵥ Y l + Y' l ⬝ᵥ Y' l)
  (hu₂ : Differentiable ℝ (deriv u)) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
  (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r))) (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂ r)

/-- The difference of the shared covariances of `X` and `Y` for the old states `a` and `b`. -/
local notation "C[" a ", " b "]" =>
  X (π (Prod.fst a)) ⬝ᵥ X (π (Prod.fst b)) - Y (π (Prod.fst a)) ⬝ᵥ Y (π (Prod.fst b))

omit [IsProbabilityMeasure P] in
include hE hEi hπ hu hB hf hfi hfi₁ in
omit [DecidableEq R] in
/-- An old observable times a covariance difference and a bounded function of the new fields has an
integrable replica average. -/
private theorem integrable_integral_mul_covariance_mul {κ : Type*} [Fintype κ] {e : R → κ}
    (he : Function.Injective e) (i j : κ) (x y : ℝ) {H : (K₁ → ℝ) → (κ → α × (K₂ → ℝ)) → ℝ}
    (hH : Measurable fun p : (K₁ → ℝ) × (κ → α × (K₂ → ℝ)) => H p.1 p.2) {K : ℝ}
    (hHK : ∀ w a, |H w a| ≤ K) :
    Integrable (fun p : Ω × (K₁ → ℝ) => ∫ a : κ → α × (K₂ → ℝ),
      f p.1 (fun r => (a (e r)).1) * C[a i, a j] * H p.2 a
        ∂(Measure.pi fun _ : κ => ν[x, y, p])) (P.prod γ[K₁]) := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_finite fun p : L × L => X p.1 ⬝ᵥ X p.2 - Y p.1 ⬝ᵥ Y p.2
  have hπ₂ : Measurable fun p : (Ω × (K₁ → ℝ)) × (κ → α × (K₂ → ℝ)) =>
      (π (p.2 i).1, π (p.2 j).1) := (hπ.comp (by fun_prop)).prodMk (hπ.comp (by fun_prop))
  refine (integrable_and_abs_integral_integral_pi_tilted_prod_le P γ[K₁] μ γ[K₂] hE hEi hfi hfi₁
    (V := fun w a => u (S[x, y, w, a])) (hu.continuous.measurable.comp
      (measurable_two_field hπ X Y X' Y' x y)) (fun _ _ => hB _) he (g := fun _ _ => M * K)
      (integrable_const _) (((hf.comp (by fun_prop : Measurable fun p :
        (Ω × (K₁ → ℝ)) × (κ → α × (K₂ → ℝ)) => (p.1.1, fun r => (p.2 (e r)).1))).mul
          ((measurable_of_finite fun p : L × L =>
            X p.1 ⬝ᵥ X p.2 - Y p.1 ⬝ᵥ Y p.2).comp hπ₂)).mul (hH.comp (by fun_prop :
            Measurable fun p : (Ω × (K₁ → ℝ)) × (κ → α × (K₂ → ℝ)) => (p.1.2, p.2))))
      fun p a => ?_).1
  rw [mul_assoc]
  exact abs_mul_le_mul_of_abs_le le_rfl (abs_mul_le_mul_of_abs_le (hM (_, _)) (hHK _ _))

omit [IsProbabilityMeasure P] in
include hE hEi hπ hu hB hD₁ hψd hM₀ hM₁ hf hfi hfi₁ in
/-- The three kinds of covariance terms after the integration by parts have integrable replica
averages. -/
private theorem integrable_covariance_groups (x y : ℝ) :
    (∀ i, ∀ j ∈ Finset.univ.erase i, Integrable (fun p => ∫ a : R → α × (K₂ → ℝ),
        f p.1 (fun r => (a r).1) * C[a i, a j] *
          (ψ₁[i, S[x, y, p.2, a i]] * ψ₁[j, S[x, y, p.2, a j]] *
            ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (S[x, y, p.2, a r]))
        ∂(Measure.pi fun _ : R => ν[x, y, p])) (P.prod γ[K₁])) ∧
      (∀ i, Integrable (fun p => ∫ a : Option R → α × (K₂ → ℝ),
        f p.1 (fun r => (a (some r)).1) * C[a (some i), a none] *
          (ψ₁[i, S[x, y, p.2, a (some i)]] *
            ∏ r ∈ Finset.univ.erase i, ψ r (S[x, y, p.2, a (some r)])) *
          deriv u (S[x, y, p.2, a none])
        ∂(Measure.pi fun _ : Option R => ν[x, y, p])) (P.prod γ[K₁])) ∧
      Integrable (fun p => ∫ a : Option (Option R) → α × (K₂ → ℝ),
        f p.1 (fun r => (a (some (some r))).1) * C[a (some none), a none] *
          (∏ r, ψ r (S[x, y, p.2, a (some (some r))])) * deriv u (S[x, y, p.2, a (some none)]) *
          deriv u (S[x, y, p.2, a none])
        ∂(Measure.pi fun _ : Option (Option R) => ν[x, y, p])) (P.prod γ[K₁]) := by
  obtain ⟨-, hprod, hprod_i, hprod_ij⟩ := abs_prod_tiltedDeriv_le hM₀ hM₁ hD₁
  have hS {κ : Type _} [Fintype κ] (k : κ) := (measurable_two_field hπ X Y X' Y' x y).comp
    (by fun_prop : Measurable fun p : (K₁ → ℝ) × (κ → α × (K₂ → ℝ)) => (p.1, p.2 k))
  have hψ {κ : Type _} [Fintype κ] r (k : κ) := (hψd r).continuous.measurable.comp (hS k)
  have hψ₁ {κ : Type _} [Fintype κ] r (k : κ) := ((measurable_deriv (ψ r)).comp (hS k)).add
    ((hψ r k).mul ((measurable_deriv u).comp (hS k)))
  have hdu {κ : Type _} [Fintype κ] (k : κ) := (measurable_deriv u).comp (hS k)
  have hI {κ : Type _} [Fintype κ] {e : R → κ} (he : Function.Injective e) (i j : κ) :=
    fun {H : (K₁ → ℝ) → (κ → α × (K₂ → ℝ)) → ℝ} hH {K : ℝ} =>
      integrable_integral_mul_covariance_mul P μ hE hEi hπ X Y X' Y' hu hB hf hfi hfi₁ he i j x y
        (H := H) hH (K := K)
  have h₁ i j (hij : j ∈ Finset.univ.erase i) := hI Function.injective_id i j
    (H := fun w a => ψ₁[i, S[x, y, w, a i]] * ψ₁[j, S[x, y, w, a j]] *
      ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (S[x, y, w, a r]))
    (((hψ₁ i i).mul (hψ₁ j j)).mul (Finset.measurable_prod _ fun r _ => hψ r r))
    fun w a => hprod_ij i j (Finset.ne_of_mem_erase hij).symm fun r => S[x, y, w, a r]
  have h₂ i := hI (Option.some_injective R) (some i) none
    (H := fun w a => ψ₁[i, S[x, y, w, a (some i)]] *
      (∏ r ∈ Finset.univ.erase i, ψ r (S[x, y, w, a (some r)])) *
        deriv u (S[x, y, w, a none]))
    (((hψ₁ i (some i)).mul (Finset.measurable_prod _ fun r _ => hψ r (some r))).mul (hdu none))
    fun w a => abs_mul_le_mul_of_abs_le
      (hprod_i i fun r => S[x, y, w, a (some r)]) (hD₁ _)
  have h₃ := hI ((Option.some_injective _).comp (Option.some_injective R)) (some none) none
    (H := fun w a => (∏ r, ψ r (S[x, y, w, a (some (some r))])) *
      deriv u (S[x, y, w, a (some none)]) * deriv u (S[x, y, w, a none]))
    (((Finset.measurable_prod _ fun r _ => hψ r (some (some r))).mul (hdu (some none))).mul
      (hdu none)) fun w a => abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le
        (hprod fun r => S[x, y, w, a (some (some r))]) (hD₁ _)) (hD₁ _)
  simp only [id_eq, Function.comp_apply, ← mul_assoc] at h₁ h₂ h₃ ⊢
  exact ⟨h₁, h₂, h₃⟩

include hE hEi hπ hu hB hD₁ hψd hM₀ hM₁ hf hfi hfi₁ hXY hXY' hvar hu₂ hD₂ hψ₂d hM₂ in
/-- **Derivative of the interpolation between two new fields, after the integration by parts.** The
system is that of `hasDerivAt_integral_prod_comp_cavity_field`. Let the two fields be independent
with the same variance, and let `C` be the difference of their shared covariances for two replicas.
The derivative is the sum of the averages of `f C(i, j) / 2` with the factors of two replicas
`i ≠ j` differentiated, minus `n` times the averages with one replica of `f` and one fresh replica,
plus `n (n + 1) / 2` times the average with two fresh replicas. -/
theorem hasDerivAt_integral_prod_comp_cavity_field_ibp {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun v => ∫ p, ∫ a : R → α × (K₂ → ℝ),
        f p.1 (fun r => (a r).1) * ∏ r, ψ r (S[√v, √(1 - v), p.2, a r])
          ∂(Measure.pi fun _ : R => ν[√v, √(1 - v), p]) ∂(P.prod γ[K₁]))
      ((∑ i, ∑ j ∈ Finset.univ.erase i, ∫ p, ∫ a : R → α × (K₂ → ℝ),
          f p.1 (fun r => (a r).1) * C[a i, a j] *
            (ψ₁[i, S[√v, √(1 - v), p.2, a i]] * ψ₁[j, S[√v, √(1 - v), p.2, a j]] *
              ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (S[√v, √(1 - v), p.2, a r]))
          ∂(Measure.pi fun _ : R => ν[√v, √(1 - v), p]) ∂(P.prod γ[K₁])) / 2 -
        Fintype.card R * ∑ i, ∫ p, ∫ a : Option R → α × (K₂ → ℝ),
          f p.1 (fun r => (a (some r)).1) * C[a (some i), a none] *
            (ψ₁[i, S[√v, √(1 - v), p.2, a (some i)]] *
              ∏ r ∈ Finset.univ.erase i, ψ r (S[√v, √(1 - v), p.2, a (some r)])) *
            deriv u (S[√v, √(1 - v), p.2, a none])
          ∂(Measure.pi fun _ : Option R => ν[√v, √(1 - v), p]) ∂(P.prod γ[K₁]) +
        Fintype.card R * (Fintype.card R + 1) / 2 *
          ∫ p, ∫ a : Option (Option R) → α × (K₂ → ℝ),
            f p.1 (fun r => (a (some (some r))).1) * C[a (some none), a none] *
              (∏ r, ψ r (S[√v, √(1 - v), p.2, a (some (some r))])) *
              deriv u (S[√v, √(1 - v), p.2, a (some none)]) *
              deriv u (S[√v, √(1 - v), p.2, a none])
            ∂(Measure.pi fun _ : Option (Option R) => ν[√v, √(1 - v), p]) ∂(P.prod γ[K₁])) v := by
  have hμ ω : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hEi ω)
  have hF s := (measurable_and_integrable_integral_pi_tilted_prod_mul_prod_comp P γ[K₁] μ
    γ[K₂] hE hEi hf hfi hfi₁ (S := fun w a => S[Real.cos s, Real.sin s, w, a])
    (measurable_two_field hπ X Y X' Y' _ _) hu.continuous.measurable hB
    (fun r => (hψd r).continuous.measurable) hM₀).2
  have hcos := Real.cos_arccos (by linarith [Real.sqrt_nonneg v]) (Real.sqrt_le_one.2 hv.2.le)
  have hsin : Real.sin (Real.arccos √v) = √(1 - v) := by rw [Real.sin_arccos, Real.sq_sqrt hv.1.le]
  have h := (hasDerivAt_integral_integral_gaussian_tilted_rotation_ibp P (fun ω => μ.tilted (E ω)) π
    hπ X Y X' Y' hXY hXY' hvar hu hu₂ hB hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hfi hfi₁
    (fun s => (hF s).integral_prod_left.1) (Real.arccos √v)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => integral_prod _ (hF s))
  simp only [hcos, hsin] at h
  refine (HasDerivAt.sqrt_sqrt_one_sub_of_cos_sin (Φ := fun x y => ∫ p, ∫ a : R → α × (K₂ → ℝ),
    f p.1 (fun r => (a r).1) * ∏ r, ψ r (S[x, y, p.2, a r])
      ∂(Measure.pi fun _ : R => ν[x, y, p]) ∂(P.prod γ[K₁])) hv h).congr_deriv ?_
  rw [mul_div_cancel_left₀ _
    (mul_pos (Real.sqrt_pos.2 (sub_pos.2 hv.2)) (Real.sqrt_pos.2 hv.1)).ne']
  obtain ⟨h₁, h₂, h₃⟩ := integrable_covariance_groups P μ hE hEi hπ X Y X' Y' hu hB hD₁ hψd hM₀ hM₁
    hf hfi hfi₁ √v √(1 - v)
  have hC (a b : L) : Y a ⬝ᵥ Y b - X a ⬝ᵥ X b = -(X a ⬝ᵥ X b - Y a ⬝ᵥ Y b) := (neg_sub _ _).symm
  have hC' (a : Option R → α × (K₂ → ℝ)) i : C[a none, a (some i)] = C[a (some i), a none] := by
    simp only [dotProduct_comm]
  simp only [hC, hC', mul_neg, neg_mul, integral_neg, Finset.sum_neg_distrib]
  refine (congrArg (fun z => -z / 2) (integral_neg_groups
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
      (h₁ i j hj).integral_prod_left) (integrable_finsetSum _ fun i _ =>
        (h₂ i).integral_prod_left) h₃.integral_prod_left _ _)).trans ?_
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
    (h₁ i j hj).integral_prod_left, integral_sum_integral_prod _ fun i _ => h₂ i,
    integral_prod _ h₃, Finset.sum_congr rfl fun i _ => integral_sum_integral_prod _ (h₁ i)]
  ring

end Derivatives

section TwoFields

variable {Ω α L K₁ K₂ R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Finite L]
  [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype K₁] [Fintype K₂] [Fintype R]
  (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ]
  {E : Ω → α → ℝ} {π : α → L} (X Y : L → K₁ → ℝ) (X' Y' : L → K₂ → ℝ) {u : ℝ → ℝ} {B D₁ D₂ : ℝ}
  {f : Ω → (R → α) → ℝ} {ψ : R → ℝ → ℝ} {M₀ M₁ M₂ : R → ℝ} {d : L → L → ℝ}
  {v ε m : ℝ}

/-- The new field at the parameter `v`, with the shared Gaussian vector `w` and the state `x`. -/
local notation "S[" v ", " w ", " x "]" =>
  Real.sqrt v * (X (π (Prod.fst x)) ⬝ᵥ w + X' (π (Prod.fst x)) ⬝ᵥ Prod.snd x) +
    Real.sqrt (1 - v) * (Y (π (Prod.fst x)) ⬝ᵥ w + Y' (π (Prod.fst x)) ⬝ᵥ Prod.snd x)

/-- The Gibbs law of one replica, with the new term `u (S)` in the energy. -/
local notation "ν[" v ", " p "]" =>
  Measure.tilted (Measure.prod (Measure.tilted μ (E (Prod.fst p))) γ[K₂])
    fun x : α × (K₂ → ℝ) => u (S[v, Prod.snd p, x])

/-- **Derivative of the interpolation between two new fields.** An old system with the Gibbs laws
`μ.tilted (E ω)` receives the new term `u (S)` in its energy, where
`S = √v (X ⬝ᵥ w + X' ⬝ᵥ ξ) + √(1 - v) (Y ⬝ᵥ w + Y' ⬝ᵥ ξ)` interpolates between two independent
Gaussian fields of the same variance. The coefficients depend on the old state, `w` is shared by the
replicas and `ξ` is not. The average of `f ∏ r, ψ r (S r)`, for an old observable `f`, is
differentiable in `v`. Let `d` control the difference of the covariances `Y ⬝ᵥ Y` and `X ⬝ᵥ X` up
to the constant `ε`, and let `m` bound the averages of `|f| d` at the same `v`, for all pairs of
the replicas of `f` and two fresh ones. Then the derivative is at most a constant times `m` plus
`ε` times the average of `|f|`. The constant does not depend on the bound for `u`. -/
theorem exists_hasDerivAt_integral_prod_comp_cavity_field_abs_le
    (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hEi : ∀ ω, Integrable (fun a => Real.exp (E ω a)) μ) (hπ : Measurable π)
    (hXY : ∀ l l', X l ⬝ᵥ Y l' = 0) (hXY' : ∀ l l', X' l ⬝ᵥ Y' l' = 0)
    (hvar : ∀ l, X l ⬝ᵥ X l + X' l ⬝ᵥ X' l = Y l ⬝ᵥ Y l + Y' l ⬝ᵥ Y' l)
    (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u)) (hB : ∀ x, |u x| ≤ B)
    (hD₁ : ∀ x, |deriv u x| ≤ D₁) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (hψd : ∀ r, Differentiable ℝ (ψ r)) (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
    (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁ r)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂ r)
    (hf : Measurable fun p : Ω × (R → α) => f p.1 p.2)
    (hfi : ∀ᵐ ω ∂P, Integrable (f ω) (Measure.pi fun _ : R => μ.tilted (E ω)))
    (hfi₁ : Integrable (fun ω => ∫ a, |f ω a| ∂(Measure.pi fun _ : R => μ.tilted (E ω))) P)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) (hd0 : ∀ l l', 0 ≤ d l l')
    (hd : ∀ l l', |Y l ⬝ᵥ Y l' - X l ⬝ᵥ X l'| ≤ d l l' + ε) (hm : ∀ i j : Option (Option R),
      i ≠ j → ∫ p : Ω × (K₁ → ℝ), ∫ a : Option (Option R) → α × (K₂ → ℝ),
        |f p.1 (fun r => (a (some (some r))).1)| * d (π (a i).1) (π (a j).1)
          ∂(Measure.pi fun _ : Option (Option R) => ν[v, p]) ∂(P.prod γ[K₁]) ≤ m) :
    ∃ y, HasDerivAt (fun v => ∫ p : Ω × (K₁ → ℝ), ∫ a : R → α × (K₂ → ℝ),
        f p.1 (fun r => (a r).1) * ∏ r, ψ r (S[v, p.2, a r])
          ∂(Measure.pi fun _ : R => ν[v, p]) ∂(P.prod γ[K₁])) y v ∧
      |y| ≤ Fintype.card R * (Fintype.card R + 1) * (1 + D₁) ^ 2 *
        (∏ r, (M₀ r + (M₁ r + M₀ r * D₁))) / 2 * (m + ε * ∫ p : Ω × (K₁ → ℝ),
          ∫ a : R → α × (K₂ → ℝ), |f p.1 fun r => (a r).1|
            ∂(Measure.pi fun _ : R => ν[v, p]) ∂(P.prod γ[K₁])) := by
  have hμ ω : IsProbabilityMeasure (μ.tilted (E ω)) := isProbabilityMeasure_tilted (hEi ω)
  have hS (s : ℝ) := ((measurable_dotProduct_label_add_dotProduct_label hπ X X').const_mul
    (Real.cos s)).add ((measurable_dotProduct_label_add_dotProduct_label hπ Y Y').const_mul
      (Real.sin s))
  have hJ (s : ℝ) := measurable_and_integrable_integral_pi_tilted_prod_mul_prod_comp P γ[K₁] μ
    γ[K₂] hE hEi hf hfi hfi₁ (S := fun w x => Real.cos s * (X (π x.1) ⬝ᵥ w + X' (π x.1) ⬝ᵥ x.2) +
      Real.sin s * (Y (π x.1) ⬝ᵥ w + Y' (π x.1) ⬝ᵥ x.2)) (hS s) hu.continuous.measurable hB
    (fun r => (hψd r).continuous.measurable) hM₀
  have hcos (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) : Real.cos (Real.arccos √v) = √v :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg v]) (Real.sqrt_le_one.2 hv.2.le)
  have hsin (v : ℝ) (hv : v ∈ Set.Ioo (0 : ℝ) 1) : Real.sin (Real.arccos √v) = √(1 - v) := by
    rw [Real.sin_arccos, Real.sq_sqrt hv.1.le]
  have hV : Measurable fun p : (K₁ → ℝ) × (α × (K₂ → ℝ)) => u (S[v, p.1, p.2]) := by
    have h := hu.continuous.measurable.comp (hS (Real.arccos √v))
    simp only [hcos v hv, hsin v hv] at h
    exact h
  have hpair (i j : Option (Option R)) := (integrable_and_integral_abs_mul_label_le_exp_mul P γ[K₁]
    μ γ[K₂] hE hEi hπ hf hfi hfi₁ (V := fun w x => u (S[v, w, x])) hV (fun _ _ => hB _) i j
    fun l l' => Y l ⬝ᵥ Y l' - X l ⬝ᵥ X l').2.1
  obtain ⟨z, hz, hzm⟩ :=
    exists_hasDerivAt_integral_integral_gaussian_tilted_rotation_abs_le_of_integral_pair_le P
      (fun ω => μ.tilted (E ω)) π hπ X Y X' Y' hXY hXY' hvar hu hu₂ hB hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁
      hM₂ hfi hfi₁ (fun s => ((hJ s).1.stronglyMeasurable.integral_prod_right'
        (ν := γ[K₁])).aestronglyMeasurable) (Real.arccos √v)
      (fun i j _ => by simpa only [hcos v hv, hsin v hv] using (hpair i j).integral_prod_left)
      fun i j hij => by
        simp only [hcos v hv, hsin v hv]
        exact (integral_prod _ (hpair i j)).symm.trans_le ((integral_abs_mul_label_le P γ[K₁] μ
          γ[K₂] hE hEi hπ hf hfi hfi₁ (V := fun w x => u (S[v, w, x])) hV (fun _ _ => hB _) i j hd0
          hd).trans (add_le_add_left (hm i j hij) _))
  refine ⟨-z / 2, (HasDerivAt.comp_arccos_sqrt_of_sin_cos hv.1 hv.2 hz).congr_of_eventuallyEq ?_,
    ?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hv] with v' hv'
    refine Eq.trans ?_ (integral_prod _ (hJ (Real.arccos √v')).2)
    simp only [hcos v' hv', hsin v' hv']
  · rw [abs_div, abs_neg, abs_two]
    exact (div_le_div_of_nonneg_right hzm zero_le_two).trans_eq (by ring)

end TwoFields

end ProbabilityTheory
