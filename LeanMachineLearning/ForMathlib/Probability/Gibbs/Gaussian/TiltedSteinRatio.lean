/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.UniformlyBounded
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivUpdate
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedReplicaFieldStein
public import TauCeti.Data.Finset.Option
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct

/-!
# Gaussian integration by parts for replica averages with potential energy

This file treats a replica Gibbs average whose energy is `u` applied to a Gaussian field
`S(q) = α_sh(π a) ⬝ᵥ w + α_aux(π a) ⬝ᵥ η`. The standard Gaussian vector `w` is shared by the
replicas, each replica has its own standard Gaussian vector `η`, and `π a` is a label in a finite
set. All results are instances of the two theorems of
`LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedReplicaFieldStein` for general random
fields. They are used for

1. Talagrand Section 2.3, Lemma 2.3.2 (the fixed-angle integration by parts (2.52)--(2.58),
   requiring only bounded `u, u', u'', u'''` without continuity of `u'''`);
2. Talagrand Section 2.3, Exercise 2.3.3 (the one-step time-derivative formula from (2.60)).

## Main declarations

* `ProbabilityTheory.stein_tilted_replica_ratio_mul_comp_log`: Stein's identity for the quenched
  average of a replica observable times a linear form of one replica, a product of functions of the
  fields, and a function of the logarithm of the partition function.
* `ProbabilityTheory.stein_tilted_replica_ratio`: the same identity without the last factor.
* `ProbabilityTheory.hasDerivAt_integral_gaussian_tilted_rotation`: the derivative of a quenched
  replica average along the Gaussian rotation `cos s X + sin s Y`.
* `ProbabilityTheory.hasDerivAt_integral_gaussian_tilted_rotation_ibp`: the same derivative after
  integration by parts, for orthogonal forms `X` and `Y` with equal variances.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators NNReal

namespace ProbabilityTheory

/-- A function with a differentiable product with `exp ∘ u` is differentiable when `u` is. -/
private theorem hasDerivAt_of_mul_exp {ψ u : ℝ → ℝ} {x a u' : ℝ}
    (h : HasDerivAt (fun x => ψ x * Real.exp (u x)) (a * Real.exp (u x)) x)
    (hu : HasDerivAt u u' x) : HasDerivAt ψ (a - ψ x * u') x := by
  have h1 := h.mul hu.neg.exp
  have h2 (y : ℝ) (z : ℝ) : z * Real.exp (u y) * Real.exp (-u y) = z := by
    rw [Real.exp_neg, mul_inv_cancel_right₀ (Real.exp_ne_zero _)]
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · exact (h2 y _).symm
  · simp only [Pi.neg_apply]
    linear_combination h2 x a - u' * h2 x (ψ x)

/-- If `ψ r exp u` has the bounded derivative `ψ' r exp u` and `u` is bounded, then `ψ r` has the
derivative `ψ' r - ψ r u'`, and `ψ r`, `ψ' r` are measurable and `ψ' r` is bounded. -/
private theorem factor_properties {R : Type*} {u : ℝ → ℝ} (hu : Differentiable ℝ u) {B : ℝ}
    (hB : ∀ x, |u x| ≤ B) {ψ ψ' : R → ℝ → ℝ}
    (hψd : ∀ r, Differentiable ℝ fun x => ψ r x * Real.exp (u x)) {M' : R → ℝ}
    (hM' : ∀ r x, |deriv (fun x => ψ r x * Real.exp (u x)) x| ≤ M' r)
    (hψ' : ∀ r x, deriv (fun x => ψ r x * Real.exp (u x)) x = ψ' r x * Real.exp (u x)) :
    (∀ r x, HasDerivAt (ψ r) (ψ' r x - ψ r x * deriv u x) x) ∧ (∀ r, Measurable (ψ r)) ∧
      (∀ r, Measurable (ψ' r)) ∧ ∀ r x, |ψ' r x| ≤ M' r * Real.exp B := by
  have hψ r x : HasDerivAt (ψ r) (ψ' r x - ψ r x * deriv u x) x :=
    hasDerivAt_of_mul_exp ((hψd r x).hasDerivAt.congr_deriv (hψ' r x)) (hu x).hasDerivAt
  have hψ'e r x : ψ' r x = deriv (fun x => ψ r x * Real.exp (u x)) x * Real.exp (-u x) := by
    rw [hψ' r x, Real.exp_neg, mul_inv_cancel_right₀ (Real.exp_ne_zero _)]
  refine ⟨hψ, fun r => (show Differentiable ℝ (ψ r) from fun x =>
    (hψ r x).differentiableAt).continuous.measurable, fun r => ?_, fun r x => ?_⟩
  · rw [show ψ' r = _ from funext (hψ'e r)]
    exact (measurable_deriv _).mul hu.continuous.measurable.neg.exp
  · rw [hψ'e]
    exact abs_mul_exp_le (hM' r x) (neg_le.1 (neg_le_of_abs_le (hB x)))

/-- An integrable function of the old states of the replicas is integrable for the product with the
law of the auxiliary fields. -/
private theorem integrable_comp_fst_pi {R α β : Type*} [Fintype R] [MeasurableSpace α]
    [MeasurableSpace β] {μ₀ : Measure α} [SigmaFinite μ₀] {ρ : Measure β} [IsProbabilityMeasure ρ]
    {f : (R → α) → ℝ} (hf : Integrable f (Measure.pi fun _ : R => μ₀)) :
    Integrable (fun σ : R → α × β => f fun r => (σ r).1) (Measure.pi fun _ => μ₀.prod ρ) := by
  simpa using integrable_pi_prod_mul (ρ := ρ) hf (integrable_const (1 : ℝ))

/-- A field whose coefficients depend on finitely many labels is jointly measurable. -/
theorem measurable_dotProduct_label_add_dotProduct_label {α L K_sh K_aux : Type*}
    [MeasurableSpace α] [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [Fintype K_sh] [Fintype K_aux] {π : α → L} (hπ : Measurable π) (α_sh : L → K_sh → ℝ)
    (α_aux : L → K_aux → ℝ) :
    Measurable fun p : (K_sh → ℝ) × (α × (K_aux → ℝ)) =>
      α_sh (π p.2.1) ⬝ᵥ p.1 + α_aux (π p.2.1) ⬝ᵥ p.2.2 :=
  (((measurable_of_finite α_sh).comp (hπ.comp (measurable_fst.comp measurable_snd))).dotProduct
    measurable_fst).add
    (((measurable_of_finite α_aux).comp (hπ.comp (measurable_fst.comp measurable_snd))).dotProduct
      (measurable_snd.comp measurable_snd))

/-- The standard Gaussian law of a vector with the index set `K`. -/
local notation "γ[" K "]" => Measure.pi fun _ : K => gaussianReal 0 1

section Label

variable {α L K_aux R : Type*} [MeasurableSpace α] [Finite L] [MeasurableSpace L]
  [MeasurableSingletonClass L] [Fintype K_aux] {μ₀ : Measure α} {π : α → L}

omit [Fintype K_aux] in
/-- An integrable function of the replicas times a function of the label of the replica `j` is
integrable. -/
private theorem integrable_mul_comp_label [Fintype R] (hπ : Measurable π)
    {μ : Measure (α × (K_aux → ℝ))} {F : (R → α × (K_aux → ℝ)) → ℝ}
    (hF : Integrable F (Measure.pi fun _ => μ)) (v : L → ℝ) (j : R) :
    Integrable (fun σ => F σ * v (π (σ j).1)) (Measure.pi fun _ => μ) :=
  hF.mul_bdd ((measurable_of_finite v).comp (hπ.comp (measurable_fst.comp
    (measurable_pi_apply j)))).aestronglyMeasurable
      (ae_of_all _ fun _ => (Finite.exists_le fun x ↦ |v x|).choose_spec _)

/-- An integrable function of the old states, times a function of the label and an auxiliary
Gaussian coordinate of the replica `i`, is integrable. -/
private theorem integrable_comp_fst_mul_comp_label_mul_snd [Fintype R] [SigmaFinite μ₀]
    (hπ : Measurable π) {f : (R → α) → ℝ} (hfi : Integrable f (Measure.pi fun _ : R => μ₀))
    (v : L → ℝ) (i : R) (k : K_aux) :
    Integrable (fun σ : R → α × (K_aux → ℝ) => f (fun r => (σ r).1) * v (π (σ i).1) * (σ i).2 k)
      (Measure.pi fun _ => μ₀.prod γ[K_aux]) :=
  (integrable_mul_comp_label hπ (integrable_pi_prod_mul (ρ := γ[K_aux]) hfi (g := fun η => η i k)
    (integrable_comp_eval (μ := fun _ : R => γ[K_aux]) (i := i) (integrable_comp_eval
      (μ := fun _ : K_aux => gaussianReal 0 1) (i := k) IsGaussian.integrable_id))) v i).congr
    (ae_of_all _ fun _ => mul_right_comm _ _ _)

end Label

section Stein

variable {α L K_sh K_aux R : Type*} [MeasurableSpace α]
  [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
  [Fintype K_sh] [Fintype K_aux] [Fintype R] [DecidableEq R]
  (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (π : α → L) (hπ : Measurable π)
  (α_sh W_sh : L → K_sh → ℝ) (α_aux W_aux : L → K_aux → ℝ)
  {u : ℝ → ℝ} (hu : Differentiable ℝ u) {B D₁ : ℝ} (hB : ∀ x, |u x| ≤ B)
  (hD₁ : ∀ x, |deriv u x| ≤ D₁) (ψ : R → ℝ → ℝ)
  (hψd : ∀ r, Differentiable ℝ fun x => ψ r x * Real.exp (u x)) {M₀ M' : R → ℝ}
  (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r)
  (hM' : ∀ r x, |deriv (fun x => ψ r x * Real.exp (u x)) x| ≤ M' r) (ψ' : R → ℝ → ℝ)
  (hψ' : ∀ r x, deriv (fun x => ψ r x * Real.exp (u x)) x = ψ' r x * Real.exp (u x))
  {G : ℝ → ℝ} (hG : Differentiable ℝ G) {CG CG' : ℝ}
  (hGb : ∀ t ∈ Set.Icc (-B) B, |G t| ≤ CG) (hGd : ∀ t ∈ Set.Icc (-B) B, |deriv G t| ≤ CG')
  (i₀ : R) {f : (R → α) → ℝ} (hfi : Integrable f (Measure.pi fun _ : R => μ₀))

/-- The field in the energy, for the shared Gaussian vector `w` and the state `q`. -/
local notation "S[" w ", " q "]" =>
  α_sh (π (Prod.fst q)) ⬝ᵥ w + α_aux (π (Prod.fst q)) ⬝ᵥ Prod.snd q

/-- The field that is integrated by parts. -/
local notation "W[" w ", " q "]" =>
  W_sh (π (Prod.fst q)) ⬝ᵥ w + W_aux (π (Prod.fst q)) ⬝ᵥ Prod.snd q

/-- The Gibbs law of one replica. -/
local notation "ν[" w "]" =>
  Measure.tilted (Measure.prod μ₀ γ[K_aux]) fun q : α × (K_aux → ℝ) => u (S[w, q])

/-- The log partition function of one replica. -/
local notation "logZ[" w "]" =>
  Real.log (∫ q : α × (K_aux → ℝ), Real.exp (u (S[w, q])) ∂(Measure.prod μ₀ γ[K_aux]))

include hπ hu hB hD₁ hψd hM₀ hM' hψ' hG hGb hGd hfi in
/-- **Model-free Gaussian integration by parts for a tilted replica average multiplied by
`G(log Z_w(w))`.** Generalizes `stein_tilted_replica_ratio` (recovered at `G = 1`) by allowing an
arbitrary differentiable disorder-normalizer weight `G(log Z_w(w))` with bounded value and
derivative on `[-B, B]`. -/
theorem stein_tilted_replica_ratio_mul_comp_log :
    ∫ w, (∫ σ : R → α × (K_aux → ℝ),
        f (fun r => (σ r).1) * W[w, σ i₀] * (∏ r, ψ r (S[w, σ r]))
        ∂(Measure.pi fun _ : R => ν[w])) * G logZ[w] ∂γ[K_sh] =
      ∑ j : R, ∫ w, (∫ σ : R → α × (K_aux → ℝ),
          f (fun r => (σ r).1) *
            (W_sh (π (σ i₀).1) ⬝ᵥ α_sh (π (σ j).1) +
              if i₀ = j then W_aux (π (σ i₀).1) ⬝ᵥ α_aux (π (σ j).1) else 0) *
            (ψ' j (S[w, σ j]) * ∏ r ∈ Finset.univ.erase j, ψ r (S[w, σ r]))
          ∂(Measure.pi fun _ : R => ν[w])) * G logZ[w] ∂γ[K_sh] +
      ∫ w, (∫ σ : Option R → α × (K_aux → ℝ),
          f (fun r => (σ (some r)).1) *
            (W_sh (π (σ (some i₀)).1) ⬝ᵥ α_sh (π (σ none).1)) *
            (∏ r : R, ψ r (S[w, σ (some r)])) * deriv u (S[w, σ none])
          ∂(Measure.pi fun _ : Option R => ν[w])) *
          (deriv G logZ[w] - (Fintype.card R : ℝ) * G logZ[w]) ∂γ[K_sh] := by
  classical
  -- the factors `ψ r` are differentiable with derivative `ψ' r - ψ r u'`
  obtain ⟨hψ, hψm, hψ'm, hψ'b⟩ := factor_properties hu hB hψd hM' hψ'
  have hvm (v : L → ℝ) : Measurable fun q : α × (K_aux → ℝ) => v (π q.1) :=
    (measurable_of_finite v).comp (hπ.comp measurable_fst)
  have hfv (v : L → ℝ) := integrable_mul_comp_label hπ
    (integrable_comp_fst_pi (ρ := γ[K_aux]) hfi) v i₀
  have hSm := measurable_dotProduct_label_add_dotProduct_label hπ α_sh α_aux
  have hum w : AEMeasurable (fun q => u (S[w, q])) (μ₀.prod γ[K_aux]) :=
    (hu.continuous.measurable.comp (hSm.comp measurable_prodMk_left)).aemeasurable
  have hZ w : logZ[w] ∈ Set.Icc (-B) B :=
    abs_le.1 (abs_log_integral_exp_le_of_ae_abs_le (hum w) (ae_of_all _ fun q => hB _))
  have h := integral_integral_pi_tilted_sum_add_sum_mul_prod_comp_field (P := γ[K_sh])
    (μ := μ₀.prod γ[K_aux]) (c := fun k w => w k) (c' := fun k q => q.2 k)
    (fun k => IsStdGaussianCoord.pi (μ := fun _ : K_sh => gaussianReal 0 1) (j := k)
      isStdGaussianCoord_gaussianReal) (fun k w => Function.update_eq_self k w)
    (fun k => (IsStdGaussianCoord.pi (μ := fun _ : K_aux => gaussianReal 0 1) (j := k)
      isStdGaussianCoord_gaussianReal).prod_right (P := μ₀))
    (fun k q => Prod.ext rfl (Function.update_eq_self k q.2)) (S := fun w q => S[w, q]) hSm
    (a := fun k q => α_sh (π q.1) k) (a' := fun k q => α_aux (π q.1) k)
    (fun k => hvm (α_sh · k)) (fun k => .of_bound (hvm (α_sh · k)).aestronglyMeasurable _
      (ae_of_all _ fun _ => (Finite.exists_le fun x ↦ |α_sh x k|).choose_spec _))
    (fun k w q τ => (hasDerivAt_dotProduct_update _ _ _ _).add_const _)
    (fun k w q => (hasDerivAt_dotProduct_update (α_aux (π q.1)) q.2 k _).const_add
      (α_sh (π q.1) ⬝ᵥ w)) hu (fun x => le_of_abs_le (hB x)) hD₁ measurable_const
    (fun w => exp_le_exp_div_mul_integral_exp (hum w) (ae_of_all _ fun q => hB _))
    (integrable_const _)
    (fun k => (integrable_comp_eval (μ := fun _ : K_sh => gaussianReal 0 1) (i := k)
      IsGaussian.integrable_id).const_mul _) hψ hψ'm hM₀ hψ'b
    hG (fun w => hGb _ (hZ w)) (fun w => hGd _ (hZ w)) i₀ (fun k => hfv (W_sh · k))
    (fun k j => integrable_mul_comp_label hπ (hfv (W_sh · k)) (α_sh · k) j)
    (fun k => integrable_mul_comp_label hπ (hfv (W_aux · k)) (α_aux · k) i₀)
    (fun k => integrable_comp_fst_mul_comp_label_mul_snd hπ hfi (W_aux · k) i₀ k)
    (fun k σ τ => by
      have he r : (Function.update σ i₀ ((σ i₀).1, Function.update (σ i₀).2 k τ) r).1 =
          (σ r).1 := by obtain rfl | hr := eq_or_ne r i₀ <;> simp [*]
      simp only [he])
  simpa only [sum_mul_mul_eq_mul_dotProduct, ← mul_add, ← mul_ite_zero] using h

include hπ hu hB hD₁ hψd hM₀ hM' hψ' hfi in
/-- **Model-free Gaussian integration by parts for a tilted replica average.** Let `μ₀` be a
probability measure on an old-state space `α` with a measurable projection `π : α → L` onto a
finite spin-label set `L`. With shared Gaussian vector `w` and per-replica auxiliary Gaussian
vectors `η`, field `S w q = α_sh (π q.1) ⬝ᵥ w + α_aux (π q.1) ⬝ᵥ q.2`, multiplier
`Wt w q = W_sh (π q.1) ⬝ᵥ w + W_aux (π q.1) ⬝ᵥ q.2`, and per-replica factors `ψ r` such that
`(ψ r * exp ∘ u)' = ψ' r * exp ∘ u` is bounded (requiring no continuity of `ψ' r`), the quenched
expectation of `⟨f · Wt(σ_{i₀}) · ∏_r ψ_r(S(σ_r))⟩` expands into `R` replica terms plus the fresh
replica term created by differentiating the normalizer. Only `Integrable f (pi μ₀)` is required of
`f` (`G = 1` specialization of `stein_tilted_replica_ratio_mul_comp_log`). -/
theorem stein_tilted_replica_ratio :
    ∫ w, ∫ σ : R → α × (K_aux → ℝ),
        f (fun r => (σ r).1) * W[w, σ i₀] * (∏ r, ψ r (S[w, σ r]))
        ∂(Measure.pi fun _ : R => ν[w]) ∂γ[K_sh] =
      ∑ j : R, ∫ w, ∫ σ : R → α × (K_aux → ℝ),
          f (fun r => (σ r).1) *
            (W_sh (π (σ i₀).1) ⬝ᵥ α_sh (π (σ j).1) +
              if i₀ = j then W_aux (π (σ i₀).1) ⬝ᵥ α_aux (π (σ j).1) else 0) *
            (ψ' j (S[w, σ j]) * ∏ r ∈ Finset.univ.erase j, ψ r (S[w, σ r]))
          ∂(Measure.pi fun _ : R => ν[w]) ∂γ[K_sh] -
      (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
          f (fun r => (σ (some r)).1) *
            (W_sh (π (σ (some i₀)).1) ⬝ᵥ α_sh (π (σ none).1)) *
            (∏ r : R, ψ r (S[w, σ (some r)])) * deriv u (S[w, σ none])
          ∂(Measure.pi fun _ : Option R => ν[w]) ∂γ[K_sh] := by
  have h := stein_tilted_replica_ratio_mul_comp_log μ₀ π hπ α_sh W_sh α_aux W_aux hu hB hD₁
    ψ hψd hM₀ hM' ψ' hψ' (G := fun _ => (1 : ℝ)) (differentiable_const 1)
    (CG := 1) (CG' := 0) (fun _ _ => by simp) (fun _ _ => by simp) i₀ hfi
  simp only [deriv_const', mul_one, zero_sub, mul_neg, integral_neg] at h
  rw [h, sub_eq_add_neg]
  congr 2
  rw [integral_mul_const]; ring

end Stein

/-- Two linear forms `Z m` and `Z' m` of a finite family satisfy
`|Z m ⬝ᵥ v| + |Z' m ⬝ᵥ v| ≤ ∑_m ∑_k (|Z m k| + |Z' m k|) |v k|`, a bound independent of `m`. -/
theorem abs_dotProduct_add_abs_dotProduct_le_sum {L K : Type*} [Fintype L] [Fintype K]
    (Z Z' : L → K → ℝ) (v : K → ℝ) (m : L) :
    |Z m ⬝ᵥ v| + |Z' m ⬝ᵥ v| ≤ ∑ m, ∑ k, (|Z m k| + |Z' m k|) * |v k| := by
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  simp_rw [← Finset.sum_add_distrib, abs_mul, ← add_mul]
  exact Finset.single_le_sum (f := fun m => ∑ k, (|Z m k| + |Z' m k|) * |v k|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ m)

/-- The velocity `-sin s x + cos s y` of a trigonometric path between two linear forms of `(w, η)`
is at most a sum over all indices `m` of weighted absolute values, uniformly in `s` and `m`. -/
theorem abs_neg_sin_mul_add_cos_mul_dotProduct_le {L K K' : Type*} [Fintype L] [Fintype K]
    [Fintype K'] (X Y : L → K → ℝ) (X' Y' : L → K' → ℝ) (s : ℝ) (m : L) (w : K → ℝ) (η : K' → ℝ) :
    |-Real.sin s * (X m ⬝ᵥ w + X' m ⬝ᵥ η) + Real.cos s * (Y m ⬝ᵥ w + Y' m ⬝ᵥ η)| ≤
      ∑ m, ∑ k, (|X m k| + |Y m k|) * |w k| + ∑ m, ∑ k, (|X' m k| + |Y' m k|) * |η k| := by
  refine (TauCeti.abs_neg_sin_mul_add_cos_mul_le s _ _).trans ?_
  linarith [abs_add_le (X m ⬝ᵥ w) (X' m ⬝ᵥ η), abs_add_le (Y m ⬝ᵥ w) (Y' m ⬝ᵥ η),
    abs_dotProduct_add_abs_dotProduct_le_sum X Y w m,
    abs_dotProduct_add_abs_dotProduct_le_sum X' Y' η m]

/-- The bound of the velocity in `abs_neg_sin_mul_add_cos_mul_dotProduct_le` is integrable. -/
theorem integrable_sum_sum_mul_abs_pi_gaussianReal {L K : Type*} [Fintype L] [Fintype K]
    (X Y : L → K → ℝ) :
    Integrable (fun w : K → ℝ => ∑ m, ∑ k, (|X m k| + |Y m k|) * |w k|) γ[K] :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun k _ =>
    (integrable_abs_eval_pi_gaussianReal 0 1 k).const_mul _

/-- For two orthogonal families `X` and `Y`, the dot products of `-b X + a Y` and `a X + b Y` are
`b a` times the difference of the dot products of `Y` and `X`. -/
private theorem neg_smul_add_smul_dotProduct_smul_add_smul {L K A : Type*} [Fintype K] [CommRing A]
    {X Y : L → K → A} (h : ∀ m m', X m ⬝ᵥ Y m' = 0) (a b : A) (m m' : L) :
    (-b • X + a • Y) m ⬝ᵥ (a • X + b • Y) m' = b * a * (Y m ⬝ᵥ Y m' - X m ⬝ᵥ X m') := by
  have h' : Y m ⬝ᵥ X m' = 0 := by rw [dotProduct_comm, h]
  simp only [Pi.add_apply, Pi.smul_apply, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, h, h']
  ring

/-- The derivative of a product with `exp ∘ u`, with the exponential taken out. -/
private theorem hasDerivAt_mul_exp {g u : ℝ → ℝ} {g' u' x : ℝ} (hg : HasDerivAt g g' x)
    (hu : HasDerivAt u u' x) :
    HasDerivAt (fun x => g x * Real.exp (u x)) ((g' + g x * u') * Real.exp (u x)) x :=
  (hg.mul hu.exp).congr_deriv (by ring)

/-- If the factor `i` of a product is already differentiated, then the term in which another factor
`j` is differentiated has two derivatives. -/
private theorem update_mul_prod_erase_update {R : Type*} [Fintype R] [DecidableEq R]
    (ψ ψ_d : R → ℝ → ℝ) (g : ℝ → ℝ) (x : R → ℝ) {i j : R} (hj : j ∈ Finset.univ.erase i) :
    Function.update ψ_d i g j (x j) *
        ∏ r ∈ Finset.univ.erase j, Function.update ψ i (ψ_d i) r (x r) =
      ψ_d i (x i) * ψ_d j (x j) * ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (x r) := by
  have hij := Finset.ne_of_mem_erase hj
  rw [Finset.prod_apply_update (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ i⟩)
    (fun r (g : ℝ → ℝ) => g (x r)) ψ (ψ_d i), Function.update_of_ne hij, Finset.erase_right_comm]
  ring

section Rotation

variable {α L K_sh K_aux R : Type*} [MeasurableSpace α]
  [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
  [Fintype K_sh] [Fintype K_aux] [Fintype R] [DecidableEq R]
  (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (π : α → L) (hπ : Measurable π)
  (X_sh Y_sh : L → K_sh → ℝ) (X_aux Y_aux : L → K_aux → ℝ)
  (horth_sh : ∀ m m', X_sh m ⬝ᵥ Y_sh m' = 0) (horth_aux : ∀ m m', X_aux m ⬝ᵥ Y_aux m' = 0)
  (hvar : ∀ m, X_sh m ⬝ᵥ X_sh m + X_aux m ⬝ᵥ X_aux m =
    Y_sh m ⬝ᵥ Y_sh m + Y_aux m ⬝ᵥ Y_aux m)
  {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
  {B D₁ D₂ : ℝ} (hB : ∀ x, |u x| ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
  (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
  (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
  (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
  {M₀ M₁ M₂ : R → ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁ r)
  (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂ r)
  {f : (R → α) → ℝ} (hfi : Integrable f (Measure.pi fun _ : R => μ₀)) (s₀ : ℝ)

/-- The rotated field at the angle `s`, for the shared Gaussian vector `w` and the state `q`. -/
local notation "S[" s ", " w ", " q "]" =>
  Real.cos s * (X_sh (π (Prod.fst q)) ⬝ᵥ w + X_aux (π (Prod.fst q)) ⬝ᵥ Prod.snd q) +
    Real.sin s * (Y_sh (π (Prod.fst q)) ⬝ᵥ w + Y_aux (π (Prod.fst q)) ⬝ᵥ Prod.snd q)

/-- The velocity of the rotated field. -/
local notation "V[" s ", " w ", " q "]" =>
  -Real.sin s * (X_sh (π (Prod.fst q)) ⬝ᵥ w + X_aux (π (Prod.fst q)) ⬝ᵥ Prod.snd q) +
    Real.cos s * (Y_sh (π (Prod.fst q)) ⬝ᵥ w + Y_aux (π (Prod.fst q)) ⬝ᵥ Prod.snd q)

/-- The difference of the shared covariances of `Y` and `X`. -/
local notation "C[" m ", " m' "]" => Y_sh m ⬝ᵥ Y_sh m' - X_sh m ⬝ᵥ X_sh m'

/-- The Gibbs law of one replica at the angle `s`. -/
local notation "ν[" s ", " w "]" =>
  Measure.tilted (Measure.prod μ₀ γ[K_aux]) fun q : α × (K_aux → ℝ) => u (S[s, w, q])

/-- The derivative of `ψ r * exp u` relative to `exp u`. -/
local notation "ψ₁[" r ", " x "]" => deriv (ψ r) x + ψ r x * deriv u x

include hπ hu hB hD₁ hψd hM₀ hM₁ hfi in
/-- **Pathwise derivative of a quenched tilted replica average along a Gaussian rotation, with
only `L¹`-integrability of `f`.** Under an old-state probability measure `μ₀` with finite spin
projection `π : α → L`, shared standard Gaussian `w` and per-replica auxiliary standard Gaussian
`η`, the quenched expectation of `⟨f(σ.1) * ∏_r ψ_r(S_s(σ_r))⟩_{u(S_s)}` has derivative at `s₀`
given by the `R` replica terms plus the fresh-replica normalizer term. Only `Integrable f (pi μ₀)`
is assumed of `f`. -/
theorem hasDerivAt_integral_gaussian_tilted_rotation :
    HasDerivAt
      (fun s => ∫ w, ∫ σ : R → α × (K_aux → ℝ), f (fun r => (σ r).1) * ∏ r, ψ r (S[s, w, σ r])
          ∂(Measure.pi fun _ : R => ν[s, w]) ∂γ[K_sh])
      ((∑ i : R, ∫ w, ∫ σ : R → α × (K_aux → ℝ), f (fun r => (σ r).1) * V[s₀, w, σ i] *
            (ψ₁[i, S[s₀, w, σ i]] * ∏ r ∈ Finset.univ.erase i, ψ r (S[s₀, w, σ r]))
          ∂(Measure.pi fun _ : R => ν[s₀, w]) ∂γ[K_sh]) -
        (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
          f (fun r => (σ (some r)).1) * V[s₀, w, σ none] *
            (∏ r : R, ψ r (S[s₀, w, σ (some r)])) * deriv u (S[s₀, w, σ none])
          ∂(Measure.pi fun _ : Option R => ν[s₀, w]) ∂γ[K_sh])
      s₀ := by
  have := Fintype.ofFinite L
  -- the velocity has a bound that is uniform in the angle and in the labels
  set bw : (K_sh → ℝ) → ℝ := fun w => ∑ m, ∑ k, (|X_sh m k| + |Y_sh m k|) * |w k|
  set bη : (K_aux → ℝ) → ℝ := fun η => ∑ m, ∑ k, (|X_aux m k| + |Y_aux m k|) * |η k|
  have hbw : Integrable bw γ[K_sh] := integrable_sum_sum_mul_abs_pi_gaussianReal X_sh Y_sh
  have hbη : Integrable bη γ[K_aux] := integrable_sum_sum_mul_abs_pi_gaussianReal X_aux Y_aux
  have hXm := measurable_dotProduct_label_add_dotProduct_label hπ X_sh X_aux
  have hYm := measurable_dotProduct_label_add_dotProduct_label hπ Y_sh Y_aux
  have hfμ : Integrable (fun σ : R → α × (K_aux → ℝ) => |f fun r => (σ r).1|)
      (Measure.pi fun _ => μ₀.prod γ[K_aux]) := (integrable_comp_fst_pi hfi).abs
  refine hasDerivAt_integral_integral_pi_tilted_mul_prod_comp_field (P := γ[K_sh])
    (μ := μ₀.prod γ[K_aux]) (S := fun s w q => S[s, w, q]) (S' := fun s w q => V[s, w, q])
    Filter.univ_mem (F := fun σ => f fun r => (σ r).1)
    (b := fun w q => bw w + bη q.2) (fun s _ => (hXm.const_mul _).add (hYm.const_mul _))
    (fun w q s _ =>
      ((Real.hasDerivAt_cos s).mul_const _).add ((Real.hasDerivAt_sin s).mul_const _))
    (fun w => (integrable_const _).add (hbη.comp_snd μ₀))
    (fun s _ w q => abs_neg_sin_mul_add_cos_mul_dotProduct_le X_sh Y_sh X_aux Y_aux s (π q.1) w q.2)
    hu (fun x => le_of_abs_le (hB x)) hD₁ measurable_const (fun s _ w =>
      exp_le_exp_div_mul_integral_exp (hu.continuous.measurable.comp (((hXm.const_mul _).add
        (hYm.const_mul _)).comp measurable_prodMk_left)).aemeasurable (ae_of_all _ fun q => hB _))
    (integrable_const _) hψd hM₀ hM₁ (integrable_comp_fst_pi hfi)
    (fun i => Integrable.const_mul ?_ _) (Integrable.const_mul ?_ _)
  · refine (((hbw.mul_prod hfμ).congr (ae_of_all _ fun p => mul_comm _ _)).add
      ((integrable_pi_prod_mul (ρ := γ[K_aux]) hfi.abs (integrable_comp_eval
        (μ := fun _ : R => γ[K_aux]) (i := i) hbη)).comp_snd γ[K_sh])).congr
          (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, mul_add]
  · refine ((hbw.add (integrable_const (∫ q, bη q.2 ∂(μ₀.prod γ[K_aux])))).mul_prod hfμ).congr
      (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply]
    rw [integral_const_add_of_isProbabilityMeasure _ _ _ (hbη.comp_snd μ₀), mul_comm]

include hπ horth_sh horth_aux hvar hu hB hD₁ hfi in
/-- **Integration by parts for the velocity of a Gaussian rotation.** The field is
`S = cos s X + sin s Y` and its velocity is `-sin s X + cos s Y`, for two orthogonal linear forms
`X` and `Y` with equal variances. The covariance of the velocity and the field of one replica
vanishes, and for two replicas it is `sin s cos s` times the difference of the shared covariances of
`Y` and `X`. -/
private theorem integral_gaussian_rotation_velocity_mul_prod {φ φ' : R → ℝ → ℝ}
    (hφ : ∀ r x, HasDerivAt (fun x => φ r x * Real.exp (u x)) (φ' r x * Real.exp (u x)) x)
    (hM₀ : ∀ r, ∃ M, ∀ x, |φ r x| ≤ M) (hM₁ : ∀ r, ∃ M, ∀ x, |φ' r x| ≤ M) (s : ℝ) (i : R) :
    ∫ w, ∫ σ : R → α × (K_aux → ℝ),
        f (fun r => (σ r).1) * V[s, w, σ i] * ∏ r, φ r (S[s, w, σ r])
        ∂(Measure.pi fun _ : R => ν[s, w]) ∂γ[K_sh] =
      Real.sin s * Real.cos s * (∑ j ∈ Finset.univ.erase i,
        ∫ w, ∫ σ : R → α × (K_aux → ℝ), f (fun r => (σ r).1) * C[π (σ i).1, π (σ j).1] *
          (φ' j (S[s, w, σ j]) * ∏ r ∈ Finset.univ.erase j, φ r (S[s, w, σ r]))
          ∂(Measure.pi fun _ : R => ν[s, w]) ∂γ[K_sh] -
        (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
          f (fun r => (σ (some r)).1) * C[π (σ (some i)).1, π (σ none).1] *
            (∏ r, φ r (S[s, w, σ (some r)])) * deriv u (S[s, w, σ none])
          ∂(Measure.pi fun _ : Option R => ν[s, w]) ∂γ[K_sh]) := by
  choose M₀ hM₀ using hM₀
  choose M₁ hM₁ using hM₁
  have h := stein_tilted_replica_ratio μ₀ π hπ
    (Real.cos s • X_sh + Real.sin s • Y_sh) (-Real.sin s • X_sh + Real.cos s • Y_sh)
    (Real.cos s • X_aux + Real.sin s • Y_aux) (-Real.sin s • X_aux + Real.cos s • Y_aux)
    hu hB hD₁ φ (fun r x => (hφ r x).differentiableAt) hM₀ (M' := fun r => M₁ r * Real.exp B)
    (fun r x => by
      rw [(hφ r x).deriv]
      exact abs_mul_exp_le (hM₁ r x) (le_of_abs_le (hB x)))
    φ' (fun r x => (hφ r x).deriv) i hfi
  have hfield {a b : ℝ} (l : L) (w : K_sh → ℝ) (η : K_aux → ℝ) :
      (a • X_sh + b • Y_sh) l ⬝ᵥ w + (a • X_aux + b • Y_aux) l ⬝ᵥ η =
        a * (X_sh l ⬝ᵥ w + X_aux l ⬝ᵥ η) + b * (Y_sh l ⬝ᵥ w + Y_aux l ⬝ᵥ η) := by
    simp only [Pi.add_apply, Pi.smul_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  have hcov := neg_smul_add_smul_dotProduct_smul_add_smul horth_sh (Real.cos s) (Real.sin s)
  have hcov' (m : L) : (-Real.sin s • X_sh + Real.cos s • Y_sh) m ⬝ᵥ
      (Real.cos s • X_sh + Real.sin s • Y_sh) m + (-Real.sin s • X_aux + Real.cos s • Y_aux) m ⬝ᵥ
        (Real.cos s • X_aux + Real.sin s • Y_aux) m = 0 := by
    rw [hcov, neg_smul_add_smul_dotProduct_smul_add_smul horth_aux]
    linear_combination (-Real.sin s * Real.cos s) * hvar m
  simp only [hfield] at h
  refine h.trans ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_sub, Finset.mul_sum]
  simp only [ite_true, hcov', mul_zero, zero_mul, integral_zero, zero_add]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp only [(Finset.ne_of_mem_erase hj).symm, ite_false, add_zero, hcov,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => integral_congr_ae (ae_of_all _ fun σ => ?_))
    ring
  · rw [mul_left_comm]
    simp only [hcov, ← integral_const_mul (Real.sin s * Real.cos s)]
    refine congrArg _ (integral_congr_ae (ae_of_all _ fun w =>
      integral_congr_ae (ae_of_all _ fun σ => ?_)))
    ring

include hψd hu hM₀ hM₁ hD₁ in
omit [Fintype R] [DecidableEq R] in
/-- The function `ψ₁ r` is the derivative of `ψ r exp u` relative to `exp u`, and it is bounded. -/
private theorem hasDerivAt_mul_exp_and_exists_abs_tiltedDeriv_le (r : R) :
    (∀ x, HasDerivAt (fun x => ψ r x * Real.exp (u x)) (ψ₁[r, x] * Real.exp (u x)) x) ∧
      ∃ M, ∀ x, |ψ₁[r, x]| ≤ M :=
  ⟨fun x => hasDerivAt_mul_exp (hψd r x).hasDerivAt (hu x).hasDerivAt,
    exists_abs_le_add ⟨_, hM₁ r⟩ (exists_abs_le_mul ⟨_, hM₀ r⟩ ⟨_, hD₁⟩)⟩

include hπ horth_sh horth_aux hvar hu hu₂ hB hD₁ hD₂ hψd hψ₂d hM₀ hM₁ hM₂ hfi in
/-- Integration by parts in the velocity of the replica `i`, whose factor is already
differentiated. -/
private theorem integral_velocity_mul_tiltedDeriv_mul_prod (i : R) :
    ∫ w, ∫ σ : R → α × (K_aux → ℝ), f (fun r => (σ r).1) * V[s₀, w, σ i] *
        (ψ₁[i, S[s₀, w, σ i]] * ∏ r ∈ Finset.univ.erase i, ψ r (S[s₀, w, σ r]))
        ∂(Measure.pi fun _ : R => ν[s₀, w]) ∂γ[K_sh] =
      Real.sin s₀ * Real.cos s₀ * (∑ j ∈ Finset.univ.erase i,
        ∫ w, ∫ σ : R → α × (K_aux → ℝ), f (fun r => (σ r).1) * C[π (σ i).1, π (σ j).1] *
          (ψ₁[i, S[s₀, w, σ i]] * ψ₁[j, S[s₀, w, σ j]] *
            ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (S[s₀, w, σ r]))
          ∂(Measure.pi fun _ : R => ν[s₀, w]) ∂γ[K_sh] -
        (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
          f (fun r => (σ (some r)).1) * C[π (σ (some i)).1, π (σ none).1] *
            (ψ₁[i, S[s₀, w, σ (some i)]] *
              ∏ r ∈ Finset.univ.erase i, ψ r (S[s₀, w, σ (some r)])) *
            deriv u (S[s₀, w, σ none])
          ∂(Measure.pi fun _ : Option R => ν[s₀, w]) ∂γ[K_sh]) := by
  let ψ_d (r : R) (x : ℝ) : ℝ := ψ₁[r, x]
  -- the second derivative relative to `exp ∘ u`
  let ψ_dd (r : R) (x : ℝ) : ℝ := deriv (deriv (ψ r)) x +
    (deriv (ψ r) x * deriv u x + ψ r x * deriv (deriv u) x) + ψ_d r x * deriv u x
  have hd := hasDerivAt_mul_exp_and_exists_abs_tiltedDeriv_le hu hD₁ ψ hψd hM₀ hM₁
  have hdd (x : ℝ) : HasDerivAt (fun x => ψ_d i x * Real.exp (u x))
      (ψ_dd i x * Real.exp (u x)) x := hasDerivAt_mul_exp
    ((hψ₂d i x).hasDerivAt.add ((hψd i x).hasDerivAt.mul (hu₂ x).hasDerivAt)) (hu x).hasDerivAt
  have b₂ : ∃ M, ∀ x, |ψ_dd i x| ≤ M :=
    exists_abs_le_add (exists_abs_le_add ⟨_, hM₂ i⟩ (exists_abs_le_add
      (exists_abs_le_mul ⟨_, hM₁ i⟩ ⟨_, hD₁⟩) (exists_abs_le_mul ⟨_, hM₀ i⟩ ⟨_, hD₂⟩)))
      (exists_abs_le_mul (hd i).2 ⟨_, hD₁⟩)
  have h := integral_gaussian_rotation_velocity_mul_prod μ₀ π hπ X_sh Y_sh X_aux Y_aux
    horth_sh horth_aux hvar hu hB hD₁ hfi (φ := Function.update ψ i (ψ_d i))
    (φ' := Function.update ψ_d i (ψ_dd i))
    (fun r x => by obtain rfl | hr := eq_or_ne r i <;> simp [*, ψ_d])
    ((Function.forall_update_iff ψ fun _ g => ∃ M, ∀ x, |g x| ≤ M).2
      ⟨(hd i).2, fun r _ => ⟨_, hM₀ r⟩⟩)
    ((Function.forall_update_iff ψ_d fun _ g => ∃ M, ∀ x, |g x| ≤ M).2
      ⟨b₂, fun r _ => (hd r).2⟩) s₀ i
  have hupd (x : R → ℝ) : ∏ r, Function.update ψ i (ψ_d i) r (x r) =
      ψ_d i (x i) * ∏ r ∈ Finset.univ.erase i, ψ r (x r) :=
    Finset.prod_apply_update (Finset.mem_univ i) (fun r (g : ℝ → ℝ) => g (x r)) ψ (ψ_d i)
  simp only [hupd] at h
  exact h.trans (congrArg (fun c => Real.sin s₀ * Real.cos s₀ * (c - _))
    (Finset.sum_congr rfl fun j hj => integral_congr_ae (ae_of_all _ fun w => integral_congr_ae
      (ae_of_all _ fun σ => congrArg (HMul.hMul _)
        (update_mul_prod_erase_update ψ ψ_d (ψ_dd i) (fun r => S[s₀, w, σ r]) hj)))))

include hπ horth_sh horth_aux hvar hu hu₂ hB hD₁ hD₂ hψd hM₀ hM₁ hfi in
/-- Integration by parts in the velocity of the fresh replica, whose factor is `u'`. -/
private theorem integral_velocity_fresh_replica_mul_prod :
    ∫ w, ∫ σ : Option R → α × (K_aux → ℝ), f (fun r => (σ (some r)).1) * V[s₀, w, σ none] *
        (∏ r : R, ψ r (S[s₀, w, σ (some r)])) * deriv u (S[s₀, w, σ none])
        ∂(Measure.pi fun _ : Option R => ν[s₀, w]) ∂γ[K_sh] =
      Real.sin s₀ * Real.cos s₀ * (∑ j : R, ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
          f (fun r => (σ (some r)).1) * C[π (σ none).1, π (σ (some j)).1] *
            (ψ₁[j, S[s₀, w, σ (some j)]] *
              ∏ r ∈ Finset.univ.erase j, ψ r (S[s₀, w, σ (some r)])) *
            deriv u (S[s₀, w, σ none])
          ∂(Measure.pi fun _ : Option R => ν[s₀, w]) ∂γ[K_sh] -
        ((Fintype.card R : ℝ) + 1) * ∫ w, ∫ σ : Option (Option R) → α × (K_aux → ℝ),
          f (fun r => (σ (some (some r))).1) * C[π (σ (some none)).1, π (σ none).1] *
            (∏ r : R, ψ r (S[s₀, w, σ (some (some r))])) *
            deriv u (S[s₀, w, σ (some none)]) * deriv u (S[s₀, w, σ none])
          ∂(Measure.pi fun _ : Option (Option R) => ν[s₀, w]) ∂γ[K_sh]) := by
  have hd := hasDerivAt_mul_exp_and_exists_abs_tiltedDeriv_le hu hD₁ ψ hψd hM₀ hM₁
  have h := integral_gaussian_rotation_velocity_mul_prod (R := Option R) μ₀ π hπ X_sh Y_sh X_aux
    Y_aux horth_sh horth_aux hvar hu hB hD₁ (f := fun a => f fun r => a (some r))
    ((measurePreserving_pi_comp_injective μ₀
      (Option.some_injective R)).integrable_comp_of_integrable hfi)
    (φ := fun o => o.elim (deriv u) ψ)
    (φ' := fun o => o.elim (fun x => deriv (deriv u) x + deriv u x * deriv u x)
      fun r x => ψ₁[r, x])
    (Option.rec (fun x => hasDerivAt_mul_exp (hu₂ x).hasDerivAt (hu x).hasDerivAt)
      fun r => (hd r).1) (Option.rec ⟨_, hD₁⟩ fun r => ⟨_, hM₀ r⟩)
    (Option.rec (exists_abs_le_add ⟨_, hD₂⟩ (exists_abs_le_mul ⟨_, hD₁⟩ ⟨_, hD₁⟩))
      fun r => (hd r).2) s₀ none
  simp only [univ_option, Finset.insertNone_erase_none, Finset.sum_map,
    Function.Embedding.some_apply, Finset.insertNone_erase_some, Finset.prod_insertNone,
    Option.elim_none, Option.elim_some, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    mul_comm (deriv u _)] at h
  simpa only [← mul_assoc] using h

include hπ horth_sh horth_aux hvar hu hu₂ hB hD₁ hD₂ hψd hψ₂d hM₀ hM₁ hM₂ hfi in
/-- **Full rotation derivative and Gaussian integration by parts at fixed old-state probability
measure `μ₀`.** Under orthogonality `X_sh m ⬝ᵥ Y_sh m' = 0`, `X_aux m ⬝ᵥ Y_aux m' = 0` and equal
total variance `X_sh m ⬝ᵥ X_sh m + X_aux m ⬝ᵥ X_aux m = Y_sh m ⬝ᵥ Y_sh m + Y_aux m ⬝ᵥ Y_aux m`,
the same-replica covariance vanishes identically, and the angle derivative of
`s ↦ ∫ w, ⟨f(σ.1) * ∏_r ψ_r(S_s(w, σ_r))⟩_{u(S_s)} ∂γ_sh` at `s₀` expands into the four-group
off-diagonal covariance formula over `R`, `Option R` and `Option (Option R)` with prefactor
`sin s₀ * cos s₀`. Neither `deriv (deriv u)` nor `deriv (deriv (ψ r))` needs to be continuous. -/
theorem hasDerivAt_integral_gaussian_tilted_rotation_ibp :
    HasDerivAt
      (fun s => ∫ w, ∫ σ : R → α × (K_aux → ℝ), f (fun r => (σ r).1) * ∏ r, ψ r (S[s, w, σ r])
          ∂(Measure.pi fun _ : R => ν[s, w]) ∂γ[K_sh])
      (Real.sin s₀ * Real.cos s₀ * (
        (∑ i : R, ∑ j ∈ Finset.univ.erase i, ∫ w, ∫ σ : R → α × (K_aux → ℝ),
            f (fun r => (σ r).1) * C[π (σ i).1, π (σ j).1] *
              (ψ₁[i, S[s₀, w, σ i]] * ψ₁[j, S[s₀, w, σ j]] *
                ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (S[s₀, w, σ r]))
            ∂(Measure.pi fun _ : R => ν[s₀, w]) ∂γ[K_sh]) -
        (Fintype.card R : ℝ) * ∑ i : R, ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
            f (fun r => (σ (some r)).1) * C[π (σ (some i)).1, π (σ none).1] *
              (ψ₁[i, S[s₀, w, σ (some i)]] *
                ∏ r ∈ Finset.univ.erase i, ψ r (S[s₀, w, σ (some r)])) *
              deriv u (S[s₀, w, σ none])
            ∂(Measure.pi fun _ : Option R => ν[s₀, w]) ∂γ[K_sh] -
        (Fintype.card R : ℝ) * ∑ j : R, ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
            f (fun r => (σ (some r)).1) * C[π (σ none).1, π (σ (some j)).1] *
              (ψ₁[j, S[s₀, w, σ (some j)]] *
                ∏ r ∈ Finset.univ.erase j, ψ r (S[s₀, w, σ (some r)])) *
              deriv u (S[s₀, w, σ none])
            ∂(Measure.pi fun _ : Option R => ν[s₀, w]) ∂γ[K_sh] +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
          ∫ w, ∫ σ : Option (Option R) → α × (K_aux → ℝ),
            f (fun r => (σ (some (some r))).1) * C[π (σ (some none)).1, π (σ none).1] *
              (∏ r : R, ψ r (S[s₀, w, σ (some (some r))])) *
              deriv u (S[s₀, w, σ (some none)]) * deriv u (S[s₀, w, σ none])
            ∂(Measure.pi fun _ : Option (Option R) => ν[s₀, w]) ∂γ[K_sh]))
      s₀ := by
  refine (hasDerivAt_integral_gaussian_tilted_rotation μ₀ π hπ X_sh Y_sh X_aux Y_aux
    hu hB hD₁ ψ hψd hM₀ hM₁ hfi s₀).congr_deriv ?_
  rw [Finset.sum_congr rfl fun i _ => integral_velocity_mul_tiltedDeriv_mul_prod μ₀ π hπ X_sh Y_sh
      X_aux Y_aux horth_sh horth_aux hvar hu hu₂ hB hD₁ hD₂ ψ hψd hψ₂d hM₀ hM₁ hM₂ hfi s₀ i,
    integral_velocity_fresh_replica_mul_prod μ₀ π hπ X_sh Y_sh X_aux Y_aux horth_sh horth_aux hvar
      hu hu₂ hB hD₁ hD₂ ψ hψd hM₀ hM₁ hfi s₀]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

end Rotation

end ProbabilityTheory
