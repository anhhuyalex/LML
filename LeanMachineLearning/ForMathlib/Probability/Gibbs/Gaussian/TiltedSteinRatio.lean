/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivUpdate
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedReplicaFieldStein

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
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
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
    rw [hψ' r x, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  refine ⟨hψ, fun r => (show Differentiable ℝ (ψ r) from fun x =>
    (hψ r x).differentiableAt).continuous.measurable, fun r => ?_, fun r x => ?_⟩
  · rw [show ψ' r = _ from funext (hψ'e r)]
    exact (measurable_deriv _).mul hu.continuous.measurable.neg.exp
  · rw [hψ'e]
    exact abs_mul_exp_le (hM' r x) (neg_le.1 (neg_le_of_abs_le (hB x)))

private theorem sum_mul_mul_eq_mul_dotProduct {K : Type*} [Fintype K] (c : ℝ) (v v' : K → ℝ) :
    ∑ k, c * v k * v' k = c * (v ⬝ᵥ v') := by
  simp only [dotProduct, Finset.mul_sum, mul_assoc]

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

/-- **Model-free Gaussian integration by parts for a tilted replica average multiplied by
`G(log Z_w(w))`.** Generalizes `stein_tilted_replica_ratio` (recovered at `G = 1`) by allowing an
arbitrary differentiable disorder-normalizer weight `G(log Z_w(w))` with bounded value and
derivative on `[-B, B]`. -/
theorem stein_tilted_replica_ratio_mul_comp_log
    {α L K_sh K_aux R : Type*} [MeasurableSpace α]
    [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [Fintype K_sh] [Fintype K_aux] [Fintype R] [DecidableEq R]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (π : α → L) (hπ : Measurable π)
    (α_sh W_sh : L → K_sh → ℝ) (α_aux W_aux : L → K_aux → ℝ)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) {B D₁ : ℝ} (hB : ∀ x, |u x| ≤ B)
    (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (ψ : R → ℝ → ℝ)
    (hψd : ∀ r, Differentiable ℝ fun x => ψ r x * Real.exp (u x))
    {M₀ M' : R → ℝ}
    (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r)
    (hM' : ∀ r x, |deriv (fun x => ψ r x * Real.exp (u x)) x| ≤ M' r)
    (ψ' : R → ℝ → ℝ)
    (hψ' : ∀ r x, deriv (fun x => ψ r x * Real.exp (u x)) x = ψ' r x * Real.exp (u x))
    {G : ℝ → ℝ} (hG : Differentiable ℝ G) {CG CG' : ℝ}
    (hGb : ∀ t ∈ Set.Icc (-B) B, |G t| ≤ CG)
    (hGd : ∀ t ∈ Set.Icc (-B) B, |deriv G t| ≤ CG')
    (i₀ : R)
    {f : (R → α) → ℝ} (hfi : Integrable f (Measure.pi fun _ : R => μ₀)) :
    let γ_sh := Measure.pi fun _ : K_sh => gaussianReal 0 1
    let γ_aux := Measure.pi fun _ : K_aux => gaussianReal 0 1
    let S (w : K_sh → ℝ) (q : α × (K_aux → ℝ)) : ℝ :=
      α_sh (π q.1) ⬝ᵥ w + α_aux (π q.1) ⬝ᵥ q.2
    let Wt (w : K_sh → ℝ) (q : α × (K_aux → ℝ)) : ℝ :=
      W_sh (π q.1) ⬝ᵥ w + W_aux (π q.1) ⬝ᵥ q.2
    let Z_w (w : K_sh → ℝ) : ℝ := ∫ q, Real.exp (u (S w q)) ∂(μ₀.prod γ_aux)
    ∫ w, (∫ σ : R → α × (K_aux → ℝ),
        f (fun r => (σ r).1) * Wt w (σ i₀) * (∏ r, ψ r (S w (σ r)))
        ∂(Measure.pi fun _ : R => (μ₀.prod γ_aux).tilted (fun q => u (S w q)))) *
        G (Real.log (Z_w w)) ∂γ_sh =
      ∑ j : R, ∫ w, (∫ σ : R → α × (K_aux → ℝ),
          f (fun r => (σ r).1) *
            (W_sh (π (σ i₀).1) ⬝ᵥ α_sh (π (σ j).1) +
              if i₀ = j then W_aux (π (σ i₀).1) ⬝ᵥ α_aux (π (σ j).1) else 0) *
            (ψ' j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
          ∂(Measure.pi fun _ : R => (μ₀.prod γ_aux).tilted (fun q => u (S w q)))) *
          G (Real.log (Z_w w)) ∂γ_sh +
      ∫ w, (∫ σ : Option R → α × (K_aux → ℝ),
          f (fun r => (σ (some r)).1) *
            (W_sh (π (σ (some i₀)).1) ⬝ᵥ α_sh (π (σ none).1)) *
            (∏ r : R, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
          ∂(Measure.pi fun _ : Option R => (μ₀.prod γ_aux).tilted (fun q => u (S w q)))) *
          (deriv G (Real.log (Z_w w)) - (Fintype.card R : ℝ) * G (Real.log (Z_w w))) ∂γ_sh := by
  classical
  have := Fintype.ofFinite L
  intro γ_sh γ_aux S Wt Z_w
  set μ : Measure (α × (K_aux → ℝ)) := μ₀.prod γ_aux with hμ
  have hum : Measurable u := hu.continuous.measurable
  -- the factors `ψ r` are differentiable with derivative `ψ' r - ψ r u'`
  obtain ⟨hψ, hψm, hψ'm, hψ'b⟩ := factor_properties hu hB hψd hM' hψ'
  -- the observables are integrable
  have hfv (v : L → ℝ) : Integrable (fun σ : R → α × (K_aux → ℝ) =>
      f (fun r => (σ r).1) * v (π (σ i₀).1)) (Measure.pi fun _ => μ) :=
    (integrable_comp_fst_pi hfi).mul_of_exists_abs_le ((measurable_of_finite v).comp
      (hπ.comp (measurable_fst.comp (measurable_pi_apply i₀))))
      ((exists_abs_le_of_finite v).imp fun _ h _ => h _)
  have hηf (v : L → ℝ) k : Integrable (fun σ : R → α × (K_aux → ℝ) =>
      (σ i₀).2 k * (f (fun r => (σ r).1) * v (π (σ i₀).1))) (Measure.pi fun _ => μ) :=
    ((integrable_pi_prod_mul (ρ := γ_aux) hfi (g := fun η => η i₀ k)
      (integrable_comp_eval (μ := fun _ : R => γ_aux) (i := i₀) (integrable_comp_eval
        (μ := fun _ : K_aux => gaussianReal 0 1) (i := k) IsGaussian.integrable_id))
      ).mul_of_exists_abs_le ((measurable_of_finite v).comp
        (hπ.comp (measurable_fst.comp (measurable_pi_apply i₀))))
        ((exists_abs_le_of_finite v).imp fun _ h _ => h _)).congr
      (ae_of_all _ fun σ => by simp only [Function.comp_apply]; ring)
  have hSm := measurable_dotProduct_label_add_dotProduct_label hπ α_sh α_aux
  have hZ w : Real.log (Z_w w) ∈ Set.Icc (-B) B := abs_le.1 (abs_log_integral_exp_le_of_ae_abs_le
    (hum.comp (hSm.comp measurable_prodMk_left)).aemeasurable (ae_of_all _ fun q => hB _))
  have h := integral_integral_pi_tilted_sum_add_sum_mul_prod_comp_field (P := γ_sh) (μ := μ)
    (c := fun k w => w k) (c' := fun k q => q.2 k)
    (fun k => IsStdGaussianCoord.pi (μ := fun _ : K_sh => gaussianReal 0 1) (j := k)
      isStdGaussianCoord_gaussianReal)
    (fun k => integrable_comp_eval (μ := fun _ : K_sh => gaussianReal 0 1) (i := k)
      IsGaussian.integrable_id) (fun k w => Function.update_eq_self k w)
    (fun k => (IsStdGaussianCoord.pi (μ := fun _ : K_aux => gaussianReal 0 1) (j := k)
      isStdGaussianCoord_gaussianReal).prod_right (P := μ₀))
    (fun k q => Prod.ext rfl (Function.update_eq_self k q.2)) (S := S) hSm
    (a := fun k q => α_sh (π q.1) k) (a' := fun k q => α_aux (π q.1) k)
    (fun k => (measurable_of_finite (α_sh · k)).comp (hπ.comp measurable_fst))
    (fun k => (exists_abs_le_of_finite (α_sh · k)).imp fun _ h _ => h _)
    (fun k w q τ => (hasDerivAt_dotProduct_update _ _ _ _).add_const _)
    (fun k => (measurable_of_finite (α_aux · k)).comp (hπ.comp measurable_fst))
    (fun k => (exists_abs_le_of_finite (α_aux · k)).imp fun _ h _ => h _)
    (fun k w q => (hasDerivAt_dotProduct_update (α_aux (π q.1)) q.2 k _).const_add
      (α_sh (π q.1) ⬝ᵥ w)) hu hB hD₁ hψ hψ'm hM₀ hψ'b
    hG (fun w => hGb _ (hZ w)) (fun w => hGd _ (hZ w)) i₀ (fun k => hfv (W_sh · k))
    (fun k => hfv (W_aux · k)) (fun k => hηf (W_aux · k) k) (fun k σ τ => by
      have he r : (Function.update σ i₀ ((σ i₀).1, Function.update (σ i₀).2 k τ) r).1 =
          (σ r).1 := by
        rcases eq_or_ne r i₀ with rfl | hr
        · rw [Function.update_self]
        · rw [Function.update_of_ne hr]
      simp only [he])
  simp only [sum_mul_mul_eq_mul_dotProduct, ← mul_add, ← mul_ite_zero] at h
  exact h

/-- **Model-free Gaussian integration by parts for a tilted replica average.** Let `μ₀` be a
probability measure on an old-state space `α` with a measurable projection `π : α → L` onto a
finite spin-label set `L`. With shared Gaussian vector `w` and per-replica auxiliary Gaussian
vectors `η`, field `S w q = α_sh (π q.1) ⬝ᵥ w + α_aux (π q.1) ⬝ᵥ q.2`, multiplier
`Wt w q = W_sh (π q.1) ⬝ᵥ w + W_aux (π q.1) ⬝ᵥ q.2`, and per-replica factors `ψ r` such that
`(ψ r * exp ∘ u)' = ψ' r * exp ∘ u` is bounded (requiring no continuity of `ψ' r`), the quenched
expectation of `⟨f · Wt(σ_{i₀}) · ∏_r ψ_r(S(σ_r))⟩` expands into `R` replica terms plus the fresh
replica term created by differentiating the normalizer. Only `Integrable f (pi μ₀)` is required of
`f` (`G = 1` specialization of `stein_tilted_replica_ratio_mul_comp_log`). -/
theorem stein_tilted_replica_ratio
    {α L K_sh K_aux R : Type*} [MeasurableSpace α]
    [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [Fintype K_sh] [Fintype K_aux] [Fintype R] [DecidableEq R]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (π : α → L) (hπ : Measurable π)
    (α_sh W_sh : L → K_sh → ℝ) (α_aux W_aux : L → K_aux → ℝ)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) {B D₁ : ℝ} (hB : ∀ x, |u x| ≤ B)
    (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (ψ : R → ℝ → ℝ)
    (hψd : ∀ r, Differentiable ℝ fun x => ψ r x * Real.exp (u x))
    {M₀ M' : R → ℝ}
    (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r)
    (hM' : ∀ r x, |deriv (fun x => ψ r x * Real.exp (u x)) x| ≤ M' r)
    (ψ' : R → ℝ → ℝ)
    (hψ' : ∀ r x, deriv (fun x => ψ r x * Real.exp (u x)) x = ψ' r x * Real.exp (u x))
    (i₀ : R)
    {f : (R → α) → ℝ} (hfi : Integrable f (Measure.pi fun _ : R => μ₀)) :
    let γ_sh := Measure.pi fun _ : K_sh => gaussianReal 0 1
    let γ_aux := Measure.pi fun _ : K_aux => gaussianReal 0 1
    let S (w : K_sh → ℝ) (q : α × (K_aux → ℝ)) : ℝ :=
      α_sh (π q.1) ⬝ᵥ w + α_aux (π q.1) ⬝ᵥ q.2
    let Wt (w : K_sh → ℝ) (q : α × (K_aux → ℝ)) : ℝ :=
      W_sh (π q.1) ⬝ᵥ w + W_aux (π q.1) ⬝ᵥ q.2
    ∫ w, ∫ σ : R → α × (K_aux → ℝ),
        f (fun r => (σ r).1) * Wt w (σ i₀) * (∏ r, ψ r (S w (σ r)))
        ∂(Measure.pi fun _ : R => (μ₀.prod γ_aux).tilted (fun q => u (S w q))) ∂γ_sh =
      ∑ j : R, ∫ w, ∫ σ : R → α × (K_aux → ℝ),
          f (fun r => (σ r).1) *
            (W_sh (π (σ i₀).1) ⬝ᵥ α_sh (π (σ j).1) +
              if i₀ = j then W_aux (π (σ i₀).1) ⬝ᵥ α_aux (π (σ j).1) else 0) *
            (ψ' j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
          ∂(Measure.pi fun _ : R => (μ₀.prod γ_aux).tilted (fun q => u (S w q))) ∂γ_sh -
      (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
          f (fun r => (σ (some r)).1) *
            (W_sh (π (σ (some i₀)).1) ⬝ᵥ α_sh (π (σ none).1)) *
            (∏ r : R, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
          ∂(Measure.pi fun _ : Option R => (μ₀.prod γ_aux).tilted (fun q => u (S w q))) ∂γ_sh := by
  intro γ_sh γ_aux S Wt
  have h := stein_tilted_replica_ratio_mul_comp_log μ₀ π hπ α_sh W_sh α_aux W_aux hu hB hD₁
    ψ hψd hM₀ hM' ψ' hψ' (G := fun _ => (1 : ℝ)) (differentiable_const 1)
    (CG := 1) (CG' := 0) (fun _ _ => by simp) (fun _ _ => by simp) i₀ hfi
  dsimp only at h
  simp only [deriv_const', mul_one, zero_sub, mul_neg, integral_neg] at h
  rw [h, sub_eq_add_neg]
  congr 2
  rw [integral_mul_const]; ring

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

/-- **Pathwise derivative of a quenched tilted replica average along a Gaussian rotation, with
only `L¹`-integrability of `f`.** Under an old-state probability measure `μ₀` with finite spin
projection `π : α → L`, shared standard Gaussian `w` and per-replica auxiliary standard Gaussian
`η`, the quenched expectation of `⟨f(σ.1) * ∏_r ψ_r(S_s(σ_r))⟩_{u(S_s)}` has derivative at `s₀`
given by the `R` replica terms plus the fresh-replica normalizer term. Only `Integrable f (pi μ₀)`
is assumed of `f`. -/
theorem hasDerivAt_integral_gaussian_tilted_rotation
    {α L K_sh K_aux R : Type*} [MeasurableSpace α]
    [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [Fintype K_sh] [Fintype K_aux] [Fintype R] [DecidableEq R]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (π : α → L) (hπ : Measurable π)
    (X_sh Y_sh : L → K_sh → ℝ) (X_aux Y_aux : L → K_aux → ℝ)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) {B D₁ : ℝ} (hB : ∀ x, |u x| ≤ B)
    (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    {M₀ M₁ : R → ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁ r)
    {f : (R → α) → ℝ} (hfi : Integrable f (Measure.pi fun _ : R => μ₀))
    (s₀ : ℝ) :
    let γ_sh := Measure.pi fun _ : K_sh => gaussianReal 0 1
    let γ_aux := Measure.pi fun _ : K_aux => gaussianReal 0 1
    let S (s : ℝ) (w : K_sh → ℝ) (q : α × (K_aux → ℝ)) : ℝ :=
      Real.cos s * (X_sh (π q.1) ⬝ᵥ w + X_aux (π q.1) ⬝ᵥ q.2) +
        Real.sin s * (Y_sh (π q.1) ⬝ᵥ w + Y_aux (π q.1) ⬝ᵥ q.2)
    let S' (s : ℝ) (w : K_sh → ℝ) (q : α × (K_aux → ℝ)) : ℝ :=
      -Real.sin s * (X_sh (π q.1) ⬝ᵥ w + X_aux (π q.1) ⬝ᵥ q.2) +
        Real.cos s * (Y_sh (π q.1) ⬝ᵥ w + Y_aux (π q.1) ⬝ᵥ q.2)
    HasDerivAt
      (fun s => ∫ w, ∫ σ : R → α × (K_aux → ℝ),
          f (fun r => (σ r).1) * ∏ r, ψ r (S s w (σ r))
          ∂(Measure.pi fun _ : R => (μ₀.prod γ_aux).tilted (fun q => u (S s w q))) ∂γ_sh)
      ((∑ i : R, ∫ w, ∫ σ : R → α × (K_aux → ℝ),
          f (fun r => (σ r).1) * S' s₀ w (σ i) *
            ((deriv (ψ i) (S s₀ w (σ i)) + ψ i (S s₀ w (σ i)) * deriv u (S s₀ w (σ i))) *
              ∏ r ∈ Finset.univ.erase i, ψ r (S s₀ w (σ r)))
          ∂(Measure.pi fun _ : R => (μ₀.prod γ_aux).tilted (fun q => u (S s₀ w q))) ∂γ_sh) -
        (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
          f (fun r => (σ (some r)).1) * S' s₀ w (σ none) *
            (∏ r : R, ψ r (S s₀ w (σ (some r)))) * deriv u (S s₀ w (σ none))
          ∂(Measure.pi fun _ : Option R => (μ₀.prod γ_aux).tilted (fun q => u (S s₀ w q))) ∂γ_sh)
      s₀ := by
  have := Fintype.ofFinite L
  intro γ_sh γ_aux S S'
  -- the velocity has a bound that is uniform in the angle and in the labels
  set bw : (K_sh → ℝ) → ℝ := fun w => ∑ m, ∑ k, (|X_sh m k| + |Y_sh m k|) * |w k|
  set bη : (K_aux → ℝ) → ℝ := fun η => ∑ m, ∑ k, (|X_aux m k| + |Y_aux m k|) * |η k|
  have hbw : Integrable bw γ_sh := integrable_finsetSum _ fun m _ => integrable_finsetSum _
    fun k _ => (integrable_abs_eval_pi_gaussianReal 0 1 k).const_mul _
  have hbη : Integrable bη γ_aux := integrable_finsetSum _ fun m _ => integrable_finsetSum _
    fun k _ => (integrable_abs_eval_pi_gaussianReal 0 1 k).const_mul _
  have hXm := measurable_dotProduct_label_add_dotProduct_label hπ X_sh X_aux
  have hYm := measurable_dotProduct_label_add_dotProduct_label hπ Y_sh Y_aux
  have hfμ : Integrable (fun σ : R → α × (K_aux → ℝ) => |f fun r => (σ r).1|)
      (Measure.pi fun _ => μ₀.prod γ_aux) := (integrable_comp_fst_pi hfi).abs
  refine hasDerivAt_integral_integral_pi_tilted_mul_prod_comp_field (P := γ_sh)
    (μ := μ₀.prod γ_aux) (S := S) (S' := S') (F := fun σ => f fun r => (σ r).1)
    (b := fun w q => bw w + bη q.2) (fun s => (hXm.const_mul _).add (hYm.const_mul _))
    (fun s => (hXm.const_mul _).add (hYm.const_mul _))
    (fun w q s => ((Real.hasDerivAt_cos s).mul_const _).add ((Real.hasDerivAt_sin s).mul_const _))
    (fun w => (integrable_const _).add (hbη.comp_snd μ₀))
    (fun s w q => abs_neg_sin_mul_add_cos_mul_dotProduct_le X_sh Y_sh X_aux Y_aux s (π q.1) w q.2)
    hu hB hD₁ hψd hM₀ hM₁ (integrable_comp_fst_pi hfi) (fun i => ?_) ?_ s₀
  · refine (((hbw.mul_prod hfμ).congr (ae_of_all _ fun p => mul_comm _ _)).add
      ((integrable_pi_prod_mul (ρ := γ_aux) hfi.abs (integrable_comp_eval
        (μ := fun _ : R => γ_aux) (i := i) hbη)).comp_snd γ_sh)).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, mul_add]
  · refine ((hbw.add (integrable_const (∫ q, bη q.2 ∂(μ₀.prod γ_aux)))).mul_prod hfμ).congr
      (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (hbη.comp_snd μ₀), integral_const, probReal_univ,
      one_smul, mul_comm]

/-- The derivative of a product with `exp ∘ u`, with the exponential taken out. -/
private theorem hasDerivAt_mul_exp {g u : ℝ → ℝ} {g' u' x : ℝ} (hg : HasDerivAt g g' x)
    (hu : HasDerivAt u u' x) :
    HasDerivAt (fun x => g x * Real.exp (u x)) ((g' + g x * u') * Real.exp (u x)) x :=
  (hg.mul hu.exp).congr_deriv (by ring)

private theorem exists_abs_add_le {g h : ℝ → ℝ} :
    (∃ M, ∀ x, |g x| ≤ M) → (∃ M, ∀ x, |h x| ≤ M) → ∃ M, ∀ x, |g x + h x| ≤ M :=
  fun ⟨A, hA⟩ ⟨A', hA'⟩ =>
    ⟨A + A', fun x => (abs_add_le _ _).trans (add_le_add (hA x) (hA' x))⟩

private theorem exists_abs_mul_le {g h : ℝ → ℝ} :
    (∃ M, ∀ x, |g x| ≤ M) → (∃ M, ∀ x, |h x| ≤ M) → ∃ M, ∀ x, |g x * h x| ≤ M :=
  fun ⟨A, hA⟩ ⟨A', hA'⟩ => ⟨A * A', fun x => abs_mul_le_mul_of_abs_le (hA x) (hA' x)⟩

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

/-- **Integration by parts for the velocity of a Gaussian rotation.** The field is
`S = cos s X + sin s Y` and its velocity is `-sin s X + cos s Y`, for two orthogonal linear forms
`X` and `Y` with equal variances. The covariance of the velocity and the field of one replica
vanishes, and for two replicas it is `sin s cos s` times the difference of the shared covariances of
`Y` and `X`. -/
private theorem integral_gaussian_rotation_velocity_mul_prod
    {α L K_sh K_aux R : Type*} [MeasurableSpace α]
    [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [Fintype K_sh] [Fintype K_aux] [Fintype R] [DecidableEq R]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀] (π : α → L) (hπ : Measurable π)
    (X_sh Y_sh : L → K_sh → ℝ) (X_aux Y_aux : L → K_aux → ℝ)
    (horth_sh : ∀ m m', X_sh m ⬝ᵥ Y_sh m' = 0) (horth_aux : ∀ m m', X_aux m ⬝ᵥ Y_aux m' = 0)
    (hvar : ∀ m, X_sh m ⬝ᵥ X_sh m + X_aux m ⬝ᵥ X_aux m =
      Y_sh m ⬝ᵥ Y_sh m + Y_aux m ⬝ᵥ Y_aux m)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) {B D₁ : ℝ} (hB : ∀ x, |u x| ≤ B)
    (hD₁ : ∀ x, |deriv u x| ≤ D₁) {ψ ψ' : R → ℝ → ℝ}
    (hψ : ∀ r x, HasDerivAt (fun x => ψ r x * Real.exp (u x)) (ψ' r x * Real.exp (u x)) x)
    (hM₀ : ∀ r, ∃ M, ∀ x, |ψ r x| ≤ M) (hM₁ : ∀ r, ∃ M, ∀ x, |ψ' r x| ≤ M)
    {f : (R → α) → ℝ} (hfi : Integrable f (Measure.pi fun _ : R => μ₀)) (s : ℝ) (i : R) :
    let γ_sh := Measure.pi fun _ : K_sh => gaussianReal 0 1
    let γ_aux := Measure.pi fun _ : K_aux => gaussianReal 0 1
    let S (w : K_sh → ℝ) (q : α × (K_aux → ℝ)) : ℝ :=
      Real.cos s * (X_sh (π q.1) ⬝ᵥ w + X_aux (π q.1) ⬝ᵥ q.2) +
        Real.sin s * (Y_sh (π q.1) ⬝ᵥ w + Y_aux (π q.1) ⬝ᵥ q.2)
    let C_cov (m m' : L) : ℝ := Y_sh m ⬝ᵥ Y_sh m' - X_sh m ⬝ᵥ X_sh m'
    ∫ w, ∫ σ : R → α × (K_aux → ℝ), f (fun r => (σ r).1) *
        (-Real.sin s * (X_sh (π (σ i).1) ⬝ᵥ w + X_aux (π (σ i).1) ⬝ᵥ (σ i).2) +
          Real.cos s * (Y_sh (π (σ i).1) ⬝ᵥ w + Y_aux (π (σ i).1) ⬝ᵥ (σ i).2)) *
        ∏ r, ψ r (S w (σ r))
        ∂(Measure.pi fun _ : R => (μ₀.prod γ_aux).tilted (fun q => u (S w q))) ∂γ_sh =
      Real.sin s * Real.cos s * (∑ j ∈ Finset.univ.erase i,
        ∫ w, ∫ σ : R → α × (K_aux → ℝ), f (fun r => (σ r).1) * C_cov (π (σ i).1) (π (σ j).1) *
          (ψ' j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
          ∂(Measure.pi fun _ : R => (μ₀.prod γ_aux).tilted (fun q => u (S w q))) ∂γ_sh -
        (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
          f (fun r => (σ (some r)).1) * C_cov (π (σ (some i)).1) (π (σ none).1) *
            (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
          ∂(Measure.pi fun _ : Option R => (μ₀.prod γ_aux).tilted (fun q => u (S w q)))
            ∂γ_sh) := by
  intro γ_sh γ_aux S C_cov
  choose M₀ hM₀ using hM₀
  choose M₁ hM₁ using hM₁
  have h := stein_tilted_replica_ratio μ₀ π hπ
    (Real.cos s • X_sh + Real.sin s • Y_sh) (-Real.sin s • X_sh + Real.cos s • Y_sh)
    (Real.cos s • X_aux + Real.sin s • Y_aux) (-Real.sin s • X_aux + Real.cos s • Y_aux)
    hu hB hD₁ ψ (fun r x => (hψ r x).differentiableAt) hM₀ (M' := fun r => M₁ r * Real.exp B)
    (fun r x => by
      rw [(hψ r x).deriv]
      exact abs_mul_exp_le (hM₁ r x) (le_of_abs_le (hB x)))
    ψ' (fun r x => (hψ r x).deriv) i hfi
  have hfield {a b : ℝ} (l : L) (w : K_sh → ℝ) (η : K_aux → ℝ) :
      (a • X_sh + b • Y_sh) l ⬝ᵥ w + (a • X_aux + b • Y_aux) l ⬝ᵥ η =
        a * (X_sh l ⬝ᵥ w + X_aux l ⬝ᵥ η) + b * (Y_sh l ⬝ᵥ w + Y_aux l ⬝ᵥ η) := by
    simp only [Pi.add_apply, Pi.smul_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  have hcov (m m' : L) : (-Real.sin s • X_sh + Real.cos s • Y_sh) m ⬝ᵥ
      (Real.cos s • X_sh + Real.sin s • Y_sh) m' = Real.sin s * Real.cos s * C_cov m m' := by
    have hyx : Y_sh m ⬝ᵥ X_sh m' = 0 := by rw [dotProduct_comm, horth_sh]
    simp only [Pi.add_apply, Pi.smul_apply, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, horth_sh, hyx, C_cov]
    ring
  have hcov' (m : L) : (-Real.sin s • X_sh + Real.cos s • Y_sh) m ⬝ᵥ
      (Real.cos s • X_sh + Real.sin s • Y_sh) m + (-Real.sin s • X_aux + Real.cos s • Y_aux) m ⬝ᵥ
        (Real.cos s • X_aux + Real.sin s • Y_aux) m = 0 := by
    have hyx : Y_aux m ⬝ᵥ X_aux m = 0 := by rw [dotProduct_comm, horth_aux]
    rw [hcov]
    simp only [Pi.add_apply, Pi.smul_apply, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, horth_aux, hyx, C_cov]
    linear_combination (-Real.sin s * Real.cos s) * hvar m
  dsimp only at h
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

/-- **Full rotation derivative and Gaussian integration by parts at fixed old-state probability
measure `μ₀`.** Under orthogonality `X_sh m ⬝ᵥ Y_sh m' = 0`, `X_aux m ⬝ᵥ Y_aux m' = 0` and equal
total variance `X_sh m ⬝ᵥ X_sh m + X_aux m ⬝ᵥ X_aux m = Y_sh m ⬝ᵥ Y_sh m + Y_aux m ⬝ᵥ Y_aux m`,
the same-replica covariance vanishes identically, and the angle derivative of
`s ↦ ∫ w, ⟨f(σ.1) * ∏_r ψ_r(S_s(w, σ_r))⟩_{u(S_s)} ∂γ_sh` at `s₀` expands into the four-group
off-diagonal covariance formula over `R`, `Option R` and `Option (Option R)` with prefactor
`sin s₀ * cos s₀`. Neither `deriv (deriv u)` nor `deriv (deriv (ψ r))` needs to be continuous. -/
theorem hasDerivAt_integral_gaussian_tilted_rotation_ibp
    {α L K_sh K_aux R : Type*} [MeasurableSpace α]
    [Finite L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [Fintype K_sh] [Fintype K_aux] [Fintype R] [DecidableEq R]
    (μ₀ : Measure α) [IsProbabilityMeasure μ₀]
    (π : α → L) (hπ : Measurable π)
    (X_sh Y_sh : L → K_sh → ℝ) (X_aux Y_aux : L → K_aux → ℝ)
    (horth_sh : ∀ m m', X_sh m ⬝ᵥ Y_sh m' = 0)
    (horth_aux : ∀ m m', X_aux m ⬝ᵥ Y_aux m' = 0)
    (hvar : ∀ m, X_sh m ⬝ᵥ X_sh m + X_aux m ⬝ᵥ X_aux m =
      Y_sh m ⬝ᵥ Y_sh m + Y_aux m ⬝ᵥ Y_aux m)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
    {B D₁ D₂ : ℝ} (hB : ∀ x, |u x| ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    (hψ₂d : ∀ r, Differentiable ℝ (deriv (ψ r)))
    {M₀ M₁ M₂ : R → ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀ r)
    (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁ r)
    (hM₂ : ∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂ r)
    {f : (R → α) → ℝ} (hfi : Integrable f (Measure.pi fun _ : R => μ₀))
    (s₀ : ℝ) :
    let γ_sh := Measure.pi fun _ : K_sh => gaussianReal 0 1
    let γ_aux := Measure.pi fun _ : K_aux => gaussianReal 0 1
    let S (s : ℝ) (w : K_sh → ℝ) (q : α × (K_aux → ℝ)) : ℝ :=
      Real.cos s * (X_sh (π q.1) ⬝ᵥ w + X_aux (π q.1) ⬝ᵥ q.2) +
        Real.sin s * (Y_sh (π q.1) ⬝ᵥ w + Y_aux (π q.1) ⬝ᵥ q.2)
    let C_cov (m m' : L) : ℝ := Y_sh m ⬝ᵥ Y_sh m' - X_sh m ⬝ᵥ X_sh m'
    let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
    HasDerivAt
      (fun s => ∫ w, ∫ σ : R → α × (K_aux → ℝ),
          f (fun r => (σ r).1) * ∏ r, ψ r (S s w (σ r))
          ∂(Measure.pi fun _ : R => (μ₀.prod γ_aux).tilted (fun q => u (S s w q))) ∂γ_sh)
      (Real.sin s₀ * Real.cos s₀ * (
        (∑ i : R, ∑ j ∈ Finset.univ.erase i,
          ∫ w, ∫ σ : R → α × (K_aux → ℝ),
            f (fun r => (σ r).1) * C_cov (π (σ i).1) (π (σ j).1) *
              (ψ_d i (S s₀ w (σ i)) * ψ_d j (S s₀ w (σ j)) *
                ∏ r ∈ (Finset.univ.erase i).erase j, ψ r (S s₀ w (σ r)))
            ∂(Measure.pi fun _ : R => (μ₀.prod γ_aux).tilted (fun q => u (S s₀ w q))) ∂γ_sh) -
        (Fintype.card R : ℝ) * ∑ i : R,
          ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
            f (fun r => (σ (some r)).1) * C_cov (π (σ (some i)).1) (π (σ none).1) *
              (ψ_d i (S s₀ w (σ (some i))) *
                ∏ r ∈ Finset.univ.erase i, ψ r (S s₀ w (σ (some r)))) *
              deriv u (S s₀ w (σ none))
            ∂(Measure.pi fun _ : Option R => (μ₀.prod γ_aux).tilted (fun q => u (S s₀ w q))) ∂γ_sh -
        (Fintype.card R : ℝ) * ∑ j : R,
          ∫ w, ∫ σ : Option R → α × (K_aux → ℝ),
            f (fun r => (σ (some r)).1) * C_cov (π (σ none).1) (π (σ (some j)).1) *
              (ψ_d j (S s₀ w (σ (some j))) *
                ∏ r ∈ Finset.univ.erase j, ψ r (S s₀ w (σ (some r)))) *
              deriv u (S s₀ w (σ none))
            ∂(Measure.pi fun _ : Option R => (μ₀.prod γ_aux).tilted (fun q => u (S s₀ w q))) ∂γ_sh +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
          ∫ w, ∫ σ : Option (Option R) → α × (K_aux → ℝ),
            f (fun r => (σ (some (some r))).1) * C_cov (π (σ (some none)).1) (π (σ none).1) *
              (∏ r : R, ψ r (S s₀ w (σ (some (some r))))) *
              deriv u (S s₀ w (σ (some none))) * deriv u (S s₀ w (σ none))
            ∂(Measure.pi fun _ : Option (Option R) =>
              (μ₀.prod γ_aux).tilted (fun q => u (S s₀ w q))) ∂γ_sh))
      s₀ := by
  intro γ_sh γ_aux S C_cov ψ_d
  -- the factors obtained by differentiating once and twice against the weight `exp ∘ u`
  let ψ_dd (r : R) (x : ℝ) : ℝ := deriv (deriv (ψ r)) x +
    (deriv (ψ r) x * deriv u x + ψ r x * deriv (deriv u) x) + ψ_d r x * deriv u x
  have hd (r : R) (x : ℝ) : HasDerivAt (fun x => ψ r x * Real.exp (u x))
      (ψ_d r x * Real.exp (u x)) x := hasDerivAt_mul_exp (hψd r x).hasDerivAt (hu x).hasDerivAt
  have hdd (r : R) (x : ℝ) : HasDerivAt (fun x => ψ_d r x * Real.exp (u x))
      (ψ_dd r x * Real.exp (u x)) x := hasDerivAt_mul_exp
    ((hψ₂d r x).hasDerivAt.add ((hψd r x).hasDerivAt.mul (hu₂ x).hasDerivAt)) (hu x).hasDerivAt
  have hdu (x : ℝ) := hasDerivAt_mul_exp (hu₂ x).hasDerivAt (hu x).hasDerivAt
  have b₀ (r : R) : ∃ M, ∀ x, |ψ r x| ≤ M := ⟨_, hM₀ r⟩
  have b₁ (r : R) : ∃ M, ∀ x, |ψ_d r x| ≤ M :=
    exists_abs_add_le ⟨_, hM₁ r⟩ (exists_abs_mul_le (b₀ r) ⟨_, hD₁⟩)
  have b₂ (r : R) : ∃ M, ∀ x, |ψ_dd r x| ≤ M :=
    exists_abs_add_le (exists_abs_add_le ⟨_, hM₂ r⟩ (exists_abs_add_le
      (exists_abs_mul_le ⟨_, hM₁ r⟩ ⟨_, hD₁⟩) (exists_abs_mul_le (b₀ r) ⟨_, hD₂⟩)))
      (exists_abs_mul_le (b₁ r) ⟨_, hD₁⟩)
  -- integration by parts in the velocity of replica `i`, whose factor is already differentiated
  have h₁ (i : R) := integral_gaussian_rotation_velocity_mul_prod μ₀ π hπ X_sh Y_sh X_aux Y_aux
    horth_sh horth_aux hvar hu hB hD₁ (ψ := Function.update ψ i (ψ_d i))
    (ψ' := Function.update ψ_d i (ψ_dd i))
    (fun r x => by obtain rfl | hr := eq_or_ne r i <;> simp [*])
    ((Function.forall_update_iff ψ fun _ g => ∃ M, ∀ x, |g x| ≤ M).2 ⟨b₁ i, fun r _ => b₀ r⟩)
    ((Function.forall_update_iff ψ_d fun _ g => ∃ M, ∀ x, |g x| ≤ M).2 ⟨b₂ i, fun r _ => b₁ r⟩)
    hfi s₀ i
  -- integration by parts in the velocity of the fresh replica, whose factor is `u'`
  have h₂ := integral_gaussian_rotation_velocity_mul_prod (R := Option R) μ₀ π hπ X_sh Y_sh X_aux
    Y_aux horth_sh horth_aux hvar hu hB hD₁ (ψ := fun o => o.elim (deriv u) ψ)
    (ψ' := fun o => o.elim (fun x => deriv (deriv u) x + deriv u x * deriv u x) ψ_d)
    (Option.rec hdu hd) (Option.rec ⟨_, hD₁⟩ b₀)
    (Option.rec (exists_abs_add_le ⟨_, hD₂⟩ (exists_abs_mul_le ⟨_, hD₁⟩ ⟨_, hD₁⟩)) b₁)
    (f := fun a => f fun r => a (some r)) ((measurePreserving_pi_comp_injective μ₀
      (Option.some_injective R)).integrable_comp_of_integrable hfi) s₀ none
  refine (hasDerivAt_integral_gaussian_tilted_rotation μ₀ π hπ X_sh Y_sh X_aux Y_aux
    hu hB hD₁ ψ hψd hM₀ hM₁ hfi s₀).congr_deriv ?_
  have hupd (i : R) (x : R → ℝ) : ∏ r, Function.update ψ i (ψ_d i) r (x r) =
      ψ_d i (x i) * ∏ r ∈ Finset.univ.erase i, ψ r (x r) :=
    Finset.prod_apply_update (Finset.mem_univ i) (fun r (g : ℝ → ℝ) => g (x r)) ψ (ψ_d i)
  have hnone : (Finset.univ : Finset (Option R)).erase none =
      Finset.univ.map Function.Embedding.some := by ext (_ | r) <;> simp
  have hsome (j : R) : (Finset.univ : Finset (Option R)).erase (some j) =
      Finset.insertNone (Finset.univ.erase j) := by ext (_ | r) <;> simp
  dsimp only at h₁ h₂ ⊢
  simp only [hupd] at h₁
  simp only [hnone, Finset.sum_map, Function.Embedding.some_apply, hsome] at h₂
  simp only [univ_option,
    Finset.prod_insertNone, Option.elim_none,
    Option.elim_some, Fintype.card_option, Nat.cast_add, Nat.cast_one] at h₂
  have h₁' (i : R) := (h₁ i).trans (congrArg (fun c => Real.sin s₀ * Real.cos s₀ * (c - _))
    (Finset.sum_congr rfl fun j hj => integral_congr_ae (ae_of_all _ fun w => integral_congr_ae
      (ae_of_all _ fun σ => congrArg (HMul.hMul _)
        (update_mul_prod_erase_update ψ ψ_d (ψ_dd i) (fun r => S s₀ w (σ r)) hj)))))
  rw [Finset.sum_congr rfl fun i _ => h₁' i]
  simp only [mul_comm (deriv u _)] at h₂
  dsimp only [S]
  simp only [← mul_assoc] at h₂ ⊢
  rw [h₂]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

end ProbabilityTheory
