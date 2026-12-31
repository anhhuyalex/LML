/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaOverlaps
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaDiffStein
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas

/-!
# Gaussian integration by parts for field-dependent replica observables

Let `⟨·⟩` be the replica average under `Measure.pi fun _ => μ.tilted E`, and let the energy `E`,
its speed `v₁` and an observable `F` of the replicas all depend on a field that a Gaussian
coordinate moves. Stein's lemma differentiates the Gibbs average in that coordinate. When the
observable itself is a first field derivative
`G = ∑_r (F'_r + F v₁(σ_r)) β(σ_r) − n F v₁(σ_*) β(σ_*)`, the result splits into two parts:

* `MeasureTheory.fieldSameTerm`: the terms in which both field shifts sit at the same replica;
  it is linear in the pointwise product `w` of the two shifts;
* `MeasureTheory.fieldCrossTerm`: the terms in which the two shifts sit at distinct replicas
  (fresh replicas included); it is linear in the two-point kernel `U` of the shifts.

## Main results

* `MeasureTheory.integral_fieldDeriv_add_replicaDiff_eq`: for a fixed measure,
  `⟨G'⟩ + replicaDiff G (b v₁) = fieldSameTerm (b β) + fieldCrossTerm (b ⊗ β)`.
* `ProbabilityTheory.IsStdGaussianCoord.integral_mul_integral_pi_tilted`: Stein's identity for a
  Gibbs average whose energy and observable both move along the coordinate lines.
* `ProbabilityTheory.IsStdGaussianCoord.integral_mul_integral_fieldDeriv_eq`: the quenched step,
  `𝔼[c ⟨G⟩] = 𝔼[fieldSameTerm (b β) + fieldCrossTerm (b ⊗ β)]`.
* `MeasureTheory.integral_fieldFirstDeriv_eq`, `MeasureTheory.integral_fieldFirstDeriv_finset_sum`:
  the first field derivative as one integral over `n + 1` replicas, and its additivity in the
  direction, for integrable directions. The part `fieldSameTerm` has the same form.
* `ProbabilityTheory.IsStdGaussianCoord.integral_pi_tilted_mul_slope_eq`: Stein's identity in a
  base coordinate of one replica that moves energy and observable with the same slope.
* `ProbabilityTheory.IsStdGaussianCoord.base_field_eq_fieldSameTerm`: the base step; a Gaussian
  coordinate of the one-replica law produces only the same-replica part.
* `ProbabilityTheory.integral_fieldFirstDeriv_eq_integral_fieldCrossTerm`: the assembly. If the
  field moves at a speed that is a combination of quenched and base Gaussian coordinates and is
  uncorrelated with the field at each point, the same-replica parts cancel and the expected first
  field derivative is the cross-replica part with the covariance kernel of field and speed.

These are the abstract steps behind the derivative of `ν_s(Φ)` along the cavity interpolation of
Talagrand's Section 5.3, for observables `Φ` that depend on the interpolated fields.
-/

@[expose] public section

open MeasureTheory Function Finset

/-- Sums of functions in `L^p`, with the sum written pointwise. -/
private theorem memLp_fun_add {X : Type*} [MeasurableSpace X] {m : Measure X} {p : ENNReal}
    {f g : X → ℝ} (hf : MemLp f p m) (hg : MemLp g p m) : MemLp (fun x => f x + g x) p m :=
  hf.add hg

/-- Differences of functions in `L^p`, with the difference written pointwise. -/
private theorem memLp_fun_sub {X : Type*} [MeasurableSpace X] {m : Measure X} {p : ENNReal}
    {f g : X → ℝ} (hf : MemLp f p m) (hg : MemLp g p m) : MemLp (fun x => f x - g x) p m :=
  hf.sub hg

/-- Closes the goal that a polynomial expression in essentially bounded functions is essentially
bounded. The facts on the factors are listed, since searching the context for them is slow. -/
local syntax "memLp_top" "[" term,* "]" : tactic

macro_rules
  | `(tactic| memLp_top [$ts,*]) => `(tactic|
    repeat' first
      | with_reducible first $[| exact $ts]*
      | with_reducible refine memLp_finsetSum _ fun _ _ => ?_
      | with_reducible refine memLp_fun_add ?_ ?_
      | with_reducible refine memLp_fun_sub ?_ ?_
      | with_reducible refine MemLp.const_mul ?_ _
      | with_reducible refine MemLp.fun_mul (p := ⊤) (q := ⊤) ?_ ?_)

namespace MeasureTheory

variable {α R : Type*} [MeasurableSpace α] [Fintype R]

/-- **Same-replica part of a second field derivative of a Gibbs average.** For an observable `F`
of the replicas with partial derivatives `F' r` and diagonal second partials `F'' r` in the field
of the replica `r`, a one-replica energy speed `v₁` with derivative `v₂`, and a weight `w`, this is
`⟨∑_r (F''_r + 2 F'_r v₁(σ_r)) w(σ_r)⟩ + replicaDiff F ((v₂ + v₁²) w)`. It is linear in `w`. -/
noncomputable def fieldSameTerm (ν : Measure α) (F : (R → α) → ℝ) (F' F'' : R → (R → α) → ℝ)
    (v₁ v₂ w : α → ℝ) : ℝ :=
  (∫ σ, ∑ r, (F'' r σ + 2 * F' r σ * v₁ (σ r)) * w (σ r) ∂(Measure.pi fun _ : R => ν)) +
    replicaDiff ν F (fun a => (v₂ a + v₁ a * v₁ a) * w a)

/-- **Cross-replica part of a second field derivative of a Gibbs average.** The terms of the
second derivative in which the two field shifts sit at distinct replicas, written for a general
two-point kernel `U` (the product `g(a) h(b)` of the two shifts) over `n + 2` replicas: `σ_r`
observed, `σ_*` and `σ_{**}` fresh. It is linear in `U`. -/
noncomputable def fieldCrossTerm [DecidableEq R] (ν : Measure α) (F : (R → α) → ℝ)
    (F' : R → (R → α) → ℝ) (F'' : R → R → (R → α) → ℝ) (v₁ : α → ℝ) (U : α → α → ℝ) : ℝ :=
  ∫ τ : Option (Option R) → α,
    ((∑ r, ∑ r' ∈ Finset.univ.erase r,
        (F'' r r' (fun j => τ (some (some j))) +
          F' r' (fun j => τ (some (some j))) * v₁ (τ (some (some r))) +
          F' r (fun j => τ (some (some j))) * v₁ (τ (some (some r'))) +
          F (fun j => τ (some (some j))) * v₁ (τ (some (some r))) * v₁ (τ (some (some r')))) *
          U (τ (some (some r'))) (τ (some (some r)))) +
      (∑ r, (F' r (fun j => τ (some (some j))) +
          F (fun j => τ (some (some j))) * v₁ (τ (some (some r)))) * v₁ (τ (some none)) *
          (U (τ (some none)) (τ (some (some r))) -
            (Fintype.card R : ℝ) * U (τ (some (some r))) (τ (some none)))) -
      ((Fintype.card R : ℝ) + 1) * (∑ r, (F' r (fun j => τ (some (some j))) +
          F (fun j => τ (some (some j))) * v₁ (τ (some (some r)))) * v₁ (τ none) *
          U (τ none) (τ (some (some r)))) +
      (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
        (F (fun j => τ (some (some j))) * v₁ (τ (some none)) * v₁ (τ none) *
          U (τ none) (τ (some none))))
    ∂(Measure.pi fun _ => ν)


/-- A bounded measurable function is essentially bounded. -/
private theorem memLp_top_of_measurable_bound {X : Type*} [MeasurableSpace X] {m : Measure X}
    {G : X → ℝ} (hG : Measurable G) {M : ℝ} (hM : ∀ x, |G x| ≤ M) : MemLp G ⊤ m :=
  memLp_top_of_bound hG.aestronglyMeasurable M (ae_of_all _ hM)

/-- A bounded observable of the replicas `some (some ·)` is essentially bounded. -/
private theorem memLp_top_comp_replicas (ν : Measure α) {G : (R → α) → ℝ} (hG : Measurable G)
    {M : ℝ} (hM : ∀ σ, |G σ| ≤ M) :
    MemLp (fun τ : Option (Option R) → α => G (fun j => τ (some (some j)))) ⊤
      (Measure.pi fun _ => ν) :=
  memLp_top_of_measurable_bound (by fun_prop) fun _ => hM _

/-- A bounded observable of the replicas times an integrable function of one replica is
integrable. -/
private theorem integrable_mul_comp_replica {J : Type*} [Fintype J] (ν : Measure α)
    [IsProbabilityMeasure ν] {G : (J → α) → ℝ} (hG : Measurable G) {C : ℝ} (hGb : ∀ σ, |G σ| ≤ C)
    {h : α → ℝ} (hh : Integrable h ν) (p : J) :
    Integrable (fun σ => G σ * h (σ p)) (Measure.pi fun _ : J => ν) :=
  (integrable_comp_eval (μ := fun _ : J => ν) (i := p) hh).bdd_mul hG.aestronglyMeasurable
    (ae_of_all _ hGb)

/-- **The first field derivative of a Gibbs average, two forms.** Over `n + 1` replicas,
`⟨∑_r (F'_r + F v₁(σ_r)) h(σ_r) − n F v₁(σ_*) h(σ_*)⟩ = ⟨∑_r F'_r h(σ_r)⟩ +
replicaDiff F (v₁ h)`. The direction `h` need only be integrable. -/
theorem integral_fieldFirstDeriv_eq (ν : Measure α) [IsProbabilityMeasure ν] {F : (R → α) → ℝ}
    {F' : R → (R → α) → ℝ} {v₁ h : α → ℝ} (hF : Measurable F) (hF' : ∀ r, Measurable (F' r))
    (hv₁ : Measurable v₁) (hh : Integrable h ν) {C C' D₁ : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (hF'b : ∀ r σ, |F' r σ| ≤ C') (hv₁b : ∀ a, |v₁ a| ≤ D₁) :
    ∫ σ : Option R → α, ((∑ r, (F' r (fun j => σ (some j)) +
        F (fun j => σ (some j)) * v₁ (σ (some r))) * h (σ (some r))) -
        (Fintype.card R : ℝ) * (F (fun j => σ (some j)) * v₁ (σ none) * h (σ none)))
        ∂(Measure.pi fun _ => ν) =
      (∫ σ, ∑ r, F' r σ * h (σ r) ∂(Measure.pi fun _ => ν)) +
        replicaDiff ν F (fun a => v₁ a * h a) := by
  have hI (o : Option R) := integrable_mul_comp_replica ν
    (G := fun σ : Option R → α => F (fun j => σ (some j))) (by fun_prop) (fun σ => hFb _)
    (hh.bdd_mul hv₁.aestronglyMeasurable (ae_of_all _ hv₁b)) o
  rw [replicaDiff_eq_integral_of_integrable ν F _ hI,
    ← integral_pi_comp_injective ν (Option.some_injective R) (fun σ => ∑ r, F' r σ * h (σ r))
      (integrable_finsetSum _ fun r _ =>
        integrable_mul_comp_replica ν (hF' r) (hF'b r) hh r).aestronglyMeasurable,
    ← integral_add (integrable_finsetSum _ fun r _ => integrable_mul_comp_replica ν
      (G := fun σ : Option R → α => F' r (fun j => σ (some j))) (by fun_prop)
      (fun σ => hF'b r _) hh (some r))]
  · refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [add_mul, sum_add_distrib, mul_sub, mul_sum]
    ring_nf
  · refine ((integrable_finsetSum univ fun i _ => hI (some i)).sub
      ((hI none).const_mul (Fintype.card R : ℝ))).congr (ae_of_all _ fun σ => ?_)
    simp only [Pi.sub_apply, mul_sub, mul_sum]
    ring

/-- The first field derivative of a Gibbs average is additive in the direction: finite sums. -/
theorem integral_fieldFirstDeriv_finset_sum {ι : Type*} (ν : Measure α) [IsProbabilityMeasure ν]
    {F : (R → α) → ℝ} {F' : R → (R → α) → ℝ} {v₁ : α → ℝ} (hF : Measurable F)
    (hF' : ∀ r, Measurable (F' r)) (hv₁ : Measurable v₁) {C C' D₁ : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (hF'b : ∀ r σ, |F' r σ| ≤ C') (hv₁b : ∀ a, |v₁ a| ≤ D₁) (s : Finset ι) {h : ι → α → ℝ}
    (hh : ∀ i ∈ s, Integrable (h i) ν) :
    (∫ σ, ∑ r, F' r σ * ∑ i ∈ s, h i (σ r) ∂(Measure.pi fun _ => ν)) +
        replicaDiff ν F (fun a => v₁ a * ∑ i ∈ s, h i a) =
      ∑ i ∈ s, ((∫ σ, ∑ r, F' r σ * h i (σ r) ∂(Measure.pi fun _ => ν)) +
        replicaDiff ν F (fun a => v₁ a * h i a)) := by
  simp only [mul_sum, sum_add_distrib]
  rw [replicaDiff_finset_sum ν F hF.aestronglyMeasurable hFb s (fun i a => v₁ a * h i a)
    fun i hi => (hh i hi).bdd_mul hv₁.aestronglyMeasurable (ae_of_all _ hv₁b),
    ← integral_finsetSum _ fun i hi => integrable_finsetSum _ fun r _ =>
      integrable_mul_comp_replica ν (hF' r) (hF'b r) (hh i hi) r]
  simp only [sum_comm (s := s)]

/-- The integral of `∑_r A_r h(σ_r) − n B h(σ_*)` over `n + 1` replicas, term by term. -/
private theorem integral_sum_mul_comp_sub_eq (ν : Measure α) [IsProbabilityMeasure ν]
    {A : R → (Option R → α) → ℝ} {B : (Option R → α) → ℝ} (hA : ∀ r, Measurable (A r))
    (hB : Measurable B) {M K : ℝ} (hAb : ∀ r σ, |A r σ| ≤ M) (hBb : ∀ σ, |B σ| ≤ K) {h : α → ℝ}
    (hh : Integrable h ν) {n : ℝ} :
    ∫ σ, ((∑ r, A r σ * h (σ (some r))) - n * (B σ * h (σ none))) ∂(Measure.pi fun _ => ν) =
      (∑ r, ∫ σ, A r σ * h (σ (some r)) ∂(Measure.pi fun _ => ν)) -
        n * ∫ σ, B σ * h (σ none) ∂(Measure.pi fun _ => ν) := by
  have hI (r : R) := integrable_mul_comp_replica ν (hA r) (hAb r) hh (some r)
  rw [integral_sub (integrable_finsetSum _ fun r _ => hI r)
    ((integrable_mul_comp_replica ν hB hBb hh none).const_mul n),
    integral_finsetSum _ fun r _ => hI r, integral_const_mul]

/-- The coefficient `F''_r + 2 F'_r v₁(σ_r)` of the same-replica part is bounded. -/
private theorem abs_add_two_mul_mul_le {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y)
    (hz : |z| ≤ Z) : |x + 2 * y * z| ≤ X + 2 * Y * Z :=
  abs_add_le_add_of_abs_le hx
    (abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le (le_of_eq abs_two) hy) hz)

/-- The coefficient `v₂ + v₁²` of the same-replica part is bounded. -/
private theorem abs_add_mul_self_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x + y * y| ≤ X + Y * Y :=
  abs_add_le_add_of_abs_le hx (abs_mul_le_mul_of_abs_le hy hy)

/-- **The same-replica part as one integral** over `n + 1` replicas. The weight `w` need only be
integrable. -/
theorem fieldSameTerm_eq_integral (ν : Measure α) [IsProbabilityMeasure ν] {F : (R → α) → ℝ}
    {F' F'' : R → (R → α) → ℝ} {v₁ v₂ w : α → ℝ} (hF : Measurable F)
    (hF' : ∀ r, Measurable (F' r)) (hF'' : ∀ r, Measurable (F'' r)) (hv₁ : Measurable v₁)
    (hv₂ : Measurable v₂) (hw : Integrable w ν) {C C' C'' D₁ D₂ : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (hF'b : ∀ r σ, |F' r σ| ≤ C') (hF''b : ∀ r σ, |F'' r σ| ≤ C'') (hv₁b : ∀ a, |v₁ a| ≤ D₁)
    (hv₂b : ∀ a, |v₂ a| ≤ D₂) :
    fieldSameTerm ν F F' F'' v₁ v₂ w =
      ∫ σ : Option R → α, ((∑ r, (F'' r (fun j => σ (some j)) +
          2 * F' r (fun j => σ (some j)) * v₁ (σ (some r)) +
          F (fun j => σ (some j)) * (v₂ (σ (some r)) + v₁ (σ (some r)) * v₁ (σ (some r)))) *
            w (σ (some r))) -
        (Fintype.card R : ℝ) * (F (fun j => σ (some j)) *
          (v₂ (σ none) + v₁ (σ none) * v₁ (σ none)) * w (σ none)))
        ∂(Measure.pi fun _ => ν) :=
  (integral_fieldFirstDeriv_eq ν hF (F' := fun r σ => F'' r σ + 2 * F' r σ * v₁ (σ r))
    (v₁ := fun a => v₂ a + v₁ a * v₁ a) (by fun_prop) (by fun_prop) hw hFb
    (fun r σ => abs_add_two_mul_mul_le (hF''b r σ) (hF'b r σ) (hv₁b _))
    (fun a => abs_add_mul_self_le (hv₂b a) (hv₁b a))).symm

/-- The pointwise algebra behind the quenched step: `G' + G·M = S + Cr`. Replica positions:
`ss r` (observed), `*` (first fresh), `**` (second fresh). -/
private theorem fieldDeriv_pointwise_eq [DecidableEq R] (n : ℝ) (hn : n = Fintype.card R)
    (f : ℝ) (f' : R → ℝ) (f'' : R → R → ℝ) (V1 V2 Bf Bt : R → ℝ)
    (V1s V2s Bfs Bts V1ss Bfss : ℝ) :
    -- G'
    ((∑ r, (∑ r', Bf r' * f'' r r' + (∑ r', Bf r' * f' r') * V1 r + f * Bf r * V2 r) * Bt r) -
        n * (((∑ r', Bf r' * f' r') * V1s + f * Bfs * V2s) * Bts)) +
      -- G · M
      ((∑ r, (f' r + f * V1 r) * Bt r) - n * (f * V1s * Bts)) *
        ((∑ r', Bf r' * V1 r') + Bfs * V1s - (n + 1) * (Bfss * V1ss)) =
    -- S
    ((∑ r, (f'' r r + 2 * f' r * V1 r + f * (V2 r + V1 r * V1 r)) * (Bf r * Bt r)) -
      n * (f * (V2s + V1s * V1s) * (Bfs * Bts))) +
    -- Cr
    ((∑ r, ∑ r' ∈ univ.erase r,
        (f'' r r' + f' r' * V1 r + f' r * V1 r' + f * V1 r * V1 r') * (Bf r' * Bt r)) +
      (∑ r, (f' r + f * V1 r) * V1s * (Bfs * Bt r - n * (Bf r * Bts))) -
      (n + 1) * (∑ r, (f' r + f * V1 r) * V1ss * (Bfss * Bt r)) +
      n * (n + 1) * (f * V1s * V1ss * (Bfss * Bts))) := by
  have hGM : ((∑ r, (f' r + f * V1 r) * Bt r) - n * (f * V1s * Bts)) *
        ((∑ r', Bf r' * V1 r') + Bfs * V1s - (n + 1) * (Bfss * V1ss)) =
      (∑ r, ∑ r', (f' r + f * V1 r) * Bt r * (Bf r' * V1 r')) +
        (∑ r, (f' r + f * V1 r) * Bt r) * (Bfs * V1s - (n + 1) * (Bfss * V1ss)) -
        n * (f * V1s * Bts) * ((∑ r', Bf r' * V1 r') + Bfs * V1s - (n + 1) * (Bfss * V1ss)) := by
    rw [← sum_mul_sum]; ring
  rw [hGM]
  subst hn
  simp only [sum_erase_eq_sub (mem_univ _), two_mul, mul_add, add_mul, mul_sub, mul_sum, sum_mul,
    sum_add_distrib, sum_sub_distrib]
  simp only [mul_comm, mul_assoc, mul_left_comm]
  ring


/-- **The second field derivative of a Gibbs average splits into same- and cross-replica
parts.** Let `G = ∑_r (F'_r + F v₁(σ_r)) β(σ_r) − n F v₁(σ_*) β(σ_*)` be the first derivative of
`⟨F⟩` in the direction `β` (over `n + 1` replicas), and `G'` its derivative in the direction `b`.
Then `⟨G'⟩ + replicaDiff G (b v₁) = fieldSameTerm (b β) + fieldCrossTerm (b ⊗ β)`. -/
theorem integral_fieldDeriv_add_replicaDiff_eq [DecidableEq R] (ν : Measure α)
    [IsProbabilityMeasure ν] {F : (R → α) → ℝ} {F' : R → (R → α) → ℝ}
    {F'' : R → R → (R → α) → ℝ} {v₁ v₂ b β : α → ℝ} (hF : Measurable F)
    (hF' : ∀ r, Measurable (F' r)) (hF'' : ∀ r r', Measurable (F'' r r')) (hv₁ : Measurable v₁)
    (hv₂ : Measurable v₂) (hb : Measurable b) (hβ : Measurable β) {C C' C'' D₁ D₂ Bb Bβ : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) (hF'b : ∀ r σ, |F' r σ| ≤ C') (hF''b : ∀ r r' σ, |F'' r r' σ| ≤ C'')
    (hv₁b : ∀ a, |v₁ a| ≤ D₁) (hv₂b : ∀ a, |v₂ a| ≤ D₂) (hbb : ∀ a, |b a| ≤ Bb)
    (hββ : ∀ a, |β a| ≤ Bβ) :
    (∫ σ : Option R → α,
        ((∑ r, (∑ r', b (σ (some r')) * F'' r r' (fun j => σ (some j)) +
            (∑ r', b (σ (some r')) * F' r' (fun j => σ (some j))) * v₁ (σ (some r)) +
            F (fun j => σ (some j)) * b (σ (some r)) * v₂ (σ (some r))) * β (σ (some r))) -
          (Fintype.card R : ℝ) * (((∑ r', b (σ (some r')) * F' r' (fun j => σ (some j))) *
            v₁ (σ none) + F (fun j => σ (some j)) * b (σ none) * v₂ (σ none)) * β (σ none)))
        ∂(Measure.pi fun _ => ν)) +
      replicaDiff ν (fun σ : Option R → α =>
          (∑ r, (F' r (fun j => σ (some j)) + F (fun j => σ (some j)) * v₁ (σ (some r))) *
            β (σ (some r))) -
          (Fintype.card R : ℝ) * (F (fun j => σ (some j)) * v₁ (σ none) * β (σ none)))
        (fun a => b a * v₁ a) =
    fieldSameTerm ν F F' (fun r => F'' r r) v₁ v₂ (fun a => b a * β a) +
      fieldCrossTerm ν F F' F'' v₁ (fun a a' => b a * β a') := by
  set ρ := Measure.pi fun _ : Option (Option R) => ν
  have mF := memLp_top_comp_replicas ν hF hFb
  have mF' (r : R) := memLp_top_comp_replicas ν (hF' r) (hF'b r)
  have mF'' (r r' : R) := memLp_top_comp_replicas ν (hF'' r r') (hF''b r r')
  have mv₁ (p : Option (Option R)) :=
    memLp_top_comp_eval ν (memLp_top_of_measurable_bound hv₁ hv₁b) p
  have mv₂ (p : Option (Option R)) :=
    memLp_top_comp_eval ν (memLp_top_of_measurable_bound hv₂ hv₂b) p
  have mb (p : Option (Option R)) :=
    memLp_top_comp_eval ν (memLp_top_of_measurable_bound hb hbb) p
  have mβ (p : Option (Option R)) :=
    memLp_top_comp_eval ν (memLp_top_of_measurable_bound hβ hββ) p
  have htr {H : (Option R → α) → ℝ} (hH : Measurable H) :
      ∫ σ, H σ ∂(Measure.pi fun _ : Option R => ν) = ∫ τ, H (fun p => τ (some p)) ∂ρ :=
    (integral_pi_comp_injective ν (Option.some_injective _) H hH.aestronglyMeasurable).symm
  have hsame := fieldSameTerm_eq_integral ν hF hF' (fun r => hF'' r r) hv₁ hv₂
    (w := fun a => b a * β a) (integrable_of_measurable_bound (hb.mul hβ) fun a =>
      abs_mul_le_mul_of_abs_le (hbb a) (hββ a)) hFb hF'b (fun r => hF''b r r) hv₁b hv₂b
  -- the four terms are integrals over the same replicas
  rw [fieldCrossTerm, hsame, htr (by fun_prop), htr (by fun_prop)]
  rw [replicaDiff_eq_integral_of_integrable, ← integral_add, ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    have h := fieldDeriv_pointwise_eq (Fintype.card R : ℝ) rfl (F (fun j => τ (some (some j))))
      (fun r => F' r (fun j => τ (some (some j))))
      (fun r r' => F'' r r' (fun j => τ (some (some j)))) (fun r => v₁ (τ (some (some r))))
      (fun r => v₂ (τ (some (some r)))) (fun r => b (τ (some (some r))))
      (fun r => β (τ (some (some r)))) (v₁ (τ (some none))) (v₂ (τ (some none)))
      (b (τ (some none))) (β (τ (some none))) (v₁ (τ none)) (b (τ none))
    simp only [Fintype.sum_option, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    linear_combination h
  all_goals try intro o
  all_goals refine MemLp.integrable le_top ?_
  all_goals memLp_top [mF, mF' _, mF'' _ _, mv₁ _, mv₂ _, mb _, mβ _]


end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

variable {α R : Type*} [MeasurableSpace α] [Fintype R]

/-- **Stein's identity for a moving Gibbs average in a standard Gaussian coordinate of the
disorder.** Let `c` be a standard Gaussian coordinate of the disorder law `P` along the lines
`upd ω ·`, and let both the energy `E ω` and the replica observable `G ω` move along these lines,
with derivatives `E'` and `G'`. Then
`𝔼[c ⟨G⟩] = 𝔼[⟨G'⟩ + ⟨G ∑_i E'(σ_i)⟩ − ⟨G⟩ ⟨∑_i E'(σ_i)⟩]`. -/
theorem IsStdGaussianCoord.integral_mul_integral_pi_tilted {Ω α R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype R] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {P : Measure Ω} [IsFiniteMeasure P] {c : Ω → ℝ} {upd : Ω → ℝ → Ω}
    (hP : IsStdGaussianCoord P c upd) (hc : Integrable c P) (hupd : ∀ ω, upd ω (c ω) = ω)
    {E E' : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hE' : Measurable fun p : Ω × α => E' p.1 p.2)
    (hEb : ∀ ω, ∃ B, ∀ r a, E (upd ω r) a ≤ B) {D : ℝ} (hE'b : ∀ ω a, |E' ω a| ≤ D)
    (hEd : ∀ ω a r, HasDerivAt (fun q => E (upd ω q) a) (E' (upd ω r) a) r)
    {G G' : Ω → (R → α) → ℝ} (hG : Measurable fun p : Ω × (R → α) => G p.1 p.2)
    (hG' : Measurable fun p : Ω × (R → α) => G' p.1 p.2) {C C' : ℝ}
    (hGb : ∀ ω σ, |G ω σ| ≤ C) (hG'b : ∀ ω σ, |G' ω σ| ≤ C')
    (hGd : ∀ ω σ r, HasDerivAt (fun q => G (upd ω q) σ) (G' (upd ω r) σ) r) :
    ∫ ω, c ω * ∫ σ, G ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω)) ∂P =
      ∫ ω, ((∫ σ, G' ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω))) +
        ((∫ σ, G ω σ * (∑ i, E' ω (σ i)) ∂(Measure.pi fun _ : R => μ.tilted (E ω))) -
          (∫ σ, G ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω))) *
            ∫ σ, (∑ i, E' ω (σ i)) ∂(Measure.pi fun _ : R => μ.tilted (E ω)))) ∂P := by
  have hν (ω : Ω) : IsProbabilityMeasure (μ.tilted (E ω)) := by
    obtain ⟨B, hB⟩ := hEb ω
    refine isProbabilityMeasure_tilted_of_ae_le hE.of_uncurry_left.aemeasurable
      (ae_of_all _ fun a => ?_) (C := B)
    simpa only [hupd] using hB (c ω) a
  have hS : Measurable fun p : Ω × (R → α) => ∑ i, E' p.1 (p.2 i) :=
    Finset.measurable_sum _ fun i _ => hE'.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  have hSb (ω : Ω) (σ : R → α) : |∑ i, E' ω (σ i)| ≤ Fintype.card R * D :=
    Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hE'b ω (σ i)
  have hGS (ω : Ω) (σ : R → α) : |G ω σ * ∑ i, E' ω (σ i)| ≤ C * (Fintype.card R * D) :=
    abs_mul_le_mul_of_abs_le (hGb ω σ) (hSb ω σ)
  have hI := integrable_integral_pi_tilted (P := P) (μ := μ) hE hG hGb
  have hI' := integrable_integral_pi_tilted (P := P) (μ := μ) hE hG' hG'b
  have hIS := integrable_integral_pi_tilted (P := P) (μ := μ) hE hS hSb
  have hIGS := integrable_integral_pi_tilted (P := P) (μ := μ) hE (hG.mul hS) hGS
  have habs (ω : Ω) : |∫ σ, G ω σ ∂(Measure.pi fun _ : R => μ.tilted (E ω))| ≤ C :=
    abs_integral_le_of_forall_abs_le _ (hGb ω)
  refine hP _ _ (hc.mul_bdd hI.aestronglyMeasurable (ae_of_all _ fun ω => habs ω))
    (hI'.add (hIGS.sub (hIS.bdd_mul hI.aestronglyMeasurable
      (ae_of_all _ fun ω => habs ω)))) fun ω => ?_
  obtain ⟨B, hB⟩ := hEb ω
  have hd := hasDerivAt_integral_pi_tilted_moving (μ := μ) (R := R)
    (E := fun r => E (upd ω r)) (E' := fun r => E' (upd ω r)) (t := c ω) (s := Set.univ)
    Filter.univ_mem (fun r _ => hE.of_uncurry_left) (fun r _ a => hB r a)
    (integrable_const D) (fun r _ a => hE'b _ a) (fun a r _ => hEd ω a r)
    (Ψ := fun r => G (upd ω r)) (Ψ' := fun r => G' (upd ω r)) (fun r _ => hG.of_uncurry_left)
    (fun r _ σ => hGb _ σ) (fun r _ σ => hG'b _ σ)
    (fun σ r _ => hGd ω σ r)
  simpa only [hupd] using hd


/-- **Gaussian integration by parts in a base coordinate of one replica.** Let `c` be a standard
Gaussian coordinate of the base law `μ` along the lines `upd a ·`, moving the energy `E` with
derivative `b v` and, in the replica `p`, the observable `Φ` with derivative `b(σ_p) Φ'`. If `β`
does not move along the lines, then under the product of the tilted laws
`⟨Φ β(σ_p) c(σ_p)⟩ = ⟨(Φ' + Φ v(σ_p)) b(σ_p) β(σ_p)⟩`. -/
theorem IsStdGaussianCoord.integral_pi_tilted_mul_slope_eq {J : Type*} [Fintype J] [DecidableEq J]
    {μ : Measure α} [IsFiniteMeasure μ] {c : α → ℝ} {upd : α → ℝ → α}
    (hμ : IsStdGaussianCoord μ c upd) (hc : Integrable c μ) (hupd : ∀ a, upd a (c a) = a)
    {E v b β : α → ℝ} (hE : Measurable E) (hv : Measurable v) (hb : Measurable b)
    (hβ : Measurable β) {B D Bb Bβ : ℝ} (hEb : ∀ a, E a ≤ B) (hvb : ∀ a, |v a| ≤ D)
    (hbb : ∀ a, |b a| ≤ Bb) (hββ : ∀ a, |β a| ≤ Bβ)
    (hEd : ∀ a, HasDerivAt (fun τ => E (upd a τ)) (b a * v a) (c a))
    (hβ_upd : ∀ a τ, β (upd a τ) = β a) (p : J) {Φ Φ' : (J → α) → ℝ} (hΦ : Measurable Φ)
    (hΦ' : Measurable Φ') {C C' : ℝ} (hΦb : ∀ σ, |Φ σ| ≤ C) (hΦ'b : ∀ σ, |Φ' σ| ≤ C')
    (hΦd : ∀ σ, HasDerivAt (fun τ => Φ (update σ p (upd (σ p) τ))) (b (σ p) * Φ' σ) (c (σ p))) :
    ∫ σ, Φ σ * (β (σ p) * c (σ p)) ∂(Measure.pi fun _ : J => μ.tilted E) =
      ∫ σ, (Φ' σ + Φ σ * v (σ p)) * (b (σ p) * β (σ p)) ∂(Measure.pi fun _ : J => μ.tilted E) := by
  have h := hμ.integral_pi_tilted_mul_eq hc hupd hE (E' := fun a => b a * v a) (hb.mul hv) hEb
    (fun a => abs_mul_le_mul_of_abs_le (hbb a) (hvb a)) hEd p (Φ := fun σ => Φ σ * β (σ p))
    (Φ' := fun σ => b (σ p) * Φ' σ * β (σ p)) (by fun_prop) (by fun_prop)
    (fun σ => abs_mul_le_mul_of_abs_le (hΦb σ) (hββ _))
    (fun σ => abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le (hbb _) (hΦ'b σ)) (hββ _))
    fun σ => by simpa only [update_self, hβ_upd] using (hΦd σ).mul_const (β (σ p))
  calc _ = ∫ σ, c (σ p) * (Φ σ * β (σ p)) ∂(Measure.pi fun _ : J => μ.tilted E) :=
        integral_congr_ae (ae_of_all _ fun σ => by ring)
    _ = _ := h.trans (integral_congr_ae (ae_of_all _ fun σ => by ring))

/-- **Gaussian integration by parts in a base coordinate, for a field-dependent observable.**
Let `c` be a standard Gaussian coordinate of the base law `μ` along the lines `upd a ·`, moving
the field with slope `b`: the energy `E` has derivative `b v₁`, the speed `v₁` has derivative
`b v₂`, and in the replica `r` the observable `F` has derivative `b(σ_r) F'_r`, whose derivative
is `b(σ_r) F''_r`. If `β` does not move along the lines, the base term
`⟨∑_r F'_r β c(σ_r)⟩ + replicaDiff F (v₁ β c)` equals `fieldSameTerm` with weight `b β`. -/
theorem IsStdGaussianCoord.base_field_eq_fieldSameTerm [DecidableEq R] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {c : α → ℝ} {upd : α → ℝ → α} (hμ : IsStdGaussianCoord μ c upd)
    (hc : Integrable c μ) (hupd : ∀ a, upd a (c a) = a)
    {E v₁ v₂ b β : α → ℝ} (hE : Measurable E) (hv₁ : Measurable v₁) (hv₂ : Measurable v₂)
    (hb : Measurable b) (hβ : Measurable β) {B D₁ D₂ Bb Bβ : ℝ} (hEb : ∀ a, E a ≤ B)
    (hv₁b : ∀ a, |v₁ a| ≤ D₁) (hv₂b : ∀ a, |v₂ a| ≤ D₂) (hbb : ∀ a, |b a| ≤ Bb)
    (hββ : ∀ a, |β a| ≤ Bβ)
    (hEd : ∀ a, HasDerivAt (fun τ => E (upd a τ)) (b a * v₁ a) (c a))
    (hv₁d : ∀ a, HasDerivAt (fun τ => v₁ (upd a τ)) (b a * v₂ a) (c a))
    (hβ_upd : ∀ a τ, β (upd a τ) = β a)
    {F : (R → α) → ℝ} {F' F'' : R → (R → α) → ℝ} (hF : Measurable F)
    (hF' : ∀ r, Measurable (F' r)) (hF'' : ∀ r, Measurable (F'' r)) {C C' C'' : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) (hF'b : ∀ r σ, |F' r σ| ≤ C') (hF''b : ∀ r σ, |F'' r σ| ≤ C'')
    (hFd : ∀ σ r, HasDerivAt (fun τ => F (update σ r (upd (σ r) τ))) (b (σ r) * F' r σ)
      (c (σ r)))
    (hF'd : ∀ σ r, HasDerivAt (fun τ => F' r (update σ r (upd (σ r) τ))) (b (σ r) * F'' r σ)
      (c (σ r))) :
    (∫ σ, ∑ r, F' r σ * (β (σ r) * c (σ r)) ∂(Measure.pi fun _ : R => μ.tilted E)) +
        replicaDiff (μ.tilted E) F (fun a => v₁ a * (β a * c a)) =
      fieldSameTerm (μ.tilted E) F F' F'' v₁ v₂ (fun a => b a * β a) := by
  have : IsProbabilityMeasure (μ.tilted E) := isProbabilityMeasure_tilted_of_ae_le hE.aemeasurable
    (ae_of_all _ hEb)
  have hβc : Integrable (fun a => β a * c a) (μ.tilted E) :=
    (integrable_tilted_of_ae_le hE.aemeasurable (ae_of_all _ hEb) hc).bdd_mul
      hβ.aestronglyMeasurable (ae_of_all _ hββ)
  have hbβ : Integrable (fun a => b a * β a) (μ.tilted E) :=
    integrable_of_measurable_bound (hb.mul hβ) fun a => abs_mul_le_mul_of_abs_le (hbb a) (hββ a)
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) := abs_mul_le_mul_of_abs_le hx hy
  have hv (a : α) := abs_add_mul_self_le (hv₂b a) (hv₁b a)
  -- both sides are one integral over `n + 1` replicas
  rw [← integral_fieldFirstDeriv_eq _ hF hF' hv₁ hβc hFb hF'b hv₁b,
    fieldSameTerm_eq_integral _ hF hF' hF'' hv₁ hv₂ hbβ hFb hF'b hF''b hv₁b hv₂b,
    integral_sum_mul_comp_sub_eq _ (by fun_prop) (by fun_prop)
      (fun r σ => abs_add_le_add_of_abs_le (hF'b r _) (hmul (hFb _) (hv₁b _)))
      (fun σ => hmul (hFb _) (hv₁b _)) hβc,
    integral_sum_mul_comp_sub_eq _ (by fun_prop) (by fun_prop)
      (fun r σ => abs_add_le_add_of_abs_le (abs_add_two_mul_mul_le (hF''b r _) (hF'b r _) (hv₁b _))
        (hmul (hFb _) (hv _))) (fun σ => hmul (hFb _) (hv _)) hbβ]
  congr 1
  · -- an observed replica
    refine sum_congr rfl fun r _ => (hμ.integral_pi_tilted_mul_slope_eq hc hupd hE hv₁ hb hβ hEb
      hv₁b hbb hββ hEd hβ_upd (some r) (Φ' := fun σ => F'' r (fun j => σ (some j)) +
        (F' r (fun j => σ (some j)) * v₁ (σ (some r)) + F (fun j => σ (some j)) * v₂ (σ (some r))))
      (by fun_prop) (by fun_prop)
      (fun σ => abs_add_le_add_of_abs_le (hF'b r _) (hmul (hFb _) (hv₁b _)))
      (fun σ => abs_add_le_add_of_abs_le (hF''b r _)
        (abs_add_le_add_of_abs_le (hmul (hF'b r _) (hv₁b _)) (hmul (hFb _) (hv₂b _))))
      fun σ => ?_).trans (integral_congr_ae (ae_of_all _ fun σ => by ring))
    have hso (x : α) :
        (fun j => update σ (some r) x (some j)) = update (fun j => σ (some j)) r x :=
      update_comp_eq_of_injective σ (Option.some_injective R) r x
    simp only [update_self, hso]
    refine ((hF'd (fun j => σ (some j)) r).add ((hFd (fun j => σ (some j)) r).mul
      (hv₁d (σ (some r))))).congr_deriv ?_
    simp only [hupd, update_eq_self]
    ring
  · -- the fresh replica
    congr 1
    refine (hμ.integral_pi_tilted_mul_slope_eq hc hupd hE hv₁ hb hβ hEb hv₁b hbb hββ hEd hβ_upd
      none (Φ' := fun σ => F (fun j => σ (some j)) * v₂ (σ none)) (by fun_prop) (by fun_prop)
      (fun σ => hmul (hFb _) (hv₁b _)) (fun σ => hmul (hFb _) (hv₂b _)) fun σ => ?_).trans
        (integral_congr_ae (ae_of_all _ fun σ => by ring))
    simp only [update_self, ne_eq, reduceCtorEq, not_false_eq_true, update_of_ne]
    exact ((hv₁d (σ none)).const_mul _).congr_deriv (by ring)

/-- **Gaussian integration by parts in a quenched coordinate, for a field-dependent observable.**
Let `c` be a standard Gaussian coordinate of the disorder law `P` along the lines `upd ω ·`, moving
the field with slope `b`: the energy `E ω` has derivative `b v₁ ω`, the speed `v₁ ω` has
derivative `b v₂ ω`, and the observable `F ω` has derivative `∑_r b(σ_r) F'_r ω`, whose
derivative in turn is `∑_{r'} b(σ_{r'}) F''_{r r'} ω`. Then for a fixed direction `β`, with
`G = ∑_r (F'_r + F v₁(σ_r)) β(σ_r) − n F v₁(σ_*) β(σ_*)` the derivative of `⟨F⟩` in the direction
`β`, `𝔼[c ⟨G⟩] = 𝔼[fieldSameTerm (b β) + fieldCrossTerm (b ⊗ β)]`. -/
theorem IsStdGaussianCoord.integral_mul_integral_fieldDeriv_eq {Ω α R : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [DecidableEq R] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {P : Measure Ω} [IsFiniteMeasure P] {c : Ω → ℝ}
    {upd : Ω → ℝ → Ω} (hP : IsStdGaussianCoord P c upd) (hc : Integrable c P)
    (hupd : ∀ ω, upd ω (c ω) = ω) {E : Ω → α → ℝ} (hE : Measurable (uncurry E))
    (hEb : ∀ ω, ∃ B, ∀ r a, E (upd ω r) a ≤ B) {F : Ω → (R → α) → ℝ}
    {F' : Ω → R → (R → α) → ℝ} {F'' : Ω → R → R → (R → α) → ℝ} {v₁ v₂ : Ω → α → ℝ}
    {b β : α → ℝ} (hF : Measurable (uncurry F)) (hF' : ∀ r, Measurable (uncurry fun ω => F' ω r))
    (hF'' : ∀ r r', Measurable (uncurry fun ω => F'' ω r r')) (hv₁ : Measurable (uncurry v₁))
    (hv₂ : Measurable (uncurry v₂)) (hb : Measurable b) (hβ : Measurable β)
    {C C' C'' D₁ D₂ Bb Bβ : ℝ} (hFb : ∀ ω σ, |F ω σ| ≤ C) (hF'b : ∀ ω r σ, |F' ω r σ| ≤ C')
    (hF''b : ∀ ω r r' σ, |F'' ω r r' σ| ≤ C'') (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁)
    (hv₂b : ∀ ω a, |v₂ ω a| ≤ D₂) (hbb : ∀ a, |b a| ≤ Bb) (hββ : ∀ a, |β a| ≤ Bβ)
    (hEd : ∀ ω a r, HasDerivAt (fun q => E (upd ω q) a) (b a * v₁ (upd ω r) a) r)
    (hv₁d : ∀ ω a r, HasDerivAt (fun q => v₁ (upd ω q) a) (b a * v₂ (upd ω r) a) r)
    (hFd : ∀ ω σ r, HasDerivAt (fun q => F (upd ω q) σ) (∑ r', b (σ r') * F' (upd ω r) r' σ) r)
    (hF'd : ∀ ω σ r₀ r, HasDerivAt (fun q => F' (upd ω q) r₀ σ)
      (∑ r', b (σ r') * F'' (upd ω r) r₀ r' σ) r) :
    ∫ ω, c ω * ∫ σ : Option R → α,
        ((∑ r, (F' ω r (fun j => σ (some j)) + F ω (fun j => σ (some j)) * v₁ ω (σ (some r))) *
            β (σ (some r))) -
          (Fintype.card R : ℝ) * (F ω (fun j => σ (some j)) * v₁ ω (σ none) * β (σ none)))
        ∂(Measure.pi fun _ => μ.tilted (E ω)) ∂P =
      ∫ ω, (fieldSameTerm (μ.tilted (E ω)) (F ω) (F' ω) (fun r => F'' ω r r) (v₁ ω) (v₂ ω)
          (fun a => b a * β a) +
        fieldCrossTerm (μ.tilted (E ω)) (F ω) (F' ω) (F'' ω) (v₁ ω) (fun a a' => b a * β a'))
        ∂P := by
  have hν (ω : Ω) : IsProbabilityMeasure (μ.tilted (E ω)) := by
    obtain ⟨B, hB⟩ := hEb ω
    refine isProbabilityMeasure_tilted_of_ae_le hE.of_uncurry_left.aemeasurable
      (ae_of_all _ fun a => ?_) (C := B)
    simpa only [hupd] using hB (c ω) a
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) := abs_mul_le_mul_of_abs_le hx hy
  have hadd {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) := abs_add_le_add_of_abs_le hx hy
  have hsub {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) := abs_sub_le_add_of_abs_le hx hy
  have hsum {f : R → ℝ} {K : ℝ} (h : ∀ r, |f r| ≤ K) : |∑ r, f r| ≤ Fintype.card R * K :=
    Finset.abs_sum_le_card_mul_of_abs_le _ h
  have hGb := fun (ω : Ω) (σ : Option R → α) => hsub (hsum fun r =>
    hmul (hadd (hF'b ω r (fun j => σ (some j))) (hmul (hFb ω (fun j => σ (some j)))
      (hv₁b ω (σ (some r))))) (hββ (σ (some r))))
    (hmul (le_refl |(Fintype.card R : ℝ)|) (hmul (hmul (hFb ω (fun j => σ (some j)))
      (hv₁b ω (σ none))) (hββ (σ none))))
  have hint (ω : Ω) : Integrable (fun a => b a * v₁ ω a) (μ.tilted (E ω)) := by
    have := hν ω
    exact integrable_of_measurable_bound (hb.mul hv₁.of_uncurry_left)
      fun a => hmul (hbb a) (hv₁b ω a)
  rw [hP.integral_mul_integral_pi_tilted hc hupd hE (E' := fun ω a => b a * v₁ ω a) (by fun_prop)
    hEb (fun ω a => hmul (hbb a) (hv₁b ω a)) hEd
    (G' := fun ω σ => (∑ r, ((∑ r', b (σ (some r')) * F'' ω r r' (fun j => σ (some j))) +
        (∑ r', b (σ (some r')) * F' ω r' (fun j => σ (some j))) * v₁ ω (σ (some r)) +
        F ω (fun j => σ (some j)) * b (σ (some r)) * v₂ ω (σ (some r))) * β (σ (some r))) -
      (Fintype.card R : ℝ) * (((∑ r', b (σ (some r')) * F' ω r' (fun j => σ (some j))) *
        v₁ ω (σ none) + F ω (fun j => σ (some j)) * b (σ none) * v₂ ω (σ none)) * β (σ none)))
    (by fun_prop) (by fun_prop)
    hGb (fun ω σ => hsub (hsum fun r => hmul (hadd (hadd
      (hsum fun r' => hmul (hbb _) (hF''b ω r r' _))
        (hmul (hsum fun r' => hmul (hbb _) (hF'b ω r' _)) (hv₁b ω _)))
          (hmul (hmul (hFb ω _) (hbb _)) (hv₂b ω _))) (hββ _))
      (hmul le_rfl (hmul (hadd (hmul (hsum fun r' => hmul (hbb _) (hF'b ω r' _)) (hv₁b ω _))
        (hmul (hmul (hFb ω _) (hbb _)) (hv₂b ω _))) (hββ _))))
    fun ω σ ρ => ?_]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have := hν ω
    beta_reduce
    rw [integral_pi_cov_sum_eq_sum_sub_fresh _ _ _ (hGb ω) (fun a => b a * v₁ ω a) (hint ω)]
    · exact integral_fieldDeriv_add_replicaDiff_eq _ hF.of_uncurry_left
        (fun r => (hF' r).of_uncurry_left) (fun r r' => (hF'' r r').of_uncurry_left)
        hv₁.of_uncurry_left hv₂.of_uncurry_left hb hβ (hFb ω) (hF'b ω) (hF''b ω) (hv₁b ω)
        (hv₂b ω) hbb hββ
    · exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine ((HasDerivAt.fun_sum fun r _ => ((hF'd ω _ r ρ).add ((hFd ω _ ρ).mul
      (hv₁d ω _ ρ))).mul_const (β (σ (some r)))).sub ((((hFd ω _ ρ).mul
        (hv₁d ω _ ρ)).mul_const (β (σ none))).const_mul (Fintype.card R : ℝ))).congr_deriv ?_
    congr 1
    · exact Finset.sum_congr rfl fun r _ => by ring
    · ring


end ProbabilityTheory

namespace MeasureTheory

variable {α R : Type*} [MeasurableSpace α] [Fintype R]

/-- The same-replica part vanishes for the weight `0`. -/
theorem fieldSameTerm_zero (ν : Measure α) (F : (R → α) → ℝ) (F' F'' : R → (R → α) → ℝ)
    (v₁ v₂ : α → ℝ) : fieldSameTerm ν F F' F'' v₁ v₂ 0 = 0 := by
  simp only [fieldSameTerm, Pi.zero_apply, mul_zero, sum_const_zero, integral_zero, zero_add]
  exact replicaDiff_zero ν F

/-- The same-replica part is additive in the weight: finite sums. The weights need only be
integrable. -/
theorem fieldSameTerm_finset_sum {ι : Type*} (ν : Measure α) [IsProbabilityMeasure ν]
    {F : (R → α) → ℝ} {F' F'' : R → (R → α) → ℝ} {v₁ v₂ : α → ℝ} (hF : Measurable F)
    (hF' : ∀ r, Measurable (F' r)) (hF'' : ∀ r, Measurable (F'' r)) (hv₁ : Measurable v₁)
    (hv₂ : Measurable v₂) {C C' C'' D₁ D₂ : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (hF'b : ∀ r σ, |F' r σ| ≤ C') (hF''b : ∀ r σ, |F'' r σ| ≤ C'') (hv₁b : ∀ a, |v₁ a| ≤ D₁)
    (hv₂b : ∀ a, |v₂ a| ≤ D₂) (s : Finset ι) {w : ι → α → ℝ} (hw : ∀ i ∈ s, Integrable (w i) ν) :
    fieldSameTerm ν F F' F'' v₁ v₂ (fun a => ∑ i ∈ s, w i a) =
      ∑ i ∈ s, fieldSameTerm ν F F' F'' v₁ v₂ (w i) :=
  integral_fieldFirstDeriv_finset_sum ν hF (F' := fun r σ => F'' r σ + 2 * F' r σ * v₁ (σ r))
    (v₁ := fun a => v₂ a + v₁ a * v₁ a) (by fun_prop) (by fun_prop) hFb
    (fun r σ => abs_add_two_mul_mul_le (hF''b r σ) (hF'b r σ) (hv₁b _))
    (fun a => abs_add_mul_self_le (hv₂b a) (hv₁b a)) s hw

/-- The cross-replica part vanishes for the kernel `0`. -/
theorem fieldCrossTerm_zero [DecidableEq R] (ν : Measure α) (F : (R → α) → ℝ)
    (F' : R → (R → α) → ℝ) (F'' : R → R → (R → α) → ℝ) (v₁ : α → ℝ) :
    fieldCrossTerm ν F F' F'' v₁ 0 = 0 := by
  simp only [fieldCrossTerm, Pi.zero_apply, mul_zero, sum_const_zero, sub_zero, add_zero,
    integral_zero]

/-- The cross-replica part is additive in the kernel `U`. -/
theorem fieldCrossTerm_add [DecidableEq R] (ν : Measure α) [IsProbabilityMeasure ν]
    {F : (R → α) → ℝ} {F' : R → (R → α) → ℝ} {F'' : R → R → (R → α) → ℝ} {v₁ : α → ℝ}
    {U₁ U₂ : α → α → ℝ} (hF : Measurable F) (hF' : ∀ r, Measurable (F' r))
    (hF'' : ∀ r r', Measurable (F'' r r')) (hv₁ : Measurable v₁) (hU₁ : Measurable (uncurry U₁))
    (hU₂ : Measurable (uncurry U₂)) {C C' C'' D₁ K₁ K₂ : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (hF'b : ∀ r σ, |F' r σ| ≤ C') (hF''b : ∀ r r' σ, |F'' r r' σ| ≤ C'')
    (hv₁b : ∀ a, |v₁ a| ≤ D₁) (hU₁b : ∀ a a', |U₁ a a'| ≤ K₁) (hU₂b : ∀ a a', |U₂ a a'| ≤ K₂) :
    fieldCrossTerm ν F F' F'' v₁ (U₁ + U₂) =
      fieldCrossTerm ν F F' F'' v₁ U₁ + fieldCrossTerm ν F F' F'' v₁ U₂ := by
  set ρ := Measure.pi fun _ : Option (Option R) => ν
  have mF := memLp_top_comp_replicas ν hF hFb
  have mF' (r : R) := memLp_top_comp_replicas ν (hF' r) (hF'b r)
  have mF'' (r r' : R) := memLp_top_comp_replicas ν (hF'' r r') (hF''b r r')
  have mv₁ (p : Option (Option R)) :=
    memLp_top_comp_eval ν (memLp_top_of_measurable_bound hv₁ hv₁b) p
  have mU₁ (p p' : Option (Option R)) := memLp_top_of_measurable_bound (m := ρ)
    (G := fun τ => U₁ (τ p) (τ p')) (by fun_prop) fun τ => hU₁b _ _
  have mU₂ (p p' : Option (Option R)) := memLp_top_of_measurable_bound (m := ρ)
    (G := fun τ => U₂ (τ p) (τ p')) (by fun_prop) fun τ => hU₂b _ _
  rw [fieldCrossTerm, fieldCrossTerm, fieldCrossTerm, ← integral_add]
  · refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    simp only [Pi.add_apply, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    ring
  all_goals
    refine MemLp.integrable le_top ?_
    memLp_top [mF, mF' _, mF'' _ _, mv₁ _, mU₁ _ _, mU₂ _ _]

/-- The cross-replica part is additive in the kernel: finite sums. -/
theorem fieldCrossTerm_finset_sum [DecidableEq R] {ι : Type*} (ν : Measure α)
    [IsProbabilityMeasure ν] {F : (R → α) → ℝ} {F' : R → (R → α) → ℝ}
    {F'' : R → R → (R → α) → ℝ} {v₁ : α → ℝ} (hF : Measurable F) (hF' : ∀ r, Measurable (F' r))
    (hF'' : ∀ r r', Measurable (F'' r r')) (hv₁ : Measurable v₁) {C C' C'' D₁ : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) (hF'b : ∀ r σ, |F' r σ| ≤ C') (hF''b : ∀ r r' σ, |F'' r r' σ| ≤ C'')
    (hv₁b : ∀ a, |v₁ a| ≤ D₁) (s : Finset ι) {U : ι → α → α → ℝ}
    (hU : ∀ i ∈ s, Measurable (uncurry (U i))) {K : ℝ} (hUb : ∀ i ∈ s, ∀ a a', |U i a a'| ≤ K) :
    fieldCrossTerm ν F F' F'' v₁ (fun a a' => ∑ i ∈ s, U i a a') =
      ∑ i ∈ s, fieldCrossTerm ν F F' F'' v₁ (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact fieldCrossTerm_zero ν F F' F'' v₁
  | insert j s hj ih =>
    have e : (fun a a' => ∑ i ∈ insert j s, U i a a') = U j + fun a a' => ∑ i ∈ s, U i a a' :=
      funext fun a => funext fun a' => by simp only [sum_insert hj, Pi.add_apply]
    rw [e, fieldCrossTerm_add ν hF hF' hF'' hv₁ (hU j (mem_insert_self j s))
      (by
        have := fun i (hi : i ∈ s) => hU i (mem_insert_of_mem hi)
        exact Finset.measurable_sum s fun i hi => this i hi)
      hFb hF'b hF''b hv₁b (hUb j (mem_insert_self j s)) (K₂ := s.card * K)
      (fun a a' => (abs_sum_le_sum_abs _ _).trans
        ((sum_le_sum fun i hi => hUb i (mem_insert_of_mem hi) a a').trans_eq
          (by rw [sum_const, nsmul_eq_mul]))), sum_insert hj,
      ih (fun i hi => hU i (mem_insert_of_mem hi)) (fun i hi => hUb i (mem_insert_of_mem hi))]


variable {Ω α R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R]

/-- The same-replica part of a moving Gibbs average is integrable in the environment. -/
theorem integrable_fieldSameTerm {μ : Measure α} [IsFiniteMeasure μ] {E : Ω → α → ℝ}
    (hE : Measurable (uncurry E)) {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → (R → α) → ℝ}
    {F' F'' : Ω → R → (R → α) → ℝ}
    {v₁ v₂ : Ω → α → ℝ} {w : α → ℝ} (hF : Measurable (uncurry F))
    (hF' : ∀ r, Measurable (uncurry fun ω => F' ω r))
    (hF'' : ∀ r, Measurable (uncurry fun ω => F'' ω r)) (hv₁ : Measurable (uncurry v₁))
    (hv₂ : Measurable (uncurry v₂)) (hw : Measurable w) {C C' C'' D₁ D₂ K : ℝ}
    (hFb : ∀ ω σ, |F ω σ| ≤ C) (hF'b : ∀ ω r σ, |F' ω r σ| ≤ C')
    (hF''b : ∀ ω r σ, |F'' ω r σ| ≤ C'') (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁)
    (hv₂b : ∀ ω a, |v₂ ω a| ≤ D₂) (hwb : ∀ a, |w a| ≤ K) :
    Integrable (fun ω => fieldSameTerm (μ.tilted (E ω)) (F ω) (F' ω) (F'' ω) (v₁ ω) (v₂ ω) w)
      P := by
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) := abs_mul_le_mul_of_abs_le hx hy
  have hY (ω : Ω) (a : α) := hmul (abs_add_mul_self_le (hv₂b ω a) (hv₁b ω a)) (hwb a)
  simp only [fieldSameTerm, replicaDiff_eq]
  refine (integrable_integral_pi_tilted_of_norm_le hE
      (Measurable.stronglyMeasurable (by fun_prop)) fun ω σ =>
      abs_sum_le_card_mul_of_abs_le _ fun r =>
        hmul (abs_add_two_mul_mul_le (hF''b ω r σ) (hF'b ω r σ) (hv₁b ω (σ r))) (hwb (σ r))).add
    ((integrable_finsetSum _ fun i _ => integrable_integral_pi_tilted_of_norm_le hE
      (Measurable.stronglyMeasurable (by fun_prop))
      fun ω σ => hmul (hFb ω (fun j => σ (some j))) (hY ω (σ (some i)))).sub
    ((integrable_integral_pi_tilted_of_norm_le hE
      (Measurable.stronglyMeasurable (by fun_prop))
      fun ω σ => hmul (hFb ω (fun j => σ (some j))) (hY ω (σ none))).const_mul _))

/-- The cross-replica part of a moving Gibbs average is integrable in the environment. -/
theorem integrable_fieldCrossTerm [DecidableEq R] {μ : Measure α} [IsFiniteMeasure μ]
    {E : Ω → α → ℝ} (hE : Measurable (uncurry E)) {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → (R → α) → ℝ} {F' : Ω → R → (R → α) → ℝ} {F'' : Ω → R → R → (R → α) → ℝ}
    {v₁ : Ω → α → ℝ} {U : α → α → ℝ} (hF : Measurable (uncurry F))
    (hF' : ∀ r, Measurable (uncurry fun ω => F' ω r))
    (hF'' : ∀ r r', Measurable (uncurry fun ω => F'' ω r r')) (hv₁ : Measurable (uncurry v₁))
    (hU : Measurable (uncurry U)) {C C' C'' D₁ K : ℝ} (hFb : ∀ ω σ, |F ω σ| ≤ C)
    (hF'b : ∀ ω r σ, |F' ω r σ| ≤ C') (hF''b : ∀ ω r r' σ, |F'' ω r r' σ| ≤ C'')
    (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁) (hUb : ∀ a a', |U a a'| ≤ K) :
    Integrable (fun ω => fieldCrossTerm (μ.tilted (E ω)) (F ω) (F' ω) (F'' ω) (v₁ ω) U) P := by
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) := abs_mul_le_mul_of_abs_le hx hy
  have hadd {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) := abs_add_le_add_of_abs_le hx hy
  have hsub {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) := abs_sub_le_add_of_abs_le hx hy
  have hsum {s : Finset R} {f : R → ℝ} {M : ℝ} (h : ∀ r, |f r| ≤ M) :
      |∑ r ∈ s, f r| ≤ Fintype.card R * M :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ s)
      fun _ _ _ => abs_nonneg _).trans (by
        simpa using sum_le_card_nsmul univ _ M fun r _ => h r))
  have hG (ω : Ω) (τ : Option (Option R) → α) (r : R) := hadd
    (hF'b ω r (fun j => τ (some (some j))))
    (hmul (hFb ω (fun j => τ (some (some j)))) (hv₁b ω (τ (some (some r)))))
  simp only [fieldCrossTerm]
  exact integrable_integral_pi_tilted_of_norm_le hE
      (Measurable.stronglyMeasurable (by fun_prop)) fun ω τ => hadd (hsub (hadd
    (hsum fun r => hsum fun r' => hmul (hadd (hadd (hadd
      (hF''b ω r r' (fun j => τ (some (some j))))
      (hmul (hF'b ω r' (fun j => τ (some (some j)))) (hv₁b ω (τ (some (some r))))))
      (hmul (hF'b ω r (fun j => τ (some (some j)))) (hv₁b ω (τ (some (some r'))))))
      (hmul (hmul (hFb ω (fun j => τ (some (some j)))) (hv₁b ω (τ (some (some r)))))
        (hv₁b ω (τ (some (some r')))))) (hUb (τ (some (some r'))) (τ (some (some r)))))
    (hsum fun r => hmul (hmul (hG ω τ r) (hv₁b ω (τ (some none))))
      (hsub (hUb (τ (some none)) (τ (some (some r))))
        (hmul (le_refl |(Fintype.card R : ℝ)|) (hUb (τ (some (some r))) (τ (some none)))))))
    (hmul (le_refl |(Fintype.card R : ℝ) + 1|) (hsum fun r => hmul (hmul (hG ω τ r)
      (hv₁b ω (τ none))) (hUb (τ none) (τ (some (some r)))))))
    (hmul (le_refl |(Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1)|)
      (hmul (hmul (hmul (hFb ω (fun j => τ (some (some j)))) (hv₁b ω (τ (some none))))
        (hv₁b ω (τ none))) (hUb (τ none) (τ (some none)))))

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

/-- The first field derivative in a combination of directions, some with a constant amplitude `y i`
and some with an integrable factor `d l`, separated into its terms. -/
private theorem fieldFirstDeriv_coordinates_eq {α R I L : Type*} [MeasurableSpace α] [Fintype R]
    [Fintype I] [Fintype L] (ν : Measure α) [IsProbabilityMeasure ν] {F : (R → α) → ℝ}
    {F' : R → (R → α) → ℝ} {v₁ : α → ℝ} (hF : Measurable F) (hF' : ∀ r, Measurable (F' r))
    (hv₁ : Measurable v₁) {C C' D₁ : ℝ} (hFb : ∀ σ, |F σ| ≤ C) (hF'b : ∀ r σ, |F' r σ| ≤ C')
    (hv₁b : ∀ a, |v₁ a| ≤ D₁) (y : I → ℝ) {β : I → α → ℝ} {g : L → α → ℝ}
    (hβ : ∀ i, Integrable (β i) ν) (hg : ∀ l, Integrable (g l) ν) :
    (∫ σ, ∑ r, F' r σ * (∑ i, β i (σ r) * y i + ∑ l, g l (σ r)) ∂(Measure.pi fun _ => ν)) +
        replicaDiff ν F (fun a => v₁ a * (∑ i, β i a * y i + ∑ l, g l a)) =
      ∑ i, y i * ((∫ σ, ∑ r, F' r σ * β i (σ r) ∂(Measure.pi fun _ => ν)) +
          replicaDiff ν F (fun a => v₁ a * β i a)) +
        ∑ l, ((∫ σ, ∑ r, F' r σ * g l (σ r) ∂(Measure.pi fun _ => ν)) +
          replicaDiff ν F (fun a => v₁ a * g l a)) := by
  have h := integral_fieldFirstDeriv_finset_sum ν hF hF' hv₁ hFb hF'b hv₁b univ
    (h := Sum.elim (fun i a => y i * β i a) g) fun x _ => by
      cases x with
      | inl i => exact (hβ i).const_mul _
      | inr l => exact hg l
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_left_comm _ (y _), ← mul_sum,
    integral_const_mul, replicaDiff_const_mul, ← mul_add] at h
  simpa only [mul_comm _ (y _)] using h

/-- A standard Gaussian coordinate of the disorder times a first field derivative of a Gibbs average
is integrable in the disorder. -/
private theorem integrable_mul_fieldFirstDeriv {Ω α R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype R] {μ : Measure α} [IsFiniteMeasure μ] {P : Measure Ω}
    [IsFiniteMeasure P] {E : Ω → α → ℝ} (hE : Measurable (uncurry E))
    (hν : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω))) {F : Ω → (R → α) → ℝ}
    {F' : Ω → R → (R → α) → ℝ} {v₁ : Ω → α → ℝ} {β : α → ℝ} (hF : Measurable (uncurry F))
    (hF' : ∀ r, Measurable (uncurry fun ω => F' ω r)) (hv₁ : Measurable (uncurry v₁))
    (hβ : Measurable β) {C C' D₁ Bβ : ℝ} (hFb : ∀ ω σ, |F ω σ| ≤ C)
    (hF'b : ∀ ω r σ, |F' ω r σ| ≤ C') (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁) (hββ : ∀ a, |β a| ≤ Bβ)
    {c : Ω → ℝ} (hc : Integrable c P) :
    Integrable (fun ω => c ω * ∫ σ : Option R → α,
      ((∑ r, (F' ω r (fun j => σ (some j)) + F ω (fun j => σ (some j)) * v₁ ω (σ (some r))) *
          β (σ (some r))) -
        (Fintype.card R : ℝ) * (F ω (fun j => σ (some j)) * v₁ ω (σ none) * β (σ none)))
      ∂(Measure.pi fun _ => μ.tilted (E ω))) P := by
  have hb (ω : Ω) (σ : Option R → α) := abs_sub_le_add_of_abs_le
    (abs_sum_le_card_mul_of_abs_le _ fun r => abs_mul_le_mul_of_abs_le (abs_add_le_add_of_abs_le
      (hF'b ω r (fun j => σ (some j))) (abs_mul_le_mul_of_abs_le (hFb ω (fun j => σ (some j)))
        (hv₁b ω (σ (some r))))) (hββ (σ (some r))))
    (abs_mul_le_mul_of_abs_le (le_refl |(Fintype.card R : ℝ)|) (abs_mul_le_mul_of_abs_le
      (abs_mul_le_mul_of_abs_le (hFb ω (fun j => σ (some j))) (hv₁b ω (σ none))) (hββ (σ none))))
  exact hc.mul_bdd (integrable_integral_pi_tilted hE (by fun_prop) hb).aestronglyMeasurable
    (ae_of_all _ fun ω => have := hν ω; abs_integral_le_of_forall_abs_le _ (hb ω))

/-- If the total weight `∑_i b_i β_i + ∑_l b'_l β'_l` vanishes, the same-replica parts cancel
and the cross-replica parts add up. -/
private theorem sum_fieldSameTerm_add_fieldCrossTerm_eq {α R I L : Type*} [MeasurableSpace α]
    [Fintype R] [DecidableEq R] [Fintype I] [Fintype L] (ν : Measure α) [IsProbabilityMeasure ν]
    {F : (R → α) → ℝ} {F' : R → (R → α) → ℝ} {F'' : R → R → (R → α) → ℝ} {v₁ v₂ : α → ℝ}
    (hF : Measurable F) (hF' : ∀ r, Measurable (F' r)) (hF'' : ∀ r r', Measurable (F'' r r'))
    (hv₁ : Measurable v₁) (hv₂ : Measurable v₂) {C C' C'' D₁ D₂ Bb Bβ : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (hF'b : ∀ r σ, |F' r σ| ≤ C') (hF''b : ∀ r r' σ, |F'' r r' σ| ≤ C'')
    (hv₁b : ∀ a, |v₁ a| ≤ D₁) (hv₂b : ∀ a, |v₂ a| ≤ D₂) {b β : I → α → ℝ} {b' β' : L → α → ℝ}
    (hb : ∀ i, Measurable (b i)) (hβ : ∀ i, Measurable (β i)) (hb' : ∀ l, Measurable (b' l))
    (hβ' : ∀ l, Measurable (β' l)) (hbb : ∀ i a, |b i a| ≤ Bb) (hββ : ∀ i a, |β i a| ≤ Bβ)
    (hbb' : ∀ l a, |b' l a| ≤ Bb) (hββ' : ∀ l a, |β' l a| ≤ Bβ)
    (hcancel : ∀ a, ∑ i, b i a * β i a + ∑ l, b' l a * β' l a = 0) :
    ∑ i, (fieldSameTerm ν F F' (fun r => F'' r r) v₁ v₂ (fun a => b i a * β i a) +
        fieldCrossTerm ν F F' F'' v₁ (fun a a' => b i a * β i a')) +
      ∑ l, fieldSameTerm ν F F' (fun r => F'' r r) v₁ v₂ (fun a => b' l a * β' l a) =
    fieldCrossTerm ν F F' F'' v₁ (fun a a' => ∑ i, b i a * β i a') := by
  have h := fieldSameTerm_finset_sum ν hF hF' (fun r => hF'' r r) hv₁ hv₂ hFb hF'b
    (fun r => hF''b r r) hv₁b hv₂b univ
    (w := Sum.elim (fun i a => b i a * β i a) fun l a => b' l a * β' l a) fun x _ => by
      cases x with
      | inl i => exact integrable_of_measurable_bound ((hb i).mul (hβ i)) fun a =>
          abs_mul_le_mul_of_abs_le (hbb i a) (hββ i a)
      | inr l => exact integrable_of_measurable_bound ((hb' l).mul (hβ' l)) fun a =>
          abs_mul_le_mul_of_abs_le (hbb' l a) (hββ' l a)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hcancel] at h
  have h₀ := fieldSameTerm_zero ν F F' (fun r => F'' r r) v₁ v₂
  rw [fieldCrossTerm_finset_sum ν hF hF' hF'' hv₁ hFb hF'b hF''b hv₁b univ
    (U := fun i a a' => b i a * β i a') (fun i _ => by have := hb i; have := hβ i; fun_prop)
    (fun i _ a a' => abs_mul_le_mul_of_abs_le (hbb i a) (hββ i a')), sum_add_distrib]
  linear_combination h₀ - h

/-- **Integration by parts of a first field derivative in Gaussian coordinates.** The field
moves at speed `h ω a = ∑_i β_i(a) c_i(ω) + ∑_l β'_l(a) d_l(a)`, a combination of standard Gaussian
coordinates `c_i` of the disorder and `d_l` of the one-replica law. Along the line of `c_i` the
field moves with slope `b_i`, along that of `d_l` with slope `b'_l`, and the covariance of the field
with its speed at one point vanishes: `∑_i b_i β_i + ∑_l b'_l β'_l = 0`. Then the expected first
field derivative of the Gibbs average of `F` in the direction `h` is the expected cross-replica
part with kernel `Γ(a, a') = ∑_i b_i(a) β_i(a')`. -/
theorem integral_fieldFirstDeriv_eq_integral_fieldCrossTerm {Ω α R I L : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [DecidableEq R] [Fintype I] [Fintype L]
    {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ] {P : Measure Ω} [IsFiniteMeasure P]
    {E : Ω → α → ℝ} (hE : Measurable (uncurry E)) (hEb : ∀ ω, ∃ B, ∀ a, E ω a ≤ B)
    {F : Ω → (R → α) → ℝ} {F' : Ω → R → (R → α) → ℝ} {F'' : Ω → R → R → (R → α) → ℝ}
    {v₁ v₂ : Ω → α → ℝ} (hF : Measurable (uncurry F))
    (hF' : ∀ r, Measurable (uncurry fun ω => F' ω r))
    (hF'' : ∀ r r', Measurable (uncurry fun ω => F'' ω r r')) (hv₁ : Measurable (uncurry v₁))
    (hv₂ : Measurable (uncurry v₂)) {C C' C'' D₁ D₂ Bb Bβ : ℝ} (hFb : ∀ ω σ, |F ω σ| ≤ C)
    (hF'b : ∀ ω r σ, |F' ω r σ| ≤ C') (hF''b : ∀ ω r r' σ, |F'' ω r r' σ| ≤ C'')
    (hv₁b : ∀ ω a, |v₁ ω a| ≤ D₁) (hv₂b : ∀ ω a, |v₂ ω a| ≤ D₂)
    -- the quenched coordinates
    {c : I → Ω → ℝ} {upd : I → Ω → ℝ → Ω} (hP : ∀ i, IsStdGaussianCoord P (c i) (upd i))
    (hc : ∀ i, Integrable (c i) P) (hupd : ∀ i ω, upd i ω (c i ω) = ω)
    (hEbl : ∀ i ω, ∃ B, ∀ r a, E (upd i ω r) a ≤ B) {b β : I → α → ℝ}
    (hb : ∀ i, Measurable (b i)) (hβ : ∀ i, Measurable (β i)) (hbb : ∀ i a, |b i a| ≤ Bb)
    (hββ : ∀ i a, |β i a| ≤ Bβ)
    (hEd : ∀ i ω a r, HasDerivAt (fun q => E (upd i ω q) a) (b i a * v₁ (upd i ω r) a) r)
    (hv₁d : ∀ i ω a r, HasDerivAt (fun q => v₁ (upd i ω q) a) (b i a * v₂ (upd i ω r) a) r)
    (hFd : ∀ i ω σ r, HasDerivAt (fun q => F (upd i ω q) σ)
      (∑ r', b i (σ r') * F' (upd i ω r) r' σ) r)
    (hF'd : ∀ i ω σ r₀ r, HasDerivAt (fun q => F' (upd i ω q) r₀ σ)
      (∑ r', b i (σ r') * F'' (upd i ω r) r₀ r' σ) r)
    -- the base coordinates
    {d : L → α → ℝ} {updb : L → α → ℝ → α} (hμ : ∀ l, IsStdGaussianCoord μ (d l) (updb l))
    (hd : ∀ l, Integrable (d l) μ) (hupdb : ∀ l a, updb l a (d l a) = a) {b' β' : L → α → ℝ}
    (hb' : ∀ l, Measurable (b' l)) (hβ' : ∀ l, Measurable (β' l)) (hbb' : ∀ l a, |b' l a| ≤ Bb)
    (hββ' : ∀ l a, |β' l a| ≤ Bβ)
    (hEd' : ∀ l ω a, HasDerivAt (fun τ => E ω (updb l a τ)) (b' l a * v₁ ω a) (d l a))
    (hv₁d' : ∀ l ω a, HasDerivAt (fun τ => v₁ ω (updb l a τ)) (b' l a * v₂ ω a) (d l a))
    (hβ'_upd : ∀ l a τ, β' l (updb l a τ) = β' l a)
    (hFd' : ∀ l ω σ r, HasDerivAt (fun τ => F ω (update σ r (updb l (σ r) τ)))
      (b' l (σ r) * F' ω r σ) (d l (σ r)))
    (hF'd' : ∀ l ω σ r, HasDerivAt (fun τ => F' ω r (update σ r (updb l (σ r) τ)))
      (b' l (σ r) * F'' ω r r σ) (d l (σ r)))
    -- the field and its speed are uncorrelated at one point
    (hcancel : ∀ a, ∑ i, b i a * β i a + ∑ l, b' l a * β' l a = 0) :
    Integrable (fun ω => (∫ σ, ∑ r, F' ω r σ *
          (∑ i, β i (σ r) * c i ω + ∑ l, β' l (σ r) * d l (σ r))
          ∂(Measure.pi fun _ => μ.tilted (E ω))) +
        replicaDiff (μ.tilted (E ω)) (F ω)
          (fun a => v₁ ω a * (∑ i, β i a * c i ω + ∑ l, β' l a * d l a))) P ∧
    ∫ ω, ((∫ σ, ∑ r, F' ω r σ * (∑ i, β i (σ r) * c i ω + ∑ l, β' l (σ r) * d l (σ r))
        ∂(Measure.pi fun _ => μ.tilted (E ω))) +
      replicaDiff (μ.tilted (E ω)) (F ω)
        (fun a => v₁ ω a * (∑ i, β i a * c i ω + ∑ l, β' l a * d l a))) ∂P =
      ∫ ω, fieldCrossTerm (μ.tilted (E ω)) (F ω) (F' ω) (F'' ω) (v₁ ω)
        (fun a a' => ∑ i, b i a * β i a') ∂P := by
  have hν (ω : Ω) : IsProbabilityMeasure (μ.tilted (E ω)) :=
    isProbabilityMeasure_tilted_of_ae_le hE.of_uncurry_left.aemeasurable
      (ae_of_all _ (hEb ω).choose_spec)
  have hmul {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) := abs_mul_le_mul_of_abs_le hx hy
  have hβi (i : I) (ω : Ω) : Integrable (β i) (μ.tilted (E ω)) :=
    integrable_of_measurable_bound (hβ i) (hββ i)
  -- the derivative is a sum over the coordinates
  have hsplit (ω : Ω) := fieldFirstDeriv_coordinates_eq (μ.tilted (E ω)) hF.of_uncurry_left
    (fun r => (hF' r).of_uncurry_left) hv₁.of_uncurry_left (hFb ω) (hF'b ω) (hv₁b ω)
    (fun i => c i ω) (fun i => hβi i ω) (g := fun l a => β' l a * d l a) fun l =>
      (integrable_tilted_of_ae_le hE.of_uncurry_left.aemeasurable
        (ae_of_all _ (hEb ω).choose_spec) (hd l)).bdd_mul (hβ' l).aestronglyMeasurable
        (ae_of_all _ (hββ' l))
  have hX (i : I) (ω : Ω) := integral_fieldFirstDeriv_eq (μ.tilted (E ω)) hF.of_uncurry_left
    (fun r => (hF' r).of_uncurry_left) hv₁.of_uncurry_left (hβi i ω) (hFb ω) (hF'b ω) (hv₁b ω)
  -- integration by parts in the base coordinates
  have hY (l : L) (ω : Ω) := (hμ l).base_field_eq_fieldSameTerm (hd l) (hupdb l)
    hE.of_uncurry_left hv₁.of_uncurry_left hv₂.of_uncurry_left (hb' l) (hβ' l)
    (hEb ω).choose_spec (hv₁b ω) (hv₂b ω) (hbb' l) (hββ' l) (hEd' l ω) (hv₁d' l ω) (hβ'_upd l)
    hF.of_uncurry_left (fun r => (hF' r).of_uncurry_left) (fun r => (hF'' r r).of_uncurry_left)
    (hFb ω) (hF'b ω) (fun r => hF''b ω r r) (hFd' l ω) (hF'd' l ω)
  simp only [← hX, hY] at hsplit
  -- integrability in the disorder
  have hcX (i : I) := integrable_mul_fieldFirstDeriv (P := P) hE hν hF hF' hv₁ (hβ i) hFb hF'b
    hv₁b (hββ i) (hc i)
  have hS {w : α → ℝ} (hw : Measurable w) {K : ℝ} (hwb : ∀ a, |w a| ≤ K) :=
    integrable_fieldSameTerm (μ := μ) (P := P) hE hF hF' (fun r => hF'' r r) hv₁ hv₂ hw hFb hF'b
      (fun ω r σ => hF''b ω r r σ) hv₁b hv₂b hwb
  have hS' (l : L) := hS (w := fun a => b' l a * β' l a) ((hb' l).mul (hβ' l))
    fun a => hmul (hbb' l a) (hββ' l a)
  have hSC (i : I) := Integrable.fun_add
    (hS (w := fun a => b i a * β i a) ((hb i).mul (hβ i)) fun a => hmul (hbb i a) (hββ i a))
    (integrable_fieldCrossTerm (μ := μ) (P := P) hE hF hF' hF'' hv₁
      (U := fun a a' => b i a * β i a') (by have := hb i; have := hβ i; fun_prop) hFb hF'b hF''b
      hv₁b fun a a' => hmul (hbb i a) (hββ i a'))
  have hIX := integrable_finsetSum univ fun i _ => hcX i
  have hIS := integrable_finsetSum univ fun l _ => hS' l
  simp only [hsplit]
  refine ⟨hIX.add hIS, ?_⟩
  -- integration by parts in the quenched coordinates
  have hIBP := ((integral_finsetSum univ fun i _ => hcX i).trans (sum_congr rfl fun i _ =>
    (hP i).integral_mul_integral_fieldDeriv_eq (μ := μ) (hc i) (hupd i) hE (hEbl i) hF hF' hF'' hv₁
      hv₂ (hb i) (hβ i) hFb hF'b hF''b hv₁b hv₂b (hbb i) (hββ i) (hEd i) (hv₁d i) (hFd i)
      (hF'd i))).trans (integral_finsetSum univ fun i _ => hSC i).symm
  rw [integral_add hIX hIS, hIBP, ← integral_add (integrable_finsetSum _ fun i _ => hSC i) hIS]
  exact integral_congr_ae (ae_of_all _ fun ω => sum_fieldSameTerm_add_fieldCrossTerm_eq _
    hF.of_uncurry_left (fun r => (hF' r).of_uncurry_left)
    (fun r r' => (hF'' r r').of_uncurry_left) hv₁.of_uncurry_left hv₂.of_uncurry_left (hFb ω)
    (hF'b ω) (hF''b ω) (hv₁b ω) (hv₂b ω) hb hβ hb' hβ' hbb hββ hbb' hββ' hcancel)

end ProbabilityTheory
