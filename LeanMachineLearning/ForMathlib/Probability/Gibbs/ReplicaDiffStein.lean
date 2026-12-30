/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaDiffDerivative
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedSmul
import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivUpdate
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct

/-!
# Gaussian integration by parts for replica differences

Let `μ` be a finite measure on any measurable space `α` and let `z ↦ E z` be a path of energies,
uniformly bounded above, with a uniformly bounded derivative `E' z`. For a bounded replica
observable `F` and a path of bounded one-replica observables `h z` with bounded derivative `h' z`,
the replica difference `G z = replicaDiff (μ.tilted (E z)) F (h z)` is bounded with a bounded
derivative (`hasDerivAt_replicaDiff_tilted_moving_replicaDiff`). Stein's lemma for a centred
Gaussian `z ~ 𝒩(0, v)` then gives
`𝔼[z G(z)] = v 𝔼[replicaDiff F (h' z) + replicaDiffWith (replicaDiff · (E' z)) F (h z)]`.

This is the one-coordinate step of every quenched Gaussian integration by parts along a smart
path: the base law is arbitrary (finite spins or continuous auxiliary coordinates), and the
energy may depend on the coordinate in any smooth way, not only through a scalar field.

## Main statements

* `MeasureTheory.abs_replicaDiffWith_replicaDiff_le`: the covariance term is bounded.
* `MeasureTheory.integral_mul_replicaDiff_tilted_gaussianReal`: the Stein identity above.
* `ProbabilityTheory.IsStdGaussianCoord.integral_pi_tilted_mul_eq_of_integrable`,
  `ProbabilityTheory.IsStdGaussianCoord.integral_pi_tilted_mul_eq`,
  `ProbabilityTheory.IsStdGaussianCoord.replicaDiff_tilted_mul_eq`: the companion identity for a
  standard Gaussian coordinate `c` of the base law carried by each replica (for instance an
  auxiliary coordinate `ξ_k` of `μ ⊗ 𝒩(0, 1)^K`): the normalizer does not move, and `c h` becomes
  `∂h + h ∂E` (derivatives along the lines of `c`).
* `ProbabilityTheory.IsStdGaussianCoord.integral_mul_replicaDiff_tilted`: the identity above
  averaged over a structured disorder law in which `c` is a standard Gaussian coordinate
  (`ProbabilityTheory.IsStdGaussianCoord`), e.g. one entry of the Gaussian rows.
* `ProbabilityTheory.IsStdGaussianCoord.integral_mul_replicaDiff_tilted_update`,
  `ProbabilityTheory.IsStdGaussianCoord.replicaDiff_tilted_mul_update`: both identities for an
  energy `e + V(Y)` of a field vector `Y` whose coordinate `k` moves affinely along the lines of
  `c` (quenched and base coordinate respectively).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Function
open scoped Topology NNReal

namespace MeasureTheory

/-- The covariance term `replicaDiffWith (replicaDiff ν · e) F h` of the derivative of a replica
difference is bounded by `2|R| · C H · 2(|R| + 1) D` when `|F| ≤ C`, `|h| ≤ H`, `|e| ≤ D`. -/
theorem abs_replicaDiffWith_replicaDiff_le {α R : Type*} [MeasurableSpace α] [Fintype R]
    (ν : Measure α) [IsProbabilityMeasure ν] {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) {h : α → ℝ} (hh : Measurable h) {H : ℝ} (hhb : ∀ a, |h a| ≤ H)
    {e : α → ℝ} (he : Measurable e) {D : ℝ} (heb : ∀ a, |e a| ≤ D) :
    |replicaDiffWith (fun G => replicaDiff ν G e) F h| ≤
      2 * (Fintype.card R : ℝ) * (C * H * (2 * ((Fintype.card R : ℝ) + 1) * D)) := by
  have hT (i : Option R) : |replicaDiff ν (fun σ : Option R → α =>
      F (fun j => σ (some j)) * h (σ i)) e| ≤
      C * H * (2 * ((Fintype.card R : ℝ) + 1) * D) := by
    have := abs_replicaDiff_le ν (fun σ : Option R → α => F (fun j => σ (some j)) * h (σ i))
      ((hF.comp (by fun_prop)).mul (hh.comp (measurable_pi_apply i))) (C := C * H)
      (fun σ =>
        abs_mul_le_mul_of_abs_le (hFb _) (hhb _)) e he heb
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at this
    linarith
  rw [replicaDiffWith]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, Nat.abs_cast]
  have h1 := Finset.abs_sum_le_card_mul_of_abs_le _ fun i => hT (some i)
  have h2 := mul_le_mul_of_nonneg_left (hT none) (Nat.cast_nonneg (Fintype.card R))
  linarith

/-- **Gaussian integration by parts for a replica difference.** For a path of energies `E z`
bounded above by `B` with derivative `|E' z| ≤ D`, a bounded measurable replica observable `F`
and a path of one-replica observables `|h z| ≤ H` with derivative `|h' z| ≤ H'`, for
`z ~ 𝒩(0, v)`:
`𝔼[z · replicaDiff_z F (h z)] =
v 𝔼[replicaDiff_z F (h' z) + replicaDiffWith (replicaDiff_z · (E' z)) F (h z)]`, where
`replicaDiff_z` is taken under `μ.tilted (E z)`. -/
theorem integral_mul_replicaDiff_tilted_gaussianReal {α R : Type*} [MeasurableSpace α]
    [Fintype R] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ] (v : ℝ≥0)
    {E E' : ℝ → α → ℝ} (hE : ∀ z, Measurable (E z)) {B D : ℝ}
    (hEb : ∀ z a, E z a ≤ B) (hE'b : ∀ z a, |E' z a| ≤ D)
    (hd : ∀ a z, HasDerivAt (fun q => E q a) (E' z a) z)
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    {h h' : ℝ → α → ℝ} (hh : ∀ z, Measurable (h z))
    {H H' : ℝ} (hhb : ∀ z a, |h z a| ≤ H) (hh'b : ∀ z a, |h' z a| ≤ H')
    (hhd : ∀ a z, HasDerivAt (fun q => h q a) (h' z a) z) :
    ∫ z, z * replicaDiff (μ.tilted (E z)) F (h z) ∂gaussianReal 0 v =
      v * ∫ z, (replicaDiff (μ.tilted (E z)) F (h' z) +
        replicaDiffWith (fun G => replicaDiff (μ.tilted (E z)) G (E' z)) F (h z))
        ∂gaussianReal 0 v := by
  have hν (z : ℝ) : IsProbabilityMeasure (μ.tilted (E z)) :=
    isProbabilityMeasure_tilted_of_ae_le (hE z).aemeasurable (ae_of_all _ (hEb z))
  have hE' (z : ℝ) : Measurable (E' z) := measurable_of_hasDerivAt_param_of_eventually
    (G := fun a q => E q a) (hd · z) (.of_forall hE)
  have hh' (z : ℝ) : Measurable (h' z) := measurable_of_hasDerivAt_param_of_eventually
    (G := fun a q => h q a) (hhd · z) (.of_forall hh)
  refine integral_id_smul_gaussianReal_eq_of_norm_deriv_le v (fun z =>
    hasDerivAt_replicaDiff_tilted_moving_replicaDiff (s := Set.univ) Filter.univ_mem
      (fun r _ => hE r) (fun r _ => hEb r) (integrable_const D)
      (fun r _ => hE'b r) (fun a r _ => hd a r) hF hFb (fun r _ => hh r)
      (fun r _ => hhb r) (fun r _ => hh'b r) (fun a r _ => hhd a r))
    (C' := C * ((Fintype.card R : ℝ) * H' + (Fintype.card R : ℝ) * H') +
      2 * (Fintype.card R : ℝ) * (C * H * (2 * ((Fintype.card R : ℝ) + 1) * D))) (fun z => ?_)
  exact (abs_add_le _ _).trans (add_le_add (abs_replicaDiff_le _ F hF hFb _ (hh' z) (hh'b z))
    (abs_replicaDiffWith_replicaDiff_le _ hF hFb (hh z) (hhb z) (hE' z) (hE'b z)))

/-- **Stein in a standard Gaussian coordinate of the base law, inside one replica of a Gibbs
measure.** Let `c` be a standard Gaussian coordinate of the σ-finite base law `μ` along the lines
`upd a ·` (with `upd a (c a) = a`), and tilt `μ` by an energy `E ≤ B` with derivative `E'` along
the lines. If `Φ` has derivative `Φ'` along the lines of the replica `i`, then
`⟨c(σ_i) Φ⟩ = ⟨Φ' + Φ E'(σ_i)⟩` under the product of `|J|` copies of the Gibbs measure, as soon as
the two observables are integrable for the product of the base laws. The normalizer does not depend
on the coordinate, so the integration by parts sees the observable and the Boltzmann weight of the
replica `i`. -/
theorem _root_.ProbabilityTheory.IsStdGaussianCoord.integral_pi_tilted_mul_eq_of_integrable
    {J A : Type*}
    [MeasurableSpace A] [Fintype J] [DecidableEq J] {μ : Measure A} [SigmaFinite μ] {c : A → ℝ}
    {upd : A → ℝ → A} (hμ : IsStdGaussianCoord μ c upd)
    (hupd : ∀ a, upd a (c a) = a) {E E' : A → ℝ} (hE : Measurable E) {B : ℝ} (hEb : ∀ a, E a ≤ B)
    (hEd : ∀ a, HasDerivAt (fun τ => E (upd a τ)) (E' a) (c a))
    (i : J) {Φ Φ' : (J → A) → ℝ}
    (hΦi : Integrable (fun σ => c (σ i) * Φ σ) (Measure.pi fun _ : J => μ))
    (hΦ'i : Integrable (fun σ => Φ' σ + Φ σ * E' (σ i)) (Measure.pi fun _ : J => μ))
    (hΦ : ∀ σ, HasDerivAt (fun τ => Φ (update σ i (upd (σ i) τ))) (Φ' σ) (c (σ i))) :
    ∫ σ, c (σ i) * Φ σ ∂(Measure.pi fun _ : J => μ.tilted E) =
      ∫ σ, (Φ' σ + Φ σ * E' (σ i)) ∂(Measure.pi fun _ : J => μ.tilted E) := by
  rw [integral_pi_tilted_eq_div, integral_pi_tilted_eq_div]
  congr 1
  set Eσ : (J → A) → ℝ := fun σ => ∑ j, E (σ j) with hEσ
  have hsum (σ : J → A) (y : A) :
      Eσ (update σ i y) = E y + ∑ j ∈ univ.erase i, E (σ j) :=
    Finset.sum_apply_update (Finset.mem_univ i) (fun _ => E) σ y
  have hΨ (σ : J → A) :
      HasDerivAt (fun τ => Φ (update σ i (upd (σ i) τ)) *
          Real.exp (Eσ (update σ i (upd (σ i) τ))))
        ((Φ' σ + Φ σ * E' (σ i)) * Real.exp (Eσ σ)) (c (σ i)) := by
    have hσ : Eσ σ = E (σ i) + ∑ j ∈ univ.erase i, E (σ j) := by
      simpa only [update_eq_self] using hsum σ (σ i)
    simp only [hsum, hσ]
    have h := (hΦ σ).mul (((hEd (σ i)).add_const (∑ j ∈ univ.erase i, E (σ j))).exp)
    simp only [hupd, update_eq_self] at h
    exact h.congr_deriv (by ring)
  have hexp {X : (J → A) → ℝ} (hX : Integrable X (Measure.pi fun _ : J => μ)) :
      Integrable (fun σ => X σ * Real.exp (Eσ σ)) (Measure.pi fun _ : J => μ) :=
    hX.mul_bdd (g := fun σ => Real.exp (Eσ σ)) (c := Real.exp (Fintype.card J * B))
      (Finset.measurable_sum _ fun j _ => hE.comp (measurable_pi_apply j)).exp.aestronglyMeasurable
      (ae_of_all _ fun σ => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
        exact (Finset.sum_le_sum fun j _ => hEb (σ j)).trans_eq (by simp))
  have h := IsStdGaussianCoord.pi (μ := fun _ : J => μ) (j := i) hμ
    (fun σ => Φ σ * Real.exp (Eσ σ)) _ ((hexp hΦi).congr (ae_of_all _ fun σ => mul_assoc _ _ _))
    (hexp hΦ'i) hΨ
  simpa only [mul_assoc] using h

/-- `IsStdGaussianCoord.integral_pi_tilted_mul_eq_of_integrable` for bounded measurable `Φ`, `Φ'`
and `E'`, a finite base law and an integrable coordinate `c`. -/
theorem _root_.ProbabilityTheory.IsStdGaussianCoord.integral_pi_tilted_mul_eq {J A : Type*}
    [MeasurableSpace A] [Fintype J] [DecidableEq J] {μ : Measure A} [IsFiniteMeasure μ] {c : A → ℝ}
    {upd : A → ℝ → A} (hμ : IsStdGaussianCoord μ c upd) (hc : Integrable c μ)
    (hupd : ∀ a, upd a (c a) = a) {E E' : A → ℝ} (hE : Measurable E) (hE' : Measurable E')
    {B D : ℝ} (hEb : ∀ a, E a ≤ B) (hE'b : ∀ a, |E' a| ≤ D)
    (hEd : ∀ a, HasDerivAt (fun τ => E (upd a τ)) (E' a) (c a))
    (i : J) {Φ Φ' : (J → A) → ℝ} (hΦm : Measurable Φ) (hΦ'm : Measurable Φ')
    {C C' : ℝ} (hΦb : ∀ σ, |Φ σ| ≤ C) (hΦ'b : ∀ σ, |Φ' σ| ≤ C')
    (hΦ : ∀ σ, HasDerivAt (fun τ => Φ (update σ i (upd (σ i) τ))) (Φ' σ) (c (σ i))) :
    ∫ σ, c (σ i) * Φ σ ∂(Measure.pi fun _ : J => μ.tilted E) =
      ∫ σ, (Φ' σ + Φ σ * E' (σ i)) ∂(Measure.pi fun _ : J => μ.tilted E) :=
  hμ.integral_pi_tilted_mul_eq_of_integrable hupd hE hEb hEd i
    ((integrable_comp_eval (μ := fun _ : J => μ) (i := i) hc).mul_bdd
      hΦm.aestronglyMeasurable (ae_of_all _ hΦb))
    (integrable_of_measurable_bound (hΦ'm.add (hΦm.mul (hE'.comp (measurable_pi_apply i))))
      fun σ => (abs_add_le _ _).trans
        (add_le_add (hΦ'b σ) (abs_mul_le_mul_of_abs_le (hΦb σ) (hE'b _)))) hΦ

/-- **Stein in a standard Gaussian coordinate of the base law, replica-difference form.** For an
observable `F` of the replicas that does not move along the lines of the coordinate `c`, and a
one-replica observable `h` with bounded derivative `h'` along the lines,
`replicaDiff ν F (c h) = replicaDiff ν F (h' + h E')` under `ν = μ.tilted E`. -/
theorem _root_.ProbabilityTheory.IsStdGaussianCoord.replicaDiff_tilted_mul_eq {R A : Type*}
    [MeasurableSpace A] [Fintype R] [DecidableEq R] {μ : Measure A} [IsFiniteMeasure μ]
    {c : A → ℝ} {upd : A → ℝ → A}
    (hμ : IsStdGaussianCoord μ c upd) (hc : Integrable c μ) (hupd : ∀ a, upd a (c a) = a)
    {E E' : A → ℝ} (hE : Measurable E) (hE' : Measurable E') {B D : ℝ} (hEb : ∀ a, E a ≤ B)
    (hE'b : ∀ a, |E' a| ≤ D) (hEd : ∀ a, HasDerivAt (fun τ => E (upd a τ)) (E' a) (c a))
    {F : (R → A) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (hFupd : ∀ σ r τ, F (update σ r (upd (σ r) τ)) = F σ)
    {h h' : A → ℝ} (hh : Measurable h) (hh' : Measurable h') {H H' : ℝ}
    (hhb : ∀ a, |h a| ≤ H) (hh'b : ∀ a, |h' a| ≤ H')
    (hhd : ∀ a, HasDerivAt (fun τ => h (upd a τ)) (h' a) (c a)) :
    replicaDiff (μ.tilted E) F (fun a => c a * h a) =
      replicaDiff (μ.tilted E) F (fun a => h' a + h a * E' a) := by
  have hFo : Measurable fun σ : Option R → A => F fun r => σ (some r) := hF.comp (by fun_prop)
  have hFo_upd (σ : Option R → A) (i : Option R) (τ : ℝ) :
      (F fun r => update σ i (upd (σ i) τ) (some r)) = F fun r => σ (some r) := by
    rcases i with _ | r
    · simp only [update_of_ne (Option.some_ne_none _)]
    · have he : (fun r' => update σ (some r) (upd (σ (some r)) τ) (some r')) =
          update (fun r' => σ (some r')) r (upd (σ (some r)) τ) := by
        funext r'
        by_cases hr : r' = r
        · subst hr; simp
        · rw [update_of_ne hr, update_of_ne ((Option.some_injective R).ne hr)]
      rw [he]
      exact hFupd (fun r' => σ (some r')) r τ
  have key (i : Option R) :
      ∫ σ : Option R → A, (F fun r => σ (some r)) * (c (σ i) * h (σ i))
        ∂(Measure.pi fun _ => μ.tilted E) =
      ∫ σ : Option R → A, (F fun r => σ (some r)) * (h' (σ i) + h (σ i) * E' (σ i))
        ∂(Measure.pi fun _ => μ.tilted E) := by
    have hI := hμ.integral_pi_tilted_mul_eq hc hupd hE hE' hEb hE'b hEd i
      (Φ := fun σ => (F fun r => σ (some r)) * h (σ i))
      (Φ' := fun σ => (F fun r => σ (some r)) * h' (σ i))
      (hFo.mul (hh.comp (measurable_pi_apply i))) (hFo.mul (hh'.comp (measurable_pi_apply i)))
      (C := C * H) (C' := C * H')
      (fun σ =>
        abs_mul_le_mul_of_abs_le (hFb _) (hhb _))
      (fun σ =>
        abs_mul_le_mul_of_abs_le (hFb _) (hh'b _))
      (fun σ => by
        simp only [hFo_upd, update_self]
        exact (hhd (σ i)).const_mul _)
    calc _ = ∫ σ : Option R → A, c (σ i) * ((F fun r => σ (some r)) * h (σ i))
          ∂(Measure.pi fun _ => μ.tilted E) :=
          integral_congr_ae (ae_of_all _ fun σ => by ring)
      _ = _ := hI.trans (integral_congr_ae (ae_of_all _ fun σ => by ring))
  simp only [replicaDiff_eq, key]

/-- **Measurability in the environment of a replica difference with an environment-dependent
observable.** -/
theorem measurable_replicaDiff_tilted_dep {Ω α R : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [Fintype R] {μ : Measure α} [SigmaFinite μ] {E e : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) (he : Measurable fun p : Ω × α => e p.1 p.2)
    {G : Ω → (R → α) → ℝ} (hG : Measurable fun p : Ω × (R → α) => G p.1 p.2) :
    Measurable fun ω => replicaDiff (μ.tilted (E ω)) (G ω) (e ω) := by
  have hGo : Measurable fun p : Ω × (Option R → α) => G p.1 (fun j => p.2 (some j)) :=
    hG.comp (measurable_fst.prodMk (measurable_pi_iff.2 fun j =>
      (measurable_pi_apply _).comp measurable_snd))
  have hei (i : Option R) : Measurable fun p : Ω × (Option R → α) => e p.1 (p.2 i) :=
    he.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  simp_rw [replicaDiff_eq]
  refine (Finset.measurable_sum _ fun i _ => ?_).sub
    ((measurable_integral_pi_tilted hE (hGo.mul (hei none))).const_mul _)
  exact measurable_integral_pi_tilted hE (hGo.mul (hei (some i)))

/-- **Measurability in the environment of the covariance term** of the derivative of a replica
difference. -/
theorem measurable_replicaDiffWith_replicaDiff_tilted {Ω α R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype R] {μ : Measure α} [SigmaFinite μ] {E e h : Ω → α → ℝ}
    (hE : Measurable fun p : Ω × α => E p.1 p.2) (he : Measurable fun p : Ω × α => e p.1 p.2)
    (hh : Measurable fun p : Ω × α => h p.1 p.2) {F : (R → α) → ℝ} (hF : Measurable F) :
    Measurable fun ω => replicaDiffWith (fun G => replicaDiff (μ.tilted (E ω)) G (e ω)) F
      (h ω) := by
  have hFo : Measurable fun σ : Option R → α => F fun j => σ (some j) :=
    hF.comp (measurable_pi_iff.2 fun j => measurable_pi_apply _)
  have hT (i : Option R) : Measurable fun ω => replicaDiff (μ.tilted (E ω))
      (fun σ : Option R → α => F (fun j => σ (some j)) * h ω (σ i)) (e ω) :=
    measurable_replicaDiff_tilted_dep hE he ((hFo.comp measurable_snd).mul
      (hh.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))))
  simp only [replicaDiffWith]
  exact (Finset.measurable_sum _ fun i _ => hT (some i)).sub ((hT none).const_mul _)

/-- **Gaussian integration by parts for a replica difference in a standard Gaussian coordinate
of the disorder.** Let `c` be a standard Gaussian coordinate of the disorder law `P` along the
lines `upd ω ·` (with `upd ω (c ω) = ω`), and let the energy `E ω` and the one-replica observable
`h ω` be differentiable along these lines, with derivatives `E'`, `h'`. If `c` is integrable, the
energy `E ω` is bounded above for each `ω`, and `|E'| ≤ D`, `|h| ≤ H`, `|h'| ≤ H'`, then
`𝔼[c · replicaDiff F h] = 𝔼[replicaDiff F h' + replicaDiffWith (replicaDiff · E') F h]`. -/
theorem _root_.ProbabilityTheory.IsStdGaussianCoord.integral_mul_replicaDiff_tilted
    {Ω α R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ]
    {P : Measure Ω} [IsFiniteMeasure P] {c : Ω → ℝ} {upd : Ω → ℝ → Ω}
    (hP : IsStdGaussianCoord P c upd)
    (hc : Integrable c P) (hupd : ∀ ω, upd ω (c ω) = ω)
    {E E' : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hE' : Measurable fun p : Ω × α => E' p.1 p.2)
    (hEb : ∀ ω, ∃ B, ∀ a, E ω a ≤ B) {D : ℝ} (hE'b : ∀ ω a, |E' ω a| ≤ D)
    (hEd : ∀ ω a r, HasDerivAt (fun q => E (upd ω q) a) (E' (upd ω r) a) r)
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    {h h' : Ω → α → ℝ} (hh : Measurable fun p : Ω × α => h p.1 p.2)
    (hh' : Measurable fun p : Ω × α => h' p.1 p.2) {H H' : ℝ} (hhb : ∀ ω a, |h ω a| ≤ H)
    (hh'b : ∀ ω a, |h' ω a| ≤ H')
    (hhd : ∀ ω a r, HasDerivAt (fun q => h (upd ω q) a) (h' (upd ω r) a) r) :
    ∫ ω, c ω * replicaDiff (μ.tilted (E ω)) F (h ω) ∂P =
      ∫ ω, (replicaDiff (μ.tilted (E ω)) F (h' ω) +
        replicaDiffWith (fun G => replicaDiff (μ.tilted (E ω)) G (E' ω)) F (h ω)) ∂P := by
  have hν (ω : Ω) : IsProbabilityMeasure (μ.tilted (E ω)) := by
    obtain ⟨B, hB⟩ := hEb ω
    exact isProbabilityMeasure_tilted_of_ae_le hE.of_uncurry_left.aemeasurable (ae_of_all _ hB)
  have hGm : Measurable fun ω => replicaDiff (μ.tilted (E ω)) F (h ω) :=
    measurable_replicaDiff_tilted (E := E) hE hh hF
  have hGb (ω : Ω) : |replicaDiff (μ.tilted (E ω)) F (h ω)| ≤
      C * ((Fintype.card R : ℝ) * H + (Fintype.card R : ℝ) * H) :=
    abs_replicaDiff_le _ F hF hFb _ hh.of_uncurry_left (hhb ω)
  have hG'm : Measurable fun ω => replicaDiff (μ.tilted (E ω)) F (h' ω) +
      replicaDiffWith (fun G => replicaDiff (μ.tilted (E ω)) G (E' ω)) F (h ω) :=
    (measurable_replicaDiff_tilted (E := E) hE hh' hF).add
      (measurable_replicaDiffWith_replicaDiff_tilted hE hE' hh hF)
  have hG'b (ω : Ω) : |replicaDiff (μ.tilted (E ω)) F (h' ω) +
      replicaDiffWith (fun G => replicaDiff (μ.tilted (E ω)) G (E' ω)) F (h ω)| ≤
      C * ((Fintype.card R : ℝ) * H' + (Fintype.card R : ℝ) * H') +
        2 * (Fintype.card R : ℝ) * (C * H * (2 * ((Fintype.card R : ℝ) + 1) * D)) :=
    (abs_add_le _ _).trans (add_le_add
      (abs_replicaDiff_le _ F hF hFb _ hh'.of_uncurry_left (hh'b ω))
      (abs_replicaDiffWith_replicaDiff_le _ hF hFb hh.of_uncurry_left (hhb ω)
        hE'.of_uncurry_left (hE'b ω)))
  refine hP _ _ (hc.mul_bdd hGm.aestronglyMeasurable (ae_of_all _ hGb))
    (integrable_of_measurable_bound hG'm hG'b) fun ω => ?_
  obtain ⟨B, hB⟩ := hEb ω
  have hEB (r : ℝ) (hr : r ∈ Metric.ball (c ω) 1) (a : α) : E (upd ω r) a ≤ B + D := by
    have h1 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := D)
      (fun q _ => (hEd ω a q).hasDerivWithinAt) (fun q _ => hE'b (upd ω q) a)
      (Set.mem_univ (c ω)) (Set.mem_univ r)
    rw [hupd, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_left (Metric.mem_ball.1 hr).le ((abs_nonneg _).trans (hE'b ω a))
    rw [Real.dist_eq] at h2
    linarith [le_abs_self (E (upd ω r) a - E ω a), hB a]
  have hd := hasDerivAt_replicaDiff_tilted_moving_replicaDiff (μ := μ) (R := R)
    (E := fun r => E (upd ω r)) (E' := fun r => E' (upd ω r)) (t := c ω)
    (Metric.ball_mem_nhds _ one_pos) (fun r _ => hE.of_uncurry_left)
    hEB (integrable_const D)
    (fun r _ a => hE'b _ a) (fun a r _ => hEd ω a r) hF hFb
    (h := fun r => h (upd ω r)) (h' := fun r => h' (upd ω r))
    (fun r _ => hh.of_uncurry_left) (fun r _ a => hhb _ a)
    (fun r _ a => hh'b _ a) (fun a r _ => hhd ω a r)
  simpa only [hupd] using hd

end MeasureTheory

namespace ProbabilityTheory

section FieldVector

variable {Ω α R K : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [DecidableEq K]

/-- **Quenched Gaussian integration by parts for a field-vector energy.** Let the energy be
`e ω a + V (Y ω a)` and let `c` be a standard Gaussian coordinate of the disorder law `P` whose
lines leave `e` unchanged and move the field vector `Y ω a` in its coordinate `k` only, with slope
`b a`.
For a bounded one-replica coefficient `X`,
`𝔼[c · replicaDiff F (X ∂_kV(Y))] =
𝔼[replicaDiff F (X b ∂_k²V(Y)) + replicaDiffWith (replicaDiff · (b ∂_kV(Y))) F (X ∂_kV(Y))]`. -/
theorem IsStdGaussianCoord.integral_mul_replicaDiff_tilted_update {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {P : Measure Ω} [IsFiniteMeasure P] {c : Ω → ℝ}
    {upd : Ω → ℝ → Ω} (hP : IsStdGaussianCoord P c upd) (hc : Integrable c P)
    (hupd : ∀ ω, upd ω (c ω) = ω) {V : (K → ℝ) → ℝ} {V' V'' : (K → ℝ) → ℝ} {k : K}
    (hV : ∀ S r, HasDerivAt (fun r => V (update S k r)) (V' (update S k r)) r)
    (hV' : ∀ S r, HasDerivAt (fun r => V' (update S k r)) (V'' (update S k r)) r)
    (hVm : Measurable V) (hV'm : Measurable V') (hV''m : Measurable V'') {B D D₂ : ℝ}
    (hB : ∀ S, V S ≤ B) (hD : ∀ S, |V' S| ≤ D) (hD₂ : ∀ S, |V'' S| ≤ D₂)
    {e : Ω → α → ℝ} {Y : Ω → α → K → ℝ} (he : Measurable fun p : Ω × α => e p.1 p.2)
    (hY : Measurable fun p : Ω × α => Y p.1 p.2) (heb : ∀ ω, ∃ B', ∀ a, e ω a ≤ B')
    (he_upd : ∀ ω τ a, e (upd ω τ) a = e ω a) {b X : α → ℝ} (hb : Measurable b)
    (hX : Measurable X) {Bb BX : ℝ} (hbb : ∀ a, |b a| ≤ Bb) (hXb : ∀ a, |X a| ≤ BX)
    (hY_upd : ∀ ω a, ∃ A, ∀ τ, Y (upd ω τ) a = update (Y ω a) k (A + b a * τ))
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) :
    ∫ ω, c ω * replicaDiff (μ.tilted fun a => e ω a + V (Y ω a)) F
        (fun a => X a * V' (Y ω a)) ∂P =
      ∫ ω, (replicaDiff (μ.tilted fun a => e ω a + V (Y ω a)) F
          (fun a => X a * b a * V'' (Y ω a)) +
        replicaDiffWith (fun G => replicaDiff (μ.tilted fun a => e ω a + V (Y ω a)) G
          (fun a => b a * V' (Y ω a))) F (fun a => X a * V' (Y ω a))) ∂P := by
  have hline {W W' : (K → ℝ) → ℝ}
      (hW : ∀ S r, HasDerivAt (fun r => W (update S k r)) (W' (update S k r)) r) (ω : Ω) (a : α)
      (r : ℝ) : HasDerivAt (fun τ => W (Y (upd ω τ) a)) (b a * W' (Y (upd ω r) a)) r := by
    obtain ⟨A, hA⟩ := hY_upd ω a
    simp only [hA]
    exact hasDerivAt_comp_update_const_add_mul hW _ _ _ r
  refine hP.integral_mul_replicaDiff_tilted hc hupd (E := fun ω a => e ω a + V (Y ω a))
    (E' := fun ω a => b a * V' (Y ω a)) (he.add (hVm.comp hY))
    ((hb.comp measurable_snd).mul (hV'm.comp hY)) (fun ω => ?_) (D := Bb * D) (fun ω a => ?_)
    (fun ω a r => ?_) hF hFb (h := fun ω a => X a * V' (Y ω a))
    (h' := fun ω a => X a * b a * V'' (Y ω a)) ((hX.comp measurable_snd).mul (hV'm.comp hY))
    (((hX.comp measurable_snd).mul (hb.comp measurable_snd)).mul (hV''m.comp hY))
    (H := BX * D) (H' := BX * Bb * D₂) (fun ω a => ?_) (fun ω a => ?_) (fun ω a r => ?_)
  · obtain ⟨B', hB'⟩ := heb ω
    exact ⟨B' + B, fun a => add_le_add (hB' a) (hB _)⟩
  · exact abs_mul_le_mul_of_abs_le (hbb a) (hD _)
  · simp only [he_upd]
    exact (hline hV ω a r).const_add _
  · exact abs_mul_le_mul_of_abs_le (hXb a) (hD _)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hXb a) (hbb a) (abs_nonneg _) ((abs_nonneg _).trans (hXb a)))
      (hD₂ _) (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hXb a))
        ((abs_nonneg _).trans (hbb a)))
  · exact ((hline hV' ω a r).const_mul (X a)).congr_deriv (by ring)

/-- **Gaussian integration by parts in a coordinate of the base law, for a field-vector
energy.** Let `c` be a standard Gaussian coordinate of the base law `μ` whose lines leave `e`,
`b`, `X` and the observable `F` unchanged, and move `Y a` in its coordinate `k` only, with slope
`b a`. Then `replicaDiff ν F (c X ∂_kV(Y)) = replicaDiff ν F (X b (∂_k²V(Y) + ∂_kV(Y)²))` under
`ν = μ.tilted (e + V ∘ Y)`. -/
theorem IsStdGaussianCoord.replicaDiff_tilted_mul_update [DecidableEq R] {μ : Measure α}
    [IsFiniteMeasure μ] {c : α → ℝ} {upd : α → ℝ → α} (hμ : IsStdGaussianCoord μ c upd)
    (hc : Integrable c μ) (hupd : ∀ a, upd a (c a) = a) {V : (K → ℝ) → ℝ}
    {V' V'' : (K → ℝ) → ℝ} {k : K}
    (hV : ∀ S r, HasDerivAt (fun r => V (update S k r)) (V' (update S k r)) r)
    (hV' : ∀ S r, HasDerivAt (fun r => V' (update S k r)) (V'' (update S k r)) r)
    (hVm : Measurable V) (hV'm : Measurable V') (hV''m : Measurable V'') {B D D₂ : ℝ}
    (hB : ∀ S, V S ≤ B) (hD : ∀ S, |V' S| ≤ D) (hD₂ : ∀ S, |V'' S| ≤ D₂)
    {e : α → ℝ} {Y : α → K → ℝ} (he : Measurable e) (hY : Measurable Y) {B' : ℝ}
    (heb : ∀ a, e a ≤ B') (he_upd : ∀ a τ, e (upd a τ) = e a) {b X : α → ℝ}
    (hb : Measurable b) (hX : Measurable X) {Bb BX : ℝ} (hbb : ∀ a, |b a| ≤ Bb)
    (hXb : ∀ a, |X a| ≤ BX) (hX_upd : ∀ a τ, X (upd a τ) = X a)
    (hY_upd : ∀ a, ∃ A, ∀ τ, Y (upd a τ) = update (Y a) k (A + b a * τ))
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (hFupd : ∀ σ r τ, F (update σ r (upd (σ r) τ)) = F σ) :
    replicaDiff (μ.tilted fun a => e a + V (Y a)) F (fun a => c a * (X a * V' (Y a))) =
      replicaDiff (μ.tilted fun a => e a + V (Y a)) F
        (fun a => X a * b a * (V'' (Y a) + V' (Y a) * V' (Y a))) := by
  have hderiv {W W' : (K → ℝ) → ℝ}
      (hW : ∀ S r, HasDerivAt (fun r => W (update S k r)) (W' (update S k r)) r) (a : α) :
      HasDerivAt (fun τ => W (Y (upd a τ))) (b a * W' (Y a)) (c a) := by
    obtain ⟨A, hA⟩ := hY_upd a
    have h := hasDerivAt_comp_update_const_add_mul hW (Y a) A (b a) (c a)
    simp only [← hA, hupd] at h
    exact h
  have h := hμ.replicaDiff_tilted_mul_eq hc hupd (E := fun a => e a + V (Y a))
    (E' := fun a => b a * V' (Y a)) (he.add (hVm.comp hY)) (hb.mul (hV'm.comp hY))
    (B := B' + B) (D := Bb * D) (fun a => add_le_add (heb a) (hB _)) (fun a => ?_)
    (fun a => ?_) hF hFb hFupd (h := fun a => X a * V' (Y a))
    (h' := fun a => X a * (b a * V'' (Y a))) (hX.mul (hV'm.comp hY))
    (hX.mul (hb.mul (hV''m.comp hY))) (H := BX * D) (H' := BX * (Bb * D₂)) (fun a => ?_)
    (fun a => ?_) (fun a => ?_)
  · refine h.trans (congrArg _ (funext fun a => ?_))
    ring
  · exact abs_mul_le_mul_of_abs_le (hbb a) (hD _)
  · simp only [he_upd]
    exact (hderiv hV a).const_add _
  · exact abs_mul_le_mul_of_abs_le (hXb a) (hD _)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul (hXb a) (mul_le_mul (hbb a) (hD₂ _) (abs_nonneg _)
      ((abs_nonneg _).trans (hbb a))) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      ((abs_nonneg _).trans (hXb a))
  · simp only [hX_upd]
    exact (hderiv hV' a).const_mul _

end FieldVector

end ProbabilityTheory
