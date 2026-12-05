/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaDiffDerivative
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianCoord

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
* `MeasureTheory.integral_pi_tilted_prod_apply_snd_mul_eq`,
  `MeasureTheory.replicaDiff_tilted_prod_snd_mul_eq`: the companion identity for an auxiliary
  Gaussian coordinate `ξ_k` carried by each replica (base law `μ ⊗ 𝒩(0, 1)^K`): the normalizer does
  not move, and `ξ_k h` becomes `∂_k h + h ∂_k E`.
* `MeasureTheory.IsStdGaussianCoord.integral_mul_replicaDiff_tilted`: the identity above averaged
  over a structured disorder law in which `c` is a standard Gaussian coordinate
  (`ProbabilityTheory.IsStdGaussianCoord`), e.g. one entry of the Gaussian rows.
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
      (fun σ => by
        rw [abs_mul]
        exact mul_le_mul (hFb _) (hhb _) (abs_nonneg _)
          ((abs_nonneg _).trans (hFb fun j => σ (some j)))) e he heb
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at this
    linarith
  rw [replicaDiffWith]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, Nat.abs_cast]
  have h1 := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := (Finset.univ : Finset R)) fun i _ => hT (some i))
  have h2 := mul_le_mul_of_nonneg_left (hT none) (Nat.cast_nonneg (Fintype.card R))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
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
    {E E' : ℝ → α → ℝ} (hE : ∀ z, Measurable (E z)) (hE' : ∀ z, Measurable (E' z))
    {B D : ℝ} (hEb : ∀ z a, E z a ≤ B) (hE'b : ∀ z a, |E' z a| ≤ D)
    (hd : ∀ a z, HasDerivAt (fun q => E q a) (E' z a) z)
    {F : (R → α) → ℝ} (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    {h h' : ℝ → α → ℝ} (hh : ∀ z, Measurable (h z)) (hh' : ∀ z, Measurable (h' z))
    {H H' : ℝ} (hhb : ∀ z a, |h z a| ≤ H) (hh'b : ∀ z a, |h' z a| ≤ H')
    (hhd : ∀ a z, HasDerivAt (fun q => h q a) (h' z a) z) :
    ∫ z, z * replicaDiff (μ.tilted (E z)) F (h z) ∂gaussianReal 0 v =
      v * ∫ z, (replicaDiff (μ.tilted (E z)) F (h' z) +
        replicaDiffWith (fun G => replicaDiff (μ.tilted (E z)) G (E' z)) F (h z))
        ∂gaussianReal 0 v := by
  have hν (z : ℝ) : IsProbabilityMeasure (μ.tilted (E z)) :=
    isProbabilityMeasure_tilted_of_ae_le (hE z).aemeasurable (ae_of_all _ (hEb z))
  have hI (z : ℝ) : Integrable (E' z) (μ.tilted (E z)) :=
    integrable_of_measurable_bound (hE' z) (hE'b z)
  refine integral_id_mul_gaussianReal_eq_of_abs_deriv_le v (fun z =>
    hasDerivAt_replicaDiff_tilted_moving_replicaDiff (s := Set.univ) Filter.univ_mem
      (fun r _ => hE r) (hE' z) (fun r _ => hEb r) (integrable_const D)
      (fun r _ => hE'b r) (fun a r _ => hd a r) hF hFb (fun r _ => hh r) (hh' z)
      (fun r _ => hhb r) (fun r _ => hh'b r) (fun a r _ => hhd a r) (hI z))
    (C' := C * ((Fintype.card R : ℝ) * H' + (Fintype.card R : ℝ) * H') +
      2 * (Fintype.card R : ℝ) * (C * H * (2 * ((Fintype.card R : ℝ) + 1) * D))) (fun z => ?_)
  exact (abs_add_le _ _).trans (add_le_add (abs_replicaDiff_le _ F hF hFb _ (hh' z) (hh'b z))
    (abs_replicaDiffWith_replicaDiff_le _ hF hFb (hh z) (hhb z) (hE' z) (hE'b z)))

/-- **Stein in an auxiliary Gaussian coordinate of one replica of a Gibbs measure.** Let the base
law be `μ ⊗ 𝒩(0, 1)^K` with `μ` finite, and tilt it by an energy `E ≤ B` with bounded partial
derivative `E'` in the coordinate `ξ_k`. For bounded `Φ` with bounded partial derivative `Φ'` in
the coordinate `ξ_k` of the replica `i`,
`⟨ξ_k^i Φ⟩ = ⟨Φ' + Φ E'(σ_i)⟩` under the product of `|J|` copies of the Gibbs measure: the
normalizer does not depend on `ξ`, so the Gaussian integration by parts sees the observable and
the Boltzmann weight of the replica `i`. -/
theorem integral_pi_tilted_prod_apply_snd_mul_eq {J A K : Type*} [MeasurableSpace A]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K] (μ : Measure A) [IsFiniteMeasure μ]
    {E E' : A × (K → ℝ) → ℝ} (hE : Measurable E) (hE' : Measurable E') {B D : ℝ}
    (hEb : ∀ y, E y ≤ B) (hE'b : ∀ y, |E' y| ≤ D) (k : K)
    (hEd : ∀ s ξ, HasDerivAt (fun τ => E (s, update ξ k τ)) (E' (s, ξ)) (ξ k))
    (i : J) {Φ Φ' : (J → A × (K → ℝ)) → ℝ} (hΦm : Measurable Φ) (hΦ'm : Measurable Φ')
    {C C' : ℝ} (hΦb : ∀ σ, |Φ σ| ≤ C) (hΦ'b : ∀ σ, |Φ' σ| ≤ C')
    (hΦ : ∀ σ s ξ, HasDerivAt (fun τ => Φ (update σ i (s, update ξ k τ)))
      (Φ' (update σ i (s, ξ))) (ξ k)) :
    ∫ σ, (σ i).2 k * Φ σ ∂(Measure.pi fun _ : J =>
        (μ.prod (Measure.pi fun _ : K => gaussianReal 0 1)).tilted E) =
      ∫ σ, (Φ' σ + Φ σ * E' (σ i)) ∂(Measure.pi fun _ : J =>
        (μ.prod (Measure.pi fun _ : K => gaussianReal 0 1)).tilted E) := by
  set base := μ.prod (Measure.pi fun _ : K => gaussianReal 0 1) with hbase
  rw [integral_pi_tilted_eq_div, integral_pi_tilted_eq_div]
  congr 1
  set Eσ : (J → A × (K → ℝ)) → ℝ := fun σ => ∑ j, E (σ j) with hEσ
  have hsum (σ : J → A × (K → ℝ)) (y : A × (K → ℝ)) :
      Eσ (update σ i y) = E y + ∑ j ∈ univ.erase i, E (σ j) := by
    simp only [Eσ]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  have hΨ (σ : J → A × (K → ℝ)) (s : A) (ξ : K → ℝ) :
      HasDerivAt (fun τ => Φ (update σ i (s, update ξ k τ)) *
          Real.exp (Eσ (update σ i (s, update ξ k τ))))
        ((Φ' (update σ i (s, ξ)) + Φ (update σ i (s, ξ)) * E' (update σ i (s, ξ) i)) *
          Real.exp (Eσ (update σ i (s, ξ)))) (ξ k) := by
    simp only [hsum, update_self]
    have h := (hΦ σ s ξ).mul (((hEd s ξ).add_const (∑ j ∈ univ.erase i, E (σ j))).exp)
    simp only [update_eq_self] at h
    exact h.congr_deriv (by ring)
  have hEσb (σ : J → A × (K → ℝ)) : Eσ σ ≤ Fintype.card J * B := by
    calc Eσ σ ≤ ∑ _j : J, B := Finset.sum_le_sum fun j _ => hEb (σ j)
      _ = _ := by simp
  have hEσm : Measurable Eσ := Finset.measurable_sum _ fun j _ => hE.comp (measurable_pi_apply j)
  have hξ : Integrable (fun y : A × (K → ℝ) => y.2 k) base :=
    (integrable_comp_eval (μ := fun _ : K => gaussianReal 0 1) (i := k)
      (f := fun x : ℝ => x) (by simpa using integrable_pow_gaussianReal 0 1 1)).comp_snd _
  have h1 : Integrable (fun σ : J → A × (K → ℝ) => (σ i).2 k * (Φ σ * Real.exp (Eσ σ)))
      (Measure.pi fun _ : J => base) := by
    have := (integrable_comp_eval (μ := fun _ : J => base) (i := i) hξ).bdd_mul_of_abs_le
      (hΦm.mul hEσm.exp).aestronglyMeasurable
      (ae_of_all _ fun σ => abs_mul_exp_le (hΦb σ) (hEσb σ))
    exact this.congr (ae_of_all _ fun σ => by simp only [Pi.mul_apply]; ring)
  have h2 : Integrable (fun σ : J → A × (K → ℝ) => (Φ' σ + Φ σ * E' (σ i)) *
      Real.exp (Eσ σ)) (Measure.pi fun _ : J => base) := by
    refine integrable_of_measurable_bound
      ((hΦ'm.add (hΦm.mul (hE'.comp (measurable_pi_apply i)))).mul hEσm.exp)
      (M := (C' + C * D) * Real.exp (Fintype.card J * B)) (fun σ =>
        abs_mul_exp_le ((abs_add_le _ _).trans (add_le_add (hΦ'b σ) ?_)) (hEσb σ))
    rw [abs_mul]
    exact mul_le_mul (hΦb σ) (hE'b _) (abs_nonneg _) ((abs_nonneg _).trans (hΦb σ))
  have h := integral_apply_snd_mul_pi_prod_stdGaussian_eq μ i k hΨ h1 h2
  simp only [hEσ] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun σ => by ring)

/-- **Stein in an auxiliary Gaussian coordinate, replica-difference form.** For an observable
`F σ = f (σ_r.1)_r` that does not read the Gaussian coordinates, and a one-replica observable
`h` with bounded partial derivative `h'` in `ξ_k`,
`replicaDiff ν F (ξ_k h) = replicaDiff ν F (h' + h E')` under `ν = (μ ⊗ 𝒩(0, 1)^K).tilted E`. -/
theorem replicaDiff_tilted_prod_snd_mul_eq {R A K : Type*} [MeasurableSpace A]
    [Fintype R] [Fintype K] [DecidableEq K] (μ : Measure A) [IsFiniteMeasure μ]
    {E E' : A × (K → ℝ) → ℝ} (hE : Measurable E) (hE' : Measurable E') {B D : ℝ}
    (hEb : ∀ y, E y ≤ B) (hE'b : ∀ y, |E' y| ≤ D) (k : K)
    (hEd : ∀ s ξ, HasDerivAt (fun τ => E (s, update ξ k τ)) (E' (s, ξ)) (ξ k))
    {f : (R → A) → ℝ} (hf : Measurable f) {C : ℝ} (hfb : ∀ a, |f a| ≤ C)
    {h h' : A × (K → ℝ) → ℝ} (hh : Measurable h) (hh' : Measurable h') {H H' : ℝ}
    (hhb : ∀ y, |h y| ≤ H) (hh'b : ∀ y, |h' y| ≤ H')
    (hhd : ∀ s ξ, HasDerivAt (fun τ => h (s, update ξ k τ)) (h' (s, ξ)) (ξ k)) :
    replicaDiff ((μ.prod (Measure.pi fun _ : K => gaussianReal 0 1)).tilted E)
        (fun σ : R → A × (K → ℝ) => f fun r => (σ r).1) (fun y => y.2 k * h y) =
      replicaDiff ((μ.prod (Measure.pi fun _ : K => gaussianReal 0 1)).tilted E)
        (fun σ : R → A × (K → ℝ) => f fun r => (σ r).1) (fun y => h' y + h y * E' y) := by
  classical
  have hfo : Measurable fun σ : Option R → A × (K → ℝ) => f fun r => (σ (some r)).1 :=
    hf.comp (measurable_pi_iff.2 fun r => measurable_fst.comp (measurable_pi_apply (some r)))
  have key (i : Option R) :
      ∫ σ : Option R → A × (K → ℝ), (f fun r => (σ (some r)).1) * ((σ i).2 k * h (σ i))
        ∂(Measure.pi fun _ => (μ.prod (Measure.pi fun _ : K => gaussianReal 0 1)).tilted E) =
      ∫ σ : Option R → A × (K → ℝ), (f fun r => (σ (some r)).1) * (h' (σ i) + h (σ i) * E' (σ i))
        ∂(Measure.pi fun _ => (μ.prod (Measure.pi fun _ : K => gaussianReal 0 1)).tilted E) := by
    have hI := integral_pi_tilted_prod_apply_snd_mul_eq μ hE hE' hEb hE'b k hEd i
      (Φ := fun σ => (f fun r => (σ (some r)).1) * h (σ i))
      (Φ' := fun σ => (f fun r => (σ (some r)).1) * h' (σ i))
      (hfo.mul (hh.comp (measurable_pi_apply i))) (hfo.mul (hh'.comp (measurable_pi_apply i)))
      (C := C * H) (C' := C * H')
      (fun σ => by
        rw [abs_mul]
        exact mul_le_mul (hfb _) (hhb _) (abs_nonneg _)
          ((abs_nonneg _).trans (hfb fun r => (σ (some r)).1)))
      (fun σ => by
        rw [abs_mul]
        exact mul_le_mul (hfb _) (hh'b _) (abs_nonneg _)
          ((abs_nonneg _).trans (hfb fun r => (σ (some r)).1)))
      (fun σ s ξ => by
        have hspin : ∀ τ : ℝ, (fun r => ((update σ i (s, update ξ k τ)) (some r)).1) =
            fun r => ((update σ i (s, ξ)) (some r)).1 := fun τ => funext fun r => by
          by_cases hr : some r = i
          · subst hr; simp
          · simp [update_of_ne hr]
        simp only [hspin, update_self]
        exact (hhd s ξ).const_mul _)
    calc _ = ∫ σ : Option R → A × (K → ℝ), (σ i).2 k * ((f fun r => (σ (some r)).1) * h (σ i))
          ∂(Measure.pi fun _ => (μ.prod (Measure.pi fun _ : K => gaussianReal 0 1)).tilted E) :=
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
energy is bounded above on each line, and `|E'| ≤ D`, `|h| ≤ H`, `|h'| ≤ H'`, then
`𝔼[c · replicaDiff F h] = 𝔼[replicaDiff F h' + replicaDiffWith (replicaDiff · E') F h]`. -/
theorem IsStdGaussianCoord.integral_mul_replicaDiff_tilted {Ω α R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype R] {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]
    {P : Measure Ω} [IsFiniteMeasure P] {c : Ω → ℝ} {upd : Ω → ℝ → Ω}
    (hP : IsStdGaussianCoord P c upd)
    (hc : Integrable c P) (hupd : ∀ ω, upd ω (c ω) = ω)
    {E E' : Ω → α → ℝ} (hE : Measurable fun p : Ω × α => E p.1 p.2)
    (hE' : Measurable fun p : Ω × α => E' p.1 p.2)
    (hEb : ∀ ω, ∃ B, ∀ r a, E (upd ω r) a ≤ B) {D : ℝ} (hE'b : ∀ ω a, |E' ω a| ≤ D)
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
    refine isProbabilityMeasure_tilted_of_ae_le hE.of_uncurry_left.aemeasurable
      (ae_of_all _ fun a => ?_) (C := B)
    simpa only [hupd] using hB (c ω) a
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
  refine hP _ _ ((hc.bdd_mul_of_abs_le hGm.aestronglyMeasurable (ae_of_all _ hGb)).congr
    (ae_of_all _ fun ω => mul_comm _ _)) (integrable_of_measurable_bound hG'm hG'b) fun ω => ?_
  obtain ⟨B, hB⟩ := hEb ω
  have hI : Integrable (E' ω) (μ.tilted (E ω)) :=
    integrable_of_measurable_bound hE'.of_uncurry_left (hE'b ω)
  have hd := hasDerivAt_replicaDiff_tilted_moving_replicaDiff (μ := μ) (R := R)
    (E := fun r => E (upd ω r)) (E' := fun r => E' (upd ω r)) (t := c ω) (s := Set.univ)
    Filter.univ_mem (fun r _ => hE.of_uncurry_left)
    (hE'.of_uncurry_left) (fun r _ a => hB r a) (integrable_const D)
    (fun r _ a => hE'b _ a) (fun a r _ => hEd ω a r) hF hFb
    (h := fun r => h (upd ω r)) (h' := fun r => h' (upd ω r))
    (fun r _ => hh.of_uncurry_left) hh'.of_uncurry_left (fun r _ a => hhb _ a)
    (fun r _ a => hh'b _ a) (fun a r _ => hhd ω a r) (by simpa only [hupd] using hI)
  simpa only [hupd] using hd

end MeasureTheory
