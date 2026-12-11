/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SpinIndependenceProductForm

/-!
# Asymptotic independence of the spins (Theorem 6.7.8): the two averages

The two sides of (6.193), averaged over the choice of the sites, are `coupledAverage`
(`N^{-|S|} ∑_i E V (⟨U_j (σ_{i_s})_s⟩)`) and `decoupledAverage` (every slot has its own independent
disorder and system, `E V (⟨U_j⟩_𝐱)`). This file proves the linear structure of these averages in
`V` and in the observables `U`, their stability (continuity in `V`, a tail estimate in `U` from
Lemma 6.7.3) and the core estimate for a polynomial `V` of product observables
(`exists_abs_coupledAverage_sub_decoupledAverage_eval_le`, from `SpinIndependenceProductForm.lean`).
The approximation of continuous bounded observables and continuous `V` is in
`SpinIndependenceTheorem.lean`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function

universe u1 u2 u3 v

namespace SpinGlasses

variable {ι : Type u1} {T : Type v} [Fintype ι] [LinearOrder ι]

open scoped NNReal

/-- The Gibbs measure of the diluted model on the configurations `ι → ℝ` for the disorder
`ω = (r, t)`: the Gaussian reference measure `𝒩(0, w)` per site tilted by the energy
`∑_I ∑_{k < r_I} θ_{t_{I k}} (σ_I)`. -/
noncomputable def dilutedGibbs (p : ℕ) (θ : T → (Fin p → ℝ) → ℝ) (w : ℝ≥0)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) : Measure (ι → ℝ) :=
  (Measure.pi fun _ : ι => gaussianReal 0 w).tilted
    (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))

/-- **The law of the disorder of the diluted model** (Exercise 6.2.3): for each `p`-subset `I` of
the sites an independent pair of a `Po(lam)` number of terms and an i.i.d. sequence of term
parameters of law `ν`. -/
noncomputable def dilutedDisorder (ι : Type u1) [Fintype ι] (p : ℕ)
    [MeasurableSpace T] (ν : Measure T) (lam : ℝ≥0) :
    Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :=
  Measure.pi fun _ => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)

instance [MeasurableSpace T] (p : ℕ) (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0) :
    IsProbabilityMeasure (dilutedDisorder ι p ν lam) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : {I : Finset ι // I.card = p} =>
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)))

instance (p : ℕ) (θ : T → (Fin p → ℝ) → ℝ) (w : ℝ≥0)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    IsZeroOrProbabilityMeasure (dilutedGibbs p θ w ω) :=
  inferInstanceAs (IsZeroOrProbabilityMeasure ((Measure.pi fun _ : ι => gaussianReal 0 w).tilted
    (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))))

/-- **The quenched average of a function of Gibbs averages of observables of `|S|` sites, averaged
over the tuples of sites.** `U j` are observables of the spins of `S` slots, `V` a function of their
Gibbs averages, `P` the law of the disorder: `N^{-|S|} ∑_{i : S → ι} E V (⟨U j (σ_{i s})_s⟩_ω)_j`
(the left side of (6.193) averaged over the choice of the sites). -/
noncomputable def coupledAverage {J S : Type*} [Fintype S] [DecidableEq S] (p : ℕ)
    (θ : T → (Fin p → ℝ) → ℝ)
    (w : ℝ≥0) [MeasurableSpace T]
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) (U : J → (S → ℝ) → ℝ)
    (V : (J → ℝ) → ℝ) : ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S * ∑ i : S → ι,
    ∫ ω, V (fun j => ∫ τ : ι → ℝ, U j (fun s => τ (i s)) ∂dilutedGibbs p θ w ω) ∂P

/-- **The decoupled average (the right side of (6.193)).** Every slot `s` has its own independent
disorder `ω s` and its own system `τ s`, of which the site `i s` is read:
`N^{-|S|} ∑_{i : S → ι} E V (∫ U j (τ_s(i_s))_s d ⊗_s G_{ω_s})_j`, the average of
`V (⟨U_j⟩_𝐱)` with the random densities `X_s` of the sites `i_s` under independent disorders. -/
noncomputable def decoupledAverage {J S : Type*} [Fintype S] [DecidableEq S] (p : ℕ)
    (θ : T → (Fin p → ℝ) → ℝ) (w : ℝ≥0) [MeasurableSpace T]
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) (U : J → (S → ℝ) → ℝ)
    (V : (J → ℝ) → ℝ) : ℝ :=
  ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S * ∑ i : S → ι,
    ∫ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      V (fun j => ∫ τ : S → ι → ℝ, U j (fun s => τ s (i s))
        ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) ∂Measure.pi fun _ : S => P

/-- The energy of the diluted model is jointly measurable in the disorder and the configuration. -/
theorem measurable_dilutedEnergy_prod_disorder [MeasurableSpace T] {p : ℕ}
    {θ : T → (Fin p → ℝ) → ℝ} (hθm : Measurable (Function.uncurry θ)) :
    Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) × (ι → ℝ) =>
      dilutedEnergy p θ (fun I => (z.1 I).1) (fun I => (z.1 I).2) z.2 := by
  have hz : Measurable fun z : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) × (ι → ℝ) =>
      ((fun I => (z.1 I).1, (fun I => (z.1 I).2, z.2)) :
        ({I : Finset ι // I.card = p} → ℕ) ×
          (({I : Finset ι // I.card = p} → ℕ → T) × (ι → ℝ))) := by
    refine Measurable.prodMk ?_ (Measurable.prodMk ?_ measurable_snd)
    · exact measurable_pi_iff.2 fun I => measurable_fst.comp ((measurable_pi_apply I).comp
        measurable_fst)
    · exact measurable_pi_iff.2 fun I => measurable_snd.comp ((measurable_pi_apply I).comp
        measurable_fst)
  exact (measurable_dilutedEnergy_uncurry p hθm).comp hz

/-- **The Gibbs average of a measurable function of one system is a measurable function of the
disorder.** -/
theorem measurable_integral_dilutedGibbs [MeasurableSpace T] {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    {w : ℝ≥0} (hθm : Measurable (Function.uncurry θ)) {g : (ι → ℝ) → ℝ} (hg : Measurable g) :
    Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ τ, g τ ∂dilutedGibbs p θ w ω :=
  measurable_integral_tilted_dilutedEnergy p hθm hg _

/-- **The Gibbs average of a measurable function of `|S|` independent systems is a measurable
function of the `|S|` independent disorders.** -/
theorem measurable_integral_pi_dilutedGibbs {S : Type*} [Fintype S] [MeasurableSpace T] {p : ℕ}
    {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    {g : (S → ι → ℝ) → ℝ} (hg : Measurable g) :
    Measurable fun ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ τ, g τ ∂Measure.pi fun s => dilutedGibbs p θ w (ω s) := by
  have h : ∀ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      (Measure.pi fun s => dilutedGibbs p θ w (ω s)) =
        (Measure.pi fun _ : S => Measure.pi fun _ : ι => gaussianReal 0 w).tilted
          (fun τ : S → ι → ℝ => ∑ s, dilutedEnergy p θ (fun I => (ω s I).1)
            (fun I => (ω s I).2) (τ s)) := fun ω =>
    Measure.pi_tilted (fun _ : S => Measure.pi fun _ : ι => gaussianReal 0 w)
      (fun s => dilutedEnergy p θ (fun I => (ω s I).1) (fun I => (ω s I).2))
  have hE : Measurable (Function.uncurry fun (ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T))
      (τ : S → ι → ℝ) => ∑ s, dilutedEnergy p θ (fun I => (ω s I).1) (fun I => (ω s I).2)
        (τ s)) := by
    refine Finset.measurable_sum _ fun s _ => ?_
    have h1 : Measurable fun z : (S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) ×
        (S → ι → ℝ) => (z.1 s, z.2 s) :=
      ((measurable_pi_apply s).comp measurable_fst).prodMk ((measurable_pi_apply s).comp
        measurable_snd)
    exact (measurable_dilutedEnergy_prod_disorder hθm).comp h1
  have hm := measurable_integral_tilted_disorder (μ₀ := Measure.pi fun _ : S =>
    Measure.pi fun _ : ι => gaussianReal 0 w) hE hg
  have e : (fun ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ τ, g τ ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) = fun ω =>
      ∫ τ, g τ ∂(Measure.pi fun _ : S => Measure.pi fun _ : ι => gaussianReal 0 w).tilted
        (fun τ : S → ι → ℝ => ∑ s, dilutedEnergy p θ (fun I => (ω s I).1)
          (fun I => (ω s I).2) (τ s)) := funext fun ω => by rw [h ω]
  rw [e]
  exact hm

section ProductForm

variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S] [MeasurableSpace T]

/-- **The decoupled average factorizes for product observables and monomials.** For
`U j x = ∏_s f j s (x s)` and `V a = ∏_j a j ^ m j` the independence of the slots turns the
decoupled average into `∏_s (N⁻¹ ∑_i E ∏_j ⟨f j s (σ_i)⟩^{m j})` ((6.202)). -/
theorem decoupledAverage_prod_pow {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0}
    (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T))) [IsProbabilityMeasure P]
    (f : J → S → ℝ → ℝ) (m : J → ℕ) :
    decoupledAverage p θ w P (fun j (x : S → ℝ) => ∏ s, f j s (x s)) (fun a => ∏ j, a j ^ m j) =
      ∏ s, ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∫ ω, ∏ j, (∫ τ : ι → ℝ, f j s (τ i)
        ∂dilutedGibbs p θ w ω) ^ m j ∂P) := by
  have hi : ∀ (i : S → ι), ∫ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      ∏ j, (∫ τ : S → ι → ℝ, ∏ s, f j s (τ s (i s))
        ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) ^ m j ∂Measure.pi (fun _ : S => P) =
      ∏ s, ∫ ω, ∏ j, (∫ τ : ι → ℝ, f j s (τ (i s)) ∂dilutedGibbs p θ w ω) ^ m j ∂P := fun i => by
    have e1 : ∀ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T), ∏ j, (∫ τ : S → ι → ℝ,
        ∏ s, f j s (τ s (i s)) ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) ^ m j =
        ∏ s, ∏ j, (∫ τ : ι → ℝ, f j s (τ (i s)) ∂dilutedGibbs p θ w (ω s)) ^ m j := fun ω => by
      have : ∀ j, ∫ τ : S → ι → ℝ, ∏ s, f j s (τ s (i s))
          ∂Measure.pi (fun s => dilutedGibbs p θ w (ω s)) =
          ∏ s, ∫ τ : ι → ℝ, f j s (τ (i s)) ∂dilutedGibbs p θ w (ω s) := fun j =>
        integral_fintype_prod_eq_prod (fun s (τ : ι → ℝ) => f j s (τ (i s)))
      simp_rw [this, ← Finset.prod_pow]
      exact Finset.prod_comm
    refine (integral_congr_ae (ae_of_all _ e1)).trans ?_
    exact integral_fintype_prod_eq_prod (fun s (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) =>
      ∏ j, (∫ τ : ι → ℝ, f j s (τ (i s)) ∂dilutedGibbs p θ w ω) ^ m j)
  rw [decoupledAverage]
  simp_rw [hi]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_univ_sum,
    Fintype.piFinset_univ]

/-- **The core step of Theorem 6.7.8 in terms of the coupled and the decoupled average.** -/
theorem exists_abs_coupledAverage_sub_decoupledAverage_prod_pow_le {p : ℕ} (hp : 1 ≤ p)
    {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} (hw : w ≠ 0) (m : J → ℕ)
    {f : J → S → ℝ → ℝ} {D : ℝ} (hf : ∀ j s, ContDiff ℝ 2 (f j s)) (hb : ∀ j s x, |f j s x| ≤ D)
    (hd : ∀ j s x, |deriv (f j s) x| ≤ D) (hdd : ∀ j s x, |deriv (deriv (f j s)) x| ≤ D)
    {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι], 0 < Fintype.card ι →
      ∀ lam : ℝ≥0, (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀ →
      |coupledAverage p θ w (dilutedDisorder ι p ν lam) (fun j (x : S → ℝ) => ∏ s, f j s (x s))
          (fun a => ∏ j, a j ^ m j) -
        decoupledAverage p θ w (dilutedDisorder ι p ν lam) (fun j (x : S → ℝ) => ∏ s, f j s (x s))
          (fun a => ∏ j, a j ^ m j)| ≤ K / √(√(Fintype.card ι : ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_avg_prod_sub_prod_le hp hθm hθc hA hθ0 ν hM hw m hf hb
    hd hdd hγ₀
  refine ⟨K, hK0, fun ι _ _ hN lam hlam => ?_⟩
  rw [decoupledAverage_prod_pow (dilutedDisorder ι p ν lam) f m]
  exact hK ι hN lam hlam

omit [Fintype J] in
/-- **Linear change of observables for the coupled average.** If `Ũ j = ∑_k c j k U' k` with bounded
measurable `U' k`, the Gibbs average of `Ũ j` is the same linear combination of those of `U' k`. -/
theorem coupledAverage_sum_eq {K : Type*} [Fintype K] {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    {w : ℝ≥0} (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)))
    {U' : K → (S → ℝ) → ℝ} (hU'm : ∀ k, Measurable (U' k)) {B : ℝ}
    (hU'b : ∀ k x, |U' k x| ≤ B) (c : J → K → ℝ) (V : (J → ℝ) → ℝ) :
    coupledAverage p θ w P (fun j x => ∑ k, c j k * U' k x) V =
      coupledAverage p θ w P U' (fun y => V (fun j => ∑ k, c j k * y k)) := by
  have hint : ∀ (i : S → ι) (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (k : K),
      Integrable (fun τ : ι → ℝ => U' k (fun s => τ (i s))) (dilutedGibbs p θ w ω) :=
    fun i ω k => Integrable.of_bound ((hU'm k).comp (measurable_pi_iff.2 fun s =>
      measurable_pi_apply (i s))).aestronglyMeasurable B (ae_of_all _ fun τ => by
        rw [Real.norm_eq_abs]; exact hU'b k _)
  rw [coupledAverage, coupledAverage]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  congr 1
  funext j
  rw [integral_finsetSum _ fun k _ => (hint i ω k).const_mul _]
  simp [integral_const_mul]

omit [Fintype J] in
/-- **Linear change of observables for the decoupled average.** -/
theorem decoupledAverage_sum_eq {K : Type*} [Fintype K] {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    {w : ℝ≥0} (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)))
    {U' : K → (S → ℝ) → ℝ} (hU'm : ∀ k, Measurable (U' k)) {B : ℝ}
    (hU'b : ∀ k x, |U' k x| ≤ B) (c : J → K → ℝ) (V : (J → ℝ) → ℝ) :
    decoupledAverage p θ w P (fun j x => ∑ k, c j k * U' k x) V =
      decoupledAverage p θ w P U' (fun y => V (fun j => ∑ k, c j k * y k)) := by
  have hint : ∀ (i : S → ι) (ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (k : K),
      Integrable (fun τ : S → ι → ℝ => U' k (fun s => τ s (i s)))
        (Measure.pi fun s => dilutedGibbs p θ w (ω s)) :=
    fun i ω k => Integrable.of_bound ((hU'm k).comp (measurable_pi_iff.2 fun s =>
      (measurable_pi_apply (i s)).comp (measurable_pi_apply s))).aestronglyMeasurable B
      (ae_of_all _ fun τ => by rw [Real.norm_eq_abs]; exact hU'b k _)
  rw [decoupledAverage, decoupledAverage]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  congr 1
  funext j
  rw [integral_finsetSum _ fun k _ => (hint i ω k).const_mul _]
  simp [integral_const_mul]

/-- For non positive terms the Gibbs measure of the diluted model is a probability measure. -/
theorem isProbabilityMeasure_dilutedGibbs {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    {w : ℝ≥0} (hθm : Measurable (Function.uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) :
    IsProbabilityMeasure (dilutedGibbs p θ w ω) :=
  isProbabilityMeasure_tilted_of_ae_le (measurable_dilutedEnergy p
    (fun _ => hθm.comp measurable_prodMk_left) _ _).aemeasurable (C := 0)
    (ae_of_all _ fun _ => Finset.sum_nonpos fun _ _ => Finset.sum_nonpos fun _ _ => hθ0 _ _)

omit [DecidableEq S] in
/-- The decoupled quenched monomial of Gibbs averages is integrable in the independent
disorders. -/
theorem integrable_prod_pow_integral_pi {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    {w : ℝ≥0} (hθm : Measurable (Function.uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0) {K : Type*}
    [Fintype K] {F : K → (S → ι → ℝ) → ℝ} {B : ℝ} (hFm : ∀ k, Measurable (F k))
    (hFb : ∀ k τ, |F k τ| ≤ B) (d : K → ℕ)
    (P : Measure (S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T))) [IsFiniteMeasure P] :
    Integrable (fun ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∏ k, (∫ τ, F k τ ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) ^ d k) P := by
  have hprob : ∀ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      IsProbabilityMeasure (Measure.pi fun s => dilutedGibbs p θ w (ω s)) := fun ω => by
    have : ∀ s, IsProbabilityMeasure (dilutedGibbs p θ w (ω s)) := fun s =>
      isProbabilityMeasure_dilutedGibbs hθm hθ0 _
    infer_instance
  refine Integrable.of_bound (Finset.measurable_prod _ fun k _ =>
    (measurable_integral_pi_dilutedGibbs hθm (hFm k)).pow_const _).aestronglyMeasurable
    (∏ k, |B| ^ d k) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k _ => ?_
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun s => dilutedGibbs p θ w (ω s))
    (f := F k) (C := B) (ae_of_all _ fun τ => by rw [Real.norm_eq_abs]; exact hFb k τ)
  have h2 : ‖∫ τ, F k τ ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)‖ ≤ B := by simpa using h
  exact (Real.norm_eq_abs _ ▸ h2).trans (le_abs_self B)

/-- **A polynomial `V` is a linear combination of monomials for the coupled average.** -/
theorem coupledAverage_eval_mvPolynomial {K : Type*} [Fintype K] {p : ℕ}
    {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hθ0 : ∀ t s, θ t s ≤ 0) (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)))
    [IsFiniteMeasure P] {U' : K → (S → ℝ) → ℝ} (hU'm : ∀ k, Measurable (U' k)) {B : ℝ}
    (hU'b : ∀ k x, |U' k x| ≤ B) (Q : MvPolynomial K ℝ) :
    coupledAverage p θ w P U' (fun y => MvPolynomial.eval y Q) =
      ∑ d ∈ Q.support, Q.coeff d * coupledAverage p θ w P U'
        (fun y => ∏ k, y k ^ d k) := by
  have hint : ∀ (i : S → ι) (d : K →₀ ℕ), Integrable
      (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
        ∏ k, (∫ τ : ι → ℝ, U' k (fun s => τ (i s)) ∂dilutedGibbs p θ w ω) ^ d k) P :=
    fun i d => integrable_prod_pow_integral (w := w) d hθm hθ0 (B := B)
      (F := fun k τ => U' k (fun s => τ (i s)))
      (fun k => (hU'm k).comp (measurable_pi_iff.2 fun s => measurable_pi_apply (i s)))
      (fun k τ => hU'b k _) P
  have key : ∀ i : S → ι, ∫ ω, ∑ d ∈ Q.support, Q.coeff d * ∏ k,
      (∫ τ : ι → ℝ, U' k (fun s => τ (i s)) ∂dilutedGibbs p θ w ω) ^ d k ∂P =
      ∑ d ∈ Q.support, Q.coeff d * ∫ ω, ∏ k,
      (∫ τ : ι → ℝ, U' k (fun s => τ (i s)) ∂dilutedGibbs p θ w ω) ^ d k ∂P := fun i => by
    rw [integral_finsetSum _ fun d _ => (hint i d).const_mul _]
    simp [integral_const_mul]
  simp only [coupledAverage, MvPolynomial.eval_eq']
  simp_rw [key]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **A polynomial `V` is a linear combination of monomials for the decoupled average.** -/
theorem decoupledAverage_eval_mvPolynomial {K : Type*} [Fintype K] {p : ℕ}
    {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hθ0 : ∀ t s, θ t s ≤ 0) (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)))
    [IsFiniteMeasure P] {U' : K → (S → ℝ) → ℝ} (hU'm : ∀ k, Measurable (U' k)) {B : ℝ}
    (hU'b : ∀ k x, |U' k x| ≤ B) (Q : MvPolynomial K ℝ) :
    decoupledAverage p θ w P U' (fun y => MvPolynomial.eval y Q) =
      ∑ d ∈ Q.support, Q.coeff d * decoupledAverage p θ w P U'
        (fun y => ∏ k, y k ^ d k) := by
  have hint : ∀ (i : S → ι) (d : K →₀ ℕ), Integrable
      (fun ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
        ∏ k, (∫ τ : S → ι → ℝ, U' k (fun s => τ s (i s))
          ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) ^ d k) (Measure.pi fun _ : S => P) :=
    fun i d => integrable_prod_pow_integral_pi hθm hθ0 (B := B)
      (F := fun k τ => U' k (fun s => τ s (i s)))
      (fun k => (hU'm k).comp (measurable_pi_iff.2 fun s =>
        (measurable_pi_apply (i s)).comp (measurable_pi_apply s)))
      (fun k τ => hU'b k _) d _
  have key : ∀ i : S → ι, ∫ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      ∑ d ∈ Q.support, Q.coeff d * ∏ k, (∫ τ : S → ι → ℝ, U' k (fun s => τ s (i s))
        ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) ^ d k ∂Measure.pi (fun _ : S => P) =
      ∑ d ∈ Q.support, Q.coeff d * ∫ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      ∏ k, (∫ τ : S → ι → ℝ, U' k (fun s => τ s (i s))
        ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) ^ d k ∂Measure.pi (fun _ : S => P) :=
    fun i => by
    rw [integral_finsetSum _ fun d _ => (hint i d).const_mul _]
    simp [integral_const_mul]
  simp only [decoupledAverage, MvPolynomial.eval_eq']
  simp_rw [key]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun i _ => ?_
  ring

omit [Fintype J] in
/-- **The core step for a polynomial `V` of product observables.** -/
theorem exists_abs_coupledAverage_sub_decoupledAverage_eval_le [Finite J] {p : ℕ} (hp : 1 ≤ p)
    {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0} (hθm : Measurable (Function.uncurry θ))
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) {w : ℝ≥0} (hw : w ≠ 0)
    {f : J → S → ℝ → ℝ} {D : ℝ} (hf : ∀ j s, ContDiff ℝ 2 (f j s)) (hb : ∀ j s x, |f j s x| ≤ D)
    (hd : ∀ j s x, |deriv (f j s) x| ≤ D) (hdd : ∀ j s x, |deriv (deriv (f j s)) x| ≤ D)
    {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (Q : MvPolynomial J ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι], 0 < Fintype.card ι →
      ∀ lam : ℝ≥0, (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀ →
      |coupledAverage p θ w (dilutedDisorder ι p ν lam) (fun j (x : S → ℝ) => ∏ s, f j s (x s))
          (fun y => MvPolynomial.eval y Q) -
        decoupledAverage p θ w (dilutedDisorder ι p ν lam)
          (fun j (x : S → ℝ) => ∏ s, f j s (x s)) (fun y => MvPolynomial.eval y Q)| ≤
        K / √(√(Fintype.card ι : ℝ)) := by
  have := Fintype.ofFinite J
  have hK := fun d : J →₀ ℕ => exists_abs_coupledAverage_sub_decoupledAverage_prod_pow_le hp hθm
    hθc hA hθ0 ν hM hw (fun j => d j) hf hb hd hdd hγ₀
  choose K hK0 hK using hK
  have hfm : ∀ j s, Measurable (f j s) := fun j s => (hf j s).continuous.measurable
  have hUm : ∀ j, Measurable (fun x : S → ℝ => ∏ s, f j s (x s)) := fun j =>
    Finset.measurable_prod _ fun s _ => (hfm j s).comp (measurable_pi_apply s)
  have hUb : ∀ j (x : S → ℝ), |∏ s, f j s (x s)| ≤ D ^ Fintype.card S := fun j x =>
    abs_prod_le_pow_card_of_abs_le (f := f j) (fun s y => hb j s y) x
  refine ⟨∑ d ∈ Q.support, |Q.coeff d| * K d, Finset.sum_nonneg fun d _ =>
    mul_nonneg (abs_nonneg _) (hK0 d), fun ι _ _ hN lam hlam => ?_⟩
  rw [coupledAverage_eval_mvPolynomial hθm hθ0 _ hUm hUb,
    decoupledAverage_eval_mvPolynomial hθm hθ0 _ hUm hUb, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [← mul_sub, abs_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hK d ι hN lam hlam) (abs_nonneg _)

omit [Fintype J] in
/-- **The coupled average depends continuously on `V`.** If two continuous functions differ by at
most `δ` on the cube `[-C, C]^J` containing the Gibbs averages, the coupled averages differ by at
most `δ`. -/
theorem abs_coupledAverage_sub_le [Finite J] {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0}
    (hθm : Measurable (Function.uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    (hN : 0 < Fintype.card ι) (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)))
    [IsProbabilityMeasure P] {U : J → (S → ℝ) → ℝ} (hUm : ∀ j, Measurable (U j)) {C : ℝ}
    (hUb : ∀ j x, |U j x| ≤ C) {V V' : (J → ℝ) → ℝ} (hV : Continuous V) (hV' : Continuous V')
    {δ : ℝ} (h : ∀ a : J → ℝ, (∀ j, |a j| ≤ C) → |V a - V' a| ≤ δ) :
    |coupledAverage p θ w P U V - coupledAverage p θ w P U V'| ≤ δ := by
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hGp : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      IsProbabilityMeasure (dilutedGibbs p θ w ω) := fun ω =>
    isProbabilityMeasure_dilutedGibbs hθm hθ0 ω
  have hi : ∀ i : S → ι, |∫ ω, V (fun j => ∫ τ : ι → ℝ, U j (fun s => τ (i s))
        ∂dilutedGibbs p θ w ω) ∂P -
      ∫ ω, V' (fun j => ∫ τ : ι → ℝ, U j (fun s => τ (i s)) ∂dilutedGibbs p θ w ω) ∂P| ≤ δ :=
    fun i => by
    have hxm : Measurable fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
        fun j => ∫ τ : ι → ℝ, U j (fun s => τ (i s)) ∂dilutedGibbs p θ w ω :=
      measurable_pi_iff.2 fun j => measurable_integral_dilutedGibbs hθm
        ((hUm j).comp (measurable_pi_iff.2 fun s => measurable_pi_apply (i s)))
    have hxb : ∀ ω j, |∫ τ : ι → ℝ, U j (fun s => τ (i s)) ∂dilutedGibbs p θ w ω| ≤ C :=
      fun ω j => by
      have := hGp ω
      have := norm_integral_le_of_norm_le_const (μ := dilutedGibbs p θ w ω)
        (f := fun τ : ι → ℝ => U j (fun s => τ (i s))) (C := C)
        (ae_of_all _ fun τ => by rw [Real.norm_eq_abs]; exact hUb j _)
      simpa using this
    rw [← integral_sub (integrable_comp_of_continuous_of_abs_le hV hxm hxb)
      (integrable_comp_of_continuous_of_abs_le hV' hxm hxb)]
    have := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun ω => V (fun j => ∫ τ : ι → ℝ, U j (fun s => τ (i s)) ∂dilutedGibbs p θ w ω) -
        V' (fun j => ∫ τ : ι → ℝ, U j (fun s => τ (i s)) ∂dilutedGibbs p θ w ω)) (C := δ)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h _ (hxb ω))
    simpa using this
  rw [coupledAverage, coupledAverage, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity)]
  calc ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S * |∑ i : S → ι, (_ - _)|
      ≤ ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S * ∑ _i : S → ι, δ :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hi i)) (by positivity)
    _ = δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
        push_cast
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNr.ne', one_pow, one_mul]

omit [Fintype J] in
/-- **The decoupled average depends continuously on `V`.** -/
theorem abs_decoupledAverage_sub_le [Finite J] {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0}
    (hθm : Measurable (Function.uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    (hN : 0 < Fintype.card ι) (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)))
    [IsProbabilityMeasure P] {U : J → (S → ℝ) → ℝ} (hUm : ∀ j, Measurable (U j)) {C : ℝ}
    (hUb : ∀ j x, |U j x| ≤ C) {V V' : (J → ℝ) → ℝ} (hV : Continuous V) (hV' : Continuous V')
    {δ : ℝ} (h : ∀ a : J → ℝ, (∀ j, |a j| ≤ C) → |V a - V' a| ≤ δ) :
    |decoupledAverage p θ w P U V - decoupledAverage p θ w P U V'| ≤ δ := by
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hGp : ∀ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      IsProbabilityMeasure (Measure.pi fun s => dilutedGibbs p θ w (ω s)) := fun ω => by
    have : ∀ s, IsProbabilityMeasure (dilutedGibbs p θ w (ω s)) := fun s =>
      isProbabilityMeasure_dilutedGibbs hθm hθ0 _
    infer_instance
  have hi : ∀ i : S → ι, |∫ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
        V (fun j => ∫ τ : S → ι → ℝ, U j (fun s => τ s (i s))
          ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) ∂Measure.pi (fun _ : S => P) -
      ∫ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
        V' (fun j => ∫ τ : S → ι → ℝ, U j (fun s => τ s (i s))
          ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) ∂Measure.pi (fun _ : S => P)| ≤ δ :=
    fun i => by
    have hxm : Measurable fun ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
        fun j => ∫ τ : S → ι → ℝ, U j (fun s => τ s (i s))
          ∂Measure.pi fun s => dilutedGibbs p θ w (ω s) :=
      measurable_pi_iff.2 fun j => measurable_integral_pi_dilutedGibbs hθm
        ((hUm j).comp (measurable_pi_iff.2 fun s =>
          (measurable_pi_apply (i s)).comp (measurable_pi_apply s)))
    have hxb : ∀ (ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) j,
        |∫ τ : S → ι → ℝ, U j (fun s => τ s (i s))
        ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)| ≤ C := fun ω j => by
      have := hGp ω
      have := norm_integral_le_of_norm_le_const
        (μ := Measure.pi fun s => dilutedGibbs p θ w (ω s))
        (f := fun τ : S → ι → ℝ => U j (fun s => τ s (i s))) (C := C)
        (ae_of_all _ fun τ => by rw [Real.norm_eq_abs]; exact hUb j _)
      simpa using this
    rw [← integral_sub (integrable_comp_of_continuous_of_abs_le hV hxm hxb)
      (integrable_comp_of_continuous_of_abs_le hV' hxm hxb)]
    have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : S => P)
      (f := fun ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
        V (fun j => ∫ τ : S → ι → ℝ, U j (fun s => τ s (i s))
          ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) -
        V' (fun j => ∫ τ : S → ι → ℝ, U j (fun s => τ s (i s))
          ∂Measure.pi fun s => dilutedGibbs p θ w (ω s))) (C := δ)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h _ (hxb ω))
    simpa using this
  rw [decoupledAverage, decoupledAverage, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity)]
  calc ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S * |∑ i : S → ι, (_ - _)|
      ≤ ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S * ∑ _i : S → ι, δ :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hi i)) (by positivity)
    _ = δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
        push_cast
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNr.ne', one_pow, one_mul]

omit [MeasurableSpace T] in
/-- **Tail estimate (Lemma 6.7.3 for `a = 1`), with pointwise integrability.** The Gibbs average of
`exp |σ_i|` is finite for every disorder, and its disorder average is at most `Kt`, uniformly in
the number of sites and the site. -/
theorem exists_integral_integral_exp_abs_le {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} {A : ℝ≥0}
    {w : ℝ≥0} (hw : w ≠ 0) (γ₀ : ℝ) :
    ∃ Kt : ℝ, 0 ≤ Kt ∧ ∀ (ι : Type u1) [Fintype ι] [LinearOrder ι] [MeasurableSpace T],
      Measurable (Function.uncurry θ) →
      (∀ t (s s' : Fin p → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j)) →
      (∀ t s, θ t s ≤ 0) → ∀ (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0),
      (lam : ℝ) * ((Fintype.card ι - 1).choose (p - 1) : ℝ) ≤ γ₀ → ∀ i : ι,
      (∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
        Integrable (fun τ : ι → ℝ => exp |τ i|) (dilutedGibbs p θ w ω)) ∧
      Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
        ∫ τ : ι → ℝ, exp |τ i| ∂dilutedGibbs p θ w ω) (dilutedDisorder ι p ν lam) ∧
      ∫ ω, ∫ τ : ι → ℝ, exp |τ i| ∂dilutedGibbs p θ w ω ∂dilutedDisorder ι p ν lam ≤ Kt := by
  obtain ⟨K₃, hK₃⟩ := exists_integral_integral_exp_mul_abs_le.{u1, v} hw A γ₀ (a := 1) zero_le_one
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_integral_exp_mul_abs_tilted_le.{u1, v} hw A (a := 1) zero_le_one
  refine ⟨|K₃|, abs_nonneg _, fun ι _ _ _ hθm hA hθ0 ν _ lam hlam i => ?_⟩
  obtain ⟨hi, hle⟩ := hK₃ ι p hθm hA hθ0 ν lam hlam i
  refine ⟨fun ω => ?_, ?_, ?_⟩
  · have h := (hK₁ ι p hA hθ0 (fun I => (ω I).1) (fun I => (ω I).2) i).1
    simp only [one_mul] at h
    exact h
  · simp only [one_mul] at hi
    exact hi
  · simp only [one_mul] at hle
    exact hle.trans (le_abs_self _)

/-- **Stability of the coupled average under a tail perturbation of the observables.** -/
theorem abs_coupledAverage_sub_coupledAverage_le {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ} {w : ℝ≥0}
    (hθm : Measurable (Function.uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    (hN : 0 < Fintype.card ι) (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)))
    [IsProbabilityMeasure P] {U Ũ : J → (S → ℝ) → ℝ} (hUm : ∀ j, Measurable (U j))
    (hŨm : ∀ j, Measurable (Ũ j)) {C : ℝ} (hC : 0 ≤ C) (hUb : ∀ j x, |U j x| ≤ C)
    (hŨb : ∀ j x, |Ũ j x| ≤ C) {V : (J → ℝ) → ℝ} (hVm : Measurable V) {L : ℝ} (hL : 0 ≤ L)
    (hV : ∀ a b : J → ℝ, (∀ j, |a j| ≤ C) → (∀ j, |b j| ≤ C) →
      |V a - V b| ≤ L * ∑ j, |a j - b j|)
    (hT1 : ∀ (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (i : ι),
      Integrable (fun τ : ι → ℝ => exp |τ i|) (dilutedGibbs p θ w ω))
    (hT2 : ∀ i : ι, Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ τ : ι → ℝ, exp |τ i| ∂dilutedGibbs p θ w ω) P) {Kt : ℝ}
    (hT3 : ∀ i : ι, ∫ ω, ∫ τ : ι → ℝ, exp |τ i| ∂dilutedGibbs p θ w ω ∂P ≤ Kt)
    {δ m : ℝ} (hm : 0 ≤ m) (hpt : ∀ j x, |U j x - Ũ j x| ≤ δ + m * ∑ s, exp |x s|) :
    |coupledAverage p θ w P U V - coupledAverage p θ w P Ũ V| ≤
      L * (Fintype.card J * (δ + m * (Fintype.card S * Kt))) := by
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hGp : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      IsProbabilityMeasure (dilutedGibbs p θ w ω) := fun ω =>
    isProbabilityMeasure_dilutedGibbs hθm hθ0 ω
  have hi : ∀ i : S → ι, |∫ ω, V (fun j => ∫ τ : ι → ℝ, U j (fun s => τ (i s))
        ∂dilutedGibbs p θ w ω) ∂P -
      ∫ ω, V (fun j => ∫ τ : ι → ℝ, Ũ j (fun s => τ (i s)) ∂dilutedGibbs p θ w ω) ∂P| ≤
      L * (Fintype.card J * (δ + m * (Fintype.card S * Kt))) := fun i => by
    have hEi : ∀ ω, Integrable (fun τ : ι → ℝ => ∑ s, exp |τ (i s)|) (dilutedGibbs p θ w ω) :=
      fun ω => integrable_finsetSum _ fun s _ => hT1 ω (i s)
    have hEi2 : Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
        ∫ τ : ι → ℝ, ∑ s, exp |τ (i s)| ∂dilutedGibbs p θ w ω) P := by
      have : (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
          ∫ τ : ι → ℝ, ∑ s, exp |τ (i s)| ∂dilutedGibbs p θ w ω) = fun ω =>
          ∑ s, ∫ τ : ι → ℝ, exp |τ (i s)| ∂dilutedGibbs p θ w ω := funext fun ω =>
        integral_finsetSum _ fun s _ => hT1 ω (i s)
      rw [this]
      exact integrable_finsetSum _ fun s _ => hT2 (i s)
    have hKt : ∫ ω, ∫ τ : ι → ℝ, ∑ s, exp |τ (i s)| ∂dilutedGibbs p θ w ω ∂P ≤
        Fintype.card S * Kt := by
      have : (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
          ∫ τ : ι → ℝ, ∑ s, exp |τ (i s)| ∂dilutedGibbs p θ w ω) = fun ω =>
          ∑ s, ∫ τ : ι → ℝ, exp |τ (i s)| ∂dilutedGibbs p θ w ω := funext fun ω =>
        integral_finsetSum _ fun s _ => hT1 ω (i s)
      rw [this, integral_finsetSum _ fun s _ => hT2 (i s)]
      calc ∑ s, ∫ ω, ∫ τ : ι → ℝ, exp |τ (i s)| ∂dilutedGibbs p θ w ω ∂P ≤ ∑ _s : S, Kt :=
            Finset.sum_le_sum fun s _ => hT3 (i s)
        _ = _ := by simp
    have hmeas : ∀ j, Measurable fun τ : ι → ℝ => U j (fun s => τ (i s)) := fun j =>
      (hUm j).comp (measurable_pi_iff.2 fun s => measurable_pi_apply (i s))
    have hmeas' : ∀ j, Measurable fun τ : ι → ℝ => Ũ j (fun s => τ (i s)) := fun j =>
      (hŨm j).comp (measurable_pi_iff.2 fun s => measurable_pi_apply (i s))
    exact abs_integral_apply_integral_sub_le_of_tail (P := P) (G := dilutedGibbs p θ w)
      (fun g hg => measurable_integral_dilutedGibbs hθm hg) hmeas hmeas' hC
      (fun j τ => hUb j _) (fun j τ => hŨb j _) hVm hL hV hEi hEi2 hKt hm
      (fun j τ => hpt j _)
  rw [coupledAverage, coupledAverage, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity)]
  calc ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S * |∑ i : S → ι, (_ - _)|
      ≤ ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S *
        ∑ _i : S → ι, L * (Fintype.card J * (δ + m * (Fintype.card S * Kt))) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hi i)) (by positivity)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
        push_cast
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNr.ne', one_pow, one_mul]

/-- **Stability of the decoupled average under a tail perturbation of the observables.** -/
theorem abs_decoupledAverage_sub_decoupledAverage_le {p : ℕ} {θ : T → (Fin p → ℝ) → ℝ}
    {w : ℝ≥0} (hθm : Measurable (Function.uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0)
    (hN : 0 < Fintype.card ι) (P : Measure ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)))
    [IsProbabilityMeasure P] {U Ũ : J → (S → ℝ) → ℝ} (hUm : ∀ j, Measurable (U j))
    (hŨm : ∀ j, Measurable (Ũ j)) {C : ℝ} (hC : 0 ≤ C) (hUb : ∀ j x, |U j x| ≤ C)
    (hŨb : ∀ j x, |Ũ j x| ≤ C) {V : (J → ℝ) → ℝ} (hVm : Measurable V) {L : ℝ} (hL : 0 ≤ L)
    (hV : ∀ a b : J → ℝ, (∀ j, |a j| ≤ C) → (∀ j, |b j| ≤ C) →
      |V a - V b| ≤ L * ∑ j, |a j - b j|)
    (hT1 : ∀ (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (i : ι),
      Integrable (fun τ : ι → ℝ => exp |τ i|) (dilutedGibbs p θ w ω))
    (hT2 : ∀ i : ι, Integrable (fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
      ∫ τ : ι → ℝ, exp |τ i| ∂dilutedGibbs p θ w ω) P) {Kt : ℝ}
    (hT3 : ∀ i : ι, ∫ ω, ∫ τ : ι → ℝ, exp |τ i| ∂dilutedGibbs p θ w ω ∂P ≤ Kt)
    {δ m : ℝ} (hm : 0 ≤ m) (hpt : ∀ j x, |U j x - Ũ j x| ≤ δ + m * ∑ s, exp |x s|) :
    |decoupledAverage p θ w P U V - decoupledAverage p θ w P Ũ V| ≤
      L * (Fintype.card J * (δ + m * (Fintype.card S * Kt))) := by
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hGs : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      IsProbabilityMeasure (dilutedGibbs p θ w ω) := fun ω =>
    isProbabilityMeasure_dilutedGibbs hθm hθ0 ω
  have hGp : ∀ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      IsProbabilityMeasure (Measure.pi fun s => dilutedGibbs p θ w (ω s)) := fun ω => by
    have := fun s => hGs (ω s)
    infer_instance
  have hi : ∀ i : S → ι, |∫ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
        V (fun j => ∫ τ : S → ι → ℝ, U j (fun s => τ s (i s))
          ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) ∂Measure.pi (fun _ : S => P) -
      ∫ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
        V (fun j => ∫ τ : S → ι → ℝ, Ũ j (fun s => τ s (i s))
          ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)) ∂Measure.pi (fun _ : S => P)| ≤
      L * (Fintype.card J * (δ + m * (Fintype.card S * Kt))) := fun i => by
    have hEi : ∀ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
        Integrable (fun τ : S → ι → ℝ => ∑ s, exp |τ s (i s)|)
          (Measure.pi fun s => dilutedGibbs p θ w (ω s)) := fun ω => by
      have := fun s => hGs (ω s)
      exact integrable_finsetSum _ fun s _ =>
        integrable_comp_eval (μ := fun s => dilutedGibbs p θ w (ω s)) (i := s)
          (f := fun τ : ι → ℝ => exp |τ (i s)|) (hT1 (ω s) (i s))
    have hterm : ∀ (ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (s : S),
        Integrable (fun τ : S → ι → ℝ => exp |τ s (i s)|)
          (Measure.pi fun s => dilutedGibbs p θ w (ω s)) := fun ω s => by
      have := fun s => hGs (ω s)
      exact integrable_comp_eval (μ := fun s => dilutedGibbs p θ w (ω s)) (i := s)
        (f := fun τ : ι → ℝ => exp |τ (i s)|) (hT1 (ω s) (i s))
    have hE : ∀ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
        ∫ τ : S → ι → ℝ, ∑ s, exp |τ s (i s)| ∂Measure.pi (fun s => dilutedGibbs p θ w (ω s)) =
        ∑ s, ∫ τ : ι → ℝ, exp |τ (i s)| ∂dilutedGibbs p θ w (ω s) := fun ω => by
      have := fun s => hGs (ω s)
      rw [integral_finsetSum _ fun s _ => hterm ω s]
      refine Finset.sum_congr rfl fun s _ => ?_
      exact integral_comp_eval (μ := fun s => dilutedGibbs p θ w (ω s)) (i := s)
        (f := fun τ : ι → ℝ => exp |τ (i s)|) (hT1 (ω s) (i s)).aestronglyMeasurable
    have hΦ : ∀ s : S, Integrable (fun ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
        ∫ τ : ι → ℝ, exp |τ (i s)| ∂dilutedGibbs p θ w (ω s)) (Measure.pi fun _ : S => P) :=
      fun s => integrable_comp_eval (μ := fun _ : S => P) (i := s)
        (f := fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
          ∫ τ : ι → ℝ, exp |τ (i s)| ∂dilutedGibbs p θ w ω) (hT2 (i s))
    have hEi2 : Integrable (fun ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
        ∫ τ : S → ι → ℝ, ∑ s, exp |τ s (i s)|
          ∂Measure.pi (fun s => dilutedGibbs p θ w (ω s))) (Measure.pi fun _ : S => P) := by
      simp_rw [hE]
      exact integrable_finsetSum _ fun s _ => hΦ s
    have hKt : ∫ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
        ∫ τ : S → ι → ℝ, ∑ s, exp |τ s (i s)|
          ∂Measure.pi (fun s => dilutedGibbs p θ w (ω s)) ∂Measure.pi (fun _ : S => P) ≤
        Fintype.card S * Kt := by
      simp_rw [hE]
      rw [integral_finsetSum _ fun s _ => hΦ s]
      calc ∑ s, ∫ ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
            ∫ τ : ι → ℝ, exp |τ (i s)| ∂dilutedGibbs p θ w (ω s) ∂Measure.pi (fun _ : S => P)
          ≤ ∑ _s : S, Kt := Finset.sum_le_sum fun s _ => by
            rw [integral_comp_eval (μ := fun _ : S => P) (i := s)
              (f := fun ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T) =>
                ∫ τ : ι → ℝ, exp |τ (i s)| ∂dilutedGibbs p θ w ω) (hT2 (i s)).aestronglyMeasurable]
            exact hT3 (i s)
        _ = _ := by simp
    have hmeas : ∀ j, Measurable fun τ : S → ι → ℝ => U j (fun s => τ s (i s)) := fun j =>
      (hUm j).comp (measurable_pi_iff.2 fun s => (measurable_pi_apply (i s)).comp
        (measurable_pi_apply s))
    have hmeas' : ∀ j, Measurable fun τ : S → ι → ℝ => Ũ j (fun s => τ s (i s)) := fun j =>
      (hŨm j).comp (measurable_pi_iff.2 fun s => (measurable_pi_apply (i s)).comp
        (measurable_pi_apply s))
    exact abs_integral_apply_integral_sub_le_of_tail (P := Measure.pi fun _ : S => P)
      (G := fun ω => Measure.pi fun s => dilutedGibbs p θ w (ω s))
      (fun g hg => measurable_integral_pi_dilutedGibbs hθm hg) hmeas hmeas' hC
      (fun j τ => hUb j _) (fun j τ => hŨb j _) hVm hL hV hEi hEi2 hKt hm
      (fun j τ => hpt j _)
  rw [decoupledAverage, decoupledAverage, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity)]
  calc ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S * |∑ i : S → ι, (_ - _)|
      ≤ ((Fintype.card ι : ℝ)⁻¹) ^ Fintype.card S *
        ∑ _i : S → ι, L * (Fintype.card J * (δ + m * (Fintype.card S * Kt))) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => hi i)) (by positivity)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
        push_cast
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNr.ne', one_pow, one_mul]

end ProductForm

end SpinGlasses
