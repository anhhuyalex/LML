/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityCloud
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsSiteDensity
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.MixtureConvergence
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.ActiveBlockMarks

/-!
# Theorem 6.7.8 averaged over the cloud of the cavity spin

In Talagrand's proof of Lemmas 6.7.11 and 6.7.12 (claim (6.215)), Theorem 6.7.8 is applied
"given `r'` and the functions `θ_j`": conditionally on the number `r'` of terms through the cavity
spin and on their marks, the observables are the cloud weights
`U(y) = Av φ(y_b, ε) exp ∑_{j < r'} θ_j(y_{j,1}, …, y_{j,p-1}, ε)` of the `1 + (p - 1) r'` spins
`y`. Theorem 6.7.8 gives no rate that is uniform in the observables, so the average over the
Poisson number `r'` and the marks is handled by dominated convergence
(`tendsto_integral_poissonMeasure_integral_of_tendsto`): for fixed `r'` and marks, Theorem 6.7.8
applies; everything is bounded; the Poisson tails are uniform because the means are bounded.

## Main declarations

* `SpinGlasses.abs_decoupledAt_le`: the bound for the decoupled quantity.
* `SpinGlasses.MarkLawSymmetric.abs_integral_cavity_sub_integral_coupledAt_cloud_le`: (6.214),
  the cavity side is a Poisson mixture of quenched quantities up to the rare event.
* `SpinGlasses.MarkLawSymmetric.tendsto_integral_coupledAt_cloud_sub_decoupledAt`: (6.215).
* `SpinGlasses.MarkLawSymmetric.tendsto_integral_cavity_sub_integral_decoupledAt_cloud`: (6.216)
  for fixed observables, the combination.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (6.215), (6.219).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real Function Filter Topology
open scoped NNReal ENNReal

universe u1

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T]

/-- A bound for `V` on the cube bounds the decoupled quantity. -/
theorem abs_decoupledAt_le {ι J S : Type*} [Fintype ι] [LinearOrder ι] [Fintype S] {p : ℕ}
    {θ : T → (Fin p → ℝ) → ℝ} {ν : Measure T} [IsProbabilityMeasure ν]
    (hθm : Measurable (uncurry θ)) (hθ0 : ∀ t s, θ t s ≤ 0) (lam w : ℝ≥0)
    {U : J → (S → ℝ) → ℝ} {C : ℝ} (hUb : ∀ j x, |U j x| ≤ C) {V : (J → ℝ) → ℝ} {M : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hV : ∀ y : J → ℝ, (∀ j, |y j| ≤ C) → |V y| ≤ M) (i : S → ι) :
    |decoupledAt p θ w (dilutedDisorder ι p ν lam) U V i| ≤ M := by
  have := norm_integral_le_of_forall_norm_le
    (ρ := Measure.pi fun _ : S => dilutedDisorder ι p ν lam) hM
    (Y := fun ω : S → {I : Finset ι // I.card = p} → ℕ × (ℕ → T) => V (fun j =>
      ∫ τ : S → ι → ℝ, U j (fun s => τ s (i s)) ∂Measure.pi fun s => dilutedGibbs p θ w (ω s)))
    fun ω => by
    rw [Real.norm_eq_abs]
    refine hV _ fun j => ?_
    have : ∀ s, IsProbabilityMeasure (dilutedGibbs p θ w (ω s)) := fun s =>
      isProbabilityMeasure_dilutedGibbs hθm hθ0 _
    have := norm_integral_le_of_forall_norm_le
      (ρ := Measure.pi fun s => dilutedGibbs p θ w (ω s)) hC
      (Y := fun τ : S → ι → ℝ => U j (fun s => τ s (i s))) fun τ => by
      rw [Real.norm_eq_abs]; exact hUb j _
    simpa only [Real.norm_eq_abs] using this
  simpa only [Real.norm_eq_abs, decoupledAt] using this

/-- The glued disorder depends measurably on its two parts. -/
theorem measurable_glueDisorder {ι B : Type*} [LinearOrder ι] [MeasurableSpace B] (p : ℕ)
    (A : Finset ι) :
    Measurable fun z : ({I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A} → B) ×
        ({J : Finset {j // j ∉ A} // J.card = p} → B) => glueDisorder p A z.2 z.1 := by
  refine measurable_pi_iff.2 fun I => ?_
  by_cases hI : Disjoint I.1 A
  · simp only [glueDisorder, hI, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_snd
  · simp only [glueDisorder, hI, ↓reduceDIte]
    exact (measurable_pi_apply _).comp measurable_fst

/-- **The cavity averages depend measurably on the disorder.** For a bounded measurable `φ`,
the cavity average `⟨Av φ(σ_b, σ_a) ℰ⟩` over the clauses through the site `a` is a measurable
function of the disorder `z` (its part on the clauses through `a`, and the smaller system). -/
theorem measurable_integral_mul_exp_cavityLaw_glue {ι : Type*} [Fintype ι] [LinearOrder ι]
    {q : ℕ} {θ : T → (Fin (q + 1) → ℝ) → ℝ} (hθm : Measurable (uncurry θ))
    (hθ0 : ∀ t s, θ t s ≤ 0) (w : ℝ≥0) (a b : ι) {φ : ℝ → ℝ → ℝ} (hφ : Measurable (uncurry φ))
    {C : ℝ} (hC : ∀ x y, |φ x y| ≤ C) :
    Measurable fun z : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 {a}} →
        ℕ × (ℕ → T)) × ({J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} →
        ℕ × (ℕ → T)) =>
      ∫ σ, φ (σ b) (σ a) * exp (dilutedEnergy (q + 1) θ
        (fun I => if Disjoint I.1 {a} then 0 else (glueDisorder (q + 1) {a} z.2 z.1 I).1)
        (fun I => (glueDisorder (q + 1) {a} z.2 z.1 I).2) σ)
      ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a} (fun J => (z.2 J).1) (fun J => (z.2 J).2) := by
  have hglue := measurable_glueDisorder (B := ℕ × (ℕ → T)) (q + 1) ({a} : Finset ι)
  set Λ := ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 {a}} → ℕ × (ℕ → T)) ×
    ({J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} → ℕ × (ℕ → T))
  have hω : Measurable fun x : Λ × (ι → ℝ) =>
      fun I : {I : Finset ι // I.card = q + 1} =>
        ((if Disjoint I.1 {a} then 0 else (glueDisorder (q + 1) {a} x.1.2 x.1.1 I).1),
          (glueDisorder (q + 1) {a} x.1.2 x.1.1 I).2) := by
    refine measurable_pi_iff.2 fun I => ?_
    by_cases hI : Disjoint I.1 {a}
    · simp only [hI, ↓reduceIte]
      exact measurable_const.prodMk
        (measurable_snd.comp ((measurable_pi_apply I).comp (hglue.comp measurable_fst)))
    · simp only [hI, ↓reduceIte]
      exact ((measurable_pi_apply I).comp (hglue.comp measurable_fst))
  have hEm := measurable_dilutedEnergy_comp (q + 1) hθm hω measurable_snd
  refine measurable_integral_cavityLaw hθm hθ0 (gaussianReal 0 w) {a} measurable_snd
    (C := C) ?_ fun z σ => ?_
  · exact (show Measurable fun x : Λ × (ι → ℝ) => φ (x.2 b) (x.2 a) from hφ.comp
      (f := fun x : Λ × (ι → ℝ) => (x.2 b, x.2 a))
      (((measurable_pi_apply b).comp measurable_snd).prodMk
        ((measurable_pi_apply a).comp measurable_snd))).mul (measurable_exp.comp hEm)
  · rw [abs_mul, abs_of_pos (exp_pos _)]
    calc |φ (σ b) (σ a)| * exp _ ≤ |φ (σ b) (σ a)| * 1 :=
          mul_le_mul_of_nonneg_left (exp_le_one_iff.2 (dilutedEnergy_nonpos hθ0 _ _ _))
            (abs_nonneg _)
      _ ≤ C := (mul_one _).le.trans (hC _ _)

/-- **The cavity side as a Poisson mixture of quenched quantities, (6.214).** Let `a` be the
largest site, `b ≠ a`, and split the disorder into the clauses through `a` (law `P₁`) and the
others (the disorder of the system of the sites other than `a`). For bounded measurable `φ_j` and
a measurable `V` bounded by `M` on the cube of side `C`, the mean of
`V(⟨Av φ_j(σ_b, ε) ℰ⟩)_j` (cavity averages, `ε = σ_a`) differs from the mean over
`r ~ Po(|C_a| lam)` (`C_a` the clauses through `a`) and i.i.d. marks `u ~ ν^r` of the quenched
quantity of the cloud weights `U_j(y) = ∫ φ_j(y_∅, ε) exp ∑_{k < r} θ_{u_k}(y_{k,·}, ε)` at
distinct sites `c r`, by at most `2 M` times the probability that some clause through `a` carries
two terms, or two clauses carrying terms share a site other than `a`, or `b` lies in a clause
carrying a term. -/
theorem MarkLawSymmetric.abs_integral_cavity_sub_integral_coupledAt_cloud_le {ι : Type*}
    [Fintype ι] [LinearOrder ι] {q : ℕ} {θ : T → (Fin (q + 1) → ℝ) → ℝ} {ν : Measure T}
    [IsProbabilityMeasure ν] (hsym : MarkLawSymmetric (q + 1) θ ν) (hθm : Measurable (uncurry θ))
    (hθ0 : ∀ t s, θ t s ≤ 0) (lam w : ℝ≥0) {a b : ι} (ha : ∀ j, j ≤ a)
    (hb : b ∉ ({a} : Finset ι)) {J : Type*} {φ : J → ℝ → ℝ → ℝ}
    (hφ : ∀ j, Measurable (uncurry (φ j))) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ j x y, |φ j x y| ≤ C)
    {V : (J → ℝ) → ℝ} (hV : Measurable V) {M : ℝ} (hM : 0 ≤ M)
    (hVb : ∀ y : J → ℝ, (∀ j, |y j| ≤ C) → |V y| ≤ M)
    (c : ∀ r, Option (Fin r × Fin q) → {j // j ∉ ({a} : Finset ι)})
    (hc : ∀ r, Nonempty (Option (Fin r × Fin q) ↪ {j // j ∉ ({a} : Finset ι)}) →
      Injective (c r)) :
    |∫ z : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 {a}} → ℕ × (ℕ → T)) ×
          ({J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} → ℕ × (ℕ → T)),
        V (fun j => ∫ σ, φ j (σ b) (σ a) * exp (dilutedEnergy (q + 1) θ
            (fun I => if Disjoint I.1 {a} then 0 else (glueDisorder (q + 1) {a} z.2 z.1 I).1)
            (fun I => (glueDisorder (q + 1) {a} z.2 z.1 I).2) σ)
          ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a} (fun J => (z.2 J).1) (fun J => (z.2 J).2))
        ∂((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 {a}} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} =>
            (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν))) -
      ∫ r, ∫ u : Fin r → T,
          coupledAt (q + 1) θ w (dilutedDisorder {j // j ∉ ({a} : Finset ι)} (q + 1) ν lam)
            (fun j y => ∫ ε, φ j (y none) ε * exp (∑ k, θ (u k)
              (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w)
            V (c r)
          ∂Measure.pi (fun _ : Fin r => ν)
        ∂poissonMeasure
          (Fintype.card {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 {a}} * lam)| ≤
      2 * M * (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 {a}} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).real
        {ω₁ | ¬ ((∀ I, (ω₁ I).1 ≤ 1) ∧ (∀ I I', I ≠ I' → (ω₁ I).1 ≠ 0 → (ω₁ I').1 ≠ 0 →
          Disjoint (I.1.1 \ {a}) (I'.1.1 \ {a})) ∧ ∀ I, (ω₁ I).1 ≠ 0 → b ∉ I.1.1)} := by
  classical
  set Mc := {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.1 {a}} with hMc
  set Ω₀ := {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} → ℕ × (ℕ → T) with hΩ₀
  set D := dilutedDisorder {j // j ∉ ({a} : Finset ι)} (q + 1) ν lam with hD
  set μ₁ := (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) with hμ₁
  set P₁ := Measure.pi fun _ : Mc => μ₁ with hP₁
  set P₀ := Measure.pi fun _ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} =>
    μ₁ with hP₀
  have hθmeas : ∀ t, Measurable (θ t) := fun t => hθm.comp measurable_prodMk_left
  set G : Set (Mc → ℕ) := {n | (∀ I, n I ≤ 1) ∧ (∀ I I', I ≠ I' → n I ≠ 0 → n I' ≠ 0 →
    Disjoint (I.1.1 \ {a}) (I'.1.1 \ {a})) ∧ ∀ I, n I ≠ 0 → b ∉ I.1.1} with hG
  set W : ∀ r, (Fin r → T) → J → (Option (Fin r × Fin q) → ℝ) → ℝ := fun r u j y =>
    ∫ ε, φ j (y none) ε * exp (∑ k, θ (u k)
      (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w with hW
  have hWm : ∀ r j, Measurable fun z : (Fin r → T) × (Option (Fin r × Fin q) → ℝ) =>
      W r z.1 j z.2 := fun r j => measurable_integral_mul_exp_cloud _ hθm (hφ j)
  have hWb : ∀ r u j y, |W r u j y| ≤ C := fun r u j y =>
    abs_integral_mul_exp_cloud_le _ hθ0 (hC j) u y
  have hWu : ∀ r u j, Measurable (W r u j) := fun r u j =>
    (hWm r j).comp (measurable_const.prodMk measurable_id)
  -- the integrand and its measurability
  have hcav : ∀ j, Measurable fun z : (Mc → ℕ × (ℕ → T)) × Ω₀ =>
      ∫ σ, φ j (σ b) (σ a) * exp (dilutedEnergy (q + 1) θ
        (fun I => if Disjoint I.1 {a} then 0 else (glueDisorder (q + 1) {a} z.2 z.1 I).1)
        (fun I => (glueDisorder (q + 1) {a} z.2 z.1 I).2) σ)
      ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a} (fun J => (z.2 J).1) (fun J => (z.2 J).2) :=
    fun j => measurable_integral_mul_exp_cavityLaw_glue hθm hθ0 w a b (hφ j) (hC j)
  have hcavb : ∀ (z : (Mc → ℕ × (ℕ → T)) × Ω₀) j,
      |∫ σ, φ j (σ b) (σ a) * exp (dilutedEnergy (q + 1) θ
        (fun I => if Disjoint I.1 {a} then 0 else (glueDisorder (q + 1) {a} z.2 z.1 I).1)
        (fun I => (glueDisorder (q + 1) {a} z.2 z.1 I).2) σ)
      ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a} (fun J => (z.2 J).1) (fun J => (z.2 J).2)| ≤
        C := fun z j => by
    have := isProbabilityMeasure_cavityLaw hθmeas hθ0 (gaussianReal 0 w) {a}
      (fun J => (z.2 J).1) (fun J => (z.2 J).2)
    have h := norm_integral_le_of_norm_le_const (C := C) (μ := cavityLaw (q + 1) θ
      (gaussianReal 0 w) {a} (fun J => (z.2 J).1) (fun J => (z.2 J).2))
      (f := fun σ => φ j (σ b) (σ a) * exp (dilutedEnergy (q + 1) θ
        (fun I => if Disjoint I.1 {a} then 0 else (glueDisorder (q + 1) {a} z.2 z.1 I).1)
        (fun I => (glueDisorder (q + 1) {a} z.2 z.1 I).2) σ)) (ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      calc |φ j (σ b) (σ a)| * exp _ ≤ C * 1 :=
            mul_le_mul (hC _ _ _) (exp_le_one_iff.2 (dilutedEnergy_nonpos hθ0 _ _ _))
              (exp_pos _).le hC0
        _ = C := mul_one C)
    simpa [Real.norm_eq_abs] using h
  set Φ : (Mc → ℕ × (ℕ → T)) × Ω₀ → ℝ := fun z =>
    V (fun j => ∫ σ, φ j (σ b) (σ a) * exp (dilutedEnergy (q + 1) θ
        (fun I => if Disjoint I.1 {a} then 0 else (glueDisorder (q + 1) {a} z.2 z.1 I).1)
        (fun I => (glueDisorder (q + 1) {a} z.2 z.1 I).2) σ)
      ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a} (fun J => (z.2 J).1) (fun J => (z.2 J).2))
    with hΦ
  have hΦm : Measurable Φ := hV.comp (measurable_pi_iff.2 hcav)
  have hΦb : ∀ z, |Φ z| ≤ M := fun z => hVb _ (hcavb z)
  have hΦi : Integrable Φ (P₁.prod P₀) := Integrable.of_bound hΦm.aestronglyMeasurable M
    (ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (hΦb z))
  rw [integral_prod Φ hΦi]
  set F₁ : (Mc → ℕ × (ℕ → T)) → ℝ := fun x => ∫ y, Φ (x, y) ∂P₀ with hF₁
  have hF₁i : Integrable F₁ P₁ := hΦi.integral_prod_left
  have hF₁b : ∀ x, |F₁ x| ≤ M := fun x => by
    have h := norm_integral_le_of_norm_le_const (C := M) (μ := P₀) (f := fun y => Φ (x, y))
      (ae_of_all _ fun y => (Real.norm_eq_abs _).le.trans (hΦb _))
    simpa [Real.norm_eq_abs] using h
  -- the selected clauses and the quenched quantity of the cloud weights
  set k : (Mc → ℕ) → ℕ := fun n => Fintype.card {I // n I ≠ 0} with hk
  set ϕ : ∀ n, Fin (k n) → Mc := fun n j => ((Fintype.equivFin {I // n I ≠ 0}).symm j).1 with hϕ
  have hϕi : ∀ n, Injective (ϕ n) := fun n j j' h =>
    (Fintype.equivFin {I // n I ≠ 0}).symm.injective (Subtype.ext h)
  set H : ∀ n : Mc → ℕ, (Fin (k n) → T) → ℝ := fun n u => if n ∈ G then
    coupledAt (q + 1) θ w (D) (W (k n) u) V (c (k n)) else 0
    with hH
  have hHm : ∀ n, Measurable (H n) := fun n => by
    by_cases hn : n ∈ G
    · simp only [hH, hn, ↓reduceIte]
      exact measurable_coupledAt_param hθm w _ (hWm (k n)) hV (c (k n))
    · simp only [hH, hn, ↓reduceIte]
      exact measurable_const
  have hcb : ∀ r u, |coupledAt (q + 1) θ w (D) (W r u) V (c r)| ≤
      M := fun r u => abs_coupledAt_le hθm hθ0 lam w (hWb r u) hC0 hM hVb _
  have hHb : ∀ n u, |H n u| ≤ M := fun n u => by
    by_cases hn : n ∈ G
    · simp only [hH, hn, ↓reduceIte]; exact hcb _ _
    · simp only [hH, hn, ↓reduceIte, abs_zero]; exact hM
  set F₂ : (Mc → ℕ × (ℕ → T)) → ℝ := fun ω =>
    H (fun m => (ω m).1) (fun j => (ω (ϕ (fun m => (ω m).1) j)).2 0) with hF₂
  have hF₂i : Integrable F₂ P₁ :=
    Integrable.of_bound (measurable_comp_firstMarks k ϕ H hHm).aestronglyMeasurable M
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).le.trans (hHb _ _))
  -- on the good event the cavity side is the quenched quantity of the cloud weights
  have hgood : ∀ ω₁ : Mc → ℕ × (ℕ → T), (fun m => (ω₁ m).1) ∈ G → F₁ ω₁ = F₂ ω₁ := by
    intro ω₁ hn
    obtain ⟨h1, hdisj, hbn⟩ := hn
    obtain ⟨β, hE, hinj, hbβ⟩ := exists_cloud_sites θ ha ω₁ h1
    set u : Fin (k (fun m => (ω₁ m).1)) → T := fun j => (ω₁ (ϕ (fun m => (ω₁ m).1) j)).2 0
      with hu
    set β' : Option (Fin (k (fun m => (ω₁ m).1)) × Fin q) → {j // j ∉ ({a} : Finset ι)} :=
      fun s => s.elim ⟨b, hb⟩ β
      with hβ'
    have hβinj : Injective β := hinj hdisj
    have hβ'inj : Injective β' := by
      rintro (_ | x) (_ | y) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm (hbβ b hbn y)
      · exact absurd (congrArg Subtype.val h) (hbβ b hbn x)
      · exact congrArg some (hβinj h)
    have hF₂ω : F₂ ω₁ = coupledAt (q + 1) θ w (D)
        (W (k (fun m => (ω₁ m).1)) u) V (c (k (fun m => (ω₁ m).1))) := by
      simp only [hF₂, hH, show (fun m => (ω₁ m).1) ∈ G from ⟨h1, hdisj, hbn⟩, ↓reduceIte]
      rfl
    rw [hF₂ω, hsym.coupledAt_eq_of_injective hθm lam w (hWu _ u) hV hβ'inj
      (hc _ ⟨⟨β', hβ'inj⟩⟩)]
    refine integral_congr_ae (ae_of_all _ fun ω₀ => ?_)
    simp only [hΦ]
    congr 1
    funext j
    exact integral_mul_exp_cavityLaw_eq_of_cloud hθmeas hθ0 (gaussianReal 0 w) hb
      (fun J => (ω₀ J).1) (fun J => (ω₀ J).2) u β (hE ω₀) (hφ j) (hC j)
  -- the bad event and its probability
  have hcnt : Measurable fun ω : Mc → ℕ × (ℕ → T) => fun m => (ω m).1 :=
    measurable_pi_iff.2 fun m => measurable_fst.comp (measurable_pi_apply m)
  have hGm : MeasurableSet G := (Set.to_countable G).measurableSet
  have hBm : MeasurableSet ((fun ω : Mc → ℕ × (ℕ → T) => fun m => (ω m).1) ⁻¹' Gᶜ) :=
    hcnt hGm.compl
  have hlaw : P₁.map (fun ω : Mc → ℕ × (ℕ → T) => fun m => (ω m).1) =
      Measure.pi fun _ : Mc => poissonMeasure lam := by
    rw [hP₁, Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable), hμ₁]
    simp
  have hPB : P₁.real ((fun ω : Mc → ℕ × (ℕ → T) => fun m => (ω m).1) ⁻¹' Gᶜ) =
      (Measure.pi fun _ : Mc => poissonMeasure lam).real Gᶜ := by
    rw [← hlaw, map_measureReal_apply hcnt hGm.compl]
  -- the cavity side and the selected-marks side agree off the bad event
  have h1 : |∫ x, F₁ x ∂P₁ - ∫ x, F₂ x ∂P₁| ≤
      M * P₁.real ((fun ω : Mc → ℕ × (ℕ → T) => fun m => (ω m).1) ⁻¹' Gᶜ) := by
    rw [← integral_sub hF₁i hF₂i]
    calc |∫ x, F₁ x - F₂ x ∂P₁|
        ≤ ∫ x, ((fun ω : Mc → ℕ × (ℕ → T) => fun m => (ω m).1) ⁻¹' Gᶜ).indicator
            (fun _ => M) x ∂P₁ := by
          refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
            (ae_of_all _ fun _ => abs_nonneg _) ((integrable_const M).indicator hBm)
            (ae_of_all _ fun x => ?_))
          change |F₁ x - F₂ x| ≤ _
          by_cases hx : (fun m => (x m).1) ∈ G
          · rw [hgood x hx, sub_self, abs_zero]
            exact Set.indicator_nonneg (fun _ _ => hM) _
          · rw [Set.indicator_of_mem (show x ∈ (fun ω : Mc → ℕ × (ℕ → T) =>
              fun m => (ω m).1) ⁻¹' Gᶜ from hx)]
            have : F₂ x = 0 := by simp only [hF₂, hH, hx, ↓reduceIte]
            rw [this, sub_zero]
            exact hF₁b x
      _ = M * P₁.real ((fun ω : Mc → ℕ × (ℕ → T) => fun m => (ω m).1) ⁻¹' Gᶜ) := by
          rw [integral_indicator_const _ hBm, smul_eq_mul, mul_comm]
  -- the selected-marks side is a Poisson mixture
  have hk' : ∀ n ∈ G, k n = ∑ m, n m := fun n hn => by
    simp only [hk, Fintype.card_subtype]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := hn.1 m
    split_ifs with h <;> omega
  have hhb : ∀ r, |∫ u : Fin r → T, coupledAt (q + 1) θ w
      (D) (W r u) V (c r)
      ∂Measure.pi (fun _ : Fin r => ν)| ≤ M := fun r => by
    have h := norm_integral_le_of_norm_le_const (C := M) (μ := Measure.pi fun _ : Fin r => ν)
      (f := fun u => coupledAt (q + 1) θ w
        (D) (W r u) V (c r))
      (ae_of_all _ fun u => (Real.norm_eq_abs _).le.trans (hcb r u))
    simpa [Real.norm_eq_abs] using h
  have h2 : ∫ x, F₂ x ∂P₁ = ∫ n, G.indicator (fun n => ∫ u : Fin (k n) → T, coupledAt (q + 1) θ w
      (D) (W (k n) u) V (c (k n))
      ∂Measure.pi (fun _ : Fin (k n) => ν)) n ∂Measure.pi (fun _ : Mc => poissonMeasure lam) := by
    refine (integral_comp_firstMarks_eq_integral_integral (poissonMeasure lam) ν k ϕ hϕi H hHm
      hHb).trans (integral_congr_ae (ae_of_all _ fun n => ?_))
    by_cases hn : n ∈ G
    · simp only [hH, hn, ↓reduceIte, Set.indicator_of_mem hn]
    · simp only [hH, hn, ↓reduceIte, integral_zero, Set.indicator_of_notMem hn]
  have h3 := abs_integral_ite_sub_integral_poissonMeasure_le lam G k hk' hhb
  rw [← h2, ← hPB] at h3
  calc _ ≤ |∫ x, F₁ x ∂P₁ - ∫ x, F₂ x ∂P₁| + |∫ x, F₂ x ∂P₁ - ∫ r, ∫ u : Fin r → T,
        coupledAt (q + 1) θ w (D)
          (W r u) V (c r) ∂Measure.pi (fun _ : Fin r => ν)
        ∂poissonMeasure (Fintype.card Mc * lam)| := abs_sub_le _ _ _
    _ ≤ M * P₁.real ((fun ω : Mc → ℕ × (ℕ → T) => fun m => (ω m).1) ⁻¹' Gᶜ) +
        M * P₁.real ((fun ω : Mc → ℕ × (ℕ → T) => fun m => (ω m).1) ⁻¹' Gᶜ) := add_le_add h1 h3
    _ = 2 * M * P₁.real ((fun ω : Mc → ℕ × (ℕ → T) => fun m => (ω m).1) ⁻¹' Gᶜ) := by ring

/-- **Theorem 6.7.8 averaged over the cloud of the cavity spin, (6.215).** Let the terms be
non positive, concave, `A`-Lipschitz for the `ℓ¹` distance, with `E θ(0)² < ∞` and a law invariant
under permutations of the slots, and let the spin law be `N(0, w)`, `w ≠ 0`. Let `φ_j` be bounded
continuous functions of two spins and `V` a continuous function of `|J|` reals. For systems `κ N`
whose size tends to infinity with `lam N binom(|κ N| - 1, p - 1) ≤ γ₀`, Poisson means `γ N ≤ γ₁`
and tuples `c N r` of `1 + (p - 1) r` sites which are eventually injective for each `r`, the mean
over `r ~ Po(γ N)` and i.i.d. marks `u ~ ν^r` of the difference between the quenched and the
decoupled quantities of the cloud weights
`U_j(y) = ∫ φ_j(y_∅, ε) exp ∑_{k < r} θ_{u_k}(y_{k,·}, ε) dN(0, w)(ε)` tends to `0`. -/
theorem MarkLawSymmetric.tendsto_integral_coupledAt_cloud_sub_decoupledAt {q : ℕ}
    {θ : T → (Fin (q + 1) → ℝ) → ℝ} {A : ℝ≥0} (hθm : ∀ s, Measurable fun t => θ t s)
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin (q + 1) → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) (hsym : MarkLawSymmetric (q + 1) θ ν) {w : ℝ≥0}
    (hw : w ≠ 0) {J : Type*} [Finite J] {φ : J → ℝ → ℝ → ℝ}
    (hφ : ∀ j, Continuous (uncurry (φ j))) {C : ℝ} (hC : ∀ j x y, |φ j x y| ≤ C)
    {V : (J → ℝ) → ℝ} (hV : Continuous V) {κ : ℕ → Type u1} [∀ N, Fintype (κ N)]
    [∀ N, LinearOrder (κ N)] (hκ : Tendsto (fun N => Fintype.card (κ N)) atTop atTop)
    (lam : ℕ → ℝ≥0) {γ₀ : ℝ}
    (hlam : ∀ N, (lam N : ℝ) * ((Fintype.card (κ N) - 1).choose q : ℝ) ≤ γ₀)
    {γ : ℕ → ℝ≥0} {γ₁ : ℝ≥0} (hγ : ∀ N, γ N ≤ γ₁) (c : ∀ N r, Option (Fin r × Fin q) → κ N)
    (hc : ∀ r, ∀ᶠ N in atTop, Injective (c N r)) :
    Tendsto (fun N => ∫ r, ∫ u : Fin r → T,
      (coupledAt (q + 1) θ w (dilutedDisorder (κ N) (q + 1) ν (lam N))
          (fun j y => ∫ ε, φ j (y none) ε * exp (∑ k, θ (u k)
            (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w)
          V (c N r) -
        decoupledAt (q + 1) θ w (dilutedDisorder (κ N) (q + 1) ν (lam N))
          (fun j y => ∫ ε, φ j (y none) ε * exp (∑ k, θ (u k)
            (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w)
          V (c N r))
      ∂Measure.pi (fun _ : Fin r => ν) ∂poissonMeasure (γ N)) atTop (𝓝 0) := by
  have hθjoint := measurable_uncurry_of_abs_sub_le hθm hA
  have hθcont : ∀ t, Continuous (θ t) := fun t => continuous_of_abs_sub_le_mul_sum_dist (hA t)
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ_pi fun _ : J =>
    isCompact_Icc (a := -|C|) (b := |C|)).exists_bound_of_continuousOn hV.continuousOn
  set M : ℝ := max M₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hVb : ∀ y : J → ℝ, (∀ j, |y j| ≤ |C|) → |V y| ≤ M := fun y hy => by
    have := hM₀ y (fun j _ => abs_le.1 (hy j))
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hC' : ∀ j x y, |φ j x y| ≤ |C| := fun j x y => (hC j x y).trans (le_abs_self C)
  have hUb : ∀ (r : ℕ) (u : Fin r → T) j (y : Option (Fin r × Fin q) → ℝ),
      |∫ ε, φ j (y none) ε * exp (∑ k, θ (u k)
        (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w| ≤ |C| :=
    fun r u j y => abs_integral_mul_exp_cloud_le (gaussianReal 0 w) hθ0 (hC' j) u y
  refine tendsto_integral_poissonMeasure_integral_of_tendsto
    (fun r => Measure.pi fun _ : Fin r => ν) hγ (C := 2 * M) (fun N r => ?_)
    (fun N r u => ?_) fun r u => ?_
  · have hU : ∀ j, Measurable fun z : (Fin r → T) × (Option (Fin r × Fin q) → ℝ) =>
        ∫ ε, φ j (z.2 none) ε * exp (∑ k, θ (z.1 k)
          (Fin.snoc (α := fun _ => ℝ) (fun l => z.2 (some (k, l))) ε)) ∂gaussianReal 0 w :=
      fun j => measurable_integral_mul_exp_cloud (gaussianReal 0 w) hθjoint (hφ j).measurable
    exact ((measurable_coupledAt_param hθjoint w _ hU hV.measurable (c N r)).sub
      (measurable_decoupledAt_param hθjoint hθ0 w _ hU hV.measurable (c N r))).aestronglyMeasurable
  · refine (abs_sub _ _).trans ?_
    rw [two_mul]
    exact add_le_add (abs_coupledAt_le hθjoint hθ0 _ w (hUb r u) (abs_nonneg C) hM0 hVb _)
      (abs_decoupledAt_le hθjoint hθ0 _ w (hUb r u) (abs_nonneg C) hM0 hVb _)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hsym.exists_abs_coupledAt_sub_decoupledAt_le (Nat.succ_pos q) hθm hθc hA
      hθ0 ν hM hw (U := fun j y => ∫ ε, φ j (y none) ε * exp (∑ k, θ (u k)
        (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w)
      (fun j => continuous_integral_mul_exp_cloud (gaussianReal 0 w) hθcont hθ0 (hφ j) (hC' j) u)
      (hUb r u) hV (γ₀ := γ₀) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((hκ.eventually (eventually_ge_atTop N₀)).and (hc r))
    refine ⟨N₂, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero]
    exact (hN₀ (κ N) (hN₂ N hN).1 (lam N) (by simpa using hlam N) (c N r) (hN₂ N hN).2).trans_lt
      (half_lt_self hε)

/-- **Claim (6.216) for fixed observables.** Under the hypotheses of Theorem 6.7.8 and `p ≥ 2`,
let the systems `ι N` grow, with largest site `a N`, another site `b N` and
`lam N binom(|ι N| - 1, p - 1) ≤ γ₀`. For bounded continuous `φ_j` and continuous `V`, the mean of
`V(⟨Av φ_j(σ_b, ε) ℰ⟩)_j` (cavity averages over the clauses through `a N`, `ε = σ_{a N}`) minus
the mean over `r ~ Po(|C_{a N}| lam N)` and i.i.d. marks `u ~ ν^r` of the decoupled quantity of the
cloud weights `U_j(y) = ∫ φ_j(y_∅, ε) exp ∑_{k < r} θ_{u_k}(y_{k,·}, ε)` (in the system of the
sites other than `a N`; it does not depend on the sites, so they are all taken to be `b N`) tends
to `0`. -/
theorem MarkLawSymmetric.tendsto_integral_cavity_sub_integral_decoupledAt_cloud
    {ι : ℕ → Type u1} [∀ N, Fintype (ι N)] [∀ N, LinearOrder (ι N)] {q : ℕ} (hq : 1 ≤ q)
    {θ : T → (Fin (q + 1) → ℝ) → ℝ} {A : ℝ≥0} (hθm : ∀ s, Measurable fun t => θ t s)
    (hθc : ∀ t, ConcaveOn ℝ Set.univ (θ t))
    (hA : ∀ t (s s' : Fin (q + 1) → ℝ), |θ t s - θ t s'| ≤ A * ∑ j, dist (s j) (s' j))
    (hθ0 : ∀ t s, θ t s ≤ 0) (ν : Measure T) [IsProbabilityMeasure ν]
    (hM : Integrable (fun t => θ t 0 ^ 2) ν) (hsym : MarkLawSymmetric (q + 1) θ ν) {w : ℝ≥0}
    (hw : w ≠ 0) {J : Type*} [Finite J] {φ : J → ℝ → ℝ → ℝ}
    (hφ : ∀ j, Continuous (uncurry (φ j))) {C : ℝ} (hC : ∀ j x y, |φ j x y| ≤ C)
    {V : (J → ℝ) → ℝ} (hV : Continuous V) (a b : ∀ N, ι N) (ha : ∀ N j, j ≤ a N)
    (hb : ∀ N, b N ∉ ({a N} : Finset (ι N)))
    (hcard : Tendsto (fun N => Fintype.card (ι N)) atTop atTop) (lam : ℕ → ℝ≥0) {γ₀ : ℝ≥0}
    (hlam : ∀ N, lam N * ((Fintype.card (ι N) - 1).choose q : ℝ≥0) ≤ γ₀) :
    Tendsto (fun N =>
      ∫ z : ({I : {I : Finset (ι N) // I.card = q + 1} // ¬ Disjoint I.1 {a N}} → ℕ × (ℕ → T)) ×
          ({J : Finset {j // j ∉ ({a N} : Finset (ι N))} // J.card = q + 1} → ℕ × (ℕ → T)),
        V (fun j => ∫ σ, φ j (σ (b N)) (σ (a N)) * exp (dilutedEnergy (q + 1) θ
            (fun I => if Disjoint I.1 {a N} then 0
              else (glueDisorder (q + 1) {a N} z.2 z.1 I).1)
            (fun I => (glueDisorder (q + 1) {a N} z.2 z.1 I).2) σ)
          ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a N} (fun J => (z.2 J).1)
            (fun J => (z.2 J).2))
        ∂((Measure.pi fun _ : {I : {I : Finset (ι N) // I.card = q + 1} //
              ¬ Disjoint I.1 {a N}} =>
            (poissonMeasure (lam N)).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
          (Measure.pi fun _ : {J : Finset {j // j ∉ ({a N} : Finset (ι N))} // J.card = q + 1} =>
            (poissonMeasure (lam N)).prod (Measure.infinitePi fun _ : ℕ => ν))) -
      ∫ r, ∫ u : Fin r → T,
          decoupledAt (q + 1) θ w
            (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N))
            (fun j y => ∫ ε, φ j (y none) ε * exp (∑ k, θ (u k)
              (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w)
            V (fun _ => ⟨b N, hb N⟩)
          ∂Measure.pi (fun _ : Fin r => ν)
        ∂poissonMeasure (Fintype.card {I : {I : Finset (ι N) // I.card = q + 1} //
          ¬ Disjoint I.1 {a N}} * lam N)) atTop (𝓝 0) := by
  classical
  have hθjoint := measurable_uncurry_of_abs_sub_le hθm hA
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ_pi fun _ : J =>
    isCompact_Icc (a := -|C|) (b := |C|)).exists_bound_of_continuousOn hV.continuousOn
  set M : ℝ := max M₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hVb : ∀ y : J → ℝ, (∀ j, |y j| ≤ |C|) → |V y| ≤ M := fun y hy => by
    have := hM₀ y (fun j _ => abs_le.1 (hy j))
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hC' : ∀ j x y, |φ j x y| ≤ |C| := fun j x y => (hC j x y).trans (le_abs_self C)
  have hκcard : ∀ N, Fintype.card {j // j ∉ ({a N} : Finset (ι N))} =
      Fintype.card (ι N) - 1 := fun N => by simp [Fintype.card_subtype_compl]
  set c : ∀ N r, Option (Fin r × Fin q) → {j // j ∉ ({a N} : Finset (ι N))} := fun N r =>
    if h : Nonempty (Option (Fin r × Fin q) ↪ {j // j ∉ ({a N} : Finset (ι N))}) then h.some
    else fun _ => ⟨b N, hb N⟩ with hcdef
  have hc : ∀ N r, Nonempty (Option (Fin r × Fin q) ↪ {j // j ∉ ({a N} : Finset (ι N))}) →
      Injective (c N r) := fun N r h => by
    simp only [hcdef, h, ↓reduceDIte]
    exact h.some.injective
  have hcev : ∀ r, ∀ᶠ N in atTop, Injective (c N r) := fun r => by
    filter_upwards [hcard.eventually (eventually_ge_atTop
      (Fintype.card (Option (Fin r × Fin q)) + 1))] with N hN
    exact hc N r (Function.Embedding.nonempty_of_card_le (by rw [hκcard]; omega))
  -- the Poisson means of the clouds and the rates of the smaller systems
  have hcardMc : ∀ N, Fintype.card {I : {I : Finset (ι N) // I.card = q + 1} //
      ¬ Disjoint I.1 {a N}} ≤ (Fintype.card (ι N) - 1).choose q := fun N => by
    have h := card_filter_mem_clause_le (q + 1) (a N)
    rw [Fintype.card_subtype]
    simpa [Finset.disjoint_singleton_right] using h
  have hrate : ∀ N, (Fintype.card {I : {I : Finset (ι N) // I.card = q + 1} //
      ¬ Disjoint I.1 {a N}} : ℝ≥0) * lam N ≤ γ₀ := fun N =>
    (mul_le_mul_left (Nat.cast_le.2 (hcardMc N)) _).trans ((mul_comm _ _).le.trans (hlam N))
  have hlam' : ∀ N, (lam N : ℝ) *
      ((Fintype.card {j // j ∉ ({a N} : Finset (ι N))} - 1).choose q : ℝ) ≤ (γ₀ : ℝ) :=
    fun N => by
    have h1 : (Fintype.card {j // j ∉ ({a N} : Finset (ι N))} - 1).choose q ≤
        (Fintype.card (ι N) - 1).choose q := Nat.choose_le_choose q (by rw [hκcard]; omega)
    have h2 : (lam N : ℝ) * ((Fintype.card (ι N) - 1).choose q : ℝ) ≤ γ₀ := by
      exact_mod_cast hlam N
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (lam N).2).trans h2
  have hκ : Tendsto (fun N => Fintype.card {j // j ∉ ({a N} : Finset (ι N))}) atTop atTop := by
    simp_rw [hκcard]
    exact (tendsto_sub_atTop_nat 1).comp hcard
  have hlim := hsym.tendsto_integral_coupledAt_cloud_sub_decoupledAt hθm hθc hA hθ0 ν hM hw hφ hC
    hV (κ := fun N => {j // j ∉ ({a N} : Finset (ι N))}) hκ lam hlam' (γ₁ := γ₀) hrate c hcev
  -- the cloud weights
  set W : ∀ r, (Fin r → T) → J → (Option (Fin r × Fin q) → ℝ) → ℝ := fun r u j y =>
    ∫ ε, φ j (y none) ε * exp (∑ k, θ (u k)
      (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w with hW
  have hWm : ∀ r j, Measurable fun z : (Fin r → T) × (Option (Fin r × Fin q) → ℝ) =>
      W r z.1 j z.2 := fun r j => measurable_integral_mul_exp_cloud _ hθjoint (hφ j).measurable
  have hWb : ∀ r u j y, |W r u j y| ≤ |C| := fun r u j y =>
    abs_integral_mul_exp_cloud_le _ hθ0 (hC' j) u y
  have hWu : ∀ r u j, Measurable (W r u j) := fun r u j =>
    (hWm r j).comp (measurable_const.prodMk measurable_id)
  have hintN : ∀ {ρ : Measure ℕ} [IsFiniteMeasure ρ] (f : ℕ → ℝ), (∀ r, |f r| ≤ M) →
      Integrable f ρ := fun f hf => Integrable.of_bound
    (measurable_of_countable f).aestronglyMeasurable M
    (ae_of_all _ fun r => (Real.norm_eq_abs _).le.trans (hf r))
  have hbint : ∀ r {f : (Fin r → T) → ℝ}, (∀ u, |f u| ≤ M) →
      |∫ u, f u ∂Measure.pi (fun _ : Fin r => ν)| ≤ M := fun r f hf => by
    have h := norm_integral_le_of_norm_le_const (C := M) (μ := Measure.pi fun _ : Fin r => ν)
      (f := f) (ae_of_all _ fun u => (Real.norm_eq_abs _).le.trans (hf u))
    simpa [Real.norm_eq_abs] using h
  -- the coupled and decoupled means
  have hdiff : ∀ N,
      (∫ r, ∫ u : Fin r → T, coupledAt (q + 1) θ w
          (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (W r u) V (c N r)
          ∂Measure.pi (fun _ : Fin r => ν)
        ∂poissonMeasure (Fintype.card {I : {I : Finset (ι N) // I.card = q + 1} //
          ¬ Disjoint I.1 {a N}} * lam N)) -
      (∫ r, ∫ u : Fin r → T, decoupledAt (q + 1) θ w
          (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (W r u) V
          (fun _ => ⟨b N, hb N⟩)
          ∂Measure.pi (fun _ : Fin r => ν)
        ∂poissonMeasure (Fintype.card {I : {I : Finset (ι N) // I.card = q + 1} //
          ¬ Disjoint I.1 {a N}} * lam N)) =
      ∫ r, ∫ u : Fin r → T, (coupledAt (q + 1) θ w
          (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (W r u) V
          (c N r) - decoupledAt (q + 1) θ w
          (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (W r u) V
          (c N r))
          ∂Measure.pi (fun _ : Fin r => ν)
        ∂poissonMeasure (Fintype.card {I : {I : Finset (ι N) // I.card = q + 1} //
          ¬ Disjoint I.1 {a N}} * lam N) := by
    intro N
    have hdec : ∀ r (u : Fin r → T), decoupledAt (q + 1) θ w
        (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (W r u) V
        (fun _ => ⟨b N, hb N⟩) = decoupledAt (q + 1) θ w
        (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (W r u) V
        (c N r) := fun r u =>
      hsym.decoupledAt_eq hθjoint (lam N) w (hWu r u) hV.measurable (c N r) _
    have hcb : ∀ r u, |coupledAt (q + 1) θ w
        (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (W r u) V
        (c N r)| ≤ M := fun r u =>
      abs_coupledAt_le hθjoint hθ0 (lam N) w (hWb r u) (abs_nonneg C) hM0 hVb _
    have hdb : ∀ r u, |decoupledAt (q + 1) θ w
        (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (W r u) V
        (c N r)| ≤ M := fun r u =>
      abs_decoupledAt_le hθjoint hθ0 (lam N) w (hWb r u) (abs_nonneg C) hM0 hVb _
    simp_rw [hdec]
    rw [← integral_sub (hintN _ fun r => hbint r (hcb r)) (hintN _ fun r => hbint r (hdb r))]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    have hcm := measurable_coupledAt_param hθjoint w
      (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (hWm r)
      hV.measurable (c N r)
    have hdm := measurable_decoupledAt_param hθjoint hθ0 w
      (dilutedDisorder {j // j ∉ ({a N} : Finset (ι N))} (q + 1) ν (lam N)) (hWm r)
      hV.measurable (c N r)
    exact (integral_sub (Integrable.of_bound hcm.aestronglyMeasurable M (ae_of_all _ fun u =>
      (Real.norm_eq_abs _).le.trans (hcb r u))) (Integrable.of_bound hdm.aestronglyMeasurable M
        (ae_of_all _ fun u => (Real.norm_eq_abs _).le.trans (hdb r u)))).symm
  -- the probability of the bad event is `O(1/N)`
  set K₀ : ℝ≥0 := (2 * q : ℕ) * γ₀ + γ₀ ^ 2 + (q ^ 2 : ℕ) * γ₀ ^ 2 with hK₀
  have hbad : ∀ N, q + 1 < Fintype.card (ι N) →
      (Measure.pi fun _ : {I : {I : Finset (ι N) // I.card = q + 1} // ¬ Disjoint I.1 {a N}} =>
        (poissonMeasure (lam N)).prod (Measure.infinitePi fun _ : ℕ => ν)).real
        {ω₁ | ¬ ((∀ I, (ω₁ I).1 ≤ 1) ∧ (∀ I I', I ≠ I' → (ω₁ I).1 ≠ 0 → (ω₁ I').1 ≠ 0 →
          Disjoint (I.1.1 \ {a N}) (I'.1.1 \ {a N})) ∧ ∀ I, (ω₁ I).1 ≠ 0 → b N ∉ I.1.1)} ≤
      K₀ / ((Fintype.card (ι N) - 1 : ℕ) : ℝ) := by
    intro N hN
    have h := measure_cloud_bad_le ν q (lam N) (a N) (b N) (by simpa using hb N) hq hN
    have hγ : (lam N : ℝ≥0∞) * ((Fintype.card (ι N) - 1).choose q : ℝ≥0∞) ≤ γ₀ := by
      exact_mod_cast hlam N
    have h' := h.trans (show _ ≤ (K₀ : ℝ≥0∞) by rw [hK₀]; push_cast; gcongr)
    have hn : (0 : ℝ) < ((Fintype.card (ι N) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < Fintype.card (ι N) - 1 by omega)
    have := ENNReal.toReal_mono ENNReal.coe_ne_top h'
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal] at this
    rw [Measure.real, le_div_iff₀ hn, mul_comm]
    exact this
  have hcl := fun N => hsym.abs_integral_cavity_sub_integral_coupledAt_cloud_le hθjoint hθ0
    (lam N) w (ha N) (hb N) (fun j => (hφ j).measurable) (abs_nonneg C) hC' hV.measurable hM0 hVb
    (c N) (hc N)
  have key : ∀ {x y z d e : ℝ}, |x - y| ≤ e → y - z = d → ‖x - z‖ ≤ e + ‖d‖ :=
    fun {x y z d e} h1 h2 => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← sub_add_sub_cancel x y z, h2]
    exact (abs_add_le _ _).trans (add_le_add_left h1 _)
  have hden : Tendsto (fun N => ((Fintype.card (ι N) - 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_sub_atTop_nat 1).comp hcard)
  have hA0 : Tendsto (fun N => 2 * M * (K₀ : ℝ) / ((Fintype.card (ι N) - 1 : ℕ) : ℝ)) atTop
      (𝓝 0) := tendsto_const_nhds.div_atTop hden
  have hsum := hA0.add hlim.norm
  rw [norm_zero, add_zero] at hsum
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [hcard.eventually (eventually_gt_atTop (q + 1))] with N hN
  refine (key (hcl N) (hdiff N)).trans (add_le_add ?_ le_rfl)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hbad N hN) (by positivity)

end SpinGlasses
