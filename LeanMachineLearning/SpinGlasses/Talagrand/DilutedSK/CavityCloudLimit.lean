/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityCloud
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.GibbsSiteDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormSubLe
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.MixtureConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.ActiveBlockMarks
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SpinIndependenceSymmetric
import LeanMachineLearning.ForMathlib.Topology.ContinuousMap.MvPolynomialApproximation
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RareEvent
import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.SpinIndependenceTheorem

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

* `SpinGlasses.MarkLawSymmetric.integral_cavity_eq_coupledAt_cloud`: (6.214) on the good event.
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

/-- **The cavity averages depend measurably on the disorder.** For a bounded measurable `φ`,
the cavity average `⟨Av φ(σ_b, σ_a) ℰ⟩` over the clauses through the site `a` is a measurable
function of the disorder `z` (its part on the clauses through `a`, and the smaller system). -/
theorem measurable_integral_mul_exp_cavityLaw_glue {ι : Type*} [Fintype ι] [LinearOrder ι]
    {q : ℕ} {θ : T → (Fin (q + 1) → ℝ) → ℝ} (hθm : Measurable (uncurry θ))
    (hθ0 : ∀ t s, θ t s ≤ 0) (w : ℝ≥0) (a b : ι) {φ : ℝ → ℝ → ℝ} (hφ : Measurable (uncurry φ))
    {C : ℝ} (hC : ∀ x y, |φ x y| ≤ C) :
    Measurable fun z : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} →
        ℕ × (ℕ → T)) × ({J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} →
        ℕ × (ℕ → T)) =>
      ∫ σ, φ (σ b) (σ a) * exp (dilutedEnergy (q + 1) θ
        (fun I => if Disjoint I.val {a} then 0 else (glueDisorder (q + 1) {a} z.2 z.1 I).1)
        (fun I => (glueDisorder (q + 1) {a} z.2 z.1 I).2) σ)
      ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a} (fun J => (z.2 J).1) (fun J => (z.2 J).2) := by
  have hglue := measurable_glueDisorder (B := ℕ × (ℕ → T)) (q + 1) ({a} : Finset ι)
  set Λ := ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} → ℕ × (ℕ → T)) ×
    ({J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} → ℕ × (ℕ → T))
  have hω : Measurable fun x : Λ × (ι → ℝ) =>
      fun I : {I : Finset ι // I.card = q + 1} =>
        ((if Disjoint I.val {a} then 0 else (glueDisorder (q + 1) {a} x.1.2 x.1.1 I).1),
          (glueDisorder (q + 1) {a} x.1.2 x.1.1 I).2) := by
    refine measurable_pi_iff.2 fun I => ?_
    by_cases hI : Disjoint I.val {a}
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

omit [MeasurableSpace T] in
/-- The cavity averages of a function bounded by `C` are bounded by `C`. -/
theorem abs_integral_mul_exp_cavityLaw_glue_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    {q : ℕ} {θ : T → (Fin (q + 1) → ℝ) → ℝ} (hθm : ∀ t, Measurable (θ t))
    (hθ0 : ∀ t s, θ t s ≤ 0) (w : ℝ≥0) (a b : ι) {φ : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : ∀ x y, |φ x y| ≤ C)
    (ω₁ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} → ℕ × (ℕ → T))
    (ω₀ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} → ℕ × (ℕ → T)) :
    |∫ σ, φ (σ b) (σ a) * exp (dilutedEnergy (q + 1) θ
        (fun I => if Disjoint I.val {a} then 0 else (glueDisorder (q + 1) {a} ω₀ ω₁ I).1)
        (fun I => (glueDisorder (q + 1) {a} ω₀ ω₁ I).2) σ)
      ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a} (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)| ≤
      C := by
  have := isProbabilityMeasure_cavityLaw hθm hθ0 (gaussianReal 0 w) {a}
    (fun J => (ω₀ J).1) (fun J => (ω₀ J).2)
  refine abs_integral_le_of_forall_abs_le _ fun σ => ?_
  rw [abs_mul, abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (exp_le_one_iff.2 (dilutedEnergy_nonpos hθ0 _ _ _))).trans (hC _ _)

/-- **(6.214) on the good event.** Let `a` be the largest site and `b ≠ a`. If every clause through
`a` carries at most one term, the clauses carrying a term meet only in `a`, and none of them
contains `b`, then the mean over the smaller system of `V(⟨Av φ_j(σ_b, ε) ℰ⟩)_j` is the quenched
quantity of the cloud weights of the active clauses, at any distinct sites. -/
theorem MarkLawSymmetric.integral_cavity_eq_coupledAt_cloud {ι : Type*}
    [Fintype ι] [LinearOrder ι] {q : ℕ} {θ : T → (Fin (q + 1) → ℝ) → ℝ} {ν : Measure T}
    [IsProbabilityMeasure ν] (hsym : MarkLawSymmetric (q + 1) θ ν) (hθm : Measurable (uncurry θ))
    (hθ0 : ∀ t s, θ t s ≤ 0) (lam w : ℝ≥0) {a b : ι} (ha : ∀ j, j ≤ a)
    (hb : b ∉ ({a} : Finset ι)) {J : Type*} {φ : J → ℝ → ℝ → ℝ}
    (hφ : ∀ j, Measurable (uncurry (φ j))) {C : ℝ} (hC : ∀ j x y, |φ j x y| ≤ C)
    {V : (J → ℝ) → ℝ} (hV : Measurable V)
    (ω₁ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} → ℕ × (ℕ → T))
    (h1 : ∀ I, (ω₁ I).1 ≤ 1) (hdisj : ∀ I I', I ≠ I' → (ω₁ I).1 ≠ 0 → (ω₁ I').1 ≠ 0 →
      Disjoint (I.val.val \ {a}) (I'.val.val \ {a})) (hbn : ∀ I, (ω₁ I).1 ≠ 0 → b ∉ I.val.val)
    {c : Option (Fin (Fintype.card {I // (ω₁ I).1 ≠ 0}) × Fin q) → {j // j ∉ ({a} : Finset ι)}}
    (hc : Nonempty (Option (Fin (Fintype.card {I // (ω₁ I).1 ≠ 0}) × Fin q) ↪
      {j // j ∉ ({a} : Finset ι)}) → Injective c) :
    ∫ ω₀, V (fun j => ∫ σ, φ j (σ b) (σ a) * exp (dilutedEnergy (q + 1) θ
            (fun I => if Disjoint I.val {a} then 0 else (glueDisorder (q + 1) {a} ω₀ ω₁ I).1)
            (fun I => (glueDisorder (q + 1) {a} ω₀ ω₁ I).2) σ)
          ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a} (fun J => (ω₀ J).1) (fun J => (ω₀ J).2))
        ∂(Measure.pi fun _ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) =
      coupledAt (q + 1) θ w (dilutedDisorder {j // j ∉ ({a} : Finset ι)} (q + 1) ν lam)
        (fun j y => ∫ ε, φ j (y none) ε * exp (∑ k,
          θ ((ω₁ ((Fintype.equivFin {I // (ω₁ I).1 ≠ 0}).symm k).val).2 0)
            (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w) V c := by
  obtain ⟨β, hE, hinj, hbβ⟩ := exists_cloud_sites θ ha ω₁ h1
  have hβ : Injective fun s : Option (Fin (Fintype.card {I // (ω₁ I).1 ≠ 0}) × Fin q) =>
      s.elim (⟨b, hb⟩ : {j // j ∉ ({a} : Finset ι)}) β := by
    rintro (_ | x) (_ | y) h
    · rfl
    · exact absurd (congrArg Subtype.val h).symm (hbβ b hbn y)
    · exact absurd (congrArg Subtype.val h) (hbβ b hbn x)
    · exact congrArg some (hinj hdisj h)
  refine Eq.trans ?_ (hsym.coupledAt_eq_of_injective hθm lam w (fun j =>
    (measurable_integral_mul_exp_cloud _ hθm (hφ j)).comp measurable_prodMk_left) hV
      (hc ⟨⟨_, hβ⟩⟩) hβ)
  refine integral_congr_ae (ae_of_all _ fun ω₀ => ?_)
  refine congrArg V (funext fun j => ?_)
  exact integral_mul_exp_cavityLaw_eq_of_cloud (fun t => hθm.comp measurable_prodMk_left) hθ0
    (gaussianReal 0 w) hb (fun J => (ω₀ J).1) (fun J => (ω₀ J).2) _ β (hE ω₀) (hφ j) (hC j)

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
    |∫ z : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} → ℕ × (ℕ → T)) ×
          ({J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} → ℕ × (ℕ → T)),
        V (fun j => ∫ σ, φ j (σ b) (σ a) * exp (dilutedEnergy (q + 1) θ
            (fun I => if Disjoint I.val {a} then 0 else (glueDisorder (q + 1) {a} z.2 z.1 I).1)
            (fun I => (glueDisorder (q + 1) {a} z.2 z.1 I).2) σ)
          ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a} (fun J => (z.2 J).1) (fun J => (z.2 J).2))
        ∂((Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} =>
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
          (Fintype.card {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} * lam)| ≤
      2 * M * (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).real
        {ω₁ | ¬ ((∀ I, (ω₁ I).1 ≤ 1) ∧ (∀ I I', I ≠ I' → (ω₁ I).1 ≠ 0 → (ω₁ I').1 ≠ 0 →
          Disjoint (I.val.val \ {a}) (I'.val.val \ {a})) ∧ ∀ I, (ω₁ I).1 ≠ 0 → b ∉ I.val.val)} := by
  have hF := measurable_pi_iff.2 fun j =>
    measurable_integral_mul_exp_cavityLaw_glue hθm hθ0 w a b (hφ j) (hC j)
  have hFb (z : ({I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} → ℕ × (ℕ → T)) ×
      ({J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} → ℕ × (ℕ → T))) :=
    hVb _ fun j => abs_integral_mul_exp_cavityLaw_glue_le (fun t => hθm.comp measurable_prodMk_left)
      hθ0 w a b (hC j) z.1 z.2
  have hFi := Integrable.of_bound (μ := (Measure.pi fun _ : {I : {I : Finset ι // I.card = q + 1} //
      ¬ Disjoint I.val {a}} => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
      (Measure.pi fun _ : {J : Finset {j // j ∉ ({a} : Finset ι)} // J.card = q + 1} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)))
    (hV.comp hF).aestronglyMeasurable M
    (ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (hFb z))
  refine (congrArg (fun x => |x - _|) (integral_prod _ hFi)).trans_le ?_
  exact abs_integral_sub_integral_poissonMeasure_marks_le lam ν
    {n : {I : {I : Finset ι // I.card = q + 1} // ¬ Disjoint I.val {a}} → ℕ | (∀ I, n I ≤ 1) ∧
      (∀ I I', I ≠ I' → n I ≠ 0 → n I' ≠ 0 → Disjoint (I.val.val \ {a}) (I'.val.val \ {a})) ∧
        ∀ I, n I ≠ 0 → b ∉ I.val.val} (fun n hn => hn.1)
    (fun r => measurable_coupledAt_param hθm w _
      (fun j => measurable_integral_mul_exp_cloud _ hθm (hφ j)) hV (c r))
    (fun r u => abs_coupledAt_le lam w
      (fun j y => abs_integral_mul_exp_cloud_le _ hθ0 (hC j) u y) hC0 hM hVb _)
    hFi.integral_prod_left (fun ω₁ => abs_integral_le_of_forall_abs_le _ fun ω₀ => hFb (ω₁, ω₀))
    fun ω₁ hω => hsym.integral_cavity_eq_coupledAt_cloud hθm hθ0 lam w ha hb hφ hC hV ω₁ hω.1
      hω.2.1 hω.2.2 (hc _)

/-- **Theorem 6.7.8 averaged over the cloud of the cavity spin, (6.215).** Let the terms be
non positive, concave, `A`-Lipschitz for the `ℓ¹` distance, with `E θ(0)² < ∞` and a law invariant
under permutations of the slots, and let the spin law be `N(0, w)`, `w ≠ 0`. Let `φ_j` be bounded
continuous functions of two spins and `V` a continuous function of `|J|` reals. For systems `κ N`
whose size tends to infinity with `lam N binom(|κ N| - 1, p - 1) ≤ γ₀`, Poisson means `γ N ≤ γ₁`
and tuples `c N r` of `1 + (p - 1) r` sites which are eventually injective for each `r`, and
any tuples `c' N r`, the mean over `r ~ Po(γ N)` and i.i.d. marks `u ~ ν^r` of the difference
between the quenched quantity at the sites `c N r` and the decoupled quantity at the sites `c' N r`
of the cloud weights `U_j(y) = ∫ φ_j(y_∅, ε) exp ∑_{k < r} θ_{u_k}(y_{k,·}, ε) dN(0, w)(ε)` tends
to `0`. -/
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
    (hc : ∀ r, ∀ᶠ N in atTop, Injective (c N r))
    (c' : ∀ N r, Option (Fin r × Fin q) → κ N) :
    Tendsto (fun N => ∫ r, ∫ u : Fin r → T,
      (coupledAt (q + 1) θ w (dilutedDisorder (κ N) (q + 1) ν (lam N))
          (fun j y => ∫ ε, φ j (y none) ε * exp (∑ k, θ (u k)
            (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w)
          V (c N r) -
        decoupledAt (q + 1) θ w (dilutedDisorder (κ N) (q + 1) ν (lam N))
          (fun j y => ∫ ε, φ j (y none) ε * exp (∑ k, θ (u k)
            (Fin.snoc (α := fun _ => ℝ) (fun l => y (some (k, l))) ε)) ∂gaussianReal 0 w)
          V (c' N r))
      ∂Measure.pi (fun _ : Fin r => ν) ∂poissonMeasure (γ N)) atTop (𝓝 0) := by
  have hθjoint := measurable_uncurry_of_abs_sub_le hθm hA
  have hθcont : ∀ t, Continuous (θ t) := fun t => continuous_of_abs_sub_le_mul_sum_dist (hA t)
  obtain ⟨M, hM0, hVb⟩ := hV.exists_abs_le_of_forall_abs_le |C|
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
      (measurable_decoupledAt_param hθjoint hθ0 w _ hU hV.measurable (c' N r))).aestronglyMeasurable
  · refine (abs_sub _ _).trans ?_
    rw [two_mul]
    exact add_le_add (abs_coupledAt_le _ w (hUb r u) (abs_nonneg C) hM0 hVb _)
      (abs_decoupledAt_le hθjoint hθ0 _ w (hUb r u) (abs_nonneg C) hM0 hVb _)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have hUc (j : J) := continuous_integral_mul_exp_cloud (gaussianReal 0 w) hθcont hθ0 (hφ j)
      (hC' j) u
    obtain ⟨N₀, hN₀⟩ := hsym.exists_abs_coupledAt_sub_decoupledAt_le (Nat.succ_pos q) hθm hθc hA
      hθ0 ν hM hw hUc (hUb r u) hV (γ₀ := γ₀) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((hκ.eventually (eventually_ge_atTop N₀)).and (hc r))
    refine ⟨N₂, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, hsym.decoupledAt_eq hθjoint (lam N) w (fun j => (hUc j).measurable)
      hV.measurable (c N r)]
    exact (hN₀ (κ N) (hN₂ N hN).1 (lam N) (by simpa using hlam N) (c N r) (hN₂ N hN).2).trans_lt
      (half_lt_self hε)

/-- There is a map between two types which is injective as soon as there is an injective one. -/
theorem exists_injective_of_nonempty_embedding (α β : Type*) [Nonempty β] :
    ∃ f : α → β, Nonempty (α ↪ β) → Injective f := by
  by_cases h : Nonempty (α ↪ β)
  exacts [⟨h.some, fun _ => h.some.injective⟩,
    ⟨fun _ => Classical.arbitrary β, fun h' => (h h').elim⟩]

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
      ∫ z : ({I : {I : Finset (ι N) // I.card = q + 1} // ¬ Disjoint I.val {a N}} → ℕ × (ℕ → T)) ×
          ({J : Finset {j // j ∉ ({a N} : Finset (ι N))} // J.card = q + 1} → ℕ × (ℕ → T)),
        V (fun j => ∫ σ, φ j (σ (b N)) (σ (a N)) * exp (dilutedEnergy (q + 1) θ
            (fun I => if Disjoint I.val {a N} then 0
              else (glueDisorder (q + 1) {a N} z.2 z.1 I).1)
            (fun I => (glueDisorder (q + 1) {a N} z.2 z.1 I).2) σ)
          ∂cavityLaw (q + 1) θ (gaussianReal 0 w) {a N} (fun J => (z.2 J).1)
            (fun J => (z.2 J).2))
        ∂((Measure.pi fun _ : {I : {I : Finset (ι N) // I.card = q + 1} //
              ¬ Disjoint I.val {a N}} =>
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
          ¬ Disjoint I.val {a N}} * lam N)) atTop (𝓝 0) := by
  have hθjoint := measurable_uncurry_of_abs_sub_le hθm hA
  obtain ⟨M, hM0, hVb⟩ := hV.exists_abs_le_of_forall_abs_le |C|
  have hC' (j x y) : |φ j x y| ≤ |C| := (hC j x y).trans (le_abs_self C)
  have hκcard (N) : Fintype.card {j // j ∉ ({a N} : Finset (ι N))} = Fintype.card (ι N) - 1 := by
    simp [Fintype.card_subtype_compl]
  -- distinct sites, as soon as there are enough of them
  have hne (N) : Nonempty {j // j ∉ ({a N} : Finset (ι N))} := ⟨⟨b N, hb N⟩⟩
  choose c hc using fun N r => exists_injective_of_nonempty_embedding (Option (Fin r × Fin q))
    {j // j ∉ ({a N} : Finset (ι N))}
  have hcev (r) : ∀ᶠ N in atTop, Injective (c N r) := by
    filter_upwards [hcard.eventually_ge_atTop (Fintype.card (Option (Fin r × Fin q)) + 1)] with N hN
    exact hc N r (Function.Embedding.nonempty_of_card_le (by rw [hκcard]; omega))
  -- the Poisson means of the clouds and the rates of the smaller systems
  have hrate (N) : (Fintype.card {I : {I : Finset (ι N) // I.card = q + 1} //
      ¬ Disjoint I.val {a N}} : ℝ≥0) * lam N ≤ γ₀ :=
    (mul_le_mul_left (Nat.cast_le.2 (card_clause_not_disjoint_singleton_le (q + 1) (a N))) _).trans
      ((mul_comm _ _).le.trans (hlam N))
  have hlam' (N) : (lam N : ℝ) *
      ((Fintype.card {j // j ∉ ({a N} : Finset (ι N))} - 1).choose q : ℝ) ≤ (γ₀ : ℝ) := by
    refine le_trans ?_ (NNReal.coe_le_coe.2 (hlam N))
    rw [NNReal.coe_mul, NNReal.coe_natCast, hκcard]
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.2 (Nat.choose_le_choose q (Nat.sub_le _ _))) (NNReal.coe_nonneg _)
  have hκ := (tendsto_sub_atTop_nat 1).comp hcard
  have hlim := hsym.tendsto_integral_coupledAt_cloud_sub_decoupledAt hθm hθc hA hθ0 ν hM hw hφ hC
    hV (κ := fun N => {j // j ∉ ({a N} : Finset (ι N))})
    (by simpa only [hκcard, Function.comp_def] using hκ) lam hlam' (γ₁ := γ₀) hrate c hcev
    fun N _ _ => ⟨b N, hb N⟩
  -- the probability of the bad event is `O(1/N)`
  have hsum := ((tendsto_const_nhds (x := (((2 * q : ℕ) * γ₀ + γ₀ ^ 2 + (q ^ 2 : ℕ) * γ₀ ^ 2 :
    ℝ≥0) : ℝ)).div_atTop (tendsto_natCast_atTop_atTop.comp hκ)).const_mul (2 * M)).add hlim.norm
  rw [norm_zero, add_zero, mul_zero] at hsum
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [hcard.eventually (eventually_gt_atTop (q + 1))] with N hN
  have hWm (r : ℕ) (j : J) := measurable_integral_mul_exp_cloud (r := r) (q := q)
    (gaussianReal 0 w) hθjoint (hφ j).measurable
  have hWb (r : ℕ) (u : Fin r → T) (j : J) := abs_integral_mul_exp_cloud_le (q := q)
    (gaussianReal 0 w) hθ0 (hC' j) u
  rw [← integral_integral_sub_of_forall_norm_le (poissonMeasure _) (fun _ => Measure.pi fun _ => ν)
    (fun r => (measurable_coupledAt_param hθjoint w _ (hWm r) hV.measurable
      (c N r)).aestronglyMeasurable)
    (fun r => (measurable_decoupledAt_param hθjoint hθ0 w _ (hWm r) hV.measurable
      _).aestronglyMeasurable)
    (fun r u => abs_coupledAt_le (lam N) w (hWb r u) (abs_nonneg C) hM0 hVb _)
    (fun r u => abs_decoupledAt_le hθjoint hθ0 (lam N) w (hWb r u) (abs_nonneg C) hM0 hVb _)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ le_rfl)
  exact (hsym.abs_integral_cavity_sub_integral_coupledAt_cloud_le hθjoint hθ0 (lam N) w (ha N)
    (hb N) (fun j => (hφ j).measurable) (abs_nonneg C) hC' hV.measurable hM0 hVb (c N)
      (hc N)).trans (mul_le_mul_of_nonneg_left (measureReal_cloud_bad_le ν q (lam N) (a N) (b N)
        (by simpa using hb N) hq hN (hlam N)) (by positivity))

end SpinGlasses
