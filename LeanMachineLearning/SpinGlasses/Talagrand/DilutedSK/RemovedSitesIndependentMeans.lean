/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.RemovedSitesMagnetization
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BlockwiseProductRatio
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.HypercubeExpRatio
public import LeanMachineLearning.ForMathlib.Probability.UniformOn
public import LeanMachineLearning.ForMathlib.Probability.Distributions.SpinMeasure

/-!
# The magnetizations of the removed sites under independent cavity means

Talagrand's `w_ℓ` (6.82), `ℓ ∈ A` a removed site, is the ratio (6.77) with the Gibbs measure of the
smaller system replaced by the product measure `⟨·⟩_X` with the independent means `X_i`. Off the rare
event `Ω` the terms of the cavity weight `ℰ` split according to the removed site they read, with
pairwise disjoint blocks of the other sites; then `w_ℓ` is the same ratio with only the terms at `ℓ`
(Lemma 6.4.5, (6.85)), and it is Lipschitz in the means with the constants `2 S_j e^{2 S_j}` of
(6.57) (Lemma 6.3.3). Here the terms are indexed by the sigma type `j = (I, a)` of the clauses
meeting `A` and the indices below their counts, `lab j` is the removed site that term `j` reads
(`hlab`: the sites of `A` in the clause of `j` are all `lab j`), and the block of `j` is
`I ∖ A` (`Finset.subtype`). The hypotheses on `lab` hold off `Ω` (`removedSitesBad_blocks` gives the
disjointness; no clause with a term meets `A` twice).

## Main declarations

* `SpinGlasses.cavityRatio_pi_eq_one_site`: (6.85) for `cavityRatio` under a product measure.
* `SpinGlasses.cavityRatio_pi_spinMeasure_eq`: the same under the product of the spin laws with
  means `x`, as the ratio of exponential averages of `HypercubeExpRatio`.
* `SpinGlasses.abs_cavityRatio_pi_spinMeasure_sub_le`: Lemma 6.3.3 for one removed site.
* `SpinGlasses.sum_abs_cavityRatio_pi_spinMeasure_sub_le`: summed over the removed sites, the bound
  `∑_j 2 S_j e^{2 S_j} ∑_{i ∈ I_j} |x_i - y_i|` of the proof of Proposition 6.4.4.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Lemma 6.4.5 and the proof of
  Proposition 6.4.4, (6.82)–(6.91).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {ι T : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- The glued configuration read along a clause only depends on the outside configuration through
the block `I ∖ A` of the clause. -/
theorem glue_comp_orderEmbOfFin_congr {p : ℕ} (A : Finset ι) (I : Finset ι) (hI : I.card = p)
    {ρ ρ' : {j // j ∉ A} → ℤˣ} (ε : {j // ¬ j ∉ A} → ℤˣ)
    (h : ∀ i ∈ I.subtype (· ∉ A), ρ i = ρ' i) :
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, ε) ∘
        I.orderEmbOfFin hI =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ', ε) ∘
        I.orderEmbOfFin hI := by
  funext a
  simp only [Function.comp_apply]
  by_cases ha : I.orderEmbOfFin hI a ∈ A
  · rw [glue_apply_of_mem A ρ ε ha, glue_apply_of_mem A ρ' ε ha]
  · have h1 := piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => ℤˣ) (· ∉ A) ρ ε ⟨_, ha⟩
    have h2 := piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => ℤˣ) (· ∉ A) ρ' ε ⟨_, ha⟩
    simp only at h1 h2
    rw [h1, h2]
    exact h ⟨_, ha⟩ (Finset.mem_subtype.2 (Finset.orderEmbOfFin_mem _ _ a))

/-- **Lemma 6.4.5, (6.85), for `cavityRatio`.** Under a product measure `Measure.pi m` of
probability measures on the sites outside `A`, the cavity ratio of the removed site `ℓ` is the ratio
of the one-site averages with only the terms `j` with `lab j = ℓ`, evaluated at a single spin `y`
of `ℓ`. The blocks `I_j ∖ A` of terms with different labels are assumed pairwise disjoint. -/
theorem cavityRatio_pi_eq_one_site (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) {ℓ : ι} (hℓ : ℓ ∈ A)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (lab : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) →
      {j // ¬ j ∉ A})
    (hlab : ∀ j a, j.1.1.1.orderEmbOfFin j.1.1.2 a ∈ A → j.1.1.1.orderEmbOfFin j.1.1.2 a = lab j)
    (hdisj : ∀ j j', lab j ≠ lab j' → Disjoint (j.1.1.1.subtype (· ∉ A)) (j'.1.1.1.subtype (· ∉ A)))
    (m : {j // j ∉ A} → Measure ℤˣ) [∀ i, IsProbabilityMeasure (m i)] :
    cavityRatio p θ A hℓ r t (Measure.pi m) =
      (∫ ρ, ∫ y, ((y : ℤ) : ℝ) * exp (∑ j ∈ univ.filter (lab · = ⟨ℓ, not_not.2 hℓ⟩),
          θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm
            (ρ, fun _ => y) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))
        ∂(uniformOn (Set.univ : Set ℤˣ)) ∂Measure.pi m) /
      (∫ ρ, ∫ y, exp (∑ j ∈ univ.filter (lab · = ⟨ℓ, not_not.2 hℓ⟩),
          θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm
            (ρ, fun _ => y) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))
        ∂(uniformOn (Set.univ : Set ℤˣ)) ∂Measure.pi m) := by
  set η : Measure ℤˣ := uniformOn (Set.univ : Set ℤˣ) with hη
  set W : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) →
      ({j // j ∉ A} → ℤˣ) → ℤˣ → ℝ := fun j ρ y => θ (t j.1.1 j.2)
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm (ρ, fun _ => y) ∘
          j.1.1.1.orderEmbOfFin j.1.1.2) with hW
  have hterm : ∀ (ρ : {j // j ∉ A} → ℤˣ) (ε : {j // ¬ j ∉ A} → ℤˣ)
      (j : Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
      θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm
        (ρ, ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2) = W j ρ (ε (lab j)) := by
    intro ρ ε j
    simp only [hW]
    congr 1
    funext a
    simp only [Function.comp_apply]
    by_cases ha : j.1.1.1.orderEmbOfFin j.1.1.2 a ∈ A
    · rw [glue_apply_of_mem A ρ ε ha, glue_apply_of_mem A ρ (fun _ => ε (lab j)) ha]
      have hl : (⟨j.1.1.1.orderEmbOfFin j.1.1.2 a, not_not.2 ha⟩ : {j // ¬ j ∉ A}) = lab j :=
        Subtype.ext (hlab j a ha)
      rw [hl]
    · have h1 := piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => ℤˣ) (· ∉ A) ρ ε ⟨_, ha⟩
      have h2 := piEquivPiSubtypeProd_symm_comp_val (α := fun _ : ι => ℤˣ) (· ∉ A) ρ
        (fun _ => ε (lab j)) ⟨_, ha⟩
      simp only at h1 h2
      rw [h1, h2]
  have hWB : ∀ j ρ ρ' y, (∀ i ∈ j.1.1.1.subtype (· ∉ A), ρ i = ρ' i) → W j ρ y = W j ρ' y := by
    intro j ρ ρ' y hρ
    simp only [hW]
    rw [glue_comp_orderEmbOfFin_congr A _ j.1.1.2 _ hρ]
  have key := integral_integral_mul_exp_sum_div_eq (μ := m) η lab
    (fun j => j.1.1.1.subtype (· ∉ A)) hdisj W (fun j => measurable_of_finite _)
    (S := fun j => Sθ (t j.1.1 j.2)) (fun j ρ y => hθ _ _) hWB
    (s := fun y : ℤˣ => ((y : ℤ) : ℝ)) (measurable_of_finite _) ⟨ℓ, not_not.2 hℓ⟩
  simp only [cavityRatio, dilutedEnergy_cavity_eq_sum_terms, hterm]
  exact key

/-- **(6.85) with prescribed means.** For `|x i| ≤ 1`, the cavity ratio under the product of the
spin laws with means `x` is the ratio of the exponential averages
`∑_σ ∏_i (1 + x_i σ_i) / 2 ∑_y y exp E σ y` and `∑_σ ∏_i (1 + x_i σ_i) / 2 ∑_y exp E σ y` of
`HypercubeExpRatio`, with `E` the sum over the terms at `ℓ`. -/
theorem cavityRatio_pi_spinMeasure_eq (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) {ℓ : ι} (hℓ : ℓ ∈ A)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (lab : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) →
      {j // ¬ j ∉ A})
    (hlab : ∀ j a, j.1.1.1.orderEmbOfFin j.1.1.2 a ∈ A → j.1.1.1.orderEmbOfFin j.1.1.2 a = lab j)
    (hdisj : ∀ j j', lab j ≠ lab j' → Disjoint (j.1.1.1.subtype (· ∉ A)) (j'.1.1.1.subtype (· ∉ A)))
    {x : {j // j ∉ A} → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    cavityRatio p θ A hℓ r t (Measure.pi fun i => spinMeasure (x i)) =
      (∑ ρ : {j // j ∉ A} → ℤˣ, (∏ i, (1 + x i * ((ρ i : ℤ) : ℝ)) / 2) *
          ∑ y : ℤˣ, ((y : ℤ) : ℝ) * exp (∑ j ∈ univ.filter (lab · = ⟨ℓ, not_not.2 hℓ⟩),
            θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ)
              (· ∉ A)).symm (ρ, fun _ => y) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))) /
        (∑ ρ : {j // j ∉ A} → ℤˣ, (∏ i, (1 + x i * ((ρ i : ℤ) : ℝ)) / 2) *
          ∑ y : ℤˣ, exp (∑ j ∈ univ.filter (lab · = ⟨ℓ, not_not.2 hℓ⟩),
            θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ)
              (· ∉ A)).symm (ρ, fun _ => y) ∘ j.1.1.1.orderEmbOfFin j.1.1.2))) := by
  have := fun i => isProbabilityMeasure_spinMeasure (hx i)
  rw [cavityRatio_pi_eq_one_site p θ hθ A hℓ r t lab hlab hdisj]
  simp only [integral_pi_spinMeasure hx, integral_units_uniformOn_eq, smul_eq_mul,
    sum_units_int]
  simp only [mul_left_comm _ (2⁻¹ : ℝ), ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (by norm_num)

/-- **Lemma 6.3.3 for the removed site `ℓ`** (the one-site ratio of (6.82) is Lipschitz in the
means). If the blocks `I_j ∖ A` of the terms are pairwise disjoint, the cavity ratios of `ℓ` under
the product of the spin laws with means `x` and with means `y` differ by at most
`∑_{j at ℓ} 2 S_j e^{2 S_j} ∑_{i ∈ I_j ∖ A} |x_i - y_i|`. -/
theorem abs_cavityRatio_pi_spinMeasure_sub_le (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι) {ℓ : ι} (hℓ : ℓ ∈ A)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (lab : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) →
      {j // ¬ j ∉ A})
    (hlab : ∀ j a, j.1.1.1.orderEmbOfFin j.1.1.2 a ∈ A → j.1.1.1.orderEmbOfFin j.1.1.2 a = lab j)
    (hdisj : Pairwise (Function.onFun Disjoint fun j : (Σ I :
      {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) =>
        j.1.1.1.subtype (· ∉ A)))
    {x y : {j // j ∉ A} → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    |cavityRatio p θ A hℓ r t (Measure.pi fun i => spinMeasure (x i)) -
        cavityRatio p θ A hℓ r t (Measure.pi fun i => spinMeasure (y i))| ≤
      ∑ j ∈ univ.filter (lab · = ⟨ℓ, not_not.2 hℓ⟩),
        2 * Sθ (t j.1.1 j.2) * exp (2 * Sθ (t j.1.1 j.2)) *
          ∑ i ∈ j.1.1.1.subtype (· ∉ A), |x i - y i| := by
  have hdisj' : ∀ j j', lab j ≠ lab j' →
      Disjoint (j.1.1.1.subtype (· ∉ A)) (j'.1.1.1.subtype (· ∉ A)) := fun j j' h =>
    hdisj fun hjj' => h (by rw [hjj'])
  rw [cavityRatio_pi_spinMeasure_eq p θ hθ A hℓ r t lab hlab hdisj' hx,
    cavityRatio_pi_spinMeasure_eq p θ hθ A hℓ r t lab hlab hdisj' hy]
  set F := univ.filter (lab · = ⟨ℓ, not_not.2 hℓ⟩) with hF
  set B : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) →
      Finset {j // j ∉ A} := fun j => j.1.1.1.subtype (· ∉ A) with hB
  set E : ({j // j ∉ A} → ℤˣ) → ℤˣ → ℝ := fun ρ y => ∑ j ∈ F,
    θ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ) (· ∉ A)).symm
      (ρ, fun _ => y) ∘ j.1.1.1.orderEmbOfFin j.1.1.2) with hE
  set o : {j // j ∉ A} → ℝ := fun i => ∑ j ∈ F, if i ∈ B j then 2 * Sθ (t j.1.1 j.2) else 0
    with ho
  have hS0 : ∀ j ∈ F, 0 ≤ Sθ (t j.1.1 j.2) := fun j _ => (abs_nonneg _).trans (hθ _ fun _ => 1)
  have hosc : ∀ i η a b ε, |E (Function.update η i a) ε - E (Function.update η i b) ε| ≤ o i := by
    intro i η a b ε
    simp only [hE, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    by_cases hi : i ∈ B j
    · simp only [hi, ↓reduceIte]
      refine (abs_sub _ _).trans ?_
      linarith [hθ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ)
        (· ∉ A)).symm (Function.update η i a, fun _ => ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2),
        hθ (t j.1.1 j.2) ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℤˣ)
        (· ∉ A)).symm (Function.update η i b, fun _ => ε) ∘ j.1.1.1.orderEmbOfFin j.1.1.2)]
    · simp only [hi, ↓reduceIte]
      rw [glue_comp_orderEmbOfFin_congr A _ j.1.1.2 (ρ' := Function.update η i b) _
        (fun i' hi' => by
          have : i' ≠ i := fun h => hi (h ▸ hi')
          rw [Function.update_of_ne this, Function.update_of_ne this]), sub_self, abs_zero]
  have key := abs_div_sum_prod_sum_mul_exp_sub_le (κ := ℤˣ) (w := fun ε => ((ε : ℤ) : ℝ))
    (fun ε => by rcases Int.units_eq_one_or ε with h | h <;> simp [h]) (E := E) (o := o)
    hosc hx hy
  refine key.trans ?_
  have hoi : ∀ i, o i * exp (o i) = ∑ j ∈ F, if i ∈ B j then
      2 * Sθ (t j.1.1 j.2) * exp (2 * Sθ (t j.1.1 j.2)) else 0 := by
    intro i
    by_cases h : ∃ j ∈ F, i ∈ B j
    · obtain ⟨j₀, hj₀, hij₀⟩ := h
      have hone : ∀ j ∈ F, j ≠ j₀ → i ∉ B j := fun j _ hne hi =>
        Finset.disjoint_left.1 (hdisj hne) hi hij₀
      simp only [ho]
      rw [Finset.sum_eq_single_of_mem j₀ hj₀ (fun j hj hne => by simp [hone j hj hne]),
        Finset.sum_eq_single_of_mem j₀ hj₀ (fun j hj hne => by simp [hone j hj hne])]
      simp [hij₀]
    · push Not at h
      simp only [ho]
      rw [Finset.sum_eq_zero (fun j hj => by simp [h j hj]),
        Finset.sum_eq_zero (fun j hj => by simp [h j hj])]
      simp
  simp only [hoi, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

/-- **The sum over the removed sites** of the bound of `abs_cavityRatio_pi_spinMeasure_sub_le`:
each term `j` is at exactly one removed site, so the total is
`∑_j 2 S_j e^{2 S_j} ∑_{i ∈ I_j ∖ A} |x_i - y_i|` (the displayed bound before (6.91)). -/
theorem sum_abs_cavityRatio_pi_spinMeasure_sub_le (p : ℕ) (θ : T → (Fin p → ℤˣ) → ℝ)
    {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t) (A : Finset ι)
    (r : {I : Finset ι // I.card = p} → ℕ) (t : {I : Finset ι // I.card = p} → ℕ → T)
    (lab : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) →
      {j // ¬ j ∉ A})
    (hlab : ∀ j a, j.1.1.1.orderEmbOfFin j.1.1.2 a ∈ A → j.1.1.1.orderEmbOfFin j.1.1.2 a = lab j)
    (hdisj : Pairwise (Function.onFun Disjoint fun j : (Σ I :
      {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)) =>
        j.1.1.1.subtype (· ∉ A)))
    {x y : {j // j ∉ A} → ℝ} (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1) :
    ∑ ℓ : {j // ¬ j ∉ A},
        |cavityRatio p θ A (not_not.1 ℓ.2) r t (Measure.pi fun i => spinMeasure (x i)) -
          cavityRatio p θ A (not_not.1 ℓ.2) r t (Measure.pi fun i => spinMeasure (y i))| ≤
      ∑ j : (Σ I : {I : {I : Finset ι // I.card = p} // ¬ Disjoint I.1 A}, Fin (r I.1)),
        2 * Sθ (t j.1.1 j.2) * exp (2 * Sθ (t j.1.1 j.2)) *
          ∑ i ∈ j.1.1.1.subtype (· ∉ A), |x i - y i| := by
  calc _ ≤ ∑ ℓ : {j // ¬ j ∉ A}, ∑ j ∈ univ.filter (lab · = ℓ),
        2 * Sθ (t j.1.1 j.2) * exp (2 * Sθ (t j.1.1 j.2)) *
          ∑ i ∈ j.1.1.1.subtype (· ∉ A), |x i - y i| :=
        Finset.sum_le_sum fun ℓ _ => abs_cavityRatio_pi_spinMeasure_sub_le p θ hθ A
          (not_not.1 ℓ.2) r t lab hlab hdisj hx hy
    _ = _ := Finset.sum_fiberwise univ lab _

end SpinGlasses
