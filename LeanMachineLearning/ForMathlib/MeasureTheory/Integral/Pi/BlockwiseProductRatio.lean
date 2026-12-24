/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiDisjointSupports
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The ratio of a product of block weights does not see the other blocks

Talagrand's Lemma 6.4.5, (6.85): if the Boltzmann weight is a product `∏_ℓ 𝓔_ℓ(ρ, ε_ℓ)` of
factors, the `ℓ`-th of which depends on the spin `ε_ℓ` of one removed site and on the spins `ρ_i`,
`i ∈ J_ℓ`, of a block `J_ℓ` of the other sites, and the blocks are pairwise disjoint, then under a
product measure for `ρ` and a product measure for `ε` the average of `s(ε_{ℓ₀})` is the same as if
only the factor `ℓ₀` were present.

* `MeasureTheory.integral_integral_prod_pi_eq_prod_integral`: the average over `ρ` and `ε` of the
  product is the product over `ℓ` of the averages of the factors (6.88)–(6.89);
* `MeasureTheory.integral_integral_prod_mul_div_eq`: the ratio (6.85);
* `MeasureTheory.integral_integral_mul_exp_sum_div_eq`: the same for an exponential of a sum of
  terms grouped by the removed site they read.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {ι X Y L : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y] [Fintype L]
  [Nonempty X]

omit [Nonempty X] in
/-- **(6.88)–(6.89).** For a product measure `Measure.pi μ` on `ρ`, a probability `η` on the spin
`y`, weights `w l y` and `F l ρ y` of which `F l` depends on `ρ` only through the block `J l`
(blocks pairwise disjoint), the average over `ρ` and `ε ~ η^L` of `∏_l w_l(ε_l) F_l(ρ, ε_l)` is the
product over `l` of the averages `∫∫ w_l F_l`. Only measurability is needed. -/
theorem integral_integral_prod_pi_eq_prod_integral (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (η : Measure Y) [IsProbabilityMeasure η]
    (J : L → Finset ι) (hJ : Pairwise (Function.onFun Disjoint J)) (w : L → Y → ℝ)
    (F : L → (ι → X) → Y → ℝ) (hm : ∀ l, Measurable fun p : (ι → X) × Y => w l p.2 * F l p.1 p.2)
    (hFJ : ∀ l ρ ρ' y, (∀ i ∈ J l, ρ i = ρ' i) → F l ρ y = F l ρ' y) :
    ∫ ρ, ∫ ε, ∏ l, (w l (ε l) * F l ρ (ε l)) ∂(Measure.pi fun _ : L => η) ∂Measure.pi μ =
      ∏ l, ∫ ρ, ∫ y, w l y * F l ρ y ∂η ∂Measure.pi μ := by
  classical
  have h1 : ∀ ρ, ∫ ε, ∏ l, (w l (ε l) * F l ρ (ε l)) ∂(Measure.pi fun _ : L => η) =
      ∏ l, ∫ y, w l y * F l ρ y ∂η := fun ρ =>
    integral_fintype_prod_eq_prod (μ := fun _ : L => η) (fun l y => w l y * F l ρ y)
  simp only [h1]
  refine integral_pi_prod_of_disjoint_supports μ J (fun l ρ => ∫ y, w l y * F l ρ y ∂η)
    Finset.univ (fun _ _ _ _ h => hJ h) (fun l _ => ?_) (fun l _ ρ ρ' h => ?_)
  · exact (hm l).stronglyMeasurable.integral_prod_right'.measurable
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hFJ l ρ ρ' y h]

omit [Nonempty X] in
/-- **(6.85).** Under the hypotheses of `integral_integral_prod_pi_eq_prod_integral`, with positive
bounded weights `c ≤ F l ρ y ≤ C` and a bounded measurable observable `s` of one spin `ε l₀`, the
ratio of the averages of `s(ε_{l₀}) ∏_l F_l` and of `∏_l F_l` over `ρ ~ Measure.pi μ` and
`ε ~ η^L` equals the ratio of the averages of `s F_{l₀}` and of `F_{l₀}` alone. -/
theorem integral_integral_prod_mul_div_eq (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (η : Measure Y) [IsProbabilityMeasure η]
    (J : L → Finset ι) (hJ : Pairwise (Function.onFun Disjoint J)) (F : L → (ι → X) → Y → ℝ)
    (hF : ∀ l, Measurable (Function.uncurry (F l))) {c C : ℝ} (hc : 0 < c)
    (hFb : ∀ l ρ y, c ≤ F l ρ y ∧ F l ρ y ≤ C)
    (hFJ : ∀ l ρ ρ' y, (∀ i ∈ J l, ρ i = ρ' i) → F l ρ y = F l ρ' y) {s : Y → ℝ}
    (hs : Measurable s) (l₀ : L) :
    (∫ ρ, ∫ ε, s (ε l₀) * ∏ l, F l ρ (ε l) ∂(Measure.pi fun _ : L => η) ∂Measure.pi μ) /
        (∫ ρ, ∫ ε, ∏ l, F l ρ (ε l) ∂(Measure.pi fun _ : L => η) ∂Measure.pi μ) =
      (∫ ρ, ∫ y, s y * F l₀ ρ y ∂η ∂Measure.pi μ) / (∫ ρ, ∫ y, F l₀ ρ y ∂η ∂Measure.pi μ) := by
  classical
  set w : L → Y → ℝ := fun l y => if l = l₀ then s y else 1 with hw
  have hnum : ∀ (ρ : ι → X) (ε : L → Y),
      s (ε l₀) * ∏ l, F l ρ (ε l) = ∏ l, (w l (ε l) * F l ρ (ε l)) := by
    intro ρ ε
    rw [Finset.prod_mul_distrib, mul_comm (s _)]
    simp only [hw, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]
  have hden : ∀ (ρ : ι → X) (ε : L → Y),
      ∏ l, F l ρ (ε l) = ∏ l, ((fun _ _ => (1 : ℝ)) l (ε l) * F l ρ (ε l)) := by
    intro ρ ε; simp
  simp only [hnum]
  simp only [hden]
  have hmeas : ∀ (u : L → Y → ℝ), (∀ l, Measurable (u l)) →
      ∀ l, Measurable fun p : (ι → X) × Y => u l p.2 * F l p.1 p.2 := fun u hu l =>
    ((hu l).comp measurable_snd).mul (hF l)
  have hws : ∀ l, Measurable (w l) := fun l => by
    by_cases h : l = l₀
    · simp [hw, h, hs]
    · simp [hw, h]
  rw [integral_integral_prod_pi_eq_prod_integral μ η J hJ w F (hmeas w hws) hFJ,
    integral_integral_prod_pi_eq_prod_integral μ η J hJ (fun _ _ => 1) F
      (hmeas _ fun _ => measurable_const) hFJ]
  -- the factors `l ≠ l₀` agree
  set a : L → ℝ := fun l => ∫ ρ, ∫ y, w l y * F l ρ y ∂η ∂Measure.pi μ
  set b : L → ℝ := fun l => ∫ ρ, ∫ y, 1 * F l ρ y ∂η ∂Measure.pi μ
  have hab : ∀ l ≠ l₀, a l = b l := fun l hl => by simp [a, b, hw, hl]
  have hbpos : ∀ l, 0 < b l := by
    intro l
    have hint : ∀ ρ, Integrable (fun y => F l ρ y) η := fun ρ =>
      Integrable.of_bound (hF l |>.comp (measurable_prodMk_left (x := ρ))).aestronglyMeasurable C
        (ae_of_all _ fun y => by
          rw [Real.norm_eq_abs, abs_of_pos (hc.trans_le (hFb l ρ y).1)]; exact (hFb l ρ y).2)
    have h1 : ∀ ρ, c ≤ ∫ y, 1 * F l ρ y ∂η := fun ρ => by
      simp only [one_mul]
      have := integral_mono (integrable_const c) (hint ρ) fun y => (hFb l ρ y).1
      simpa using this
    have hI : Integrable (fun ρ => ∫ y, 1 * F l ρ y ∂η) (Measure.pi μ) := by
      refine Integrable.of_bound ((hmeas _ (fun _ => measurable_const) l).stronglyMeasurable
        |>.integral_prod_right').aestronglyMeasurable C (ae_of_all _ fun ρ => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hc.trans_le (h1 ρ))]
      simp only [one_mul]
      have := integral_mono (hint ρ) (integrable_const C) fun y => (hFb l ρ y).2
      simpa using this
    have := integral_mono (integrable_const c) hI h1
    exact lt_of_lt_of_le hc
      (by simpa only [b, one_mul, integral_const, probReal_univ, one_smul] using this)
  have hR : ∏ l ∈ Finset.univ.erase l₀, b l ≠ 0 :=
    (Finset.prod_pos fun l _ => hbpos l).ne'
  rw [← Finset.mul_prod_erase Finset.univ a (Finset.mem_univ l₀),
    ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ l₀),
    Finset.prod_congr rfl fun l hl => hab l (Finset.ne_of_mem_erase hl),
    mul_div_mul_right _ _ hR]
  simp [a, b, hw]

section GroupedTerms

variable {T : Type*} [Fintype T] [DecidableEq L]

/-- **(6.85) for a sum over terms grouped by their removed site.** A finite family of terms `j`
carries a label `lab j` (the removed site whose spin `ε (lab j)` it reads), a block `B j` of the
other sites and a bounded measurable weight `W j ρ y` that depends on `ρ` only through `B j`; terms
with different labels have disjoint blocks. Then under `ρ ~ Measure.pi μ` and `ε ~ η^L` the ratio of
the averages of `s (ε l₀) exp ∑_j W j ρ (ε (lab j))` and `exp ∑_j W j ρ (ε (lab j))` equals the
same ratio for the terms with label `l₀` alone, a single spin `y`. This is
`integral_integral_prod_mul_div_eq` for the factors `F l = exp ∑_{lab j = l} W j`, after grouping
the sum over `j` by label (`Finset.sum_fiberwise`). -/
theorem integral_integral_mul_exp_sum_div_eq (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (η : Measure Y) [IsProbabilityMeasure η]
    (lab : T → L) (B : T → Finset ι) (hB : ∀ j j', lab j ≠ lab j' → Disjoint (B j) (B j'))
    (W : T → (ι → X) → Y → ℝ) (hW : ∀ j, Measurable (Function.uncurry (W j))) {S : T → ℝ}
    (hS : ∀ j ρ y, |W j ρ y| ≤ S j)
    (hWB : ∀ j ρ ρ' y, (∀ i ∈ B j, ρ i = ρ' i) → W j ρ y = W j ρ' y) {s : Y → ℝ}
    (hs : Measurable s) (l₀ : L) :
    (∫ ρ, ∫ ε, s (ε l₀) * Real.exp (∑ j, W j ρ (ε (lab j)))
        ∂(Measure.pi fun _ : L => η) ∂Measure.pi μ) /
      (∫ ρ, ∫ ε, Real.exp (∑ j, W j ρ (ε (lab j))) ∂(Measure.pi fun _ : L => η) ∂Measure.pi μ) =
    (∫ ρ, ∫ y, s y * Real.exp (∑ j ∈ Finset.univ.filter (lab · = l₀), W j ρ y) ∂η ∂Measure.pi μ) /
      (∫ ρ, ∫ y, Real.exp (∑ j ∈ Finset.univ.filter (lab · = l₀), W j ρ y) ∂η ∂Measure.pi μ) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ : Nonempty Y := nonempty_of_isProbabilityMeasure η
  have hS0 : ∀ j, 0 ≤ S j := fun j => (abs_nonneg _).trans (hS j (fun _ => x₀) y₀)
  set F : L → (ι → X) → Y → ℝ := fun l ρ y =>
    Real.exp (∑ j ∈ Finset.univ.filter (lab · = l), W j ρ y) with hF
  have hprod : ∀ (ρ : ι → X) (ε : L → Y), ∏ l, F l ρ (ε l) = Real.exp (∑ j, W j ρ (ε (lab j))) := by
    intro ρ ε
    simp only [hF, ← Real.exp_sum]
    congr 1
    rw [← Finset.sum_fiberwise Finset.univ lab (fun j => W j ρ (ε (lab j)))]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  have hbound : ∀ l ρ y, Real.exp (-∑ j, S j) ≤ F l ρ y ∧ F l ρ y ≤ Real.exp (∑ j, S j) := by
    intro l ρ y
    have h1 : |∑ j ∈ Finset.univ.filter (lab · = l), W j ρ y| ≤ ∑ j, S j :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun j _ => hS j ρ y).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ => hS0 j))
    exact ⟨Real.exp_le_exp.2 (neg_le_of_abs_le h1), Real.exp_le_exp.2 (le_of_abs_le h1)⟩
  have hFm : ∀ l, Measurable (Function.uncurry (F l)) := fun l =>
    Real.measurable_exp.comp (Finset.measurable_sum _ fun j _ => hW j)
  have key := integral_integral_prod_mul_div_eq μ η
    (fun l => Finset.univ.filter fun i => ∃ j, lab j = l ∧ i ∈ B j) (fun l l' hll' => by
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hi hi'
      obtain ⟨j, hj, hij⟩ := (Finset.mem_filter.1 hi).2
      obtain ⟨j', hj', hij'⟩ := (Finset.mem_filter.1 hi').2
      exact Finset.disjoint_left.1 (hB j j' (by rw [hj, hj']; exact hll')) hij hij') F hFm
    (c := Real.exp (-∑ j, S j)) (C := Real.exp (∑ j, S j)) (Real.exp_pos _)
    (fun l ρ y => hbound l ρ y) (fun l ρ ρ' y h => by
      simp only [hF]
      congr 1
      refine Finset.sum_congr rfl fun j hj => hWB j ρ ρ' y fun i hi => h i ?_
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, j, (Finset.mem_filter.1 hj).2, hi⟩) hs l₀
  simp only [hprod] at key
  exact key

end GroupedTerms

end MeasureTheory
