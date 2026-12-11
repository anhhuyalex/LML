/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Independence.PiDisjointBlocks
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
* `MeasureTheory.integral_integral_prod_mul_div_eq`: the ratio (6.85).
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

variable {ι X Y L : Type*} [Fintype ι] [MeasurableSpace X] [MeasurableSpace Y] [Fintype L]
  [Nonempty X]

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
  refine integral_prod_eq_prod_integral_pi_of_disjoint μ J hJ
    (fun l ρ => ∫ y, w l y * F l ρ y ∂η) (fun l => ?_) (fun l ρ ρ' h => ?_)
  · exact (hm l).stronglyMeasurable.integral_prod_right'.measurable
  · refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hFJ l ρ ρ' y h]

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

end MeasureTheory
