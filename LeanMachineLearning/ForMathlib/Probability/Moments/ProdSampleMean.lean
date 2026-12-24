/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Concentration
public import TauCeti.Probability.Moments.Sample.Mean

/-!
# Products of independent sample means

For a family of samples, independent within and across blocks, the product over blocks of the
sample means of `f` has exact first and second moments, and it concentrates as soon as the sum of
the inverse block sizes is small. The number of blocks may grow with the block sizes.

## Main results

* `ProbabilityTheory.integral_prod_sampleMean`, `integral_prod_sampleMean_sq`: the two moments.
* `ProbabilityTheory.tendsto_dirac_mul_prod_sampleMean`: if `∫ f = 1` and `∑ 1 / n_k → 0`, then
  `c` times the product tends in law to the limit of `c`.

## References

* No source found for this form. It is the concentration step behind the large-width limit of deep
  networks (J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural
  networks*, PhD thesis, Harvard University, 2024, §2.4.3, at fixed depth).
-/

public section

open MeasureTheory Filter
open scoped Topology

namespace ProbabilityTheory

variable {α κ : Type*} [MeasurableSpace α] [Fintype κ] {ι : κ → Type*} [∀ k, Fintype (ι k)]
  {ν : Measure α} [IsProbabilityMeasure ν] {f : α → ℝ}

/-- The first two moments of one sample mean. -/
private lemma integral_sampleMean {β : Type*} [Fintype β] [Nonempty β] (hf : MemLp f 2 ν) :
    ∫ z, (Fintype.card β : ℝ)⁻¹ * ∑ i, f (z i) ∂Measure.pi (fun _ : β => ν) = ∫ x, f x ∂ν ∧
    ∫ z, ((Fintype.card β : ℝ)⁻¹ * ∑ i, f (z i)) ^ 2 ∂Measure.pi (fun _ : β => ν) =
      (∫ x, f x ∂ν) ^ 2 + variance f ν / Fintype.card β ∧
    MemLp (fun z => (Fintype.card β : ℝ)⁻¹ * ∑ i, f (z i)) 2 (Measure.pi fun _ : β => ν) := by
  have hmean := TauCeti.integral_finiteMean_pi (ι := β) (hf.integrable one_le_two)
  have hvar := TauCeti.variance_finiteMean_pi (ι := β) hf
  have hmem := MemLp.finiteMean_pi (ι := β) hf
  simp only [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul] at hmean hvar hmem
  refine ⟨hmean, ?_, hmem⟩
  have h := variance_eq_sub hmem
  simp only [Pi.pow_apply] at h
  rw [hvar, hmean] at h
  rw [div_eq_inv_mul]
  linarith

/-- The product over blocks of the sample means has mean `(∫ f) ^ (number of blocks)`. -/
theorem integral_prod_sampleMean [∀ k, Nonempty (ι k)] (hf : MemLp f 2 ν) :
    ∫ h, ∏ k, (Fintype.card (ι k) : ℝ)⁻¹ * ∑ i, f (h k i)
        ∂(Measure.pi fun k => Measure.pi fun _ : ι k => ν) =
      (∫ x, f x ∂ν) ^ Fintype.card κ := by
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun (k : κ) (z : ι k → α) => (Fintype.card (ι k) : ℝ)⁻¹ * ∑ i, f (z i))]
  simp_rw [fun k => (integral_sampleMean (β := ι k) hf).1]
  rw [Finset.prod_const, Finset.card_univ]

/-- The second moment of the product over blocks of the sample means. -/
theorem integral_prod_sampleMean_sq [∀ k, Nonempty (ι k)] (hf : MemLp f 2 ν) :
    ∫ h, (∏ k, (Fintype.card (ι k) : ℝ)⁻¹ * ∑ i, f (h k i)) ^ 2
        ∂(Measure.pi fun k => Measure.pi fun _ : ι k => ν) =
      ∏ k, ((∫ x, f x ∂ν) ^ 2 + variance f ν / Fintype.card (ι k)) := by
  simp_rw [← Finset.prod_pow]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun (k : κ) (z : ι k → α) => ((Fintype.card (ι k) : ℝ)⁻¹ * ∑ i, f (z i)) ^ 2)]
  exact Finset.prod_congr rfl fun k _ => (integral_sampleMean (β := ι k) hf).2.1

/-- The product over blocks of the sample means is square integrable. -/
theorem memLp_prod_sampleMean [∀ k, Nonempty (ι k)] (hf : MemLp f 2 ν)
    (hfm : Measurable f) :
    MemLp (fun h => ∏ k, (Fintype.card (ι k) : ℝ)⁻¹ * ∑ i, f (h k i)) 2
      (Measure.pi fun k => Measure.pi fun _ : ι k => ν) := by
  refine (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).2 ?_
  simp_rw [← Finset.prod_pow]
  exact Integrable.fintype_prod_dep fun k => (integral_sampleMean (β := ι k) hf).2.2.integrable_sq

/-- **Concentration of a product of sample means.** Let `∫ f = 1`, let eventually every block be
nonempty, and let the sum of the inverse block sizes tend to `0`. If `c a → v`, then the law of
`c a` times the product of the sample means tends to the Dirac mass at `v`. -/
theorem tendsto_dirac_mul_prod_sampleMean {A : Type*} {l : Filter A} {κ : A → Type*}
    [∀ a, Fintype (κ a)] {ι : ∀ a, κ a → Type*} [∀ a k, Fintype (ι a k)] (hf : MemLp f 2 ν)
    (hfm : Measurable f) (h1 : ∫ x, f x ∂ν = 1) {c : A → ℝ} {v : ℝ}
    (hne : ∀ᶠ a in l, ∀ k, Nonempty (ι a k))
    (hsum : Tendsto (fun a => ∑ k, (Fintype.card (ι a k) : ℝ)⁻¹) l (𝓝 0))
    (hc : Tendsto c l (𝓝 v)) (ρ : A → ProbabilityMeasure ℝ)
    (hρ : ∀ a, (ρ a : Measure ℝ) =
      (Measure.pi fun k => Measure.pi fun _ : ι a k => ν).map
        fun h => c a * ∏ k, (Fintype.card (ι a k) : ℝ)⁻¹ * ∑ i, f (h k i)) :
    Tendsto ρ l (𝓝 ⟨Measure.dirac v, inferInstance⟩) := by
  have hV : ∀ a, Measurable fun h : (k : κ a) → ι a k → α =>
      c a * ∏ k, (Fintype.card (ι a k) : ℝ)⁻¹ * ∑ i, f (h k i) := fun a => by fun_prop
  have hM : Tendsto (fun a => ∏ k, (1 + variance f ν / Fintype.card (ι a k))) l (𝓝 1) := by
    have hτ := variance_nonneg f ν
    have hup : Tendsto (fun a => Real.exp (variance f ν * ∑ k, (Fintype.card (ι a k) : ℝ)⁻¹))
        l (𝓝 1) := by
      simpa using (hsum.const_mul (variance f ν)).rexp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun a => ?_)
      fun a => ?_
    · exact Finset.one_le_prod₀ fun k _ => le_add_of_nonneg_right (by positivity)
    · rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun k _ => by positivity) fun k _ => ?_
      rw [add_comm, ← div_eq_mul_inv]
      exact Real.add_one_le_exp _
  refine ProbabilityMeasure.tendsto_dirac_of_eventually_integral_dist_sq_tendsto_zero ?_ ?_
  · filter_upwards [hne] with a ha
    rw [hρ]
    refine (memLp_map_measure_iff (by fun_prop) (hV a).aemeasurable).2 ?_
    simp only [Function.comp_def, Real.dist_eq, ← Real.norm_eq_abs]
    exact (((memLp_prod_sampleMean hf hfm).const_mul _).sub (memLp_const _)).norm
  · have hlim : Tendsto (fun a => c a ^ 2 * (∏ k, (1 + variance f ν / Fintype.card (ι a k)))
        - 2 * c a * v + v ^ 2) l (𝓝 0) := by
      have := (((hc.pow 2).mul hM).sub ((hc.const_mul 2).mul_const v)).add_const (v ^ 2)
      convert this using 2
      ring
    refine hlim.congr' ?_
    filter_upwards [hne] with a ha
    have hP := memLp_prod_sampleMean (ι := ι a) hf hfm
    have e1 := integral_prod_sampleMean (ι := ι a) hf
    have e2 := integral_prod_sampleMean_sq (ι := ι a) hf
    simp only [h1, one_pow] at e1 e2
    rw [hρ, integral_map (hV a).aemeasurable (by fun_prop)]
    simp only [Real.dist_eq, sq_abs]
    have hexp : ∀ P : ℝ, (c a * P - v) ^ 2 = c a ^ 2 * P ^ 2 - 2 * c a * v * P + v ^ 2 :=
      fun P => by ring
    simp_rw [hexp]
    have i1 := (hP.integrable one_le_two).const_mul (2 * c a * v)
    have i2 := hP.integrable_sq.const_mul (c a ^ 2)
    have i3 := i2.sub' i1
    rw [integral_add i3 (integrable_const _), integral_sub i2 i1, integral_const_mul,
      integral_const_mul, e1, e2]
    simp

end ProbabilityTheory
