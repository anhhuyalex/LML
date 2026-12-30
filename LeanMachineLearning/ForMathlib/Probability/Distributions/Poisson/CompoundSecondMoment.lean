/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Second moment of a compound Poisson sum

For `(n, t) ~ Po(lam) ⊗ ν^{⊗ℕ}` and a measurable `b`, `E (∑_{k < n} b (t k))² ≤ (lam + lam²) E b²`
(`lintegral_ofReal_sq_sum_range_poisson_infinitePi_le`, as lower integrals so that no integrability
is needed): by Cauchy--Schwarz `(∑_{k < n} b_k)² ≤ n ∑_{k < n} b_k²`, and `E n² = lam + lam²`.
This is the bound on the energy of one clause (Talagrand's (6.191), `E ⟨H'_{m+1}(σ)²⟩ ≤ K`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]

/-- **Second moment of a compound Poisson sum, single block.** For `(n, t) ~ Po(lam) ⊗ ν^{⊗ℕ}`
and a measurable `b`, `E (∑_{k < n} b (t k))² ≤ (lam + lam²) E b²` (as lower integrals). -/
theorem lintegral_ofReal_sq_sum_range_poisson_infinitePi_le {b : T → ℝ} (hb : Measurable b)
    (lam : ℝ≥0) :
    ∫⁻ z : ℕ × (ℕ → T), ENNReal.ofReal ((∑ k ∈ range z.1, b (z.2 k)) ^ 2)
        ∂(poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) ≤
      ENNReal.ofReal ((lam : ℝ) + (lam : ℝ) ^ 2) * ∫⁻ y, ENNReal.ofReal (b y ^ 2) ∂ν := by
  set m : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (b y ^ 2) ∂ν with hm
  set Pn : Measure (ℕ → T) := Measure.infinitePi fun _ : ℕ => ν with hPn
  have hcoord : ∀ k : ℕ, ∫⁻ t, ENNReal.ofReal (b (t k) ^ 2) ∂Pn = m := fun k => by
    have := lintegral_map (μ := Pn) (f := fun y => ENNReal.ofReal (b y ^ 2))
      (by fun_prop : Measurable fun y => ENNReal.ofReal (b y ^ 2)) (measurable_pi_apply k)
    rw [hPn, Measure.infinitePi_map_eval] at this
    exact this.symm
  have hmeas : Measurable fun z : ℕ × (ℕ → T) =>
      ENNReal.ofReal ((∑ k ∈ range z.1, b (z.2 k)) ^ 2) := by
    refine measurable_from_prod_countable_right fun n => ?_
    refine ENNReal.measurable_ofReal.comp ?_
    change Measurable fun y : ℕ → T => (∑ k ∈ range n, b (y k)) ^ 2
    exact (Finset.measurable_sum _ fun k _ => hb.comp (measurable_pi_apply k)).pow_const 2
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ n : ℕ, ∫⁻ t, ENNReal.ofReal ((∑ k ∈ range n, b (t k)) ^ 2) ∂Pn ≤
      ENNReal.ofReal ((n : ℝ) ^ 2) * m := fun n => by
    calc ∫⁻ t, ENNReal.ofReal ((∑ k ∈ range n, b (t k)) ^ 2) ∂Pn
        ≤ ∫⁻ t, ENNReal.ofReal (n * ∑ k ∈ range n, b (t k) ^ 2) ∂Pn := by
          refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
          have := sq_sum_le_card_mul_sum_sq (s := range n) (f := fun k => b (t k))
          simpa using this
      _ = ∫⁻ t, ENNReal.ofReal n * ∑ k ∈ range n, ENNReal.ofReal (b (t k) ^ 2) ∂Pn := by
          refine lintegral_congr fun t => ?_
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _]
      _ = ENNReal.ofReal n * ∑ k ∈ range n, ∫⁻ t, ENNReal.ofReal (b (t k) ^ 2) ∂Pn := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum]
          intro k _
          exact (ENNReal.measurable_ofReal.comp ((hb.comp (measurable_pi_apply k)).pow_const 2))
      _ = ENNReal.ofReal ((n : ℝ) ^ 2) * m := by
          simp only [hcoord, sum_const, card_range, nsmul_eq_mul]
          rw [← mul_assoc, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← sq]
  calc ∫⁻ n, ∫⁻ t, ENNReal.ofReal ((∑ k ∈ range (n, t).1, b ((n, t).2 k)) ^ 2) ∂Pn
        ∂poissonMeasure lam
      ≤ ∫⁻ n, ENNReal.ofReal ((n : ℝ) ^ 2) * m ∂poissonMeasure lam :=
        lintegral_mono fun n => hinner n
    _ = ENNReal.ofReal ((lam : ℝ) + (lam : ℝ) ^ 2) * m := by
        rw [lintegral_mul_const _ (by fun_prop)]
        congr 1
        have hint := TauCeti.Probability.integrable_natCast_pow_poissonMeasure lam 2
        have := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun n => sq_nonneg (n : ℝ))
        rw [integral_sq_poissonMeasure] at this
        simpa using this.symm

section Gibbs

variable {S : Type*} [MeasurableSpace S]

/-- **Average over a random clause of the squared Gibbs average of its energy.** Let `(n, t)` be
`Po(lam) ⊗ ν^{⊗ℕ}`-distributed and `e (n, t) σ = ∑_{k < n} b σ (t k)`. For a probability measure
`ρ` on the configurations `σ` (the Gibbs measure, which does not depend on `(n, t)`),
`E ∫ e² dρ ≤ (lam + lam²) ∫ (∫ b σ t² dν) dρ(σ)`, as lower integrals. -/
theorem lintegral_lintegral_sq_sum_range_poisson_infinitePi_le (ρ : Measure S) [SFinite ρ]
    {b : S → T → ℝ} (hb : Measurable (Function.uncurry b)) (lam : ℝ≥0) :
    ∫⁻ z : ℕ × (ℕ → T), ∫⁻ σ, ENNReal.ofReal ((∑ k ∈ range z.1, b σ (z.2 k)) ^ 2) ∂ρ
        ∂(poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) ≤
      ENNReal.ofReal ((lam : ℝ) + (lam : ℝ) ^ 2) *
        ∫⁻ σ, ∫⁻ t, ENNReal.ofReal (b σ t ^ 2) ∂ν ∂ρ := by
  have hg : Measurable fun p : ℕ × ((ℕ → T) × S) =>
      ENNReal.ofReal ((∑ k ∈ range p.1, b p.2.2 (p.2.1 k)) ^ 2) := by
    refine measurable_from_prod_countable_right fun n => ?_
    refine ENNReal.measurable_ofReal.comp ?_
    change Measurable fun y : (ℕ → T) × S => (∑ k ∈ range n, b y.2 (y.1 k)) ^ 2
    exact (Finset.measurable_sum _ fun k _ => hb.comp (measurable_snd.prodMk
      ((measurable_pi_apply k).comp measurable_fst))).pow_const 2
  have hφ : Measurable fun q : (ℕ × (ℕ → T)) × S => (q.1.1, (q.1.2, q.2)) := by fun_prop
  have hm := hg.comp hφ
  have hswap := lintegral_lintegral_swap
    (μ := (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) (ν := ρ)
    (f := fun (z : ℕ × (ℕ → T)) (σ : S) =>
      ENNReal.ofReal ((∑ k ∈ range z.1, b σ (z.2 k)) ^ 2)) hm.aemeasurable
  rw [hswap]
  calc ∫⁻ σ, ∫⁻ z : ℕ × (ℕ → T), ENNReal.ofReal ((∑ k ∈ range z.1, b σ (z.2 k)) ^ 2)
          ∂(poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) ∂ρ
      ≤ ∫⁻ σ, ENNReal.ofReal ((lam : ℝ) + (lam : ℝ) ^ 2) * ∫⁻ t, ENNReal.ofReal (b σ t ^ 2) ∂ν ∂ρ :=
        lintegral_mono fun σ => lintegral_ofReal_sq_sum_range_poisson_infinitePi_le ν
          (hb.comp (measurable_const.prodMk measurable_id)) lam
    _ = _ := by
        rw [lintegral_const_mul']
        exact ENNReal.ofReal_ne_top

end Gibbs

end ProbabilityTheory
