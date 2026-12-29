/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.NatFloorMul
import LeanMachineLearning.ForMathlib.Probability.Gibbs.HalfspaceFactorReplacementTail
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightFreeEnergyLimit
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.WeightVariationalValue
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraint

/-!
# The free energy of the Ising perceptron for a weight with zeros and general patterns

Let `v` be a measurable function with `1_[τ, ∞) ≤ v ≤ 1` that is continuous at almost every point
for the Gaussian law. Let the entries of the patterns be independent with the law `μ`, which has
mean `0`, variance `1` and a finite third absolute moment, for example random signs. This file shows
that the truncated logarithm of the partition function has the same limit as for Gaussian patterns,
which is `max (-κ) 𝒫_v(α)`, at every density `α ≥ 0` and for every `κ < log 2`.

The function `v` is compared with `v ∨ exp (-n)`, whose logarithm is bounded. The limit for bounded
activations is in `PatternLawUniversality.lean`. The comparison is uniform in the number of spins,
and it does not use the continuity of `v`. It replaces the factors one after another. For Gaussian
patterns the lower tail of the mass of a random half-space has a power bound. For general laws the
bound is `C l ^ (-3/2)` for the probability of a mass less than `exp (-l)`, where `l ≤ N / C`. This
suffices, because one factor changes the truncated logarithm by at most `κ N`.

## Main results

* `SpinGlasses.exists_forall_integral_log_max_weight_sub_le_of_moments`: the comparison of two
  weights, for patterns whose entries may have different laws.
* `SpinGlasses.tendsto_integral_abs_log_max_weight_sub_of_moments`: the limit for general patterns.
* `SpinGlasses.tendsto_integral_abs_log_max_weight_sub_rademacher`: random signs.

## References

* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026, Theorem 1.7 and
  Proposition 8.6, for Gaussian patterns.
* M. Talagrand, *Mean Field Models for Spin Glasses, Volume II*, Sections 8.5 and 9.9, for a
  different comparison of random signs with Gaussian patterns at a small density.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Set
open TauCeti.Probability
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {v : ℝ → ℝ} {α τ κ : ℝ}

/-- The partition function for the weight `w` and the patterns `x`. -/
local macro "Z[" w:term ", " N:term ", " x:term "]" : term =>
  `(∫ σ, ∏ a, $w (patternField[$N, σ, $x a]) ∂uniformOn (univ : Set (Fin $N → ℤˣ)))

/-- **Comparison of two weights for general patterns, uniformly in the size of the system.** For
every `η > 0` there is an `ε > 0` such that, for all large `N` and all `M`, the replacement of a
weight `w` by a weight `v` with `1_[τ, ∞) ≤ v ≤ w ≤ min 1 (v + ε)` changes the mean of the logarithm
of the partition function, truncated at `-κ N` with `κ < log 2`, by at most `M η`. The entries of
the patterns are independent with mean `0`, variance `1` and third absolute moments at most `m`.
Their laws may differ, and the bounds for `ε` and `N` do not depend on them. -/
theorem exists_forall_integral_log_max_weight_sub_le_of_moments {η : ℝ} (τ m : ℝ) (hκ0 : 0 ≤ κ)
    (hκ : κ < Real.log 2) (hη : 0 < η) :
    ∃ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ {M : ℕ} {μ : Fin M → Fin N → Measure ℝ}
      [∀ a i, IsProbabilityMeasure (μ a i)] {v w : ℝ → ℝ},
      (∀ a i, Integrable (fun x => |x| ^ 3) (μ a i)) → (∀ a i, ∫ x, x ∂μ a i = 0) →
      (∀ a i, ∫ x, x ^ 2 ∂μ a i = 1) → (∀ a i, ∫ x, |x| ^ 3 ∂μ a i ≤ m) →
      Measurable v → (Ici τ).indicator 1 ≤ v → Measurable w → v ≤ w → w ≤ 1 →
      (∀ y, w y ≤ v y + ε) →
      ∫ x, (Real.log (max (Real.exp (-(κ * N))) Z[w, N, x]) -
        Real.log (max (Real.exp (-(κ * N))) Z[v, N, x])) ∂Measure.pi (fun a => Measure.pi (μ a)) ≤
          M * η := by
  obtain ⟨κ', h1, h2⟩ := exists_between hκ
  obtain ⟨c, hc, hcov⟩ := exists_lt_one_forall_measureReal_lt_overlap_le (hκ0.trans h1.le) h2
  obtain ⟨ε, hε, n₀, h⟩ := exists_forall_integral_log_max_sub_log_max_prod_le_of_moments τ 1 m κ
    hc.2 (sub_pos.2 h1) hη
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop n₀, eventually_ne_atTop 0] with N hN hN0
  intro M μ _ v w hμ hμ1 hμ2 hμ3 hv hvτ hw hvw hw1 hwε
  have hoverlap (σ σ' : Fin N → ℤˣ) : (fun i => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ
      (fun i => (√(N : ℝ))⁻¹ * ((σ' i : ℤ) : ℝ)) = overlap[N, σ, σ'] := by
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have h3 := h (ν := uniformOn (univ : Set (Fin N → ℤˣ))) (W := fun _ => 1) (μ := μ)
    (a := fun σ i => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) (b := Real.exp (-(κ * N)))
    (w := fun _ => w) (w' := fun _ => v) (by simpa using hN) .of_discrete
    (fun σ => (hoverlap σ σ).trans
      (inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hN0) σ))
    (fun σ i => ?_) hμ hμ1 hμ2 hμ3 (Real.exp_pos _)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (by simp) (fun σ => ?_) (fun _ => hw)
    (fun _ => hv) (fun _ y => (indicator_nonneg (fun _ _ => zero_le_one) y).trans (hvτ y))
    (fun _ => hvw) (fun _ => hw1) (fun _ y hy => le_antisymm ((hvw y).trans (hw1 y)) ?_)
    (fun _ => hwε) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl)
  · simpa only [one_mul, Fintype.card_fin] using h3
  · rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h, abs_of_nonneg]
  · simp only [hoverlap]
    refine (hcov N σ).trans_eq ?_
    rw [← Real.exp_add, Fintype.card_fin]
    ring_nf
  · simpa [indicator_of_mem (mem_Ici.2 hy)] using hvτ y

/-- The activation `log (v ∨ exp (-n))` is continuous wherever `v` is. -/
theorem ae_continuousAt_log_max_exp_neg {ρ : Measure ℝ} (hc : ∀ᵐ x ∂ρ, ContinuousAt v x) (n : ℕ) :
    ∀ᵐ x ∂ρ, ContinuousAt (fun y => Real.log (max (v y) (Real.exp (-n)))) x :=
  hc.mono fun _ hx =>
    (hx.max continuousAt_const).log (lt_max_of_lt_right (Real.exp_pos _)).ne'

variable {m : ℝ} {μ : ∀ N : ℕ, ℕ → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)]
    {M : ℕ → ℕ}

/-- **The free energy of the Ising perceptron for a weight with zeros and general patterns, at every
density.** Let the entries of the patterns be independent. The entry `i` of the pattern `a` has the
law `μ N a i`, with mean `0`, variance `1` and a third absolute moment at most `m`. Let `1_[τ, ∞) ≤
v ≤ 1` be measurable and continuous at almost every point for the Gaussian law, let `α ≥ 0` and `0 ≤
κ < log 2`. If `M N / N → α`, then the logarithm of the partition function, truncated at `-κ N` and
divided by `N`, converges in mean to `max (-κ) 𝒫_v(α)`, as for Gaussian patterns. -/
theorem tendsto_integral_abs_log_max_weight_sub_of_moments
    (h3 : ∀ N a i, Integrable (fun x => |x| ^ 3) (μ N a i))
    (hm : ∀ N a i, ∫ x, |x| ^ 3 ∂μ N a i ≤ m)
    (h1 : ∀ N a i, ∫ x, x ∂μ N a i = 0) (h2 : ∀ N a i, ∫ x, x ^ 2 ∂μ N a i = 1)
    (hv : Measurable v) (hvτ : (Ici τ).indicator 1 ≤ v) (hv1 : v ≤ 1)
    (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt v x) (hκ0 : 0 ≤ κ) (hκ : κ < Real.log 2)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(κ * N))) Z[v, N, x]) -
        (max ((-κ : ℝ) : EReal) (perceptronWeightParisiValue v α)).toReal|
          ∂(Measure.pi fun a : Fin (M N) => Measure.pi (μ N a))) atTop (𝓝 0) := by
  have hα := nonneg_of_tendsto_natCast_div hM
  have hv0 : 0 ≤ v := fun y => (indicator_nonneg (fun _ _ => zero_le_one) y).trans (hvτ y)
  have hF := log_max_exp_neg_properties hv hv1
  refine tendsto_integral_abs_log_max_weight_sub_of_eventually hv hvτ hv1 hκ0 hα fun a ha => ?_
  have hη : 0 < a / (2 * (α + 1)) := by positivity
  obtain ⟨ε, hε, hcomp⟩ := exists_forall_integral_log_max_weight_sub_le_of_moments τ m
    hκ0 hκ hη
  filter_upwards [(Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_le_const hε] with n hn
  have hlim := tendsto_integral_abs_max_perceptronFreeEnergy_sub_of_sq (b := fun N => -(κ * N))
    (κ := -κ) (fun N hN => by field_simp)
    (fun N _ => memLp_two_perceptronFreeEnergy_of_abs_le
      (fun a : Fin (M N) => Measure.pi (μ N a)) (hF n).1 (hF n).2.1)
    (tendsto_integral_sq_perceptronFreeEnergy_sub_of_moments h3 hm h1 h2
      (hF n).1 (hF n).2.1
      (ae_continuousAt_log_max_exp_neg hc n) hM)
  filter_upwards [hcomp, hlim.eventually_le_const (half_pos ha),
    hM.eventually_le_const (lt_add_one α)] with N hN hN1 hN2
  have hle (y : ℝ) := (hF n).2.2.2 y
  have h4 := hN (M := M N) (μ := fun a => μ N a) (fun a => h3 N a) (fun a => h1 N a)
    (fun a => h2 N a)
    (fun a => hm N a) hv hvτ (hF n).1.exp (fun y => (le_max_left _ _).trans_eq (hle y).symm)
    (fun y => Real.exp_le_one_iff.2 ((hF n).2.2.1 y)) fun y => (hle y).trans_le
      (max_le (le_add_of_nonneg_right hε.le) (hn.trans (le_add_of_nonneg_left (hv0 y))))
  refine (integral_abs_log_max_weight_sub_le _ hκ0 hv hv0 (hF n).1
    (fun y => (le_max_left _ _).trans_eq (hle y).symm) (hF n).2.2.1 _).trans
      ((add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity)) hN1).trans ?_)
  have h5 : (N : ℝ)⁻¹ * (M N * (a / (2 * (α + 1)))) ≤ a / 2 :=
    calc _ = (M N : ℝ) / N * (a / (2 * (α + 1))) := by ring
      _ ≤ (α + 1) * (a / (2 * (α + 1))) := mul_le_mul_of_nonneg_right hN2 hη.le
      _ = a / 2 := by field_simp
  linarith

/-- **Patterns with random signs:** the truncated logarithm of the partition function for a weight
with zeros has the same limit as for Gaussian patterns, at every density. -/
theorem tendsto_integral_abs_log_max_weight_sub_rademacher
    (hv : Measurable v) (hvτ : (Ici τ).indicator 1 ≤ v) (hv1 : v ≤ 1)
    (hc : ∀ᵐ x ∂gaussianReal 0 1, ContinuousAt v x) (hκ0 : 0 ≤ κ) (hκ : κ < Real.log 2)
    (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) :
    Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Real.log (max (Real.exp (-(κ * N))) Z[v, N, x]) -
        (max ((-κ : ℝ) : EReal) (perceptronWeightParisiValue v α)).toReal|
          ∂(Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N =>
            rademacherMeasure)) atTop (𝓝 0) :=
  tendsto_integral_abs_log_max_weight_sub_of_moments (μ := fun _ _ _ => rademacherMeasure)
    (fun _ _ _ => moments_rademacherMeasure.1) (fun _ _ _ => le_rfl)
    (fun _ _ _ => moments_rademacherMeasure.2.1)
    (fun _ _ _ => moments_rademacherMeasure.2.2) hv hvτ hv1 hc hκ0 hκ hM

end SpinGlasses
