/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Maximal inequalities from a bound on the cumulant generating function

Let `Z i`, `i ∈ s`, be finitely many random variables, not necessarily independent, with
`log E exp (l Z i) ≤ ψ l` for `l > 0`. The maximum has expected value at most
`(log |s| + ψ l) / l` for each `l > 0`. In terms of the Legendre dual
`ψ⋆ z = sup {l z - ψ l | l > 0}`, the expected maximum is at most `z` if `log |s| < ψ⋆ z`, and the
maximum is at least `z` with probability at most `exp (-u)` if `log |s| + u < ψ⋆ z`. So the inverse
function of `ψ⋆` bounds the maximum. No convexity of `ψ` is needed, because `ψ⋆` is not inverted.

## Main results

* `ProbabilityTheory.integral_sup'_le_of_mgf_le`,
  `ProbabilityTheory.measureReal_exists_ge_le_of_mgf_le`: the bounds for one value of `l`.
* `ProbabilityTheory.integral_sup'_le_of_log_card_lt`,
  `ProbabilityTheory.measureReal_exists_ge_le_of_log_card_add_lt`: the bounds with the dual
  function.
* `ProbabilityTheory.iInf_coe_lt_iSup_sub_eq_iInf_div`: the inverse function of `ψ⋆` at `u` is the
  infimum of `(u + ψ l) / l` over `l > 0`.

## References

* R. van Handel, *Probability in High Dimension*, Lemma 5.1 and Lemma 5.2.
-/

open MeasureTheory Finset Real
open scoped ENNReal NNReal

public section

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {s : Finset ι} {Z : ι → Ω → ℝ}

/-- **Maximal inequality for one value of `l`**: `E maxᵢ Zᵢ ≤ (log |s| + ψ) / l` if
`E exp (l Zᵢ) ≤ exp ψ` for all `i ∈ s`. -/
theorem integral_sup'_le_of_mgf_le [IsProbabilityMeasure μ] (hs : s.Nonempty) {l ψ : ℝ} (hl : 0 < l)
    (hZ : ∀ i ∈ s, Integrable (Z i) μ) (hexp : ∀ i ∈ s, Integrable (fun ω ↦ exp (l * Z i ω)) μ)
    (hψ : ∀ i ∈ s, mgf (Z i) μ l ≤ exp ψ) :
    ∫ ω, s.sup' hs (fun i ↦ Z i ω) ∂μ ≤ (log #s + ψ) / l := by
  have hM : Integrable (fun ω ↦ s.sup' hs (fun i ↦ Z i ω)) μ := 
    integrable_finset_sup' hs hZ
  have hpt (ω : Ω) : exp (l * s.sup' hs (fun i ↦ Z i ω)) ≤ ∑ i ∈ s, exp (l * Z i ω) := by
    obtain ⟨j, hj, hjM⟩ := s.exists_mem_eq_sup' hs fun i ↦ Z i ω
    rw [hjM]
    exact single_le_sum (f := fun i ↦ exp (l * Z i ω)) (fun i _ ↦ (exp_pos _).le) hj
  have hsum := integrable_finsetSum s hexp
  have hint : Integrable (fun ω ↦ exp (l * s.sup' hs (fun i ↦ Z i ω))) μ :=
    hsum.mono' (hM.aemeasurable.const_mul l).exp.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [norm_of_nonneg (exp_pos _).le]; exact hpt ω)
  have hcard : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have hJ : exp (l * ∫ ω, s.sup' hs (fun i ↦ Z i ω) ∂μ) ≤ exp (log #s + ψ) := by
    calc _ = exp (∫ ω, l * s.sup' hs (fun i ↦ Z i ω) ∂μ) := by rw [integral_const_mul]
      _ ≤ ∫ ω, exp (l * s.sup' hs (fun i ↦ Z i ω)) ∂μ :=
          convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ (by simp)
            (hM.const_mul l) hint
      _ ≤ ∑ i ∈ s, mgf (Z i) μ l :=
          (integral_mono hint hsum hpt).trans_eq (integral_finsetSum _ hexp)
      _ ≤ #s * exp ψ := (sum_le_sum hψ).trans_eq (by rw [sum_const, nsmul_eq_mul])
      _ = exp (log #s + ψ) := by rw [exp_add, exp_log hcard]
  rw [le_div_iff₀ hl, mul_comm]
  exact exp_le_exp.1 hJ

/-- **Maximal tail inequality for one value of `l`**: `P (maxᵢ Zᵢ ≥ z) ≤ |s| exp (ψ - l z)` if
`E exp (l Zᵢ) ≤ exp ψ` for all `i ∈ s`. -/
theorem measureReal_exists_ge_le_of_mgf_le [IsFiniteMeasure μ] {l ψ : ℝ} (hl : 0 ≤ l) (z : ℝ)
    (hexp : ∀ i ∈ s, Integrable (fun ω ↦ exp (l * Z i ω)) μ)
    (hψ : ∀ i ∈ s, mgf (Z i) μ l ≤ exp ψ) :
    μ.real {ω | ∃ i ∈ s, z ≤ Z i ω} ≤ #s * exp (ψ - l * z) := by
  have hset : {ω | ∃ i ∈ s, z ≤ Z i ω} = ⋃ i ∈ s, {ω | z ≤ Z i ω} := by ext; simp
  rw [hset, ← nsmul_eq_mul]
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_card_nsmul _ _ _ fun i hi ↦ ?_)
  refine (measure_ge_le_exp_mul_mgf z hl (hexp i hi)).trans ?_
  rw [sub_eq_neg_add, exp_add, neg_mul]
  gcongr
  exact hψ i hi

/-- A number below the Legendre dual of `ψ` at `z` is below `l z - ψ l` for some `l > 0`. -/
private theorem exists_lt_of_lt_iSup {ψ : ℝ → ℝ} {z a : ℝ}
    (h : (a : EReal) < ⨆ l ∈ Set.Ioi (0 : ℝ), ((l * z - ψ l : ℝ) : EReal)) :
    ∃ l, 0 < l ∧ a < l * z - ψ l := by
  simpa only [lt_iSup_iff, Set.mem_Ioi, EReal.coe_lt_coe_iff, exists_prop] using h

/-- **The inverse function of a Legendre dual**: let `Λ` be a set of positive numbers and let
`ψ⋆ z` be the supremum of `l z - ψ l` over `l ∈ Λ`. The infimum of the `z ≥ 0` with `u < ψ⋆ z` is
the infimum of the positive parts of `(u + ψ l) / l` over `l ∈ Λ`. No convexity of `ψ` is needed. -/
theorem iInf_coe_lt_iSup_sub_eq_iInf_div {Λ : Set ℝ} (hΛ : ∀ l ∈ Λ, 0 < l) (ψ : ℝ → ℝ) (u : ℝ) :
    ⨅ (z : ℝ≥0) (_ : (u : EReal) < ⨆ l ∈ Λ, ((l * z - ψ l : ℝ) : EReal)),
      (z : ℝ≥0∞) = ⨅ l ∈ Λ, ENNReal.ofReal ((u + ψ l) / l) := by
  refine le_antisymm (le_iInf₂ fun l hl ↦ ?_) (le_iInf₂ fun z hz ↦ ?_)
  · refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
    refine (iInf₂_le (((u + ψ l) / l).toNNReal + η) ?_).trans_eq (by push_cast; rfl)
    simp only [lt_iSup_iff]
    refine ⟨l, hl, ?_⟩
    have hl0 : 0 < l := hΛ l hl
    have h1 : u + ψ l ≤ ((u + ψ l) / l).toNNReal * l :=
      (div_le_iff₀ hl0).1 (le_coe_toNNReal _)
    have h2 : 0 < l * η := mul_pos hl0 (by exact_mod_cast hη)
    rw [EReal.coe_lt_coe_iff]
    push_cast at h1 ⊢
    linarith
  · simp only [lt_iSup_iff, EReal.coe_lt_coe_iff] at hz
    obtain ⟨l, hl, h⟩ := hz
    refine iInf₂_le_of_le l hl ((ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal)
    rw [div_le_iff₀ (hΛ l hl)]
    linarith

/-- **Maximal inequality** (van Handel, Lemma 5.1): if `log E exp (l Zᵢ) ≤ ψ l` for all `l > 0` and
`i ∈ s`, then `E maxᵢ Zᵢ ≤ z` for every `z` with `log |s| < ψ⋆ z`. -/
theorem integral_sup'_le_of_log_card_lt [IsProbabilityMeasure μ] (hs : s.Nonempty) {ψ : ℝ → ℝ}
    (hZ : ∀ i ∈ s, Integrable (Z i) μ)
    (hexp : ∀ i ∈ s, ∀ l, 0 < l → Integrable (fun ω ↦ exp (l * Z i ω)) μ)
    (hψ : ∀ i ∈ s, ∀ l, 0 < l → cgf (Z i) μ l ≤ ψ l) {z : ℝ}
    (hz : (log #s : EReal) < ⨆ l ∈ Set.Ioi (0 : ℝ), ((l * z - ψ l : ℝ) : EReal)) :
    ∫ ω, s.sup' hs (fun i ↦ Z i ω) ∂μ ≤ z := by
  obtain ⟨l, hl, h⟩ := exists_lt_of_lt_iSup hz
  refine (integral_sup'_le_of_mgf_le hs hl hZ (fun i hi ↦ hexp i hi l hl) fun i hi ↦
    (log_le_iff_le_exp (mgf_pos (hexp i hi l hl))).1 (hψ i hi l hl)).trans ?_
  rw [div_le_iff₀ hl]
  linarith

/-- **Maximal tail inequality** (van Handel, Lemma 5.2): if `log E exp (l Zᵢ) ≤ ψ l` for all `l > 0`
and `i ∈ s`, then `P (maxᵢ Zᵢ ≥ z) ≤ exp (-u)` for every `z` with `log |s| + u < ψ⋆ z`. -/
theorem measureReal_exists_ge_le_of_log_card_add_lt [IsProbabilityMeasure μ] {ψ : ℝ → ℝ}
    (hexp : ∀ i ∈ s, ∀ l, 0 < l → Integrable (fun ω ↦ exp (l * Z i ω)) μ)
    (hψ : ∀ i ∈ s, ∀ l, 0 < l → cgf (Z i) μ l ≤ ψ l) {z u : ℝ}
    (hz : ((log #s + u : ℝ) : EReal) < ⨆ l ∈ Set.Ioi (0 : ℝ), ((l * z - ψ l : ℝ) : EReal)) :
    μ.real {ω | ∃ i ∈ s, z ≤ Z i ω} ≤ exp (-u) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using (exp_pos _).le
  obtain ⟨l, hl, h⟩ := exists_lt_of_lt_iSup hz
  refine (measureReal_exists_ge_le_of_mgf_le hl.le z (fun i hi ↦ hexp i hi l hl) fun i hi ↦
    (log_le_iff_le_exp (mgf_pos (hexp i hi l hl))).1 (hψ i hi l hl)).trans ?_
  have hcard : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  nth_rw 1 [← exp_log hcard]
  rw [← exp_add]
  gcongr
  linarith

end ProbabilityTheory
