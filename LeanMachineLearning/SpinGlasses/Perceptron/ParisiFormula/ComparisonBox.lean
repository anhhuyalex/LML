/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PiCoordinatewiseLipschitz
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The parameter box of the comparison functional

The upper bound for the free energy of the Ising perceptron minimizes a functional over the
parameters `(t, h, v)` in the box `[0, α] × {0 ≤ h_0 ≤ … ≤ h_r ≤ H} × [1, 2]^m`: the time, the
field path and the coefficients of the perturbation.

## Main declarations

* `SpinGlasses.isCompact_comparisonBox`, `SpinGlasses.exists_isMinOn_enriched_box`: the box is
  compact, so a continuous functional has a minimizer (Lemma 5.4, Eq. (5.9)).
* `SpinGlasses.exists_fieldCap_coercive`: the coercivity on the face `h_r = H` for a large cap `H`
  (Eq. (5.11)). The penalty bound (5.12) and the second-difference bound (5.16) at a minimizer are
  one `linarith` step each from minimality, so they are not separate lemmas.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

/-- The compact parameter box `[0, α] × {0 ≤ h_0 ≤ … ≤ h_r ≤ H} × [1, 2]^m` of OpenAI, Eq. (5.9). -/
scoped notation "comparisonBox[" r ", " m ", " α ", " H "]" =>
  (SProd.sprod (Set.Icc 0 α) (SProd.sprod
    (Set.ofPred fun h : Fin (r + 1) → ℝ => 0 ≤ h 0 ∧ Monotone h ∧ h (Fin.last r) ≤ H)
    (Set.pi Set.univ fun _ : Fin m => Set.Icc (1 : ℝ) 2)))

/-- **Coercivity of the comparison functional on the boundary `h_r = H`** (OpenAI, Lemma 5.4,
Eq. (5.11)): if `c > 0` (e.g. `c = w_last * (1 - q_last) / 2`), then for any constant `C₀` there
exists a cap `H ≥ 1` such that `c H' - √H' 𝔼|G| - C₀ > 0` for all `H' ≥ H`. -/
theorem exists_fieldCap_coercive {c : ℝ} (hc : 0 < c) (C₀ : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ H' ≥ H, 0 < c * H' - √H' * (∫ y, |y| ∂gaussianReal 0 1) - C₀ := by
  set m := ∫ y, |y| ∂gaussianReal 0 1
  have hm : 0 ≤ m := integral_nonneg fun _ => abs_nonneg _
  set R : ℝ := max 1 ((m + max C₀ 0 + 1) / c)
  refine ⟨R ^ 2, by nlinarith [le_max_left (1 : ℝ) ((m + max C₀ 0 + 1) / c)], fun H' hH' => ?_⟩
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := by linarith
  have hRbound : (m + max C₀ 0 + 1) / c ≤ R := le_max_right _ _
  have hH'0 : 0 ≤ H' := le_trans (sq_nonneg R) hH'
  have hsq : R ≤ √H' := by
    rw [← Real.sqrt_sq hRpos.le]
    exact Real.sqrt_le_sqrt hH'
  have hsq1 : 1 ≤ √H' := hR1.trans hsq
  have hH'eq : √H' * √H' = H' := Real.mul_self_sqrt hH'0
  have hcR : m + max C₀ 0 + 1 ≤ c * R := by
    have := (div_le_iff₀ hc).1 hRbound; linarith
  have hcS : m + max C₀ 0 + 1 ≤ c * √H' := hcR.trans (mul_le_mul_of_nonneg_left hsq hc.le)
  have hC0 : C₀ ≤ max C₀ 0 := le_max_left _ _
  have hmul : (m + max C₀ 0 + 1) * √H' ≤ c * √H' * √H' :=
    mul_le_mul_of_nonneg_right hcS (Real.sqrt_nonneg H')
  have hC0' : max C₀ 0 + 1 ≤ (max C₀ 0 + 1) * √H' :=
    le_mul_of_one_le_right (by positivity) hsq1
  nlinarith

/-- **The comparison box** `[0, α] × {0 ≤ h_0 ≤ … ≤ h_r ≤ H} × [1, 2]^m` is compact. -/
theorem isCompact_comparisonBox {r m : ℕ} {α H : ℝ} : IsCompact comparisonBox[r, m, α, H] := by
  have hH_closed : IsClosed {h : Fin (r + 1) → ℝ | 0 ≤ h 0 ∧ Monotone h ∧ h (Fin.last r) ≤ H} :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_monotone.inter (isClosed_le (continuous_apply (Fin.last r)) continuous_const))
  have hH_sub : {h : Fin (r + 1) → ℝ | 0 ≤ h 0 ∧ Monotone h ∧ h (Fin.last r) ≤ H} ⊆
      Set.pi Set.univ fun _ : Fin (r + 1) => Set.Icc (0 : ℝ) H := fun h hh i _ =>
    ⟨hh.1.trans (hh.2.1 (Fin.zero_le i)), (hh.2.1 (Fin.le_last i)).trans hh.2.2⟩
  exact isCompact_Icc.prod (((isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    hH_closed hH_sub).prod (isCompact_univ_pi fun _ => isCompact_Icc))

/-- Moving one perturbation coordinate of a point of the comparison box to a value in `[1, 2]`
stays in the box. -/
theorem update_mem_comparisonBox {r m : ℕ} {α H : ℝ} {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)}
    (hx : x ∈ comparisonBox[r, m, α, H]) (j : Fin m) {a : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 2) :
    (x.1, x.2.1, Function.update x.2.2 j a) ∈ comparisonBox[r, m, α, H] :=
  ⟨hx.1, hx.2.1, (Set.update_mem_pi_iff_of_mem hx.2.2).2 fun _ => ha⟩

/-- **Existence of a minimizer on the compact parameter box**
`[0, α] × {0 ≤ h_0 ≤ … ≤ h_r ≤ H} × [1, 2]^m` (OpenAI, Eq. (5.9)) for any continuous comparison
functional `J`. -/
theorem exists_isMinOn_enriched_box {r m : ℕ} {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    {J : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) → ℝ}
    (hJ : ContinuousOn J comparisonBox[r, m, α, H]) :
    ∃ x ∈ (comparisonBox[r, m, α, H]), IsMinOn J (comparisonBox[r, m, α, H]) x :=
  isCompact_comparisonBox.exists_isMinOn ⟨(0, fun _ => 0, fun _ => 1),
    ⟨⟨le_rfl, hα⟩, ⟨le_rfl, monotone_const, hH⟩, fun _ _ => ⟨le_rfl, by norm_num⟩⟩⟩ hJ

/-- The perturbation `Function.extend enum v 3/2` with `v ∈ [1, 2]^m` is bounded by `2`. -/
theorem abs_extend_perturbation_le_two {m : ℕ} (enum : Fin m ↪ ℕ × ℕ)
    {v : Fin m → ℝ} (hv : ∀ j, v j ∈ Set.Icc (1 : ℝ) 2) (p : ℕ × ℕ) :
    |Function.extend enum v (fun _ => (3 / 2 : ℝ)) p| ≤ 2 := by
  by_cases h : ∃ j : Fin m, enum j = p
  · obtain ⟨j, rfl⟩ := h
    rw [enum.injective.extend_apply]
    exact abs_le.2 ⟨by linarith [(hv j).1], (hv j).2⟩
  · rw [Function.extend_apply' _ _ _ h]
    norm_num

end SpinGlasses
