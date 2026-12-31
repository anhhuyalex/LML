/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingSmartPath
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKOverlapMoments
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.Order.Interval.Finset.FinSwap
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingOverlap
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingSmartPathModel
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingSmartPathEndpoints
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.RSFixedPoint

/-!
# The induction step for the higher overlap moments (Talagrand Eqs. (2.96)--(2.98))

For the partial overlaps `A_n = (N + 1)⁻¹ ∑_{i ≥ n} (σ¹_i σ²_i - q)` this file proves the
one-step estimate
$$\nu_s(A_n^{2k+2}) \le \tfrac14 \nu_s(A_n^{2k+2}) + \tfrac14 \nu_s(A_0^{2k+2})
  + \tfrac12 \left(\frac{64(k+1)}{N+1}\right)^{k+1}$$
from the moment bounds of order `k`, by comparing `ν_s` with the decoupled endpoint of the
`(s, t)`-smart path.

## Main results

* `SpinGlasses.interpFieldAvg_partialOverlap_step`: the one-step estimate.
* `SpinGlasses.interpFieldAvg_partialOverlap_pow_le`: the resulting moment bounds.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace SpinGlasses

/-! ### Partial overlaps -/

/-- The partial overlap `A_S = (N + 1)⁻¹ ∑_{i ∈ S} (x_i y_i - q)`. -/
noncomputable def partialOverlap {N : ℕ} (q : ℝ) (S : Finset (Fin (N + 1)))
    (x y : Fin (N + 1) → ℤˣ) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ∑ i ∈ S, (((x i : ℤ) : ℝ) * ((y i : ℤ) : ℝ) - q)

/-- The defining formula of `partialOverlap`, for rewriting. -/
theorem partialOverlap_def {N : ℕ} (q : ℝ) (S : Finset (Fin (N + 1)))
    (x y : Fin (N + 1) → ℤˣ) :
    partialOverlap q S x y =
      ((N : ℝ) + 1)⁻¹ * ∑ i ∈ S, (((x i : ℤ) : ℝ) * ((y i : ℤ) : ℝ) - q) := (rfl)

/-- A partial overlap has modulus at most `2` when `q ∈ [0, 1]`. -/
theorem abs_partialOverlap_le_two {N : ℕ} {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (S : Finset (Fin (N + 1))) (x y : Fin (N + 1) → ℤˣ) : |partialOverlap q S x y| ≤ 2 := by
  simpa [partialOverlap_def] using Finset.abs_inv_natCast_mul_sum_le (card_finset_fin_le S)
    zero_le_two fun i _ => Int.abs_units_cast_mul_sub_le_two (x i) (y i) hq

/-- The configuration of `N + 1` spins made of the `N` old spins and the last spin. -/
def snocReplicas {N : ℕ} {R : Type*} (a : R → PerceptronSpin N) : R → Fin (N + 1) → ℤˣ :=
  fun l => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (a l).1 (a l).2

/-- The defining formula of `snocReplicas`, for rewriting. -/
theorem snocReplicas_apply {N : ℕ} {R : Type*} (a : R → PerceptronSpin N) (l : R) :
    snocReplicas a l = Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (a l).1 (a l).2 := (rfl)

/-- The partial overlap over `i ≥ n` without the last site, as a function of the `N` old spins. -/
noncomputable def oldPartialOverlap {N : ℕ} (q : ℝ) (n : Fin N) (ρ : Fin 2 → Fin N → ℤˣ) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.Ici n, (((ρ 0 i : ℤ) : ℝ) * ((ρ 1 i : ℤ) : ℝ) - q)

/-- The defining formula of `oldPartialOverlap`, for rewriting. -/
theorem oldPartialOverlap_def {N : ℕ} (q : ℝ) (n : Fin N) (ρ : Fin 2 → Fin N → ℤˣ) :
    oldPartialOverlap q n ρ =
      ((N : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.Ici n, (((ρ 0 i : ℤ) : ℝ) * ((ρ 1 i : ℤ) : ℝ) - q) :=
  (rfl)

theorem partialOverlap_erase_last_snocReplicas {N : ℕ} (q : ℝ) (n : Fin N)
    (a : Fin 2 → PerceptronSpin N) :
    partialOverlap q ((Finset.Ici n.castSucc).erase (Fin.last N))
        (snocReplicas a 0) (snocReplicas a 1) =
      oldPartialOverlap q n (fun l => (a l).1) := by
  have hmap : (Finset.Ici n.castSucc).erase (Fin.last N) =
      (Finset.Ici n).map Fin.castSuccEmb := by
    ext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp [Fin.castSucc_ne_last]
  simp only [partialOverlap_def, oldPartialOverlap_def, hmap, Finset.sum_map,
    Fin.coe_castSuccEmb, snocReplicas_apply, Fin.snoc_castSucc]

theorem partialOverlap_snocReplicas_sub_old {N : ℕ} (q : ℝ) (n : Fin N)
    (a : Fin 2 → PerceptronSpin N) :
    partialOverlap q (Finset.Ici n.castSucc) (snocReplicas a 0) (snocReplicas a 1) -
        oldPartialOverlap q n (fun l => (a l).1) =
      ((N : ℝ) + 1)⁻¹ * ((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) := by
  have hlast : Fin.last N ∈ Finset.Ici n.castSucc := Finset.mem_Ici.2 (Fin.le_last _)
  rw [← partialOverlap_erase_last_snocReplicas]
  simp only [partialOverlap_def]
  rw [← mul_sub, ← Finset.sum_erase_add (Finset.Ici n.castSucc) _ hlast]
  simp only [snocReplicas_apply, Fin.snoc_last]
  ring

/-- The overlap of all `N + 1` sites in terms of the old spins and the last spin. -/
theorem partialOverlap_zero_snocReplicas {N : ℕ} (q : ℝ) (a : Fin 2 → PerceptronSpin N) :
    partialOverlap q (Finset.Ici 0) (snocReplicas a 0) (snocReplicas a 1) =
      ((∑ i, (((a 0).1 i : ℤ) : ℝ) * (((a 1).1 i : ℤ) : ℝ)) +
        (((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ)) / (N + 1) - q := by
  have hIci0 : (Finset.Ici (0 : Fin (N + 1))) = Finset.univ := by ext i; simp
  have hL : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [partialOverlap_def, hIci0, Finset.sum_sub_distrib, Fin.sum_univ_castSucc]
  simp only [snocReplicas_apply, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

/-! ### Symmetry between the sites -/

variable {N M : ℕ} {u : ℝ → ℝ}

/-- Permuting two sites of `S` leaves `A_S` unchanged. -/
theorem partialOverlap_swap {q : ℝ} {S : Finset (Fin (N + 1))} {i j : Fin (N + 1)} (hi : i ∈ S)
    (hj : j ∈ S) (x y : Fin (N + 1) → ℤˣ) :
    partialOverlap q S (fun k => x (Equiv.swap i j k)) (fun k => y (Equiv.swap i j k)) =
      partialOverlap q S x y := by
  simp only [partialOverlap_def]
  congr 1
  refine Equiv.Perm.sum_comp (Equiv.swap i j) S
    (fun k => ((x k : ℤ) : ℝ) * ((y k : ℤ) : ℝ) - q) fun a ha => ?_
  by_cases hai : a = i
  · exact Finset.mem_coe.2 (hai ▸ hi)
  · by_cases haj : a = j
    · exact Finset.mem_coe.2 (haj ▸ hj)
    · exact absurd (Equiv.swap_apply_of_ne_of_ne hai haj) ha

/-- **Site symmetry on `Finset.Ici n`:**
`ν_s(A_n^{2k+2}) = ((N + 1 - n) / (N + 1)) ν_s((ε₁ε₂ - q) A_n^{2k+1})`. -/
theorem interpFieldAvg_partialOverlap_succ_eq_last (hu : Measurable u) {B : ℝ}
    (hB : ∀ x, u x ≤ B) (s q r : ℝ) (n : Fin (N + 1)) (k : ℕ) :
    interpFieldAvg u M s q r
        (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
          partialOverlap q (Finset.Ici n) (τ 0) (τ 1) ^ (2 * k + 2)) =
      (((Finset.Ici n).card : ℝ) / ((N : ℝ) + 1)) *
        interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
          (((τ 0 (Fin.last N) : ℤ) : ℝ) * ((τ 1 (Fin.last N) : ℤ) : ℝ) - q) *
            partialOverlap q (Finset.Ici n) (τ 0) (τ 1) ^ (2 * k + 1)) := by
  set A := partialOverlap (N := N) q (Finset.Ici n) with hA
  let Θ (i : Fin (N + 1)) (x y : Fin (N + 1) → ℤˣ) : ℝ :=
    (((x i : ℤ) : ℝ) * ((y i : ℤ) : ℝ) - q) * A x y ^ (2 * k + 1)
  have hL : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hpt (x y : Fin (N + 1) → ℤˣ) :
      ∑ i ∈ Finset.Ici n, Θ i x y = ((N : ℝ) + 1) * A x y ^ (2 * k + 2) := by
    have h1 : ∑ i ∈ Finset.Ici n, (((x i : ℤ) : ℝ) * ((y i : ℤ) : ℝ) - q) =
        ((N : ℝ) + 1) * A x y := by
      rw [hA, partialOverlap_def]; field_simp
    rw [← Finset.sum_mul, h1, pow_succ' _ (2 * k + 1)]
    ring
  have hsite (i) (hi : i ∈ Finset.Ici n) :
      interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ => Θ i (τ 0) (τ 1)) =
        interpFieldAvg u M s q r
          (fun τ : Fin 2 → Fin (N + 1) → ℤˣ => Θ (Fin.last N) (τ 0) (τ 1)) :=
    interpFieldAvg_site_swap hu s q r Θ i _ fun x y => by
      simp only [Θ, hA, partialOverlap_swap hi (Finset.mem_Ici.2 (Fin.le_last n)),
        Equiv.swap_apply_left]
  have hsum := interpFieldAvg_finset_sum (M := M) hu hB s q r (Finset.Ici n)
    (fun i (τ : Fin 2 → Fin (N + 1) → ℤˣ) => Θ i (τ 0) (τ 1))
  simp only [hpt] at hsum
  rw [interpFieldAvg_const_mul, Finset.sum_congr rfl hsite, Finset.sum_const, nsmul_eq_mul]
    at hsum
  rw [div_mul_eq_mul_div, eq_div_iff hL, mul_comm]
  exact hsum

/-- `ν_s(A'^{2k}) = ν_s(A_{n+1}^{2k})` when `n < N`, where `A'` is `A_n` without the last
site. -/
theorem interpFieldAvg_partialOverlap_erase_last (hu : Measurable u) (s q r : ℝ)
    (n : Fin (N + 1)) (hn : n.val < N) (k : ℕ) :
    interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        partialOverlap q ((Finset.Ici n).erase (Fin.last N)) (τ 0) (τ 1) ^ (2 * k)) =
      interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        partialOverlap q (Finset.Ici ⟨n.val + 1, by omega⟩) (τ 0) (τ 1) ^ (2 * k)) := by
  rw [← interpFieldAvg_comp_perm hu s q r (Equiv.swap n (Fin.last N))
    (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
      partialOverlap q (Finset.Ici ⟨n.val + 1, by omega⟩) (τ 0) (τ 1) ^ (2 * k))]
  refine congrArg _ (funext fun τ => ?_)
  simp only [partialOverlap_def]
  rw [← Finset.sum_Ici_erase_last_eq_sum_Ici_succ_swap n hn
    (fun i => ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ) - q)]

/-! ### Numerical inequalities -/

/-- Numerical step in Eq. (2.97):
`16 * (2k + 1) / L * (64 k / L)^k ≤ ((2k + 1) / (4 (k + 1))) * (64 (k + 1) / L)^{k + 1}`. -/
private lemma mul_div_mul_pow_le_succ_pow (k : ℕ) {L : ℝ} (hL : 0 < L) :
    16 * (2 * (k : ℝ) + 1) / L * (64 * (k : ℝ) / L) ^ k ≤
      (2 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1)) * (64 * ((k : ℝ) + 1) / L) ^ (k + 1) := by
  have hpow : (64 * (k : ℝ) / L) ^ k ≤ (64 * ((k : ℝ) + 1) / L) ^ k :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hL.le) k
  calc 16 * (2 * (k : ℝ) + 1) / L * (64 * (k : ℝ) / L) ^ k
      ≤ 16 * (2 * (k : ℝ) + 1) / L * (64 * ((k : ℝ) + 1) / L) ^ k :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1)) * (64 * ((k : ℝ) + 1) / L) ^ (k + 1) := by
        rw [pow_succ]
        field_simp
        ring

/-- Numerical step for the `1 / (N + 1)` remainder in Eq. (2.98):
`(1 / (4 L)) * (64 k / L)^k ≤ (1 / (256 (k + 1))) * (64 (k + 1) / L)^{k + 1}`. -/
private lemma one_div_mul_pow_le_succ_pow (k : ℕ) {L : ℝ} (hL : 0 < L) :
    (1 / (4 * L)) * (64 * (k : ℝ) / L) ^ k ≤
      (1 / (256 * ((k : ℝ) + 1))) * (64 * ((k : ℝ) + 1) / L) ^ (k + 1) := by
  have hpow : (64 * (k : ℝ) / L) ^ k ≤ (64 * ((k : ℝ) + 1) / L) ^ k :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by linarith) hL.le) k
  calc (1 / (4 * L)) * (64 * (k : ℝ) / L) ^ k
      ≤ (1 / (4 * L)) * (64 * ((k : ℝ) + 1) / L) ^ k :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (1 / (256 * ((k : ℝ) + 1))) * (64 * ((k : ℝ) + 1) / L) ^ (k + 1) := by
        rw [pow_succ]
        field_simp
        ring

/-- `(2^p (2 V))^{1/p} ≤ 4 V^{1/p}` for `p ≥ 1`. -/
private lemma rpow_two_rpow_mul_two_mul_le {p V : ℝ} (hp : 1 ≤ p) (hV : 0 ≤ V) :
    ((2 : ℝ) ^ p * (2 * V)) ^ (1 / p) ≤ 4 * V ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have h2 : (2 : ℝ) ^ (1 / p) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_one hp0).2 hp)
  have h2p : ((2 : ℝ) ^ p) ^ (1 / p) = 2 := by
    rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow zero_le_two hV, h2p]
  calc 2 * ((2 : ℝ) ^ (1 / p) * V ^ (1 / p)) ≤ 2 * (2 * V ^ (1 / p)) := by gcongr
    _ = 4 * V ^ (1 / p) := by ring

/-- `(2 V)^{1/p} ≤ 2 V^{1/p}` for `p ≥ 1`. -/
private lemma rpow_two_mul_le {p V : ℝ} (hp : 1 ≤ p) (hV : 0 ≤ V) :
    (2 * V) ^ (1 / p) ≤ 2 * V ^ (1 / p) := by
  have h2 : (2 : ℝ) ^ (1 / p) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two
      ((div_le_one (by linarith : 0 < p)).2 hp)
  rw [Real.mul_rpow zero_le_two hV]
  gcongr

/-! ### Comparison with the decoupled endpoint -/

/-- `ν_{s,1}((ε₁ε₂ - q) A_n^{2k+1})` dominates `ν_s(A_n^{2k+2})`. -/
private lemma interpFieldAvg_partialOverlap_le_interpSPAvg_one (hu : Measurable u) {B : ℝ}
    (hB : ∀ x, u x ≤ B) (s q r : ℝ) (v : ℝ≥0) (n : Fin (N + 1)) (k : ℕ) :
    interpFieldAvg u M s q r
        (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
          partialOverlap q (Finset.Ici n) (τ 0) (τ 1) ^ (2 * k + 2)) ≤
      interpSPAvg u M s q r v 1 (fun a : Fin 2 → PerceptronSpin N =>
        ((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) *
          partialOverlap q (Finset.Ici n) (snocReplicas a 0) (snocReplicas a 1) ^ (2 * k + 1)) := by
  have hg1 := interpSPAvg_one (M := M) hu s q r v
    (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
      (((τ 0 (Fin.last N) : ℤ) : ℝ) * ((τ 1 (Fin.last N) : ℤ) : ℝ) - q) *
        partialOverlap q (Finset.Ici n) (τ 0) (τ 1) ^ (2 * k + 1))
  simp only [Fin.snoc_last] at hg1
  have hsym := interpFieldAvg_partialOverlap_succ_eq_last (M := M) hu hB s q r n k
  rw [← show interpSPAvg u M s q r v 1 (fun a : Fin 2 → PerceptronSpin N =>
    ((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) *
      partialOverlap q (Finset.Ici n) (snocReplicas a 0) (snocReplicas a 1) ^ (2 * k + 1)) = _
    from hg1] at hsym
  have hcard_pos : 0 < ((Finset.Ici n).card : ℝ) / ((N : ℝ) + 1) := by
    have hne : (Finset.Ici n).Nonempty := ⟨n, Finset.mem_Ici.2 le_rfl⟩
    exact div_pos (by exact_mod_cast hne.card_pos) (by positivity)
  have hcard_le : ((Finset.Ici n).card : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (card_finset_fin_le (Finset.Ici n))
  rw [hsym]
  refine mul_le_of_le_one_left (nonneg_of_mul_nonneg_right ?_ hcard_pos) hcard_le
  rw [← hsym]
  exact interpFieldAvg_nonneg u s q r fun _ => Even.pow_nonneg ⟨k + 1, by ring⟩ _

/-- At `t = 0` the last spin decouples, so the old part of the overlap can be subtracted from
`A_n` at no cost. -/
private lemma interpSPAvg_zero_eq_sub_old (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    {s q r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr0 : 0 ≤ r)
    (hq : q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1) (n : Fin N) (k : ℕ)
    (A : (Fin 2 → PerceptronSpin N) → ℝ) :
    interpSPAvg u M s q r (s * r).toNNReal 0 (fun a : Fin 2 → PerceptronSpin N =>
        ((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) * A a ^ (2 * k + 1)) =
      interpSPAvg u M s q r (s * r).toNNReal 0 (fun a : Fin 2 → PerceptronSpin N =>
        ((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) *
          (A a ^ (2 * k + 1) - oldPartialOverlap q n (fun l => (a l).1) ^ (2 * k + 1))) := by
  have hdec : interpSPAvg u M s q r (s * r).toNNReal 0 (fun a : Fin 2 → PerceptronSpin N =>
      ((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) *
        oldPartialOverlap q n (fun l => (a l).1) ^ (2 * k + 1)) = 0 :=
    integral_interpSP_zero_old_spin_mul_sub_eq_zero (M := M) hu hB hs hr0 hq
      (fun ρ => oldPartialOverlap q n ρ ^ (2 * k + 1))
  refine le_antisymm ?_ ?_ <;>
  · have hsplit : (fun a : Fin 2 → PerceptronSpin N =>
        ((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) *
          (A a ^ (2 * k + 1) - oldPartialOverlap q n (fun l => (a l).1) ^ (2 * k + 1))) =
        fun a => ((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) * A a ^ (2 * k + 1) +
          -(((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) *
            oldPartialOverlap q n (fun l => (a l).1) ^ (2 * k + 1)) := by
      funext a; ring
    simp only [hsplit, interpSPAvg_add hu hB, interpSPAvg_neg, hdec, neg_zero, add_zero, le_refl]

/-- The pointwise bound on the integrand left after subtracting the old part of the overlap. -/
private lemma abs_last_mul_pow_sub_old_le {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (n : Fin N) (k : ℕ)
    (a : Fin 2 → PerceptronSpin N) :
    |((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) *
        (partialOverlap q (Finset.Ici n.castSucc) (snocReplicas a 0) (snocReplicas a 1) ^
            (2 * k + 1) - oldPartialOverlap q n (fun l => (a l).1) ^ (2 * k + 1))| ≤
      (4 * (2 * (k : ℝ) + 1) / ((N : ℝ) + 1)) *
        (partialOverlap q (Finset.Ici n.castSucc) (snocReplicas a 0) (snocReplicas a 1) ^ (2 * k) +
          partialOverlap q ((Finset.Ici n.castSucc).erase (Fin.last N))
            (snocReplicas a 0) (snocReplicas a 1) ^ (2 * k)) := by
  set A := partialOverlap q (Finset.Ici n.castSucc) (snocReplicas a 0) (snocReplicas a 1) with hA
  set A' := oldPartialOverlap q n (fun l => (a l).1) with hA'
  have heps : |(((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q| ≤ 2 :=
    Int.abs_units_cast_mul_sub_le_two (a 0).2 (a 1).2 hq
  have hsub : |A - A'| ≤ 2 / ((N : ℝ) + 1) := by
    have hL : 0 < ((N : ℝ) + 1)⁻¹ := by positivity
    have hdiff : A - A' = ((N : ℝ) + 1)⁻¹ * ((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) :=
      partialOverlap_snocReplicas_sub_old q n a
    rw [hdiff, abs_mul, abs_of_pos hL, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left heps hL.le
  have hsum0 : 0 ≤ A ^ (2 * k) + A' ^ (2 * k) :=
    add_nonneg (Even.pow_nonneg ⟨k, by ring⟩ _) (Even.pow_nonneg ⟨k, by ring⟩ _)
  have hodd : |A ^ (2 * k + 1) - A' ^ (2 * k + 1)| ≤
      (2 * (k : ℝ) + 1) * (2 / ((N : ℝ) + 1)) * (A ^ (2 * k) + A' ^ (2 * k)) :=
    (abs_pow_odd_sub_pow_odd_le k A A').trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub (by positivity)) hsum0
  rw [abs_mul, partialOverlap_erase_last_snocReplicas, ← hA']
  calc |(((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q| * |A ^ (2 * k + 1) - A' ^ (2 * k + 1)|
      ≤ 2 * ((2 * (k : ℝ) + 1) * (2 / ((N : ℝ) + 1)) * (A ^ (2 * k) + A' ^ (2 * k))) :=
        mul_le_mul heps hodd (abs_nonneg _) zero_le_two
    _ = (4 * (2 * (k : ℝ) + 1) / ((N : ℝ) + 1)) * (A ^ (2 * k) + A' ^ (2 * k)) := by ring

/-- Eq. (2.97): the decoupled endpoint `t = 0` is small. -/
private lemma abs_interpSPAvg_zero_le (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    {s q r : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr0 : 0 ≤ r)
    (hq : q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1)
    (hdom : ∀ F : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ, (∀ σ, 0 ≤ F σ) →
      interpSPAvg u M s q r (s * r).toNNReal 0 (fun a => F (snocReplicas a)) ≤
        2 * interpFieldAvg u M s q r F)
    (n : Fin N) (k : ℕ)
    (ih : ∀ m : Fin (N + 1),
      interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        partialOverlap q (Finset.Ici m) (τ 0) (τ 1) ^ (2 * k)) ≤
        (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k) :
    |interpSPAvg u M s q r (s * r).toNNReal 0 (fun a : Fin 2 → PerceptronSpin N =>
        ((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) *
          partialOverlap q (Finset.Ici n.castSucc) (snocReplicas a 0) (snocReplicas a 1) ^
            (2 * k + 1))| ≤
      (2 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1)) *
        (64 * ((k : ℝ) + 1) / ((N : ℝ) + 1)) ^ (k + 1) := by
  have hqm : q ∈ Icc (0 : ℝ) 1 := by rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  have hL : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let H (τ : Fin 2 → Fin (N + 1) → ℤˣ) : ℝ :=
    (4 * (2 * (k : ℝ) + 1) / ((N : ℝ) + 1)) *
      (partialOverlap q (Finset.Ici n.castSucc) (τ 0) (τ 1) ^ (2 * k) +
        partialOverlap q ((Finset.Ici n.castSucc).erase (Fin.last N)) (τ 0) (τ 1) ^ (2 * k))
  have hH0 (τ) : 0 ≤ H τ := mul_nonneg (by positivity)
    (add_nonneg (Even.pow_nonneg ⟨k, by ring⟩ _) (Even.pow_nonneg ⟨k, by ring⟩ _))
  have hH : interpFieldAvg u M s q r H ≤
      (8 * (2 * (k : ℝ) + 1) / ((N : ℝ) + 1)) * (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k := by
    have herase := interpFieldAvg_partialOverlap_erase_last (M := M) hu s q r n.castSucc
      (by simp) k
    rw [interpFieldAvg_const_mul, interpFieldAvg_add hu hB, herase]
    calc (4 * (2 * (k : ℝ) + 1) / ((N : ℝ) + 1)) * _
        ≤ (4 * (2 * (k : ℝ) + 1) / ((N : ℝ) + 1)) *
            ((64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k + (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k) :=
          mul_le_mul_of_nonneg_left (add_le_add (ih _) (ih _)) (by positivity)
      _ = _ := by ring
  rw [interpSPAvg_zero_eq_sub_old hu hB hs hr0 hq n]
  refine (abs_interpSPAvg_le hu hB s q r _ 0 (H := fun a => H (snocReplicas a))
    (abs_last_mul_pow_sub_old_le hqm n k)).trans ?_
  refine (hdom H hH0).trans <| (mul_le_mul_of_nonneg_left hH zero_le_two).trans ?_
  refine le_trans (le_of_eq ?_) (mul_div_mul_pow_le_succ_pow k hL)
  ring

/-! ### The derivative along the path -/

/-- `ν_{s,t}(|f|^{(2k+2)/(2k+1)})^{(2k+1)/(2k+2)} ≤ 4 ν_s(A^{2k+2})^{(2k+1)/(2k+2)}`. -/
private lemma rpow_interpSPAvg_abs_rpow_le (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    {s q r : ℝ} (v : ℝ≥0) (t : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (k : ℕ) {τ : ℝ}
    (hτ : τ = (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1))
    (A : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ)
    (hdom : ∀ F : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ, (∀ σ, 0 ≤ F σ) →
      interpSPAvg u M s q r v t (fun a => F (snocReplicas a)) ≤ 2 * interpFieldAvg u M s q r F) :
    interpSPAvg u M s q r v t (fun a : Fin 2 → PerceptronSpin N =>
        |((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) * A (snocReplicas a) ^ (2 * k + 1)| ^ τ) ^
          (1 / τ) ≤
      4 * interpFieldAvg u M s q r (fun σ => A σ ^ (2 * k + 2)) ^ (1 / τ) := by
  have hm : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hτ1 : 1 ≤ τ := by rw [hτ, one_le_div hm]; linarith
  have hτ0 : 0 ≤ τ := by linarith
  have hA0 (σ) : 0 ≤ A σ ^ (2 * k + 2) := Even.pow_nonneg ⟨k + 1, by ring⟩ _
  have hpt (a : Fin 2 → PerceptronSpin N) :
      |((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) * A (snocReplicas a) ^ (2 * k + 1)| ^ τ ≤
        (2 : ℝ) ^ τ * A (snocReplicas a) ^ (2 * k + 2) := by
    have heps : |(((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q| ≤ 2 :=
      Int.abs_units_cast_mul_sub_le_two (a 0).2 (a 1).2 hq
    have hexp : ((2 * k + 1 : ℕ) : ℝ) * τ = ((2 * k + 2 : ℕ) : ℝ) := by
      rw [hτ]; push_cast; field_simp
    have hpow : (|A (snocReplicas a)| ^ (2 * k + 1)) ^ τ = A (snocReplicas a) ^ (2 * k + 2) := by
      rw [← Real.rpow_natCast_mul (abs_nonneg _), hexp, Real.rpow_natCast,
        Even.pow_abs ⟨k + 1, by ring⟩]
    rw [abs_mul, abs_pow]
    refine (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right heps (by positivity)) hτ0).trans_eq ?_
    rw [Real.mul_rpow zero_le_two (by positivity), hpow]
  have hle := (interpSPAvg_mono (M := M) hu hB s q r v t hpt).trans_eq
    (interpSPAvg_const_mul u s q r v t ((2 : ℝ) ^ τ) fun a => A (snocReplicas a) ^ (2 * k + 2))
  have hle' := hle.trans (mul_le_mul_of_nonneg_left (hdom _ hA0) (by positivity))
  refine (Real.rpow_le_rpow ?_ hle' (by positivity)).trans
    (rpow_two_rpow_mul_two_mul_le hτ1 (interpFieldAvg_nonneg u s q r hA0))
  exact interpSPAvg_nonneg u s q r v t fun _ => Real.rpow_nonneg (abs_nonneg _) _

/-- The `L^{2k+2}` norm of the full overlap under `ν_{s,t}`. -/
private lemma rpow_interpSPAvg_overlap_le (s q r : ℝ) (v : ℝ≥0) (t : ℝ) (k : ℕ)
    (hdom : ∀ F : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ, (∀ σ, 0 ≤ F σ) →
      interpSPAvg u M s q r v t (fun a => F (snocReplicas a)) ≤ 2 * interpFieldAvg u M s q r F) :
    interpSPAvg u M s q r v t (fun a : Fin 2 → PerceptronSpin N =>
        |((∑ i, (((a 0).1 i : ℤ) : ℝ) * (((a 1).1 i : ℤ) : ℝ)) +
          (((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ)) / (N + 1) - q| ^ (2 * (k : ℝ) + 2)) ^
          (1 / (2 * (k : ℝ) + 2)) ≤
      2 * interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        partialOverlap q (Finset.Ici 0) (τ 0) (τ 1) ^ (2 * k + 2)) ^ (1 / (2 * (k : ℝ) + 2)) := by
  have h0 (σ : Fin 2 → Fin (N + 1) → ℤˣ) :
      0 ≤ partialOverlap q (Finset.Ici 0) (σ 0) (σ 1) ^ (2 * k + 2) :=
    Even.pow_nonneg ⟨k + 1, by ring⟩ _
  have hpow (a : Fin 2 → PerceptronSpin N) :
      |((∑ i, (((a 0).1 i : ℤ) : ℝ) * (((a 1).1 i : ℤ) : ℝ)) +
          (((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ)) / (N + 1) - q| ^ (2 * (k : ℝ) + 2) =
        partialOverlap q (Finset.Ici 0) (snocReplicas a 0) (snocReplicas a 1) ^ (2 * k + 2) := by
    have hcast : (2 * (k : ℝ) + 2) = ((2 * k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [partialOverlap_zero_snocReplicas, hcast, Real.rpow_natCast,
      Even.pow_abs ⟨k + 1, by ring⟩]
  simp only [hpow]
  have hk : (1 : ℝ) ≤ 2 * (k : ℝ) + 2 := by
    have : (0 : ℝ) ≤ k := by positivity
    linarith
  exact (Real.rpow_le_rpow (interpSPAvg_nonneg u s q r v t fun a => h0 _) (hdom _ h0)
    (by positivity)).trans (rpow_two_mul_le hk (interpFieldAvg_nonneg u s q r h0))

/-- The `1 / (N + 1)` remainder of the derivative bound. -/
private lemma interpSPAvg_abs_le (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    {s q r : ℝ} (v : ℝ≥0) (t : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) (n : Fin (N + 1)) (k : ℕ)
    (hdom : ∀ F : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ, (∀ σ, 0 ≤ F σ) →
      interpSPAvg u M s q r v t (fun a => F (snocReplicas a)) ≤ 2 * interpFieldAvg u M s q r F)
    (ih : interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        partialOverlap q (Finset.Ici n) (τ 0) (τ 1) ^ (2 * k)) ≤
        (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k) :
    interpSPAvg u M s q r v t (fun a : Fin 2 → PerceptronSpin N =>
        |((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) *
          partialOverlap q (Finset.Ici n) (snocReplicas a 0) (snocReplicas a 1) ^ (2 * k + 1)|) ≤
      8 * (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k := by
  set A := partialOverlap (N := N) q (Finset.Ici n) with hA
  have hA0 (σ : Fin 2 → Fin (N + 1) → ℤˣ) : 0 ≤ A (σ 0) (σ 1) ^ (2 * k) :=
    Even.pow_nonneg ⟨k, by ring⟩ _
  have hpt (a : Fin 2 → PerceptronSpin N) :
      |((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) *
          A (snocReplicas a 0) (snocReplicas a 1) ^ (2 * k + 1)| ≤
        4 * A (snocReplicas a 0) (snocReplicas a 1) ^ (2 * k) := by
    have heps : |(((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q| ≤ 2 :=
      Int.abs_units_cast_mul_sub_le_two (a 0).2 (a 1).2 hq
    have hA2 : |A (snocReplicas a 0) (snocReplicas a 1)| ≤ 2 := abs_partialOverlap_le_two hq _ _ _
    have h0 := hA0 (snocReplicas a)
    rw [abs_mul, abs_pow, pow_succ, Even.pow_abs ⟨k, by ring⟩]
    calc _ ≤ 2 * (A (snocReplicas a 0) (snocReplicas a 1) ^ (2 * k) * 2) :=
          mul_le_mul heps (mul_le_mul_of_nonneg_left hA2 h0)
            (mul_nonneg h0 (abs_nonneg _)) zero_le_two
      _ = _ := by ring
  have hle := (interpSPAvg_mono (M := M) hu hB s q r v t hpt).trans_eq
    (interpSPAvg_const_mul u s q r v t 4
      fun a => A (snocReplicas a 0) (snocReplicas a 1) ^ (2 * k))
  refine (hle.trans (mul_le_mul_of_nonneg_left (hdom _ hA0) (by norm_num))).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih zero_le_two) (by norm_num)).trans
    (le_of_eq (by ring))

/-- Eq. (2.98): combining Hölder's inequality with the derivative bound. -/
private lemma derivative_bound_le (k : ℕ) {L K X Y I Vn V0 : ℝ} (hL : 0 < L)
    (hK : K ≤ 1 / 32) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hI0 : 0 ≤ I) (hVn : 0 ≤ Vn) (hV0 : 0 ≤ V0)
    {p p' : ℝ} (hp : p.HolderConjugate p') (hX : X ≤ 4 * Vn ^ (1 / p))
    (hY : Y ≤ 2 * V0 ^ (1 / p')) (hI : I ≤ 8 * (64 * (k : ℝ) / L) ^ k) :
    K * (X * Y + 1 / L * I) ≤ (1 / 4) * Vn + (1 / 4) * V0 +
      (1 / (256 * ((k : ℝ) + 1))) * (64 * ((k : ℝ) + 1) / L) ^ (k + 1) := by
  have hXY : X * Y ≤ 8 * (Vn + V0) := by
    calc X * Y ≤ (4 * Vn ^ (1 / p)) * (2 * V0 ^ (1 / p')) :=
          mul_le_mul hX hY hY0 (by positivity)
      _ = 8 * (Vn ^ (1 / p) * V0 ^ (1 / p')) := by ring
      _ ≤ 8 * (Vn + V0) :=
          mul_le_mul_of_nonneg_left (rpow_inv_mul_rpow_inv_le_add hp hVn hV0) (by norm_num)
  have hrem : (1 / 32) * (1 / L * I) ≤
      (1 / (256 * ((k : ℝ) + 1))) * (64 * ((k : ℝ) + 1) / L) ^ (k + 1) := by
    refine le_trans ?_ (one_div_mul_pow_le_succ_pow k hL)
    have h := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 1 / L)
    refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
    field_simp; ring
  calc K * (X * Y + 1 / L * I) ≤ (1 / 32) * (X * Y + 1 / L * I) :=
        mul_le_mul_of_nonneg_right hK
          (add_nonneg (mul_nonneg hX0 hY0) (mul_nonneg (by positivity) hI0))
    _ = (1 / 32) * (X * Y) + (1 / 32) * (1 / L * I) := by ring
    _ ≤ (1 / 32) * (8 * (Vn + V0)) +
          (1 / (256 * ((k : ℝ) + 1))) * (64 * ((k : ℝ) + 1) / L) ^ (k + 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hXY (by norm_num)) hrem
    _ = _ := by ring

/-! ### The one-step estimate -/

/-- **One-step estimate Eq. (2.98) for a partial overlap `A_n`, `n < N`:** assuming the domination
of `ν_{s,t}` by `ν_s`, the derivative bound along the path, and `ν_s(A_m^{2k}) ≤ (64k/(N+1))^k`
for all `m`. -/
theorem interpFieldAvg_partialOverlap_step (hu : Continuous u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    {s q r K : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr0 : 0 ≤ r)
    (hq : q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1) (hK : K ≤ 1 / 32)
    (hder : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ (f : (Fin 2 → PerceptronSpin N) → ℝ) {p₁ p₂ : ℝ},
      p₁.HolderConjugate p₂ → ∃ d',
        HasDerivAt (fun t' => interpSPAvg u M s q r (s * r).toNNReal t' f) d' t ∧
        |d'| ≤ K *
          (interpSPAvg u M s q r (s * r).toNNReal t (fun a => |f a| ^ p₁) ^ (1 / p₁) *
              interpSPAvg u M s q r (s * r).toNNReal t (fun a : Fin 2 → PerceptronSpin N =>
                |((∑ i, (((a 0).1 i : ℤ) : ℝ) * (((a 1).1 i : ℤ) : ℝ)) +
                  (((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ)) / (N + 1) - q| ^ p₂) ^ (1 / p₂) +
            1 / (N + 1) * interpSPAvg u M s q r (s * r).toNNReal t (fun a => |f a|)))
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, ∀ F : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ, (∀ σ, 0 ≤ F σ) →
      interpSPAvg u M s q r (s * r).toNNReal t (fun a => F (snocReplicas a)) ≤
        2 * interpFieldAvg u M s q r F)
    (n : Fin N) (k : ℕ)
    (ih : ∀ m : Fin (N + 1),
      interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        partialOverlap q (Finset.Ici m) (τ 0) (τ 1) ^ (2 * k)) ≤
        (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k) :
    interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        partialOverlap q (Finset.Ici n.castSucc) (τ 0) (τ 1) ^ (2 * k + 2)) ≤
      (1 / 4) * interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
          partialOverlap q (Finset.Ici n.castSucc) (τ 0) (τ 1) ^ (2 * k + 2)) +
        (1 / 4) * interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
          partialOverlap q (Finset.Ici 0) (τ 0) (τ 1) ^ (2 * k + 2)) +
        (1 / 2) * (64 * ((k : ℝ) + 1) / ((N : ℝ) + 1)) ^ (k + 1) := by
  let V (m : Fin (N + 1)) := interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
    partialOverlap q (Finset.Ici m) (τ 0) (τ 1) ^ (2 * k + 2))
  have hum : Measurable u := hu.measurable
  have hBle : ∀ x, u x ≤ B := fun x => (le_abs_self _).trans (hB x)
  have hqm : q ∈ Icc (0 : ℝ) 1 := by rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  have hL : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hV (m) : 0 ≤ V m :=
    interpFieldAvg_nonneg u s q r fun _ => Even.pow_nonneg ⟨k + 1, by ring⟩ _
  let f (a : Fin 2 → PerceptronSpin N) : ℝ :=
    ((((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ) - q) *
      partialOverlap q (Finset.Ici n.castSucc) (snocReplicas a 0) (snocReplicas a 1) ^ (2 * k + 1)
  let g (t : ℝ) : ℝ := interpSPAvg u M s q r (s * r).toNNReal t f
  let E : ℝ := (64 * ((k : ℝ) + 1) / ((N : ℝ) + 1)) ^ (k + 1)
  have hstart : V n.castSucc ≤ g 1 :=
    interpFieldAvg_partialOverlap_le_interpSPAvg_one hum hBle s q r _ _ k
  have hzero : |g 0| ≤ (2 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1)) * E :=
    abs_interpSPAvg_zero_le hum hBle hs hr0 hq (hdom 0 ⟨le_rfl, zero_le_one⟩) n k ih
  have hconj : ((2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 1)).HolderConjugate (2 * (k : ℝ) + 2) := by
    have h := Real.HolderConjugate.succ_div_self (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1)
    simpa only [show (2 * (k : ℝ) + 1) + 1 = 2 * (k : ℝ) + 2 by ring] using h
  have hderiv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ d', HasDerivAt g d' t ∧
      |d'| ≤ (1 / 4) * V n.castSucc + (1 / 4) * V 0 + (1 / (256 * ((k : ℝ) + 1))) * E := by
    have hdt := hdom t ⟨ht.1.le, ht.2.le⟩
    obtain ⟨d', hd', hbd⟩ := hder t ht f hconj
    refine ⟨d', hd', hbd.trans ?_⟩
    exact derivative_bound_le k hL hK
      (Real.rpow_nonneg (interpSPAvg_nonneg u s q r _ t fun _ =>
        Real.rpow_nonneg (abs_nonneg _) _) _)
      (Real.rpow_nonneg (interpSPAvg_nonneg u s q r _ t fun _ =>
        Real.rpow_nonneg (abs_nonneg _) _) _)
      (interpSPAvg_nonneg u s q r _ t fun _ => abs_nonneg _) (hV _) (hV _) hconj
      (rpow_interpSPAvg_abs_rpow_le hum hBle _ t hqm k rfl
        (fun σ => partialOverlap q (Finset.Ici n.castSucc) (σ 0) (σ 1)) hdt)
      (rpow_interpSPAvg_overlap_le s q r _ t k hdt)
      (interpSPAvg_abs_le hum hBle _ t hqm _ k hdt (ih _))
  have hcont : ContinuousOn g (Icc 0 1) :=
    continuousOn_interpSPAvg hu hB s q r _ f
  have hinc : |g 1 - g 0| ≤
      (1 / 4) * V n.castSucc + (1 / 4) * V 0 + (1 / (256 * ((k : ℝ) + 1))) * E := by
    have h := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hcont hderiv
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h
  have hcoef :
      (2 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1)) + 1 / (256 * ((k : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hE : 0 ≤ E := by positivity
  have := mul_le_mul_of_nonneg_right hcoef hE
  linarith [(abs_le.1 hinc).2, le_abs_self (g 0)]

/-! ### Induction on the order of the moment -/

/-- The partial overlap reduced to the last site satisfies the moment bound outright. -/
private lemma interpFieldAvg_partialOverlap_last_le (hu : Measurable u) {B : ℝ}
    (hB : ∀ x, u x ≤ B) (s r : ℝ) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        partialOverlap q (Finset.Ici (Fin.last N)) (τ 0) (τ 1) ^ (2 * (k + 1))) ≤
      (64 * ((k : ℝ) + 1) / ((N : ℝ) + 1)) ^ (k + 1) := by
  refine interpFieldAvg_le_of_forall_abs_le hu hB s q r fun τ => ?_
  have hIci : Finset.Ici (Fin.last N) = {Fin.last N} := by
    ext i; simp [Fin.last_le_iff]
  have hL : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have habs : |partialOverlap q (Finset.Ici (Fin.last N)) (τ 0) (τ 1)| ≤ 2 / ((N : ℝ) + 1) := by
    have hval : partialOverlap q (Finset.Ici (Fin.last N)) (τ 0) (τ 1) =
        ((N : ℝ) + 1)⁻¹ * (((τ 0 (Fin.last N) : ℤ) : ℝ) * ((τ 1 (Fin.last N) : ℤ) : ℝ) - q) := by
      rw [partialOverlap_def, hIci, Finset.sum_singleton]
    rw [hval, abs_mul, abs_of_pos (inv_pos.2 hL), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (Int.abs_units_cast_mul_sub_le_two _ _ hq)
      (inv_pos.2 hL).le
  have hsq : partialOverlap q (Finset.Ici (Fin.last N)) (τ 0) (τ 1) ^ 2 ≤
      64 * ((k : ℝ) + 1) / ((N : ℝ) + 1) := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) hL]
    have hN : (0 : ℝ) ≤ N := by positivity
    have hk : (0 : ℝ) ≤ k := by positivity
    nlinarith [mul_nonneg hk (mul_nonneg hL.le hL.le), mul_nonneg hN hL.le]
  rw [abs_of_nonneg (Even.pow_nonneg ⟨k + 1, by ring⟩ _), pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) hsq _

/-- **Moment bounds for all partial overlaps (Eq. (2.95)):**
`ν_s(A_n^{2k}) ≤ (64 k / (N + 1))^k`, assuming the domination of `ν_{s,t}` by `ν_s` and the
derivative bound along the path. -/
theorem interpFieldAvg_partialOverlap_pow_le (hu : Continuous u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    {s q r K : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hr0 : 0 ≤ r)
    (hq : q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1) (hK : K ≤ 1 / 32)
    (hder : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ (f : (Fin 2 → PerceptronSpin N) → ℝ) {p₁ p₂ : ℝ},
      p₁.HolderConjugate p₂ → ∃ d',
        HasDerivAt (fun t' => interpSPAvg u M s q r (s * r).toNNReal t' f) d' t ∧
        |d'| ≤ K *
          (interpSPAvg u M s q r (s * r).toNNReal t (fun a => |f a| ^ p₁) ^ (1 / p₁) *
              interpSPAvg u M s q r (s * r).toNNReal t (fun a : Fin 2 → PerceptronSpin N =>
                |((∑ i, (((a 0).1 i : ℤ) : ℝ) * (((a 1).1 i : ℤ) : ℝ)) +
                  (((a 0).2 : ℤ) : ℝ) * (((a 1).2 : ℤ) : ℝ)) / (N + 1) - q| ^ p₂) ^ (1 / p₂) +
            1 / (N + 1) * interpSPAvg u M s q r (s * r).toNNReal t (fun a => |f a|)))
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1, ∀ F : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ, (∀ σ, 0 ≤ F σ) →
      interpSPAvg u M s q r (s * r).toNNReal t (fun a => F (snocReplicas a)) ≤
        2 * interpFieldAvg u M s q r F)
    (k : ℕ) (m : Fin (N + 1)) :
    interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        partialOverlap q (Finset.Ici m) (τ 0) (τ 1) ^ (2 * k)) ≤
      (64 * (k : ℝ) / ((N : ℝ) + 1)) ^ k := by
  have hqm : q ∈ Icc (0 : ℝ) 1 := by rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  have hBle : ∀ x, u x ≤ B := fun x => (le_abs_self _).trans (hB x)
  induction k generalizing m with
  | zero => exact interpFieldAvg_le_of_forall_abs_le hu.measurable hBle s q r fun _ => by simp
  | succ k ih =>
    have hstep (n : Fin N) := interpFieldAvg_partialOverlap_step hu hB hs hr0 hq hK hder hdom n k ih
    have hlast := interpFieldAvg_partialOverlap_last_le (N := N) (M := M)
      hu.measurable hBle s r hqm k
    rw [show 2 * (k + 1) = 2 * k + 2 by ring] at hlast ⊢
    rw [Nat.cast_add_one]
    have h0 : interpFieldAvg u M s q r (fun τ : Fin 2 → Fin (N + 1) → ℤˣ =>
        partialOverlap q (Finset.Ici 0) (τ 0) (τ 1) ^ (2 * k + 2)) ≤
        (64 * ((k : ℝ) + 1) / ((N : ℝ) + 1)) ^ (k + 1) := by
      rcases Nat.eq_zero_or_pos N with hN | hN
      · have h : (0 : Fin (N + 1)) = Fin.last N := by ext; simp [hN]
        rwa [h]
      · have h := hstep ⟨0, hN⟩
        rw [show (⟨0, hN⟩ : Fin N).castSucc = 0 from rfl] at h
        linarith
    induction m using Fin.lastCases with
    | last => exact hlast
    | cast n => linarith [hstep n]

end SpinGlasses
