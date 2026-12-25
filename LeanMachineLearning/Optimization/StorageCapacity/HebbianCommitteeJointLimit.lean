/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.LocalLimit.DeMoivreLaplace

/-!
# Joint width–load limits of a Hebbian committee machine do not coincide

In the Hebbian treelike committee machine with one input per branch (`K = N = P`, load `1`), readout
`v = 1` and Heaviside branch activation, the preactivation of a branch on a stored pattern with
label `1` is `(Sₙ + 1) / √(n + 1)`, where `Sₙ` is a sum of `n = P - 1` independent signs. Hence the
mean internal field minus its crosstalk-only value is
`√(n + 1) (P(0 ≤ (Sₙ + 1) / √(n + 1)) - 1 / 2)`. It has different limits along odd and even `n`,
so it does not converge. This disproves the statement that all limits with `N / P` fixed and
`K = O(N)` coincide for arbitrary activations.

## Main results

* `ProbabilityTheory.tendsto_hebbianCommittee_signal_two_mul`: the limit is `1 / √(2π)` for odd `P`.
* `ProbabilityTheory.tendsto_hebbianCommittee_signal_two_mul_add_one`: the limit is `√(2 / π)` for
  even `P`.
* `ProbabilityTheory.not_exists_tendsto_hebbianCommittee_signal`: there is no limit.

## References

* J. A. Zavatone-Veth, *Exactly solvable models of neural networks*, PhD thesis, Harvard
  University, 2024, Section 7.3. The counterexample is not in the thesis.
-/

public section

open Filter MeasureTheory Real TauCeti.Probability
open scoped Topology Nat unitInterval

namespace ProbabilityTheory

/-- The number of positive signs among `n` independent Rademacher signs is binomial. -/
private lemma hasLaw_card_pos_rademacher (n : ℕ) :
    HasLaw (fun ω : Fin n → ℝ => ∑ i, if ω i = 1 then 1 else 0)
      Bin(n, ⟨1 / 2, by norm_num, by norm_num⟩)
      (Measure.pi fun _ : Fin n => rademacherMeasure) := by
  set f : ℝ → ℕ := fun x => if x = 1 then 1 else 0 with hf
  have hfm : Measurable f := Measurable.ite (measurableSet_singleton 1) (by fun_prop) (by fun_prop)
  have hber : HasLaw f Ber((1 : ℕ), 0, ⟨1 / 2, by norm_num, by norm_num⟩) rademacherMeasure := by
    refine ⟨hfm.aemeasurable, ?_⟩
    rw [rademacherMeasure_eq, Measure.map_add _ _ hfm, Measure.map_smul _ hfm.aemeasurable,
      Measure.map_smul _ hfm.aemeasurable, Measure.map_dirac' hfm, Measure.map_dirac' hfm,
      bernoulliMeasure_def, add_comm]
    have h1 : f 1 = 1 := ite_eq_left rfl
    have h2 : f (-1) = 0 := ite_eq_right (by norm_num)
    rw [h1, h2]
    congr 2
    exact NNReal.eq (by norm_num)
  have h := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    (P := Measure.pi fun _ : Fin n => rademacherMeasure) (X := fun i ω => f (ω i))
    (iIndepFun_pi fun _ => hfm.aemeasurable)
    fun i => hber.comp
      (measurePreserving_eval (fun _ : Fin n => rademacherMeasure) i).hasLaw
  rwa [Fintype.card_fin] at h

/-- The upper half of the `n`-th row of Pascal's triangle gives the probability that a sum of `n`
independent signs is at least `-1`. -/
private lemma measureReal_neg_one_le_sum_rademacher (m n : ℕ) (hn : n = 2 * m ∨ n = 2 * m + 1) :
    (Measure.pi fun _ : Fin n => rademacherMeasure).real {ω | -1 ≤ ∑ i, ω i} =
      (∑ k ∈ Finset.Ico m (n + 1), (n.choose k : ℝ)) / 2 ^ n := by
  set q : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hB := hasLaw_card_pos_rademacher n
  have hae : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => rademacherMeasure), ∀ i, ω i = 1 ∨ ω i = -1 :=
    ae_all_iff.2 fun i => (measurePreserving_eval
      (fun _ : Fin n => rademacherMeasure) i).quasiMeasurePreserving.ae
      (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id)
  have h1 : (Measure.pi fun _ : Fin n => rademacherMeasure).real {ω | -1 ≤ ∑ i, ω i} =
      Bin(n, q).real {k | n ≤ 2 * k + 1} := by
    rw [← hB.map_eq, map_measureReal_apply_of_aemeasurable hB.aemeasurable .of_discrete]
    refine measureReal_congr ?_
    filter_upwards [hae] with ω hω
    have hsum : ∑ i, ω i = 2 * ((∑ i, if ω i = 1 then 1 else 0 : ℕ) : ℝ) - n := by
      have hi (i : Fin n) : ω i = 2 * (((if ω i = 1 then 1 else 0 : ℕ)) : ℝ) - 1 := by
        rcases hω i with h | h <;> rw [h] <;> norm_num
      rw [Finset.sum_congr rfl fun i _ => hi i]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_one]
    change -1 ≤ ∑ i, ω i ↔ n ≤ 2 * (∑ i, if ω i = 1 then 1 else 0) + 1
    rw [hsum, ← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  have h2 : Bin(n, q).real {k | n ≤ 2 * k + 1} =
      Bin(n, q).real (Finset.Ico m (n + 1) : Set ℕ) := by
    refine measureReal_congr ?_
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, q)))] with k hk
    change n ≤ 2 * k + 1 ↔ k ∈ Finset.Ico m (n + 1)
    simp only [id_eq] at hk
    rw [Finset.mem_Ico]
    omega
  rw [h1, h2, ← sum_measureReal_singleton, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by
    rw [Finset.mem_Ico] at hk
    omega
  have hq : (q : ℝ) = 1 / 2 := rfl
  rw [binomial_real_singleton, hq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc,
    ← pow_add, Nat.add_sub_cancel' hkn, one_div_pow, mul_one_div]

private lemma sum_Ico_choose_two_mul (m : ℕ) :
    2 * ∑ k ∈ Finset.Ico m (2 * m + 1), (2 * m).choose k = 4 ^ m + m.centralBinom := by
  have htail : ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), (2 * m).choose k =
      ∑ k ∈ Finset.range m, (2 * m).choose k := by
    rw [Finset.sum_Ico_eq_sum_range, show 2 * m + 1 - (m + 1) = m by omega,
      ← Finset.sum_range_reflect (fun k => (2 * m).choose k) m]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact Nat.choose_symm_of_eq_add (by omega)
  have htot := Nat.sum_range_choose (2 * m)
  rw [← Finset.sum_range_add_sum_Ico _ (show m ≤ 2 * m + 1 by omega), pow_mul] at htot
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at htot
  rw [Finset.sum_eq_sum_Ico_succ_bot (show m < 2 * m + 1 by omega), htail] at htot ⊢
  rw [Nat.centralBinom_eq_two_mul_choose]
  omega

private lemma sum_Ico_choose_two_mul_add_one (m : ℕ) :
    2 * ∑ k ∈ Finset.Ico m (2 * m + 1 + 1), (2 * m + 1).choose k =
      2 * 4 ^ m + (m + 1).centralBinom := by
  have htot := Nat.sum_range_choose (2 * m + 1)
  rw [← Finset.sum_range_add_sum_Ico _ (show m ≤ 2 * m + 1 + 1 by omega), pow_succ, pow_mul]
    at htot
  have hhalf := Nat.sum_range_choose_halfway m
  rw [Finset.sum_range_succ] at hhalf
  have hc : (m + 1).centralBinom = 2 * (2 * m + 1).choose m := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      Nat.choose_succ_succ', Nat.choose_symm_half]
    ring
  norm_num at htot
  omega

/-- `√(π n) C(2n, n) / 4ⁿ → 1`, the central case of the de Moivre–Laplace theorem. -/
private lemma tendsto_sqrt_pi_mul_centralBinom :
    Tendsto (fun n : ℕ => √(π * n) * ((n.centralBinom : ℝ) / 4 ^ n)) atTop (𝓝 1) := by
  have h := tendsto_sqrt_mul_map_cast_binomial_two_mul (k := fun _ => 0) (x := 0) (by simp)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero] at h
  refine h.congr fun n => ?_
  rw [add_zero, ← Int.cast_natCast (R := ℤ) n, Int.cast_id, map_cast_binomial_real_singleton,
    Nat.centralBinom_eq_two_mul_choose]
  change _ * (_ * (1 / 2 : ℝ) ^ n * (1 - 1 / 2) ^ (2 * n - n)) = _
  rw [show 2 * n - n = n by omega, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc,
    ← mul_pow, show (1 : ℝ) / 2 * (1 / 2) = 1 / 4 by norm_num, one_div_pow, mul_one_div]

private lemma setOf_zero_le_shifted_div (n : ℕ) :
    {ω : Fin n → ℝ | 0 ≤ (∑ i, ω i + 1) / √(n + 1)} = {ω | -1 ≤ ∑ i, ω i} := by
  ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, le_div_iff₀ (by positivity), zero_mul,
    neg_le_iff_add_nonneg]

/-- **Odd `P`** (`n = P - 1 = 2m`): the signal of the Heaviside committee with one input per branch
tends to `1 / √(2π)`, the value predicted by the thesis (7.23). -/
theorem tendsto_hebbianCommittee_signal_two_mul :
    Tendsto (fun m : ℕ => √((2 * m : ℕ) + 1) *
      ((Measure.pi fun _ : Fin (2 * m) => rademacherMeasure).real
        {ω | 0 ≤ (∑ i, ω i + 1) / √((2 * m : ℕ) + 1)} - 1 / 2)) atTop (𝓝 (√(2 * π))⁻¹) := by
  have h0 : Tendsto (fun m : ℕ => √((2 + (m : ℝ)⁻¹) / π) / 2) atTop (𝓝 (√((2 + 0) / π) / 2)) :=
    (((tendsto_inv_atTop_nhds_zero_nat.const_add 2).div_const π).sqrt).div_const 2
  have hlim : √((2 + 0) / π) / 2 * 1 = (√(2 * π))⁻¹ := by
    rw [add_zero, mul_one, sqrt_div (by norm_num), sqrt_mul (by norm_num)]
    field_simp
    rw [sq_sqrt (by norm_num)]
  rw [← hlim]
  refine (h0.mul tendsto_sqrt_pi_mul_centralBinom).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hp : (Measure.pi fun _ : Fin (2 * m) => rademacherMeasure).real {ω | -1 ≤ ∑ i, ω i} -
      1 / 2 = (m.centralBinom : ℝ) / 4 ^ m / 2 := by
    rw [measureReal_neg_one_le_sum_rademacher m _ (.inl rfl),
      show (2 : ℝ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
    have h := congrArg (Nat.cast (R := ℝ)) (sum_Ico_choose_two_mul m)
    push_cast at h
    norm_num only
    field_simp
    linear_combination h
  have hs : √((2 + (m : ℝ)⁻¹) / π) * √(π * m) = √((2 * m : ℕ) + 1) := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  rw [setOf_zero_le_shifted_div, hp, ← hs]
  ring

/-- **Even `P`** (`n = P - 1 = 2m + 1`): the signal tends to `√(2 / π)`, twice the value along odd
`P`. -/
theorem tendsto_hebbianCommittee_signal_two_mul_add_one :
    Tendsto (fun m : ℕ => √((2 * m + 1 : ℕ) + 1) *
      ((Measure.pi fun _ : Fin (2 * m + 1) => rademacherMeasure).real
        {ω | 0 ≤ (∑ i, ω i + 1) / √((2 * m + 1 : ℕ) + 1)} - 1 / 2)) atTop (𝓝 (√(2 / π))) := by
  have h := (tendsto_sqrt_pi_mul_centralBinom.comp (tendsto_add_atTop_nat 1)).const_mul (√(2 / π))
  rw [mul_one] at h
  refine h.congr fun m => ?_
  have hp : (Measure.pi fun _ : Fin (2 * m + 1) => rademacherMeasure).real
      {ω | -1 ≤ ∑ i, ω i} - 1 / 2 = ((m + 1).centralBinom : ℝ) / 4 ^ (m + 1) := by
    rw [measureReal_neg_one_le_sum_rademacher m _ (.inr rfl),
      show (2 : ℝ) ^ (2 * m + 1) = 4 ^ m * 2 by rw [pow_succ, pow_mul]; norm_num,
      pow_succ (4 : ℝ)]
    have h := congrArg (Nat.cast (R := ℝ)) (sum_Ico_choose_two_mul_add_one m)
    push_cast at h
    norm_num only
    field_simp
    linear_combination 2 * h
  have hs : √(2 / π) * √(π * (m + 1 : ℕ)) = √((2 * m + 1 : ℕ) + 1) := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  rw [setOf_zero_le_shifted_div, hp, ← hs]
  simp only [Function.comp_apply]
  ring

/-- **The joint limit does not exist**: with `K = N = P` and Heaviside branches, the mean signal of
the Hebbian committee machine has no limit as `P → ∞`. -/
theorem not_exists_tendsto_hebbianCommittee_signal :
    ¬ ∃ L, Tendsto (fun n : ℕ => √(n + 1) *
      ((Measure.pi fun _ : Fin n => rademacherMeasure).real
        {ω | 0 ≤ (∑ i, ω i + 1) / √(n + 1)} - 1 / 2)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have he := tendsto_nhds_unique (hL.comp (tendsto_id.const_mul_atTop' two_pos))
    tendsto_hebbianCommittee_signal_two_mul
  have ho := tendsto_nhds_unique (hL.comp ((tendsto_add_atTop_nat 1).comp
    (tendsto_id.const_mul_atTop' two_pos))) tendsto_hebbianCommittee_signal_two_mul_add_one
  have h := he.symm.trans ho
  rw [sqrt_div (by norm_num), sqrt_mul (by norm_num)] at h
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  field_simp at h
  nlinarith

end ProbabilityTheory
