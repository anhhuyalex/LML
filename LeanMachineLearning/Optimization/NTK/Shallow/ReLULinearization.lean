/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.NTK.Shallow.SignConcentration
import LeanMachineLearning.Optimization.NTK.Foundations.Concentration

/-!
# Linearization of a shallow ReLU network at a Gaussian initialization

This file proves Lemma 4.1 in Section 4.2 of the deep learning theory notes (Telgarsky 2021). The
ReLU is not smooth, so the proof uses the Gaussian initialization `W₀`: `reluSignConcentration`
bounds the number of neurons whose sign changes under a bounded perturbation, and the Cauchy-Schwarz
inequality then gives

  `|f(x; W) − f₀(x; W)| ≤ (2B^{4/3} + B·ln(1/δ)^{1/4}) / m^{1/6}`

with probability at least `1 − δ`, uniformly over `‖W − W₀‖_F ≤ B`.

## Main results

* `NTK.badSet` : the neurons whose sign can change.
* `NTK.reluLinearizationBound` : Lemma 4.1 for the linearization at `W₀`.
* `NTK.reluLinearizationBound_secondOrder` : the bound for the linearization at `W` near `W₀`.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory NNReal Filter
open scoped Matrix

namespace NTK

open NeuralNetwork (relu threshold)

variable {d m : ℕ}

/-! ### Bad index sets for the ReLU proof -/

/-- Neurons whose row perturbation is at least the local cutoff `r`:
  `largePerturb r W W₀ = {j : ‖wⱼ − wⱼ₀‖₂ ≥ r}`. -/
noncomputable def largePerturb (r : ℝ) (W W₀ : Fin m → Fin d → ℝ) : Finset (Fin m) :=
  Finset.univ.filter (fun j =>
    r ≤ Real.sqrt (∑ k : Fin d, (W j k - W₀ j k) ^ 2))

/-- The union of the sign-ambiguous and large-perturbation index sets. -/
noncomputable def badSet (τ r : ℝ) (x : Fin d → ℝ) (W W₀ : Fin m → Fin d → ℝ) : Finset (Fin m) :=
  signAmbiguous τ x W₀ ∪ largePerturb r W W₀

/-- For neurons outside `badSet`, the sign of `wⱼᵀx` agrees with `wⱼ₀ᵀx`.
This is the key geometric observation: if `|wⱼ₀ᵀx| > τ‖x‖` and `‖wⱼ − wⱼ₀‖ < τ`,
then the sign cannot have flipped. -/
lemma sign_preserved_outside_badSet
    (τ : ℝ)
    (x : Fin d → ℝ)
    (W W₀ : Fin m → Fin d → ℝ)
    (j : Fin m) (hj : j ∉ badSet τ τ x W W₀) :
    (0 ≤ ∑ k : Fin d, W j k * x k) ↔
    (0 ≤ ∑ k : Fin d, W₀ j k * x k) := by
  have hj_ambig : j ∉ signAmbiguous τ x W₀ := fun h => hj (Finset.mem_union_left _ h)
  have hj_perturb : j ∉ largePerturb τ W W₀ := fun h => hj (Finset.mem_union_right _ h)
  rw [signAmbiguous, Finset.mem_filter, not_and, not_le] at hj_ambig
  have hA := hj_ambig (Finset.mem_univ j)
  rw [largePerturb, Finset.mem_filter, not_and, not_le] at hj_perturb
  have hB := hj_perturb (Finset.mem_univ j)
  have h_CS : |∑ k : Fin d, (W j k - W₀ j k) * x k| ≤
      Real.sqrt (∑ k : Fin d, (W j k - W₀ j k) ^ 2) * Real.sqrt (x ⬝ᵥ x) := by
    have h := abs_dotProduct_le_vecMulVec_frobenius_norm (fun k => W j k - W₀ j k) x
    rw [vecMulVec_frobenius_norm, dotProduct_self_eq_sum_sq (fun k => W j k - W₀ j k)] at h
    exact h
  have h_diff_bound : |∑ k : Fin d, W j k * x k - ∑ k : Fin d, W₀ j k * x k| ≤
      τ * Real.sqrt (x ⬝ᵥ x) := by
    have h_eq : ∑ k : Fin d, W j k * x k - ∑ k : Fin d, W₀ j k * x k =
        ∑ k : Fin d, (W j k - W₀ j k) * x k := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [h_eq]
    have h_le : Real.sqrt (∑ k : Fin d, (W j k - W₀ j k) ^ 2) * Real.sqrt (x ⬝ᵥ x) ≤
        τ * Real.sqrt (x ⬝ᵥ x) := by
      exact mul_le_mul_of_nonneg_right hB.le (Real.sqrt_nonneg _)
    exact h_CS.trans h_le
  have h_abs_diff : |∑ k : Fin d, W j k * x k - ∑ k : Fin d, W₀ j k * x k| <
      |∑ k : Fin d, W₀ j k * x k| :=
    h_diff_bound.trans_lt hA
  constructor
  · intro hW
    by_contra hW₀
    push Not at hW₀
    have h_sub : 0 ≤ ∑ k : Fin d, W j k * x k - ∑ k : Fin d, W₀ j k * x k :=
        sub_nonneg.mpr (hW₀.le.trans hW)
    rw [abs_of_nonneg h_sub, abs_of_neg hW₀] at h_abs_diff
    linarith
  · intro hW₀
    by_contra hW
    push Not at hW
    have h_sub : ∑ k : Fin d, W j k * x k - ∑ k : Fin d, W₀ j k * x k ≤ 0 :=
        sub_nonpos.mpr (hW.le.trans hW₀)
    rw [abs_of_nonpos h_sub, abs_of_nonneg hW₀] at h_abs_diff
    linarith

/-! ### ReLU linearization bound (Lemma 4.1) -/

/-- If `u` and `v` have the same sign, the ReLU at `u` is its linearization at `v`. -/
lemma relu_eq_threshold_mul_of_sign_iff {u v : ℝ} (h : 0 ≤ u ↔ 0 ≤ v) :
    relu u = threshold v * u := by
  rw [relu_eq_reluDeriv_mul]
  simp only [threshold, h]

/-- A neuron outside the bad set contributes no linearization error. -/
lemma relu_error_eq_zero_outside_badSet
    {d m : ℕ} (a : Fin m → ℝ) (x : Fin d → ℝ) (W W₀ : Fin m → Fin d → ℝ)
    (τ : ℝ)
    (j : Fin m) (hj : j ∉ badSet τ τ x W W₀) :
    a j * relu (∑ k, W j k * x k) -
    a j * threshold (∑ k, W₀ j k * x k) * (∑ k, W j k * x k) = 0 := by
  rw [mul_assoc, relu_eq_threshold_mul_of_sign_iff (sign_preserved_outside_badSet τ x W W₀ j hj),
    sub_self]

/-- Per-neuron ReLU linearization error: `|relu a - relu'(b) · a| ≤ |a - b|`. -/
lemma relu_linearization_error_le (a b : ℝ) :
    |relu a - threshold b * a| ≤ |a - b| := by
  dsimp [relu, threshold]
  split_ifs with hb
  · rw [one_mul]
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [max_eq_right ha, zero_sub, abs_neg, abs_of_nonpos ha]
      have : a ≤ b := ha.trans hb
      rw [abs_of_nonpos (sub_nonpos.mpr this)]
      linarith
  · rw [zero_mul, sub_zero]
    push Not at hb
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha, abs_of_nonneg ha]
      have : b ≤ a := hb.le.trans ha
      rw [abs_of_nonneg (sub_nonneg.mpr this)]
      linarith
    · rw [max_eq_right ha, abs_zero]
      exact abs_nonneg _

/-- The ReLU network minus its linearization is `m^{-1/2}` times the sum of the per-neuron
linearization errors. -/
lemma relu_eval_sub_linearization_eq
    {d m : ℕ} (a : Fin m → ℝ) (x : Fin d → ℝ) (W W₀ : Fin m → Fin d → ℝ) :
    evalSingle relu W a x - linearization (σ := relu) (σ' := threshold) a x W₀ W =
    (m : ℝ)⁻¹.sqrt * ∑ j : Fin m,
      (a j * relu (∑ k, W j k * x k) -
       a j * threshold (∑ k, W₀ j k * x k) * ∑ k, W j k * x k) := by
  simp only [evalSingle, linearization, dotProduct, Pi.sub_apply]
  rw [← mul_add, ← mul_sub]
  congr 1
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have h_relu : relu (∑ k, W₀ j k * x k) = threshold (∑ k, W₀ j k * x k) * ∑ k, W₀ j k * x k :=
    relu_eq_reluDeriv_mul _
  rw [h_relu]
  have h_dist : ∑ k : Fin d, (W j k - W₀ j k) * x k = ∑ k, W j k * x k - ∑ k, W₀ j k * x k := by
    simp_rw [sub_mul]
    exact (Finset.sum_sub_distrib (f := fun k => W j k * x k) (g := fun k => W₀ j k * x k))
  rw [h_dist]
  ring

/-- The error sum reduces to a sum over the bad set, since every other neuron contributes zero. -/
lemma sum_eq_sum_badSet
    {d m : ℕ} (a : Fin m → ℝ) (x : Fin d → ℝ) (W W₀ : Fin m → Fin d → ℝ)
    (τ : ℝ)
    (h_zero : ∀ j : Fin m, j ∉ badSet τ τ x W W₀ →
      a j * relu (∑ k, W j k * x k) -
      a j * threshold (∑ k, W₀ j k * x k) * ∑ k, W j k * x k = 0) :
    ∑ j : Fin m, (a j * relu (∑ k, W j k * x k) -
      a j * threshold (∑ k, W₀ j k * x k) * ∑ k, W j k * x k) =
    ∑ j ∈ badSet τ τ x W W₀, (a j * relu (∑ k, W j k * x k) -
      a j * threshold (∑ k, W₀ j k * x k) * ∑ k, W j k * x k) := by
  symm
  apply Finset.sum_subset
  · exact Finset.subset_univ _
  · intro j _ hj
    exact h_zero j hj

/-- Bound on the linearization-error sum over a finite set `S` of neurons. -/
lemma relu_error_sum_le
    {d m : ℕ} (a : Fin m → ℝ) (ha : ∀ j, |a j| ≤ 1) (x : Fin d → ℝ) (W W₀ : Fin m → Fin d → ℝ)
    (S : Finset (Fin m)) :
    |∑ j ∈ S, (a j * relu (∑ k, W j k * x k) -
      a j * threshold (∑ k, W₀ j k * x k) * ∑ k, W j k * x k)| ≤
    ∑ j ∈ S, |∑ k, (W j k - W₀ j k) * x k| := by
  calc |∑ j ∈ S, (a j * relu (∑ k, W j k * x k) -
        a j * threshold (∑ k, W₀ j k * x k) * ∑ k, W j k * x k)|
    _ ≤ ∑ j ∈ S, |a j * relu (∑ k, W j k * x k) -
          a j * threshold (∑ k, W₀ j k * x k) * ∑ k, W j k * x k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ S, |∑ k, (W j k - W₀ j k) * x k| := by
      apply Finset.sum_le_sum
      intro j _
      have h1 : a j * relu (∑ k, W j k * x k) -
          a j * threshold (∑ k, W₀ j k * x k) * ∑ k, W j k * x k =
          a j * (relu (∑ k, W j k * x k) - threshold
              (∑ k, W₀ j k * x k) * ∑ k, W j k * x k) := by ring
      rw [h1, abs_mul]
      have h_bound := relu_linearization_error_le (∑ k, W j k * x k) (∑ k, W₀ j k * x k)
      have h_sub : ∑ k, W j k * x k - ∑ k, W₀ j k * x k = ∑ k, (W j k - W₀ j k) * x k := by
        simp_rw [sub_mul]
        exact (Finset.sum_sub_distrib (f := fun k => W j k * x k) (g := fun k => W₀ j k * x k)).symm
      rw [h_sub] at h_bound
      have h_c := ha j
      nlinarith [abs_nonneg (relu (∑ k, W j k * x k) - threshold
          (∑ k, W₀ j k * x k) * ∑ k, W j k * x k)]

/-- If `‖W - W₀‖_F ≤ B`, the squared row perturbations over any set `S` of neurons sum to at most
`B²`. -/
private lemma sum_sum_sq_sub_le_sq {d m : ℕ} {W W₀ : Fin m → Fin d → ℝ} {B : ℝ}
    (h_frob : √(∑ i, ∑ k, (W i k - W₀ i k) ^ 2) ≤ B) (S : Finset (Fin m)) :
    ∑ j ∈ S, ∑ k, (W j k - W₀ j k) ^ 2 ≤ B ^ 2 :=
  (Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans
    (Real.sqrt_le_iff.1 h_frob).2

/-- Cauchy–Schwarz bound for the perturbation on a set `S` of neurons: `∑_{j ∈ S} |⟨W_j - W₀_j, x⟩|
≤ √|S| · B` when `‖W - W₀‖_F ≤ B` and `‖x‖ ≤ 1`. -/
lemma relu_error_cs_bound
    {d m : ℕ} (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1)
    (W W₀ : Fin m → Fin d → ℝ) (B : ℝ)
    (h_frob : Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2) ≤ B)
    (S : Finset (Fin m)) :
    ∑ j ∈ S, |∑ k : Fin d, (W j k - W₀ j k) * x k| ≤ Real.sqrt (S.card : ℝ) * B := by
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans h_frob
  have hsum : ∑ j ∈ S, |∑ k, (W j k - W₀ j k) * x k| ^ 2 ≤ B ^ 2 :=
    (Finset.sum_le_sum fun j _ => by
      rw [sq_abs]
      exact sq_dotProduct_le_of_self_le_one (fun k => W j k - W₀ j k) hx).trans
      (sum_sum_sq_sub_le_sq h_frob S)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))

/-- At most `(B / r)²` neurons are perturbed by more than `r` when `‖W - W₀‖_F ≤ B`. -/
lemma card_largePerturb_bound
    {d m : ℕ} (W W₀ : Fin m → Fin d → ℝ) (r B : ℝ) (hr : 0 < r)
    (h_frob : Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2) ≤ B) :
    (largePerturb r W W₀).card ≤ (B / r) ^ 2 := by
  rw [div_pow, le_div_iff₀ (by positivity), ← nsmul_eq_mul]
  exact (Finset.card_nsmul_le_sum _ _ _ fun j hj =>
    (Real.le_sqrt' hr).1 (Finset.mem_filter.1 hj).2).trans (sum_sum_sq_sub_le_sq h_frob _)

/-- `m^{-1/4} ≤ m^{-1/6}` for `m ≥ 1`. -/
lemma m_pow_bound (m : ℕ) (hm : 1 ≤ m) : (m : ℝ) ^ (-1/4 : ℝ) ≤ (m : ℝ) ^ (-1/6 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by norm_num)

/-- `√(B^{2/3}) = B^{1/3}` for `B ≥ 0`. -/
lemma sqrt_B_pow (B : ℝ) (hB : 0 ≤ B) : Real.sqrt (B ^ (2/3 : ℝ)) = B ^ (1/3 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hB]
  congr 1
  norm_num

/-- `√(m^{-1/3}) = m^{-1/6}`. -/
lemma sqrt_m_pow (m : ℕ) : Real.sqrt ((m : ℝ) ^ (-1/3 : ℝ)) = (m : ℝ) ^ (-1/6 : ℝ) :=
    by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg m)]
  congr 1; norm_num

/-- `√(√(1 / (2m))) = (2m)^{-1/4}`. -/
lemma sqrt_sqrt_m_pow (m : ℕ) (hm : 1 ≤ m) : Real.sqrt (Real.sqrt (1 / (2 * (m : ℝ)))) =
    (2 * (m : ℝ)) ^ (-1/4 : ℝ) := by
  have hm_pos : 0 ≤ 2 * (m : ℝ) := by positivity
  have h_inv : 1 / (2 * (m : ℝ)) = (2 * (m : ℝ)) ^ (-1 : ℝ) := by rw [one_div, ← Real.rpow_neg_one]
  rw [h_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hm_pos, ← Real.rpow_mul hm_pos]
  congr 1
  norm_num

/-- For `B = b³`, `m = μ⁶` and `log (1 / δ) = l⁴` the powers in `reluLinearization_algebraic_bound`
have integer exponents. -/
private lemma div_mul_sqrt_le_of_pow {b μ l : ℝ} (hb : 0 ≤ b) (hμ : 1 ≤ μ) (hl : 0 ≤ l) :
    b ^ 3 / μ ^ 3 * √(μ ^ 6 * (b ^ 2 / μ ^ 2) + √(μ ^ 6 / 2 * l ^ 4) +
      (b ^ 3 / (b ^ 2 / μ ^ 2)) ^ 2) ≤ (2 * b ^ 4 + b ^ 3 * l) / μ := by
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ
  have hquot : b ^ 3 / (b ^ 2 / μ ^ 2) = b * μ ^ 2 := by
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    · field_simp
  have hmid : √(μ ^ 6 / 2 * l ^ 4) ≤ μ ^ 4 * l ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc μ ^ 6 / 2 * l ^ 4 ≤ μ ^ 6 * l ^ 4 := by gcongr; linarith [pow_pos hμ0 6]
      _ ≤ μ ^ 8 * l ^ 4 := by gcongr; norm_num
      _ = (μ ^ 4 * l ^ 2) ^ 2 := by ring
  have hfirst : μ ^ 6 * (b ^ 2 / μ ^ 2) = b ^ 2 * μ ^ 4 := by field_simp
  have hsqrt : √(μ ^ 6 * (b ^ 2 / μ ^ 2) + √(μ ^ 6 / 2 * l ^ 4) +
      (b ^ 3 / (b ^ 2 / μ ^ 2)) ^ 2) ≤ (2 * b + l) * μ ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [hquot, hfirst]
    have hrest : 0 ≤ (2 * b ^ 2 + 4 * b * l) * μ ^ 4 := by positivity
    linarith
  calc _ ≤ b ^ 3 / μ ^ 3 * ((2 * b + l) * μ ^ 2) := by gcongr
    _ = (2 * b ^ 4 + b ^ 3 * l) / μ := by field_simp

/-- Algebraic estimate used to tidy the exponents in `reluLinearizationBound`: for `r = B^{2/3} /
m^{1/3}` the quantity `B / √m · √(m r + √(m / 2 · log (1/δ)) + (B/r)²)` is at most `(2 B^{4/3} +
B (log (1/δ))^{1/4}) / m^{1/6}`. -/
lemma reluLinearization_algebraic_bound
    (m : ℕ) (hm : 1 ≤ m) (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 < δ) (hδ1 : δ < 1) :
    B / Real.sqrt m * Real.sqrt ((m : ℝ) * (B ^ (2 / 3 : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)) +
        Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) +
        (B / (B ^ (2 / 3 : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ))) ^ 2) ≤
      (2 * B ^ (4 / 3 : ℝ) + B * Real.log (1 / δ) ^ (1 / 4 : ℝ)) /
        (m : ℝ) ^ (1 / 6 : ℝ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1.le)
  generalize (m : ℝ) = M at hm1 ⊢
  generalize Real.log (1 / δ) = L at hlog ⊢
  have hroot (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : n ≠ 0) : ∃ y, 0 ≤ y ∧ c = y ^ n :=
    ⟨c ^ (n⁻¹ : ℝ), Real.rpow_nonneg hc _, (Real.rpow_inv_natCast_pow hc hn).symm⟩
  obtain ⟨b, hb, rfl⟩ := hroot B hB 3 (by norm_num)
  obtain ⟨μ, hμ, rfl⟩ := hroot M (by linarith) 6 (by norm_num)
  obtain ⟨l, hl, rfl⟩ := hroot L hlog 4 (by norm_num)
  have hpow (c : ℝ) (hc : 0 ≤ c) (n k : ℕ) (p : ℝ) (h : n * p = k) : (c ^ n) ^ p = c ^ k := by
    rw [← Real.rpow_natCast_mul hc, h, Real.rpow_natCast]
  have hsqrt : √(μ ^ 6) = μ ^ 3 := by
    rw [Real.sqrt_eq_rpow, hpow μ hμ 6 3 _ (by norm_num)]
  rw [hsqrt, hpow b hb 3 2 _ (by norm_num), hpow b hb 3 4 _ (by norm_num),
    hpow μ hμ 6 2 _ (by norm_num)]
  have hμ' : (μ ^ 6) ^ (1 / 6 : ℝ) = μ := by simpa using hpow μ hμ 6 1 _ (by norm_num)
  have hl' : (l ^ 4) ^ (1 / 4 : ℝ) = l := by simpa using hpow l hl 4 1 _ (by norm_num)
  rw [hμ', hl']
  exact div_mul_sqrt_le_of_pow hb ((one_le_pow_iff_of_nonneg hμ (by norm_num)).1 hm1) hl

/-- The Frobenius norm of a matrix vanishes iff the matrix is zero. -/
lemma sqrt_sum_sq_eq_zero {d m : ℕ} (W : Fin m → Fin d → ℝ) :
  Real.sqrt (∑ i : Fin m, ∑ j : Fin d, W i j ^ 2) = 0 ↔ W = 0 := by
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ sq_nonneg
      (W i j))))]
  constructor
  · intro h
    ext i j
    have h_i := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg
        (fun j _ => sq_nonneg _))).mp h i (Finset.mem_univ _)
    have h_ij := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg
        _)).mp h_i j (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp h_ij
  · intro h; subst h; simp

/-- The cardinality of `signAmbiguous r x W₀`, viewed as a real number, is a measurable function
of `W₀`. This is the key measurability fact used in `reluLinearizationBound`.

**Proof:** Write the cardinality as a finite sum of measurable indicator functions using
`Finset.natCast_card_filter`, then apply `Finset.measurable_fun_sum`. Each indicator is measurable
because the inner product `W₀ ↦ ∑ k, W₀ j k * x k` is continuous (via `dotCLM`), absolute value
is continuous, and `measurableSet_le` gives the set measurability. -/
lemma measurable_signAmbiguous_card (r : ℝ) (x : Fin d → ℝ) :
    Measurable (fun W₀ : Fin m → Fin d → ℝ =>
      ((signAmbiguous r x W₀).card : ℝ)) := by
  simp only [signAmbiguous, Finset.natCast_card_filter]
  apply Finset.measurable_fun_sum
  intro j _
  apply Measurable.ite
  · apply measurableSet_le
    · exact continuous_abs.measurable.comp
        ((dotCLM x).continuous.measurable.comp (measurable_pi_apply j))
    · exact measurable_const
  · exact measurable_const
  · exact measurable_const


/-- The number of sign-ambiguous neurons exceeds the bound of Lemma 4.2 with probability at most
`δ`. So a property of `W₀` has probability at least `1 - δ` if it follows from that bound for
`r = B^{2/3} / m^{1/3}`, and if it always holds in the degenerate cases `x = 0`, `m = 0` and
`B = 0`. -/
private lemma one_sub_le_measureReal_of_card_signAmbiguous_le {x : Fin d → ℝ} {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 < δ) (hδ1 : δ < 1) {P : (Fin m → Fin d → ℝ) → Prop}
    (hdeg : x = 0 ∨ m = 0 ∨ B = 0 → ∀ W₀, P W₀)
    (hmain : 0 < m → 0 < B → ∀ W₀, ((signAmbiguous (B ^ (2 / 3 : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)) x
      W₀).card : ℝ) ≤ m * (B ^ (2 / 3 : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)) +
        √(m / 2 * Real.log (1 / δ)) → P W₀) :
    1 - δ ≤ (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => gaussianReal 0 1).real
      {W₀ | P W₀} := by
  refine one_sub_le_measureReal_of_measureReal_compl_le _ ?_
  by_cases h : x = 0 ∨ m = 0 ∨ B = 0
  · simp [hdeg h, hδ.le]
  · push Not at h
    obtain ⟨hx, hm, hB0⟩ := h
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
    have hB' : 0 < B := hB.lt_of_ne' hB0
    have hxx : 0 < x ⬝ᵥ x :=
      (dotProduct_self_star_nonneg x).lt_of_ne' fun h => hx (dotProduct_self_eq_zero.1 h)
    refine (measureReal_mono fun W₀ hW₀ => ?_).trans
      (reluSignConcentration (m := m) x hxx (B ^ (2 / 3 : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ))
        (by positivity) δ hδ hδ1)
    exact lt_of_not_ge fun hcard =>
      hW₀ (hmain (Nat.pos_of_ne_zero hm) hB' W₀ hcard)

/-- **The deterministic part of Lemma 4.1.** If `‖V - W‖_F ≤ B` and the signs of `v_jᵀx` and
`w_jᵀx` agree for every neuron `j` outside `S`, then the ReLU network at `V` differs from its
linearization at `W` by at most `B √|S| / √m`. -/
lemma abs_evalSingle_relu_sub_linearization_le (a : Fin m → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1) (V W : Fin m → Fin d → ℝ) (B : ℝ)
    (h_frob : √(∑ i, ∑ k, (V i k - W i k) ^ 2) ≤ B) (S : Finset (Fin m))
    (hS : ∀ j ∉ S, 0 ≤ ∑ k, V j k * x k ↔ 0 ≤ ∑ k, W j k * x k) :
    |evalSingle relu V a x - linearization (σ := relu) (σ' := threshold) a x W V| ≤
      B / √m * √S.card := by
  have hzero : ∀ j ∉ S, a j * relu (∑ k, V j k * x k) -
      a j * threshold (∑ k, W j k * x k) * ∑ k, V j k * x k = 0 := fun j hj => by
    rw [mul_assoc, relu_eq_threshold_mul_of_sign_iff (hS j hj), sub_self]
  rw [relu_eval_sub_linearization_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_inv]
  rw [← Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hzero j hj]
  calc _ ≤ (√m)⁻¹ * (√S.card * B) :=
        mul_le_mul_of_nonneg_left ((relu_error_sum_le a ha x V W S).trans
          (relu_error_cs_bound x hx V W B h_frob S)) (by positivity)
    _ = B / √m * √S.card := by ring

/-- In the degenerate cases `x = 0`, `m = 0` and `B = 0` the ReLU network is equal to its
linearization on the Frobenius ball of radius `B`. -/
private lemma evalSingle_relu_sub_linearization_nonpos (a : Fin m → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1) (V W : Fin m → Fin d → ℝ) (B : ℝ)
    (h_frob : √(∑ i, ∑ k, (V i k - W i k) ^ 2) ≤ B) (h : x = 0 ∨ m = 0 ∨ B = 0) :
    |evalSingle relu V a x - linearization (σ := relu) (σ' := threshold) a x W V| ≤ 0 := by
  rcases h with rfl | rfl | rfl
  · simpa using abs_evalSingle_relu_sub_linearization_le a ha 0 hx V W B h_frob ∅ (by simp)
  · simpa using abs_evalSingle_relu_sub_linearization_le a ha x hx V W B h_frob ∅
      fun j => j.elim0
  · simpa using abs_evalSingle_relu_sub_linearization_le a ha x hx V W 0 h_frob Finset.univ
      (by simp)

/-- The bad set has at most `K + (B / r)²` neurons if at most `K` neurons are sign-ambiguous. -/
private lemma card_badSet_le {x : Fin d → ℝ} {W W₀ : Fin m → Fin d → ℝ} {r B K : ℝ} (hr : 0 < r)
    (h_frob : √(∑ i, ∑ k, (W i k - W₀ i k) ^ 2) ≤ B)
    (hK : ((signAmbiguous r x W₀).card : ℝ) ≤ K) :
    ((badSet r r x W W₀).card : ℝ) ≤ K + (B / r) ^ 2 :=
  calc ((badSet r r x W W₀).card : ℝ)
      ≤ (signAmbiguous r x W₀).card + (largePerturb r W W₀).card := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ K + (B / r) ^ 2 := add_le_add hK (card_largePerturb_bound W W₀ r B hr h_frob)

/-- **Lemma 4.1** (Telgarsky 2021, main ReLU linearization bound).
Let `f = evalSingle relu · a` be a ReLU network with `|aⱼ| ≤ 1`, `W₀ ~ 𝒩(0, Iᵈ)^{⊗m}`, `B ≥ 0`,
and `‖x‖ ≤ 1`.
With probability at least `1 − δ` over `W₀`, for every `W` with `‖W − W₀‖_F ≤ B`:
  `|f(x; W) − f₀(x; W)| ≤ (2B^{4/3} + B·(ln(1/δ))^{1/4}) / m^{1/6}`.

**Proof sketch:**
1. Choose the balancing radius `r = B^{2/3}/m^{1/3}`.
6. Outside `S`, signs are preserved, so the linearization error sums only over `j ∈ S`;
   Cauchy-Schwarz gives the stated bound. -/
theorem reluLinearizationBound
    (a : Fin m → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1)
    (B : ℝ) (hB : 0 ≤ B)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => gaussianReal 0 1).real {W₀ |
      ∀ W : Fin m → Fin d → ℝ,
        Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2) ≤ B →
          |evalSingle relu W a x -
           linearization (σ := relu) (σ' := threshold) a x W₀ W|
          ≤ (2 * B ^ (4 / 3 : ℝ) + B * Real.log (1 / δ) ^ (1 / 4 : ℝ)) /
            (m : ℝ) ^ (1 / 6 : ℝ)} := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1.le)
  refine one_sub_le_measureReal_of_card_signAmbiguous_le (x := x) hB hδ hδ1
    (fun hdeg W₀ W hW => ?_) (fun hm hB' W₀ hW₀ W hW => ?_)
  · exact (evalSingle_relu_sub_linearization_nonpos a ha x hx W W₀ B hW hdeg).trans
      (by positivity)
  · have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hcard := card_badSet_le (by positivity) hW hW₀
    calc _ ≤ B / √m * √(badSet _ _ x W W₀).card :=
          abs_evalSingle_relu_sub_linearization_le a ha x hx W W₀ B hW _
            fun j hj => sign_preserved_outside_badSet _ x W W₀ j hj
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcard) (by positivity)
      _ ≤ _ := reluLinearization_algebraic_bound m hm B δ hB hδ hδ1

/-- Triangle inequality in Frobenius norm: if `V` and `W` are both within `B` of `W₀`, they are
within `2B` of each other. -/
lemma frob_sub_le {d m : ℕ} (V W W₀ : Fin m → Fin d → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hV : Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (V i k - W₀ i k) ^ 2) ≤ B)
    (hW : Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2) ≤ B) :
    Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (V i k - W i k) ^ 2) ≤ 2 * B := by
  have h_cs : ∀ i k, (V i k - W i k)^2 ≤ 2 * (V i k - W₀ i k)^2 + 2 * (W i k - W₀ i k)^2 := by
    intro i k
    have h1 : 0 ≤ ((V i k - W₀ i k) + (W i k - W₀ i k))^2 := sq_nonneg _
    have h2 : (V i k - W i k)^2 = ((V i k - W₀ i k) - (W i k - W₀ i k))^2 := by ring
    rw [h2]
    linarith [h1]
  have h_sum : ∑ i : Fin m, ∑ k : Fin d, (V i k - W i k)^2 ≤
      2 * (∑ i : Fin m, ∑ k : Fin d, (V i k - W₀ i k)^2) + 2 * (∑ i : Fin m, ∑ k : Fin d, (W i k -
          W₀ i k)^2) := by
    calc ∑ i : Fin m, ∑ k : Fin d, (V i k - W i k)^2
      _ ≤ ∑ i : Fin m, ∑ k : Fin d, (2 * (V i k - W₀ i k)^2 + 2 * (W i k - W₀ i k)^2) := by
        apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro k _; exact h_cs i k
      _ = 2 * (∑ i : Fin m, ∑ k : Fin d, (V i k - W₀ i k)^2) +
          2 * (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k)^2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hV_nonneg : 0 ≤ ∑ i : Fin m, ∑ k : Fin d, (V i k - W₀ i k)^2 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have hV_sq : ∑ i : Fin m, ∑ k : Fin d, (V i k - W₀ i k)^2 ≤ B^2 := by
    have h1 := mul_le_mul hV hV (Real.sqrt_nonneg _) hB
    rw [← sq] at h1
    rw [Real.sq_sqrt hV_nonneg] at h1
    rwa [sq]
  have hW_nonneg : 0 ≤ ∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k)^2 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have hW_sq : ∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k)^2 ≤ B^2 := by
    have h1 := mul_le_mul hW hW (Real.sqrt_nonneg _) hB
    rw [← sq] at h1
    rw [Real.sq_sqrt hW_nonneg] at h1
    rwa [sq]
  have h_bound : ∑ i : Fin m, ∑ k : Fin d, (V i k - W i k)^2 ≤ (2 * B)^2 := by
    calc ∑ i : Fin m, ∑ k : Fin d, (V i k - W i k)^2
      _ ≤ 2 * (∑ i, ∑ k, (V i k - W₀ i k)^2) + 2 * (∑ i, ∑ k, (W i k - W₀ i k)^2) := h_sum
      _ ≤ 2 * B^2 + 2 * B^2 := by nlinarith [hV_sq, hW_sq]
      _ = (2 * B)^2 := by ring
  have h_B_nonneg : 0 ≤ 2 * B := by nlinarith [hB]
  have h_sq_le : Real.sqrt (∑ i, ∑ k, (V i k - W i k)^2) ≤ Real.sqrt ((2 * B)^2) :=
      Real.sqrt_le_sqrt h_bound
  rwa [Real.sqrt_sq h_B_nonneg] at h_sq_le

/-- For any additional `V` with `‖V − W₀‖_F ≤ B`, the linearization at `W` (also within `B` of `W₀`)
approximates the network at `V`:
  `|f(x; V) − f₀,W(x; V)| ≤ (6B^{4/3} + 3B·(ln(1/δ))^{1/4}) / m^{1/6}`,
where `f₀,W(x; V) = f(x; W) + ⟨∇_W f(x; W), V − W⟩_F` is `linearization … x W V`. -/
theorem reluLinearizationBound_secondOrder
    (a : Fin m → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1)
    (B : ℝ) (hB : 0 ≤ B)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d => gaussianReal 0 1).real {W₀ |
      ∀ W V : Fin m → Fin d → ℝ,
        Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2) ≤ B →
        Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (V i k - W₀ i k) ^ 2) ≤ B →
          |evalSingle relu V a x -
           linearization (σ := relu) (σ' := threshold) a x W V|
          ≤ (6 * B ^ (4 / 3 : ℝ) + 3 * B * Real.log (1 / δ) ^ (1 / 4 : ℝ)) /
            (m : ℝ) ^ (1 / 6 : ℝ)} := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1.le)
  refine one_sub_le_measureReal_of_card_signAmbiguous_le (x := x) hB hδ hδ1
    (fun hdeg W₀ W V hW hV => ?_) (fun hm hB' W₀ hW₀ W V hW hV => ?_)
  · exact (evalSingle_relu_sub_linearization_nonpos a ha x hx V W (2 * B)
      (frob_sub_le V W W₀ B hB hV hW) (by simpa using hdeg)).trans (by positivity)
  · have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    set r := B ^ (2 / 3 : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ) with hr
    set K := m * r + √(m / 2 * Real.log (1 / δ)) + (B / r) ^ 2 with hK
    have hK0 : 0 ≤ K := by positivity
    have hcard : ((badSet r r x W W₀ ∪ badSet r r x V W₀).card : ℝ) ≤ 2 * K :=
      calc _ ≤ ((badSet r r x W W₀).card : ℝ) + (badSet r r x V W₀).card := by
            exact_mod_cast Finset.card_union_le _ _
        _ ≤ K + K := add_le_add (card_badSet_le (by positivity) hW hW₀)
            (card_badSet_le (by positivity) hV hW₀)
        _ = 2 * K := by ring
    -- `√(2K) ≤ (3/2) √K` since `2 ≤ 9/4`.
    have hsqrt : √(badSet r r x W W₀ ∪ badSet r r x V W₀).card ≤ 3 / 2 * √K := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, hcard.trans ?_⟩
      rw [mul_pow, Real.sq_sqrt hK0]
      linarith
    calc _ ≤ 2 * B / √m * √(badSet r r x W W₀ ∪ badSet r r x V W₀).card := by
          refine abs_evalSingle_relu_sub_linearization_le a ha x hx V W (2 * B)
            (frob_sub_le V W W₀ B hB hV hW) _ fun j hj => ?_
          rw [Finset.mem_union, not_or] at hj
          exact (sign_preserved_outside_badSet r x V W₀ j hj.2).trans
            (sign_preserved_outside_badSet r x W W₀ j hj.1).symm
      _ ≤ 2 * B / √m * (3 / 2 * √K) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = 3 * (B / √m * √K) := by ring
      _ ≤ 3 * ((2 * B ^ (4 / 3 : ℝ) + B * Real.log (1 / δ) ^ (1 / 4 : ℝ)) / m ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (reluLinearization_algebraic_bound m hm B δ hB hδ hδ1) (by norm_num)
      _ = _ := by ring

end NTK

end
