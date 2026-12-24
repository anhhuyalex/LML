/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.NTK.Shallow.SignConcentration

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

/-- A neuron outside the bad set contributes no linearization error. -/
lemma relu_error_eq_zero_outside_badSet
    {d m : ℕ} (a : Fin m → ℝ) (x : Fin d → ℝ) (W W₀ : Fin m → Fin d → ℝ)
    (τ : ℝ)
    (j : Fin m) (hj : j ∉ badSet τ τ x W W₀) :
    a j * relu (∑ k, W j k * x k) -
    a j * threshold (∑ k, W₀ j k * x k) * (∑ k, W j k * x k) = 0 := by
  have h_sign := sign_preserved_outside_badSet τ x W W₀ j hj
  dsimp [relu, threshold]
  rw [mul_assoc, ← mul_sub]
  split_ifs with h_W₀
  · have h_W : 0 ≤ ∑ k, W j k * x k := h_sign.mpr h_W₀
    rw [max_eq_left h_W, one_mul, sub_self, mul_zero]
  · push Not at h_W₀
    have h_W : ¬(0 ≤ ∑ k, W j k * x k) := fun h => by linarith [h_sign.mp h, h_W₀]
    push Not at h_W
    rw [max_eq_right h_W.le, zero_mul, sub_zero, mul_zero]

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

/-- `relu z = threshold z * z`. -/
lemma relu_eq_reluDeriv_mul (z : ℝ) : relu z = threshold z * z := by
  dsimp [relu, threshold]
  split_ifs with h
  · rw [max_eq_left h, one_mul]
  · push Not at h
    rw [max_eq_right h.le, zero_mul]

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

/-- Cauchy–Schwarz bound for the perturbation on a set `S` of neurons: `∑_{j ∈ S} |⟨W_j - W₀_j, x⟩|
≤ √|S| · B` when `‖W - W₀‖_F ≤ B` and `‖x‖ ≤ 1`. -/
lemma relu_error_cs_bound
    {d m : ℕ} (x : Fin d → ℝ) (hx : x ⬝ᵥ x ≤ 1)
    (W W₀ : Fin m → Fin d → ℝ) (B : ℝ)
    (h_frob : Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2) ≤ B)
    (S : Finset (Fin m)) :
    ∑ j ∈ S, |∑ k : Fin d, (W j k - W₀ j k) * x k| ≤ Real.sqrt (S.card : ℝ) * B := by
  have h_cs1 : ∀ j ∈ S, |∑ k : Fin d, (W j k - W₀ j k) * x k| ≤
      Real.sqrt (∑ k : Fin d, (W j k - W₀ j k) ^ 2) := by
    intro j _
    have h := abs_dotProduct_le_vecMulVec_frobenius_norm (fun k => W j k - W₀ j k) x
    rw [vecMulVec_frobenius_norm, dotProduct_self_eq_sum_sq (fun k => W j k - W₀ j k)] at h
    have h_x1 : Real.sqrt (x ⬝ᵥ x) ≤ 1 := by
      have : Real.sqrt (x ⬝ᵥ x) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hx
      rwa [Real.sqrt_one] at this
    have h_le : Real.sqrt (∑ k : Fin d, (W j k - W₀ j k) ^ 2) * Real.sqrt (x ⬝ᵥ x) ≤
        Real.sqrt (∑ k : Fin d, (W j k - W₀ j k) ^ 2) := by
      simpa using mul_le_mul_of_nonneg_left h_x1 (Real.sqrt_nonneg _)
    exact h.trans h_le
  have h_sum_le : ∑ j ∈ S, |∑ k : Fin d, (W j k - W₀ j k) * x k| ≤
      ∑ j ∈ S, Real.sqrt (∑ k : Fin d, (W j k - W₀ j k) ^ 2) :=
    Finset.sum_le_sum h_cs1
  have h_cs2 : (∑ j ∈ S, Real.sqrt (∑ k : Fin d, (W j k - W₀ j k) ^ 2))^2 ≤
      (S.card : ℝ) * (∑ j ∈ S, ∑ k : Fin d, (W j k - W₀ j k) ^ 2) := by
    have h_sum_sq := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun j => Real.sqrt
        (∑ k : Fin d, (W j k - W₀ j k) ^ 2))
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at h_sum_sq
    have h_sqrt_sq : ∀ j ∈ S, (Real.sqrt (∑ k : Fin d, (W j k - W₀ j k) ^ 2))^2 =
        ∑ k : Fin d, (W j k - W₀ j k) ^ 2 := by
      intro j _
      apply Real.sq_sqrt
      exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have h_congr : ∑ j ∈ S, (Real.sqrt (∑ k : Fin d, (W j k - W₀ j k) ^ 2))^2 =
        ∑ j ∈ S, ∑ k : Fin d, (W j k - W₀ j k) ^ 2 :=
      Finset.sum_congr rfl h_sqrt_sq
    rwa [h_congr] at h_sum_sq
  have h_sub_frob : ∑ j ∈ S, ∑ k : Fin d, (W j k - W₀ j k) ^ 2 ≤ B^2 := by
    calc ∑ j ∈ S, ∑ k : Fin d, (W j k - W₀ j k) ^ 2
      _ ≤ ∑ j : Fin m, ∑ k : Fin d, (W j k - W₀ j k) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.subset_univ _
        · intro i _ _
          exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
      _ = (Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2))^2 := by
        apply (Real.sq_sqrt _).symm
        exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
      _ ≤ B^2 := by
        have h_frob_nonneg : 0 ≤ Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2) :=
            Real.sqrt_nonneg _
        nlinarith
  have h_CS_bound : (∑ j ∈ S, Real.sqrt (∑ k : Fin d, (W j k - W₀ j k) ^ 2))^2 ≤
      (Real.sqrt (S.card : ℝ) * B)^2 := by
    calc (∑ j ∈ S, Real.sqrt (∑ k : Fin d, (W j k - W₀ j k) ^ 2))^2
      _ ≤ (S.card : ℝ) * (∑ j ∈ S, ∑ k : Fin d, (W j k - W₀ j k) ^ 2) := h_cs2
      _ ≤ (S.card : ℝ) * B^2 := mul_le_mul_of_nonneg_left h_sub_frob (Nat.cast_nonneg _)
      _ = (Real.sqrt (S.card : ℝ) * B)^2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h_nonneg_sum : 0 ≤ ∑ j ∈ S, Real.sqrt (∑ k : Fin d, (W j k - W₀ j k) ^ 2) :=
    Finset.sum_nonneg (fun j _ => Real.sqrt_nonneg _)
  have h_B_nonneg : 0 ≤ B := by
    have := Real.sqrt_nonneg (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2)
    exact this.trans h_frob
  have h_nonneg_RHS : 0 ≤ Real.sqrt (S.card : ℝ) * B := mul_nonneg (Real.sqrt_nonneg _) h_B_nonneg
  have h_sqrt_le : ∑ j ∈ S, Real.sqrt (∑ k : Fin d, (W j k - W₀ j k) ^ 2) ≤
      Real.sqrt (S.card : ℝ) * B := by
    nlinarith [h_CS_bound, h_nonneg_sum, h_nonneg_RHS]
  exact h_sum_le.trans h_sqrt_le

/-- At most `(B / r)²` neurons are perturbed by more than `r` when `‖W - W₀‖_F ≤ B`. -/
lemma card_largePerturb_bound
    {d m : ℕ} (W W₀ : Fin m → Fin d → ℝ) (r B : ℝ) (hr : 0 < r)
    (h_frob : Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2) ≤ B) :
    (largePerturb r W W₀).card ≤ (B / r) ^ 2 := by
  have hr_pos : 0 < r^2 := sq_pos_of_pos hr
  have hr_sq_le : ∀ j ∈ largePerturb r W W₀, r^2 ≤ ∑ k : Fin d, (W j k - W₀ j k) ^ 2 := by
    intro j hj
    have h_r_le := (Finset.mem_filter.mp hj).2
    have h_nonneg : 0 ≤ ∑ k : Fin d, (W j k - W₀ j k) ^ 2 :=
        Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have h_sq := mul_le_mul h_r_le h_r_le hr.le (Real.sqrt_nonneg _)
    rw [← sq, ← sq, Real.sq_sqrt h_nonneg] at h_sq
    exact h_sq
  have h_sum_lower : ((largePerturb r W W₀).card : ℝ) * r^2 ≤
      ∑ j ∈ largePerturb r W W₀, ∑ k : Fin d, (W j k - W₀ j k) ^ 2 := by
    calc ((largePerturb r W W₀).card : ℝ) * r^2 = ∑ j ∈ largePerturb r W W₀, r^2 := by simp
    _ ≤ ∑ j ∈ largePerturb r W W₀, ∑ k : Fin d, (W j k - W₀ j k) ^ 2 := Finset.sum_le_sum hr_sq_le
  have h_sum_upper : ∑ j ∈ largePerturb r W W₀, ∑ k : Fin d, (W j k - W₀ j k) ^ 2 ≤ B^2 := by
    calc ∑ j ∈ largePerturb r W W₀, ∑ k : Fin d, (W j k - W₀ j k) ^ 2 ≤
        ∑ j : Fin m, ∑ k : Fin d, (W j k - W₀ j k) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.subset_univ _
          · intro i _ _
            apply Finset.sum_nonneg
            intro k _
            exact sq_nonneg _
    _ = (Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2))^2 := by
      apply (Real.sq_sqrt _).symm
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro k _
      exact sq_nonneg _
    _ ≤ B^2 := by
      have h_frob_nonneg : 0 ≤ Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2) := by
        exact Real.sqrt_nonneg _
      nlinarith [h_frob, h_frob_nonneg]
  have h_bound : ((largePerturb r W W₀).card : ℝ) * r^2 ≤ B^2 := h_sum_lower.trans h_sum_upper
  rw [div_pow]
  exact (le_div_iff₀ hr_pos).mpr h_bound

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

-- Bound B * m^(-1/4) * log(1/δ)^(1/4) ≤ B * m^(-1/6) * log(1/δ)^(1/4)
private lemma rpow_m_neg_quarter_bound
    (m : ℕ) (hm : 1 ≤ m) (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 < δ) (hδ1 : δ < 1) :
    B * ((m : ℝ) ^ (-1/4 : ℝ) * Real.log (1 / δ) ^ (1/4 : ℝ)) ≤
      B * ((m : ℝ) ^ (-1/6 : ℝ) * Real.log (1 / δ) ^ (1/4 : ℝ)) :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (m_pow_bound m hm)
    (Real.rpow_nonneg (Real.log_nonneg (one_le_one_div hδ hδ1.le)) _)) hB

-- Bound √2 * B^(4/3) * m^(-1/6) ≤ 2 * B^(4/3) * m^(-1/6)
private lemma sqrt_two_mul_b_rpow_le
    (m : ℕ) (hm : 1 ≤ m) (B : ℝ) (hB : 0 ≤ B) :
    Real.sqrt 2 * B ^ (4/3 : ℝ) * (m : ℝ) ^ (-1/6 : ℝ) ≤
      2 * B ^ (4/3 : ℝ) * (m : ℝ) ^ (-1/6 : ℝ) := by
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)

/-- Algebraic estimate used to tidy the exponents in `reluLinearizationBound`: for `r = B^{2/3} /
m^{1/3}` the quantity `B / √m · √(m r + √(m / 2 · log (1/δ)) + (B/r)²)` is at most `(2 B^{4/3} +
B (log (1/δ))^{1/4}) / m^{1/6}`. -/
lemma reluLinearization_algebraic_bound
    (m : ℕ) (hm : 1 ≤ m) (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let r := B ^ (2/3 : ℝ) / (m : ℝ) ^ (1/3 : ℝ)
    let S_bound := (m : ℝ) * r + Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) + (B / r) ^ 2
    B / Real.sqrt m * Real.sqrt S_bound ≤
      (2 * B ^ (4 / 3 : ℝ) + B * Real.log (1 / δ) ^ (1 / 4 : ℝ)) /
        (m : ℝ) ^ (1 / 6 : ℝ) := by
  intro r S_bound
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast (by linarith : 0 < m)
  have h_r_sq : (B / r) ^ 2 = B ^ (2/3 : ℝ) * (m : ℝ) ^ (2/3 : ℝ) := by
    dsimp [r]
    calc (B / (B ^ (2/3 : ℝ) / (m : ℝ) ^ (1/3 : ℝ))) ^ 2
      _ = (B * (m : ℝ) ^ (1/3 : ℝ) / B ^ (2/3 : ℝ)) ^ 2 := by rw [div_div_eq_mul_div]
      _ = (B ^ (1 : ℝ) * (m : ℝ) ^ (1/3 : ℝ) / B ^ (2/3 : ℝ)) ^ 2 := by
        have hB1 : B = B ^ (1 : ℝ) := by rw [Real.rpow_one]
        nth_rw 1 [hB1]
      _ = (B ^ (1 : ℝ) / B ^ (2/3 : ℝ) * (m : ℝ) ^ (1/3 : ℝ)) ^ 2 := by ring
      _ = (B ^ (1 - 2/3 : ℝ) * (m : ℝ) ^ (1/3 : ℝ)) ^ 2 := by
        by_cases hB0 : B = 0
        · subst hB0; norm_num
        · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
          congr 1
          congr 1
          rw [← Real.rpow_sub hB_pos]
      _ = (B ^ (1/3 : ℝ) * (m : ℝ) ^ (1/3 : ℝ)) ^ 2 := by
        congr 2
        congr 1
        norm_num
      _ = B ^ (2/3 : ℝ) * (m : ℝ) ^ (2/3 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast]
        rw [← Real.rpow_mul hB, ← Real.rpow_mul hm_pos.le]
        congr 1 <;> norm_num
  have h_mr : (m : ℝ) * r = B ^ (2/3 : ℝ) * (m : ℝ) ^ (2/3 : ℝ) := by
    dsimp [r]
    have h1 : (m : ℝ) * (B ^ (2/3 : ℝ) / (m : ℝ) ^ (1/3 : ℝ)) =
        B ^ (2/3 : ℝ) * ((m : ℝ) / (m : ℝ) ^ (1/3 : ℝ)) := by ring
    rw [h1]
    have h2 : (m : ℝ) / (m : ℝ) ^ (1/3 : ℝ) = (m : ℝ) ^ (2/3 : ℝ) := by
      nth_rw 1 [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_sub hm_pos]
      congr 1
      norm_num
    rw [h2]
  have h_S_bound : S_bound = 2 * B ^ (2/3 : ℝ) * (m : ℝ) ^ (2/3 : ℝ) +
      Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) := by
    dsimp [S_bound]
    rw [h_r_sq, h_mr]
    ring
  have h_S_div : S_bound / (m : ℝ) = 2 * B ^ (2/3 : ℝ) * (m : ℝ) ^ (-1/3 : ℝ) +
      Real.sqrt (1 / (2 * (m : ℝ)) * Real.log (1 / δ)) := by
    rw [h_S_bound, add_div]
    congr 1
    · have h1 : 2 * B ^ (2/3 : ℝ) * (m : ℝ) ^ (2/3 : ℝ) / (m : ℝ) =
        2 * B ^ (2/3 : ℝ) * ((m : ℝ) ^ (2/3 : ℝ) / (m : ℝ)) := by ring
      rw [h1]
      have h2 : (m : ℝ) ^ (2/3 : ℝ) / (m : ℝ) = (m : ℝ) ^ (-1/3 : ℝ) := by
        nth_rw 2 [← Real.rpow_one (m : ℝ)]
        rw [← Real.rpow_sub hm_pos]
        congr 1
        norm_num
      rw [h2]
    · have h_log_pos : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1.le)
      have h_pos : 0 ≤ (m : ℝ) / 2 * Real.log (1 / δ) := by positivity
      calc Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) / (m : ℝ)
        _ = Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) / Real.sqrt ((m : ℝ) ^ 2) := by
          rw [Real.sqrt_sq hm_pos.le]
        _ = Real.sqrt (((m : ℝ) / 2 * Real.log (1 / δ)) / (m : ℝ) ^ 2) :=
            by rw [← Real.sqrt_div h_pos]
        _ = Real.sqrt (1 / (2 * (m : ℝ)) * Real.log (1 / δ)) := by
          congr 1
          calc (m : ℝ) / 2 * Real.log (1 / δ) / ((m : ℝ) ^ 2)
            _ = ((m : ℝ) / (m : ℝ) ^ 2) / 2 * Real.log (1 / δ) := by ring
            _ = (1 / (m : ℝ)) / 2 * Real.log (1 / δ) := by
              congr 2
              rw [sq, div_mul_eq_div_div, div_self hm_pos.ne', one_div]
            _ = 1 / (2 * (m : ℝ)) * Real.log (1 / δ) := by ring
  have h_LHS : B / Real.sqrt (m : ℝ) * Real.sqrt S_bound = B * Real.sqrt (S_bound / (m : ℝ)) := by
    have h1 : B / Real.sqrt (m : ℝ) * Real.sqrt S_bound = B * (Real.sqrt S_bound / Real.sqrt (m :
        ℝ)) := by ring
    rw [h1, ← Real.sqrt_div]
    rw [h_S_bound]
    positivity
  have h_sqrt_S_div : Real.sqrt (S_bound / (m : ℝ)) ≤ Real.sqrt (2 * B ^ (2/3 : ℝ) * (m : ℝ) ^ (-1/3
      : ℝ)) + Real.sqrt (Real.sqrt (1 / (2 * (m : ℝ)) * Real.log (1 / δ))) := by
    rw [h_S_div]
    exact Real.sqrt_add_le_add_sqrt _ _
  have h_term1 : Real.sqrt (2 * B ^ (2/3 : ℝ) * (m : ℝ) ^ (-1/3 : ℝ)) =
      Real.sqrt 2 * B ^ (1/3 : ℝ) * (m : ℝ) ^ (-1/6 : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [sqrt_B_pow B hB, sqrt_m_pow m]
  have h_term2 : Real.sqrt (Real.sqrt (1 / (2 * (m : ℝ)) * Real.log (1 / δ))) =
      (2 * (m : ℝ)) ^ (-1/4 : ℝ) * Real.log (1 / δ) ^ (1/4 : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    rw [sqrt_sqrt_m_pow m hm]
    congr 1
    have h_log_pos : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1.le)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h_log_pos]
    congr 1
    norm_num
  have h_B_pow : B * B ^ (1/3 : ℝ) = B ^ (4/3 : ℝ) := by
    by_cases hB0 : B = 0
    · subst hB0; norm_num
    · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have h2 : B * B ^ (1/3 : ℝ) = B ^ (1 : ℝ) * B ^ (1/3 : ℝ) := by
        congr 1
        exact (Real.rpow_one B).symm
      rw [h2, ← Real.rpow_add hB_pos]
      congr 1
      norm_num
  have h_bound1 : B * ((2 * (m : ℝ)) ^ (-1/4 : ℝ) * Real.log (1 / δ) ^ (1/4 : ℝ)) ≤
      B * ((m : ℝ) ^ (-1/4 : ℝ) * Real.log (1 / δ) ^ (1/4 : ℝ)) := by
    have h2 : (2 * (m : ℝ)) ^ (-1/4 : ℝ) = (2 : ℝ) ^ (-1/4 : ℝ) * (m : ℝ) ^ (-1/4 : ℝ) :=
        Real.mul_rpow (by positivity) (by positivity)
    rw [h2]
    have h3_0 : (2 : ℝ) ^ (-1/4 : ℝ) ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by
        norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1/4 : ℝ) ≤ 0)
    have h3 : (2 : ℝ) ^ (-1/4 : ℝ) ≤ (1 : ℝ) := by
      calc (2 : ℝ) ^ (-1/4 : ℝ)
        _ ≤ (2 : ℝ) ^ (0 : ℝ) := h3_0
        _ = (1 : ℝ) := Real.rpow_zero _
    have h4 : (2 : ℝ) ^ (-1/4 : ℝ) * (m : ℝ) ^ (-1/4 : ℝ) ≤ (1 : ℝ) * (m : ℝ) ^ (-1/4 : ℝ) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hm_pos.le _)
    rw [one_mul] at h4
    have h_log_pos : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1.le)
    have h5 : (2 : ℝ) ^ (-1/4 : ℝ) * (m : ℝ) ^ (-1/4 : ℝ) * Real.log (1 / δ) ^ (1/4 : ℝ) ≤
        (m : ℝ) ^ (-1/4 : ℝ) * Real.log (1 / δ) ^ (1/4 : ℝ) :=
        mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg h_log_pos _)
    exact mul_le_mul_of_nonneg_left h5 hB
  have h_bound2 := rpow_m_neg_quarter_bound m hm B δ hB hδ hδ1
  have h_bound3 := sqrt_two_mul_b_rpow_le m hm B hB
  calc B / Real.sqrt (m : ℝ) * Real.sqrt S_bound
    _ = B * Real.sqrt (S_bound / (m : ℝ)) := h_LHS
    _ ≤ B * (Real.sqrt 2 * B ^ (1/3 : ℝ) * (m : ℝ) ^ (-1/6 : ℝ) +
        (2 * (m : ℝ)) ^ (-1/4 : ℝ) * Real.log (1 / δ) ^ (1/4 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hB
      calc Real.sqrt (S_bound / (m : ℝ))
        _ ≤ Real.sqrt (2 * B ^ (2/3 : ℝ) * (m : ℝ) ^ (-1/3 : ℝ)) +
            Real.sqrt (Real.sqrt (1 / (2 * (m : ℝ)) * Real.log (1 / δ))) := h_sqrt_S_div
        _ = Real.sqrt 2 * B ^ (1/3 : ℝ) * (m : ℝ) ^ (-1/6 : ℝ) +
            (2 * (m : ℝ)) ^ (-1/4 : ℝ) * Real.log (1 / δ) ^ (1/4 : ℝ) := by rw [h_term1, h_term2]
    _ = Real.sqrt 2 * (B * B ^ (1/3 : ℝ)) * (m : ℝ) ^ (-1/6 : ℝ) +
        B * ((2 * (m : ℝ)) ^ (-1/4 : ℝ) * Real.log (1 / δ) ^ (1/4 : ℝ)) := by ring
    _ = Real.sqrt 2 * B ^ (4/3 : ℝ) * (m : ℝ) ^ (-1/6 : ℝ) +
        B * ((2 * (m : ℝ)) ^ (-1/4 : ℝ) * Real.log (1 / δ) ^ (1/4 : ℝ)) := by rw [h_B_pow]
    _ ≤ 2 * B ^ (4/3 : ℝ) * (m : ℝ) ^ (-1/6 : ℝ) + B * ((2 * (m : ℝ)) ^ (-1/4 : ℝ) * Real.log (1 /
        δ) ^ (1/4 : ℝ)) := add_le_add h_bound3 (le_refl _)
    _ ≤ 2 * B ^ (4/3 : ℝ) * (m : ℝ) ^ (-1/6 : ℝ) + B * ((m : ℝ) ^ (-1/4 : ℝ) * Real.log (1 / δ) ^
        (1/4 : ℝ)) := add_le_add (le_refl _) h_bound1
    _ ≤ 2 * B ^ (4/3 : ℝ) * (m : ℝ) ^ (-1/6 : ℝ) + B * ((m : ℝ) ^ (-1/6 : ℝ) * Real.log (1 / δ) ^
        (1/4 : ℝ)) := add_le_add (le_refl _) h_bound2
    _ = (2 * B ^ (4/3 : ℝ) + B * Real.log (1 / δ) ^ (1/4 : ℝ)) / (m : ℝ) ^ (1/6 : ℝ) := by
      have h1 : (m : ℝ) ^ (-1/6 : ℝ) = 1 / (m : ℝ) ^ (1/6 : ℝ) := by
        calc (m : ℝ) ^ (-1/6 : ℝ)
          _ = (m : ℝ) ^ (-(1/6 : ℝ)) := by congr 1; norm_num
          _ = ((m : ℝ) ^ (1/6 : ℝ))⁻¹ := Real.rpow_neg hm_pos.le _
          _ = 1 / (m : ℝ) ^ (1/6 : ℝ) := (one_div _).symm
      rw [h1]
      ring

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


-- Bound 1 - δ ≤ (𝒩(0,1)^{m×d}).real {W₀ | P W₀} when P holds for all W₀
private lemma measure_ge_one_sub_delta_of_univ
    {m d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {P : (Fin m → Fin d → ℝ) → Prop}
    (hP : ∀ W₀, P W₀) :
    1 - δ ≤ (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1).real {W₀ | P W₀} := by
  have h_univ : {W₀ | P W₀} = Set.univ := Set.ext fun W₀ => iff_true_intro (hP W₀)
  rw [h_univ]
  have h_prob_univ : (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d =>
      gaussianReal 0 1).real Set.univ = 1 := by simp
  rw [h_prob_univ]
  exact sub_le_self 1 (le_of_lt hδ)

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
  have h_log_pos : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_div hδ |>.mpr (le_of_lt hδ1))
  by_cases hx_pos : 0 < x ⬝ᵥ x
  swap
  · -- x = 0 case
    have hx_zero_norm : x ⬝ᵥ x = 0 := le_antisymm (not_lt.mp hx_pos) (dotProduct_self_star_nonneg x)
    have hx_zero : x = 0 := dotProduct_self_eq_zero.mp hx_zero_norm
    subst hx_zero
    apply measure_ge_one_sub_delta_of_univ hδ
    intro W₀ W _
    have heval0 : evalSingle relu W a 0 = 0 := by simp [evalSingle, relu, Finset.sum_const_zero]
    have hlin0 : linearization (σ := relu) (σ' := threshold) a 0 W₀ W = 0 := by
      simp [linearization, evalSingle, relu, threshold, Finset.sum_const_zero]
    rw [heval0, hlin0, sub_zero, abs_zero]
    positivity
  by_cases hm : m = 0
  · -- m = 0 case
    subst hm
    apply measure_ge_one_sub_delta_of_univ hδ
    intro W₀ W _
    have heval0 : evalSingle relu W a x = 0 := by simp [evalSingle, Real.sqrt_zero]
    have hlin0 : linearization (σ := relu) (σ' := threshold) a x W₀ W = 0 := by
      simp [linearization, evalSingle, Real.sqrt_zero]
    rw [heval0, hlin0, sub_zero, abs_zero]
    positivity
  by_cases hB_zero : B = 0
  · -- B = 0 case
    subst hB_zero
    apply measure_ge_one_sub_delta_of_univ hδ
    intro W₀ W hW
    have hW_eq : W = W₀ := by
      have hnorm := Real.sqrt_nonneg (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2)
      have hnorm_zero : Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2) = 0 :=
          le_antisymm hW hnorm
      have hdiff := (sqrt_sum_sq_eq_zero (fun i k => W i k - W₀ i k)).mp hnorm_zero
      ext i k; exact sub_eq_zero.mp (congr_fun (congr_fun hdiff i) k)
    have hlin : linearization (σ := relu) (σ' := threshold) a x W₀ W₀ =
        evalSingle relu W₀ a x := by
      simp [linearization, evalSingle, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hW_eq, hlin, sub_self, abs_zero]
    positivity
  have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB_zero)
  let r := B ^ (2 / 3 : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)
  have hr : 0 < r := by
    apply div_pos
    · exact Real.rpow_pos_of_pos hB_pos _
    · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) _
  have h_sign_conc := reluSignConcentration (m := m) x hx_pos r hr δ hδ hδ1
  have h_compl : {W₀ : Fin m → Fin d → ℝ | ((signAmbiguous r x W₀).card : ℝ) ≤ (m : ℝ) * r +
      Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ))} =
    {W₀ : Fin m → Fin d → ℝ | (m : ℝ) * r + Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) <
        ((signAmbiguous r x W₀).card : ℝ)}ᶜ := by
    ext W₀
    simp only [Set.mem_ofPred, Set.mem_compl_iff]
    exact not_lt.symm
  -- The probability of the complement is ≥ 1 - δ
  apply le_trans (b := (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d =>
      gaussianReal 0 1).real {W₀ : Fin m → Fin d → ℝ | ((signAmbiguous r x
      W₀).card : ℝ) ≤ (m : ℝ) * r + Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ))})
  · rw [h_compl, measureReal_compl]
    · have h_prob_univ : (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1).real Set.univ = 1 := by simp
      rw [h_prob_univ]
      exact sub_le_sub_left h_sign_conc 1
    · exact measurableSet_lt measurable_const (measurable_signAmbiguous_card r x)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro W₀ h_W₀ W h_W
  let S1 := signAmbiguous r x W₀
  let S2 := largePerturb r W W₀
  let S := badSet r r x W W₀
  have h_S1 : (S1.card : ℝ) ≤ (m : ℝ) * r + Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) := h_W₀
  have h_S2 : (S2.card : ℝ) ≤ (B / r) ^ 2 := card_largePerturb_bound W W₀ r B hr h_W
  have h_S_card : (S.card : ℝ) ≤ (m : ℝ) * r + Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) +
      (B / r) ^ 2 := by
    have h1 : S.card ≤ S1.card + S2.card := by
      apply le_trans (Finset.card_le_card (by rfl))
      exact Finset.card_union_le S1 S2
    have h2 : (S.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) := by
      exact_mod_cast h1
    linarith
  have h_diff_S : |evalSingle relu W a x - linearization (σ := relu) (σ' :=
      threshold) a x W₀ W| ≤ B / Real.sqrt (m : ℝ) * Real.sqrt (S.card : ℝ) := by
    have h_sub_eq := relu_eval_sub_linearization_eq a x W W₀
    rw [h_sub_eq]
    have h_zero : ∀ j : Fin m, j ∉ S →
        a j * relu (∑ k, W j k * x k) -
        a j * threshold (∑ k, W₀ j k * x k) * ∑ k, W j k * x k = 0 :=
      fun j hj => relu_error_eq_zero_outside_badSet a x W W₀ r j hj
    have h_sum := sum_eq_sum_badSet a x W W₀ r h_zero
    rw [h_sum]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h_sum_le := relu_error_sum_le a ha x W W₀ S
    have h_sum_cs := relu_error_cs_bound x hx W W₀ B h_W S
    calc (m : ℝ)⁻¹.sqrt * |∑ j ∈ S, (a j * relu (∑ k, W j k * x k) -
          a j * threshold (∑ k, W₀ j k * x k) * ∑ k, W j k * x k)|
      _ ≤ (m : ℝ)⁻¹.sqrt * ∑ j ∈ S, |∑ k, (W j k - W₀ j k) * x k| :=
        mul_le_mul_of_nonneg_left h_sum_le (Real.sqrt_nonneg _)
      _ ≤ (m : ℝ)⁻¹.sqrt * (Real.sqrt (S.card : ℝ) * B) :=
        mul_le_mul_of_nonneg_left h_sum_cs (Real.sqrt_nonneg _)
      _ = B / Real.sqrt (m : ℝ) * Real.sqrt (S.card : ℝ) := by
        rw [Real.sqrt_inv]
        ring
  have h_alg := reluLinearization_algebraic_bound m (Nat.pos_of_ne_zero hm) B δ hB hδ hδ1
  have h_bound : B / Real.sqrt (m : ℝ) * Real.sqrt (S.card : ℝ) ≤
      B / Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) * r + Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) +
      (B / r) ^ 2) := by
    apply mul_le_mul_of_nonneg_left
    · apply Real.sqrt_le_sqrt h_S_card
    · positivity
  exact le_trans h_diff_S (le_trans h_bound h_alg)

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

-- Card bound for 3-way union of Finsets
private lemma card_union3_le {α : Type*} [DecidableEq α] (s1 s2 s3 : Finset α) :
    (s1 ∪ s2 ∪ s3).card ≤ s1.card + s2.card + s3.card := by
  have h1 := Finset.card_union_le (s1 ∪ s2) s3
  have h2 := Finset.card_union_le s1 s2
  omega

-- Constant scaling bound for 2nd order ReLU: 2√2 ≤ 3 and 4√2 ≤ 6
private lemma relu_secondOrder_scaling_bound
    (m : ℕ) (hm : m ≠ 0) (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 < δ) (hδ1 : δ < 1)
    (S_bound : ℝ)
    (h_alg : B / Real.sqrt (m : ℝ) * Real.sqrt S_bound ≤
      (2 * B ^ (4 / 3 : ℝ) + B * Real.log (1 / δ) ^ (1 / 4 : ℝ)) / (m : ℝ) ^ (1 / 6 : ℝ))
    (S_card : ℝ) (h_S_le : S_card ≤ 2 * S_bound) :
    (2 * B) / Real.sqrt (m : ℝ) * Real.sqrt S_card ≤
      (6 * B ^ (4 / 3 : ℝ) + 3 * B * Real.log (1 / δ) ^ (1 / 4 : ℝ)) / (m : ℝ) ^ (1 / 6 : ℝ) := by
  have h_sqrt_S : Real.sqrt S_card ≤ Real.sqrt 2 * Real.sqrt S_bound := by
    have h_sqrt := Real.sqrt_le_sqrt h_S_le
    rwa [Real.sqrt_mul (by positivity)] at h_sqrt
  have h_sqrt2_3 : 2 * Real.sqrt 2 ≤ 3 := by
    have h1 : (2 * Real.sqrt 2)^2 = 8 := by ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have h2 : (3 : ℝ)^2 = 9 := by norm_num
    have h_sq_le : (2 * Real.sqrt 2)^2 ≤ (3 : ℝ)^2 := by linarith
    have h_pos1 : 0 ≤ 2 * Real.sqrt 2 := by positivity
    have h_pos2 : 0 ≤ (3 : ℝ) := by norm_num
    have h_abs := sq_le_sq.mp h_sq_le
    rwa [abs_of_nonneg h_pos1, abs_of_nonneg h_pos2] at h_abs
  have h_sqrt2_6 : 4 * Real.sqrt 2 ≤ 6 := by
    have h1 : (4 * Real.sqrt 2)^2 = 32 := by ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
    have h_sq_le : (4 * Real.sqrt 2)^2 ≤ (6 : ℝ)^2 := by linarith
    have h_pos1 : 0 ≤ 4 * Real.sqrt 2 := by positivity
    have h_pos2 : 0 ≤ (6 : ℝ) := by norm_num
    have h_abs := sq_le_sq.mp h_sq_le
    rwa [abs_of_nonneg h_pos1, abs_of_nonneg h_pos2] at h_abs
  have h_log_pos : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ hδ1.le)
  have h_b1 : 0 ≤ B ^ (4 / 3 : ℝ) := Real.rpow_nonneg hB _
  have h_b2 : 0 ≤ B * Real.log (1 / δ) ^ (1 / 4 : ℝ) := mul_nonneg hB (Real.rpow_nonneg h_log_pos _)
  have h_m_pow_pos : 0 ≤ (m : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  calc (2 * B) / Real.sqrt (m : ℝ) * Real.sqrt S_card
    _ ≤ (2 * B) / Real.sqrt (m : ℝ) * (Real.sqrt 2 * Real.sqrt S_bound) := by
      have h_factor : 0 ≤ (2 * B) / Real.sqrt (m : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left h_sqrt_S h_factor
    _ = (2 * Real.sqrt 2) * (B / Real.sqrt (m : ℝ) * Real.sqrt S_bound) := by ring
    _ ≤ (2 * Real.sqrt 2) * ((2 * B ^ (4 / 3 : ℝ) + B * Real.log (1 / δ) ^ (1 / 4 : ℝ)) / (m : ℝ) ^
        (1 / 6 : ℝ)) := by
      have h_factor : 0 ≤ 2 * Real.sqrt 2 := by positivity
      exact mul_le_mul_of_nonneg_left h_alg h_factor
    _ = (2 * Real.sqrt 2 * (2 * B ^ (4 / 3 : ℝ) + B * Real.log (1 / δ) ^ (1 / 4 : ℝ))) / (m :
        ℝ) ^ (1 / 6 : ℝ) := by ring
    _ ≤ (6 * B ^ (4 / 3 : ℝ) + 3 * B * Real.log (1 / δ) ^ (1 / 4 : ℝ)) / (m : ℝ) ^ (1 / 6 : ℝ) := by
      have h_num1 : 2 * Real.sqrt 2 * (2 * B ^ (4 / 3 : ℝ)) ≤ 6 * B ^ (4 / 3 : ℝ) := by
        nlinarith [h_sqrt2_6, h_b1]
      have h_num2 : 2 * Real.sqrt 2 * (B * Real.log (1 / δ) ^ (1 / 4 : ℝ)) ≤
          3 * B * Real.log (1 / δ) ^ (1 / 4 : ℝ) := by
        nlinarith [h_sqrt2_3, h_b2]
      have h_sum_num : 2 * Real.sqrt 2 * (2 * B ^ (4 / 3 : ℝ) +
          B * Real.log (1 / δ) ^ (1 / 4 : ℝ)) ≤
          6 * B ^ (4 / 3 : ℝ) + 3 * B * Real.log (1 / δ) ^ (1 / 4 : ℝ) := by linarith [h_num1,
              h_num2]
      exact div_le_div_of_nonneg_right h_sum_num h_m_pow_pos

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
  have h_log_pos : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_div hδ |>.mpr (le_of_lt hδ1))
  by_cases hx_pos : 0 < x ⬝ᵥ x
  swap
  · -- x = 0 case
    have hx_zero_norm : x ⬝ᵥ x = 0 := le_antisymm (not_lt.mp hx_pos) (dotProduct_self_star_nonneg x)
    have hx_zero : x = 0 := dotProduct_self_eq_zero.mp hx_zero_norm
    subst hx_zero
    apply measure_ge_one_sub_delta_of_univ hδ
    intro W₀ W V _ _
    have heval0 : evalSingle relu V a 0 = 0 := by simp [evalSingle, relu, Finset.sum_const_zero]
    have hlin0 : linearization (σ := relu) (σ' := threshold) a 0 W V = 0 := by
      simp [linearization, evalSingle, relu, threshold, Finset.sum_const_zero]
    rw [heval0, hlin0, sub_zero, abs_zero]
    positivity
  by_cases hm : m = 0
  · -- m = 0 case
    subst hm
    apply measure_ge_one_sub_delta_of_univ hδ
    intro W₀ W V _ _
    have heval0 : evalSingle relu V a x = 0 := by simp [evalSingle, Real.sqrt_zero]
    have hlin0 : linearization (σ := relu) (σ' := threshold) a x W V = 0 := by
      simp [linearization, evalSingle, Real.sqrt_zero]
    rw [heval0, hlin0, sub_zero, abs_zero]
    positivity
  by_cases hB_zero : B = 0
  · -- B = 0 case
    subst hB_zero
    apply measure_ge_one_sub_delta_of_univ hδ
    intro W₀ W V hW hV
    have hW_eq : W = W₀ := by
      have hnorm := Real.sqrt_nonneg (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2)
      have hnorm_zero : Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (W i k - W₀ i k) ^ 2) = 0 :=
          le_antisymm hW hnorm
      have hdiff := (sqrt_sum_sq_eq_zero (fun i k => W i k - W₀ i k)).mp hnorm_zero
      ext i k; exact sub_eq_zero.mp (congr_fun (congr_fun hdiff i) k)
    have hV_eq : V = W₀ := by
      have hnorm := Real.sqrt_nonneg (∑ i : Fin m, ∑ k : Fin d, (V i k - W₀ i k) ^ 2)
      have hnorm_zero : Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (V i k - W₀ i k) ^ 2) = 0 :=
          le_antisymm hV hnorm
      have hdiff := (sqrt_sum_sq_eq_zero (fun i k => V i k - W₀ i k)).mp hnorm_zero
      ext i k; exact sub_eq_zero.mp (congr_fun (congr_fun hdiff i) k)
    rw [hW_eq, hV_eq]
    have hlin : linearization (σ := relu) (σ' := threshold) a x W₀ W₀ =
        evalSingle relu W₀ a x := by
      simp [linearization, evalSingle, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hlin, sub_self, abs_zero]
    positivity
  have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB_zero)
  let r := B ^ (2 / 3 : ℝ) / (m : ℝ) ^ (1 / 3 : ℝ)
  have hr : 0 < r := by
    apply div_pos
    · exact Real.rpow_pos_of_pos hB_pos _
    · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) _
  have h_sign_conc := reluSignConcentration (m := m) x hx_pos r hr δ hδ hδ1
  have h_compl : {W₀ : Fin m → Fin d → ℝ | ((signAmbiguous r x W₀).card : ℝ) ≤ (m : ℝ) * r +
      Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ))} =
    {W₀ : Fin m → Fin d → ℝ | (m : ℝ) * r + Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) <
        ((signAmbiguous r x W₀).card : ℝ)}ᶜ := by
    ext W₀
    simp only [Set.mem_ofPred, Set.mem_compl_iff]
    exact not_lt.symm
  apply le_trans (b := (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d =>
      gaussianReal 0 1).real {W₀ | ((signAmbiguous r x W₀).card : ℝ) ≤ (m : ℝ) * r + Real.sqrt ((m :
      ℝ) / 2 * Real.log (1 / δ))})
  · rw [h_compl, measureReal_compl]
    · have h_prob_univ : (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin d =>
        gaussianReal 0 1).real Set.univ = 1 := by simp
      rw [h_prob_univ]
      exact sub_le_sub_left h_sign_conc 1
    · exact measurableSet_lt measurable_const (measurable_signAmbiguous_card r x)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro W₀ h_W₀ W V h_W h_V
  let S1 := signAmbiguous r x W₀
  let S2 := largePerturb r W W₀
  let S3 := largePerturb r V W₀
  let S := S1 ∪ S2 ∪ S3
  have h_S1 : (S1.card : ℝ) ≤ (m : ℝ) * r + Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) := h_W₀
  have h_S2 : (S2.card : ℝ) ≤ (B / r) ^ 2 := card_largePerturb_bound W W₀ r B hr h_W
  have h_S3 : (S3.card : ℝ) ≤ (B / r) ^ 2 := card_largePerturb_bound V W₀ r B hr h_V
  have h_S_card : (S.card : ℝ) ≤ (m : ℝ) * r + Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) +
      2 * (B / r) ^ 2 := by
    have h1 : S.card ≤ S1.card + S2.card + S3.card := card_union3_le S1 S2 S3
    have h2 : (S.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by exact_mod_cast h1
    linarith
  have h_frob_VW : Real.sqrt (∑ i : Fin m, ∑ k : Fin d, (V i k - W i k) ^ 2) ≤ 2 * B :=
      frob_sub_le V W W₀ B hB h_V h_W
  have h_diff_S : |evalSingle relu V a x -
      linearization (σ := relu) (σ' := threshold) a x W V| ≤
      (2 * B) / Real.sqrt (m : ℝ) * Real.sqrt (S.card : ℝ) := by
    have h_sub_eq := relu_eval_sub_linearization_eq a x V W
    rw [h_sub_eq]
    have hj_badW : ∀ j : Fin m, j ∉ S → j ∉ badSet r r x W W₀ :=
        fun j hj h => hj (Finset.mem_union_left S3 h)
    have hj_badV : ∀ j : Fin m, j ∉ S → j ∉ badSet r r x V W₀ := fun j hj h => by
      rcases Finset.mem_union.mp h with h1 | h3
      · exact hj (Finset.mem_union_left S3 (Finset.mem_union_left S2 h1))
      · exact hj (Finset.mem_union_right (S1 ∪ S2) h3)
    have h_zero : ∀ j : Fin m, j ∉ S →
        a j * relu (∑ k, V j k * x k) -
        a j * threshold (∑ k, W j k * x k) * ∑ k, V j k * x k = 0 := by
      intro j hj
      have h_sign_W := sign_preserved_outside_badSet r x W W₀ j (hj_badW j hj)
      have h_sign_V := sign_preserved_outside_badSet r x V W₀ j (hj_badV j hj)
      dsimp [relu, threshold]
      rw [mul_assoc, ← mul_sub]
      split_ifs with h_W
      · have h_W₀ : 0 ≤ ∑ k, W₀ j k * x k := h_sign_W.mp h_W
        have h_V : 0 ≤ ∑ k, V j k * x k := h_sign_V.mpr h_W₀
        rw [max_eq_left h_V, one_mul, sub_self, mul_zero]
      · push Not at h_W
        have h_W₀ : ¬(0 ≤ ∑ k, W₀ j k * x k) := fun h => by linarith [h_sign_W.mpr h, h_W]
        have h_V : ¬(0 ≤ ∑ k, V j k * x k) := fun h => by linarith [h_sign_V.mp h, h_W₀]
        push Not at h_V
        rw [max_eq_right h_V.le, zero_mul, sub_zero, mul_zero]
    have h_sum : ∑ j : Fin m, (a j * relu (∑ k, V j k * x k) -
        a j * threshold (∑ k, W j k * x k) * ∑ k, V j k * x k) =
        ∑ j ∈ S, (a j * relu (∑ k, V j k * x k) -
        a j * threshold (∑ k, W j k * x k) * ∑ k, V j k * x k) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      exact h_zero j hj
    rw [h_sum, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h_sum_le := relu_error_sum_le a ha x V W S
    have h_sum_cs := relu_error_cs_bound x hx V W (2 * B) h_frob_VW S
    calc (m : ℝ)⁻¹.sqrt * |∑ j ∈ S, (a j * relu (∑ k, V j k * x k) -
          a j * threshold (∑ k, W j k * x k) * ∑ k, V j k * x k)|
      _ ≤ (m : ℝ)⁻¹.sqrt * ∑ j ∈ S, |∑ k, (V j k - W j k) * x k| :=
        mul_le_mul_of_nonneg_left h_sum_le (Real.sqrt_nonneg _)
      _ ≤ (m : ℝ)⁻¹.sqrt * (Real.sqrt (S.card : ℝ) * (2 * B)) :=
        mul_le_mul_of_nonneg_left h_sum_cs (Real.sqrt_nonneg _)
      _ = (2 * B) / Real.sqrt (m : ℝ) * Real.sqrt (S.card : ℝ) := by
        rw [Real.sqrt_inv]
        ring
  have h_alg := reluLinearization_algebraic_bound m (Nat.pos_of_ne_zero hm) B δ hB hδ hδ1
  have h_bound : (2 * B) / Real.sqrt (m : ℝ) * Real.sqrt (S.card : ℝ) ≤
      (6 * B ^ (4 / 3 : ℝ) + 3 * B * Real.log (1 / δ) ^ (1 / 4 : ℝ)) / (m : ℝ) ^ (1 / 6 : ℝ) := by
    let S_bound := (m : ℝ) * r + Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) + (B / r) ^ 2
    have h_mr : 0 ≤ (m : ℝ) * r := by positivity
    have h_sqrt_pos : 0 ≤ Real.sqrt ((m : ℝ) / 2 * Real.log (1 / δ)) := Real.sqrt_nonneg _
    have h_br : 0 ≤ (B / r) ^ 2 := by positivity
    have h_S_le : (S.card : ℝ) ≤ 2 * S_bound := by
      dsimp [S_bound]
      linarith [h_S_card, h_mr, h_sqrt_pos, h_br]
    exact relu_secondOrder_scaling_bound m hm B δ hB hδ hδ1 S_bound h_alg (S.card : ℝ) h_S_le
  exact h_diff_S.trans h_bound

end NTK

end
