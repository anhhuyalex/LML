/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.BlockOscillation
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.HadamardLoewner
import LeanMachineLearning.ForMathlib.Probability.Moments.CovarianceBlocks
import TauCeti.MeasureTheory.Integral.PosSemidef
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The covariance matrix of overlaps, averaged over levels

Marinari, Mourrat and Parisi bound the covariance matrix of the site overlaps of two replicas,
averaged over the levels of an ultrametric structure, by a multiple of the identity plus a matrix
with a small diagonal. This file contains the part of their proof that does not depend on the model:
the levels are divided into blocks, the averages over a block are concentrated, and the fluctuations
inside a block are controlled because the increments over the levels are orthogonal.

## Main results

* `ProbabilityTheory.exists_posSemidef_sum_overlap_covariance_le`: the matrix inequality.

## References

* E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards–Anderson model in large dimension*,
  Proposition 3.1.
-/

public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n K q : ℕ} {m : ℕ → κ → Ω → ℝ} {B C : ℕ → Ω → Matrix κ κ ℝ}

/-- The realized gain of the coordinate `k` at the level `j`. -/
local notation "ℓ[" j ", " k "]" => fun ω => 2 * m j k ω - m j k ω ^ 2

section Diagonal

variable (hm : ∀ j ≤ n, ∀ k, Measurable (m j k)) (hm1 : ∀ j ≤ n, ∀ k ω, |m j k ω| ≤ 1)
  (hinc : ∀ i j, i ≤ j → j ≤ n → ∀ k, ∫ ω, (m j k ω - m i k ω) ^ 2 ∂μ =
    ∫ ω, m j k ω ^ 2 ∂μ - ∫ ω, m i k ω ^ 2 ∂μ)

include hm hm1

omit [IsProbabilityMeasure μ] in
private theorem memLp_gain [IsFiniteMeasure μ] {j : ℕ} (hj : j ≤ n) (k : κ) :
    MemLp ℓ[j, k] 2 μ :=
  .of_bound (((hm j hj k).const_mul 2).sub ((hm j hj k).pow_const 2)).aestronglyMeasurable 3
    (ae_of_all _ fun ω => by
      obtain ⟨h1, h2⟩ := abs_le.1 (hm1 j hj k ω)
      exact abs_le.2 ⟨by nlinarith only [h1, h2], by nlinarith only [h1, h2]⟩)

/-- The variance of a realized gain is at most `4`, since its values are in `[-3, 1]`. -/
private theorem variance_gain_le {j : ℕ} (hj : j ≤ n) (k : κ) : Var[ℓ[j, k]; μ] ≤ 4 := by
  refine (variance_le_sq_of_bounded (a := -3) (b := 1) (ae_of_all _ fun ω => ?_)
    (memLp_gain hm hm1 hj k).aestronglyMeasurable.aemeasurable).trans_eq (by norm_num)
  obtain ⟨h1, h2⟩ := abs_le.1 (hm1 j hj k ω)
  exact ⟨by nlinarith only [h1, h2], by nlinarith only [h1, h2]⟩

include hinc

/-- The variance of the difference of two realized gains, bounded by the increment of the second
moments. -/
private theorem variance_gain_sub_le {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (k : κ) :
    Var[fun ω => ℓ[i, k] ω - ℓ[j, k] ω; μ] ≤
      16 * |∫ ω, m i k ω ^ 2 ∂μ - ∫ ω, m j k ω ^ 2 ∂μ| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm, ← variance_fun_neg]
    simpa only [neg_sub] using this hj hi (le_of_not_ge hij)
  have hb (ω : Ω) : (ℓ[i, k] ω - ℓ[j, k] ω) ^ 2 ≤ 16 * (m j k ω - m i k ω) ^ 2 := by
    obtain ⟨h1, h2⟩ := abs_le.1 (hm1 i hi k ω)
    obtain ⟨h3, h4⟩ := abs_le.1 (hm1 j hj k ω)
    have h5 : (2 - m i k ω - m j k ω) ^ 2 ≤ 16 := by
      nlinarith only [h1, h2, h3, h4]
    calc (2 * m i k ω - m i k ω ^ 2 - (2 * m j k ω - m j k ω ^ 2)) ^ 2
        = (2 - m i k ω - m j k ω) ^ 2 * (m j k ω - m i k ω) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
  have hsub : MemLp (fun ω => m j k ω - m i k ω) 2 μ := .of_bound
    ((hm j hj k).sub (hm i hi k)).aestronglyMeasurable 2 (ae_of_all _ fun ω =>
      (norm_sub_le _ _).trans ((add_le_add (hm1 j hj k ω) (hm1 i hi k ω)).trans_eq
        one_add_one_eq_two))
  refine (variance_le_expectation_sq
    ((memLp_gain hm hm1 hi k).sub (memLp_gain hm hm1 hj k)).aestronglyMeasurable).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
    (hsub.integrable_sq.const_mul 16) (ae_of_all _ hb)).trans ?_
  rw [integral_const_mul, hinc i j hij hj, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)

/-- The variances of the differences inside the blocks, divided by twice the length of a block, have
a sum of at most `8 * q`. -/
private theorem sum_variance_gain_sub_le (hn : n = K * q) (hq : 0 < q) (k : κ) :
    (2 * q : ℝ)⁻¹ * ∑ b : Fin K, ∑ i : Fin n with i.val / q = b, ∑ j : Fin n with j.val / q = b,
      Var[fun ω => ℓ[(i + 1 : ℕ), k] ω - ℓ[(j + 1 : ℕ), k] ω; μ] ≤ 8 * q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h0 (j : ℕ) : 0 ≤ ∫ ω, m j k ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have h1 : ∫ ω, m n k ω ^ 2 ∂μ ≤ 1 :=
    (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) (integrable_const 1)
      (ae_of_all _ fun ω => (sq_le_one_iff_abs_le_one _).2 (hm1 n le_rfl k ω))).trans_eq (by simp)
  have h2 := sum_abs_sub_le_of_blocks hn hq (p := fun j => ∫ ω, m j k ω ^ 2 ∂μ) fun i j hij hj =>
    sub_nonneg.1 ((integral_nonneg fun ω => sq_nonneg _).trans_eq (hinc i j hij hj k))
  have h3 : ∑ b : Fin K, ∑ i : Fin n with i.val / q = b, ∑ j : Fin n with j.val / q = b,
      Var[fun ω => ℓ[(i + 1 : ℕ), k] ω - ℓ[(j + 1 : ℕ), k] ω; μ] ≤ 16 * q ^ 2 := by
    refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      variance_gain_sub_le hm hm1 hinc i.isLt j.isLt k).trans ?_
    simp only [← Finset.mul_sum]
    nlinarith only [h2, h0 0, h1, mul_nonneg (sq_nonneg (q : ℝ)) (sub_nonneg.2 h1),
      mul_nonneg (sq_nonneg (q : ℝ)) (h0 0)]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  field_simp
  norm_num

end Diagonal

/-- The mean of the entrywise product of two matrices. -/
local notation "𝐇[" A ", " A' ", " j "]" =>
  Matrix.of fun k l => ∫ ω, A j ω k l * A' j ω k l ∂μ

/-- The covariance matrix of the realized gains at the level `j`. -/
local notation "𝐆[" j "]" => Matrix.of fun k l => cov[ℓ[j, k], ℓ[j, l]; μ]

/-- The covariance matrix of the differences of the realized gains at the levels `i` and `j`. -/
local notation "𝐃[" i ", " j "]" => Matrix.of fun k l =>
  cov[fun ω => ℓ[i, k] ω - ℓ[j, k] ω, fun ω => ℓ[i, l] ω - ℓ[j, l] ω; μ]

omit [IsProbabilityMeasure μ] in
/-- A Hadamard product of positive semidefinite matrices keeps this property in the mean, and the
comparison `δ C ≤ B` gives comparisons of the means of the entrywise products. -/
private theorem posSemidef_mean_hadamard {j : ℕ}
    (hBi : ∀ k l, MemLp (fun ω => B j ω k l) 2 μ) (hCi : ∀ k l, MemLp (fun ω => C j ω k l) 2 μ)
    (hC : ∀ ω, (C j ω).PosSemidef) {δ ζ : ℝ} (hCB : ∀ ω, (B j ω - ζ • C j ω).PosSemidef)
    (hδ : 0 < δ) (hδζ : δ ≤ ζ) :
    ((δ⁻¹ ^ 2) • 𝐇[B, B, j] - 𝐇[C, C, j]).PosSemidef ∧
      (δ⁻¹ • 𝐇[B, B, j] - 𝐇[B, C, j]).PosSemidef := by
  have key {A A' : ℕ → Ω → Matrix κ κ ℝ} (hA : ∀ k l, MemLp (fun ω => A j ω k l) 2 μ)
      (hA' : ∀ k l, MemLp (fun ω => A' j ω k l) 2 μ) (c : ℝ)
      (h : ∀ ω, (c • (B j ω ⊙ B j ω) - A j ω ⊙ A' j ω).PosSemidef) :
      (c • 𝐇[B, B, j] - 𝐇[A, A', j]).PosSemidef := by
    have i1 (k l : κ) : Integrable (fun ω => c * (B j ω k l * B j ω k l)) μ :=
      ((hBi k l).integrable_mul (hBi k l)).const_mul c
    have i2 (k l : κ) : Integrable (fun ω => A j ω k l * A' j ω k l) μ :=
      (hA k l).integrable_mul (hA' k l)
    convert TauCeti.posSemidef_integral (ae_of_all μ h) (fun k l => ?_) using 1
    · ext k l
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.hadamard_apply, Matrix.of_apply,
        smul_eq_mul]
      rw [integral_sub (i1 k l) (i2 k l), integral_const_mul]
    · exact ((i1 k l).sub (i2 k l)).congr (ae_of_all _ fun ω => by
        simp only [Pi.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.hadamard_apply,
          smul_eq_mul])
  exact ⟨key hCi hCi _ fun ω => ((hC ω).inv_smul_hadamard_self_sub (hCB ω) hδ hδζ).1,
    key hBi hCi _ fun ω => ((hC ω).inv_smul_hadamard_self_sub (hCB ω) hδ hδζ).2⟩

/-- The covariance matrix `V` of the overlaps at one level is at most the mean of `C ⊙ C` plus the
covariance matrix of the realized gains. -/
private theorem posSemidef_reduction {j : ℕ} (hm : ∀ k, Measurable (m j k))
    (hm1 : ∀ k ω, |m j k ω| ≤ 1) (hCi : ∀ k l, MemLp (fun ω => C j ω k l) 2 μ)
    (hC : ∀ ω, (C j ω).PosSemidef) {W : Matrix κ κ ℝ}
    (hW : ∀ k l, W k l = ∫ ω, C j ω k l * C j ω k l ∂μ + cov[ℓ[j, k], ℓ[j, l]; μ] -
      2 * ∫ ω, m j k ω * m j l ω * C j ω k l ∂μ) :
    (𝐇[C, C, j] + 𝐆[j] - W).PosSemidef := by
  convert (TauCeti.posSemidef_integral (μ := μ) (M := fun ω =>
    Matrix.vecMulVec (fun k => m j k ω) (fun k => m j k ω) ⊙ C j ω) (ae_of_all _ fun ω => ?_)
      (fun k l => ?_)).smul (zero_le_two (α := ℝ)) using 1
  · ext k l
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.hadamard_apply,
      Matrix.of_apply, Matrix.vecMulVec_apply, hW, smul_eq_mul]
    ring
  · exact (by simpa using Matrix.posSemidef_vecMulVec_self_star (R := ℝ) fun k => m j k ω :
      (Matrix.vecMulVec (fun k => m j k ω) fun k => m j k ω).PosSemidef).hadamard (hC ω)
  · refine (((hCi k l).integrable one_le_two).bdd_mul (c := 1)
      ((hm k).mul (hm l)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)).congr
        (ae_of_all _ fun ω => by simp only [Matrix.hadamard_apply, Matrix.vecMulVec_apply,
          Pi.mul_apply])
    exact (norm_mul_le_of_le (hm1 k ω) (hm1 l ω)).trans_eq (one_mul 1)

/-- The variance of a weighted sum of realized gains over a set of levels. -/
private theorem variance_sum_gain_le [Fintype κ] {a : ℝ}
    (hvar : ∀ (w : κ → ℝ) (s : Finset (Fin n)),
      Var[fun ω => ∑ i ∈ s, ∑ k, w k * (1 - m (i + 1) k ω) ^ 2; μ] ≤
        a * ∑ i ∈ s, ∑ k, ∑ l, w k * w l * ∫ ω, B (i + 1) ω k l * C (i + 1) ω k l ∂μ)
    (hm : ∀ j ≤ n, ∀ k, Measurable (m j k)) (s : Finset (Fin n)) (w : κ → ℝ) :
    Var[fun ω => ∑ i ∈ s, ∑ k, w k * ℓ[(i + 1 : ℕ), k] ω; μ] ≤
      ∑ i ∈ s, w ⬝ᵥ (a • 𝐇[B, C, (i + 1 : ℕ)]).mulVec w := by
  have e : (fun ω => ∑ i ∈ s, ∑ k, w k * ℓ[(i + 1 : ℕ), k] ω) = fun ω =>
      ∑ i ∈ s, ∑ k, w k - ∑ i ∈ s, ∑ k, w k * (1 - m (i + 1) k ω) ^ 2 := by
    ext ω
    simp only [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hmeas : AEStronglyMeasurable
      (fun ω => ∑ i ∈ s, ∑ k, w k * (1 - m (i + 1) k ω) ^ 2) μ :=
    (Finset.measurable_fun_sum _ fun (i : Fin n) _ => Finset.measurable_fun_sum _ fun k _ =>
      ((measurable_const.sub (hm (i + 1) i.isLt k)).pow_const 2).const_mul _).aestronglyMeasurable
  rw [e, variance_const_sub hmeas]
  refine (hvar w s).trans_eq ?_
  simp only [Finset.mul_sum, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by ring

/-- The error matrix is positive semidefinite and has a small diagonal. -/
private theorem posSemidef_error_and_diag_le [Finite κ] (hn : n = K * q) (hq : 0 < q)
    (hm : ∀ j ≤ n, ∀ k, Measurable (m j k)) (hm1 : ∀ j ≤ n, ∀ k ω, |m j k ω| ≤ 1)
    (hinc : ∀ i j, i ≤ j → j ≤ n → ∀ k, ∫ ω, (m j k ω - m i k ω) ^ 2 ∂μ =
      ∫ ω, m j k ω ^ 2 ∂μ - ∫ ω, m i k ω ^ 2 ∂μ)
    (hCi : ∀ j ≤ n, ∀ k l, MemLp (fun ω => C j ω k l) 2 μ)
    (hC : ∀ j ≤ n, ∀ ω, (C j ω).PosSemidef) (hC1 : ∀ j ≤ n, ∀ ω k, C j ω k k ≤ 1)
    {g : Fin n → Fin K} (hg : ∀ i b, g i = b ↔ i.val / q = b) (k₀ : Fin K) :
    (∑ i with g i = k₀, (𝐇[C, C, (i + 1 : ℕ)] + 𝐆[(i + 1 : ℕ)]) +
      (2 * q : ℝ)⁻¹ • ∑ b ∈ Finset.univ.erase k₀, ∑ i with g i = b, ∑ j with g j = b,
        𝐃[(i + 1 : ℕ), (j + 1 : ℕ)]).PosSemidef ∧
    ∀ k, (∑ i with g i = k₀, (𝐇[C, C, (i + 1 : ℕ)] + 𝐆[(i + 1 : ℕ)]) +
      (2 * q : ℝ)⁻¹ • ∑ b ∈ Finset.univ.erase k₀, ∑ i with g i = b, ∑ j with g j = b,
        𝐃[(i + 1 : ℕ), (j + 1 : ℕ)]) k k ≤ 13 * q := by
  have hX (i : Fin n) (l : κ) : MemLp ℓ[(i + 1 : ℕ), l] 2 μ := memLp_gain hm hm1 i.isLt l
  have hCC (i : Fin n) : (𝐇[C, C, (i + 1 : ℕ)]).PosSemidef :=
    TauCeti.posSemidef_integral (M := fun ω => C (i + 1) ω ⊙ C (i + 1) ω)
      (ae_of_all _ fun ω => (hC _ i.isLt ω).hadamard (hC _ i.isLt ω)) fun k l =>
        (hCi _ i.isLt k l).integrable_mul (hCi _ i.isLt k l)
  refine ⟨(Matrix.posSemidef_sum _ fun i _ => (hCC i).add (posSemidef_covariance (hX i))).add
    ((Matrix.posSemidef_sum _ fun b _ => Matrix.posSemidef_sum _ fun i _ =>
      Matrix.posSemidef_sum _ fun j _ => posSemidef_covariance fun l =>
        (hX i l).sub (hX j l)).smul (by positivity)), fun k => ?_⟩
  have h1 (i : Fin n) : (𝐇[C, C, (i + 1 : ℕ)] + 𝐆[(i + 1 : ℕ)]) k k ≤ 5 := by
    have h2 : ∫ ω, C (i + 1) ω k k * C (i + 1) ω k k ∂μ ≤ 1 := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun ω => mul_self_nonneg _) (integrable_const 1)
        (ae_of_all _ fun ω => ?_)).trans_eq (by simp)
      have h3 := (hC _ i.isLt ω).diag_nonneg (i := k)
      exact (mul_le_mul (hC1 _ i.isLt ω k) (hC1 _ i.isLt ω k) h3 zero_le_one).trans_eq (one_mul 1)
    have h3 := variance_gain_le (μ := μ) hm hm1 i.isLt k
    rw [← covariance_self (hX i k).aestronglyMeasurable.aemeasurable] at h3
    simp only [Matrix.add_apply, Matrix.of_apply]
    linarith
  have h2 : ∑ i with g i = k₀, (𝐇[C, C, (i + 1 : ℕ)] + 𝐆[(i + 1 : ℕ)]) k k ≤ 5 * q := by
    refine (Finset.sum_le_card_nsmul _ _ 5 fun i _ => h1 i).trans_eq ?_
    simp only [hg, Fin.card_filter_val_div_eq hn hq k₀.isLt, nsmul_eq_mul, mul_comm]
  have h3 := sum_variance_gain_sub_le hm hm1 hinc hn hq k
  have h4 : ∑ b ∈ Finset.univ.erase k₀, ∑ i with g i = b, ∑ j with g j = b,
      (𝐃[(i + 1 : ℕ), (j + 1 : ℕ)]) k k ≤ ∑ b : Fin K, ∑ i : Fin n with i.val / q = b,
        ∑ j : Fin n with j.val / q = b,
          Var[fun ω => ℓ[(i + 1 : ℕ), k] ω - ℓ[(j + 1 : ℕ), k] ω; μ] := by
    have hv (i j : Fin n) : (𝐃[(i + 1 : ℕ), (j + 1 : ℕ)]) k k =
        Var[fun ω => ℓ[(i + 1 : ℕ), k] ω - ℓ[(j + 1 : ℕ), k] ω; μ] :=
      covariance_self ((hX i k).sub (hX j k)).aestronglyMeasurable.aemeasurable
    simp only [hg, hv]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun b _ _ =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => variance_nonneg _ _
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ (2 * q : ℝ)⁻¹)
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h2 h5 ⊢
  linarith

omit [IsProbabilityMeasure μ] in
/-- Above the lowest block of levels, the matrices `𝔼 C ⊙ C` and `𝔼 B ⊙ C` are bounded by
`𝔼 B ⊙ B`. -/
private theorem posSemidef_high_level (hn : n = K * q) (hq : 0 < q) (hK : 0 < K)
    (hBi : ∀ j ≤ n, ∀ k l, MemLp (fun ω => B j ω k l) 2 μ)
    (hCi : ∀ j ≤ n, ∀ k l, MemLp (fun ω => C j ω k l) 2 μ)
    (hC : ∀ j ≤ n, ∀ ω, (C j ω).PosSemidef)
    (hCB : ∀ j ≤ n, ∀ ω, (B j ω - (j / n : ℝ) • C j ω).PosSemidef) {i : Fin n}
    (hi : i.val / q ≠ 0) : ((5 * K ^ 2 : ℝ) • 𝐇[B, B, (i + 1 : ℕ)] -
      𝐇[C, C, (i + 1 : ℕ)] - (q : ℝ)⁻¹ • (4 * n : ℝ) • 𝐇[B, C, (i + 1 : ℕ)]).PosSemidef := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn' : (n : ℝ) = K * q := by exact_mod_cast hn
  have h1 : (K : ℝ)⁻¹ ≤ ((i + 1 : ℕ) : ℝ) / n := by
    have h2 : q ≤ i.val + 1 := by
      by_contra! h
      exact hi (Nat.div_eq_of_lt (by omega))
    rw [hn', inv_eq_one_div, div_le_div_iff₀ hK' (by positivity), one_mul]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast h2) hK'.le).trans_eq (mul_comm _ _)
  obtain ⟨h2, h3⟩ := posSemidef_mean_hadamard (hBi _ i.isLt) (hCi _ i.isLt) (hC _ i.isLt)
    (hCB _ i.isLt) (inv_pos.2 hK') h1
  rw [inv_inv] at h2 h3
  convert h2.add (h3.smul (by positivity : (0 : ℝ) ≤ 4 * K)) using 1
  have h4 : (q : ℝ)⁻¹ * (4 * n) = 4 * K := by rw [hn']; field_simp
  rw [smul_smul, h4]
  module

/-- **A matrix inequality for the fluctuations of overlaps, from its probabilistic inputs.** Let
`0 = ζ 0 < … < ζ n = 1` be the levels `ζ j = j / n`, where `n = K * q`. At each level let `m j k` be
random variables with values in `[-1, 1]`, and let `B j` and `C j` be random matrices with
`0 ≤ ζ j C j ≤ B j` and diagonal entries of `C j` of at most `1`. Assume the following.
* `hW`: the matrix `W j` is `𝔼 C j ⊙ C j`, plus the covariance matrix of the realized gains
  `2 m j k - (m j k) ^ 2`, minus twice the mean of `m j k * m j l * C j k l`.
* `hvar`: the variance of a weighted sum of `(1 - m j k) ^ 2` over a set of levels is controlled by
  the matrices `𝔼 B j ⊙ C j`.
* `hinc`: the increments of `m j k` in the level `j` are orthogonal.
* `hBB`: the sum of the matrices `𝔼 B j ⊙ B j` is at most `r` times the identity plus `R`, where `R`
  has a diagonal of at most `2`.

Then the sum of the matrices `W j` over the levels `1, …, n` is at most `5 K² r` times the identity
plus a positive semidefinite matrix whose diagonal entries are at most `13 q + 10 K²`. -/
theorem exists_posSemidef_sum_overlap_covariance_le [Fintype κ] [DecidableEq κ]
    (hn : n = K * q) (hq : 0 < q) (hK : 0 < K) (hm : ∀ j ≤ n, ∀ k, Measurable (m j k))
    (hm1 : ∀ j ≤ n, ∀ k ω, |m j k ω| ≤ 1)
    (hBi : ∀ j ≤ n, ∀ k l, MemLp (fun ω => B j ω k l) 2 μ)
    (hCi : ∀ j ≤ n, ∀ k l, MemLp (fun ω => C j ω k l) 2 μ)
    (hC : ∀ j ≤ n, ∀ ω, (C j ω).PosSemidef) (hC1 : ∀ j ≤ n, ∀ ω k, C j ω k k ≤ 1)
    (hCB : ∀ j ≤ n, ∀ ω, (B j ω - (j / n : ℝ) • C j ω).PosSemidef)
    {W : ℕ → Matrix κ κ ℝ}
    (hW : ∀ j ≤ n, ∀ k l, W j k l = ∫ ω, C j ω k l * C j ω k l ∂μ + cov[ℓ[j, k], ℓ[j, l]; μ] -
      2 * ∫ ω, m j k ω * m j l ω * C j ω k l ∂μ)
    (hvar : ∀ (w : κ → ℝ) (s : Finset (Fin n)),
      Var[fun ω => ∑ i ∈ s, ∑ k, w k * (1 - m (i + 1) k ω) ^ 2; μ] ≤
        4 * n * ∑ i ∈ s, ∑ k, ∑ l, w k * w l * ∫ ω, B (i + 1) ω k l * C (i + 1) ω k l ∂μ)
    (hinc : ∀ i j, i ≤ j → j ≤ n → ∀ k, ∫ ω, (m j k ω - m i k ω) ^ 2 ∂μ =
      ∫ ω, m j k ω ^ 2 ∂μ - ∫ ω, m i k ω ^ 2 ∂μ)
    {r : ℝ} {R : Matrix κ κ ℝ} (hR : R.PosSemidef) (hR2 : ∀ k, R k k ≤ 2)
    (hBB : (r • (1 : Matrix κ κ ℝ) + R - ∑ j ∈ Finset.range (n + 1), 𝐇[B, B, j]).PosSemidef) :
    ∃ S : Matrix κ κ ℝ, S.PosSemidef ∧ (∀ k, S k k ≤ 13 * q + 10 * K ^ 2) ∧
      ((5 * K ^ 2 * r) • (1 : Matrix κ κ ℝ) + S - ∑ i : Fin n, W (i + 1)).PosSemidef := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn' : (n : ℝ) = K * q := by exact_mod_cast hn
  let g (i : Fin n) : Fin K := ⟨i.val / q, Nat.div_lt_of_lt_mul (by
    rw [mul_comm, ← hn]; exact i.isLt)⟩
  have hg (i : Fin n) (b : Fin K) : g i = b ↔ i.val / q = b := Fin.ext_iff
  let k₀ : Fin K := ⟨0, hK⟩
  have hB2 (j : ℕ) (hj : j ≤ n) (ω : Ω) : (B j ω).PosSemidef := by
    simpa using (hCB j hj ω).add ((hC j hj ω).smul (by positivity : (0 : ℝ) ≤ j / n))
  have hH {A A' : ℕ → Ω → Matrix κ κ ℝ} (j : ℕ) (hA : ∀ k l, MemLp (fun ω => A j ω k l) 2 μ)
      (hA' : ∀ k l, MemLp (fun ω => A' j ω k l) 2 μ) (h : ∀ ω, (A j ω).PosSemidef)
      (h' : ∀ ω, (A' j ω).PosSemidef) : (𝐇[A, A', j]).PosSemidef :=
    TauCeti.posSemidef_integral (M := fun ω => A j ω ⊙ A' j ω)
      (ae_of_all _ fun ω => (h ω).hadamard (h' ω)) fun k l => (hA k l).integrable_mul (hA' k l)
  have hX (i : Fin n) (l : κ) : MemLp ℓ[(i + 1 : ℕ), l] 2 μ := memLp_gain hm hm1 i.isLt l
  have hblock := posSemidef_sum_covariance_of_blocks (μ := μ)
    (X := fun (i : Fin n) l => ℓ[(i + 1 : ℕ), l]) hX g k₀ hq.ne'
    (fun k _ => by simpa only [hg] using Fin.card_filter_val_div_eq hn hq k.isLt)
    (M := fun i => (4 * n : ℝ) • 𝐇[B, C, (i + 1 : ℕ)])
    (fun i => ((hH _ (hBi _ i.isLt) (hCi _ i.isLt) (hB2 _ i.isLt) (hC _ i.isLt)).smul
      (by positivity)).isHermitian)
    (fun k _ w => variance_sum_gain_le hvar hm _ w)
  obtain ⟨he, hd⟩ := posSemidef_error_and_diag_le (μ := μ) hn hq hm hm1 hinc hCi hC hC1 hg k₀
  refine ⟨_ + (5 * K ^ 2 : ℝ) • R, he.add (hR.smul (by positivity)), fun k => ?_, ?_⟩
  · refine (add_le_add (hd k) (mul_le_mul_of_nonneg_left (hR2 k)
      (by positivity : (0 : ℝ) ≤ 5 * K ^ 2))).trans_eq (by ring)
  have hBj (j : ℕ) (hj : j ≤ n) : ((5 * K ^ 2 : ℝ) • 𝐇[B, B, j]).PosSemidef :=
    (hH j (hBi j hj) (hBi j hj) (hB2 j hj) (hB2 j hj)).smul (by positivity)
  have h1 := Matrix.posSemidef_sum (Finset.univ.erase k₀) fun b hb =>
    Matrix.posSemidef_sum (Finset.univ.filter fun i => g i = b) fun i hi =>
      posSemidef_high_level hn hq hK hBi hCi hC hCB fun h => Finset.ne_of_mem_erase hb
        ((Finset.mem_filter_univ i |>.1 hi).symm.trans ((hg i k₀).2 h))
  have h2 := Matrix.posSemidef_sum (Finset.univ.filter fun i => g i = k₀) fun i _ =>
    hBj (i + 1) i.isLt
  have h3 := Matrix.posSemidef_sum Finset.univ fun (i : Fin n) _ =>
    posSemidef_reduction (hm _ i.isLt) (hm1 _ i.isLt) (hCi _ i.isLt) (hC _ i.isLt) (hW _ i.isLt)
  have h4 : ∑ j ∈ Finset.range (n + 1), 𝐇[B, B, j] =
      ∑ i : Fin n, 𝐇[B, B, (i + 1 : ℕ)] + 𝐇[B, B, 0] := by
    rw [Finset.sum_range_succ', Fin.sum_univ_eq_sum_range fun j => 𝐇[B, B, (j + 1 : ℕ)]]
  convert ((((hBB.smul (by positivity : (0 : ℝ) ≤ 5 * K ^ 2)).add (hBj 0 n.zero_le)).add h2).add
    h1).add (hblock.add h3) using 1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, h4,
    Fintype.sum_eq_sum_fiber_add_sum_erase g k₀ fun i : Fin n => 𝐇[B, B, (i + 1 : ℕ)],
    Fintype.sum_eq_sum_fiber_add_sum_erase g k₀ fun i : Fin n => 𝐇[C, C, (i + 1 : ℕ)]]
  module

end ProbabilityTheory
