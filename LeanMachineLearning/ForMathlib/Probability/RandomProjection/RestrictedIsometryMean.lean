/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Matrix.RestrictedIsometry
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.EuclideanDotProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.SquareOfVarianceEq
import LeanMachineLearning.ForMathlib.Probability.RandomProjection.SubGaussianRows
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGammaMaximum
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.InnerProductSpace.CoveringNumber
import TauCeti.Analysis.Matrix.RestrictedIsometry.Net
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The mean of the restricted isometry constant

The restricted isometry constant `δ_s(B)` of a matrix `B` is the largest deviation of `‖B x‖ ^ 2`
from `1` over the unit vectors `x` with at most `s` nonzero coordinates. This file bounds its mean
for a random matrix. `|ι|` is the number of columns.

* If `‖B x‖ ^ 2 - 1` is sub-gamma on both sides with parameters `(v, b)` for each sparse unit vector
  `x`, then the maximal inequality on a net of mesh `η` gives
  `𝔼 δ_s(B) ≤ (1 - 2 η)⁻¹ (√(2 v L) + b L)` with `L = log (2 (e |ι| / s) ^ s (1 + 2 / η) ^ s)`.
* Let `A` have `d` independent rows whose linear forms `⟨row, x⟩`, `‖x‖ = 1`, are sub-Gaussian with
  parameter `1` and second moment `1`. Then `‖A x‖ ^ 2 / d - 1` is sub-gamma with parameters
  `(2 / d, 2 / d)`, and the first bound applies to `A / √d`.
* If moreover `d ε ^ 2 = 2 k log (2 e |ι| / (k ε))`, then `𝔼 δ_{2k}(A / √d) ≤ 7 ε`.

High-probability bounds are in `TauCeti.Statistics.HighDimensional.SparseRecovery`.

## Main results

* `Matrix.continuous_restrictedIsometryConstant`
* `ProbabilityTheory.integral_restrictedIsometryConstant_le`
* `ProbabilityTheory.integral_restrictedIsometryConstant_le_of_isotropic_rows`
* `ProbabilityTheory.integral_restrictedIsometryConstant_two_mul_le`

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Lemma 13.13.
-/

open MeasureTheory ProbabilityTheory Real Matrix Finset
open scoped NNReal

public section

namespace ProbabilityTheory

variable {Ω m ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype m] [Fintype ι]
  [DecidableEq ι]

omit [Fintype m] [DecidableEq ι] in
private lemma one_le_card_bound {s : ℕ} (hs : s ≤ Fintype.card ι) (η : ℝ≥0) :
    1 ≤ (exp 1 / s * Fintype.card ι) ^ s * (1 + 2 / (η : ℝ)) ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp
  have h1 : 1 ≤ exp 1 / s * Fintype.card ι := by
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    calc (s : ℝ) ≤ Fintype.card ι := by exact_mod_cast hs
      _ ≤ _ := le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_exp zero_le_one)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1)
    (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

/-- For each mesh `η < 1 / 2` there is a finite set `U` of `s`-sparse unit vectors such that a bound
`t` for `|‖A x‖ ^ 2 - 1|` on `U` gives the bound `(1 - 2 η)⁻¹ t` for the restricted isometry
constant. The size of `U` is at most `(e |ι| / s) ^ s (1 + 2 / η) ^ s`. -/
private lemma exists_finset_forall_restrictedIsometryConstant_le {s : ℕ}
    (hs : s ≤ Fintype.card ι) {η : ℝ≥0} (hη0 : η ≠ 0) (hη : η < 1 / 2) :
    ∃ U : Finset (EuclideanSpace ℝ ι), (∀ x ∈ U, ‖x‖ = 1 ∧ hammingNorm (WithLp.ofLp x) ≤ s) ∧
      (#U : ℝ) ≤ (exp 1 / s * Fintype.card ι) ^ s * (1 + 2 / (η : ℝ)) ^ s ∧
      ∀ (A : Matrix m ι ℝ) (t : ℝ), 0 ≤ t → (∀ x ∈ U, |‖toEuclideanLin A x‖ ^ 2 - 1| ≤ t) →
        A.restrictedIsometryConstant s ≤ (1 - 2 * (η : ℝ))⁻¹ * t := by
  classical
  choose N hN hcover hcard using fun S : Finset ι ↦
    TauCeti.exists_finset_isCover_coordinateSphere (𝕜 := ℝ) S hη0
  simp only [Module.finrank_self, one_mul] at hcard
  have hchoose : ((Fintype.card ι).choose s : ℝ) ≤ (exp 1 / s * Fintype.card ι) ^ s :=
    (single_le_sum (f := fun i ↦ ((Fintype.card ι).choose i : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
      (self_mem_range_succ s)).trans (Real.sum_choose_le_exp_pow hs)
  refine ⟨(powersetCard s univ).biUnion N, fun x hx ↦ ?_, ?_, fun A t ht h ↦ ?_⟩
  · obtain ⟨S, hS, hxS⟩ := mem_biUnion.1 hx
    refine ⟨(hN S hxS).1, ?_⟩
    rw [← mem_powersetCard_univ.1 hS, hammingNorm]
    refine card_le_card fun i hi ↦ ?_
    by_contra hiS
    exact (mem_filter.1 hi).2 ((hN S hxS).2 i hiS)
  · calc (#((powersetCard s univ).biUnion N) : ℝ) ≤ ∑ S ∈ powersetCard s univ, (#(N S) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ S ∈ powersetCard s (univ : Finset ι), (1 + 2 / (η : ℝ)) ^ s :=
          sum_le_sum fun S hS ↦ (hcard S).trans_eq (by rw [mem_powersetCard_univ.1 hS])
      _ ≤ _ := by
          rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hchoose (by positivity)
  · refine (restrictedIsometryConstant_le_iff_of_le_card hs).2 fun S hS ↦ ?_
    refine A.restrictedGramDeviation_le_of_isCover S hη
      (fun x hx ↦ ⟨(hN S hx).1.le, (hN S hx).2⟩) (hcover S) ht fun x hx ↦ ?_
    have := h x (mem_biUnion.2 ⟨S, mem_powersetCard_univ.2 hS, hx⟩)
    simpa [(hN S hx).1] using this

open scoped Matrix.Norms.L2Operator in
/-- **The restricted isometry constant is a continuous function of the matrix.** -/
theorem _root_.Matrix.continuous_restrictedIsometryConstant (s : ℕ) :
    Continuous fun A : Matrix m ι ℝ ↦ A.restrictedIsometryConstant s := by
  simp only [restrictedIsometryConstant_def]
  refine NNReal.continuous_coe.comp (Continuous.finset_sup_apply fun S _ ↦ ?_)
  simp only [restrictedGramDeviation_def]
  exact continuous_nnNorm.comp (by fun_prop)

/-- **The mean of the restricted isometry constant.** Let `B` be a random matrix such that
`‖B x‖ ^ 2 - 1` and `1 - ‖B x‖ ^ 2` are sub-gamma with the variance factor `v` and the scale `b` for
each `s`-sparse unit vector `x`. Then `δ_s(B)` is integrable, and for each `0 < η < 1 / 2`,
`𝔼 δ_s(B) ≤ (1 - 2 η)⁻¹ (√(2 v L) + b L)` with `L = log (2 (e |ι| / s) ^ s (1 + 2 / η) ^ s)`. The
entries and the rows of `B` may be dependent. -/
theorem integral_restrictedIsometryConstant_le [IsProbabilityMeasure μ] {B : Ω → Matrix m ι ℝ}
    (hB : ∀ i j, AEMeasurable (fun ω ↦ B ω i j) μ) {s : ℕ} (hs : s ≤ Fintype.card ι)
    {v b η : ℝ≥0} (hη0 : η ≠ 0) (hη : η < 1 / 2)
    (h : ∀ x : EuclideanSpace ℝ ι, ‖x‖ = 1 → hammingNorm (WithLp.ofLp x) ≤ s →
      TauCeti.HasSubgammaMGF (fun ω ↦ ‖toEuclideanLin (B ω) x‖ ^ 2 - 1) v b μ ∧
      TauCeti.HasSubgammaMGF (fun ω ↦ 1 - ‖toEuclideanLin (B ω) x‖ ^ 2) v b μ) :
    Integrable (fun ω ↦ (B ω).restrictedIsometryConstant s) μ ∧
      ∫ ω, (B ω).restrictedIsometryConstant s ∂μ ≤ (1 - 2 * (η : ℝ))⁻¹ *
      (√(2 * v * log (2 * ((exp 1 / s * Fintype.card ι) ^ s * (1 + 2 / (η : ℝ)) ^ s))) +
        b * log (2 * ((exp 1 / s * Fintype.card ι) ^ s * (1 + 2 / (η : ℝ)) ^ s))) := by
  obtain ⟨U, hU, hcard, hle⟩ :=
    exists_finset_forall_restrictedIsometryConstant_le (m := m) hs hη0 hη
  set K := (exp 1 / s * Fintype.card ι) ^ s * (1 + 2 / (η : ℝ)) ^ s
  have hη2 : 0 < (1 - 2 * (η : ℝ))⁻¹ := by
    have : (η : ℝ) < 1 / 2 := by exact_mod_cast hη
    exact inv_pos.2 (by linarith only [this])
  rcases U.eq_empty_or_nonempty with rfl | hne
  · have h0 (ω : Ω) : (B ω).restrictedIsometryConstant s = 0 :=
      le_antisymm (by simpa using hle (B ω) 0 le_rfl (by simp))
        (restrictedIsometryConstant_nonneg _ _)
    have hK : 0 ≤ log (2 * K) :=
      log_nonneg (by linarith only [one_le_card_bound hs η])
    simp only [h0, integral_zero]
    exact ⟨integrable_zero _ _ _, by positivity⟩
  let Z (x : EuclideanSpace ℝ ι) (ω : Ω) : ℝ := ‖toEuclideanLin (B ω) x‖ ^ 2 - 1
  have hZ (x) (hx : x ∈ U) : TauCeti.HasSubgammaMGF (Z x) v b μ :=
    (h x (hU x hx).1 (hU x hx).2).1
  have hZ' (x) (hx : x ∈ U) : TauCeti.HasSubgammaMGF (fun ω ↦ -Z x ω) v b μ := by
    simpa only [Z, neg_sub] using (h x (hU x hx).1 (hU x hx).2).2
  have hsup (ω : Ω) : ∀ x ∈ U, |Z x ω| ≤ U.sup' hne fun x ↦ |Z x ω| :=
    fun x hx ↦ le_sup' (fun x ↦ |Z x ω|) hx
  have hint : Integrable (fun ω ↦ U.sup' hne fun x ↦ |Z x ω|) μ :=
    integrable_finset_sup' hne fun x hx ↦ ((hZ x hx).integrable (hZ' x hx)).abs
  have hlog : log (2 * #U) ≤ log (2 * K) :=
    log_le_log (mul_pos two_pos (Nat.cast_pos.2 hne.card_pos))
      (mul_le_mul_of_nonneg_left hcard zero_le_two)
  have hbound (ω : Ω) : (B ω).restrictedIsometryConstant s ≤
      (1 - 2 * (η : ℝ))⁻¹ * U.sup' hne fun x ↦ |Z x ω| :=
    hle (B ω) _ ((abs_nonneg _).trans (hsup ω _ hne.choose_spec)) (hsup ω)
  have hmeas : AEStronglyMeasurable (fun ω ↦ (B ω).restrictedIsometryConstant s) μ :=
    (continuous_restrictedIsometryConstant s).comp_aestronglyMeasurable
      (f := B) (aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 (hB i)).aestronglyMeasurable
  refine ⟨(hint.const_mul (1 - 2 * (η : ℝ))⁻¹).mono' hmeas (.of_forall fun ω ↦ ?_), ?_⟩
  · rw [Real.norm_of_nonneg (restrictedIsometryConstant_nonneg _ _)]
    exact hbound ω
  calc ∫ ω, (B ω).restrictedIsometryConstant s ∂μ ≤
        ∫ ω, (1 - 2 * (η : ℝ))⁻¹ * U.sup' hne (fun x ↦ |Z x ω|) ∂μ :=
        integral_mono_of_nonneg (.of_forall fun ω ↦ restrictedIsometryConstant_nonneg _ _)
          (hint.const_mul _) (.of_forall hbound)
    _ ≤ _ := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left
          ((TauCeti.HasSubgammaMGF.integral_sup'_abs_le hne hZ hZ').trans ?_) hη2.le
        gcongr

/-- The function `x ↦ x log (C / x)` is nondecreasing on `(0, C / e]`. -/
private lemma mul_log_div_le_mul_log_div {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : exp 1 * b ≤ C) : a * log (C / a) ≤ b * log (C / b) := by
  have hb0 := ha.trans_le hab
  have hC : 0 < C := (by positivity : 0 < exp 1 * b).trans_le hb
  have h1 : 1 ≤ log (C / b) := by
    rw [le_log_iff_exp_le (by positivity), le_div_iff₀ hb0]
    exact hb
  have h2 := log_le_sub_one_of_pos (div_pos hb0 ha)
  have h3 : log (C / a) = log (C / b) + log (b / a) := by
    rw [← log_mul (by positivity) (by positivity)]
    congr 1
    field
  have h4 : a * log (b / a) ≤ b - a := by
    refine (mul_le_mul_of_nonneg_left h2 ha.le).trans_eq ?_
    field
  rw [h3]
  linarith only [h4, mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hab)]

/-- For a matrix `A` with `d` independent rows whose linear forms in the direction `x` are
sub-Gaussian with parameter `1` and second moment `1`, `‖A x‖ ^ 2 / d - 1` is sub-gamma on both
sides with parameters `(2 / d, 2 / d)`. -/
private lemma hasSubgammaMGF_norm_sq_sub_one [Nonempty m] [IsProbabilityMeasure μ]
    {A : Ω → Matrix m ι ℝ} {x : EuclideanSpace ℝ ι}
    (hrow : iIndepFun (fun i ω ↦ (WithLp.toLp 2 (A ω i) : EuclideanSpace ℝ ι)) μ)
    (hsub : ∀ i, HasSubgaussianMGF
      (fun ω ↦ inner ℝ (WithLp.toLp 2 (A ω i) : EuclideanSpace ℝ ι) x) 1 μ)
    (hsq : ∀ i, ∫ ω, inner ℝ (WithLp.toLp 2 (A ω i) : EuclideanSpace ℝ ι) x ^ 2 ∂μ = 1) :
    TauCeti.HasSubgammaMGF (fun ω ↦ ‖toEuclideanLin ((√(Fintype.card m : ℝ))⁻¹ • A ω) x‖ ^ 2 - 1)
      (2 / Fintype.card m) (2 / Fintype.card m) μ ∧
    TauCeti.HasSubgammaMGF (fun ω ↦ 1 - ‖toEuclideanLin ((√(Fintype.card m : ℝ))⁻¹ • A ω) x‖ ^ 2)
      (2 / Fintype.card m) (2 / Fintype.card m) μ := by
  set d := Fintype.card m
  have hd : (d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let Y (i : m) (ω : Ω) : ℝ := inner ℝ (WithLp.toLp 2 (A ω i) : EuclideanSpace ℝ ι) x
  have hYind : iIndepFun Y μ :=
    hrow.comp (fun _ y ↦ inner ℝ y x) fun _ ↦ (continuous_id.inner continuous_const).measurable
  have hnorm (ω : Ω) :
      ‖toEuclideanLin ((√(d : ℝ))⁻¹ • A ω) x‖ ^ 2 = (d : ℝ)⁻¹ * ∑ i, Y i ω ^ 2 := by
    have h : ‖(√(d : ℝ))⁻¹‖ ^ 2 = (d : ℝ)⁻¹ := by
      rw [Real.norm_eq_abs, sq_abs, inv_pow, sq_sqrt (Nat.cast_nonneg _)]
    rw [map_smul, LinearMap.smul_apply, norm_smul, mul_pow]
    rw [h, EuclideanSpace.real_norm_sq_eq]
    simp only [Y, EuclideanSpace.real_inner_eq_dotProduct, ofLp_toLpLin, mulVec]
  have hv : ((d : ℝ≥0)⁻¹) ^ 2 * ∑ _i : m, (2 : ℝ≥0) = 2 / d := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    field
  have hb : (d : ℝ≥0)⁻¹ * 2 = 2 / d := by ring
  have hsum (f : ℝ → ℝ) (hf : Measurable f)
      (h : ∀ i, TauCeti.HasSubgammaMGF (fun ω ↦ f (Y i ω)) 2 2 μ) :
      TauCeti.HasSubgammaMGF (fun ω ↦ (d : ℝ)⁻¹ * ∑ i, f (Y i ω)) (2 / d) (2 / d) μ := by
    have h1 := (TauCeti.HasSubgammaMGF.sum_of_iIndepFun (s := univ) (v := fun _ ↦ 2)
      (c := fun _ ↦ 2) (hYind.comp (fun _ ↦ f) fun _ ↦ hf) (fun i _ ↦ h i)
      fun _ _ ↦ le_rfl).const_mul (d : ℝ≥0)⁻¹
    rw [hv, hb] at h1
    simpa using h1
  refine ⟨(hsum (fun y ↦ y ^ 2 - 1) (by fun_prop) fun i ↦ ?_).congr (.of_forall fun ω ↦ ?_),
    (hsum (fun y ↦ 1 - y ^ 2) (by fun_prop) fun i ↦ ?_).congr (.of_forall fun ω ↦ ?_)⟩
  · simpa using (hsub i).hasSubgammaMGF_sq_sub
  · simp only [hnorm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_sub]
    rw [inv_mul_cancel₀ hd']
  · simpa using (hsub i).hasSubgammaMGF_sub_sq_of_integral_sq_eq (by simpa using hsq i)
  · simp only [hnorm, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_sub]
    rw [inv_mul_cancel₀ hd']

/-- **The mean of the restricted isometry constant of a matrix with isotropic sub-Gaussian rows.**
Let `A` have `d` independent rows whose linear forms `⟨row, x⟩`, `‖x‖ = 1`, are sub-Gaussian with
parameter `1` and second moment `1`. Then `δ_s(A / √d)` is integrable and
`𝔼 δ_s(A / √d) ≤ 4 √(L / d) + 4 L / d` with `L = log (2 (9 e |ι| / s) ^ s)`. The entries of a row
may be dependent; for independent entries see
`ProbabilityTheory.isotropic_rows_of_iIndepFun_entries`. -/
theorem integral_restrictedIsometryConstant_le_of_isotropic_rows [Nonempty m]
    {A : Ω → Matrix m ι ℝ}
    (hrow : iIndepFun (fun i ω ↦ (WithLp.toLp 2 (A ω i) : EuclideanSpace ℝ ι)) μ)
    (hsub : ∀ i (x : EuclideanSpace ℝ ι), ‖x‖ = 1 → HasSubgaussianMGF
      (fun ω ↦ inner ℝ (WithLp.toLp 2 (A ω i) : EuclideanSpace ℝ ι) x) 1 μ)
    (hsq : ∀ i (x : EuclideanSpace ℝ ι), ‖x‖ = 1 →
      ∫ ω, inner ℝ (WithLp.toLp 2 (A ω i) : EuclideanSpace ℝ ι) x ^ 2 ∂μ = 1)
    {s : ℕ} (hs : s ≤ Fintype.card ι) :
    Integrable
        (fun ω ↦ ((√(Fintype.card m : ℝ))⁻¹ • A ω).restrictedIsometryConstant s) μ ∧
      ∫ ω, ((√(Fintype.card m : ℝ))⁻¹ • A ω).restrictedIsometryConstant s ∂μ ≤
        4 * √(log (2 * ((exp 1 / s * Fintype.card ι) ^ s * 9 ^ s)) / Fintype.card m) +
          4 * (log (2 * ((exp 1 / s * Fintype.card ι) ^ s * 9 ^ s)) / Fintype.card m) := by
  have := hrow.isProbabilityMeasure
  have hA (i j) : AEMeasurable (fun ω ↦ A ω i j) μ := by
    simpa [EuclideanSpace.real_inner_eq_dotProduct] using
      (hsub i (EuclideanSpace.single j 1) (by simp)).aemeasurable
  set d := Fintype.card m
  have hd : (d : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key := integral_restrictedIsometryConstant_le (μ := μ)
    (B := fun ω ↦ (√(d : ℝ))⁻¹ • A ω) (fun i j ↦ (hA i j).const_mul _) hs (v := 2 / d) (b := 2 / d)
    (η := 1 / 4) (by norm_num) (by rw [← NNReal.coe_lt_coe]; norm_num) fun x hx _ ↦
      hasSubgammaMGF_norm_sq_sub_one hrow (hsub · x hx) (hsq · x hx)
  refine ⟨key.1, key.2.trans_eq ?_⟩
  have h9 : 1 + 2 / ((1 / 4 : ℝ≥0) : ℝ) = 9 := by
    push_cast
    norm_num
  rw [h9]
  set L := log (2 * ((exp 1 / s * Fintype.card ι) ^ s * 9 ^ s))
  push_cast
  have h4 : 2 * (2 / (d : ℝ)) * L = 2 ^ 2 * (L / d) := by ring
  rw [h4, sqrt_mul (by positivity), sqrt_sq zero_le_two]
  ring

/-- The logarithm of the number of net points for the sparsity `min (2 k) N`. -/
private lemma log_card_bound_le {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    log (2 * ((exp 1 / (min (2 * k) N : ℕ) * N) ^ min (2 * k) N * 9 ^ min (2 * k) N)) ≤
      5 / 4 * (2 * k * log (4 * exp 1 * N / k)) := by
  set s := min (2 * k) N
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
  have hN0 : (0 : ℝ) < N := hk0.trans_le hkN'
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 (lt_min (by lia) (by lia))
  have hs2 : (s : ℝ) ≤ 2 * k := by exact_mod_cast min_le_left (2 * k) N
  have h1 : log (2 * ((exp 1 / s * N) ^ s * 9 ^ s)) = log 2 + s * log (9 * exp 1 * N / s) := by
    rw [← mul_pow, log_mul two_ne_zero (by positivity), log_pow]
    congr 3
    ring
  have h2 := mul_log_div_le_mul_log_div hs0 hs2 (C := 9 * exp 1 * N) (by
    have : 0 ≤ exp 1 * N := by positivity
    linarith only [mul_le_mul_of_nonneg_left hkN' (exp_pos 1).le, this])
  have h3 : log (9 * exp 1 * N / (2 * k)) = log (4 * exp 1 * N / k) + log (9 / 8) := by
    rw [← log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  have h4 : 1 + 2 * log 2 ≤ log (4 * exp 1 * N / k) := by
    have h : 1 + 2 * log 2 = log (4 * exp 1) := by
      rw [log_mul four_ne_zero (exp_pos 1).ne', log_exp, ← log_rpow two_pos]
      norm_num [add_comm]
    rw [h]
    refine log_le_log (by positivity) ?_
    rw [le_div_iff₀ hk0]
    exact mul_le_mul_of_nonneg_left hkN' (by positivity)
  have h5 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
  rw [h1]
  rw [h3] at h2
  have h6 := mul_le_mul_of_nonneg_left h4 hk0.le
  have h7 := mul_le_mul_of_nonneg_left h5 hk0.le
  have h8 := mul_le_mul_of_nonneg_right hk1 (log_nonneg one_le_two)
  have h9 := mul_le_mul_of_nonneg_left log_two_gt_d9.le hk0.le
  have h10 := mul_le_mul_of_nonneg_left log_two_lt_d9.le hk0.le
  linarith only [h2, h6, h7, h8, h9, h10, hk0]

/-- **The mean of the restricted isometry constant at the sample size of Lemma 13.13 of Boucheron,
Lugosi and Massart (2013).** Let `A` have `d` independent rows whose linear forms `⟨row, x⟩`,
`‖x‖ = 1`, are sub-Gaussian with parameter `1` and second moment `1`. If `1 ≤ k ≤ |ι|`,
`0 < ε ≤ 1 / 2` and `d ε ^ 2 = 2 k log (2 e |ι| / (k ε))`, then `𝔼 δ_{2k}(A / √d) ≤ 7 ε`. The book
has the constant `16`. -/
theorem integral_restrictedIsometryConstant_two_mul_le {A : Ω → Matrix m ι ℝ}
    (hrow : iIndepFun (fun i ω ↦ (WithLp.toLp 2 (A ω i) : EuclideanSpace ℝ ι)) μ)
    (hsub : ∀ i (x : EuclideanSpace ℝ ι), ‖x‖ = 1 → HasSubgaussianMGF
      (fun ω ↦ inner ℝ (WithLp.toLp 2 (A ω i) : EuclideanSpace ℝ ι) x) 1 μ)
    (hsq : ∀ i (x : EuclideanSpace ℝ ι), ‖x‖ = 1 →
      ∫ ω, inner ℝ (WithLp.toLp 2 (A ω i) : EuclideanSpace ℝ ι) x ^ 2 ∂μ = 1)
    {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hd : Fintype.card m * ε ^ 2 = 2 * k * log (2 * exp 1 * Fintype.card ι / (k * ε))) :
    Integrable
        (fun ω ↦ ((√(Fintype.card m : ℝ))⁻¹ • A ω).restrictedIsometryConstant (2 * k)) μ ∧
      ∫ ω, ((√(Fintype.card m : ℝ))⁻¹ • A ω).restrictedIsometryConstant (2 * k) ∂μ ≤
        7 * ε := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkN' : (k : ℝ) ≤ Fintype.card ι := by exact_mod_cast hkN
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn0 : 0 < n := hk0.trans_le hkN'
  have hL0 : log (4 * exp 1 * n / k) ≤ log (2 * exp 1 * n / (k * ε)) := by
    refine log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ exp 1 * n * k := by positivity
    linarith only [mul_le_mul_of_nonneg_left hε this]
  have hL1 : 1 ≤ log (4 * exp 1 * n / k) := by
    rw [le_log_iff_exp_le (by positivity), le_div_iff₀ hk0]
    have : 0 ≤ exp 1 * n := by positivity
    linarith only [mul_le_mul_of_nonneg_left hkN' (exp_pos 1).le, this]
  have hm0 : 0 < (Fintype.card m : ℝ) * ε ^ 2 := by
    rw [hd]
    exact mul_pos (by positivity) (one_pos.trans_le (hL1.trans hL0))
  have hm : (0 : ℝ) < Fintype.card m := pos_of_mul_pos_left hm0 (sq_nonneg _)
  have : Nonempty m := Fintype.card_pos_iff.1 (Nat.cast_pos.1 hm)
  set s := min (2 * k) (Fintype.card ι)
  have hsN : s ≤ Fintype.card ι := min_le_right _ _
  have heq (B : Matrix m ι ℝ) :
      B.restrictedIsometryConstant (2 * k) = B.restrictedIsometryConstant s :=
    le_antisymm
      (restrictedIsometryConstant_le_iff.2 fun T hT ↦
        restrictedIsometryConstant_le_iff.1 le_rfl T (le_min hT (card_le_univ T)))
      (restrictedIsometryConstant_le_iff.2 fun T hT ↦
        restrictedIsometryConstant_le_iff.1 le_rfl T (hT.trans (min_le_left _ _)))
  have hL := log_card_bound_le hk hkN
  set L := log (2 * ((exp 1 / s * n) ^ s * 9 ^ s))
  have hLd : L / Fintype.card m ≤ 5 / 4 * ε ^ 2 := by
    rw [div_le_iff₀ hm]
    have := mul_le_mul_of_nonneg_left hL0 (by positivity : (0 : ℝ) ≤ 2 * k)
    linarith only [hL, hd, this]
  have hsq' : √(L / Fintype.card m) ≤ 9 / 8 * ε := by
    refine sqrt_le_iff.2 ⟨by positivity, hLd.trans ?_⟩
    linarith only [sq_nonneg ε]
  have hmain := integral_restrictedIsometryConstant_le_of_isotropic_rows hrow hsub hsq hsN
  simp only [heq]
  exact ⟨hmain.1, hmain.2.trans (by
    linarith only [hsq', hLd, mul_le_mul_of_nonneg_left hε hε0.le])⟩

end ProbabilityTheory
