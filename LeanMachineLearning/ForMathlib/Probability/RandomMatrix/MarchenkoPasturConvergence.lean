/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.MarchenkoPastur
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.ResolventRow
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.SpectralConvergence

/-!
# Universality of the Marchenko–Pastur law

Let `X` be an `M × N` matrix of independent real variables, centred, of unit variance and with
fourth moment at most `3 + κ`, **with no common distribution**, `α = M / N` and
`S = M⁻¹ tr (X Xᵀ / N - z)⁻¹`. Then `S` is close in `L¹` to the Stieltjes transform of the
Marchenko–Pastur law of ratio `α`, with an error of order `N^(-1/2)`
(`integral_norm_trace_wishart_resolvent_sub_le`), and it converges to that of ratio `lim α`
(`tendsto_integral_norm_trace_wishart_resolvent_sub`). Hence **the spectral measures of
`X Xᵀ / N` converge weakly in mean to the Marchenko–Pastur law**
(`tendsto_integral_norm_integral_eigenvalues_sub_marchenkoPastur`).

The proof is the linearisation `H = [[0, X/√N], [Xᵀ/√N, 0]]`: the resolvent of `H` at `w = √z`
contains that of `X Xᵀ / N` at `z`, and `H` is a matrix with a block variance profile, to which the
row estimate `integral_norm_resolvent_apply_sub_le` applies. The second block is not an unknown:
the two traces differ by the explicit contribution `(M - N) / w` of the null space.
-/

@[expose] public section

open TauCeti.Probability

open MeasureTheory Matrix Complex Filter Topology
open scoped ComplexOrder

namespace ProbabilityTheory

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The resolvent trace of `X Xᵀ / N` is measurable in the entries of `X`. -/
private theorem measurable_trace_wishart_resolvent (c z : ℂ) :
    Measurable fun y : m × n → ℝ =>
      ((c • (Matrix.of (fun i j => (y (i, j) : ℂ)) *
        (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ) - z • 1)⁻¹).trace := by
  refine Finset.measurable_sum _ fun i _ => ?_
  refine (Matrix.measurable_nonsing_inv.comp
    (Measurable.of_eval_matrix _ fun a b => ?_)).eval_matrix
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  fun_prop

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- `c X Xᵀ` is Hermitian for a real matrix `X` and a real `c`. -/
theorem isHermitian_smul_mul_transpose_ofReal (c : ℝ) (y : m × n → ℝ) :
    ((c : ℂ) • (Matrix.of (fun i j => (y (i, j) : ℂ)) *
      (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ)).IsHermitian := by
  set X : Matrix m n ℂ := Matrix.of fun i j => (y (i, j) : ℂ) with hX
  have hXH : Xᴴ = Xᵀ := by
    ext i j
    simp [hX]
  refine IsSelfAdjoint.smul (R := ℂ) (conj_ofReal c) ?_
  exact hXH ▸ Matrix.isHermitian_mul_conjTranspose_self X

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- `c X Xᵀ` is positive semidefinite for a real matrix `X` and `0 ≤ c`. -/
theorem posSemidef_smul_mul_transpose_ofReal {c : ℝ} (hc : 0 ≤ c) (y : m × n → ℝ) :
    ((c : ℂ) • (Matrix.of (fun i j => (y (i, j) : ℂ)) *
      (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ)).PosSemidef := by
  set X : Matrix m n ℂ := Matrix.of fun i j => (y (i, j) : ℂ) with hX
  have hXH : Xᴴ = Xᵀ := by
    ext i j
    simp [hX]
  rw [← hXH, Complex.coe_smul]
  exact (posSemidef_self_mul_conjTranspose X).smul hc

omit [DecidableEq n] in
/-- `|S| ≤ 1 / |Im z|` and `S` is integrable against any probability measure. -/
private theorem integrable_trace_wishart_resolvent {z : ℂ} (hz : z.im ≠ 0)
    (μ : Measure (m × n → ℝ)) [IsProbabilityMeasure μ] :
    Integrable (fun y : m × n → ℝ => (Fintype.card m : ℂ)⁻¹ *
      (((Fintype.card n : ℂ)⁻¹ • (Matrix.of (fun i j => (y (i, j) : ℂ)) *
        (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ) - z • 1)⁻¹).trace) μ := by
  refine Integrable.of_bound (C := |z.im|⁻¹)
    (measurable_const.mul (measurable_trace_wishart_resolvent _ z)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hH : ((Fintype.card n : ℂ)⁻¹ • (Matrix.of (fun i j => (y (i, j) : ℂ)) *
      (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ)).IsHermitian := by
    have h := isHermitian_smul_mul_transpose_ofReal ((Fintype.card n : ℝ)⁻¹) y
    rwa [ofReal_inv, ofReal_natCast] at h
  exact hH.norm_inv_card_mul_trace_inv_le hz

variable [Nonempty m] [Nonempty n]

/-- **The self-consistent equation of the Marchenko–Pastur law is stable.** Let `Y` be an `M × N`
matrix, `z = w²`, and let `R` be the resolvent of `[[0, Y], [Yᴴ, 0]]` at `w`. If the diagonal
entries of the first block satisfy `R i i = (-w - N⁻¹ ∑ⱼ R j j)⁻¹` up to small errors, where `j` is
in the second block, then `M⁻¹ tr (Y Yᴴ - z)⁻¹` is close to the Stieltjes transform of the
Marchenko–Pastur law of ratio `α = M / N`. Here `p` is the root of
`p² + ((z - 1 - α) / √α) p + 1 = 0` with `Im p > 0`. -/
theorem norm_inv_card_mul_trace_inv_sub_marchenkoPastur_le (Y : Matrix m n ℂ)
    {α : ℝ} (hα : α = Fintype.card m / Fintype.card n)
    {z w p : ℂ} (hz : 0 < z.im) (hw : w ^ 2 = z)
    (hp : p ^ 2 + (z - 1 - α) / (√α : ℝ) * p + 1 = 0) (hpim : 0 < p.im) :
    ‖(Fintype.card m : ℂ)⁻¹ * ((Y * Yᴴ - z • 1)⁻¹).trace - (p / (√α : ℝ) - 1) / z‖ ≤
      (1 + ‖p‖ / (-(p⁻¹).im)) * (1 + α / z.im) * (‖w‖⁻¹ * ((Fintype.card m : ℝ)⁻¹ *
        ∑ i, ‖(fromBlocks 0 Y Yᴴ 0 - w • 1)⁻¹ (Sum.inl i) (Sum.inl i) -
          (-w - (Fintype.card n : ℂ)⁻¹ *
            ∑ j, (fromBlocks 0 Y Yᴴ 0 - w • 1)⁻¹ (Sum.inr j) (Sum.inr j))⁻¹‖)) := by
  have hM : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hMC : (Fintype.card m : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hNC : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hα0 : 0 < α := hα ▸ div_pos hM hN
  have hw0 : w ≠ 0 := fun h => by simp [← hw, h] at hz
  have hPSD : (Y * Yᴴ).PosSemidef := posSemidef_self_mul_conjTranspose Y
  set S : ℂ := (Fintype.card m : ℂ)⁻¹ * ((Y * Yᴴ - z • 1)⁻¹).trace with hS
  -- the two blocks of the resolvent
  have hdet : IsUnit (Y * Yᴴ - w ^ 2 • 1).det := by
    rw [hw]
    exact (hPSD.1.det_sub_smul_one_ne_zero hz.ne').isUnit
  have hblock : fromBlocks 0 Y Yᴴ 0 - w • 1 = fromBlocks (-w • 1) Y Yᴴ (-w • 1) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have h11 : ∑ i, (fromBlocks 0 Y Yᴴ 0 - w • 1)⁻¹ (Sum.inl i) (Sum.inl i) =
      w * (Fintype.card m * S) := by
    rw [hS, mul_inv_cancel_left₀ hMC, ← smul_eq_mul, ← trace_smul, ← hw,
      ← inv_toBlocks₁₁_fromBlocks_neg_smul_one Y Yᴴ hw0 hdet, hblock]
    rfl
  have h22 : ∑ j, (fromBlocks 0 Y Yᴴ 0 - w • 1)⁻¹ (Sum.inr j) (Sum.inr j) =
      w * (Fintype.card m * S) + ((Fintype.card m : ℂ) - Fintype.card n) / w := by
    rw [← h11, hblock]
    exact trace_toBlocks₂₂_inv_fromBlocks_neg_smul_one Y Yᴴ hw0 hdet
  -- the imaginary part of `D = α z S + z + α - 1` is positive
  have hzS : 0 ≤ (z * S).im := by
    rw [hS, mul_left_comm, ← ofReal_natCast, ← ofReal_inv, im_ofReal_mul]
    exact mul_nonneg (inv_nonneg.2 hM.le) (hPSD.im_mul_trace_inv_nonneg hz)
  set D : ℂ := α * z * S + z + α - 1 with hD
  have hD0 : D ≠ 0 := fun h => by
    have h1 : D.im = z.im + α * (z * S).im := by
      rw [hD, mul_assoc]
      simp only [sub_im, add_im, one_im, ofReal_im, sub_zero, add_zero, im_ofReal_mul]
      ring
    rw [h, zero_im] at h1
    linarith [mul_nonneg hα0.le hzS]
  have hb : -w - (Fintype.card n : ℂ)⁻¹ *
      ∑ j, (fromBlocks 0 Y Yᴴ 0 - w • 1)⁻¹ (Sum.inr j) (Sum.inr j) = -D / w := by
    rw [h22, hD, hα, ← hw]
    push_cast
    field_simp
    ring
  -- the average of the errors is `w (S + D⁻¹)`
  have h : S + D⁻¹ = w⁻¹ * ((Fintype.card m : ℂ)⁻¹ *
      ∑ i, ((fromBlocks 0 Y Yᴴ 0 - w • 1)⁻¹ (Sum.inl i) (Sum.inl i) - (-D / w)⁻¹)) := by
    rw [Finset.sum_sub_distrib, h11, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  refine (norm_sub_le_mul_norm_add_inv_marchenkoPastur hα0 hz hp hpim hzS).trans
    (mul_le_mul_of_nonneg_left ?_ ?_)
  · rw [← hD, h, hb, norm_mul, norm_mul, norm_inv, norm_inv, RCLike.norm_natCast]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
      (inv_nonneg.2 hM.le)) (inv_nonneg.2 (norm_nonneg _))
  · have := Complex.neg_inv_im_pos hpim
    positivity

variable {ν : m × n → Measure ℝ} [∀ q, IsProbabilityMeasure (ν q)]

omit [DecidableEq n] in
/-- **The Stieltjes transform of a sample covariance matrix is close to that of the
Marchenko–Pastur law** (Krzakala–Zdeborová, Exercise 3.1): for independent standardised entries,
`E |S - S_MP| = O (N^(-1/2))`. Here `w² = z` with `Im w > 0`, and `p` is the root of
`p² + ((z - 1 - α) / √α) p + 1 = 0` with `Im p > 0`. -/
theorem integral_norm_trace_wishart_resolvent_sub_le
    (h1 : ∀ q, ∫ y, y ∂ν q = 0) (h2 : ∀ q, ∫ y, y ^ 2 ∂ν q = 1)
    (h4 : ∀ q, MemLp (fun y => y) 4 (ν q))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ q, ∫ y, y ^ 4 ∂ν q ≤ 3 + κ)
    {α : ℝ} (hα : α = Fintype.card m / Fintype.card n)
    {z w p : ℂ} (hz : 0 < z.im) (hw : w ^ 2 = z) (hwim : 0 < w.im)
    (hp : p ^ 2 + (z - 1 - α) / (√α : ℝ) * p + 1 = 0) (hpim : 0 < p.im) :
    ∫ y : m × n → ℝ, ‖(Fintype.card m : ℂ)⁻¹ *
        (((Fintype.card n : ℂ)⁻¹ • (Matrix.of (fun i j => (y (i, j) : ℂ)) *
          (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ) - z • 1)⁻¹).trace -
        (p / (√α : ℝ) - 1) / z‖ ∂(Measure.pi ν) ≤
      (1 + ‖p‖ / (-(p⁻¹).im)) * (1 + α / z.im) * ‖w‖⁻¹ *
        ((w.im ^ 2)⁻¹ * (√(1 / Fintype.card n) +
          (√((2 + κ) * (Fintype.card m + Fintype.card n)) / w.im + w.im⁻¹) /
            Fintype.card n)) := by
  classical
  have hM : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  set σ : ℝ := (√(Fintype.card n))⁻¹ with hσ
  have hσ0 : 0 ≤ σ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hσ2 : σ ^ 2 = (Fintype.card n : ℝ)⁻¹ := by rw [hσ, inv_pow, Real.sq_sqrt hN.le]
  have hσC : (σ : ℂ) ^ 2 = (Fintype.card n : ℂ)⁻¹ := by
    rw [← ofReal_pow, hσ2, ofReal_inv, ofReal_natCast]
  -- the laws on the unordered pairs of `m ⊕ n`, and the block profile
  let φ : m × n → Sym2 (m ⊕ n) := fun q => s(Sum.inl q.1, Sum.inr q.2)
  have hφ : Function.Injective φ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa [φ] using h
  obtain ⟨q₀⟩ : Nonempty (m × n) := inferInstance
  let ν' : Sym2 (m ⊕ n) → Measure ℝ := Function.extend φ ν fun _ => ν q₀
  have hν' : ∀ e, ∃ q, ν' e = ν q := fun e => by
    by_cases h : ∃ q, φ q = e
    · obtain ⟨q, rfl⟩ := h
      exact ⟨q, hφ.extend_apply _ _ q⟩
    · exact ⟨q₀, Function.extend_apply' _ _ _ h⟩
  have hlaw : ∀ e, IsProbabilityMeasure (ν' e) ∧ ∫ y, y ∂ν' e = 0 ∧ ∫ y, y ^ 2 ∂ν' e = 1 ∧
      MemLp (fun y => y) 4 (ν' e) ∧ ∫ y, y ^ 4 ∂ν' e ≤ 3 + κ := fun e => by
    obtain ⟨q, hq⟩ := hν' e
    rw [hq]
    exact ⟨inferInstance, h1 q, h2 q, h4 q, hmom q⟩
  have : ∀ e, IsProbabilityMeasure (ν' e) := fun e => (hlaw e).1
  let s : Sym2 (m ⊕ n) → ℝ := fun e => if e ∈ Set.range φ then σ else 0
  have hsB : ∀ i j, s s(Sum.inl i, Sum.inr j) = σ := fun i j => ite_eq_left ⟨(i, j), rfl⟩
  have hsA : ∀ i i' : m, s s(Sum.inl i, Sum.inl i') = 0 := fun i i' =>
    ite_eq_right fun ⟨q, hq⟩ => by simp [φ] at hq
  have hsD : ∀ j j' : n, s s(Sum.inr j, Sum.inr j') = 0 := fun j j' =>
    ite_eq_right fun ⟨q, hq⟩ => by simp [φ] at hq
  have hsle : ∀ e, |s e| ≤ σ := fun e => by
    simp only [s]
    split_ifs
    exacts [(abs_of_nonneg hσ0).le, by simpa using hσ0]
  let W : (Sym2 (m ⊕ n) → ℝ) → Matrix (m ⊕ n) (m ⊕ n) ℂ :=
    fun x => Matrix.of fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ)
  let E : m → (Sym2 (m ⊕ n) → ℝ) → ℝ := fun i x =>
    ‖(W x - w • 1)⁻¹ (Sum.inl i) (Sum.inl i) -
      (-w - ∑ j, (s s(Sum.inl i, j) : ℂ) ^ 2 * (W x - w • 1)⁻¹ j j)⁻¹‖
  have hEi : ∀ i, Integrable (E i) (Measure.pi ν') := fun i =>
    integrable_norm_resolvent_apply_sub hwim s (Sum.inl i) _
  -- the row estimate for every row of the first block
  set c : ℝ := (w.im ^ 2)⁻¹ * (√(1 / Fintype.card n) +
    (√((2 + κ) * (Fintype.card m + Fintype.card n)) / w.im + w.im⁻¹) / Fintype.card n) with hc
  have hrow : ∀ i, ∫ x, E i x ∂(Measure.pi ν') ≤ c := fun i => by
    refine (integral_norm_resolvent_apply_sub_le (ν := ν') hwim (Sum.inl i)
      (fun j _ => (hlaw _).2.1) (fun j _ => (hlaw _).2.2.1) (fun j _ => (hlaw _).2.2.2.1) hκ
      (fun j _ => (hlaw _).2.2.2.2) ((hlaw _).2.2.2.1.mono_exponent (by norm_num))
      (hlaw _).2.2.1.le s (fun j => hsle _)).trans_eq ?_
    rw [hc, Fintype.card_sum, Real.sqrt_one, mul_one, hσ2, Nat.cast_add, one_div, Real.sqrt_inv,
      ← hσ, inv_mul_eq_div (Fintype.card n : ℝ)]
  -- the linearisation: `W x` is the block matrix of `X / √N`
  set C : ℝ := (1 + ‖p‖ / (-(p⁻¹).im)) * (1 + α / z.im) * ‖w‖⁻¹ with hC
  have hC0 : 0 ≤ C := by
    have := Complex.neg_inv_im_pos hpim
    have : 0 < α := hα ▸ div_pos hM hN
    positivity
  let T : (m × n → ℝ) → ℂ := fun y => (Fintype.card m : ℂ)⁻¹ *
    (((Fintype.card n : ℂ)⁻¹ • (Matrix.of (fun i j => (y (i, j) : ℂ)) *
      (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ) - z • 1)⁻¹).trace
  have hpoint : ∀ x, ‖T (fun q => x (φ q)) - (p / (√α : ℝ) - 1) / z‖ ≤
      C * ((Fintype.card m : ℝ)⁻¹ * ∑ i, E i x) := fun x => by
    let Y : Matrix m n ℂ := (σ : ℂ) • Matrix.of fun i j => (x (φ (i, j)) : ℂ)
    have hYH : Yᴴ = (σ : ℂ) • (Matrix.of fun i j => (x (φ (i, j)) : ℂ))ᵀ := by
      ext i j
      simp [Y]
    have hWY : W x = fromBlocks 0 Y Yᴴ 0 := by
      ext (i | i) (j | j)
      · simp [W, hsA]
      · simp [W, hsB, Y, φ]
      · have h : s(Sum.inr i, Sum.inl j) = s(Sum.inl j, Sum.inr (α := m) i) := Sym2.eq_swap
        simp [W, h, hsB, Y, φ]
      · simp [W, hsD]
    have hT : T (fun q => x (φ q)) = (Fintype.card m : ℂ)⁻¹ * ((Y * Yᴴ - z • 1)⁻¹).trace := by
      rw [hYH, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hσC]
    have hE : ∀ i, E i x = ‖(fromBlocks 0 Y Yᴴ 0 - w • 1)⁻¹ (Sum.inl i) (Sum.inl i) -
        (-w - (Fintype.card n : ℂ)⁻¹ *
          ∑ j, (fromBlocks 0 Y Yᴴ 0 - w • 1)⁻¹ (Sum.inr j) (Sum.inr j))⁻¹‖ := fun i => by
      simp only [E, Fintype.sum_sum_type, hsA, hsB, ofReal_zero, zero_pow two_ne_zero, zero_mul,
        Finset.sum_const_zero, zero_add, hσC, ← Finset.mul_sum, hWY]
    simp only [hE, hT, hC, mul_assoc _ ‖w‖⁻¹]
    exact norm_inv_card_mul_trace_inv_sub_marchenkoPastur_le Y hα hz hw hp hpim
  -- transport to the product over the entries of `X`, and average over the rows
  have hTm : Measurable fun y => ‖T y - (p / (√α : ℝ) - 1) / z‖ :=
    ((measurable_const.mul (measurable_trace_wishart_resolvent _ z)).sub measurable_const).norm
  have hmp : MeasurePreserving (fun (x : Sym2 (m ⊕ n) → ℝ) q => x (φ q)) (Measure.pi ν')
      (Measure.pi ν) := ⟨by fun_prop, (Measure.pi_map_comp_of_injective ν' hφ).trans
    (congrArg Measure.pi (funext fun q => hφ.extend_apply _ _ q))⟩
  change ∫ y, ‖T y - (p / (√α : ℝ) - 1) / z‖ ∂(Measure.pi ν) ≤ C * c
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hTm.aestronglyMeasurable]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
    (((integrable_finsetSum _ fun i _ => hEi i).const_mul _).const_mul _)
    (Eventually.of_forall hpoint)).trans ?_
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hEi i]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    hrow i) (inv_nonneg.2 hM.le)).trans_eq ?_) hC0
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hM.ne']

/-- The error term of `integral_norm_trace_wishart_resolvent_sub_le` tends to zero, if `N → ∞` and
`M / N` converges. -/
private theorem tendsto_wishart_error {K : Type*} {l : Filter K} {M N : K → ℕ} {α : ℝ}
    (hN : Tendsto N l atTop) (hratio : Tendsto (fun k => (M k : ℝ) / N k) l (𝓝 α)) (κ η : ℝ) :
    Tendsto (fun k => √(1 / N k) + (√((2 + κ) * (M k + N k)) / η + η⁻¹) / N k) l (𝓝 0) := by
  have hinv : Tendsto (fun k => (N k : ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have h2 : Tendsto (fun k => √((2 + κ) * (M k + N k)) / N k) l (𝓝 0) := by
    have h : Tendsto (fun k => √((2 + κ) * ((M k : ℝ) / N k + 1) * (N k : ℝ)⁻¹)) l (𝓝 0) := by
      simpa using (((hratio.add_const 1).const_mul (2 + κ)).mul hinv).sqrt
    refine h.congr' ?_
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    have hn : (0 : ℝ) < N k := by exact_mod_cast hk
    rw [show (2 + κ) * ((M k : ℝ) / N k + 1) * (N k : ℝ)⁻¹ =
        (2 + κ) * (M k + N k) / (N k : ℝ) ^ 2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn.le]
  have h := (hinv.sqrt).add ((h2.div_const η).add (hinv.const_mul η⁻¹))
  simp only [Real.sqrt_zero, zero_div, mul_zero, add_zero] at h
  refine h.congr fun k => ?_
  rw [one_div]
  ring

/-- **The Marchenko–Pastur theorem for the Stieltjes transform** (Krzakala–Zdeborová,
Exercise 3.1): along `M × N` matrices with `N → ∞`, `M / N → α > 0` and uniform moment bounds,
`E |S_k - S_MP| → 0`. -/
theorem tendsto_integral_norm_trace_wishart_resolvent_sub {K : Type*} {l : Filter K}
    {m n : K → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [∀ k, Fintype (n k)]
    {ν : (k : K) → m k × n k → Measure ℝ} [∀ k q, IsProbabilityMeasure (ν k q)]
    (h1 : ∀ k q, ∫ y, y ∂ν k q = 0) (h2 : ∀ k q, ∫ y, y ^ 2 ∂ν k q = 1)
    (h4 : ∀ k q, MemLp (fun y => y) 4 (ν k q))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ k q, ∫ y, y ^ 4 ∂ν k q ≤ 3 + κ)
    {α : ℝ} (hα : 0 < α) (hN : Tendsto (fun k => Fintype.card (n k)) l atTop)
    (hratio : Tendsto (fun k => (Fintype.card (m k) : ℝ) / Fintype.card (n k)) l (𝓝 α))
    {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun k => ∫ y : m k × n k → ℝ, ‖(Fintype.card (m k) : ℂ)⁻¹ *
        (((Fintype.card (n k) : ℂ)⁻¹ • (Matrix.of (fun i j => (y (i, j) : ℂ)) *
          (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ) - z • 1)⁻¹).trace -
        resolventTransform (marchenkoPastur α) z‖ ∂(Measure.pi (ν k))) l (𝓝 0) := by
  -- the square root of `z` in the upper half plane
  obtain ⟨w, hw, hwim⟩ := Complex.exists_sq_eq_and_im_pos hz.ne'
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  set a : K → ℝ := fun k => (Fintype.card (m k) : ℝ) / Fintype.card (n k) with ha
  -- eventually both sides of the matrices are nonempty
  have hev : ∀ᶠ k in l, 0 < a k ∧ Nonempty (m k) ∧ Nonempty (n k) := by
    filter_upwards [hratio.eventually (lt_mem_nhds hα)] with k hk
    refine ⟨hk, Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h => ?_),
      Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h => ?_)⟩ <;> simp [ha, h] at hk
  set ζ : ℝ → ℂ := fun β => (z - 1 - β) / (√β : ℝ) with hζ
  have hζim : ∀ β, (ζ β).im = z.im / √β := fun β => by
    simp only [hζ, div_ofReal_im, sub_im, one_im, ofReal_im, sub_zero]
  have hroot : ∀ β, 0 < β → ∃ p : ℂ, p ^ 2 + ζ β * p + 1 = 0 ∧ 0 < p.im := fun β hβ =>
    Complex.exists_sq_add_mul_add_one_eq_zero_im_pos
      (by rw [hζim]; exact div_pos hz (Real.sqrt_pos.2 hβ))
  choose p hp using fun k => show ∃ p : ℂ, 0 < a k → p ^ 2 + ζ (a k) * p + 1 = 0 ∧ 0 < p.im by
    by_cases h : 0 < a k
    · obtain ⟨p, hp⟩ := hroot (a k) h
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  obtain ⟨q, hq, hqim⟩ := hroot α hα
  have hqim' : 0 < (ζ α).im := by
    rw [hζim]
    exact div_pos hz (Real.sqrt_pos.2 hα)
  have hMP : ∀ β, 0 < β → ∀ r : ℂ, r ^ 2 + ζ β * r + 1 = 0 → 0 < r.im →
      resolventTransform (marchenkoPastur β) z = (r / (√β : ℝ) - 1) / z := fun β hβ r hr hrim =>
    resolventTransform_marchenkoPastur hβ hz0 hr
      (Complex.norm_lt_one_of_sq_add_mul_add_one_eq_zero hr
        (by rw [hζim]; exact div_pos hz (Real.sqrt_pos.2 hβ)) hrim)
  -- the roots converge
  have hsqrt : Tendsto (fun k => √(a k)) l (𝓝 √α) := hratio.sqrt
  have hsqrtC : Tendsto (fun k => ((√(a k) : ℝ) : ℂ)) l (𝓝 (√α : ℝ)) :=
    (continuous_ofReal.tendsto _).comp hsqrt
  have hαC : ((√α : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hα).ne'
  have hζt : Tendsto (fun k => ζ (a k)) l (𝓝 (ζ α)) :=
    ((tendsto_const_nhds.sub ((continuous_ofReal.tendsto _).comp hratio)).div hsqrtC hαC)
  have hpt : Tendsto p l (𝓝 q) :=
    Complex.tendsto_of_sq_add_mul_add_one_eq_zero hζt (hev.mono fun k h => hp k h.1) hqim' hq hqim
  -- the deterministic limit
  set S : K → ℂ := fun k => (p k / (√(a k) : ℝ) - 1) / z with hS
  have hSt : Tendsto (fun k => ‖S k - (q / (√α : ℝ) - 1) / z‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (((hpt.div hsqrtC hαC).sub_const 1).div_const z)
  -- the fluctuations
  set B : K → ℝ := fun k => (1 + ‖p k‖ / (-((p k)⁻¹).im)) * (1 + a k / z.im) * ‖w‖⁻¹ *
    ((w.im ^ 2)⁻¹ * (√(1 / Fintype.card (n k)) +
      (√((2 + κ) * (Fintype.card (m k) + Fintype.card (n k))) / w.im + w.im⁻¹) /
        Fintype.card (n k))) with hB
  have hBt : Tendsto B l (𝓝 0) := by
    have hq0 : q ≠ 0 := fun h => by simp [h] at hq
    have hqinv := (Complex.neg_inv_im_pos hqim).ne'
    have hC : Tendsto (fun k => 1 + ‖p k‖ / (-((p k)⁻¹).im)) l
        (𝓝 (1 + ‖q‖ / (-(q⁻¹).im))) :=
      (hpt.norm.div ((continuous_im.tendsto _).comp (hpt.inv₀ hq0)).neg hqinv).const_add 1
    have h := ((hC.mul ((hratio.div_const z.im).const_add 1)).mul_const ‖w‖⁻¹).mul
      ((tendsto_wishart_error hN hratio κ w.im).const_mul (w.im ^ 2)⁻¹)
    simpa only [mul_zero] using h
  have hlim := hBt.add hSt
  rw [add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun k => integral_nonneg fun y => norm_nonneg _)
    ?_ hlim
  filter_upwards [hev] with k ⟨hak, _, _⟩
  have hfl := integral_norm_trace_wishart_resolvent_sub_le (ν := ν k) (h1 k) (h2 k) (h4 k) hκ
    (hmom k) (α := a k) rfl hz hw hwim (hp k hak).1 (hp k hak).2
  rw [hMP α hα q hq hqim]
  have hint := (integrable_trace_wishart_resolvent (m := m k) (n := n k) hz.ne'
    (Measure.pi (ν k))).sub (integrable_const (S k))
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
    (hint.norm.add (integrable_const _))
    (Eventually.of_forall fun y => norm_sub_le_norm_sub_add_norm_sub _ (S k) _)).trans ?_
  refine (integral_add hint.norm (integrable_const _)).trans_le ?_
  rw [integral_const, probReal_univ, one_smul]
  exact add_le_add hfl le_rfl

/-- **The Marchenko–Pastur law** (Krzakala–Zdeborová, Exercise 3.1): along `M × N` matrices `X`
with independent standardised entries, `N → ∞` and `M / N → α > 0`, the spectral measures of
`X Xᵀ / N` converge weakly in mean to the Marchenko–Pastur law of ratio `α`. -/
theorem tendsto_integral_norm_integral_eigenvalues_sub_marchenkoPastur {K : Type*}
    {l : Filter K} [l.IsCountablyGenerated] {m n : K → Type*} [∀ k, Fintype (m k)]
    [∀ k, DecidableEq (m k)] [∀ k, Fintype (n k)]
    {ν : (k : K) → m k × n k → Measure ℝ} [∀ k q, IsProbabilityMeasure (ν k q)]
    (h1 : ∀ k q, ∫ y, y ∂ν k q = 0) (h2 : ∀ k q, ∫ y, y ^ 2 ∂ν k q = 1)
    (h4 : ∀ k q, MemLp (fun y => y) 4 (ν k q))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ k q, ∫ y, y ^ 4 ∂ν k q ≤ 3 + κ)
    {α : ℝ} (hα : 0 < α) (hN : Tendsto (fun k => Fintype.card (n k)) l atTop)
    (hratio : Tendsto (fun k => (Fintype.card (m k) : ℝ) / Fintype.card (n k)) l (𝓝 α))
    {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun k => ∫ y : m k × n k → ℝ,
        ‖∫ t, f t ∂(empiricalFiniteMeasure (isHermitian_smul_mul_transpose_ofReal
            ((Fintype.card (n k) : ℝ)⁻¹) y).eigenvalues : Measure ℝ) - ∫ t, f t ∂marchenkoPastur α‖
      ∂(Measure.pi (ν k))) l (𝓝 0) := by
  have := isProbabilityMeasure_marchenkoPastur hα
  refine tendsto_integral_norm_integral_eigenvalues_sub_of_trace_inv
    (P := fun k => Measure.pi (ν k)) _ (fun k i j => ?_) ?_ (fun z hz => ?_) hf hC
  · simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  · filter_upwards [hratio.eventually (lt_mem_nhds hα)] with k hk
    exact Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h => by simp [h] at hk)
  · simpa only [ofReal_inv, ofReal_natCast] using
      tendsto_integral_norm_trace_wishart_resolvent_sub h1 h2 h4 hκ hmom hα hN hratio hz

end ProbabilityTheory
