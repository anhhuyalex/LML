/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.StieltjesTransform
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.StieltjesContinuity
public import LeanMachineLearning.ForMathlib.Probability.Distributions.MarchenkoPastur
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.ResolventRow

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

omit [DecidableEq n] in
/-- `|S| ≤ 1 / |Im z|` and `S` is integrable against any probability measure. -/
private theorem integrable_trace_wishart_resolvent [Nonempty m] {z : ℂ} (hz : z.im ≠ 0)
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
  have hm : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  rw [norm_mul, norm_inv, RCLike.norm_natCast, inv_mul_le_iff₀ hm]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    hH.norm_inv_apply_self_le hz i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable [Nonempty m] [Nonempty n] {ν : m × n → Measure ℝ} [∀ q, IsProbabilityMeasure (ν q)]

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
  set M : ℕ := Fintype.card m with hMdef
  set N : ℕ := Fintype.card n with hNdef
  have hM : (0 : ℝ) < M := by exact_mod_cast Fintype.card_pos
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hα0 : 0 < α := hα ▸ div_pos hM hN
  have hαC : (α : ℂ) = (M : ℂ) / N := by
    rw [hα]
    push_cast
    rfl
  have hw0 : w ≠ 0 := fun h => by simp [h] at hwim
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  set σ : ℝ := (√N)⁻¹ with hσ
  have hσ0 : 0 ≤ σ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hσ2 : σ ^ 2 = (N : ℝ)⁻¹ := by rw [hσ, inv_pow, Real.sq_sqrt hN.le]
  have hσC : (σ : ℂ) ^ 2 = (N : ℂ)⁻¹ := by
    rw [← ofReal_pow, hσ2]
    push_cast
    rfl
  -- the bipartite index set, the laws and the block profile
  set φ : m × n → Sym2 (m ⊕ n) := fun q => s(Sum.inl q.1, Sum.inr q.2) with hφdef
  have hφ : Function.Injective φ := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa [hφdef] using h
  obtain ⟨q₀⟩ : Nonempty (m × n) := inferInstance
  set ν' : Sym2 (m ⊕ n) → Measure ℝ := Function.extend φ ν fun _ => ν q₀ with hν'def
  have hν' : ∀ e, ∃ q, ν' e = ν q := fun e => by
    by_cases h : ∃ q, φ q = e
    · obtain ⟨q, rfl⟩ := h
      exact ⟨q, hφ.extend_apply _ _ q⟩
    · exact ⟨q₀, Function.extend_apply' _ _ _ h⟩
  have : ∀ e, IsProbabilityMeasure (ν' e) := fun e => by
    obtain ⟨q, hq⟩ := hν' e
    rw [hq]
    infer_instance
  set s : Sym2 (m ⊕ n) → ℝ := fun e => if e ∈ Set.range φ then σ else 0 with hs
  have hsB : ∀ i j, s s(Sum.inl i, Sum.inr j) = σ := fun i j => ite_eq_left ⟨(i, j), rfl⟩
  have hsA : ∀ i i' : m, s s(Sum.inl i, Sum.inl i') = 0 := fun i i' =>
    ite_eq_right fun ⟨q, hq⟩ => by simp [hφdef] at hq
  have hsD : ∀ j j' : n, s s(Sum.inr j, Sum.inr j') = 0 := fun j j' =>
    ite_eq_right fun ⟨q, hq⟩ => by simp [hφdef] at hq
  have hsle : ∀ e, |s e| ≤ σ := fun e => by
    simp only [hs]
    split_ifs
    exacts [(abs_of_nonneg hσ0).le, by simpa using hσ0]
  set W : (Sym2 (m ⊕ n) → ℝ) → Matrix (m ⊕ n) (m ⊕ n) ℂ :=
    fun x => Matrix.of fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ) with hW
  have hWh : ∀ x, (W x).IsHermitian := fun x =>
    isHermitian_of_sym2 (fun e => ((s e * x e : ℝ) : ℂ)) fun _ => conj_ofReal _
  set c : ℝ := (w.im ^ 2)⁻¹ * (√(1 / N) +
    (√((2 + κ) * (M + N)) / w.im + w.im⁻¹) / N) with hc
  set R : (Sym2 (m ⊕ n) → ℝ) → Matrix (m ⊕ n) (m ⊕ n) ℂ := fun x => (W x - w • 1)⁻¹ with hR
  set E : m → (Sym2 (m ⊕ n) → ℝ) → ℂ := fun i x =>
    R x (Sum.inl i) (Sum.inl i) -
      (-w - ∑ j, (s s(Sum.inl i, j) : ℂ) ^ 2 * R x j j)⁻¹ with hE
  -- the row estimate for every row of the first block
  have hrow : ∀ i, ∫ x, ‖E i x‖ ∂(Measure.pi ν') ≤ c := by
    intro i
    have hlaw : ∀ e, ∫ y, y ∂ν' e = 0 ∧ ∫ y, y ^ 2 ∂ν' e = 1 ∧
        MemLp (fun y => y) 4 (ν' e) ∧ ∫ y, y ^ 4 ∂ν' e ≤ 3 + κ := fun e => by
      obtain ⟨q, hq⟩ := hν' e
      rw [hq]
      exact ⟨h1 q, h2 q, h4 q, hmom q⟩
    have h := integral_norm_resolvent_apply_sub_le (ν := ν') hwim (Sum.inl i)
      (fun j _ => (hlaw _).1) (fun j _ => (hlaw _).2.1) (fun j _ => (hlaw _).2.2.1) hκ
      (fun j _ => (hlaw _).2.2.2) ((hlaw _).2.2.1.mono_exponent (by norm_num))
      (hlaw _).2.1.le s (fun j => hsle _)
    refine h.trans_eq ?_
    rw [hc, Fintype.card_sum, ← hMdef, ← hNdef, Real.sqrt_one, mul_one, hσ2, Nat.cast_add,
      one_div, Real.sqrt_inv, ← hσ, inv_mul_eq_div (N : ℝ)]
  -- the linearisation
  have hentry : ∀ i j, Measurable fun x => R x i j := fun i j =>
    measurable_resolvent_coord_apply (fun a b => s(a, b)) (fun a b => s s(a, b)) w i j
  have hEb : ∀ i x, ‖E i x‖ ≤ |w.im|⁻¹ + w.im⁻¹ := by
    intro i x
    refine (norm_sub_le _ _).trans (add_le_add ((hWh x).norm_inv_apply_self_le hwim.ne' _) ?_)
    rw [norm_inv]
    refine inv_anti₀ hwim (le_trans ?_ (abs_im_le_norm _))
    have htr : 0 ≤ (∑ j, (s s(Sum.inl i, j) : ℂ) ^ 2 * R x j j).im := by
      rw [Complex.im_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [← ofReal_pow, im_ofReal_mul, hR, (hWh x).im_inv_apply_self hwim.ne' j]
      exact mul_nonneg (sq_nonneg _)
        (mul_nonneg hwim.le (Finset.sum_nonneg fun i _ => sq_nonneg _))
    simp only [sub_im, neg_im]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hEi : ∀ i, Integrable (fun x => ‖E i x‖) (Measure.pi ν') := fun i => by
    refine Integrable.of_bound (C := |w.im|⁻¹ + w.im⁻¹) ?_
      (Eventually.of_forall fun x => by rw [norm_norm]; exact hEb i x)
    exact ((hentry _ _).sub (measurable_const.sub (Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (hentry j j))).inv).norm.aestronglyMeasurable
  set C : ℝ := (1 + ‖p‖ / (-(p⁻¹).im)) * (1 + α / z.im) * ‖w‖⁻¹ with hC
  have hC0 : 0 ≤ C := by
    have hp0 : p ≠ 0 := fun h => by simp [h] at hp
    have : 0 < -(p⁻¹).im := by
      rw [inv_im, neg_div, neg_neg]
      exact div_pos hpim (normSq_pos.2 hp0)
    positivity
  set T : (m × n → ℝ) → ℂ := fun y => (M : ℂ)⁻¹ *
    (((N : ℂ)⁻¹ • (Matrix.of (fun i j => (y (i, j) : ℂ)) *
      (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ) - z • 1)⁻¹).trace with hT
  have hpoint : ∀ x, ‖T (fun q => x (φ q)) - (p / (√α : ℝ) - 1) / z‖ ≤
      C * ((M : ℝ)⁻¹ * ∑ i, ‖E i x‖) := by
    intro x
    set X : Matrix m n ℂ := Matrix.of fun i j => (x (φ (i, j)) : ℂ) with hX
    set Y : Matrix m n ℂ := (σ : ℂ) • X with hY
    have hYH : Yᴴ = Yᵀ := by
      ext i j
      simp [hY, hX]
    have hSig : (N : ℂ)⁻¹ • (X * Xᵀ) = Y * Yᵀ := by
      rw [hY, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hσC]
    have hPSD : (Y * Yᵀ).PosSemidef := hYH ▸ posSemidef_self_mul_conjTranspose Y
    set G : Matrix m m ℂ := (Y * Yᵀ - z • 1)⁻¹ with hG
    set S : ℂ := (M : ℂ)⁻¹ * G.trace with hS
    have hTS : T (fun q => x (φ q)) = S := by
      rw [hS, hG, ← hSig]
    have hdet : IsUnit (Y * Yᵀ - w ^ 2 • 1).det := by
      rw [hw]
      exact (hPSD.1.det_sub_smul_one_ne_zero hz.ne').isUnit
    have hblock : W x - w • 1 = fromBlocks (-w • 1) Y Yᵀ (-w • 1) := by
      ext (i | i) (j | j)
      · simp [hW, hsA, Matrix.one_apply, Sum.inl.injEq]
      · simp [hW, hsB, hY, hX, hφdef]
      · have h : s(Sum.inr i, Sum.inl j) = s(Sum.inl j, Sum.inr (α := m) i) := Sym2.eq_swap
        simp [hW, h, hsB, hY, hX, hφdef]
        rfl
      · simp [hW, hsD, Matrix.one_apply, Sum.inr.injEq]
    have h11 : (R x).toBlocks₁₁ = w • G := by
      rw [hR]
      dsimp only
      rw [hblock, inv_toBlocks₁₁_fromBlocks_neg_smul_one Y Yᵀ hw0 hdet, hw]
    have h22 : (R x).toBlocks₂₂.trace = (R x).toBlocks₁₁.trace + ((M : ℂ) - N) / w := by
      rw [hR]
      dsimp only
      rw [hblock, trace_toBlocks₂₂_inv_fromBlocks_neg_smul_one Y Yᵀ hw0 hdet]
    have htr11 : ∑ i, R x (Sum.inl i) (Sum.inl i) = w * G.trace := by
      rw [← smul_eq_mul, ← trace_smul, ← h11]
      rfl
    have htrG : G.trace = M * S := by rw [hS, mul_inv_cancel_left₀ hMC]
    set D : ℂ := α * z * S + z + α - 1 with hD
    -- the second moment of the profile does not depend on the row
    have hb : ∀ i, -w - ∑ j, (s s(Sum.inl i, j) : ℂ) ^ 2 * R x j j = -D / w := by
      intro i
      have hsum : ∑ j, (s s(Sum.inl i, j) : ℂ) ^ 2 * R x j j =
          (N : ℂ)⁻¹ * (R x).toBlocks₂₂.trace := by
        rw [Fintype.sum_sum_type]
        simp only [hsA, hsB, ofReal_zero, zero_pow two_ne_zero, zero_mul, Finset.sum_const_zero,
          zero_add, hσC, ← Finset.mul_sum]
        rfl
      have h11t : (R x).toBlocks₁₁.trace = w * G.trace := htr11
      rw [hsum, h22, h11t, htrG, hD, hαC, ← hw]
      field_simp
      ring
    have hzS : 0 ≤ (z * S).im := by
      have h := hPSD.im_mul_trace_inv_nonneg hz
      rw [← hG] at h
      rw [hS, mul_left_comm, ← ofReal_natCast, ← ofReal_inv, im_ofReal_mul]
      exact mul_nonneg (inv_nonneg.2 hM.le) h
    have hD0 : D ≠ 0 := fun h => by
      have h1 : D.im = z.im + α * (z * S).im := by
        rw [hD, mul_assoc]
        simp only [sub_im, add_im, one_im, ofReal_im, sub_zero, add_zero, im_ofReal_mul]
        ring
      rw [h, zero_im] at h1
      linarith [mul_nonneg hα0.le hzS]
    have hsumE : ∑ i, E i x = (M : ℂ) * w * (S + D⁻¹) := by
      simp only [hE, hb, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← hMdef,
        nsmul_eq_mul, htr11, htrG, inv_div, div_neg]
      ring
    have he : ‖S + D⁻¹‖ ≤ ‖w‖⁻¹ * ((M : ℝ)⁻¹ * ∑ i, ‖E i x‖) := by
      have h : S + D⁻¹ = w⁻¹ * ((M : ℂ)⁻¹ * ∑ i, E i x) := by
        rw [hsumE]
        field_simp
      rw [h, norm_mul, norm_mul, norm_inv, norm_inv, RCLike.norm_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
        (inv_nonneg.2 hM.le)) (inv_nonneg.2 (norm_nonneg _))
    have hstab := norm_sub_le_mul_norm_add_inv_marchenkoPastur hα0 hz hp hpim hzS
    rw [hTS]
    refine hstab.trans ?_
    rw [hC, mul_assoc _ ‖w‖⁻¹]
    refine mul_le_mul_of_nonneg_left he (nonneg_of_mul_nonneg_left (b := ‖w‖⁻¹) ?_ ?_)
    · exact hC0
    · exact inv_pos.2 (norm_pos_iff.2 hw0)
  -- transport to the product over the entries of `X` and average over the rows
  have hTm : Measurable fun y => ‖T y - (p / (√α : ℝ) - 1) / z‖ :=
    ((measurable_const.mul (measurable_trace_wishart_resolvent _ z)).sub measurable_const).norm
  have hmp : MeasurePreserving (fun (x : Sym2 (m ⊕ n) → ℝ) q => x (φ q)) (Measure.pi ν')
      (Measure.pi ν) := by
    have h := measurePreserving_pi_comp_injective_of_ne ν' hφ
    have hν : (fun q => ν' (φ q)) = ν := funext fun q => hφ.extend_apply _ _ q
    rwa [hν] at h
  change ∫ y, ‖T y - (p / (√α : ℝ) - 1) / z‖ ∂(Measure.pi ν) ≤ C * c
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hTm.aestronglyMeasurable]
  have hsum : Integrable (fun x => C * ((M : ℝ)⁻¹ * ∑ i, ‖E i x‖)) (Measure.pi ν') :=
    ((integrable_finsetSum _ fun i _ => hEi i).const_mul _).const_mul _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hsum
    (Eventually.of_forall hpoint)).trans ?_
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hEi i]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i)
    (inv_nonneg.2 hM.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, ← hMdef, nsmul_eq_mul, inv_mul_cancel_left₀ hM.ne']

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
  obtain ⟨w, hw, hwim⟩ : ∃ w : ℂ, w ^ 2 = z ∧ 0 < w.im := by
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
    have him : w.im ≠ 0 := fun h => by
      have := congrArg Complex.im hw
      rw [sq, mul_im, h, mul_zero, zero_mul, add_zero] at this
      exact hz.ne this
    rcases lt_or_gt_of_ne him with h | h
    exacts [⟨-w, by rw [neg_sq, hw], by simpa using h⟩, ⟨w, hw, h⟩]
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
  have hpt : Tendsto p l (𝓝 q) := by
    set C : ℝ := 1 + ‖q‖ / (-(q⁻¹).im) with hC
    have hbound : ∀ᶠ k in l, ‖p k - q‖ ≤
        C * (‖ζ (a k) - ζ α‖ / ((ζ α).im * (z.im / √(a k)))) := by
      filter_upwards [hev] with k ⟨hak, _⟩
      have hpim := (hp k hak).2
      refine (Complex.norm_sub_le_mul_norm_add_neg_inv_add hq hqim' hqim hpim.le).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ ?_
      swap
      · have hq0 : q ≠ 0 := fun h => by simp [h] at hq
        have : 0 < -(q⁻¹).im := by
          rw [inv_im, neg_div, neg_neg]
          exact div_pos hqim (normSq_pos.2 hq0)
        positivity
      have hkim : 0 < (ζ (a k)).im := by
        rw [hζim]
        exact div_pos hz (Real.sqrt_pos.2 hak)
      have h1 : (ζ α).im ≤ ‖ζ α + p k‖ := by
        refine le_trans ?_ (abs_im_le_norm _)
        rw [add_im]
        exact (le_add_of_nonneg_right hpim.le).trans (le_abs_self _)
      have h2 : (ζ (a k)).im ≤ ‖ζ (a k) + p k‖ := by
        refine le_trans ?_ (abs_im_le_norm _)
        rw [add_im]
        exact (le_add_of_nonneg_right hpim.le).trans (le_abs_self _)
      have h1' : ζ α + p k ≠ 0 := norm_pos_iff.1 (hqim'.trans_le h1)
      have h2' : ζ (a k) + p k ≠ 0 := norm_pos_iff.1 (hkim.trans_le h2)
      have hpk : p k = -(ζ (a k) + p k)⁻¹ := by
        rw [← inv_neg]
        refine eq_inv_of_mul_eq_one_left ?_
        linear_combination -(hp k hak).1
      have hdiff : p k + (ζ α + p k)⁻¹ = (ζ (a k) - ζ α) / ((ζ α + p k) * (ζ (a k) + p k)) := by
        nth_rewrite 1 [hpk]
        rw [neg_add_eq_sub, inv_sub_inv h1' h2']
        congr 1
        ring
      rw [hdiff, norm_div, norm_mul, ← hζim]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hqim' hkim)
        (mul_le_mul h1 h2 hkim.le (norm_nonneg _))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) hbound ?_
    have h0 : Tendsto (fun k => ‖ζ (a k) - ζ α‖) l (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hζt
    have hden : Tendsto (fun k => (ζ α).im * (z.im / √(a k))) l
        (𝓝 ((ζ α).im * (z.im / √α))) :=
      (tendsto_const_nhds.div hsqrt (Real.sqrt_pos.2 hα).ne').const_mul _
    simpa using (h0.div hden
      (mul_pos hqim' (div_pos hz (Real.sqrt_pos.2 hα))).ne').const_mul C
  -- the deterministic limit
  set S : K → ℂ := fun k => (p k / (√(a k) : ℝ) - 1) / z with hS
  have hSt : Tendsto (fun k => ‖S k - (q / (√α : ℝ) - 1) / z‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (((hpt.div hsqrtC hαC).sub_const 1).div_const z)
  -- the fluctuations
  have hinvN : Tendsto (fun k => ((Fintype.card (n k) : ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hsq1 : Tendsto (fun k => √(1 / Fintype.card (n k))) l (𝓝 0) := by
    simpa [one_div] using hinvN.sqrt
  have hsq2 : Tendsto (fun k => √((2 + κ) * (Fintype.card (m k) + Fintype.card (n k))) /
      Fintype.card (n k)) l (𝓝 0) := by
    have h : Tendsto (fun k => √((2 + κ) * (a k + 1) * (Fintype.card (n k) : ℝ)⁻¹)) l
        (𝓝 0) := by
      simpa using (((hratio.add_const 1).const_mul (2 + κ)).mul hinvN).sqrt
    refine h.congr' ?_
    filter_upwards [hev] with k ⟨_, _, _⟩
    have hn : (0 : ℝ) < Fintype.card (n k) := by exact_mod_cast Fintype.card_pos
    rw [show (2 + κ) * (a k + 1) * (Fintype.card (n k) : ℝ)⁻¹ =
        (2 + κ) * (Fintype.card (m k) + Fintype.card (n k)) / (Fintype.card (n k) : ℝ) ^ 2 by
      simp only [ha]
      field_simp,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn.le]
  set B : K → ℝ := fun k => (1 + ‖p k‖ / (-((p k)⁻¹).im)) * (1 + a k / z.im) * ‖w‖⁻¹ *
    ((w.im ^ 2)⁻¹ * (√(1 / Fintype.card (n k)) +
      (√((2 + κ) * (Fintype.card (m k) + Fintype.card (n k))) / w.im + w.im⁻¹) /
        Fintype.card (n k))) with hB
  have hBt : Tendsto B l (𝓝 0) := by
    have hq0 : q ≠ 0 := fun h => by simp [h] at hq
    have hqinv : -(q⁻¹).im ≠ 0 := by
      rw [inv_im, neg_div, neg_neg]
      exact (div_pos hqim (normSq_pos.2 hq0)).ne'
    have hC : Tendsto (fun k => 1 + ‖p k‖ / (-((p k)⁻¹).im)) l
        (𝓝 (1 + ‖q‖ / (-(q⁻¹).im))) :=
      (hpt.norm.div ((continuous_im.tendsto _).comp (hpt.inv₀ hq0)).neg hqinv).const_add 1
    have herr : Tendsto (fun k => √(1 / Fintype.card (n k)) +
        (√((2 + κ) * (Fintype.card (m k) + Fintype.card (n k))) / w.im + w.im⁻¹) /
          Fintype.card (n k)) l (𝓝 0) := by
      have h := hsq1.add ((hsq2.div_const w.im).add (hinvN.const_mul w.im⁻¹))
      simp only [zero_div, mul_zero, add_zero] at h
      refine h.congr fun k => ?_
      ring
    have h := ((hC.mul ((hratio.div_const z.im).const_add 1)).mul_const ‖w‖⁻¹).mul
      (herr.const_mul (w.im ^ 2)⁻¹)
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
        ‖∫ t, f t ∂empiricalMeasure (isHermitian_smul_mul_transpose_ofReal
            ((Fintype.card (n k) : ℝ)⁻¹) y).eigenvalues - ∫ t, f t ∂marchenkoPastur α‖
      ∂(Measure.pi (ν k))) l (𝓝 0) := by
  have := isProbabilityMeasure_marchenkoPastur hα
  -- only the nonempty matrices, which are eventually all of them, matter
  refine (tendsto_comap'_iff
    (i := ((↑) : {k // Nonempty (m k) ∧ Nonempty (n k)} → K)) ?_).1 ?_
  · rw [Subtype.range_coe_subtype]
    filter_upwards [hratio.eventually (lt_mem_nhds hα)] with k hk
    refine ⟨Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h => ?_),
      Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h => ?_)⟩ <;> simp [h] at hk
  have hm' : ∀ k : {k // Nonempty (m k) ∧ Nonempty (n k)}, Nonempty (m k) := fun k => k.2.1
  have hn' : ∀ k : {k // Nonempty (m k) ∧ Nonempty (n k)}, Nonempty (n k) := fun k => k.2.2
  have hμ : ∀ k, Measurable fun y : m k × n k → ℝ => empiricalMeasure
      (isHermitian_smul_mul_transpose_ofReal ((Fintype.card (n k) : ℝ)⁻¹) y).eigenvalues :=
    fun k => measurable_empiricalMeasure.comp (Measurable.of_eval <|
      Matrix.IsHermitian.measurable_eigenvalues
        (A := fun y : m k × n k → ℝ => (((Fintype.card (n k) : ℝ)⁻¹ : ℝ) : ℂ) •
          (Matrix.of (fun i j => (y (i, j) : ℂ)) * (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ))
        (fun y => isHermitian_smul_mul_transpose_ofReal _ y) fun i j => by
          change Measurable fun y : m k × n k → ℝ =>
            (((Fintype.card (n k) : ℝ)⁻¹ : ℝ) : ℂ) * ∑ l, (y (i, l) : ℂ) * (y (j, l) : ℂ)
          refine measurable_const.mul (Finset.measurable_sum Finset.univ fun l _ => ?_)
          exact (measurable_ofReal.comp (measurable_pi_apply (i, l))).mul
            (measurable_ofReal.comp (measurable_pi_apply (j, l))))
  refine tendsto_integral_norm_integral_sub_of_resolventTransform
    (l := l.comap ((↑) : {k // Nonempty (m k) ∧ Nonempty (n k)} → K))
    (Ω := fun k => m k.1 × n k.1 → ℝ) (P := fun k => Measure.pi (ν k.1))
    (μ := fun k y => empiricalMeasure (isHermitian_smul_mul_transpose_ofReal
      ((Fintype.card (n k.1) : ℝ)⁻¹) y).eigenvalues)
    (fun k => hμ k.1) (fun z hz => ?_) hf hC
  refine (tendsto_integral_norm_trace_wishart_resolvent_sub
    (m := fun k : {k // Nonempty (m k) ∧ Nonempty (n k)} => m k) (n := fun k => n k.1)
    (fun k => h1 k.1) (fun k => h2 k.1) (fun k => h4 k.1) hκ (fun k => hmom k.1) hα
    (hN.comp tendsto_comap) (hratio.comp tendsto_comap) hz).congr fun k =>
    integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hne : ∀ i, (((isHermitian_smul_mul_transpose_ofReal ((Fintype.card (n k.1) : ℝ)⁻¹)
      y).eigenvalues i : ℝ) : ℂ) ≠ z := fun i h => hz.ne (by rw [← h, ofReal_im])
  dsimp only
  rw [(isHermitian_smul_mul_transpose_ofReal _ y).resolventTransform_eigenvalues_eq_trace_inv
    hne, ofReal_inv, ofReal_natCast]

end ProbabilityTheory
