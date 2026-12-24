/-
Copyright (c) 2026 the LeanMachineLearning contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMachineLearning contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# The Frobenius norm of a 2-positive map is attained on positive semidefinite matrices

A linear map `T` between matrix algebras is *2-positive* if applying it to the four blocks of a
positive semidefinite block matrix gives a positive semidefinite matrix. Here `|M| = √(Mᴴ M)`.

## Main results

* `Matrix.norm_sq_apply_le_of_twoPositive`: `‖T M‖² ≤ (‖T |Mᴴ|‖² + ‖T |M|‖²) / 2` in the
  Frobenius norm.
* `Matrix.exists_posSemidef_norm_one_forall_norm_apply_le`: the norm of `T` with respect to the
  Frobenius norm is attained at a positive semidefinite matrix of norm one.
* `Matrix.posSemidef_fromBlocks_integral_mul_mul_conjTranspose`: the map
  `M ↦ ∫ G M Gᴴ` is 2-positive.

## References

* B. Loureiro, *Statistical physics of two-layer neural networks* (HDR), Lemma 4.2.2, quoting
  E. Troiani et al. (2025). The source states it for the stability operator `M ↦ 𝔼 [G M Gᵀ]` of
  state evolution; the statement and the block matrix proof here are for any 2-positive map.
-/

public section

open MeasureTheory
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

/-- The square of the Frobenius norm is the trace of `Aᴴ A`. -/
private lemma norm_sq_eq_re_trace (A : Matrix m n 𝕜) : ‖A‖ ^ 2 = RCLike.re (Aᴴ * A).trace := by
  have h : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
    exact Real.sq_sqrt (by positivity)
  rw [h, Finset.sum_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum, RCLike.star_def,
    RCLike.conj_mul]
  norm_cast

open scoped Classical in
/-- `|M|` has the Frobenius norm of `M`. -/
private lemma norm_abs_eq (M : Matrix m m 𝕜) : ‖CFC.abs M‖ = ‖M‖ := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have h : (CFC.abs M)ᴴ = CFC.abs M := (nonneg_iff_posSemidef.1 (CFC.abs_nonneg M)).isHermitian
  rw [norm_sq_eq_re_trace, norm_sq_eq_re_trace, h, CFC.abs_mul_abs, star_eq_conjTranspose]

open scoped Classical in
/-- **The block matrices `[|Mᴴ|, ±M; ±Mᴴ, |M|]` are positive semidefinite**: they are
`|W| ± W` for the Hermitian matrix `W = [0, M; Mᴴ, 0]`. -/
private lemma posSemidef_fromBlocks_abs (M : Matrix m m 𝕜) :
    (fromBlocks (CFC.abs Mᴴ) M Mᴴ (CFC.abs M)).PosSemidef ∧
      (fromBlocks (CFC.abs Mᴴ) (-M) (-Mᴴ) (CFC.abs M)).PosSemidef := by
  classical
  set W : Matrix (m ⊕ m) (m ⊕ m) 𝕜 := fromBlocks 0 M Mᴴ 0 with hW
  have hWh : Wᴴ = W := by
    simp [hW, fromBlocks_conjTranspose]
  have hWsa : IsSelfAdjoint W := hWh
  set D : Matrix (m ⊕ m) (m ⊕ m) 𝕜 := fromBlocks (CFC.abs Mᴴ) 0 0 (CFC.abs M) with hD
  have hD0 : 0 ≤ D := by
    set F : Matrix (m ⊕ m) (m ⊕ m) 𝕜 :=
      fromBlocks (CFC.sqrt (CFC.abs Mᴴ)) 0 0 (CFC.sqrt (CFC.abs M)) with hF
    have hsq (N : Matrix m m 𝕜) :
        (CFC.sqrt (CFC.abs N))ᴴ * CFC.sqrt (CFC.abs N) = CFC.abs N := by
      have h : (CFC.sqrt (CFC.abs N))ᴴ = CFC.sqrt (CFC.abs N) :=
        (nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)).isHermitian
      rw [h, CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg N)]
    have hDF : D = Fᴴ * F := by
      simp [hF, hD, fromBlocks_conjTranspose, fromBlocks_multiply, hsq]
    rw [hDF]
    exact nonneg_iff_posSemidef.2 (posSemidef_conjTranspose_mul_self F)
  have habs : CFC.abs W = D := by
    refine CFC.sqrt_unique ?_ hD0
    rw [star_eq_conjTranspose, hWh, hD, hW, fromBlocks_multiply, fromBlocks_multiply]
    simp [CFC.abs_mul_abs, star_eq_conjTranspose]
  have hadd (V : Matrix (m ⊕ m) (m ⊕ m) 𝕜) (hV : IsSelfAdjoint V) :
      (CFC.abs V + V).PosSemidef := by
    rw [CFC.abs_add_self V hV]
    exact nonneg_iff_posSemidef.1 (nsmul_nonneg (CFC.posPart_nonneg V) 2)
  constructor
  · have h := hadd W hWsa
    rwa [habs, hD, hW, fromBlocks_add, add_zero, zero_add, zero_add, add_zero] at h
  · have h := hadd (-W) hWsa.neg
    rwa [CFC.abs_neg, habs, hD, hW, fromBlocks_neg, fromBlocks_add, neg_zero, add_zero, zero_add,
      zero_add, add_zero] at h

variable {T : Matrix m m 𝕜 →ₗ[ℝ] Matrix n n 𝕜}

open scoped Classical in
/-- **A 2-positive map is controlled by its values on absolute values**:
`‖T M‖² ≤ (‖T |Mᴴ|‖² + ‖T |M|‖²) / 2` in the Frobenius norm. -/
theorem norm_sq_apply_le_of_twoPositive
    (hT : ∀ A B C D, (fromBlocks A B C D).PosSemidef →
      (fromBlocks (T A) (T B) (T C) (T D)).PosSemidef) (M : Matrix m m 𝕜) :
    ‖T M‖ ^ 2 ≤ (‖T (CFC.abs Mᴴ)‖ ^ 2 + ‖T (CFC.abs M)‖ ^ 2) / 2 := by
  classical
  have hP := hT _ _ _ _ (posSemidef_fromBlocks_abs M).1
  have hQ := hT _ _ _ _ (posSemidef_fromBlocks_abs M).2
  have hher := isHermitian_fromBlocks_iff.1 hP.isHermitian
  obtain ⟨h1, h2, -, h4⟩ := hher
  rw [map_neg, map_neg, ← h2] at hQ
  rw [← h2] at hP
  have htr := (RCLike.nonneg_iff.1 (hP.trace_mul_nonneg hQ)).1
  have hsq {Y : Matrix n n 𝕜} (hY : Yᴴ = Y) : RCLike.re (Y * Y).trace = ‖Y‖ ^ 2 := by
    rw [norm_sq_eq_re_trace, hY]
  have hX : RCLike.re (T M * (T M)ᴴ).trace = ‖T M‖ ^ 2 := by
    rw [trace_mul_comm, norm_sq_eq_re_trace]
  rw [fromBlocks_multiply, trace_fromBlocks, Matrix.mul_neg, Matrix.mul_neg, trace_add,
    trace_add, trace_neg, trace_neg, map_add, map_add, map_add, map_neg, map_neg, hsq h1, hsq h4,
    hX, ← norm_sq_eq_re_trace] at htr
  linarith

open scoped Classical in
/-- **The norm of a 2-positive map is attained on positive semidefinite matrices**: some positive
semidefinite `P` of Frobenius norm one satisfies `‖T M‖ ≤ ‖T P‖ ‖M‖` for every `M`. -/
theorem exists_posSemidef_norm_one_forall_norm_apply_le [Nonempty m]
    (hT : ∀ A B C D, (fromBlocks A B C D).PosSemidef →
      (fromBlocks (T A) (T B) (T C) (T D)).PosSemidef) :
    ∃ P : Matrix m m 𝕜, P.PosSemidef ∧ ‖P‖ = 1 ∧ ∀ M, ‖T M‖ ≤ ‖T P‖ * ‖M‖ := by
  classical
  have : ProperSpace (Matrix m m 𝕜) := FiniteDimensional.proper ℝ _
  set K := {P : Matrix m m 𝕜 | P.PosSemidef} ∩ Metric.sphere 0 1 with hK
  have hKc : IsCompact K :=
    (isCompact_sphere _ _).inter_left (isClosed_setOfPred_posSemidef (n := m) (R := 𝕜))
  -- every nonzero matrix gives a member of `K` after normalizing its absolute value
  have hnormalize (N : Matrix m m 𝕜) (hN : ‖N‖ ≠ 0) : ‖N‖⁻¹ • CFC.abs N ∈ K := by
    refine ⟨nonneg_iff_posSemidef.1 (smul_nonneg (by positivity) (CFC.abs_nonneg N)), ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, norm_abs_eq,
      inv_mul_cancel₀ hN]
  have hne : K.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty m›
    have h1 : ‖(1 : Matrix m m 𝕜)‖ ≠ 0 := norm_ne_zero_iff.2 one_ne_zero
    exact ⟨_, hnormalize 1 h1⟩
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  obtain ⟨P, hP, hmax⟩ := hKc.exists_isMaxOn hne hTc.norm.continuousOn
  refine ⟨P, hP.1, mem_sphere_zero_iff_norm.1 hP.2, fun M => ?_⟩
  have habs (N : Matrix m m 𝕜) : ‖T (CFC.abs N)‖ ≤ ‖T P‖ * ‖N‖ := by
    rcases eq_or_ne ‖N‖ 0 with h0 | h0
    · rw [norm_eq_zero.1 h0, CFC.abs_zero, map_zero, norm_zero, norm_zero, mul_zero]
    have h : ‖T (‖N‖⁻¹ • CFC.abs N)‖ ≤ ‖T P‖ := hmax (hnormalize N h0)
    rwa [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀
      (lt_of_le_of_ne (norm_nonneg _) h0.symm), mul_comm] at h
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  refine (norm_sq_apply_le_of_twoPositive hT M).trans ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (habs Mᴴ) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (habs M) 2
  rw [frobenius_norm_conjTranspose] at h1
  linarith

omit [Fintype n] in
/-- **The map `M ↦ ∫ G M Gᴴ` is 2-positive.** This covers the stability operator of state
evolution, `M ↦ 𝔼 [G(Y) M G(Y)ᵀ]`. -/
theorem posSemidef_fromBlocks_integral_mul_mul_conjTranspose [Finite n] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (G : Ω → Matrix n m 𝕜)
    (hint : ∀ (A : Matrix m m 𝕜) i j, Integrable (fun ω => (G ω * A * (G ω)ᴴ) i j) μ)
    {A B C D : Matrix m m 𝕜} (h : (fromBlocks A B C D).PosSemidef) :
    (fromBlocks (of fun i j => ∫ ω, (G ω * A * (G ω)ᴴ) i j ∂μ)
      (of fun i j => ∫ ω, (G ω * B * (G ω)ᴴ) i j ∂μ)
      (of fun i j => ∫ ω, (G ω * C * (G ω)ᴴ) i j ∂μ)
      (of fun i j => ∫ ω, (G ω * D * (G ω)ᴴ) i j ∂μ)).PosSemidef := by
  have := Fintype.ofFinite n
  set F : Ω → Matrix (n ⊕ n) (n ⊕ n) 𝕜 := fun ω =>
    fromBlocks (G ω * A * (G ω)ᴴ) (G ω * B * (G ω)ᴴ) (G ω * C * (G ω)ᴴ) (G ω * D * (G ω)ᴴ)
  have hF (ω : Ω) : (F ω).PosSemidef := by
    have := h.mul_mul_conjTranspose_same (fromBlocks (G ω) 0 0 (G ω))
    simpa [F, fromBlocks_conjTranspose, fromBlocks_multiply] using this
  have hFint : ∀ i j, Integrable (fun ω => F ω i j) μ := by
    rintro (i | i) (j | j) <;> exact hint _ i j
  have := TauCeti.posSemidef_integral (ae_of_all μ hF) hFint
  convert this using 1
  ext (i | i) (j | j) <;> rfl

end Matrix
