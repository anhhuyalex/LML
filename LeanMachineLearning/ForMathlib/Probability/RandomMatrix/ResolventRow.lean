/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiCompInjective
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixInverse
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.CavityResolvent
public import Mathlib.Data.Finset.Sym
public import Mathlib.Logic.Equiv.Option

/-!
# The diagonal entries of the resolvent of a random matrix with a variance profile

Let `x` be a family of independent real variables indexed by the unordered pairs of indices, `s` a
profile of real numbers on the same pairs, and `W = (s_{ij} x_{ij})` the real symmetric matrix they
define. Put `R = (W - z)⁻¹` with `η = Im z > 0`. If in row `k` the off-diagonal variables are
centred, of unit variance, with fourth moment at most `3 + κ`, the diagonal variable has second
moment at most `τ`, and `|s_{kj}| ≤ σ`, then

`E |R_kk - (-z - ∑_j s_{kj}² R_jj)⁻¹| ≤ η⁻² (σ √τ + σ² (√((2 + κ) N) / η + 1 / η))`

(`ProbabilityTheory.integral_norm_resolvent_apply_sub_le`). No common distribution is assumed.

Wigner matrices are the constant profile `σ = N^(-1/2)`; a block profile gives the linearisation
of a sample covariance matrix, hence the Marchenko–Pastur law.

The proof applies the Schur complement to row `k`. The minor is independent of the row, so the
cavity estimate `integral_norm_cavity_resolvent_sub_le` applies for every value of the minor, and
removing a row changes a weighted trace of the resolvent by at most `σ² / η`.
-/

@[expose] public section

open MeasureTheory Matrix Complex Filter

namespace ProbabilityTheory

/-- The matrix of a family of self-adjoint values indexed by unordered pairs is Hermitian. -/
theorem isHermitian_of_sym2 {m α : Type*} [Star α] (y : Sym2 m → α) (hy : ∀ e, star (y e) = y e) :
    (Matrix.of fun i j => y s(i, j)).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [hy, Sym2.eq_swap]

/-- The entries of the resolvent of a matrix read off from rescaled coordinates of `y` are
measurable in `y`. -/
theorem measurable_resolvent_coord_apply {m E : Type*} [Fintype m] [DecidableEq m]
    (f : m → m → E) (c : m → m → ℝ) (z : ℂ) (i j : m) :
    Measurable fun y : E → ℝ =>
      (Matrix.of (fun a b => ((c a b * y (f a b) : ℝ) : ℂ)) - z • 1)⁻¹ i j := by
  refine (Matrix.measurable_nonsing_inv.comp
    (Measurable.of_eval_matrix _ fun a b => ?_)).eval_matrix
  simp only [Matrix.sub_apply, Matrix.of_apply]
  fun_prop

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {z : ℂ} {ν : Sym2 ι → Measure ℝ}
  [∀ e, IsProbabilityMeasure (ν e)]

/-- **The diagonal entries of the resolvent**: `R k k` is close in `L¹` to
`(-z - ∑_j s_{kj}² R_jj)⁻¹`, where `R = (W - z)⁻¹` and `W = (s_{ij} x_{ij})`. Only the variables
and the profile in row `k` are constrained. -/
theorem integral_norm_resolvent_apply_sub_le (hz : 0 < z.im) (k : ι)
    (h1 : ∀ j, j ≠ k → ∫ y, y ∂ν s(k, j) = 0)
    (h2 : ∀ j, j ≠ k → ∫ y, y ^ 2 ∂ν s(k, j) = 1)
    (h4 : ∀ j, j ≠ k → MemLp (fun y => y) 4 (ν s(k, j)))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ j, j ≠ k → ∫ y, y ^ 4 ∂ν s(k, j) ≤ 3 + κ)
    (hdiag : MemLp (fun y => y) 2 (ν s(k, k)))
    {τ : ℝ} (hτ : ∫ y, y ^ 2 ∂ν s(k, k) ≤ τ)
    (s : Sym2 ι → ℝ) {σ : ℝ} (hs : ∀ j, |s s(k, j)| ≤ σ) :
    ∫ x : Sym2 ι → ℝ, ‖(Matrix.of (fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹ k k -
        (-z - ∑ j, (s s(k, j) : ℂ) ^ 2 *
          (Matrix.of (fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹ j j)⁻¹‖
        ∂(Measure.pi ν) ≤
      (z.im ^ 2)⁻¹ * (σ * √τ +
        σ ^ 2 * (√((2 + κ) * Fintype.card ι) / z.im + z.im⁻¹)) := by
  classical
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans (hs k)
  have hsq : ∀ j, s s(k, j) ^ 2 ≤ σ ^ 2 := fun j =>
    sq_le_sq' (abs_le.1 (hs j)).1 (abs_le.1 (hs j)).2
  -- the matrix, and the splitting of the indices into row `k` and the other rows
  set W : (Sym2 ι → ℝ) → Matrix ι ι ℂ :=
    fun x => Matrix.of fun i j => ((s s(i, j) * x s(i, j) : ℝ) : ℂ) with hW
  change ∫ x, ‖(W x - z • 1)⁻¹ k k -
      (-z - ∑ j, (s s(k, j) : ℂ) ^ 2 * (W x - z • 1)⁻¹ j j)⁻¹‖ ∂(Measure.pi ν) ≤ _
  have hWh : ∀ x, (W x).IsHermitian := fun x =>
    isHermitian_of_sym2 (fun e => ((s e * x e : ℝ) : ℂ)) fun _ => conj_ofReal _
  set α := {j : ι // j ≠ k}
  set e : α ⊕ Unit ≃ ι :=
    (Equiv.optionEquivSumPUnit α).symm.trans (Equiv.optionSubtypeNe k) with he
  set φ : α → Sym2 ι := fun a => s(k, (a : ι)) with hφdef
  have hφ : Function.Injective φ := fun a b h => Subtype.ext (Sym2.congr_right.1 h)
  have hrest : ∀ i j : α, s((i : ι), (j : ι)) ∉ Set.range φ := by
    rintro i j ⟨a, ha⟩
    have hk : k ∈ s((i : ι), (j : ι)) := ha ▸ Sym2.mem_mk_left k (a : ι)
    rcases Sym2.mem_iff.1 hk with h | h
    exacts [i.2 h.symm, j.2 h.symm]
  -- the minor, as a function of the entries outside row `k`
  set B' : ({b // b ∉ Set.range φ} → ℝ) → Matrix α α ℂ := fun y =>
    Matrix.of fun i j =>
      ((s s((i : ι), (j : ι)) * y ⟨s((i : ι), (j : ι)), hrest i j⟩ : ℝ) : ℂ) with hB'
  set B : (Sym2 ι → ℝ) → Matrix α α ℂ := fun x => B' fun b => x b.1 with hB
  have hBh : ∀ y, (B' y).IsHermitian := fun y =>
    Matrix.IsHermitian.ext fun i j => by
      simp only [hB', Matrix.of_apply, star_def, conj_ofReal, Sym2.eq_swap]
  set v : (Sym2 ι → ℝ) → α → ℂ := fun x a => ((s (φ a) * x (φ a) : ℝ) : ℂ) with hv
  have hstar : ∀ x, star (v x) = v x := fun x => funext fun a => conj_ofReal _
  have hblock : ∀ x, (W x).submatrix e e = Matrix.fromBlocks (B x) (replicateCol Unit (v x))
      (replicateRow Unit (v x)) (of fun _ _ => ((s s(k, k) * x s(k, k) : ℝ) : ℂ)) := by
    intro x
    ext (i | i) (j | j)
    · rfl
    · change ((s s((i : ι), k) * x s((i : ι), k) : ℝ) : ℂ) =
        ((s s(k, (i : ι)) * x s(k, (i : ι)) : ℝ) : ℂ)
      rw [Sym2.eq_swap]
    · rfl
    · rfl
  have hsub : ∀ x, ((W x).submatrix e e - z • 1)⁻¹ = ((W x - z • 1)⁻¹).submatrix e e := by
    intro x
    rw [← inv_submatrix_equiv]
    congr 1
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  -- the Schur complement
  set X : (Sym2 ι → ℝ) → ℂ := fun x =>
    ((s s(k, k) * x s(k, k) : ℝ) : ℂ) - z - v x ⬝ᵥ (B x - z • 1)⁻¹ *ᵥ v x with hX
  have hcorner : ∀ x, (W x - z • 1)⁻¹ k k = (X x)⁻¹ := by
    intro x
    have h := (hBh fun b => x b.1).inv_fromBlocks_sub_smul_one_apply_inr hz (hstar x)
      (s s(k, k) * x s(k, k))
    rw [← hblock x, hsub x] at h
    exact h
  -- removing row `k` changes the weighted trace by at most `σ² / η`
  have htrace : ∀ x, ‖∑ j, (s s(k, j) : ℂ) ^ 2 * (W x - z • 1)⁻¹ j j -
      ∑ a : α, (s s(k, (a : ι)) : ℂ) ^ 2 * (B x - z • 1)⁻¹ a a‖ ≤ σ ^ 2 / z.im := by
    intro x
    refine (hWh x).norm_sum_mul_inv_apply_sub_le hz k
      (w := fun j => (s s(k, j) : ℂ) ^ 2) fun j => ?_
    rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
    exact hsq j
  -- the quantities of the cavity estimate, as functions of row `k` and of the other entries
  have hkk : s(k, k) ∉ Set.range φ := fun ⟨a, ha⟩ => a.2 (Sym2.congr_right.1 ha)
  set d : ({b // b ∉ Set.range φ} → ℝ) → ℝ := fun y => s s(k, k) * y ⟨s(k, k), hkk⟩ with hd
  set m' : ({b // b ∉ Set.range φ} → ℝ) → ℂ := fun y =>
    -z - ∑ a, (s (φ a) : ℂ) ^ 2 * (B' y - z • 1)⁻¹ a a with hm'
  set w : (α → ℝ) → α → ℂ := fun x a => ((s (φ a) * x a : ℝ) : ℂ) with hw
  have hwstar : ∀ x, star (w x) = w x := fun x => funext fun a => conj_ofReal _
  set H : (α → ℝ) × ({b // b ∉ Set.range φ} → ℝ) → ℝ := fun q =>
    ‖((d q.2 : ℂ) - z - w q.1 ⬝ᵥ (B' q.2 - z • 1)⁻¹ *ᵥ w q.1)⁻¹ - (m' q.2)⁻¹‖ with hH
  have hm'η : ∀ y, z.im ≤ ‖m' y‖ := fun y => by
    have h := (hBh y).le_norm_neg_sub_sum_mul_inv_apply hz (w := fun a => s (φ a) ^ 2)
      fun a => sq_nonneg _
    simpa only [ofReal_pow] using h
  have hXη : ∀ q : (α → ℝ) × ({b // b ∉ Set.range φ} → ℝ),
      z.im ≤ ‖(d q.2 : ℂ) - z - w q.1 ⬝ᵥ (B' q.2 - z • 1)⁻¹ *ᵥ w q.1‖ := fun q =>
    le_trans (le_mul_of_one_le_right hz.le (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => sq_nonneg _)))
      ((hBh q.2).le_norm_bordered_schur hz (hwstar q.1) _)
  -- measurability and integrability
  have hentryB : ∀ i j, Measurable fun y => (B' y - z • 1)⁻¹ i j := fun i j =>
    measurable_resolvent_coord_apply
      (fun a b : α => (⟨s((a : ι), (b : ι)), hrest a b⟩ : {e // e ∉ Set.range φ}))
      (fun a b : α => s s((a : ι), (b : ι))) z i j
  have hHm : Measurable H := by
    have hBm : ∀ i j, Measurable fun q : (α → ℝ) × ({b // b ∉ Set.range φ} → ℝ) =>
        (B' q.2 - z • 1)⁻¹ i j := fun i j => (hentryB i j).comp measurable_snd
    simp only [hH, hd, hm', hw, dotProduct, mulVec]
    fun_prop
  set μ₁ := Measure.pi fun a => ν (φ a) with hμ₁
  set μ₂ := Measure.pi fun b : {b // b ∉ Set.range φ} => ν b.1 with hμ₂
  have hHi : Integrable H (μ₁.prod μ₂) := by
    refine Integrable.of_bound hHm.aestronglyMeasurable (z.im⁻¹ + z.im⁻¹)
      (Eventually.of_forall fun q => ?_)
    rw [hH, norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_inv]
    exacts [inv_anti₀ hz (hXη q), inv_anti₀ hz (hm'η q.2)]
  -- the diagonal entry
  have hdLp : MemLp (fun y : {b // b ∉ Set.range φ} → ℝ => y ⟨s(k, k), hkk⟩) 2 μ₂ :=
    memLp_eval_pi _ hdiag
  have hdi : Integrable (fun y => |d y|) μ₂ :=
    ((hdLp.integrable (by norm_num)).const_mul _).abs
  have hd1 : ∫ y, |d y| ∂μ₂ ≤ σ * √τ := by
    have h : ∫ y : {b // b ∉ Set.range φ} → ℝ, |y ⟨s(k, k), hkk⟩| ∂μ₂ ≤ √τ := by
      refine Real.le_sqrt_of_sq_le ?_
      refine (MeasureTheory.sq_integral_le_integral_sq (by fun_prop)
        (by simpa only [sq_abs] using hdLp.integrable_sq)).trans ?_
      simp only [sq_abs]
      rw [hμ₂, integral_comp_eval (μ := fun b : {b // b ∉ Set.range φ} => ν b.1)
        (i := ⟨s(k, k), hkk⟩) (f := fun y => y ^ 2) (by fun_prop)]
      exact hτ
    simp only [hd, abs_mul, integral_const_mul]
    exact mul_le_mul (hs k) h (integral_nonneg fun _ => abs_nonneg _) hσ0
  -- the cavity estimate, the minor being fixed
  set K : ℝ := σ ^ 2 * (√((2 + κ) * Fintype.card ι) / z.im) with hK
  have hsec : ∀ y, ∫ x, H (x, y) ∂μ₁ ≤ (z.im ^ 2)⁻¹ * (|d y| + K) := by
    intro y
    have h := integral_norm_cavity_resolvent_sub_le (hBh y) hz (ν := fun a => ν (φ a))
      (fun a => h1 _ a.2) (fun a => h2 _ a.2) (fun a => h4 _ a.2) hκ (fun a => hmom _ a.2)
      (fun a => s (φ a)) (d y)
    have hentry : ∀ x : α → ℝ, (fromBlocks (B' y) (replicateCol Unit (w x))
        (replicateRow Unit (w x)) (of fun _ _ => (d y : ℂ)) - z • 1)⁻¹ (Sum.inr ())
          (Sum.inr ()) = ((d y : ℂ) - z - w x ⬝ᵥ (B' y - z • 1)⁻¹ *ᵥ w x)⁻¹ := fun x =>
      (hBh y).inv_fromBlocks_sub_smul_one_apply_inr hz (hwstar x) _
    simp only [hw] at hentry
    simp only [hentry] at h
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _)
      (inv_nonneg.2 (sq_nonneg _)))
    have hfrob : ∑ a, ∑ b, (s (φ a) * s (φ b)) ^ 2 * ‖(B' y - z • 1)⁻¹ a b‖ ^ 2 ≤
        σ ^ 4 * (Fintype.card ι * (z.im⁻¹) ^ 2) := by
      have hle : ∀ a b, (s (φ a) * s (φ b)) ^ 2 * ‖(B' y - z • 1)⁻¹ a b‖ ^ 2 ≤
          σ ^ 4 * ‖(B' y - z • 1)⁻¹ a b‖ ^ 2 := fun a b => by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [mul_pow, show σ ^ 4 = σ ^ 2 * σ ^ 2 by ring]
        exact mul_le_mul (hsq a) (hsq b) (sq_nonneg _) (sq_nonneg _)
      refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hle a b).trans ?_
      simp only [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hσ0 _)
      rw [Finset.sum_comm]
      refine ((hBh y).sum_norm_sq_inv_le hz.ne').trans
        (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact_mod_cast Fintype.card_subtype_le fun j => j ≠ k
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfrob (by linarith))).trans_eq ?_
    have hc : (2 + κ) * (σ ^ 4 * (Fintype.card ι * (z.im⁻¹) ^ 2)) =
        (σ ^ 2 * z.im⁻¹) ^ 2 * ((2 + κ) * Fintype.card ι) := by ring
    rw [hc, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (sq_nonneg _) (inv_nonneg.2 hz.le)), hK, mul_assoc,
      inv_mul_eq_div]
  have hHint : ∫ q, H q ∂(μ₁.prod μ₂) ≤ (z.im ^ 2)⁻¹ * (σ * √τ + K) := by
    have hrhs : Integrable (fun y => |d y| + K) μ₂ := hdi.add (integrable_const _)
    rw [integral_prod_symm _ hHi]
    refine (integral_mono hHi.integral_prod_right (hrhs.const_mul _) hsec).trans ?_
    rw [integral_const_mul, integral_add hdi (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hd1 _) (inv_nonneg.2 (sq_nonneg _))
  -- assemble: undo the splitting of the variables and put row `k` back into the trace
  have hT : MeasurePreserving (fun x : Sym2 ι → ℝ =>
      (fun a => x (φ a), fun b : {b // b ∉ Set.range φ} => x b.1)) (Measure.pi ν) (μ₁.prod μ₂) :=
    measurePreserving_pi_comp_prod_compl ν hφ
  have hHTi : Integrable (fun x : Sym2 ι → ℝ => H (fun a => x (φ a), fun b => x b.1))
      (Measure.pi ν) := hT.integrable_comp_of_integrable hHi
  have hHT : ∫ x : Sym2 ι → ℝ, H (fun a => x (φ a), fun b => x b.1) ∂(Measure.pi ν) =
      ∫ q, H q ∂(μ₁.prod μ₂) := by
    rw [← hT.map_eq, integral_map hT.measurable.aemeasurable hHm.aestronglyMeasurable]
  have hbound : ∀ x, ‖(W x - z • 1)⁻¹ k k -
      (-z - ∑ j, (s s(k, j) : ℂ) ^ 2 * (W x - z • 1)⁻¹ j j)⁻¹‖ ≤
      H (fun a => x (φ a), fun b => x b.1) + (z.im ^ 2)⁻¹ * (σ ^ 2 / z.im) := by
    intro x
    set y : {b // b ∉ Set.range φ} → ℝ := fun b => x b.1 with hy
    have hcx : (W x - z • 1)⁻¹ k k =
        ((d y : ℂ) - z - w (fun a => x (φ a)) ⬝ᵥ (B' y - z • 1)⁻¹ *ᵥ w fun a => x (φ a))⁻¹ :=
      hcorner x
    have hmη : z.im ≤ ‖-z - ∑ j, (s s(k, j) : ℂ) ^ 2 * (W x - z • 1)⁻¹ j j‖ := by
      have h := (hWh x).le_norm_neg_sub_sum_mul_inv_apply hz (w := fun j => s s(k, j) ^ 2)
        fun j => sq_nonneg _
      simpa only [ofReal_pow] using h
    rw [hcx]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (m' y)⁻¹ _).trans
      (add_le_add le_rfl ((norm_inv_sub_inv_le_of_le hz (hm'η y) hmη).trans
        (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _)))))
    rw [hm', sub_sub_sub_cancel_left]
    exact htrace x
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hHTi.add (integrable_const _)) (Eventually.of_forall hbound)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hHTi (integrable_const _), hHT]
  simp only [integral_const, probReal_univ, one_smul]
  refine (add_le_add_left hHint _).trans_eq ?_
  rw [hK]
  ring

end ProbabilityTheory
