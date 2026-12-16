/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.ReciprocalIteration
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.BorderedResolvent
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiCompInjective
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.InvSubInv
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ParametrizedL2
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixInverse
public import LeanMachineLearning.ForMathlib.Probability.Moments.QuadraticFormVariance
public import Mathlib.Data.Finset.Sym
public import Mathlib.Logic.Equiv.Option

/-!
# The resolvent of a Wigner matrix converges (Zdeborová–Krzakala, Section 3.3)

Let `x` be a family of independent real variables indexed by the unordered pairs of indices, and
`W = (σ x_{ij})` the real symmetric matrix they define. Off the diagonal the variables are centred,
of unit variance and with fourth moment at most `3 + κ`; on the diagonal their second moment is at
most `τ`. No common distribution is assumed. Put `R = (W - z)⁻¹` with `η = Im z > 0`.

* Every diagonal entry `R k k` is close in `L¹` to `(-z - σ² tr R)⁻¹`.
* At Wigner scaling `σ² = 1/N`, the normalised trace `S = tr R / N` satisfies the self-consistent
  equation `S + (z + S)⁻¹ ≈ 0` with an error of order `N^(-1/2)`.
* Hence `E |S - p| = O(N^(-1/2))`, where `p` is the root of `p² + z p + 1 = 0` with `Im p > 0`.

The notes add one row and one column to a matrix of size `N` and iterate. Applying the same Schur
complement identity to every row of the matrix of size `N` avoids three steps that the iteration
needs: exchangeability of the rows, the change of normalisation from `1/N` to `1/(N+1)`, and
concentration of `S`. Concentration is a consequence here, since `p` is not random.
-/

@[expose] public section

open MeasureTheory Matrix Complex Filter Topology

namespace SpinGlasses

/-- The matrix `(σ y_{s(i, j)})` of a family indexed by unordered pairs is Hermitian. -/
private theorem isHermitian_of_sym2 {m : Type*} (σ : ℝ) (y : Sym2 m → ℝ) :
    (Matrix.of fun i j => ((σ * y s(i, j) : ℝ) : ℂ)).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [Sym2.eq_swap]

/-- The entries of the resolvent of a matrix read off from the coordinates of `y` are measurable
in `y`. -/
private theorem measurable_resolvent_coord_apply {m E : Type*} [Fintype m] [DecidableEq m]
    (f : m → m → E) (σ : ℝ) (z : ℂ) (i j : m) :
    Measurable fun y : E → ℝ =>
      (Matrix.of (fun a b => ((σ * y (f a b) : ℝ) : ℂ)) - z • 1)⁻¹ i j := by
  refine (Matrix.measurable_nonsing_inv.comp
    (Measurable.of_eval_matrix _ fun a b => ?_)).eval_matrix
  simp only [Matrix.sub_apply, Matrix.of_apply]
  fun_prop

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {z : ℂ} {ν : Sym2 ι → Measure ℝ}
  [∀ e, IsProbabilityMeasure (ν e)]

/-- **The diagonal entries of the resolvent**: for every row `k`, `R k k` is close in `L¹` to
`(-z - σ² tr R)⁻¹`, where `R = (W - z)⁻¹` and `W = (σ x_{ij})`. -/
theorem integral_norm_resolvent_apply_sub_le (hz : 0 < z.im)
    (h1 : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ∂ν e = 0)
    (h2 : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ^ 2 ∂ν e = 1)
    (h4 : ∀ e : Sym2 ι, ¬e.IsDiag → MemLp (fun y => y) 4 (ν e))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ^ 4 ∂ν e ≤ 3 + κ)
    (hdiag : ∀ i : ι, MemLp (fun y => y) 2 (ν s(i, i)))
    {τ : ℝ} (hτ : ∀ i : ι, ∫ y, y ^ 2 ∂ν s(i, i) ≤ τ) (σ : ℝ) (k : ι) :
    ∫ x : Sym2 ι → ℝ, ‖(Matrix.of (fun i j => ((σ * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹ k k -
        (-z - (σ : ℂ) ^ 2 *
          ((Matrix.of (fun i j => ((σ * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹).trace)⁻¹‖
        ∂(Measure.pi ν) ≤
      (z.im ^ 2)⁻¹ * (|σ| * √τ +
        σ ^ 2 * (√((2 + κ) * Fintype.card ι) / z.im + z.im⁻¹)) := by
  classical
  -- the matrix, and the splitting of the indices into row `k` and the other rows
  set W : (Sym2 ι → ℝ) → Matrix ι ι ℂ :=
    fun x => Matrix.of fun i j => ((σ * x s(i, j) : ℝ) : ℂ) with hW
  change ∫ x, ‖(W x - z • 1)⁻¹ k k - (-z - (σ : ℂ) ^ 2 * ((W x - z • 1)⁻¹).trace)⁻¹‖
      ∂(Measure.pi ν) ≤ _
  have hWh : ∀ x, (W x).IsHermitian := fun x => isHermitian_of_sym2 _ x
  set α := {j : ι // j ≠ k}
  set e : α ⊕ Unit ≃ ι :=
    (Equiv.optionEquivSumPUnit α).symm.trans (Equiv.optionSubtypeNe k) with he
  set φ : α → Sym2 ι := fun a => s(k, (a : ι)) with hφdef
  have hφ : Function.Injective φ := fun a b h => Subtype.ext (Sym2.congr_right.1 h)
  have hφd : ∀ a : α, ¬(φ a).IsDiag := fun a h => a.2 (Sym2.mk_isDiag_iff.1 h).symm
  have hrest : ∀ i j : α, s((i : ι), (j : ι)) ∉ Set.range φ := by
    rintro i j ⟨a, ha⟩
    have hk : k ∈ s((i : ι), (j : ι)) := ha ▸ Sym2.mem_mk_left k (a : ι)
    rcases Sym2.mem_iff.1 hk with h | h
    exacts [i.2 h.symm, j.2 h.symm]
  -- the minor, as a function of the entries outside row `k`
  set B' : ({b // b ∉ Set.range φ} → ℝ) → Matrix α α ℂ := fun y =>
    Matrix.of fun i j => ((σ * y ⟨s((i : ι), (j : ι)), hrest i j⟩ : ℝ) : ℂ) with hB'
  set B : (Sym2 ι → ℝ) → Matrix α α ℂ := fun x => B' fun b => x b.1 with hB
  have hBh : ∀ y, (B' y).IsHermitian := fun y =>
    Matrix.IsHermitian.ext fun i j => by
      simp only [hB', Matrix.of_apply, star_def, conj_ofReal, Sym2.eq_swap]
  set v : (Sym2 ι → ℝ) → α → ℂ := fun x a => ((σ * x (φ a) : ℝ) : ℂ) with hv
  have hstar : ∀ x, star (v x) = v x := fun x => funext fun a => conj_ofReal _
  have hblock : ∀ x, (W x).submatrix e e = Matrix.fromBlocks (B x) (replicateCol Unit (v x))
      (replicateRow Unit (v x)) (of fun _ _ => ((σ * x s(k, k) : ℝ) : ℂ)) := by
    intro x
    ext (i | i) (j | j)
    · rfl
    · change ((σ * x s((i : ι), k) : ℝ) : ℂ) = ((σ * x s(k, (i : ι)) : ℝ) : ℂ)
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
    ((σ * x s(k, k) : ℝ) : ℂ) - z - v x ⬝ᵥ (B x - z • 1)⁻¹ *ᵥ v x with hX
  have hcorner : ∀ x, (W x - z • 1)⁻¹ k k = (X x)⁻¹ := by
    intro x
    have h := (hBh fun b => x b.1).inv_fromBlocks_sub_smul_one_apply_inr hz (hstar x)
      (σ * x s(k, k))
    rw [← hblock x, hsub x] at h
    exact h
  have htrace : ∀ x, ‖((W x - z • 1)⁻¹).trace - ((B x - z • 1)⁻¹).trace‖ ≤ (z.im)⁻¹ := by
    intro x
    have h := (hBh fun b => x b.1).norm_trace_inv_fromBlocks_sub_le hz (hstar x) (σ * x s(k, k))
    have htr : (((W x - z • 1)⁻¹).submatrix e e).trace = ((W x - z • 1)⁻¹).trace :=
      Equiv.sum_comp e fun i => (W x - z • 1)⁻¹ i i
    rw [← hblock x, hsub x, htr] at h
    exact h
  -- the centred quadratic form in the entries of row `k`
  set G : (α → ℝ) × ({b // b ∉ Set.range φ} → ℝ) → ℂ := fun q =>
    ∑ p : α × α, (B' q.2 - z • 1)⁻¹ p.1 p.2 *
      ((q.1 p.1 * q.1 p.2 - if p.1 = p.2 then 1 else 0 : ℝ) : ℂ) with hG
  set Q : (Sym2 ι → ℝ) → ℂ := fun x => G (fun a => x (φ a), fun b => x b.1) with hQ
  have hquad : ∀ x, v x ⬝ᵥ (B x - z • 1)⁻¹ *ᵥ v x =
      (σ : ℂ) ^ 2 * (Q x + ((B x - z • 1)⁻¹).trace) := by
    intro x
    set R : Matrix α α ℂ := (B x - z • 1)⁻¹ with hR
    have htr : R.trace = ∑ p : α × α, R p.1 p.2 * if p.1 = p.2 then 1 else 0 := by
      simp only [Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, Matrix.trace, Matrix.diag]
    have hQR : Q x = ∑ p : α × α, R p.1 p.2 *
        ((x (φ p.1) * x (φ p.2) - if p.1 = p.2 then 1 else 0 : ℝ) : ℂ) := rfl
    rw [hQR, htr, ← Finset.sum_add_distrib, Finset.mul_sum, Fintype.sum_prod_type]
    simp only [hv, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> push_cast <;> ring
  set m : (Sym2 ι → ℝ) → ℂ := fun x => -z - (σ : ℂ) ^ 2 * ((W x - z • 1)⁻¹).trace with hm
  have hXm : ∀ x, X x - m x = ((σ * x s(k, k) : ℝ) : ℂ) - (σ : ℂ) ^ 2 * Q x +
      (σ : ℂ) ^ 2 * (((W x - z • 1)⁻¹).trace - ((B x - z • 1)⁻¹).trace) := by
    intro x
    simp only [hX, hm, hquad]
    ring
  have hXη : ∀ x, z.im ≤ ‖X x‖ := fun x =>
    le_trans (le_mul_of_one_le_right hz.le (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => sq_nonneg _)))
      ((hBh fun b => x b.1).le_norm_bordered_schur hz (hstar x) _)
  have hmη : ∀ x, z.im ≤ ‖m x‖ := by
    intro x
    refine le_trans ?_ (abs_im_le_norm _)
    have htr := (hWh x).im_trace_inv_nonneg hz
    have : (m x).im = -(z.im + σ ^ 2 * (((W x - z • 1)⁻¹).trace).im) := by
      rw [hm]
      simp only
      rw [sub_im, neg_im, ← ofReal_pow, im_ofReal_mul]
      ring
    rw [this, abs_neg, abs_of_nonneg (add_nonneg hz.le (mul_nonneg (sq_nonneg _) htr))]
    nlinarith [mul_nonneg (sq_nonneg σ) htr]
  -- measurability
  have hentry : ∀ i j, Measurable fun x => (W x - z • 1)⁻¹ i j := fun i j =>
    measurable_resolvent_coord_apply (fun a b => s(a, b)) σ z i j
  have hentryB : ∀ i j, Measurable fun y => (B' y - z • 1)⁻¹ i j := fun i j =>
    measurable_resolvent_coord_apply
      (fun a b : α => (⟨s((a : ι), (b : ι)), hrest a b⟩ : {e // e ∉ Set.range φ})) σ z i j
  have hGm : Measurable G := by
    simp only [hG]
    exact Finset.measurable_sum _ fun p _ =>
      ((hentryB p.1 p.2).comp measurable_snd).mul (by fun_prop)
  -- the variance bound: integrate over row `k` first, the minor being independent of it
  set c : ℝ := (2 + κ) * (Fintype.card ι * (z.im⁻¹) ^ 2) with hc
  have hc0 : 0 ≤ c := mul_nonneg (by linarith)
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hsec : ∀ y, MemLp (fun w => G (w, y)) 2 (Measure.pi fun a => ν (φ a)) ∧
      ∫ w, ‖G (w, y)‖ ^ 2 ∂(Measure.pi fun a => ν (φ a)) ≤ c := by
    intro y
    obtain ⟨hLp, hle⟩ := ProbabilityTheory.integral_norm_sq_quadForm_sub_trace_le_pi
      (ν := fun a => ν (φ a)) (fun a => h1 _ (hφd a)) (fun a => h2 _ (hφd a))
      (fun a => h4 _ (hφd a)) hκ (fun a => hmom _ (hφd a)) ((B' y - z • 1)⁻¹)
    refine ⟨hLp, hle.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))⟩
    rw [Finset.sum_comm]
    refine ((hBh y).sum_norm_sq_inv_le hz.ne').trans
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact_mod_cast Fintype.card_subtype_le fun j => j ≠ k
  set μ₁ := Measure.pi fun a => ν (φ a) with hμ₁
  set μ₂ := Measure.pi fun b : {b // b ∉ Set.range φ} => ν b.1 with hμ₂
  have hsq_meas : Measurable fun q => ‖G q‖ ^ 2 := hGm.norm.pow_const 2
  have hinner : Integrable (fun y => ∫ w, ‖G (w, y)‖ ^ 2 ∂μ₁) μ₂ := by
    refine Integrable.of_bound
      hsq_meas.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable c
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun w => sq_nonneg _)]
    exact (hsec y).2
  have hGsq : Integrable (fun q => ‖G q‖ ^ 2) (μ₁.prod μ₂) := by
    refine (integrable_prod_iff' hsq_meas.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · exact (memLp_two_iff_integrable_sq_norm (hsec y).1.aestronglyMeasurable).1 (hsec y).1
    · simpa only [norm_pow, norm_norm] using hinner
  have hGsq_le : ∫ q, ‖G q‖ ^ 2 ∂(μ₁.prod μ₂) ≤ c := by
    rw [integral_prod_symm _ hGsq]
    refine (integral_mono hinner (integrable_const c) fun y => (hsec y).2).trans_eq ?_
    simp
  have hT : MeasurePreserving (fun x : Sym2 ι → ℝ =>
      (fun a => x (φ a), fun b : {b // b ∉ Set.range φ} => x b.1)) (Measure.pi ν) (μ₁.prod μ₂) :=
    measurePreserving_pi_comp_prod_compl ν hφ
  have hQm : Measurable Q := hGm.comp hT.measurable
  have hQsq : Integrable (fun x => ‖Q x‖ ^ 2) (Measure.pi ν) :=
    hT.integrable_comp_of_integrable hGsq
  have hQsq_le : ∫ x, ‖Q x‖ ^ 2 ∂(Measure.pi ν) ≤ c := by
    refine le_of_eq_of_le ?_ hGsq_le
    rw [← hT.map_eq, integral_map hT.measurable.aemeasurable hsq_meas.aestronglyMeasurable]
  have hQLp : MemLp Q 2 (Measure.pi ν) :=
    (memLp_two_iff_integrable_sq_norm hQm.aestronglyMeasurable).2 hQsq
  have hQi : Integrable (fun x => ‖Q x‖) (Measure.pi ν) := (hQLp.integrable (by norm_num)).norm
  have hQ1 : ∫ x, ‖Q x‖ ∂(Measure.pi ν) ≤ √((2 + κ) * Fintype.card ι) / z.im := by
    have h : ∫ x, ‖Q x‖ ∂(Measure.pi ν) ≤ √c := Real.le_sqrt_of_sq_le
      ((MeasureTheory.sq_integral_le_integral_sq hQm.norm hQsq).trans hQsq_le)
    rwa [hc, ← mul_assoc, Real.sqrt_mul (mul_nonneg (by linarith) (Nat.cast_nonneg _)),
      Real.sqrt_sq (inv_nonneg.2 hz.le), ← div_eq_mul_inv] at h
  -- the diagonal entry
  have hdLp : MemLp (fun x : Sym2 ι → ℝ => x s(k, k)) 2 (Measure.pi ν) :=
    ProbabilityTheory.memLp_eval_pi _ (hdiag k)
  have hdi : Integrable (fun x : Sym2 ι → ℝ => |x s(k, k)|) (Measure.pi ν) :=
    (hdLp.integrable (by norm_num)).abs
  have hd1 : ∫ x : Sym2 ι → ℝ, |x s(k, k)| ∂(Measure.pi ν) ≤ √τ := by
    refine Real.le_sqrt_of_sq_le ?_
    refine (MeasureTheory.sq_integral_le_integral_sq (by fun_prop)
      (by simpa only [sq_abs] using hdLp.integrable_sq)).trans ?_
    simp only [sq_abs]
    rw [integral_comp_eval (μ := ν) (i := s(k, k)) (f := fun y => y ^ 2) (by fun_prop)]
    exact hτ k
  -- assemble
  have hbound : ∀ x, ‖X x - m x‖ ≤ |σ| * |x s(k, k)| + σ ^ 2 * ‖Q x‖ + σ ^ 2 * (z.im)⁻¹ := by
    intro x
    rw [hXm]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans_eq ?_) ?_)
    · rw [norm_real, Real.norm_eq_abs, abs_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs,
        sq_abs]
    · rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_left (htrace x) (sq_nonneg _)
  have hsum : Integrable (fun x => |σ| * |x s(k, k)| + σ ^ 2 * ‖Q x‖) (Measure.pi ν) :=
    (hdi.const_mul _).add (hQi.const_mul _)
  have hrhs : Integrable (fun x => |σ| * |x s(k, k)| + σ ^ 2 * ‖Q x‖ + σ ^ 2 * (z.im)⁻¹)
      (Measure.pi ν) := hsum.add (integrable_const _)
  have htrm : Measurable fun x => ((W x - z • 1)⁻¹).trace :=
    Finset.measurable_sum _ fun i _ => hentry i i
  have hXmeas : Measurable X := by
    have h : X = fun x => (((W x - z • 1)⁻¹) k k)⁻¹ :=
      funext fun x => by rw [hcorner, inv_inv]
    rw [h]
    exact (hentry k k).inv
  have hXmi : Integrable (fun x => ‖X x - m x‖) (Measure.pi ν) := by
    refine hrhs.mono' (hXmeas.sub ?_).norm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [norm_norm]; exact hbound x)
    exact measurable_const.sub (measurable_const.mul htrm)
  simp only [hcorner]
  refine (integral_norm_inv_sub_inv_le (Y := m) hz (Eventually.of_forall hXη)
    (Eventually.of_forall hmη) hXmi).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (sq_nonneg _))
  calc ∫ x, ‖X x - m x‖ ∂(Measure.pi ν)
      ≤ ∫ x, (|σ| * |x s(k, k)| + σ ^ 2 * ‖Q x‖ + σ ^ 2 * (z.im)⁻¹) ∂(Measure.pi ν) :=
        integral_mono hXmi hrhs hbound
    _ = |σ| * ∫ x : Sym2 ι → ℝ, |x s(k, k)| ∂(Measure.pi ν) +
          σ ^ 2 * ∫ x, ‖Q x‖ ∂(Measure.pi ν) + σ ^ 2 * (z.im)⁻¹ := by
        rw [integral_add hsum (integrable_const _),
          integral_add (hdi.const_mul _) (hQi.const_mul _), integral_const_mul,
          integral_const_mul]
        simp
    _ ≤ _ := by
        rw [mul_add, ← add_assoc]
        gcongr

/-- **The self-consistent equation of a Wigner matrix** (Zdeborová–Krzakala, Section 3.3): at
scaling `σ² = 1/N`, the normalised trace `S = tr (W - z)⁻¹ / N` satisfies
`E |S + (z + S)⁻¹| ≤ η⁻² (√(τ/N) + (√((2 + κ)/N) + 1/N) / η)`. -/
theorem integral_norm_trace_resolvent_add_inv_le [Nonempty ι] (hz : 0 < z.im)
    (h1 : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ∂ν e = 0)
    (h2 : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ^ 2 ∂ν e = 1)
    (h4 : ∀ e : Sym2 ι, ¬e.IsDiag → MemLp (fun y => y) 4 (ν e))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ^ 4 ∂ν e ≤ 3 + κ)
    (hdiag : ∀ i : ι, MemLp (fun y => y) 2 (ν s(i, i)))
    {τ : ℝ} (hτ : ∀ i : ι, ∫ y, y ^ 2 ∂ν s(i, i) ≤ τ) :
    ∫ x : Sym2 ι → ℝ, ‖(Fintype.card ι : ℂ)⁻¹ * ((Matrix.of (fun i j =>
            (((√(Fintype.card ι))⁻¹ * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹).trace +
          (z + (Fintype.card ι : ℂ)⁻¹ * ((Matrix.of (fun i j =>
            (((√(Fintype.card ι))⁻¹ * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹).trace)⁻¹‖
        ∂(Measure.pi ν) ≤
      (z.im ^ 2)⁻¹ * (√(τ / Fintype.card ι) +
        (√((2 + κ) / Fintype.card ι) + (Fintype.card ι : ℝ)⁻¹) / z.im) := by
  set N : ℕ := Fintype.card ι with hNdef
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set σ : ℝ := (√N)⁻¹ with hσ
  have hσ0 : 0 ≤ σ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hσ2 : σ ^ 2 = (N : ℝ)⁻¹ := by rw [hσ, inv_pow, Real.sq_sqrt hN.le]
  have hσC : (σ : ℂ) ^ 2 = (N : ℂ)⁻¹ := by
    rw [← ofReal_pow, hσ2]
    push_cast
    rfl
  set W : (Sym2 ι → ℝ) → Matrix ι ι ℂ :=
    fun x => Matrix.of fun i j => ((σ * x s(i, j) : ℝ) : ℂ) with hW
  change ∫ x, ‖(N : ℂ)⁻¹ * ((W x - z • 1)⁻¹).trace +
      (z + (N : ℂ)⁻¹ * ((W x - z • 1)⁻¹).trace)⁻¹‖ ∂(Measure.pi ν) ≤ _
  have hWh : ∀ x, (W x).IsHermitian := fun x => isHermitian_of_sym2 _ x
  set S : (Sym2 ι → ℝ) → ℂ := fun x => (N : ℂ)⁻¹ * ((W x - z • 1)⁻¹).trace with hS
  set D : ι → (Sym2 ι → ℝ) → ℂ := fun k x => (W x - z • 1)⁻¹ k k - (-z - S x)⁻¹ with hD
  -- each row satisfies the estimate
  have hrow : ∀ k, ∫ x, ‖D k x‖ ∂(Measure.pi ν) ≤ (z.im ^ 2)⁻¹ *
      (σ * √τ + σ ^ 2 * (√((2 + κ) * N) / z.im + z.im⁻¹)) := by
    intro k
    have h := integral_norm_resolvent_apply_sub_le hz h1 h2 h4 hκ hmom hdiag hτ σ k
    rw [abs_of_nonneg hσ0, hσC] at h
    exact h
  -- integrability
  have hentry : ∀ i j, Measurable fun x => (W x - z • 1)⁻¹ i j := fun i j =>
    measurable_resolvent_coord_apply (fun a b => s(a, b)) σ z i j
  have hSm : Measurable S :=
    measurable_const.mul (Finset.measurable_sum _ fun i _ => hentry i i)
  have hm : ∀ x, z.im ≤ ‖-z - S x‖ := by
    intro x
    have h := (hWh x).le_im_add_ofReal_mul_trace_inv hz (inv_nonneg.2 hN.le)
    rw [ofReal_inv, ofReal_natCast] at h
    rw [← neg_add', norm_neg]
    exact h.trans (im_le_norm _)
  have hDi : ∀ k, Integrable (fun x => ‖D k x‖) (Measure.pi ν) := by
    intro k
    refine Integrable.of_bound (C := |z.im|⁻¹ + z.im⁻¹)
      ((hentry k k).sub (measurable_const.sub hSm).inv).norm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_norm]
    refine (norm_sub_le _ _).trans
      (add_le_add ((hWh x).norm_inv_apply_self_le hz.ne' k) ?_)
    rw [norm_inv]
    exact inv_anti₀ hz (hm x)
  -- average over the rows
  have havg : ∀ x, S x + (z + S x)⁻¹ = (N : ℂ)⁻¹ * ∑ k, D k x := by
    intro x
    have hneg : (-z - S x)⁻¹ = -(z + S x)⁻¹ := by rw [← inv_neg, neg_add']
    simp only [hD, hneg, sub_neg_eq_add, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← hNdef]
    rw [mul_add, inv_mul_cancel_left₀ hN0]
    rfl
  have hle : ∀ x, ‖S x + (z + S x)⁻¹‖ ≤ (N : ℝ)⁻¹ * ∑ k, ‖D k x‖ := by
    intro x
    rw [havg, norm_mul, norm_inv, RCLike.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hN.le)
  have hsum : Integrable (fun x => (N : ℝ)⁻¹ * ∑ k, ‖D k x‖) (Measure.pi ν) :=
    (integrable_finsetSum _ fun k _ => hDi k).const_mul _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hsum
    (Eventually.of_forall hle)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hDi k]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hrow k)
    (inv_nonneg.2 hN.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, ← hNdef, nsmul_eq_mul, inv_mul_cancel_left₀ hN.ne']
  have hτ0 : 0 ≤ τ := by
    obtain ⟨k⟩ := ‹Nonempty ι›
    exact (integral_nonneg fun y => sq_nonneg _).trans (hτ k)
  have hdiagterm : σ * √τ = √(τ / N) := by
    rw [Real.sqrt_div hτ0, hσ, inv_mul_eq_div]
  have hvarterm : σ ^ 2 * √((2 + κ) * N) = √((2 + κ) / N) := by
    rw [hσ2, Real.sqrt_mul (by linarith), Real.sqrt_div (by linarith), inv_mul_eq_div,
      mul_div_assoc, Real.sqrt_div_self, div_eq_mul_inv]
  rw [hdiagterm, ← hvarterm, hσ2]
  ring

/-- **The Stieltjes transform of a Wigner matrix is close to that of the semicircle law**:
`E |S - p| ≤ C (√(τ/N) + (√((2 + κ)/N) + 1/N) / η) / η²`, where `p² + z p + 1 = 0`, `Im p > 0`
and `C = 1 + |p| / (-Im p⁻¹)` depends on `z` only. -/
theorem integral_norm_trace_resolvent_sub_le [Nonempty ι] (hz : 0 < z.im) {p : ℂ}
    (hp : p ^ 2 + z * p + 1 = 0) (hpim : 0 < p.im)
    (h1 : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ∂ν e = 0)
    (h2 : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ^ 2 ∂ν e = 1)
    (h4 : ∀ e : Sym2 ι, ¬e.IsDiag → MemLp (fun y => y) 4 (ν e))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ e : Sym2 ι, ¬e.IsDiag → ∫ y, y ^ 4 ∂ν e ≤ 3 + κ)
    (hdiag : ∀ i : ι, MemLp (fun y => y) 2 (ν s(i, i)))
    {τ : ℝ} (hτ : ∀ i : ι, ∫ y, y ^ 2 ∂ν s(i, i) ≤ τ) :
    ∫ x : Sym2 ι → ℝ, ‖(Fintype.card ι : ℂ)⁻¹ * ((Matrix.of (fun i j =>
            (((√(Fintype.card ι))⁻¹ * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹).trace - p‖
        ∂(Measure.pi ν) ≤
      (1 + ‖p‖ / (-(p⁻¹).im)) * ((z.im ^ 2)⁻¹ * (√(τ / Fintype.card ι) +
        (√((2 + κ) / Fintype.card ι) + (Fintype.card ι : ℝ)⁻¹) / z.im)) := by
  set W : (Sym2 ι → ℝ) → Matrix ι ι ℂ := fun x =>
    Matrix.of fun i j => (((√(Fintype.card ι))⁻¹ * x s(i, j) : ℝ) : ℂ) with hW
  set S : (Sym2 ι → ℝ) → ℂ := fun x =>
    (Fintype.card ι : ℂ)⁻¹ * ((W x - z • 1)⁻¹).trace with hS
  have hmain : ∫ x, ‖S x + (z + S x)⁻¹‖ ∂(Measure.pi ν) ≤ (z.im ^ 2)⁻¹ *
      (√(τ / Fintype.card ι) +
        (√((2 + κ) / Fintype.card ι) + (Fintype.card ι : ℝ)⁻¹) / z.im) :=
    integral_norm_trace_resolvent_add_inv_le hz h1 h2 h4 hκ hmom hdiag hτ
  change ∫ x, ‖S x - p‖ ∂(Measure.pi ν) ≤ _
  have hWh : ∀ x, (W x).IsHermitian := fun x => isHermitian_of_sym2 _ x
  have hSim : ∀ x, 0 ≤ (S x).im := by
    intro x
    rw [hS]
    simp only
    rw [← ofReal_natCast, ← ofReal_inv, im_ofReal_mul]
    exact mul_nonneg (by positivity) ((hWh x).im_trace_inv_nonneg hz)
  have hSm : Measurable S := measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    measurable_resolvent_coord_apply (fun a b => s(a, b)) _ z i i)
  have hint : Integrable (fun x => ‖S x + (z + S x)⁻¹‖) (Measure.pi ν) := by
    have hzS : ∀ x, z.im ≤ ‖z + S x‖ := fun x => by
      refine le_trans ?_ (abs_im_le_norm _)
      rw [add_im, abs_of_nonneg (add_nonneg hz.le (hSim x))]
      exact le_add_of_nonneg_right (hSim x)
    have hSb : ∀ x, ‖S x‖ ≤ |z.im|⁻¹ := fun x => by
      have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
      rw [hS]
      simp only
      rw [norm_mul, norm_inv, RCLike.norm_natCast, inv_mul_le_iff₀ hN]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
        (hWh x).norm_inv_apply_self_le hz.ne' i).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine Integrable.of_bound (C := |z.im|⁻¹ + z.im⁻¹)
      (hSm.add (measurable_const.add hSm).inv).norm.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_norm]
    refine (norm_add_le _ _).trans (add_le_add (hSb x) ?_)
    rw [norm_inv]
    exact inv_anti₀ hz (hzS x)
  have hC : 0 ≤ 1 + ‖p‖ / (-(p⁻¹).im) := by
    have hp0 : p ≠ 0 := fun h => by simp [h] at hp
    have : 0 < -(p⁻¹).im := by
      rw [inv_im, neg_div, neg_neg]
      exact div_pos hpim (normSq_pos.2 hp0)
    positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmain hC)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) (hint.const_mul _)
    (Eventually.of_forall fun x => norm_sub_le_mul_norm_add_neg_inv_add hp hz hpim (hSim x))

/-- **Convergence of the Stieltjes transform of Wigner matrices** (Zdeborová–Krzakala,
Section 3.3): along matrices of size `n + 1` with uniform moment bounds, `E |S_n - p| → 0`. -/
theorem tendsto_integral_norm_trace_resolvent_sub (hz : 0 < z.im) {p : ℂ}
    (hp : p ^ 2 + z * p + 1 = 0) (hpim : 0 < p.im)
    {ν : (n : ℕ) → Sym2 (Fin (n + 1)) → Measure ℝ} [∀ n e, IsProbabilityMeasure (ν n e)]
    (h1 : ∀ n e, ¬e.IsDiag → ∫ y, y ∂ν n e = 0)
    (h2 : ∀ n e, ¬e.IsDiag → ∫ y, y ^ 2 ∂ν n e = 1)
    (h4 : ∀ n e, ¬e.IsDiag → MemLp (fun y => y) 4 (ν n e))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ n e, ¬e.IsDiag → ∫ y, y ^ 4 ∂ν n e ≤ 3 + κ)
    (hdiag : ∀ n i, MemLp (fun y => y) 2 (ν n s(i, i)))
    {τ : ℝ} (hτ : ∀ n i, ∫ y, y ^ 2 ∂ν n s(i, i) ≤ τ) :
    Tendsto (fun n : ℕ => ∫ x : Sym2 (Fin (n + 1)) → ℝ, ‖((n + 1 : ℕ) : ℂ)⁻¹ *
        ((Matrix.of (fun i j => (((√(n + 1 : ℕ))⁻¹ * x s(i, j) : ℝ) : ℂ)) - z • 1)⁻¹).trace - p‖
      ∂(Measure.pi (ν n))) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsqrt : ∀ c : ℝ, Tendsto (fun n : ℕ => √(c / (n + 1 : ℕ))) atTop (𝓝 0) := fun c => by
    simpa [div_eq_mul_inv] using (hN.const_mul c).sqrt
  have hbound : Tendsto (fun n : ℕ => (1 + ‖p‖ / (-(p⁻¹).im)) * ((z.im ^ 2)⁻¹ *
      (√(τ / (n + 1 : ℕ)) + (√((2 + κ) / (n + 1 : ℕ)) + (((n + 1 : ℕ) : ℝ))⁻¹) / z.im)))
      atTop (𝓝 0) := by
    simpa using (((hsqrt τ).add (((hsqrt (2 + κ)).add hN).div_const z.im)).const_mul
      (z.im ^ 2)⁻¹).const_mul (1 + ‖p‖ / (-(p⁻¹).im))
  refine squeeze_zero (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_) hbound
  have h := integral_norm_trace_resolvent_sub_le (ν := ν n) hz hp hpim (h1 n) (h2 n) (h4 n) hκ
    (hmom n) (hdiag n) (hτ n)
  simpa only [Fintype.card_fin] using h

end SpinGlasses

end
