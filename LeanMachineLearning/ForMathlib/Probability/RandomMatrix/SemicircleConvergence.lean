/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.ReciprocalIteration
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.StieltjesTransform
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.StieltjesContinuity
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Semicircle
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.ResolventRow

/-!
# The resolvent of a Wigner matrix converges (Zdeborová–Krzakala, Section 3.3)

Let `x` be a family of independent real variables indexed by the unordered pairs of indices, and
`W = (σ x_{ij})` the real symmetric matrix they define. Off the diagonal the variables are centred,
of unit variance and with fourth moment at most `3 + κ`; on the diagonal their second moment is at
most `τ`. No common distribution is assumed. Put `R = (W - z)⁻¹` with `η = Im z > 0`.

* Every diagonal entry `R k k` is close in `L¹` to `(-z - σ² tr R)⁻¹`: the constant profile
  case of `ProbabilityTheory.integral_norm_resolvent_apply_sub_le`.
* At Wigner scaling `σ² = 1/N`, the normalised trace `S = tr R / N` satisfies the self-consistent
  equation `S + (z + S)⁻¹ ≈ 0` with an error of order `N^(-1/2)`.
* Hence `E |S - p| = O(N^(-1/2))`, where `p` is the root of `p² + z p + 1 = 0` with `Im p > 0`.
* **Wigner's semicircle law** for the spectral measure `μ` of `W / √N`:
  `E |∫ f dμ - ∫ f dρ| → 0` for every bounded continuous `f`
  (`tendsto_integral_norm_integral_eigenvalues_sub_semicircle`).

The notes add one row and one column to a matrix of size `N` and iterate. Applying the same Schur
complement identity to every row of the matrix of size `N` avoids three steps that the iteration
needs: exchangeability of the rows, the change of normalisation from `1/N` to `1/(N+1)`, and
concentration of `S`. Concentration is a consequence here, since `p` is not random.
-/

@[expose] public section

open MeasureTheory Matrix Complex Filter Topology

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {z : ℂ} {ν : Sym2 ι → Measure ℝ}
  [∀ e, IsProbabilityMeasure (ν e)]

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
  have hWh : ∀ x, (W x).IsHermitian := fun x =>
    isHermitian_of_sym2 (fun e => ((σ * x e : ℝ) : ℂ)) fun _ => conj_ofReal _
  set S : (Sym2 ι → ℝ) → ℂ := fun x => (N : ℂ)⁻¹ * ((W x - z • 1)⁻¹).trace with hS
  set D : ι → (Sym2 ι → ℝ) → ℂ := fun k x => (W x - z • 1)⁻¹ k k - (-z - S x)⁻¹ with hD
  -- each row satisfies the estimate
  have hrow : ∀ k, ∫ x, ‖D k x‖ ∂(Measure.pi ν) ≤ (z.im ^ 2)⁻¹ *
      (σ * √τ + σ ^ 2 * (√((2 + κ) * N) / z.im + z.im⁻¹)) := by
    intro k
    have hoff : ∀ j, j ≠ k → ¬(s(k, j)).IsDiag := fun j hj h =>
      hj (Sym2.mk_isDiag_iff.1 h).symm
    have h := integral_norm_resolvent_apply_sub_le hz k (fun j hj => h1 _ (hoff j hj))
      (fun j hj => h2 _ (hoff j hj)) (fun j hj => h4 _ (hoff j hj)) hκ
      (fun j hj => hmom _ (hoff j hj)) (hdiag k) (hτ k) (fun _ => σ)
      (fun _ => (abs_of_nonneg hσ0).le)
    simp only [← Finset.mul_sum, hσC] at h
    exact h
  -- integrability
  have hentry : ∀ i j, Measurable fun x => (W x - z • 1)⁻¹ i j := fun i j =>
    measurable_resolvent_coord_apply (fun a b => s(a, b)) (fun _ _ => σ) z i j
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
  have hWh : ∀ x, (W x).IsHermitian := fun x =>
    isHermitian_of_sym2 (fun e => (((√(Fintype.card ι))⁻¹ * x e : ℝ) : ℂ)) fun _ => conj_ofReal _
  have hSim : ∀ x, 0 ≤ (S x).im := by
    intro x
    rw [hS]
    simp only
    rw [← ofReal_natCast, ← ofReal_inv, im_ofReal_mul]
    exact mul_nonneg (by positivity) ((hWh x).im_trace_inv_nonneg hz)
  have hSm : Measurable S := measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    measurable_resolvent_coord_apply (fun a b => s(a, b)) (fun _ _ => _) z i i)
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
Section 3.3): along matrices of growing size with uniform moment bounds, `E |S - p| → 0`. -/
theorem tendsto_integral_norm_trace_resolvent_sub (hz : 0 < z.im) {p : ℂ}
    (hp : p ^ 2 + z * p + 1 = 0) (hpim : 0 < p.im) {K : Type*} {l : Filter K} {n : K → Type*}
    [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    (hN : Tendsto (fun k => Fintype.card (n k)) l atTop)
    {ν : (k : K) → Sym2 (n k) → Measure ℝ} [∀ k e, IsProbabilityMeasure (ν k e)]
    (h1 : ∀ k e, ¬e.IsDiag → ∫ y, y ∂ν k e = 0)
    (h2 : ∀ k e, ¬e.IsDiag → ∫ y, y ^ 2 ∂ν k e = 1)
    (h4 : ∀ k e, ¬e.IsDiag → MemLp (fun y => y) 4 (ν k e))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ k e, ¬e.IsDiag → ∫ y, y ^ 4 ∂ν k e ≤ 3 + κ)
    (hdiag : ∀ k i, MemLp (fun y => y) 2 (ν k s(i, i)))
    {τ : ℝ} (hτ : ∀ k i, ∫ y, y ^ 2 ∂ν k s(i, i) ≤ τ) :
    Tendsto (fun k => ∫ x : Sym2 (n k) → ℝ, ‖(Fintype.card (n k) : ℂ)⁻¹ *
        ((Matrix.of (fun i j => (((√(Fintype.card (n k)))⁻¹ * x s(i, j) : ℝ) : ℂ)) -
          z • 1)⁻¹).trace - p‖ ∂(Measure.pi (ν k))) l (𝓝 0) := by
  have hinv : Tendsto (fun k => (Fintype.card (n k) : ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hsqrt : ∀ c : ℝ, Tendsto (fun k => √(c / Fintype.card (n k))) l (𝓝 0) := fun c => by
    simpa [div_eq_mul_inv] using (hinv.const_mul c).sqrt
  have hbound : Tendsto (fun k => (1 + ‖p‖ / (-(p⁻¹).im)) * ((z.im ^ 2)⁻¹ *
      (√(τ / Fintype.card (n k)) + (√((2 + κ) / Fintype.card (n k)) +
        (Fintype.card (n k) : ℝ)⁻¹) / z.im))) l (𝓝 0) := by
    simpa using (((hsqrt τ).add (((hsqrt (2 + κ)).add hinv).div_const z.im)).const_mul
      (z.im ^ 2)⁻¹).const_mul (1 + ‖p‖ / (-(p⁻¹).im))
  refine squeeze_zero' (Eventually.of_forall fun k => integral_nonneg fun x => norm_nonneg _)
    ?_ hbound
  filter_upwards [hN.eventually_gt_atTop 0] with k hk
  have := Fintype.card_pos_iff.1 hk
  exact integral_norm_trace_resolvent_sub_le (ν := ν k) hz hp hpim (h1 k) (h2 k) (h4 k) hκ
    (hmom k) (hdiag k) (hτ k)

/-- **Wigner's semicircle law** (Zdeborová–Krzakala, Section 3.3): along real symmetric matrices
of growing size with independent standardised entries and uniform moment bounds, **with no common
distribution**, the spectral measures converge weakly in mean to the semicircle law. -/
theorem tendsto_integral_norm_integral_eigenvalues_sub_semicircle {K : Type*} {l : Filter K}
    [l.IsCountablyGenerated] {n : K → Type*} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
    (hN : Tendsto (fun k => Fintype.card (n k)) l atTop)
    {ν : (k : K) → Sym2 (n k) → Measure ℝ} [∀ k e, IsProbabilityMeasure (ν k e)]
    (h1 : ∀ k e, ¬e.IsDiag → ∫ y, y ∂ν k e = 0)
    (h2 : ∀ k e, ¬e.IsDiag → ∫ y, y ^ 2 ∂ν k e = 1)
    (h4 : ∀ k e, ¬e.IsDiag → MemLp (fun y => y) 4 (ν k e))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ k e, ¬e.IsDiag → ∫ y, y ^ 4 ∂ν k e ≤ 3 + κ)
    (hdiag : ∀ k i, MemLp (fun y => y) 2 (ν k s(i, i)))
    {τ : ℝ} (hτ : ∀ k i, ∫ y, y ^ 2 ∂ν k s(i, i) ≤ τ)
    {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun k => ∫ x : Sym2 (n k) → ℝ,
        ‖∫ t, f t ∂empiricalMeasure
            (isHermitian_of_sym2 (fun e => (((√(Fintype.card (n k)))⁻¹ * x e : ℝ) : ℂ))
              fun _ => conj_ofReal _).eigenvalues -
          ∫ t, f t ∂volume.withDensity fun t =>
            ENNReal.ofReal (√(4 - t ^ 2) / (2 * Real.pi))‖
      ∂(Measure.pi (ν k))) l (𝓝 0) := by
  have := isProbabilityMeasure_withDensity_sqrt_four_sub_sq_div_two_pi
  -- only the nonempty matrices, which are eventually all of them, matter
  refine (tendsto_comap'_iff (i := ((↑) : {k // Nonempty (n k)} → K)) ?_).1 ?_
  · rw [Subtype.range_coe_subtype]
    exact (hN.eventually_gt_atTop 0).mono fun k hk => Fintype.card_pos_iff.1 hk
  have hne' : ∀ k : {k // Nonempty (n k)}, Nonempty (n k) := fun k => k.2
  have hW : ∀ (k : K) (x : Sym2 (n k) → ℝ), (Matrix.of fun i j =>
      (((√(Fintype.card (n k)))⁻¹ * x s(i, j) : ℝ) : ℂ)).IsHermitian := fun k x =>
    isHermitian_of_sym2 (fun e => (((√(Fintype.card (n k)))⁻¹ * x e : ℝ) : ℂ))
      fun _ => conj_ofReal _
  have hμ : ∀ k, Measurable fun x : Sym2 (n k) → ℝ => empiricalMeasure (hW k x).eigenvalues :=
    fun k => measurable_empiricalMeasure.comp (Measurable.of_eval <|
      Matrix.IsHermitian.measurable_eigenvalues (hW k) fun i j => by
        change Measurable fun x : Sym2 (n k) → ℝ =>
          (((√(Fintype.card (n k)))⁻¹ * x s(i, j) : ℝ) : ℂ)
        fun_prop)
  refine tendsto_integral_norm_integral_sub_of_resolventTransform
    (l := l.comap ((↑) : {k // Nonempty (n k)} → K))
    (Ω := fun k => Sym2 (n k.1) → ℝ) (P := fun k => Measure.pi (ν k.1))
    (μ := fun k x => empiricalMeasure (hW k.1 x).eigenvalues) (fun k => hμ k.1) (fun z hz => ?_)
    hf hC
  obtain ⟨p, hp, hpim⟩ := Complex.exists_sq_add_mul_add_one_eq_zero_im_pos hz
  have hsc := resolventTransform_withDensity_semicircle hp
    (Complex.norm_lt_one_of_sq_add_mul_add_one_eq_zero hp hz hpim)
  refine (tendsto_integral_norm_trace_resolvent_sub hz hp hpim (hN.comp tendsto_comap)
    (fun k : {k // Nonempty (n k)} => h1 k.1) (fun k => h2 k.1) (fun k => h4 k.1) hκ
    (fun k => hmom k.1) (fun k => hdiag k.1) (fun k => hτ k.1)).congr fun k =>
    integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hne : ∀ i, (((hW k.1 x).eigenvalues i : ℝ) : ℂ) ≠ z := fun i h =>
    hz.ne (by rw [← h, ofReal_im])
  dsimp only
  rw [hsc, (hW k.1 x).resolventTransform_eigenvalues_eq_trace_inv hne]

end ProbabilityTheory

end
