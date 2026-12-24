/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import TauCeti.Analysis.Calculus.Deriv.Matrix
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Order.Star.Real

/-!
# The Taylor remainder of the Gaussian likelihood in the covariance

The function `K ↦ det(K + c)^(-m/2) exp(-(m/2) tr((K + c)⁻¹ Q))`, with `c > 0`, has a quadratic
Taylor remainder which is uniform over positive semidefinite matrices. The matrix `Q` is
arbitrary. No source states this bound in this form; J. Zavatone-Veth, *Statistical mechanics of
Bayesian inference and learning in neural networks* (2024), Eq. (J.168), uses the first
derivative.

## Main results

* `abs_sub_sub_mul_le_of_lipschitz_deriv`
* `Matrix.exists_abs_gaussianLikelihood_sub_le`
-/

public section

open scoped Topology Matrix.Norms.Elementwise

/-- A function whose derivative is `L`-Lipschitz on a convex set has a Taylor remainder of at
most `L (t - a)²`. -/
lemma abs_sub_sub_mul_le_of_lipschitz_deriv {h h' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, HasDerivAt h (h' x) x) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, |h' y - h' x| ≤ L * |y - x|) {a t : ℝ} (ha : a ∈ s) (ht : t ∈ s) :
    |h t - h a - h' a * (t - a)| ≤ L * (t - a) ^ 2 := by
  have hu : Set.uIcc a t ⊆ s := hs.ordConnected.uIcc_subset ha ht
  have h1 := (convex_uIcc a t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x => h x - h' a * x) (f' := fun x => h' x - h' a) (C := L * |t - a|)
    (fun x hx => ((hd x (hu hx)).sub (by simpa using (hasDerivAt_id x).const_mul (h' a))
      ).hasDerivWithinAt)
    (fun x hx => (hLip a ha x (hu hx)).trans
      (mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hx) hL))
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  rw [mul_assoc, abs_mul_abs_self, ← sq] at h1
  convert h1 using 2
  ring

namespace Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
private lemma norm_mul_le_card {X Y : Matrix d d ℝ} {x y : ℝ} (hx : ‖X‖ ≤ x) (hy : ‖Y‖ ≤ y) :
    ‖X * Y‖ ≤ Fintype.card d * (x * y) := by
  have hx0 : 0 ≤ x := (norm_nonneg _).trans hx
  have hy0 : 0 ≤ y := (norm_nonneg _).trans hy
  refine (norm_le_iff (by positivity)).2 fun i j => ?_
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  rw [norm_mul]
  exact mul_le_mul ((norm_apply_le_norm X).trans hx)
    ((norm_apply_le_norm Y).trans hy) (norm_nonneg _) hx0

omit [DecidableEq d] in
private lemma abs_trace_le_card {X : Matrix d d ℝ} {x : ℝ} (hx : ‖X‖ ≤ x) :
    |X.trace| ≤ Fintype.card d * x := by
  rw [← Real.norm_eq_abs, trace]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  exact (norm_apply_le_norm X).trans hx

/-- The entries of `(P + c)⁻¹` are at most `1 / c` when `P` is positive semidefinite. -/
private lemma norm_inv_add_smul_one_le {P : Matrix d d ℝ} (hP : P.PosSemidef) {c : ℝ}
    (hc : 0 < c) : ‖(P + c • 1)⁻¹‖ ≤ c⁻¹ := by
  refine (norm_le_iff (inv_nonneg.2 hc.le)).2 fun i j => ?_
  set M := P + c • (1 : Matrix d d ℝ) with hM
  have hMd : M.PosDef := PosDef.posSemidef_add hP (PosDef.one.smul hc)
  set y : d → ℝ := M⁻¹ *ᵥ Pi.single j 1 with hy
  have hMy : M *ᵥ y = Pi.single j 1 := by
    rw [hy, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hMd.isUnit), one_mulVec]
  have h1 : c * (y ⬝ᵥ y) ≤ y j := by
    have h2 : y ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (P *ᵥ y) + c * (y ⬝ᵥ y) := by
      rw [hM, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hMy, dotProduct_single, mul_one] at h2
    have h3 := hP.dotProduct_mulVec_nonneg y
    rw [star_trivial] at h3
    linarith
  have hsq : ∀ k, y k ^ 2 ≤ y ⬝ᵥ y := fun k => by
    rw [sq]
    exact Finset.single_le_sum (f := fun k => y k * y k) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have hyj : y j ≤ c⁻¹ := by
    rw [← one_div, le_div_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left (hsq j) hc.le]
  have hij : (M⁻¹) i j = y i := by rw [hy, mulVec_single_one, col_apply]
  rw [hij, Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ((hsq i).trans ?_) (inv_nonneg.2 hc.le)
  rw [sq, ← one_div, div_mul_div_comm, one_mul, le_div_iff₀ (mul_pos hc hc)]
  have h4 := mul_le_mul_of_nonneg_left hyj hc.le
  rw [mul_inv_cancel₀ hc.ne'] at h4
  nlinarith [mul_le_mul_of_nonneg_left h1 hc.le]

private lemma pow_card_le_det_add_smul_one {P : Matrix d d ℝ} (hP : P.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) : c ^ Fintype.card d ≤ (P + c • 1).det := by
  have hH : (P + c • (1 : Matrix d d ℝ)).IsHermitian :=
    hP.isHermitian.add (PosSemidef.one.smul hc).isHermitian
  rw [hH.det_eq_prod_eigenvalues, Fintype.card, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => hc) fun i _ => ?_
  set v : d → ℝ := ⇑(hH.eigenvectorBasis i) with hv
  have h1 : v ⬝ᵥ v = 1 := by
    have h := EuclideanSpace.inner_eq_star_dotProduct (hH.eigenvectorBasis i)
      (hH.eigenvectorBasis i)
    rwa [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 i, star_trivial,
      RCLike.ofReal_real_eq_id, id, one_pow, eq_comm] at h
  have h2 := hP.dotProduct_mulVec_nonneg v
  rw [star_trivial] at h2
  rw [RCLike.ofReal_real_eq_id, id, hH.eigenvalues_eq i, ← hv, RCLike.re_to_real, star_trivial,
    add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, h1, smul_eq_mul, mul_one]
  exact le_add_of_nonneg_left h2

/-- The first two derivatives of the likelihood along a line of covariances. -/
private lemma hasDerivAt_gaussianLikelihood_line (m : ℕ) (a H Q : Matrix d d ℝ) (c : ℝ) {t : ℝ}
    (hdet : (a + t • H + c • 1).det ≠ 0) :
    let M : ℝ → Matrix d d ℝ := fun s => a + s • H + c • 1
    let f : ℝ → ℝ := fun s =>
      Real.exp (m / 2 * (-Real.log (M s).det - ((M s)⁻¹ * Q).trace))
    let g : ℝ → ℝ := fun s =>
      m / 2 * (((M s)⁻¹ * H * ((M s)⁻¹ * Q)).trace - ((M s)⁻¹ * H).trace)
    let W := (M t)⁻¹
    let W' := -(W * H * W)
    HasDerivAt f (f t * g t) t ∧
      HasDerivAt g (m / 2 * ((W' * H * (W * Q) + W * H * (W' * Q)).trace - (W' * H).trace)) t := by
  intro M f g W W'
  have hM : ∀ i j, HasDerivAt (fun s => M s i j) (H i j) t := fun i j => by
    have h := (((hasDerivAt_id t).mul_const (H i j)).const_add (a i j)).add_const
      ((c • (1 : Matrix d d ℝ)) i j)
    rwa [one_mul] at h
  have hu : IsUnit (M t).det := IsUnit.mk0 _ hdet
  have hW : ∀ i j, HasDerivAt (fun s => (M s)⁻¹ i j) (W' i j) t := fun i j =>
    hasDerivWithinAt_univ.1 <|
      hasDerivWithinAt_inv_of_entries (fun k l => (hM k l).hasDerivWithinAt) hu i j
  have hmul : ∀ {X Y : ℝ → Matrix d d ℝ} {X' Y' : Matrix d d ℝ},
      (∀ i j, HasDerivAt (fun s => X s i j) (X' i j) t) →
      (∀ i j, HasDerivAt (fun s => Y s i j) (Y' i j) t) →
      ∀ i j, HasDerivAt (fun s => (X s * Y s) i j) ((X' * Y t + X t * Y') i j) t :=
    fun hX hY i j => hasDerivWithinAt_univ.1 <| hasDerivWithinAt_mul_of_entries
      (fun k l => (hX k l).hasDerivWithinAt) (fun k l => (hY k l).hasDerivWithinAt) i j
  have htr : ∀ {X : ℝ → Matrix d d ℝ} {X' : Matrix d d ℝ},
      (∀ i j, HasDerivAt (fun s => X s i j) (X' i j) t) →
      HasDerivAt (fun s => (X s).trace) X'.trace t :=
    fun hX => HasDerivAt.fun_sum fun i _ => hX i i
  have hconst : ∀ (Z : Matrix d d ℝ) (i j : d),
      HasDerivAt (fun _ : ℝ => Z i j) ((0 : Matrix d d ℝ) i j) t :=
    fun Z i j => hasDerivAt_const t (Z i j)
  have hWH := hmul hW (hconst H)
  have hWQ := hmul hW (hconst Q)
  simp only [Matrix.mul_zero, add_zero] at hWH hWQ
  have hlog := (hasDerivAt_det_of_entries hM hu).log hdet
  rw [mul_div_cancel_left₀ _ hdet] at hlog
  refine ⟨?_, ((htr (hmul hWH hWQ)).sub (htr hWH)).const_mul _⟩
  refine ((hlog.neg.sub (htr hWQ)).const_mul (m / 2 : ℝ)).exp.congr_deriv ?_
  have : (W' * Q).trace = -(W * H * (W * Q)).trace := by
    simp only [W', Matrix.neg_mul, trace_neg, Matrix.mul_assoc]
  simp only [f, g, this, Pi.sub_apply, Pi.neg_apply]
  ring

omit [DecidableEq d] in
/-- Bounds on the two logarithmic derivatives of the likelihood along a line. -/
private lemma abs_gaussianLikelihood_line_le {W H Q : Matrix d d ℝ} {w h : ℝ} (hW : ‖W‖ ≤ w)
    (hH : ‖H‖ ≤ h) :
    let D : ℝ := Fintype.card d
    let W' := -(W * H * W)
    |(W * H * (W * Q)).trace - (W * H).trace| ≤ (D ^ 4 * w ^ 2 * ‖Q‖ + D ^ 2 * w) * h ∧
      |(W' * H * (W * Q) + W * H * (W' * Q)).trace - (W' * H).trace|
        ≤ (2 * D ^ 6 * w ^ 3 * ‖Q‖ + D ^ 4 * w ^ 2) * h ^ 2 := by
  intro D W'
  have h1 := norm_mul_le_card hW hH
  have h2 := norm_mul_le_card hW (le_refl ‖Q‖)
  have h3 := norm_mul_le_card h1 h1
  have e1 : W' * H = -(W * H * (W * H)) := by simp only [W', Matrix.neg_mul, Matrix.mul_assoc]
  have e2 : W * H * (W' * Q) = -(W * H * (W * H) * (W * Q)) := by
    simp only [W', Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  refine ⟨?_, ?_⟩
  · refine (abs_sub _ _).trans ((add_le_add (abs_trace_le_card (norm_mul_le_card h1 h2))
      (abs_trace_le_card h1)).trans_eq ?_)
    simp only [D]; ring
  · rw [e2, e1, Matrix.neg_mul, trace_add, trace_neg, trace_neg, sub_neg_eq_add]
    have h4 := abs_trace_le_card (norm_mul_le_card h3 h2)
    have h5 := abs_trace_le_card h3
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg]
    refine (add_le_add (add_le_add h4 h4) h5).trans_eq ?_
    simp only [D]; ring

/-- The derivative of the likelihood along a segment of positive semidefinite covariances is
Lipschitz, with a constant independent of the segment. -/
private lemma exists_lipschitz_gaussianLikelihood_line (m : ℕ) (Q : Matrix d d ℝ) {c : ℝ}
    (hc : 0 < c) :
    ∃ C, 0 ≤ C ∧ ∀ a H : Matrix d d ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, (a + t • H).PosSemidef) →
      let M : ℝ → Matrix d d ℝ := fun s => a + s • H + c • 1
      let f : ℝ → ℝ := fun s =>
        Real.exp (m / 2 * (-Real.log (M s).det - ((M s)⁻¹ * Q).trace))
      let g : ℝ → ℝ := fun s =>
        m / 2 * (((M s)⁻¹ * H * ((M s)⁻¹ * Q)).trace - ((M s)⁻¹ * H).trace)
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |f y * g y - f x * g x| ≤ C * ‖H‖ ^ 2 * |y - x| := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Fintype.card d := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ Nat.cast_nonneg _
  obtain ⟨B, hB⟩ : ∃ B, B = Real.exp (m / 2 * (-(D * Real.log c) + D * (D * (c⁻¹ * ‖Q‖)))) :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = D ^ 4 * c⁻¹ ^ 2 * ‖Q‖ + D ^ 2 * c⁻¹ := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = 2 * D ^ 6 * c⁻¹ ^ 3 * ‖Q‖ + D ^ 4 * c⁻¹ ^ 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ (Real.exp_pos _).le
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hG'0 : 0 ≤ G' := by rw [hG']; positivity
  have hm : (0 : ℝ) ≤ m / 2 := by positivity
  refine ⟨B * ((m / 2 * G) ^ 2 + m / 2 * G'),
    mul_nonneg hB0 (add_nonneg (sq_nonneg _) (mul_nonneg hm hG'0)), fun a H hpsd => ?_⟩
  intro M f g x hx y hy
  have hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0 := fun t ht =>
    ((pow_pos hc _).trans_le (pow_card_le_det_add_smul_one (hpsd t ht) hc.le)).ne'
  have hW : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(M t)⁻¹‖ ≤ c⁻¹ := fun t ht =>
    norm_inv_add_smul_one_le (hpsd t ht) hc
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ B := fun t ht => by
    rw [Real.abs_exp, hB, hD]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (add_le_add (neg_le_neg ?_) ?_) hm)
    · rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hc _) (pow_card_le_det_add_smul_one (hpsd t ht) hc.le)
    · exact (neg_le_abs _).trans
        (abs_trace_le_card (norm_mul_le_card (hW t ht) (le_refl ‖Q‖)))
  have hline : ∀ t ∈ Set.Icc (0 : ℝ) 1, _ := fun t ht => by
    have h := abs_gaussianLikelihood_line_le (Q := Q) (hW t ht) (le_refl ‖H‖)
    simp only [← hD, ← hG, ← hG'] at h
    exact h
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ m / 2 * G * ‖H‖ := fun t ht => by
    simp only [g]
    rw [abs_mul, abs_of_nonneg hm, mul_assoc (m / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hline t ht).1 hm
  refine (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => f s * g s)
    (f' := fun s => f s * g s * g s + f s * (m / 2 * ((-((M s)⁻¹ * H * (M s)⁻¹) * H
        * ((M s)⁻¹ * Q) + (M s)⁻¹ * H * (-((M s)⁻¹ * H * (M s)⁻¹) * Q)).trace
      - (-((M s)⁻¹ * H * (M s)⁻¹) * H).trace)))
    (fun t ht => ?_) (fun t ht => ?_) hx hy
  · have h12 := hasDerivAt_gaussianLikelihood_line m a H Q c (hdet t ht)
    exact (h12.1.mul h12.2).hasDerivWithinAt
  rw [Real.norm_eq_abs, mul_assoc, ← mul_add, abs_mul, show
    B * ((m / 2 * G) ^ 2 + m / 2 * G') * ‖H‖ ^ 2
      = B * ((m / 2 * G * ‖H‖) * (m / 2 * G * ‖H‖) + m / 2 * (G' * ‖H‖ ^ 2)) by ring]
  have hg0 : 0 ≤ m / 2 * G * ‖H‖ := mul_nonneg (mul_nonneg hm hG0) (norm_nonneg _)
  refine mul_le_mul (hf t ht) ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _) hB0
  · rw [abs_mul]
    exact mul_le_mul (hg t ht) (hg t ht) (abs_nonneg _) hg0
  · rw [abs_mul, abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left (hline t ht).2 hm

/-- **The Gaussian likelihood has a uniformly quadratic Taylor remainder** in its covariance, over
positive semidefinite matrices: with `Γ = a + c`, the derivative at `a` is
`h(a) (m / 2) tr ((Γ⁻¹ Q Γ⁻¹ - Γ⁻¹) H)`, the matrix `Ψ` of Eq. (J.168). -/
theorem exists_abs_gaussianLikelihood_sub_le (m : ℕ) (Q : Matrix d d ℝ) {c : ℝ} (hc : 0 < c) :
    let h : Matrix d d ℝ → ℝ := fun K =>
      Real.exp (m / 2 * (-Real.log (K + c • 1).det - ((K + c • 1)⁻¹ * Q).trace))
    ∃ C, ∀ a K : Matrix d d ℝ, a.PosSemidef → K.PosSemidef →
      |h K - h a - h a * (m / 2 * (((a + c • 1)⁻¹ * Q * (a + c • 1)⁻¹ - (a + c • 1)⁻¹)
        * (K - a)).trace)| ≤ C * ‖K - a‖ ^ 2 := by
  intro h
  obtain ⟨C, hC0, hC⟩ := exists_lipschitz_gaussianLikelihood_line m Q hc
  refine ⟨C, fun a K ha hK => ?_⟩
  set H := K - a with hHdef
  have hpsd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (a + t • H).PosSemidef := fun t ht => by
    have : a + t • H = (1 - t) • a + t • K := by rw [hHdef]; module
    rw [this]
    exact (ha.smul (sub_nonneg.2 ht.2)).add (hK.smul ht.1)
  have hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, (a + t • H + c • 1).det ≠ 0 := fun t ht =>
    ((pow_pos hc _).trans_le (pow_card_le_det_add_smul_one (hpsd t ht) hc.le)).ne'
  have key := abs_sub_sub_mul_le_of_lipschitz_deriv (convex_Icc (0 : ℝ) 1)
    (fun t ht => (hasDerivAt_gaussianLikelihood_line m a H Q c (hdet t ht)).1)
    (mul_nonneg hC0 (sq_nonneg _))
    (hC a H hpsd) (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  have h1 : a + (1 : ℝ) • H = K := by rw [hHdef]; module
  have htr : (((a + c • 1)⁻¹ * Q * (a + c • 1)⁻¹ - (a + c • 1)⁻¹) * H).trace
      = ((a + c • 1)⁻¹ * H * ((a + c • 1)⁻¹ * Q)).trace - ((a + c • 1)⁻¹ * H).trace := by
    rw [Matrix.sub_mul, trace_sub, trace_mul_comm ((a + c • 1)⁻¹ * H)]
    simp only [Matrix.mul_assoc]
  rw [htr]
  simpa only [zero_smul, add_zero, h1, sub_zero, mul_one, one_pow, h] using key

end Matrix
