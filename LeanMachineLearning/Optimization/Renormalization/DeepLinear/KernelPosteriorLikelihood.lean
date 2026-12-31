/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.FDeriv.GaussianProcessRegression
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.ParticipationRatio
import LeanMachineLearning.ForMathlib.Analysis.Matrix.GaussianLikelihoodTaylor
public import TauCeti.Analysis.Matrix.MeasurableSpace
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixOps
import LeanMachineLearning.Optimization.Renormalization.DeepLinear.MixedCovariance
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.MixedKernelMoments
import Mathlib.Algebra.Order.Chebyshev

/-!
# The mean top kernel of a Bayesian deep linear network at large width

The hidden kernel `K` of depth `ℓ` of a deep linear network with Gaussian weights is reweighted by
the marginal likelihood of a linear readout with `o` outputs, targets `Y` and noise `c`. To first
order in the inverse widths its posterior mean is shifted by `(∑ j < ℓ, α j) k R k`, where `k` is
the prior mean kernel, `α j` the inverse relative widths and
`R = σ⁻² Γ⁻¹ Y Yᵀ Γ⁻¹ - |o| Γ⁻¹` with `Γ = k + c`. At vanishing noise `k R k` becomes
`σ⁻² Y Yᵀ - |o| k`. These are Eqs. (D.176) and (9.8) of J. Zavatone-Veth, *Statistical mechanics
of Bayesian inference and learning in neural networks* (2024), at the last hidden layer.

## Main results

* `NeuralNetwork.DeepLinear.tendsto_mul_likelihood_kernel_sub`: the first order correction.
* `NeuralNetwork.DeepLinear.tendsto_mul_resolvent_mul_zero_noise`: its limit at vanishing noise.
* `NeuralNetwork.DeepLinear.tendsto_mul_likelihood_dimensionality_sub`: the first order correction
  of the posterior mean dimensionality `tr(K)² / tr(K²)`, the corrected form of (9.9).
-/

@[expose] public section

open Matrix MeasureTheory Filter Topology
open scoped NNReal

namespace NeuralNetwork.DeepLinear

variable {A o : Type*} [Fintype A] [DecidableEq A] [Fintype o]

/-- **The zero noise limit of the kernel correction**, the step from (D.176) to (9.8): for an
invertible kernel `k`, `k R k → s Y Yᵀ - n k`, where `R = s Γ⁻¹ Y Yᵀ Γ⁻¹ - n Γ⁻¹` and
`Γ = k + c`. -/
theorem tendsto_mul_resolvent_mul_zero_noise (k : Matrix A A ℝ) (hk : k.det ≠ 0)
    (Y : Matrix A o ℝ) (s n : ℝ) :
    Tendsto (fun c : ℝ => k * (s • ((k + c • 1)⁻¹ * Y * Yᵀ * (k + c • 1)⁻¹)
        - n • (k + c • 1)⁻¹) * k) (𝓝 0) (𝓝 (s • (Y * Yᵀ) - n • k)) := by
  have hu : IsUnit k.det := isUnit_iff_ne_zero.2 hk
  have hΓ : Tendsto (fun c : ℝ => k + c • (1 : Matrix A A ℝ)) (𝓝 0) (𝓝 k) := by
    have h : Continuous fun c : ℝ => k + c • (1 : Matrix A A ℝ) := by fun_prop
    simpa using h.tendsto 0
  have hinv : Tendsto (fun c : ℝ => (k + c • (1 : Matrix A A ℝ))⁻¹) (𝓝 0) (𝓝 k⁻¹) :=
    (continuousAt_matrix_inv k (by
      rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hk)).tendsto.comp hΓ
  have hcont : Continuous fun G : Matrix A A ℝ => k * (s • (G * Y * Yᵀ * G) - n • G) * k := by
    fun_prop
  have h : k * (s • (k⁻¹ * Y * Yᵀ * k⁻¹) - n • k⁻¹) * k = s • (Y * Yᵀ) - n • k := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hu, nonsing_inv_mul _ hu, Matrix.mul_one]
  exact h ▸ (hcont.tendsto _).comp hinv

/-- The marginal likelihood is bounded on positive semidefinite kernels. -/
private lemma norm_likelihood_le (Y : Matrix A o ℝ) {c σ2 n : ℝ} (hc : 0 < c) (hσ : 0 ≤ σ2)
    (hn : 0 ≤ n) {K : Matrix A A ℝ} (hK : K.PosSemidef) :
    ‖(K + c • 1).det ^ (-n / 2)
        * Real.exp (-(Yᵀ * (K + c • 1)⁻¹ * Y).trace / (2 * σ2))‖
      ≤ (c ^ Fintype.card A) ^ (-n / 2) := by
  have hdet := pow_card_le_det_add_smul_one hK hc.le
  have hpsd : (K + c • (1 : Matrix A A ℝ))⁻¹.PosSemidef :=
    (hK.add (PosSemidef.one.smul hc.le)).inv
  have htr : 0 ≤ (Yᵀ * (K + c • 1)⁻¹ * Y).trace := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (hpsd.conjTranspose_mul_mul_same Y).trace_nonneg
  have hpos : 0 < c ^ Fintype.card A := pow_pos hc _
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hpos.le.trans hdet) _)
    (Real.exp_pos _).le)]
  refine (mul_le_of_le_one_right (Real.rpow_nonneg (hpos.le.trans hdet) _) ?_).trans
    (Real.rpow_le_rpow_of_nonpos hpos hdet (by linarith))
  exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private lemma measurable_likelihood (Y : Matrix A o ℝ) (c σ2 n : ℝ) :
    Measurable fun t : A → A → ℝ => (Matrix.of t + c • 1).det ^ (-n / 2)
      * Real.exp (-(Yᵀ * (Matrix.of t + c • 1)⁻¹ * Y).trace / (2 * σ2)) := by
  have hM : Measurable fun t : A → A → ℝ => Matrix.of t + c • (1 : Matrix A A ℝ) := by
    have h : Continuous fun t : A → A → ℝ => Matrix.of t := continuous_id
    exact (h.add continuous_const).measurable
  have htr := (((measurable_const (a := Yᵀ)).matrix_mul
    (TauCeti.measurable_matrix_inv.comp hM)).matrix_mul (measurable_const (a := Y))).matrix_trace
  have hdet : Measurable fun t : A → A → ℝ => (Matrix.of t + c • 1).det :=
    (continuous_id.matrix_det.measurable).comp hM
  exact (hdet.pow_const _).mul (Real.measurable_exp.comp (htr.neg.div_const _))

/-- The derivative `R` of the log-likelihood in the kernel is symmetric. -/
private lemma isSymm_likelihood_resolvent (Y : Matrix A o ℝ) {k : Matrix A A ℝ} (hk : k.IsSymm)
    (c s n : ℝ) :
    (s • ((k + c • 1)⁻¹ * Y * Yᵀ * (k + c • 1)⁻¹) - n • (k + c • 1)⁻¹).IsSymm := by
  have hΓi : ((k + c • (1 : Matrix A A ℝ))⁻¹).IsSymm := (hk.add (isSymm_one.smul c)).inv
  refine (IsSymm.smul ?_ _).sub (hΓi.smul _)
  simp only [IsSymm, transpose_mul, transpose_transpose, hΓi.eq, Matrix.mul_assoc]

private lemma contDiffAt_likelihood (Y : Matrix A o ℝ) {c σ2 n : ℝ} {t : A → A → ℝ}
    (ht : 0 < ((Matrix.of t).submatrix id id + c • 1).det) :
    ContDiffAt ℝ 2 (fun s : A → A → ℝ => (Matrix.of s + c • 1).det ^ (-n / 2)
      * Real.exp (-(Yᵀ * (Matrix.of s + c • 1)⁻¹ * Y).trace / (2 * σ2))) t :=
  (fderiv_regression_likelihood (B := A) (σ2 := σ2) id Y (t := t) ht 0 n).1

omit [DecidableEq A] in
/-- Pairing the Wishart covariance of a kernel with a symmetric matrix. -/
private lemma trace_of_wishart_mul (k R : Matrix A A ℝ) (hk : k.IsSymm) (hR : R.IsSymm)
    (s : ℝ) (a b : A) :
    (Matrix.of (fun c d => s * (k a c * k b d + k a d * k b c)) * R).trace
      = 2 * s * (k * R * k) a b := by
  have h1 : ∑ c, ∑ d, k a c * k b d * R d c = (k * R * k) a b := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by
      rw [hk.apply b d, hR.apply c d]
      ring
  have h2 : ∑ c, ∑ d, k a d * k b c * R d c = (k * R * k) a b := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by
      rw [hk.apply b c]
      ring
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply (M := Matrix.of _), of_apply,
    mul_assoc s, add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  ring

/-- **The posterior mean top kernel to first order in the inverse widths**, (D.176) at every
depth. Let the widths be at least `m` with `r ≤ C m` and `r / n⁽ˡ⁺¹⁾ → α l`, let the input kernel
be `G` and `k = Cw^ℓ G`. Reweighting the law of the kernel of depth `ℓ` by the marginal likelihood
of `o` linear outputs gives `r (⟨K⟩ - k) → (∑ j < ℓ, α j) k R k`. -/
theorem tendsto_mul_likelihood_kernel_sub {I : Type*} (Cw : ℝ≥0) (n : I → ℕ → ℕ)
    (D : ∀ i, A → Fin (n i 0) → ℝ) (hn : ∀ i ℓ, 0 < n i ℓ) {G : A → A → ℝ}
    (hG : ∀ i, normalizedGram (D i) = G) {l : Filter I} {r : I → ℝ} (hr : Tendsto r l atTop)
    {α : ℕ → ℝ} (hα : ∀ ℓ, Tendsto (fun i => r i / n i (ℓ + 1)) l (𝓝 (α ℓ))) {C : ℝ}
    (hrm : ∀ᶠ i in l, ∃ m : ℕ, 0 < m ∧ (∀ j, m ≤ n i j) ∧ r i ≤ C * m)
    (Y : Matrix A o ℝ) {c σ2 : ℝ} (hc : 0 < c) (hσ : 0 < σ2) (ℓ : ℕ)
    (hpsd : ((Cw : ℝ) ^ ℓ • Matrix.of G).PosSemidef) (a b : A) :
    let k : Matrix A A ℝ := (Cw : ℝ) ^ ℓ • Matrix.of G
    let w := fun t : A → A → ℝ => (Matrix.of t + c • 1).det ^ (-(Fintype.card o : ℝ) / 2)
      * Real.exp (-(Yᵀ * (Matrix.of t + c • 1)⁻¹ * Y).trace / (2 * σ2))
    let law := fun i => mixedLinearLaw Cw (fun _ : Unit => (id : A → A)) (fun _ => 1) (n i) (D i) ℓ
    let R := σ2⁻¹ • ((k + c • 1)⁻¹ * Y * Yᵀ * (k + c • 1)⁻¹)
      - (Fintype.card o : ℝ) • (k + c • 1)⁻¹
    Tendsto (fun i => r i *
      ((∫ z, normalizedGram z a b * w (normalizedGram z) ∂law i)
          / (∫ z, w (normalizedGram z) ∂law i) - k a b)) l
      (𝓝 ((∑ j ∈ Finset.range ℓ, α j) * (k * R * k) a b)) := by
  intro k w law R
  have hks : k.IsSymm :=
    (conjTranspose_eq_transpose_of_trivial k).symm.trans hpsd.isHermitian
  set K : ℕ → A → A → ℝ := fun j x y => (Cw : ℝ) ^ j * G x y with hK
  set W : ℕ → A → A → A → A → ℝ := fun j x y z u => (Cw : ℝ) ^ (2 * j)
    * (∑ i ∈ Finset.range j, α i) * (G x z * G y u + G x u * G y z) with hW
  have hΓ : (k + c • (1 : Matrix A A ℝ)).PosDef :=
    Matrix.PosDef.posSemidef_add hpsd (PosDef.one.smul hc)
  have hdet : 0 < ((Matrix.of (K ℓ)).submatrix id id + c • 1).det := hΓ.det_pos
  have hwd := fderiv_regression_likelihood (B := A) (σ2 := σ2) id Y (t := K ℓ) hdet
    (W ℓ a b) (Fintype.card o : ℝ)
  have h := tendsto_mul_reweighted_kernel_sub_mixedLinearLaw (Cw := Cw)
    (τ := fun _ : Unit => (id : A → A)) (v := fun _ => 1) (n := n) (D := D) (G := G) (k := K)
    (fun _ => zero_le_one) hn hG (by simp [hK]) (fun j x y => by simp [hK, pow_succ', mul_assoc])
    hr hα hrm
    (W := W) (by simp [hW]) (fun j x y z u => by
      simp only [hW, hK, Fintype.sum_unique, id_eq, Finset.sum_range_succ]
      ring) ℓ (w := w) hwd.1 (measurable_likelihood Y c σ2 _)
    (M := (c ^ Fintype.card A) ^ (-(Fintype.card o : ℝ) / 2))
    (fun t ht => norm_likelihood_le Y hc hσ.le (Nat.cast_nonneg _) ht) (by
      exact (mul_pos (Real.rpow_pos_of_pos hdet _) (Real.exp_pos _)).ne') a b
  refine h.trans_eq (congrArg 𝓝 ?_)
  have hw0 : w (K ℓ) ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hdet _) (Real.exp_pos _)).ne'
  rw [show fderiv ℝ w (K ℓ) (W ℓ a b) = w (K ℓ) * ((Matrix.of (W ℓ a b) * R).trace / 2) from
    hwd.2, mul_div_cancel_left₀ _ hw0]
  have hW' : Matrix.of (W ℓ a b) = Matrix.of fun x y =>
      (∑ i ∈ Finset.range ℓ, α i) * (k a x * k b y + k a y * k b x) := by
    ext x y
    simp only [hW, k, of_apply, Matrix.smul_apply, smul_eq_mul, pow_mul']
    ring
  have hRs : R.IsSymm := isSymm_likelihood_resolvent Y hks c σ2⁻¹ _
  rw [hW', trace_of_wishart_mul k R hks hRs]
  ring

omit [DecidableEq A] in
/-- The dimensionality of a positive semidefinite matrix is at most its size. -/
private lemma norm_dimensionality_le {t : A → A → ℝ} (ht : (Matrix.of t).PosSemidef) :
    ‖(∑ a, t a a) ^ 2 / ∑ a, ∑ b, t a b * t b a‖ ≤ Fintype.card A := by
  have hs : ∀ a b, t b a = t a b := fun a b => ht.isHermitian.apply a b
  have h0 : 0 ≤ ∑ a, ∑ b, t a b * t b a := Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => hs a b ▸ mul_self_nonneg _
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) h0)]
  refine div_le_of_le_mul₀ h0 (Nat.cast_nonneg _) ?_
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _))
  rw [sq]
  exact Finset.single_le_sum (f := fun b => t a b * t b a)
    (fun b _ => hs a b ▸ mul_self_nonneg _) (Finset.mem_univ a)

omit [DecidableEq A] in
/-- `tr x` and `tr (x y)` as continuous forms on the functions `A → A → ℝ`. -/
private lemma exists_trace_forms :
    ∃ (τ : (A → A → ℝ) →L[ℝ] ℝ) (β : (A → A → ℝ) →L[ℝ] (A → A → ℝ) →L[ℝ] ℝ),
      (∀ x, τ x = ∑ a, x a a) ∧ (∀ x y, β x y = ∑ a, ∑ b, x a b * y b a)
        ∧ ∀ x y, β x y = β y x := by
  let e : A → A → (A → A → ℝ) →L[ℝ] ℝ := fun a b =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) b).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => A → ℝ) a)
  refine ⟨∑ a, e a a, ∑ a, ∑ b, (e a b).smulRight (e b a), fun x => by simp [e],
    fun x y => by simp [e], fun x y => ?_⟩
  simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, mul_comm]

omit [DecidableEq A] in
/-- The derivative of the dimensionality at `k`. -/
private lemma fderiv_dimensionality_apply (k : Matrix A A ℝ) (hq : (k * k).trace ≠ 0)
    (H : A → A → ℝ) :
    fderiv ℝ (fun t : A → A → ℝ => (∑ a, t a a) ^ 2 / ∑ a, ∑ b, t a b * t b a) k H
      = 2 * k.trace / (k * k).trace * (∑ a, H a a)
        - 2 * k.trace ^ 2 / (k * k).trace ^ 2 * (k * Matrix.of H).trace := by
  obtain ⟨τ, β, hτ, hβ, hsymm⟩ := exists_trace_forms (A := A)
  have hg : (fun t : A → A → ℝ => (∑ a, t a a) ^ 2 / ∑ a, ∑ b, t a b * t b a)
      = fun y => τ y ^ 2 / β y y := funext fun y => by simp only [hτ, hβ]
  have hβk : β k k = (k * k).trace := (hβ _ _).trans rfl
  rw [hg, fderiv_sq_div_bilin τ β hsymm (x := k) (hβk ▸ hq), hβk]
  simp only [_root_.sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hτ H, show τ k = k.trace from hτ k,
    show β k H = (k * Matrix.of H).trace from (hβ k H).trans rfl]

/-- The Hessian of the dimensionality at `k` on a matrix unit and the matching covariance. -/
private lemma fderiv_fderiv_dimensionality_apply (k : Matrix A A ℝ) (hk : k.IsSymm)
    (hq : (k * k).trace ≠ 0) (s : ℝ) (a b : A) :
    let t := k.trace
    let q := (k * k).trace
    fderiv ℝ (fderiv ℝ fun t : A → A → ℝ => (∑ a, t a a) ^ 2 / ∑ a, ∑ b, t a b * t b a) k
        (Pi.single a (Pi.single b 1)) (fun x y => s * (k a x * k b y + k a y * k b x))
      = 4 * s / q * ((if a = b then 1 else 0) * (k * k) a b)
        - 8 * s * t / q ^ 2 * ((k * k) a b * k b a)
        - 8 * s * t / q ^ 2 * ((if a = b then 1 else 0) * (k * k * k) a b)
        - 2 * s * t ^ 2 / q ^ 2 * (k a b * k a b + k a a * k b b)
        + 16 * s * t ^ 2 / q ^ 3 * ((k * k * k) a b * k b a) := by
  intro t q
  obtain ⟨τ, β, hτ, hβ, hsymm⟩ := exists_trace_forms (A := A)
  have hg : (fun t : A → A → ℝ => (∑ a, t a a) ^ 2 / ∑ a, ∑ b, t a b * t b a)
      = fun y => τ y ^ 2 / β y y := funext fun y => by simp only [hτ, hβ]
  have hmat : ∀ x y : A → A → ℝ, β x y = (Matrix.of x * Matrix.of y).trace := fun x y => by
    rw [hβ]
    rfl
  set W : A → A → ℝ := fun x y => s * (k a x * k b y + k a y * k b x) with hW
  have hτk : τ k = t := hτ k
  have hβk : β k k = q := hmat k k
  have hτe : τ (Pi.single a (Pi.single b 1)) = if a = b then 1 else 0 := by
    rw [hτ]
    simp only [Pi.single_apply, ite_apply, Pi.zero_apply]
    split_ifs with h
    · simp [h]
    · exact Finset.sum_eq_zero fun x _ => by split_ifs with h1 h2 <;> simp_all
  have hβe : ∀ x : A → A → ℝ, β x (Pi.single a (Pi.single b 1)) = x b a := fun x => by
    rw [hβ]
    simp [Pi.single_apply, ite_apply, mul_ite, Finset.sum_ite_eq']
  have hτW : τ W = 2 * s * (k * k) a b := by
    rw [hτ, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      simp only [hW, hk.apply b x]
      ring
  have hβW : β k W = 2 * s * (k * k * k) a b :=
    ((hmat k W).trans (trace_mul_comm _ _)).trans (trace_of_wishart_mul k k hk hk s a b)
  have hβeW : β (Pi.single a (Pi.single b 1)) W = s * (k a b * k a b + k a a * k b b) := by
    rw [hsymm, hβe]
    simp only [hW, hk.apply a b]
  rw [hg, fderiv_fderiv_sq_div_bilin_apply τ β hsymm (x := k) (hβk ▸ hq), hτk, hβk, hτe,
    hτW, hβe k, hβW, hβeW]
  ring

/-- The Hessian of the dimensionality at `k`, paired with the Wishart covariance of a kernel. -/
private lemma sum_fderiv_fderiv_dimensionality (k : Matrix A A ℝ) (hk : k.IsSymm)
    (ht : k.trace ≠ 0) (hq : (k * k).trace ≠ 0) (s : ℝ) :
    let g := fun t : A → A → ℝ => (∑ a, t a a) ^ 2 / ∑ a, ∑ b, t a b * t b a
    let t := k.trace
    let q := (k * k).trace
    (∑ a, ∑ b, fderiv ℝ (fderiv ℝ g) k (Pi.single a (Pi.single b 1))
        (fun x y => s * (k a x * k b y + k a y * k b x))) / 2
      = s * (t ^ 2 / q) * (2 * q / t ^ 2 - t ^ 2 / q - 1 - 8 * (k * k * k).trace / (t * q)
        + 8 * (k * k * k * k).trace / q ^ 2) := by
  intro g t q
  have hδ : ∀ M : Matrix A A ℝ, ∑ a, ∑ b, (if a = b then 1 else 0) * M a b = M.trace :=
    fun M => by simp [Matrix.trace]
  have htr : ∀ M : Matrix A A ℝ, ∑ a, ∑ b, M a b * k b a = (M * k).trace := fun M => rfl
  have hsq : ∑ a, ∑ b, k a b * k a b = q := Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => show _ = k a b * k b a by rw [hk.apply a b]
  have hsq' : ∑ a, k a a * ∑ b, k b b = t ^ 2 := by
    rw [← Finset.sum_mul, sq]
    rfl
  simp only [g, fderiv_fderiv_dimensionality_apply k hk hq s, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hδ, htr, hsq, hsq']
  change (4 * s / q * q - 8 * s * t / q ^ 2 * (k * k * k).trace
      - 8 * s * t / q ^ 2 * (k * k * k).trace - 2 * s * t ^ 2 / q ^ 2 * (q + t ^ 2)
      + 16 * s * t ^ 2 / q ^ 3 * (k * k * k * k).trace) / 2 = _
  have ht' : t ≠ 0 := ht
  have hq' : q ≠ 0 := hq
  field_simp
  ring

/-- The two derivative terms of the first order expansion of the mean dimensionality, for a
reweighting whose derivative on the covariance is `w S (k R k)`. -/
private lemma dimensionality_limit (k R : Matrix A A ℝ) (hk : k.IsSymm) (ht : k.trace ≠ 0)
    (hq : (k * k).trace ≠ 0) (S w : ℝ) (hw : w ≠ 0) (dw : A → A → ℝ)
    (hdw : ∀ a b, dw a b = w * (S * (k * R * k) a b)) :
    let g := fun t : A → A → ℝ => (∑ a, t a a) ^ 2 / ∑ a, ∑ b, t a b * t b a
    let t := k.trace
    let q := (k * k).trace
    (∑ a, ∑ b, fderiv ℝ (fderiv ℝ g) k (Pi.single a (Pi.single b 1))
          (fun x y => S * (k a x * k b y + k a y * k b x))) / 2
        + (∑ a, ∑ b, fderiv ℝ g k (Pi.single a (Pi.single b 1)) * dw a b) / w
      = S * (t ^ 2 / q) * (2 * q / t ^ 2 - t ^ 2 / q - 1 - 8 * (k * k * k).trace / (t * q)
        + 8 * (k * k * k * k).trace / q ^ 2
        + 2 * ((k * R * k).trace / t - (k * (k * R * k)).trace / q)) := by
  intro g t q
  have hsecond : ∑ a, ∑ b, fderiv ℝ g k (Pi.single a (Pi.single b 1)) * dw a b
      = w * (S * fderiv ℝ g k fun a b => (k * R * k) a b) := by
    have hsum : (fun a b => (k * R * k) a b) = ∑ a, ∑ b,
        (k * R * k) a b • (Pi.single a (Pi.single b 1) : A → A → ℝ) := by
      ext x y
      simp [Finset.sum_apply, Pi.single_apply, ite_apply, Finset.sum_ite_eq]
    rw [hsum]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, hdw]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hsecond, mul_div_cancel_left₀ _ hw, sum_fderiv_fderiv_dimensionality k hk ht hq S,
    fderiv_dimensionality_apply k hq]
  change S * (t ^ 2 / q) * _ + S * (2 * t / q * (k * R * k).trace
    - 2 * t ^ 2 / q ^ 2 * (k * (k * R * k)).trace) = _
  have hqk : (k * k).trace = q := rfl
  have htk : k.trace = t := rfl
  have ht' : t ≠ 0 := ht
  have hq' : q ≠ 0 := hq
  clear_value t q
  simp only [hqk, htk]
  field_simp

/-- **The posterior mean dimensionality to first order**, the corrected form of (9.9). In the
setting of `tendsto_mul_likelihood_kernel_sub`, with `d(K) = tr(K)² / tr(K²)`, `t = tr k`,
`q = tr k²` and `S = ∑ j < ℓ, α j`,

`r (⟨d(K)⟩ - d(k)) → S d(k) (2 q / t² - t² / q - 1 - 8 tr k³ / (t q) + 8 tr k⁴ / q²
  + 2 (tr (k R k) / t - tr (k (k R k)) / q))`.

The terms with `R` come from the shift of the mean kernel and are those of (9.9). The others come
from the fluctuations of the kernel, whose covariance is of first order by (9.12); they do not
vanish for `k` proportional to the identity. -/
theorem tendsto_mul_likelihood_dimensionality_sub {I : Type*} (Cw : ℝ≥0) (n : I → ℕ → ℕ)
    (D : ∀ i, A → Fin (n i 0) → ℝ) (hn : ∀ i ℓ, 0 < n i ℓ) {G : A → A → ℝ}
    (hG : ∀ i, normalizedGram (D i) = G) {l : Filter I} {r : I → ℝ} (hr : Tendsto r l atTop)
    {α : ℕ → ℝ} (hα : ∀ ℓ, Tendsto (fun i => r i / n i (ℓ + 1)) l (𝓝 (α ℓ))) {C : ℝ}
    (hrm : ∀ᶠ i in l, ∃ m : ℕ, 0 < m ∧ (∀ j, m ≤ n i j) ∧ r i ≤ C * m)
    (Y : Matrix A o ℝ) {c σ2 : ℝ} (hc : 0 < c) (hσ : 0 < σ2) (ℓ : ℕ)
    (hpsd : ((Cw : ℝ) ^ ℓ • Matrix.of G).PosSemidef) (h0 : (Cw : ℝ) ^ ℓ • Matrix.of G ≠ 0) :
    let k : Matrix A A ℝ := (Cw : ℝ) ^ ℓ • Matrix.of G
    let w := fun t : A → A → ℝ => (Matrix.of t + c • 1).det ^ (-(Fintype.card o : ℝ) / 2)
      * Real.exp (-(Yᵀ * (Matrix.of t + c • 1)⁻¹ * Y).trace / (2 * σ2))
    let g := fun t : A → A → ℝ => (∑ a, t a a) ^ 2 / ∑ a, ∑ b, t a b * t b a
    let law := fun i => mixedLinearLaw Cw (fun _ : Unit => (id : A → A)) (fun _ => 1) (n i) (D i) ℓ
    let R := σ2⁻¹ • ((k + c • 1)⁻¹ * Y * Yᵀ * (k + c • 1)⁻¹)
      - (Fintype.card o : ℝ) • (k + c • 1)⁻¹
    let t := k.trace
    let q := (k * k).trace
    Tendsto (fun i => r i *
      ((∫ z, g (normalizedGram z) * w (normalizedGram z) ∂law i)
          / (∫ z, w (normalizedGram z) ∂law i) - g k)) l
      (𝓝 ((∑ j ∈ Finset.range ℓ, α j) * (t ^ 2 / q) *
        (2 * q / t ^ 2 - t ^ 2 / q - 1 - 8 * (k * k * k).trace / (t * q)
          + 8 * (k * k * k * k).trace / q ^ 2
          + 2 * ((k * R * k).trace / t - (k * (k * R * k)).trace / q)))) := by
  intro k w g law R t q
  have hks : k.IsSymm :=
    (conjTranspose_eq_transpose_of_trivial k).symm.trans hpsd.isHermitian
  have ht : t ≠ 0 := fun h => h0 (hpsd.trace_eq_zero_iff.1 h)
  have hq : q ≠ 0 := fun h => by
    have hk : kᴴ = k := hpsd.isHermitian
    exact h0 (trace_conjTranspose_mul_self_eq_zero_iff.1 (by rw [hk]; exact h))
  set K : ℕ → A → A → ℝ := fun j x y => (Cw : ℝ) ^ j * G x y with hK
  set W : ℕ → A → A → A → A → ℝ := fun j x y z u => (Cw : ℝ) ^ (2 * j)
    * (∑ i ∈ Finset.range j, α i) * (G x z * G y u + G x u * G y z) with hW
  have hΓ : (k + c • (1 : Matrix A A ℝ)).PosDef :=
    Matrix.PosDef.posSemidef_add hpsd (PosDef.one.smul hc)
  have hdet : 0 < ((Matrix.of (K ℓ)).submatrix id id + c • 1).det := hΓ.det_pos
  have hw0 : w (K ℓ) ≠ 0 := (mul_pos (Real.rpow_pos_of_pos hdet _) (Real.exp_pos _)).ne'
  have hwd := fun a b => fderiv_regression_likelihood (B := A) (σ2 := σ2) id Y (t := K ℓ) hdet
    (W ℓ a b) (Fintype.card o : ℝ)
  have hgk : ContDiffAt ℝ 2 g (K ℓ) := by
    obtain ⟨τ, β, hτ, hβ, -⟩ := exists_trace_forms (A := A)
    have hg : g = fun y => τ y ^ 2 / β y y := funext fun y => by simp only [g, hτ, hβ]
    have hβk : β (K ℓ) (K ℓ) = q := (hβ _ _).trans rfl
    exact hg ▸ contDiffAt_sq_div_bilin τ β (hβk ▸ hq)
  have hgm : Measurable g := by fun_prop
  have h := tendsto_mul_reweighted_observable_sub_mixedLinearLaw (Cw := Cw)
    (τ := fun _ : Unit => (id : A → A)) (v := fun _ => 1) (n := n) (D := D) (G := G) (k := K)
    (fun _ => zero_le_one) hn hG (by simp [hK]) (fun j x y => by simp [hK, pow_succ', mul_assoc])
    hr hα hrm
    (W := W) (by simp [hW]) (fun j x y z u => by
      simp only [hW, hK, Fintype.sum_unique, id_eq, Finset.sum_range_succ]
      ring) ℓ (g := g) (w := w) (Mg := Fintype.card A)
    (Mw := (c ^ Fintype.card A) ^ (-(Fintype.card o : ℝ) / 2)) hgk hgm
    (fun t ht => (norm_dimensionality_le ht).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))))
    (contDiffAt_likelihood Y hdet) (measurable_likelihood Y c σ2 _)
    (fun t ht => norm_likelihood_le Y hc hσ.le (Nat.cast_nonneg _) ht) hw0
  refine h.trans_eq (congrArg 𝓝 ?_)
  set S : ℝ := ∑ j ∈ Finset.range ℓ, α j with hS
  have hWk : ∀ a b, W ℓ a b = fun x y => S * (k a x * k b y + k a y * k b x) := fun a b => by
    ext x y
    simp only [hW, k, Matrix.smul_apply, of_apply, smul_eq_mul, pow_mul', ← hS]
    ring
  have hRs : R.IsSymm := isSymm_likelihood_resolvent Y hks c σ2⁻¹ _
  have hDw : ∀ a b, fderiv ℝ w (K ℓ) (W ℓ a b) = w (K ℓ) * (S * (k * R * k) a b) := fun a b => by
    refine (show fderiv ℝ w (K ℓ) (W ℓ a b) = w (K ℓ) * ((Matrix.of (W ℓ a b) * R).trace / 2) from
      (hwd a b).2).trans ?_
    rw [hWk, trace_of_wishart_mul k R hks hRs]
    ring
  refine Eq.trans ?_ (dimensionality_limit k R hks ht hq S (w (K ℓ)) hw0
    (fun a b => fderiv ℝ w (K ℓ) (W ℓ a b)) hDw)
  simp only [hWk]
  rfl

end NeuralNetwork.DeepLinear
