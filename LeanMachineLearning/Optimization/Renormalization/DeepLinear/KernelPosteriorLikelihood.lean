/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.FDeriv.GaussianProcessRegression
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.MixedCovariance
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant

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
  have hdet : c ^ Fintype.card A ≤ (K + c • 1).det := by
    have h := (PosSemidef.one.smul hc.le : (c • (1 : Matrix A A ℝ)).PosSemidef).det_le_det_add hK
    rwa [det_smul, det_one, mul_one, add_comm] at h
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
  have hM : Continuous fun t : A → A → ℝ => Matrix.of t + c • (1 : Matrix A A ℝ) := by
    have h : Continuous fun t : A → A → ℝ => Matrix.of t := continuous_id
    fun_prop
  have hdet : Measurable fun t : A → A → ℝ => (Matrix.of t + c • 1).det :=
    hM.matrix_det.measurable
  have hadj := ((continuous_const (y := Yᵀ)).matrix_mul
    (hM.matrix_adjugate) |>.matrix_mul (continuous_const (y := Y))).matrix_trace.measurable
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  exact (hdet.pow_const _).mul (Real.measurable_exp.comp
    (((hdet.inv.mul hadj).neg).div_const _))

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
  have hRs : R.IsSymm := by
    have hΓi : ((k + c • (1 : Matrix A A ℝ))⁻¹).IsSymm :=
      (hks.add (isSymm_one.smul c)).inv
    refine (IsSymm.smul ?_ _).sub (hΓi.smul _)
    simp only [IsSymm, transpose_mul, transpose_transpose, hΓi.eq, Matrix.mul_assoc]
  rw [hW', trace_of_wishart_mul k R hks hRs]
  ring

end NeuralNetwork.DeepLinear
