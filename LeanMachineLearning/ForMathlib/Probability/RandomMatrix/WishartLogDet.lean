/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.LogDet
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.RandomMeasureConvergence
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.ConcaveTilt
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.MarchenkoPasturConvergence
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial

/-!
# The determinant of a shifted Wishart matrix in the large dimension limit

Let `X` be an `M × N` matrix with independent standardised entries, `M / N → α > 0`, `λ < 0`, and
let `q > 0` solve `α λ q² + (λ + α - 1) q + 1 = 0` (so that `q` is the Stieltjes transform of the
Marchenko–Pastur law at `λ`).

* `tendsto_integral_abs_log_det_wishart_sub`: `M⁻¹ log det (X Xᵀ / N + c)` converges in `L¹` to the
  integral of `log (x + c)` for the Marchenko–Pastur law, for entries with four moments.
* `tendsto_integral_log_det_wishart`: the **quenched** limit
  `M⁻¹ 𝔼 log det (X Xᵀ / N - λ) → -(1 + log q + λ q - α⁻¹ log (1 + α q))`, for entries with four
  moments.
* `tendsto_log_integral_det_rpow_wishart`: the **annealed** limit, for Gaussian entries and every
  real `t`,
  `M⁻¹ log 𝔼 det (X Xᵀ / N - λ)^(-t/2) → (t/2) (1 + log q + λ q - α⁻¹ log (1 + α q))`.
  The right side is the replica symmetric value of the replica computation of
  Krzakala–Zdeborová, Exercise 3.1, with `t` the number of replicas.

The two limits agree up to the factor `-t/2`: `log det` is `O (1)`-concentrated, so the
exchange of the logarithm and the expectation costs nothing at the scale `M`. The quenched limit
follows from the weak convergence of the spectral measures to the Marchenko–Pastur law. The
logarithm is not bounded, but it is small compared with `|x|`, and `𝔼 tr (X Xᵀ / N) = M`. So the
general theorem `MeasureTheory.tendsto_integral_abs_integral_sub_of_le_add_mul` applies.
-/

@[expose] public section

open TauCeti.Probability

open MeasureTheory Filter Matrix Set
open scoped Topology NNReal ComplexOrder

namespace ProbabilityTheory

section Spectrum

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

omit [Fintype m] [DecidableEq m] in
/-- `X Xᵀ / N` is positive semidefinite. -/
private theorem posSemidef_wishart_ofReal [Finite m] (y : m × n → ℝ) :
    ((((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) • (Matrix.of (fun i j => (y (i, j) : ℂ)) *
      (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ)).PosSemidef := by
  have h : (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ
      = (Matrix.of (fun i j => (y (i, j) : ℂ)))ᴴ := by
    ext i j
    simp
  rw [h]
  have := Fintype.ofFinite m
  exact (posSemidef_self_mul_conjTranspose _).smul (Complex.zero_le_real.2 (by positivity))

/-- `det (X Xᵀ / N + c)` is the product of the `μ i + c` over the eigenvalues. -/
private theorem det_smul_one_add_wishart (c : ℝ) (y : m × n → ℝ) :
    (c • (1 : Matrix m m ℝ) + (Fintype.card n : ℝ)⁻¹ • (Matrix.of (fun i j => y (i, j)) *
      (Matrix.of (fun i j => y (i, j)))ᵀ)).det
      = ∏ i, ((isHermitian_smul_mul_transpose_ofReal ((Fintype.card n : ℝ)⁻¹) y).eigenvalues i
        + c) := by
  apply Complex.ofReal_injective
  have h := (isHermitian_smul_mul_transpose_ofReal ((Fintype.card n : ℝ)⁻¹)
    y).det_add_smul_one (c : ℂ)
  push_cast at h ⊢
  refine Eq.trans ?_ h
  rw [← Complex.ofRealHom_eq_coe, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply, apply_ite ((↑) : ℝ → ℂ), add_comm]

/-- The trace of `X Xᵀ / N`. -/
private theorem sum_eigenvalues_wishart (y : m × n → ℝ) :
    ∑ i, (isHermitian_smul_mul_transpose_ofReal ((Fintype.card n : ℝ)⁻¹) y).eigenvalues i
      = (Fintype.card n : ℝ)⁻¹ * ∑ p, y p ^ 2 := by
  apply Complex.ofReal_injective
  have h := (isHermitian_smul_mul_transpose_ofReal ((Fintype.card n : ℝ)⁻¹)
    y).trace_eq_sum_eigenvalues
  push_cast at h ⊢
  refine h.symm.trans ?_
  rw [trace_smul, smul_eq_mul, Fintype.sum_prod_type]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, of_apply, sq]

/-- The eigenvalues of `X Xᵀ / N` are measurable in the entries of `X`. -/
private theorem measurable_eigenvalues_wishart : Measurable fun y : m × n → ℝ =>
    (isHermitian_smul_mul_transpose_ofReal ((Fintype.card n : ℝ)⁻¹) y).eigenvalues := by
  refine measurable_pi_iff.2 fun i => Matrix.IsHermitian.measurable_eigenvalues
    (A := fun y : m × n → ℝ => (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) •
      (Matrix.of (fun i j => (y (i, j) : ℂ)) * (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ))
    (fun y => isHermitian_smul_mul_transpose_ofReal _ y) (fun a b => ?_) i
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  fun_prop

omit [DecidableEq m] in
/-- The normalised trace of `X Xᵀ / N` is integrable with mean at most `1`. -/
private theorem integrable_and_integral_sum_sq_wishart_le {ν : m × n → Measure ℝ}
    [∀ p, IsProbabilityMeasure (ν p)] (h2 : ∀ p, ∫ y, y ^ 2 ∂ν p = 1)
    (h4 : ∀ p, MemLp (fun y => y) 4 (ν p)) :
    Integrable (fun y : m × n → ℝ =>
        (Fintype.card m : ℝ)⁻¹ * ((Fintype.card n : ℝ)⁻¹ * ∑ p, y p ^ 2)) (Measure.pi ν) ∧
      ∫ y : m × n → ℝ, (Fintype.card m : ℝ)⁻¹ * ((Fintype.card n : ℝ)⁻¹ * ∑ p, y p ^ 2)
        ∂Measure.pi ν ≤ 1 := by
  have hsq (p) : Integrable (fun y : m × n → ℝ => y p ^ 2) (Measure.pi ν) :=
    integrable_comp_eval (μ := ν) (i := p)
      (((h4 p).mono_exponent (p := 2) (by norm_num)).integrable_sq)
  have h (p) : ∫ y, y p ^ 2 ∂Measure.pi ν = 1 :=
    (integral_comp_eval (μ := ν) (i := p) (f := fun y => y ^ 2) (by fun_prop)).trans (h2 p)
  refine ⟨((integrable_finsetSum _ fun p _ => hsq p).const_mul _).const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun p _ => hsq p]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, mul_one,
    Nat.cast_mul]
  rw [mul_left_comm (Fintype.card n : ℝ)⁻¹, ← mul_assoc]
  exact (mul_le_mul inv_mul_le_one inv_mul_le_one (by positivity) zero_le_one).trans_eq (one_mul 1)

/-- **The annealed and the quenched average of `log det` differ by `O (1 / M + 1 / N)`** for a
Gaussian matrix, because `log det (X Xᵀ / N + c)` is a Lipschitz function of the entries. -/
private theorem abs_log_integral_det_rpow_sub_le (hM : (0 : ℝ) < Fintype.card m)
    (hN : (0 : ℝ) < Fintype.card n) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    |(Fintype.card m : ℝ)⁻¹ * Real.log (∫ y : m × n → ℝ,
        (c • (1 : Matrix m m ℝ) + (Fintype.card n : ℝ)⁻¹ • (Matrix.of (fun i j => y (i, j)) *
          (Matrix.of (fun i j => y (i, j)))ᵀ)).det ^ s ∂Measure.pi fun _ => gaussianReal 0 1) -
      s * ((Fintype.card m : ℝ)⁻¹ * ∫ y : m × n → ℝ,
        Real.log (c • (1 : Matrix m m ℝ) + (Fintype.card n : ℝ)⁻¹ •
          (Matrix.of (fun i j => y (i, j)) * (Matrix.of (fun i j => y (i, j)))ᵀ)).det
            ∂Measure.pi fun _ => gaussianReal 0 1)| ≤
      Real.log 4 * (Fintype.card m : ℝ)⁻¹ + 4 * s ^ 2 / c * (Fintype.card n : ℝ)⁻¹ := by
  set M : ℝ := (Fintype.card m : ℝ) with hMdef
  set N : ℝ := (Fintype.card n : ℝ) with hNdef
  set f : EuclideanSpace ℝ (m × n) → ℝ := fun x =>
    Real.log (c • (1 : Matrix m m ℝ) + N⁻¹ • (Matrix.of (fun i j => x (i, j)) *
      (Matrix.of (fun i j => x (i, j)))ᵀ)).det with hf
  have hx : 0 < N⁻¹ * M / c := div_pos (mul_pos (inv_pos.2 hN) hM) hc
  have hmap (G : (m × n → ℝ) → ℝ) : ∫ y, G y ∂(Measure.pi fun _ => gaussianReal 0 1) =
      ∫ x, G x.ofLp ∂stdGaussian (EuclideanSpace ℝ (m × n)) := by
    rw [pi_gaussianReal_eq_map_stdGaussian]
    exact (MeasurableEquiv.toLp 2 (m × n → ℝ)).symm.measurableEmbedding.integral_map G
  have key := (concaveOn_const (0 : ℝ) convex_univ
    ).log_integral_exp_mul_sub_mem_Icc_tilted_stdGaussian (f := f)
      (NNReal.sqrt_pos.2 (Real.toNNReal_pos.2 hx))
      (lipschitzWith_log_det_smul_one_add_gram (inv_nonneg.2 hN.le) hc) s
  rw [show (stdGaussian (EuclideanSpace ℝ (m × n))).tilted (fun _ => 0) = _ from
    tilted_zero _, Real.coe_sqrt, Real.coe_toNNReal _ hx.le, Real.sq_sqrt hx.le] at key
  have hdet (x : EuclideanSpace ℝ (m × n)) :
      (c • (1 : Matrix m m ℝ) + N⁻¹ • (Matrix.of (fun i j => x (i, j)) *
        (Matrix.of (fun i j => x (i, j)))ᵀ)).det ^ s = Real.exp (s * f x) := by
    rw [Real.rpow_def_of_pos
      (posDef_smul_one_add_smul_mul_transpose (inv_nonneg.2 hN.le) hc _).det_pos, mul_comm]
  simp only [hmap, hdet]
  rw [mul_left_comm s, ← mul_sub, abs_of_nonneg (mul_nonneg (inv_nonneg.2 hM.le) key.1)]
  refine (mul_le_mul_of_nonneg_left key.2 (inv_nonneg.2 hM.le)).trans_eq ?_
  field_simp

end Spectrum

/-- `log (|x| + c) ≤ a + ε |x|` for every `ε > 0`, with a constant `a` that depends on `ε`. -/
theorem exists_forall_abs_log_abs_add_le {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, ∀ x : ℝ, |Real.log (|x| + c)| ≤ a + ε * |x| := by
  refine ⟨|Real.log c| + ε * c + |Real.log ε|, fun x => ?_⟩
  have hx := abs_nonneg x
  have hxc : 0 < |x| + c := by linarith
  have h1 := Real.log_le_log hc (by linarith : c ≤ |x| + c)
  have h2 := Real.log_le_sub_one_of_pos (mul_pos hε hxc)
  rw [Real.log_mul hε.ne' hxc.ne'] at h2
  have h3 : 0 ≤ ε * |x| := by positivity
  have h4 : 0 ≤ ε * c := by positivity
  exact abs_le.2 ⟨by linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log ε)],
    by linarith [neg_abs_le (Real.log ε), abs_nonneg (Real.log c)]⟩

variable {K : Type*} {l : Filter K} [l.IsCountablyGenerated] {m n : K → Type*}
  [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [∀ k, Fintype (n k)]

/-- **The quenched limit in `L¹`**: for matrices `X` with independent standardised entries with four
moments, `N → ∞`, `M / N → α > 0` and `c > 0`, the random variable `M⁻¹ log det (X Xᵀ / N + c)` is
integrable and converges in `L¹` to the integral of `log (x + c)` for the Marchenko–Pastur law. -/
theorem tendsto_integral_abs_log_det_wishart_sub
    {ν : (k : K) → m k × n k → Measure ℝ} [∀ k p, IsProbabilityMeasure (ν k p)]
    (h1 : ∀ k p, ∫ y, y ∂ν k p = 0) (h2 : ∀ k p, ∫ y, y ^ 2 ∂ν k p = 1)
    (h4 : ∀ k p, MemLp (fun y => y) 4 (ν k p))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ k p, ∫ y, y ^ 4 ∂ν k p ≤ 3 + κ)
    {α : ℝ≥0} (hα : 0 < α) (hN : Tendsto (fun k => Fintype.card (n k)) l atTop)
    (hratio : Tendsto (fun k => (Fintype.card (m k) : ℝ) / Fintype.card (n k)) l (𝓝 (α : ℝ)))
    {c : ℝ} (hc : 0 < c) :
    (∀ k, Integrable (fun y : m k × n k → ℝ => (Fintype.card (m k) : ℝ)⁻¹ *
        Real.log (c • (1 : Matrix (m k) (m k) ℝ) + (Fintype.card (n k) : ℝ)⁻¹ •
          (Matrix.of (fun i j => y (i, j)) * (Matrix.of (fun i j => y (i, j)))ᵀ)).det)
        (Measure.pi (ν k))) ∧
      Tendsto (fun k => ∫ y : m k × n k → ℝ, |(Fintype.card (m k) : ℝ)⁻¹ *
        Real.log (c • (1 : Matrix (m k) (m k) ℝ) + (Fintype.card (n k) : ℝ)⁻¹ •
          (Matrix.of (fun i j => y (i, j)) * (Matrix.of (fun i j => y (i, j)))ᵀ)).det -
        ∫ x, Real.log (x + c) ∂marchenkoPastur α| ∂Measure.pi (ν k)) l (𝓝 0) := by
  let μ : ∀ k, (m k × n k → ℝ) → m k → ℝ := fun k y =>
    (isHermitian_smul_mul_transpose_ofReal (Fintype.card (n k) : ℝ)⁻¹ y).eigenvalues
  have hμ0 : ∀ k y i, 0 ≤ μ k y i := fun k y i => (posSemidef_wishart_ofReal y).eigenvalues_nonneg i
  -- the first moment of the spectral measure is the normalised trace
  have hV : ∀ k y, ∫ x, |x| ∂(empiricalFiniteMeasure (μ k y) : Measure ℝ) =
      (Fintype.card (m k) : ℝ)⁻¹ * ((Fintype.card (n k) : ℝ)⁻¹ * ∑ p, y p ^ 2) := fun k y => by
    rw [integral_empiricalFiniteMeasure_of_measurableSingletonClass, smul_eq_mul,
      ← sum_eigenvalues_wishart]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => abs_of_nonneg (hμ0 k y i))
  have hVP : ∀ k, Integrable (fun y => ∫ x, |x| ∂(empiricalFiniteMeasure (μ k y) : Measure ℝ))
      (Measure.pi (ν k)) := fun k => by
    simpa only [hV] using (integrable_and_integral_sum_sq_wishart_le (h2 k) (h4 k)).1
  have hC : ∀ᶠ k in l,
      ∫ y, ∫ x, |x| ∂(empiricalFiniteMeasure (μ k y) : Measure ℝ) ∂Measure.pi (ν k) ≤ 1 :=
    .of_forall fun k => by
      simpa only [hV] using (integrable_and_integral_sum_sq_wishart_le (h2 k) (h4 k)).2
  have hρ : ∀ᵐ x ∂marchenkoPastur α, |x| = x :=
    (ae_mem_Icc_zero_marchenkoPastur α).mono fun x hx => abs_of_nonneg hx.1
  have hρi : Integrable (fun x : ℝ => |x|) (marchenkoPastur α) :=
    .of_bound (by fun_prop) ((1 + √α) ^ 2)
      ((ae_mem_Icc_zero_marchenkoPastur α).mono fun x hx => by
      rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg hx.1]; exact hx.2)
  have hlog : Continuous fun x : ℝ => Real.log (|x| + c) :=
    Continuous.log (by fun_prop) fun x => (add_pos_of_nonneg_of_pos (abs_nonneg x) hc).ne'
  have hF : ∀ k y, ∫ x, Real.log (|x| + c) ∂(empiricalFiniteMeasure (μ k y) : Measure ℝ) =
      (Fintype.card (m k) : ℝ)⁻¹ * Real.log (c • (1 : Matrix (m k) (m k) ℝ) +
        (Fintype.card (n k) : ℝ)⁻¹ • (Matrix.of (fun i j => y (i, j)) *
          (Matrix.of (fun i j => y (i, j)))ᵀ)).det := fun k y => by
    rw [det_smul_one_add_wishart c y,
      Real.log_prod fun i _ => (add_pos_of_nonneg_of_pos (hμ0 k y i) hc).ne',
      integral_empiricalFiniteMeasure_of_measurableSingletonClass, smul_eq_mul]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hμ0 k y i)])
  have hm : ∀ k, Measurable fun y => (empiricalFiniteMeasure (μ k y) : Measure ℝ) := fun k =>
    measurable_coe_empiricalFiniteMeasure.comp measurable_eigenvalues_wishart
  have hVm : ∀ k, ∀ᵐ y ∂Measure.pi (ν k), Integrable (fun x : ℝ => |x|)
      (empiricalFiniteMeasure (μ k y) : Measure ℝ) := fun k =>
    .of_forall fun y => integrable_empiricalFiniteMeasure _
  refine ⟨fun k => ?_, ?_⟩
  · simpa only [hF] using integrable_integral_of_le_add_mul hm hVm hVP hlog
      (fun ε hε => exists_forall_abs_log_abs_add_le hc hε) k
  · have key := tendsto_integral_abs_integral_sub_of_le_add_mul hm hVm hVP hlog
      (fun ε hε => exists_forall_abs_log_abs_add_le hc hε) (fun x => abs_nonneg x) hρi hC
      fun g hg B hB => tendsto_integral_norm_integral_eigenvalues_sub_marchenkoPastur h1 h2 h4 hκ
        hmom hα hN hratio hg hB
    rw [integral_congr_ae (g := fun x => Real.log (x + c))
      (hρ.mono fun x hx => by simp only [hx])] at key
    simpa only [hF] using key

/-- **The quenched limit**: for matrices `X` with independent standardised entries with four
moments, `N → ∞`, `M / N → α > 0` and `λ < 0`,
`M⁻¹ 𝔼 log det (X Xᵀ / N - λ) → -(1 + log q + λ q - α⁻¹ log (1 + α q))`, where `q` is the
positive root of `α λ q² + (λ + α - 1) q + 1 = 0`. -/
theorem tendsto_integral_log_det_wishart
    {ν : (k : K) → m k × n k → Measure ℝ} [∀ k p, IsProbabilityMeasure (ν k p)]
    (h1 : ∀ k p, ∫ y, y ∂ν k p = 0) (h2 : ∀ k p, ∫ y, y ^ 2 ∂ν k p = 1)
    (h4 : ∀ k p, MemLp (fun y => y) 4 (ν k p))
    {κ : ℝ} (hκ : 0 ≤ κ) (hmom : ∀ k p, ∫ y, y ^ 4 ∂ν k p ≤ 3 + κ)
    {α : ℝ} (hα : 0 < α) (hN : Tendsto (fun k => Fintype.card (n k)) l atTop)
    (hratio : Tendsto (fun k => (Fintype.card (m k) : ℝ) / Fintype.card (n k)) l (𝓝 α))
    {lam q : ℝ} (hlam : lam < 0) (hq : 0 < q)
    (heq : α * lam * q ^ 2 + (lam + α - 1) * q + 1 = 0) :
    Tendsto (fun k => (Fintype.card (m k) : ℝ)⁻¹ * ∫ y : m k × n k → ℝ,
        Real.log (-lam • (1 : Matrix (m k) (m k) ℝ) + (Fintype.card (n k) : ℝ)⁻¹ •
          (Matrix.of (fun i j => y (i, j)) * (Matrix.of (fun i j => y (i, j)))ᵀ)).det
        ∂Measure.pi (ν k)) l
      (𝓝 (-(1 + Real.log q + lam * q - α⁻¹ * Real.log (1 + α * q)))) := by
  lift α to ℝ≥0 using hα.le
  rw [NNReal.coe_pos] at hα
  obtain ⟨hi, h⟩ := tendsto_integral_abs_log_det_wishart_sub h1 h2 h4 hκ hmom hα hN hratio
    (neg_pos.2 hlam)
  rw [show -(1 + Real.log q + lam * q - (α : ℝ)⁻¹ * Real.log (1 + α * q))
      = ∫ x, Real.log (x + -lam) ∂marchenkoPastur α by
    rw [integral_log_add_marchenkoPastur hα (neg_pos.2 hlam) hq (by linear_combination -heq)]
    ring]
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h)
  rw [← integral_const_mul]
  have h' := integral_sub (hi k) (integrable_const (∫ x, Real.log (x + -lam) ∂marchenkoPastur α))
  rw [integral_const, probReal_univ, one_smul] at h'
  rw [← h']
  exact norm_integral_le_integral_norm _

/-- **The annealed limit** (the replica symmetric value of Krzakala–Zdeborová, Exercise 3.1): for
Gaussian matrices `X`, `N → ∞`, `M / N → α > 0`, `λ < 0` and every real `t`,
`M⁻¹ log 𝔼 det (X Xᵀ / N - λ)^(-t/2) → (t/2) (1 + log q + λ q - α⁻¹ log (1 + α q))`, where `q`
is the positive root of `α λ q² + (λ + α - 1) q + 1 = 0`. -/
theorem tendsto_log_integral_det_rpow_wishart
    {α : ℝ} (hα : 0 < α) (hN : Tendsto (fun k => Fintype.card (n k)) l atTop)
    (hratio : Tendsto (fun k => (Fintype.card (m k) : ℝ) / Fintype.card (n k)) l (𝓝 α))
    {lam q : ℝ} (hlam : lam < 0) (hq : 0 < q)
    (heq : α * lam * q ^ 2 + (lam + α - 1) * q + 1 = 0) (t : ℝ) :
    Tendsto (fun k => (Fintype.card (m k) : ℝ)⁻¹ * Real.log (∫ y : m k × n k → ℝ,
        (-lam • (1 : Matrix (m k) (m k) ℝ) + (Fintype.card (n k) : ℝ)⁻¹ •
          (Matrix.of (fun i j => y (i, j)) * (Matrix.of (fun i j => y (i, j)))ᵀ)).det
            ^ (-(t / 2))
        ∂Measure.pi fun _ => gaussianReal 0 1)) l
      (𝓝 (t / 2 * (1 + Real.log q + lam * q - α⁻¹ * Real.log (1 + α * q)))) := by
  have hquench := tendsto_integral_log_det_wishart (l := l) (m := m) (n := n)
    (ν := fun k _ => gaussianReal 0 1) (κ := 0)
    (fun k p => integral_id_gaussianReal)
    (fun k p => by simpa using integral_pow_add_two_gaussianReal 0)
    (fun k p => memLp_id_gaussianReal 4) le_rfl
    (fun k p => by
      rw [show (4 : ℕ) = 2 + 2 from rfl, integral_pow_add_two_gaussianReal 2,
        integral_pow_add_two_gaussianReal 0]
      norm_num)
    hα hN hratio hlam hq heq
  set c : ℝ := -lam with hcdef
  have hc : 0 < c := by linarith
  set s : ℝ := -(t / 2) with hsdef
  have hlim : t / 2 * (1 + Real.log q + lam * q - α⁻¹ * Real.log (1 + α * q))
      = s * -(1 + Real.log q + lam * q - α⁻¹ * Real.log (1 + α * q)) := by
    rw [hsdef, neg_mul_neg]
  rw [hlim]
  have hNR : Tendsto (fun k => (Fintype.card (n k) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hMR : Tendsto (fun k => (Fintype.card (m k) : ℝ)) l atTop := by
    refine (hratio.pos_mul_atTop hα hNR).congr' ?_
    filter_upwards [hNR.eventually_gt_atTop 0] with k hk
    exact div_mul_cancel₀ _ hk.ne'
  -- the error term
  set err : K → ℝ := fun k => (Fintype.card (m k) : ℝ)⁻¹ * Real.log (∫ y : m k × n k → ℝ,
      (c • (1 : Matrix (m k) (m k) ℝ) + (Fintype.card (n k) : ℝ)⁻¹ •
        (Matrix.of (fun i j => y (i, j)) * (Matrix.of (fun i j => y (i, j)))ᵀ)).det ^ s
      ∂Measure.pi fun _ => gaussianReal 0 1)
    - s * ((Fintype.card (m k) : ℝ)⁻¹ * ∫ y : m k × n k → ℝ,
      Real.log (c • (1 : Matrix (m k) (m k) ℝ) + (Fintype.card (n k) : ℝ)⁻¹ •
        (Matrix.of (fun i j => y (i, j)) * (Matrix.of (fun i j => y (i, j)))ᵀ)).det
      ∂Measure.pi fun _ => gaussianReal 0 1) with herr
  have herr0 : Tendsto err l (𝓝 0) := by
    have hbound : Tendsto (fun k => Real.log 4 * (Fintype.card (m k) : ℝ)⁻¹
        + 4 * s ^ 2 / c * (Fintype.card (n k) : ℝ)⁻¹) l (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp hMR).const_mul (Real.log 4)).add
        ((tendsto_inv_atTop_zero.comp hNR).const_mul (4 * s ^ 2 / c))
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hMR.eventually_gt_atTop 0, hNR.eventually_gt_atTop 0] with k hM hN0
    exact abs_log_integral_det_rpow_sub_le hM hN0 hc s
  have h := herr0.add (hquench.const_mul s)
  rw [zero_add] at h
  refine h.congr fun k => ?_
  simp only [herr]
  ring

end ProbabilityTheory
