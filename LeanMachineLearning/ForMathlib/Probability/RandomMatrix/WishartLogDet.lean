/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.LogDet
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogConcave.ConcaveTilt
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.MarchenkoPasturConvergence
public import LeanMachineLearning.ForMathlib.Probability.StdGaussianRadial

/-!
# The determinant of a shifted Wishart matrix in the large dimension limit

Let `X` be an `M × N` matrix with independent standardised entries, `M / N → α > 0`, `λ < 0`, and
let `q > 0` solve `α λ q² + (λ + α - 1) q + 1 = 0` (so that `q` is the Stieltjes transform of the
Marchenko–Pastur law at `λ`).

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
is the weak convergence of the spectral measures towards the Marchenko–Pastur law, after a
truncation of the logarithm which only uses `𝔼 tr (X Xᵀ / N) = M`.
-/

@[expose] public section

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

end Spectrum

variable {K : Type*} {l : Filter K} [l.IsCountablyGenerated] {m n : K → Type*}
  [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [∀ k, Fintype (n k)]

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
  have := isProbabilityMeasure_marchenkoPastur hα
  obtain ⟨c, hc, rfl⟩ : ∃ c : ℝ, 0 < c ∧ lam = -c := ⟨-lam, by linarith, by ring⟩
  simp only [neg_neg]
  rw [show -(1 + Real.log q + -c * q - α⁻¹ * Real.log (1 + α * q))
      = ∫ x, Real.log (x + c) ∂marchenkoPastur α by
    rw [integral_log_add_marchenkoPastur hα hc hq (by linear_combination -heq)]
    ring]
  set Λ : ℝ := (1 + √α) ^ 2 with hΛ
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  -- truncate the logarithm at a level `T` beyond the support of the limit
  set T : ℝ := max Λ (2 / ε) with hT
  have hT0 : 0 ≤ T := (sq_nonneg _).trans (le_max_left _ _)
  have hTc : (T + c)⁻¹ < ε / 2 := by
    rw [← inv_div 2 ε]
    exact inv_strictAnti₀ (div_pos two_pos hε) (by linarith [le_max_right Λ (2 / ε)])
  set g : ℝ → ℝ := fun x => Real.log (min (max x 0) T + c) with hg
  have hmin : ∀ x : ℝ, c ≤ min (max x 0) T + c := fun x =>
    le_add_of_nonneg_left (le_min (le_max_right _ _) hT0)
  have hgc : Continuous g :=
    Continuous.log (by fun_prop) fun x => (hc.trans_le (hmin x)).ne'
  have hgb : ∀ x, ‖g x‖ ≤ max |Real.log c| |Real.log (T + c)| := fun x =>
    abs_le_max_abs_abs (Real.log_le_log hc (hmin x))
      (Real.log_le_log (hc.trans_le (hmin x)) (add_le_add (min_le_right _ _) le_rfl))
  have hlim : ∫ x, g x ∂marchenkoPastur α = ∫ x, Real.log (x + c) ∂marchenkoPastur α := by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_Icc_marchenkoPastur α] with x hx
    simp only [hg]
    rw [max_eq_left hx.1, min_eq_left (hx.2.trans (le_max_left _ _))]
  have hMP := tendsto_integral_norm_integral_eigenvalues_sub_marchenkoPastur h1 h2 h4 hκ hmom
    hα hN hratio hgc hgb
  filter_upwards [hMP.eventually (gt_mem_nhds (half_pos hε)),
    hratio.eventually (lt_mem_nhds hα)] with k hk hk0
  have hM : (Fintype.card (m k) : ℝ) ≠ 0 := fun h => by simp [h] at hk0
  have hN0 : (Fintype.card (n k) : ℝ) ≠ 0 := fun h => by simp [h] at hk0
  set M : ℝ := (Fintype.card (m k) : ℝ) with hMdef
  set N : ℝ := (Fintype.card (n k) : ℝ) with hNdef
  have hMpos : 0 < M := lt_of_le_of_ne (Nat.cast_nonneg _) hM.symm
  set P := Measure.pi (ν k) with hP
  set μ : (m k × n k → ℝ) → m k → ℝ := fun y =>
    (isHermitian_smul_mul_transpose_ofReal N⁻¹ y).eigenvalues with hμ
  have hμ0 : ∀ y i, 0 ≤ μ y i := fun y i =>
    (posSemidef_wishart_ofReal y).eigenvalues_nonneg i
  have hμm : ∀ i, Measurable fun y => μ y i := fun i => by
    refine Matrix.IsHermitian.measurable_eigenvalues
      (A := fun y : m k × n k → ℝ => ((N⁻¹ : ℝ) : ℂ) •
        (Matrix.of (fun i j => (y (i, j) : ℂ)) * (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ))
      (fun y => isHermitian_smul_mul_transpose_ofReal _ y) (fun a b => ?_) i
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    fun_prop
  set F : (m k × n k → ℝ) → ℝ := fun y =>
    Real.log (c • (1 : Matrix (m k) (m k) ℝ) + N⁻¹ •
      (Matrix.of (fun i j => y (i, j)) * (Matrix.of (fun i j => y (i, j)))ᵀ)).det with hF
  set Z : (m k × n k → ℝ) → ℝ := fun y =>
    ∫ x, g x ∂empiricalMeasure (μ y) with hZ
  set S : (m k × n k → ℝ) → ℝ := fun y => M⁻¹ * N⁻¹ * ∑ p, y p ^ 2 with hS
  have hZsum : ∀ y, Z y = M⁻¹ * ∑ i, g (μ y i) := fun y => by
    simp only [hZ, integral_empiricalMeasure, smul_eq_mul, hMdef]
  have hFsum : ∀ y, F y = ∑ i, Real.log (μ y i + c) := fun y => by
    have h := det_smul_one_add_wishart c y
    rw [← hNdef] at h
    simp only [hF]
    rw [h, Real.log_prod fun i _ => (add_pos_of_nonneg_of_pos (hμ0 y i) hc).ne']
  have hSsum : ∀ y, S y = M⁻¹ * ∑ i, μ y i := fun y => by
    have h := sum_eigenvalues_wishart y
    rw [← hNdef] at h
    simp only [hS, hμ]
    rw [h, mul_assoc]
  -- the truncation error is controlled by the trace
  have htr : ∀ x : ℝ, 0 ≤ x →
      g x ≤ Real.log (x + c) ∧ Real.log (x + c) ≤ g x + (T + c)⁻¹ * x := by
    intro x hx
    have hTc0 : 0 < T + c := add_pos_of_nonneg_of_pos hT0 hc
    simp only [hg, max_eq_left hx]
    rcases le_total x T with h | h
    · rw [min_eq_left h]
      exact ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg (inv_nonneg.2 hTc0.le) hx)⟩
    · rw [min_eq_right h]
      refine ⟨Real.log_le_log hTc0 (by linarith), ?_⟩
      have hxc : 0 < x + c := add_pos_of_nonneg_of_pos hx hc
      have h' := Real.log_le_sub_one_of_pos (div_pos hxc hTc0)
      rw [Real.log_div hxc.ne' hTc0.ne'] at h'
      have h'' : (x + c) / (T + c) - 1 ≤ (T + c)⁻¹ * x := by
        rw [inv_mul_eq_div, div_sub_one hTc0.ne']
        exact div_le_div_of_nonneg_right (by linarith) hTc0.le
      linarith
  have hsand : ∀ y, Z y ≤ M⁻¹ * F y ∧ M⁻¹ * F y ≤ Z y + (T + c)⁻¹ * S y := by
    intro y
    rw [hZsum, hFsum, hSsum]
    refine ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (htr _ (hμ0 y i)).1)
      (inv_nonneg.2 hMpos.le), ?_⟩
    rw [mul_left_comm (T + c)⁻¹, ← mul_add, Finset.mul_sum _ _ (T + c)⁻¹,
      ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (htr _ (hμ0 y i)).2)
      (inv_nonneg.2 hMpos.le)
  have hsq : ∀ p, Integrable (fun y : m k × n k → ℝ => y p ^ 2) P := fun p => by
    have h := ((h4 k p).mono_exponent (p := 2) (by norm_num)).integrable_sq
    exact (measurePreserving_eval (ν k) p).integrable_comp_of_integrable h
  have hSint : Integrable S P := (integrable_finsetSum _ fun p _ => hsq p).const_mul _
  have hS1 : ∫ y, S y ∂P = 1 := by
    have h : ∀ p, ∫ y, y p ^ 2 ∂P = 1 := fun p =>
      (integral_comp_eval (μ := ν k) (i := p) (f := fun y => y ^ 2) (by fun_prop)).trans (h2 k p)
    simp only [hS]
    rw [integral_const_mul, integral_finsetSum _ fun p _ => hsq p]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, mul_one]
    push_cast
    rw [← hMdef, ← hNdef]
    field_simp
  have hZm : Measurable Z := by
    have h : Measurable fun y => M⁻¹ * ∑ i, g (μ y i) :=
      (Finset.measurable_sum _ fun i _ => hgc.measurable.comp (hμm i)).const_mul _
    exact (funext hZsum : Z = _) ▸ h
  have hZint : Integrable Z P := by
    refine Integrable.of_bound hZm.aestronglyMeasurable
      (max |Real.log c| |Real.log (T + c)|) (Eventually.of_forall fun y => ?_)
    rw [hZsum, norm_mul, norm_inv, Real.norm_of_nonneg hMpos.le, inv_mul_le_iff₀ hMpos]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hgb _).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hMdef]
  have hFm : Measurable F := by
    have hX : Continuous fun y : m k × n k → ℝ => Matrix.of fun i j => y (i, j) :=
      continuous_matrix fun i j => continuous_apply (i, j)
    exact Real.measurable_log.comp (Continuous.matrix_det (continuous_const.add
      ((hX.matrix_mul hX.matrix_transpose).const_smul N⁻¹))).measurable
  have hFint : Integrable (fun y => M⁻¹ * F y) P := by
    refine (hZint.norm.add (hSint.const_mul (T + c)⁻¹)).mono'
      (hFm.const_mul _).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have h := hsand y
    have hS0 : 0 ≤ (T + c)⁻¹ * S y := by linarith [h.1, h.2]
    rw [Real.norm_eq_abs, abs_le, Pi.add_apply, Real.norm_eq_abs]
    constructor <;> linarith [neg_abs_le (Z y), le_abs_self (Z y)]
  have hlow := integral_mono hZint hFint fun y => (hsand y).1
  have hupp := integral_mono (g := fun y => Z y + (T + c)⁻¹ * S y) hFint
    (hZint.add (hSint.const_mul _)) fun y => (hsand y).2
  rw [integral_add hZint (hSint.const_mul _), integral_const_mul (T + c)⁻¹, hS1, mul_one] at hupp
  have hclose : |∫ y, Z y ∂P - ∫ x, g x ∂marchenkoPastur α| < ε / 2 := by
    have h : ∫ y, Z y ∂P - ∫ x, g x ∂marchenkoPastur α
        = ∫ y, (Z y - ∫ x, g x ∂marchenkoPastur α) ∂P := by
      rw [integral_sub hZint (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [h, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_lt hk
  rw [← integral_const_mul, Real.dist_eq, ← hlim]
  rw [abs_lt] at hclose ⊢
  constructor <;> linarith [hclose.1, hclose.2]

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
    set M : ℝ := (Fintype.card (m k) : ℝ) with hMdef
    set N : ℝ := (Fintype.card (n k) : ℝ) with hNdef
    set γ := stdGaussian (EuclideanSpace ℝ (m k × n k)) with hγ
    set f : EuclideanSpace ℝ (m k × n k) → ℝ := fun x =>
      Real.log (c • (1 : Matrix (m k) (m k) ℝ) + N⁻¹ • (Matrix.of (fun i j => x (i, j)) *
        (Matrix.of (fun i j => x (i, j)))ᵀ)).det with hf
    set A : ℝ≥0 := NNReal.sqrt (N⁻¹ * M / c).toNNReal with hA
    have hlip : LipschitzWith A f :=
      lipschitzWith_log_det_smul_one_add_gram (inv_nonneg.2 hN0.le) hc
    have hx : 0 < N⁻¹ * M / c := div_pos (mul_pos (inv_pos.2 hN0) hM) hc
    have hA0 : 0 < A := NNReal.sqrt_pos.2 (Real.toNNReal_pos.2 hx)
    have hA2 : (A : ℝ) ^ 2 = N⁻¹ * M / c := by
      rw [hA, Real.coe_sqrt, Real.coe_toNNReal _ hx.le, Real.sq_sqrt hx.le]
    have hmap : ∀ G : (m k × n k → ℝ) → ℝ,
        ∫ y, G y ∂(Measure.pi fun _ => gaussianReal 0 1) = ∫ x, G x.ofLp ∂γ := fun G => by
      rw [pi_gaussianReal_eq_map_stdGaussian]
      exact (MeasurableEquiv.toLp 2 (m k × n k → ℝ)).symm.measurableEmbedding.integral_map G
    have hU : ConcaveOn ℝ univ (fun _ : EuclideanSpace ℝ (m k × n k) => (0 : ℝ)) :=
      concaveOn_const 0 convex_univ
    have htilt : γ.tilted (fun _ => 0) = γ := tilted_zero γ
    have hmgf : ∀ r : ℝ, Integrable (fun x => Real.exp (r * (f x - ∫ y, f y ∂γ))) γ ∧
        ∫ x, Real.exp (r * (f x - ∫ y, f y ∂γ)) ∂γ
          ≤ 4 * Real.exp (4 * (A : ℝ) ^ 2 * r ^ 2) := fun r => by
      have h := hU.integral_exp_mul_sub_integral_tilted_stdGaussian_le hA0 hlip r
      rwa [htilt] at h
    set a : ℝ := ∫ y, f y ∂γ with ha
    have hsub : Integrable (fun x => f x - a) γ := by
      refine ((hmgf 1).1.add (hmgf (-1)).1).mono'
        (hlip.continuous.sub continuous_const).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, one_mul, neg_one_mul, Real.norm_eq_abs]
      rcases abs_cases (f x - a) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · linarith [Real.add_one_le_exp (f x - a), Real.exp_pos (-(f x - a))]
      · linarith [Real.add_one_le_exp (-(f x - a)), Real.exp_pos (f x - a)]
    have hfint : Integrable f γ := by
      refine (hsub.add (integrable_const a)).congr (Eventually.of_forall fun x => ?_)
      simp
    have hcent : ∫ x, (f x - a) ∂γ = 0 := by
      rw [integral_sub hfint (integrable_const _), integral_const, probReal_univ, one_smul,
        ← ha, sub_self]
    set J := ∫ x, Real.exp (s * (f x - a)) ∂γ with hJ
    have hJ1 : 1 ≤ J := by
      have h := integral_mono ((hsub.const_mul s).add (integrable_const 1)) (hmgf s).1
        fun x => Real.add_one_le_exp (s * (f x - a))
      simp only [Pi.add_apply] at h
      rwa [integral_add (hsub.const_mul s) (integrable_const _), integral_const_mul, hcent,
        mul_zero, zero_add, integral_const, probReal_univ, one_smul] at h
    have hdet : ∀ x : EuclideanSpace ℝ (m k × n k),
        (c • (1 : Matrix (m k) (m k) ℝ) + N⁻¹ • (Matrix.of (fun i j => x (i, j)) *
          (Matrix.of (fun i j => x (i, j)))ᵀ)).det ^ s
          = Real.exp (s * a) * Real.exp (s * (f x - a)) := fun x => by
      rw [← Real.exp_add, Real.rpow_def_of_pos
        (posDef_smul_one_add_smul_mul_transpose (inv_nonneg.2 hN0.le) hc _).det_pos]
      congr 1
      simp only [hf]
      ring
    have hI : ∫ y : m k × n k → ℝ, (c • (1 : Matrix (m k) (m k) ℝ) + N⁻¹ •
        (Matrix.of (fun i j => y (i, j)) * (Matrix.of (fun i j => y (i, j)))ᵀ)).det ^ s
        ∂(Measure.pi fun _ => gaussianReal 0 1) = Real.exp (s * a) * J := by
      rw [hmap, hJ, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall hdet)
    have hq' : ∫ y : m k × n k → ℝ, Real.log (c • (1 : Matrix (m k) (m k) ℝ) + N⁻¹ •
        (Matrix.of (fun i j => y (i, j)) * (Matrix.of (fun i j => y (i, j)))ᵀ)).det
        ∂(Measure.pi fun _ => gaussianReal 0 1) = a := hmap _
    have herrk : err k = M⁻¹ * Real.log J := by
      simp only [herr, ← hMdef, ← hNdef]
      rw [hI, hq', Real.log_mul (Real.exp_pos _).ne' (zero_lt_one.trans_le hJ1).ne',
        Real.log_exp]
      ring
    have hlogJ : Real.log J ≤ Real.log 4 + 4 * (A : ℝ) ^ 2 * s ^ 2 := by
      refine (Real.log_le_log (zero_lt_one.trans_le hJ1) (hmgf s).2).trans_eq ?_
      rw [Real.log_mul four_ne_zero (Real.exp_pos _).ne', Real.log_exp]
    rw [herrk, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hM.le) (Real.log_nonneg hJ1))]
    refine (mul_le_mul_of_nonneg_left hlogJ (inv_nonneg.2 hM.le)).trans_eq ?_
    rw [hA2]
    field_simp
  have h := herr0.add (hquench.const_mul s)
  rw [zero_add] at h
  refine h.congr fun k => ?_
  simp only [herr]
  ring

end ProbabilityTheory
