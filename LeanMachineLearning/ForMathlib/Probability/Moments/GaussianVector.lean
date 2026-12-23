/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Pi
public import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess

/-!
# Gaussian vectors: representation and Stein's identity

A centered Gaussian vector `X : κ → Ω → ℝ` (`HasGaussianLaw`) has the law of a linear image
`A ξ` of i.i.d. standard Gaussians with `A Aᵀ` its covariance matrix
(`exists_matrix_map_eq_pi_gaussianReal`); this is `multivariateGaussian 0 S`
(`Mathlib/Probability/Distributions/Gaussian/Multivariate.lean`) written through
`Measure.pi fun _ => gaussianReal 0 1`.  Combined with Stein's identity for linear images
(`ForMathlib/Probability/Moments/GaussianStein.lean`), this gives the multivariate Gaussian
integration by parts of Panchenko, Eq. (1.25):
`𝔼[X i F(X)] = ∑ l, 𝔼[X i X l] 𝔼[∂ₗ F(X)]` (`integral_mul_comp_eq_sum_integral_mul`).
Both it and the version with a separate test variable are the coordinate form of the identity
`𝔼[W • F(X)] = 𝔼[DF(X) (𝔼[W • X])]` for vector-valued `X` and `F`
(`integral_smul_comp_eq_integral_fderiv_apply`).

For product test functions `y ↦ ∏ i, ϕ i (y i)` the partial derivatives are
`fderiv_prod_comp_apply_pi_single`, which gives the multilinear Stein identity
`integral_mul_prod_eq_sum_integral_prod_erase`. Linear images of a jointly Gaussian pair stay
jointly Gaussian (`hasGaussianLaw_sumElim_lincomb`, `HasGaussianLaw.cos_sin_combination`).
Adding an independent jointly Gaussian pair to a jointly Gaussian pair of fields keeps it jointly
Gaussian (`HasGaussianLaw.sumElim_add_prod`).  For a Gaussian measure `ρ` on a separable Banach
space with centered version `ρ₀`, `(ξ, ξ') ↦ ρ[id] + cos s • ξ + sin s • ξ'` maps `ρ₀ ⊗ ρ₀` to `ρ`
(`IsGaussian.map_add_cos_smul_add_sin_smul`); two independent copies of a centered Gaussian vector
are centered, uncorrelated and have equal covariances (`HasGaussianLaw.trig_data_prod_self`), and
adding such a pair keeps these properties (`HasGaussianLaw.trig_data_add_prod`).
Adding independent Gaussian site fields `x a ⬝ᵥ η` to a Gaussian family gives a Gaussian family
(`HasGaussianLaw.add_dotProduct_pi`), whose variances are computed by
`variance_add_dotProduct_pi`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal ENNReal MatrixOrder

namespace ProbabilityTheory

variable {κ Ω : Type*} [Fintype κ] [DecidableEq κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

omit [Fintype κ] [DecidableEq κ] in
/-- The covariance matrix of a Gaussian vector is positive semidefinite. -/
theorem posSemidef_covariance_matrix [Finite κ] {X : κ → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω k => X k ω) P) :
    (Matrix.of fun i j => cov[X i, X j; P]).PosSemidef := by
  have := Fintype.ofFinite κ
  have hmem : ∀ i, MemLp (X i) 2 P := fun i => (hX.eval i).memLp_two
  have := hX.isProbabilityMeasure
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [covariance_comm]
  · have h := (isPosSemidef_covarianceBilin (μ := P.map (fun ω => WithLp.toLp 2 (X · ω)))).nonneg
      (WithLp.toLp 2 x)
    have h2 := covarianceBilin_apply_pi hmem (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    change 0 ≤ covarianceBilin _ _ _ at h
    rw [h2] at h
    simpa [mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using h


/-- **The law of a centered Gaussian vector is `multivariateGaussian 0 S`**, `S` its covariance
matrix. -/
theorem map_toLp_eq_multivariateGaussian {X : κ → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω k => X k ω) P) (hmean : ∀ k, ∫ ω, X k ω ∂P = 0) :
    P.map (fun ω => WithLp.toLp 2 (X · ω)) =
      multivariateGaussian 0 (Matrix.of fun i j => cov[X i, X j; P]) := by
  have hP := hX.isProbabilityMeasure
  have hmem : ∀ i, MemLp (X i) 2 P := fun i => (hX.eval i).memLp_two
  have hS := posSemidef_covariance_matrix hX
  have hY := hX.toLp_pi 2
  have := hY.isGaussian_map
  refine IsGaussian.ext ?_ ?_
  · rw [integral_id_multivariateGaussian']
    rw [integral_map hY.aemeasurable aestronglyMeasurable_id]
    ext k
    have hint : Integrable (fun ω => WithLp.toLp 2 (X · ω)) P := hY.integrable
    have := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj k) hint
    simpa [hmean k] using this.symm
  · ext x y
    rw [covarianceBilin_apply_pi hmem, covarianceBilin_multivariateGaussian hS]
    simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The law of a centered Gaussian vector in `κ → ℝ` is the image of `multivariateGaussian 0 S`
under `ofLp`, `S` its covariance matrix. -/
theorem map_eq_map_multivariateGaussian {X : κ → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω k => X k ω) P) (hmean : ∀ k, ∫ ω, X k ω ∂P = 0) :
    P.map (fun ω k => X k ω) = (multivariateGaussian 0 (Matrix.of fun i j => cov[X i, X j; P])).map
      (fun z : EuclideanSpace ℝ κ => z.ofLp) := by
  classical
  rw [← map_toLp_eq_multivariateGaussian hX hmean,
    AEMeasurable.map_map_of_aemeasurable (g := fun z : EuclideanSpace ℝ κ => z.ofLp)
      (by exact (PiLp.continuous_ofLp 2 _).measurable.aemeasurable) (hX.toLp_pi 2).aemeasurable]
  rfl

omit [DecidableEq κ] in
/-- **A centered Gaussian vector is a linear image of i.i.d. standard Gaussians.**  If
`X = (X k)_k` is centered with `HasGaussianLaw`, then its law is the image of
`Measure.pi (fun _ => gaussianReal 0 1)` under `ξ ↦ A ξ`, where `A Aᵀ` is the covariance matrix. -/
theorem exists_matrix_map_eq_pi_gaussianReal {X : κ → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω k => X k ω) P) (hmean : ∀ k, ∫ ω, X k ω ∂P = 0) :
    ∃ A : Matrix κ κ ℝ,
      P.map (fun ω k => X k ω) =
        (Measure.pi fun _ : κ => gaussianReal 0 1).map (fun ξ => A *ᵥ ξ) ∧
      A * Aᵀ = Matrix.of fun i j => cov[X i, X j; P] := by
  classical
  have hS := posSemidef_covariance_matrix hX
  set S : Matrix κ κ ℝ := Matrix.of fun i j => cov[X i, X j; P] with hSdef
  have hAsym : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    have h := (CFC.sqrt_nonneg S).isSelfAdjoint
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h.star_eq
  refine ⟨CFC.sqrt S, ?_, by rw [hAsym]; exact CFC.sqrt_mul_sqrt_self S hS.nonneg⟩
  rw [map_eq_map_multivariateGaussian hX hmean, multivariateGaussian, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext ξ k
  simp [Matrix.toEuclideanCLM_toLp, hSdef]


omit [Fintype κ] [DecidableEq κ] in
/-- Every exponential of the norm of a Gaussian vector is integrable (a consequence of Fernique's
theorem). -/
theorem HasGaussianLaw.integrable_exp_mul_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {X : Ω → E} (hX : HasGaussianLaw X P) (r : ℝ) :
    Integrable (fun ω => Real.exp (r * ‖X ω‖)) P := by
  have := hX.isGaussian_map
  obtain ⟨C, hC, hint⟩ := IsGaussian.exists_integrable_exp_sq (P.map X)
  have hm : Continuous fun x : E => Real.exp (r * ‖x‖) := by fun_prop
  have h : Integrable (fun x : E => Real.exp (r * ‖x‖)) (P.map X) := by
    refine (hint.const_mul (Real.exp (r ^ 2 / (4 * C)))).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
    have key : r ^ 2 / (4 * C) + C * ‖x‖ ^ 2 - r * ‖x‖ =
        (2 * C * ‖x‖ - r) ^ 2 / (4 * C) := by
      field_simp
      ring
    have : 0 ≤ (2 * C * ‖x‖ - r) ^ 2 / (4 * C) := by positivity
    linarith
  exact (integrable_map_measure hm.aestronglyMeasurable hX.aemeasurable).1 h

omit [Fintype κ] [DecidableEq κ] in
/-- The centered case of `integral_smul_comp_eq_integral_fderiv_apply`. -/
private theorem integral_smul_comp_eq_integral_fderiv_apply_of_integral_eq_zero {E V : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Ω → ℝ} {X : Ω → E}
    (hWX : HasGaussianLaw (fun ω => (W ω, X ω)) P) (hW : ∫ ω, W ω ∂P = 0)
    (hX : ∫ ω, X ω ∂P = 0) {F : E → V} (hF : Differentiable ℝ F) {C c D d : ℝ}
    (hFg : ∀ x, ‖F x‖ ≤ C * Real.exp (c * ‖x‖))
    (hFg' : ∀ x, ‖fderiv ℝ F x‖ ≤ D * Real.exp (d * ‖x‖)) :
    ∫ ω, W ω • F (X ω) ∂P = ∫ ω, fderiv ℝ F (X ω) (∫ ω', W ω' • X ω' ∂P) ∂P := by
  classical
  -- coordinates of `(W, X)` in a basis, and their representation by i.i.d. Gaussians
  set n := Module.finrank ℝ E
  set b := Module.finBasis ℝ E with hb
  set T : ℝ × E →L[ℝ] (Unit ⊕ Fin n → ℝ) := ContinuousLinearMap.pi
    (Sum.elim (fun _ => ContinuousLinearMap.fst ℝ ℝ E) fun l =>
      (LinearMap.toContinuousLinearMap (b.coord l)).comp (ContinuousLinearMap.snd ℝ ℝ E)) with hT
  set S : (Unit ⊕ Fin n → ℝ) →L[ℝ] ℝ × E :=
    (ContinuousLinearMap.proj (Sum.inl ())).prod
      (∑ l, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ⊕ Fin n => ℝ)
        (Sum.inr l)).smulRight (b l)) with hS
  have hST : ∀ p, S (T p) = p := fun p => by
    refine Prod.ext (by simp [hS, hT]) ?_
    simp [hS, hT, sum_apply]
  have hY : HasGaussianLaw (fun ω s => T (W ω, X ω) s) P := hWX.map_fun T
  have hXint : Integrable X P := hWX.snd.integrable
  have hYmean : ∀ s, ∫ ω, T (W ω, X ω) s ∂P = 0 := by
    rintro (_ | l)
    · simpa [hT] using hW
    · have h := (LinearMap.toContinuousLinearMap (b.coord l)).integral_comp_comm hXint
      rw [hX, map_zero] at h
      simpa [hT] using h
  obtain ⟨A, hlaw, -⟩ := exists_matrix_map_eq_pi_gaussianReal
    (X := fun s ω => T (W ω, X ω) s) hY hYmean
  set π : Measure (Unit ⊕ Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1 with hπ
  set M : (Unit ⊕ Fin n → ℝ) →L[ℝ] ℝ × E :=
    S.comp (LinearMap.toContinuousLinearMap A.mulVecLin) with hM
  have hlawM : P.map (fun ω => (W ω, X ω)) = π.map M := by
    have h := congrArg (Measure.map S) hlaw
    rw [AEMeasurable.map_map_of_aemeasurable S.continuous.aemeasurable hY.aemeasurable,
      Measure.map_map S.continuous.measurable (by fun_prop)] at h
    change P.map (fun ω => (W ω, X ω)) = π.map (fun x => S (A *ᵥ x))
    simpa only [Function.comp_def, hST] using h
  have htr : ∀ g : ℝ × E → V, StronglyMeasurable g →
      ∫ ω, g (W ω, X ω) ∂P = ∫ ξ, g (M ξ) ∂π := fun g hg => by
    rw [← integral_map hWX.aemeasurable hg.aestronglyMeasurable, hlawM,
      integral_map M.continuous.aemeasurable hg.aestronglyMeasurable]
  -- the representation `W = a ⬝ᵥ ξ`, `X = L ξ`
  set L : (Unit ⊕ Fin n → ℝ) →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp M with hL
  set a : Unit ⊕ Fin n → ℝ := fun j => (M (Pi.single j 1)).1 with ha
  have hMa : ∀ ξ, (M ξ).1 = a ⬝ᵥ ξ := fun ξ => by
    have : ξ = ∑ j, ξ j • (Pi.single j (1 : ℝ) : Unit ⊕ Fin n → ℝ) := by
      ext m; simp [Pi.single_apply]
    conv_lhs => rw [this]
    simp only [map_sum, map_smul, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, dotProduct, ha,
      mul_comm]
  have hnorm : ∀ ξ : Unit ⊕ Fin n → ℝ, ‖ξ‖ ≤ ∑ k, |ξ k| := fun ξ =>
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun k =>
      Finset.single_le_sum (f := fun k => |ξ k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  -- integrability against the Gaussians of anything of exponential growth along `L`
  have hint : ∀ (G : (Unit ⊕ Fin n → ℝ) → V), AEStronglyMeasurable G π → ∀ K r : ℝ,
      (∀ ξ, ‖G ξ‖ ≤ K * Real.exp (r * ∑ k, |ξ k|)) → Integrable G π := fun G hG K r h => by
    refine ((integrable_exp_sum_mul_abs_pi_stdGaussian fun _ => r).const_mul K).mono' hG
      (ae_of_all _ fun ξ => (h ξ).trans_eq ?_)
    rw [Finset.mul_sum]
  have hexp : ∀ (K r : ℝ) (ξ : Unit ⊕ Fin n → ℝ),
      K * Real.exp (r * ‖L ξ‖) ≤ |K| * Real.exp (|r| * ‖L‖ * ∑ k, |ξ k|) := fun K r ξ => by
    refine mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg K)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self r) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ((L.le_opNorm ξ).trans
        (mul_le_mul_of_nonneg_left (hnorm ξ) (norm_nonneg L))) (abs_nonneg r))
  have hdm : ∀ w : E, StronglyMeasurable fun x => fderiv ℝ F x w := fun w =>
    stronglyMeasurable_fderiv_apply_of_differentiable hF w
  have hcomp : ∀ ξ w, fderiv ℝ (F ∘ L) ξ w = fderiv ℝ F (L ξ) (L w) := fun ξ w => by
    rw [((hF (L ξ)).hasFDerivAt.comp ξ L.hasFDerivAt).fderiv]
    rfl
  have h1 : ∀ j : Unit ⊕ Fin n, Integrable (fun ξ => ξ j • F (L ξ)) π := fun j => by
    refine hint _ ((continuous_apply j).smul (hF.continuous.comp
      L.continuous)).aestronglyMeasurable |C| (1 + |c| * ‖L‖) fun ξ => ?_
    have hj : |ξ j| ≤ Real.exp (∑ k, |ξ k|) :=
      (Finset.single_le_sum (f := fun k => |ξ k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans (by linarith [Real.add_one_le_exp (∑ k, |ξ k|)])
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul hj ((hFg _).trans (hexp C c ξ)) (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [add_mul, one_mul, Real.exp_add]
    ring
  have h2 : ∀ w : E, Integrable (fun ξ => fderiv ℝ F (L ξ) w) π := fun w => by
    refine hint _ ((hdm w).comp_measurable L.continuous.measurable).aestronglyMeasurable
      (|D| * ‖w‖) (|d| * ‖L‖) fun ξ => ?_
    refine ((fderiv ℝ F (L ξ)).le_opNorm w).trans ?_
    refine (mul_le_mul_of_nonneg_right ((hFg' _).trans (hexp D d ξ)) (norm_nonneg w)).trans_eq ?_
    ring
  -- Stein's identity along the direction `a`
  have hstein := integral_dotProduct_smul_pi_gaussianReal_eq (fun _ => (1 : ℝ≥0)) a
    (G := F ∘ L) (hF.comp L.differentiable) h1
    (fun j => by simpa only [hcomp] using h2 (L (Pi.single j 1)))
  simp only [NNReal.coe_one, one_mul, hcomp, Function.comp_apply] at hstein
  have hcov : ∫ ω, W ω • X ω ∂P = L a := by
    have htr' : ∫ ω, W ω • X ω ∂P = ∫ ξ, (M ξ).1 • (M ξ).2 ∂π := by
      have hg : Continuous fun p : ℝ × E => p.1 • p.2 := by fun_prop
      rw [← integral_map (f := fun p : ℝ × E => p.1 • p.2) hWX.aemeasurable
        hg.aestronglyMeasurable, hlawM,
        integral_map M.continuous.aemeasurable hg.aestronglyMeasurable]
    have h1L : ∀ j : Unit ⊕ Fin n, Integrable (fun ξ => ξ j • L ξ) π := fun j => by
      refine ((integrable_exp_sum_mul_abs_pi_stdGaussian fun _ => (2 : ℝ)).const_mul ‖L‖).mono'
        ((continuous_apply j).smul L.continuous).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
      have hle : ∑ k, |ξ k| ≤ Real.exp (∑ k, |ξ k|) := by
        linarith [Real.add_one_le_exp (∑ k, |ξ k|)]
      have hj : |ξ j| ≤ Real.exp (∑ k, |ξ k|) :=
        (Finset.single_le_sum (f := fun k => |ξ k|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)).trans hle
      rw [norm_smul, Real.norm_eq_abs, ← Finset.mul_sum, two_mul, Real.exp_add]
      refine (mul_le_mul hj ((L.le_opNorm ξ).trans
        (mul_le_mul_of_nonneg_left ((hnorm ξ).trans hle) (norm_nonneg L))) (norm_nonneg _)
        (Real.exp_pos _).le).trans_eq ?_
      ring
    have h := integral_dotProduct_smul_pi_gaussianReal_eq (fun _ => (1 : ℝ≥0)) a
      (G := L) L.differentiable h1L (fun j => by
        simp only [ContinuousLinearMap.fderiv]; exact integrable_const _)
    simp only [NNReal.coe_one, one_mul, ContinuousLinearMap.fderiv] at h
    rw [htr']
    simp only [hMa]
    refine h.trans ?_
    rw [integral_const, probReal_univ, one_smul]
  have hg1 : StronglyMeasurable fun p : ℝ × E => p.1 • F p.2 :=
    (continuous_fst.smul (hF.continuous.comp continuous_snd)).stronglyMeasurable
  have hg2 : StronglyMeasurable fun p : ℝ × E => fderiv ℝ F p.2 (L a) :=
    (hdm (L a)).comp_measurable measurable_snd
  rw [hcov, htr _ hg1, htr _ hg2]
  simp only [hMa]
  exact hstein

omit [Fintype κ] [DecidableEq κ] in
/-- **Gaussian integration by parts for vectors.** Let `(W, X)` be a Gaussian vector with `W`
centered, `X` with values in a finite-dimensional normed space `E` (and any mean), and let
`F : E → V` be differentiable with `F` and its derivative growing at most exponentially. Then
`𝔼[W • F(X)] = 𝔼[DF(X) (𝔼[W • X])]`. Only `W` needs to be centered: the general case reduces to
the centered one by translating `X` by its mean, which does not change `𝔼[W • X]`. -/
theorem integral_smul_comp_eq_integral_fderiv_apply {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Ω → ℝ} {X : Ω → E}
    (hWX : HasGaussianLaw (fun ω => (W ω, X ω)) P) (hW : ∫ ω, W ω ∂P = 0)
    {F : E → V} (hF : Differentiable ℝ F) {C c D d : ℝ}
    (hFg : ∀ x, ‖F x‖ ≤ C * Real.exp (c * ‖x‖))
    (hFg' : ∀ x, ‖fderiv ℝ F x‖ ≤ D * Real.exp (d * ‖x‖)) :
    ∫ ω, W ω • F (X ω) ∂P = ∫ ω, fderiv ℝ F (X ω) (∫ ω', W ω' • X ω' ∂P) ∂P := by
  have hP := hWX.isProbabilityMeasure
  obtain ⟨m, hm⟩ : ∃ m : E, m = ∫ ω, X ω ∂P := ⟨_, rfl⟩
  have hXint : Integrable X P := hWX.snd.integrable
  -- the translated vector `(W, X - m)` is a centered Gaussian vector
  have hc : HasGaussianLaw (fun ω => (W ω, X ω) + ((0 : ℝ), -m)) P := by
    have := hWX.isGaussian_map
    have : IsGaussian (P.map fun ω => (W ω, X ω) + ((0 : ℝ), -m)) := by
      rw [show (fun ω => (W ω, X ω) + ((0 : ℝ), -m)) =
          (fun p : ℝ × E => p + ((0 : ℝ), -m)) ∘ fun ω => (W ω, X ω) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable (measurable_add_const _).aemeasurable
          hWX.aemeasurable]
      infer_instance
    exact IsGaussian.hasGaussianLaw (hWX.aemeasurable.add_const _)
  have hWX₀ : HasGaussianLaw (fun ω => (W ω, X ω - m)) P :=
    hc.congr (ae_of_all _ fun ω => by simp [sub_eq_add_neg])
  have hX₀ : ∫ ω, (X ω - m) ∂P = 0 := by
    rw [integral_sub hXint (integrable_const m), integral_const, probReal_univ, one_smul, hm,
      sub_self]
  -- exponential growth is preserved by the translation
  have hgr : ∀ (K r : ℝ) (x : E),
      K * Real.exp (r * ‖m + x‖) ≤ |K| * Real.exp (|r| * ‖m‖) * Real.exp (|r| * ‖x‖) := by
    intro K r x
    calc K * Real.exp (r * ‖m + x‖) ≤ |K| * Real.exp (|r| * (‖m‖ + ‖x‖)) :=
          mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right
            (le_abs_self r) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _)
              (abs_nonneg r)))) (Real.exp_pos _).le (abs_nonneg K)
      _ = |K| * Real.exp (|r| * ‖m‖) * Real.exp (|r| * ‖x‖) := by
          rw [mul_add, Real.exp_add, mul_assoc]
  have h := integral_smul_comp_eq_integral_fderiv_apply_of_integral_eq_zero hWX₀ hW hX₀
    (F := fun x => F (m + x)) (hF.comp (differentiable_id.const_add m))
    (fun x => (hFg (m + x)).trans (hgr C c x))
    (fun x => by rw [fderiv_comp_add_left]; exact (hFg' (m + x)).trans (hgr D d x))
  have hWXi : Integrable (fun ω => W ω • X ω) P :=
    memLp_one_iff_integrable.1 (hWX.fst.memLp_two.smul hWX.snd.memLp_two)
  have hcov : ∫ ω, W ω • (X ω - m) ∂P = ∫ ω, W ω • X ω ∂P := by
    simp_rw [smul_sub]
    rw [integral_sub hWXi (hWX.fst.integrable.smul_const m), integral_smul_const, hW, zero_smul,
      sub_zero]
  simpa only [add_sub_cancel, fderiv_comp_add_left, hcov] using h

omit [DecidableEq κ] in
/-- Exponential growth in `‖y‖₁` implies exponential growth in the supremum norm. -/
theorem mul_exp_mul_sum_abs_le_mul_exp_norm (K r : ℝ) (y : κ → ℝ) :
    K * Real.exp (r * ∑ l, |y l|) ≤ |K| * Real.exp (|r| * Fintype.card κ * ‖y‖) := by
  have h1 : ∑ l, |y l| ≤ Fintype.card κ * ‖y‖ := by
    have h := Finset.sum_le_card_nsmul Finset.univ (fun l => |y l|) ‖y‖
      fun l _ => norm_le_pi_norm y l
    rwa [Finset.card_univ, nsmul_eq_mul] at h
  refine mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg K)
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_abs_self r)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg r))

omit [DecidableEq κ] in
/-- **Integrability of exponentially bounded functions of a Gaussian vector**, valued in any
second-countable normed group: if `X` is a Gaussian vector (with any mean) and `F` is measurable
with `‖F y‖ ≤ C exp (c ‖y‖₁)`, then `F(X)` is integrable. This follows from Fernique's theorem
(`HasGaussianLaw.integrable_exp_mul_norm`); no centering is needed. -/
theorem integrable_comp_of_norm_le_exp_growth {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {X : κ → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω k => X k ω) P)
    {F : (κ → ℝ) → E} (hFm : Measurable F) {C c : ℝ}
    (hF : ∀ y, ‖F y‖ ≤ C * Real.exp (c * ∑ l, |y l|)) :
    Integrable (fun ω => F fun k => X k ω) P :=
  ((hX.integrable_exp_mul_norm (|c| * Fintype.card κ)).const_mul |C|).mono'
    (hFm.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun _ => (hF _).trans (mul_exp_mul_sum_abs_le_mul_exp_norm C c _))

omit [DecidableEq κ] in
/-- **Integrability of exponentially bounded functions of a Gaussian vector:** if `X` is a Gaussian
vector (with any mean) and `F` is measurable with `|F y| ≤ C exp (c ‖y‖₁)`, then `F(X)` is
integrable. The real case of `integrable_comp_of_norm_le_exp_growth`. -/
theorem integrable_comp_of_exp_growth {X : κ → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω k => X k ω) P)
    {F : (κ → ℝ) → ℝ} (hFm : Measurable F) {C c : ℝ}
    (hF : ∀ y, |F y| ≤ C * Real.exp (c * ∑ l, |y l|)) :
    Integrable (fun ω => F fun k => X k ω) P :=
  integrable_comp_of_norm_le_exp_growth hX hFm hF

omit [DecidableEq κ] in
/-- **Differentiation under the integral against a Gaussian vector**, locally in the parameter.
Let `X` be a Gaussian vector (with any mean) and `G s`, for `s` in a neighbourhood `U` of `s₀`, a
family
of measurable functions, differentiable in `s` with `|∂ₛ G s y| ≤ C exp (c ‖y‖₁)`, and
`|G s₀ y| ≤ C₀ exp (c₀ ‖y‖₁)`.  Then `(d/ds) 𝔼 G s (X) = 𝔼 ∂ₛ G s (X)`. -/
theorem hasDerivAt_integral_comp_of_exp_growth_of_mem_nhds {X : κ → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω k => X k ω) P)
    {G G' : ℝ → (κ → ℝ) → ℝ} {s₀ : ℝ} {U : Set ℝ} (hU : U ∈ nhds s₀)
    (hGm : ∀ s ∈ U, Measurable (G s)) (hG'm : Measurable (G' s₀))
    (hG : ∀ s ∈ U, ∀ y, HasDerivAt (fun s => G s y) (G' s y) s) {C c : ℝ}
    (hG' : ∀ s ∈ U, ∀ y, |G' s y| ≤ C * Real.exp (c * ∑ l, |y l|)) {C₀ c₀ : ℝ}
    (hG₀ : ∀ y, |G s₀ y| ≤ C₀ * Real.exp (c₀ * ∑ l, |y l|)) :
    HasDerivAt (fun s => ∫ ω, G s (fun k => X k ω) ∂P)
      (∫ ω, G' s₀ (fun k => X k ω) ∂P) s₀ := by
  have hXm := hX.aemeasurable
  have hbd : Integrable (fun ω => |C| * Real.exp (|c| * ∑ l, |X l ω|)) P :=
    integrable_comp_of_exp_growth hX (F := fun y => |C| * Real.exp (|c| * ∑ l, |y l|))
      (by fun_prop) (C := |C|) (c := |c|) fun y => le_of_eq (abs_of_nonneg (by positivity))
  have hle : ∀ y : κ → ℝ, C * Real.exp (c * ∑ l, |y l|) ≤ |C| * Real.exp (|c| * ∑ l, |y l|) :=
    fun y => mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (le_abs_self c) (Finset.sum_nonneg fun _ _ => abs_nonneg _))) (Real.exp_pos _).le
      (abs_nonneg C)
  have hint0 : Integrable (fun ω => G s₀ fun k => X k ω) P :=
    integrable_comp_of_exp_growth hX (hGm s₀ (mem_of_mem_nhds hU)) hG₀
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun s ω => G s fun k => X k ω) (F' := fun s ω => G' s fun k => X k ω)
    (bound := fun ω => |C| * Real.exp (|c| * ∑ l, |X l ω|)) (s := U) hU
    (Filter.eventually_of_mem hU fun s hs =>
      ((hGm s hs).comp_aemeasurable hXm).aestronglyMeasurable)
    hint0 ((hG'm.comp_aemeasurable hXm).aestronglyMeasurable)
    (ae_of_all _ fun ω s hs => by
      rw [Real.norm_eq_abs]
      exact (hG' s hs _).trans (hle _))
    hbd (ae_of_all _ fun ω s hs => hG s hs _)).2

omit [DecidableEq κ] in
/-- **Differentiation under the integral against a Gaussian vector**, with hypotheses for all
values of the parameter.  Let `X` be a Gaussian vector and `G s` a family of measurable
functions, differentiable in `s` with `|∂ₛ G s y| ≤ C exp (c ‖y‖₁)` uniformly in `s`, and
`|G s₀ y| ≤ C₀ exp (c₀ ‖y‖₁)`.  Then `(d/ds) 𝔼 G s (X) = 𝔼 ∂ₛ G s (X)`. -/
theorem hasDerivAt_integral_comp_of_exp_growth {X : κ → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω k => X k ω) P)
    {G G' : ℝ → (κ → ℝ) → ℝ} (s₀ : ℝ) (hGm : ∀ s, Measurable (G s))
    (hG'm : Measurable (G' s₀)) (hG : ∀ s y, HasDerivAt (fun s => G s y) (G' s y) s) {C c : ℝ}
    (hG' : ∀ s y, |G' s y| ≤ C * Real.exp (c * ∑ l, |y l|)) {C₀ c₀ : ℝ}
    (hG₀ : ∀ y, |G s₀ y| ≤ C₀ * Real.exp (c₀ * ∑ l, |y l|)) :
    HasDerivAt (fun s => ∫ ω, G s (fun k => X k ω) ∂P)
      (∫ ω, G' s₀ (fun k => X k ω) ∂P) s₀ :=
  hasDerivAt_integral_comp_of_exp_growth_of_mem_nhds hX Filter.univ_mem
    (fun s _ => hGm s) hG'm (fun s _ => hG s) (fun s _ => hG' s) hG₀

/-- Reindexing a finite Gaussian vector and multiplying each new coordinate by a deterministic
scalar preserves its joint Gaussian law.  The reindexing need not be injective, so this also
covers duplicated and signed coordinates. -/
theorem HasGaussianLaw.reindex_mul {Ω κ κ' : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Finite κ] [Finite κ'] {X : κ → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω k => X k ω) P) (e : κ' → κ) (c : κ' → ℝ) :
    HasGaussianLaw (fun ω k => c k * X (e k) ω) P := by
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite κ'
  let L : (κ → ℝ) →L[ℝ] (κ' → ℝ) := ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) (e k)).smulRight (c k)
  convert hX.map_fun L using 1
  ext ω k
  simp [L, mul_comm]

/-- Reindexing a finite Gaussian vector preserves its joint Gaussian law. -/
theorem HasGaussianLaw.reindex {Ω κ κ' : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Finite κ] [Finite κ'] {X : κ → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω k => X k ω) P) (e : κ' → κ) :
    HasGaussianLaw (fun ω k => X (e k) ω) P := by
  simpa using hX.reindex_mul e (fun _ => 1)

section Aux

variable {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]

/-- Exponential growth in `‖y‖₁` is inherited by restricting a vector to a sub-index set. -/
theorem abs_comp_inr_le_of_exp_growth {G : (κ₂ → ℝ) → ℝ} {C c : ℝ}
    (hG : ∀ y, |G y| ≤ C * Real.exp (c * ∑ l, |y l|)) (v : κ₁ ⊕ κ₂ → ℝ) :
    |G (fun l => v (Sum.inr l))| ≤ C * Real.exp (|c| * ∑ s, |v s|) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hG 0)) (Real.exp_pos _)
  refine (hG _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
  calc c * ∑ l, |v (Sum.inr l)| ≤ |c| * ∑ l, |v (Sum.inr l)| :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    _ ≤ |c| * ∑ s, |v s| := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
        rw [Fintype.sum_sum_type]
        exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)

variable [DecidableEq κ₂]

omit [Fintype κ₁] [DecidableEq κ₂] in
/-- The coordinates of `∫ w • V` for a square integrable weight `w` and a square integrable
vector `V = (V k)ₖ`. -/
theorem integral_smul_pi_apply_eq_integral_mul {w : Ω → ℝ} {V : κ₂ → Ω → ℝ} (hw : MemLp w 2 P)
    (hV : MemLp (fun ω k => V k ω) 2 P) (k : κ₂) :
    (∫ ω, w ω • (fun k => V k ω) ∂P) k = ∫ ω, w ω * V k ω ∂P := by
  have hint : Integrable (fun ω => w ω • fun k => V k ω) P :=
    memLp_one_iff_integrable.1 (hw.smul hV)
  rw [eval_integral fun l => Integrable.eval hint l]
  rfl

omit [Fintype κ₁] in
/-- A linear map on `κ → ℝ` evaluated through the coordinate directions. -/
theorem apply_eq_sum_smul_apply_pi_single {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (L : (κ₂ → ℝ) →L[ℝ] V) (w : κ₂ → ℝ) :
    L w = ∑ l, w l • L (Pi.single l 1) := by
  have : w = ∑ l, w l • (Pi.single l (1 : ℝ) : κ₂ → ℝ) := by
    ext m; simp [Pi.single_apply]
  conv_lhs => rw [this]
  simp only [map_sum, map_smul]

omit [Fintype κ₁] in
/-- Exponential bounds on the partial derivatives bound the derivative in operator norm. -/
theorem norm_fderiv_le_of_abs_fderiv_pi_single_le {F : (κ₂ → ℝ) → ℝ} {D d : κ₂ → ℝ}
    (hF : ∀ l y, |fderiv ℝ F y (Pi.single l 1)| ≤ D l * Real.exp (d l * ∑ l, |y l|))
    (y : κ₂ → ℝ) : ‖fderiv ℝ F y‖ ≤
      (∑ l, |D l|) * Real.exp ((∑ l, |d l|) * Fintype.card κ₂ * ‖y‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [apply_eq_sum_smul_apply_pi_single (fderiv ℝ F y) w, Real.norm_eq_abs, Finset.sum_mul,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [smul_eq_mul, abs_mul, mul_comm]
  refine mul_le_mul ((hF l y).trans ((mul_exp_mul_sum_abs_le_mul_exp_norm (D l) (d l) y).trans ?_))
    (norm_le_pi_norm w l) (abs_nonneg _) (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun l => |d l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l)) (Nat.cast_nonneg _))
    (norm_nonneg _))) (abs_nonneg _)

omit [Fintype κ₁] in
/-- **Gaussian integration by parts against a jointly Gaussian test variable.**
If the family `W ⊕ X` is jointly Gaussian, `W i` is centered (`X` may have any mean), and `F` is
differentiable with exponentially bounded value and partial derivatives, then
`𝔼[W i F(X)] = ∑ l, 𝔼[W i X l] 𝔼[∂ₗ F(X)]`. This is the coordinate form of
`integral_smul_comp_eq_integral_fderiv_apply`; in applications `W` is the part of the Gaussian
field that does not enter `F`. -/
theorem integral_mul_comp_eq_sum_integral_mul_of_sum [Finite κ₁] {W : κ₁ → Ω → ℝ} {X : κ₂ → Ω → ℝ}
    (hWX : HasGaussianLaw (fun ω s => Sum.elim W X s ω) P) {i : κ₁}
    (hW : ∫ ω, W i ω ∂P = 0)
    {F : (κ₂ → ℝ) → ℝ} (hF : Differentiable ℝ F) {C c : ℝ}
    (hFg : ∀ y, |F y| ≤ C * Real.exp (c * ∑ l, |y l|)) {D d : κ₂ → ℝ}
    (hFg' : ∀ l y, |fderiv ℝ F y (Pi.single l 1)| ≤ D l * Real.exp (d l * ∑ l, |y l|)) :
    ∫ ω, W i ω * F (fun l => X l ω) ∂P =
      ∑ l, (∫ ω, W i ω * X l ω ∂P) * ∫ ω, fderiv ℝ F (fun k => X k ω) (Pi.single l 1) ∂P := by
  have := Fintype.ofFinite κ₁
  set R : (κ₁ ⊕ κ₂ → ℝ) →L[ℝ] ℝ × (κ₂ → ℝ) :=
    (ContinuousLinearMap.proj (Sum.inl i)).prod
      (ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (Sum.inr l)) with hR
  have hpair : HasGaussianLaw (fun ω => (W i ω, fun l => X l ω)) P := hWX.map_fun R
  have hXG : HasGaussianLaw (fun ω l => X l ω) P := hpair.snd
  have hsum : ∀ (w y : κ₂ → ℝ),
      fderiv ℝ F y w = ∑ l, w l * fderiv ℝ F y (Pi.single l 1) := fun w y =>
    apply_eq_sum_smul_apply_pi_single (fderiv ℝ F y) w
  have h := integral_smul_comp_eq_integral_fderiv_apply hpair hW hF
    (C := |C|) (c := |c| * Fintype.card κ₂)
    (fun y => (hFg y).trans (mul_exp_mul_sum_abs_le_mul_exp_norm C c y))
    (norm_fderiv_le_of_abs_fderiv_pi_single_le hFg')
  have hcov : ∀ l, (∫ ω, W i ω • (fun l => X l ω) ∂P) l = ∫ ω, W i ω * X l ω ∂P :=
    integral_smul_pi_apply_eq_integral_mul hpair.fst.memLp_two hXG.memLp_two
  have hd : ∀ l, Integrable (fun ω => fderiv ℝ F (fun k => X k ω) (Pi.single l 1)) P :=
    fun l => integrable_comp_of_exp_growth hXG (measurable_fderiv_apply_const ℝ F _) (hFg' l)
  simp only [smul_eq_mul] at h
  simp only [h, hsum (∫ ω, W i ω • (fun l => X l ω) ∂P), hcov]
  rw [integral_finsetSum _ fun l _ => (hd l).const_mul _]
  simp only [integral_const_mul]

omit [Fintype κ₁] [DecidableEq κ₂] in
/-- **Integrability of `exp (A X)`** for a Gaussian family `W ⊕ X` (with any mean) and a
measurable `A` with `|A y| ≤ c₁ + c₂ ‖y‖₁`. -/
theorem integrable_exp_comp_of_sum [Finite κ₁] {W : κ₁ → Ω → ℝ} {X : κ₂ → Ω → ℝ}
    (hWX : HasGaussianLaw (fun ω s => Sum.elim W X s ω) P)
    {A : (κ₂ → ℝ) → ℝ} (hAm : Measurable A) {c₁ c₂ : ℝ}
    (hAg : ∀ y, |A y| ≤ c₁ + c₂ * ∑ l, |y l|) :
    Integrable (fun ω => Real.exp (A fun l => X l ω)) P := by
  have := Fintype.ofFinite κ₁
  have hXG : HasGaussianLaw (fun ω l => X l ω) P :=
    hWX.map_fun (ContinuousLinearMap.pi fun l : κ₂ =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ₁ ⊕ κ₂ => ℝ) (Sum.inr l))
  refine integrable_comp_of_exp_growth hXG (F := fun y => Real.exp (A y)) hAm.exp
    (C := Real.exp c₁) (c := c₂) fun y => ?_
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (hAg y))

omit [Fintype κ₁] [DecidableEq κ₂] in
/-- **Integrability of `W i · exp (A X)`** for a Gaussian family `W ⊕ X` (with any mean) and a
measurable `A` with `|A y| ≤ c₁ + c₂ ‖y‖₁`; this makes the integrals in
`integral_mul_exp_comp_eq_sum_integral_mul_of_sum` meaningful. -/
theorem integrable_mul_exp_comp_of_sum [Finite κ₁] {W : κ₁ → Ω → ℝ} {X : κ₂ → Ω → ℝ}
    (hWX : HasGaussianLaw (fun ω s => Sum.elim W X s ω) P) {i : κ₁}
    {A : (κ₂ → ℝ) → ℝ} (hAm : Measurable A) {c₁ c₂ : ℝ}
    (hAg : ∀ y, |A y| ≤ c₁ + c₂ * ∑ l, |y l|) :
    Integrable (fun ω => W i ω * Real.exp (A fun l => X l ω)) P := by
  have := Fintype.ofFinite κ₁
  have hZ : HasGaussianLaw (fun ω s => Sum.elim (fun _ : Unit => W i) X s ω) P := by
    convert hWX.reindex (Sum.map (fun _ : Unit => i) id) using 1
    funext ω s
    rcases s with _ | l <;> rfl
  have hexp : ∀ y, |Real.exp (A y)| ≤ Real.exp c₁ * Real.exp (c₂ * ∑ l, |y l|) := fun y => by
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hAg y))
  refine integrable_comp_of_exp_growth (X := Sum.elim (fun _ : Unit => W i) X) hZ
    (F := fun y => y (Sum.inl ()) * Real.exp (A fun l => y (Sum.inr l)))
    (by fun_prop) (C := Real.exp c₁) (c := |c₂| + 1) fun y => ?_
  have h1 := abs_comp_inr_le_of_exp_growth (G := fun y' => Real.exp (A y')) hexp y
  have h2 : |y (Sum.inl ())| ≤ ∑ s, |y s| :=
    Finset.single_le_sum (f := fun s => |y s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
  rw [abs_mul]
  calc |y (Sum.inl ())| * |Real.exp (A fun l => y (Sum.inr l))|
      ≤ Real.exp (∑ s, |y s|) * (Real.exp c₁ * Real.exp (|c₂| * ∑ s, |y s|)) :=
        mul_le_mul ((h2.trans (by linarith [Real.add_one_le_exp (∑ s, |y s|)]))) h1
          (abs_nonneg _) (Real.exp_pos _).le
    _ = Real.exp c₁ * Real.exp ((|c₂| + 1) * ∑ s, |y s|) := by
        rw [add_mul, one_mul, Real.exp_add]; ring

omit [Fintype κ₁] in
/-- **Gaussian integration by parts for the exponential of a smooth functional.**  For a Gaussian
family `W ⊕ X` with `W i` centered and a differentiable `A` with `|A y| ≤ c₁ + c₂ ‖y‖₁`
and bounded partial derivatives `|∂ₗ A| ≤ c₃`,
`𝔼[W i exp (A X)] = ∑ l, 𝔼[W i X l] 𝔼[exp (A X) ∂ₗ A(X)]`.
This is `integral_mul_comp_eq_sum_integral_mul_of_sum` for `F = exp ∘ A`; it covers the Gibbs
weights and partition functions of the spin-glass models, where `A` is a combination of
`log ∑ exp`. -/
theorem integral_mul_exp_comp_eq_sum_integral_mul_of_sum [Finite κ₁] {W : κ₁ → Ω → ℝ}
    {X : κ₂ → Ω → ℝ} (hWX : HasGaussianLaw (fun ω s => Sum.elim W X s ω) P) {i : κ₁}
    (hW : ∫ ω, W i ω ∂P = 0)
    {A : (κ₂ → ℝ) → ℝ} (hA : Differentiable ℝ A) {c₁ c₂ c₃ : ℝ}
    (hAg : ∀ y, |A y| ≤ c₁ + c₂ * ∑ l, |y l|)
    (hAg' : ∀ l y, |fderiv ℝ A y (Pi.single l 1)| ≤ c₃) :
    ∫ ω, W i ω * Real.exp (A fun l => X l ω) ∂P =
      ∑ l, (∫ ω, W i ω * X l ω ∂P) *
        ∫ ω, Real.exp (A fun k => X k ω) * fderiv ℝ A (fun k => X k ω) (Pi.single l 1) ∂P := by
  have hE : Differentiable ℝ fun y => Real.exp (A y) := Real.differentiable_exp.comp hA
  have hd : ∀ l y, fderiv ℝ (fun y => Real.exp (A y)) y (Pi.single l 1) =
      Real.exp (A y) * fderiv ℝ A y (Pi.single l 1) := by
    intro l y
    rw [fderiv_exp (hA y)]
    simp
  have hexp : ∀ y, Real.exp (A y) ≤ Real.exp c₁ * Real.exp (c₂ * ∑ l, |y l|) := fun y => by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (hAg y))
  have h := integral_mul_comp_eq_sum_integral_mul_of_sum hWX hW hE (C := Real.exp c₁)
    (c := c₂) (fun y => by rw [abs_of_pos (Real.exp_pos _)]; exact hexp y)
    (D := fun _ => c₃ * Real.exp c₁) (d := fun _ => c₂) (fun l y => by
      rw [hd, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (A y) * |fderiv ℝ A y (Pi.single l 1)|
          ≤ (Real.exp c₁ * Real.exp (c₂ * ∑ l, |y l|)) * c₃ :=
            mul_le_mul (hexp y) (hAg' l y) (abs_nonneg _) (by positivity)
        _ = c₃ * Real.exp c₁ * Real.exp (c₂ * ∑ l, |y l|) := by ring)
  simpa only [hd] using h

end Aux

/-- **Gaussian integration by parts (Panchenko Eq. (1.25)).**  For a centered Gaussian vector
`X` and a differentiable `F` whose value and partial derivatives grow at most exponentially in
`‖y‖₁`, `𝔼[X i F(X)] = ∑ l, 𝔼[X i X l] 𝔼[∂ₗ F(X)]`, where
`∂ₗ F y = fderiv ℝ F y (Pi.single l 1)`. Only `𝔼[X i] = 0` is used (see
`integral_mul_comp_eq_sum_integral_mul_of_sum`); the hypothesis is stated for all coordinates as in
Panchenko. -/
theorem integral_mul_comp_eq_sum_integral_mul {X : κ → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω k => X k ω) P) (hmean : ∀ k, ∫ ω, X k ω ∂P = 0) (i : κ)
    {F : (κ → ℝ) → ℝ} (hF : Differentiable ℝ F) {C c : ℝ}
    (hFg : ∀ y, |F y| ≤ C * Real.exp (c * ∑ l, |y l|)) {D d : κ → ℝ}
    (hFg' : ∀ l y, |fderiv ℝ F y (Pi.single l 1)| ≤ D l * Real.exp (d l * ∑ l, |y l|)) :
    ∫ ω, X i ω * F (fun k => X k ω) ∂P =
      ∑ l, (∫ ω, X i ω * X l ω ∂P) * ∫ ω, fderiv ℝ F (fun k => X k ω) (Pi.single l 1) ∂P := by
  have hXX : HasGaussianLaw (fun ω s => Sum.elim X X s ω) P := by
    convert hX.reindex (Sum.elim id id) using 1
    funext ω s
    rcases s with k | k <;> rfl
  exact integral_mul_comp_eq_sum_integral_mul_of_sum hXX (hmean i) hF hFg hFg'


/-- A Gaussian vector with a finite index type is a Gaussian process, the converse of
`IsGaussianProcess.hasGaussianLaw_pi`. -/
theorem HasGaussianLaw.isGaussianProcess {S : Type*} [Finite S] {X : S → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω s => X s ω) P) : IsGaussianProcess X P where
  hasGaussianLaw I := by
    have := Fintype.ofFinite S
    let L : (S → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj (s : S)
    exact hX.map_fun L

section Monomial

variable {κ' : Type*} [Fintype κ']

/-- A sub-product of coordinates is bounded by `exp (∑ |y l|)`. -/
theorem abs_prod_le_exp_sum (s : Finset κ') (y : κ' → ℝ) :
    |∏ i ∈ s, y i| ≤ Real.exp (∑ l, |y l|) := by
  rw [Finset.abs_prod]
  calc ∏ i ∈ s, |y i| ≤ ∏ i ∈ s, Real.exp |y i| :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          fun i _ => by linarith [Real.add_one_le_exp (|y i|)]
    _ = Real.exp (∑ i ∈ s, |y i|) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑ l, |y l|) :=
        Real.exp_le_exp.2 (Finset.sum_le_sum_of_subset_of_nonneg s.subset_univ
          fun _ _ _ => abs_nonneg _)

variable [DecidableEq κ']

/-- The partial derivatives of a product of one-variable functions `y ↦ ∏ i, ϕ i (y i)`:
`∂_l = ϕ_l'(y_l) ∏_{i ≠ l} ϕ_i(y_i)`. -/
theorem fderiv_prod_comp_apply_pi_single {ϕ : κ' → ℝ → ℝ} {y : κ' → ℝ}
    (hϕ : ∀ i, DifferentiableAt ℝ (ϕ i) (y i)) (l : κ') :
    fderiv ℝ (fun y : κ' → ℝ => ∏ i, ϕ i (y i)) y (Pi.single l 1) =
      deriv (ϕ l) (y l) * ∏ i ∈ Finset.univ.erase l, ϕ i (y i) := by
  have hterm (i : κ') : HasFDerivAt (fun x : κ' → ℝ => ϕ i (x i))
      (deriv (ϕ i) (y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ' => ℝ) i) y :=
    (hϕ i).hasDerivAt.comp_hasFDerivAt y
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ' => ℝ) i).hasFDerivAt
  rw [(HasFDerivAt.finsetProd fun i _ => hterm i).fderiv]
  simp [Pi.single_apply, mul_comm]

/-- The partial derivatives of the monomial `y ↦ ∏ i, y i` are the erased products. -/
theorem fderiv_prod_apply_pi_single (y : κ' → ℝ) (l : κ') :
    fderiv ℝ (fun y : κ' → ℝ => ∏ i, y i) y (Pi.single l 1) = ∏ i ∈ Finset.univ.erase l, y i := by
  simpa using fderiv_prod_comp_apply_pi_single (ϕ := fun _ => id) (y := y)
    (fun _ => differentiableAt_id) l

/-- **Multilinear Stein identity.**  For a Gaussian family `W ⊕ Y` with `W` centered (`Y` may have
any mean),
`𝔼[W ∏ᵢ Yᵢ] = ∑ⱼ 𝔼[W Yⱼ] 𝔼[∏_{i ≠ j} Yᵢ]`.  This is
`integral_mul_comp_eq_sum_integral_mul_of_sum` for the monomial `F y = ∏ᵢ yᵢ`, whose value and
partial derivatives are bounded by `exp (∑ |yᵢ|)`; no integrability hypothesis is needed. -/
theorem integral_mul_prod_eq_sum_integral_prod_erase {W : Ω → ℝ} {Y : κ' → Ω → ℝ}
    (hWY : HasGaussianLaw (fun ω s => Sum.elim (fun _ : Unit => W) Y s ω) P)
    (hW : ∫ ω, W ω ∂P = 0) :
    ∫ ω, W ω * ∏ i, Y i ω ∂P =
      ∑ j, (∫ ω, W ω * Y j ω ∂P) * ∫ ω, ∏ i ∈ Finset.univ.erase j, Y i ω ∂P := by
  have h := integral_mul_comp_eq_sum_integral_mul_of_sum (W := fun _ : Unit => W) (X := Y) hWY
    (i := ()) hW (F := fun y => ∏ i, y i) (by fun_prop) (C := 1) (c := 1)
    (fun y => by simpa using abs_prod_le_exp_sum Finset.univ y) (D := fun _ => 1) (d := fun _ => 1)
    (fun l y => by
      rw [fderiv_prod_apply_pi_single]
      simpa using abs_prod_le_exp_sum _ y)
  simpa [fderiv_prod_apply_pi_single] using h

end Monomial

/-- **Gaussian laws on a product space with independent coordinates.**  If `f` and `g` have
Gaussian laws under `μ` and `ν`, then `z ↦ (f z.1, g z.2)` has a Gaussian law under `μ.prod ν`
(the product of two Gaussian measures is Gaussian). -/
theorem HasGaussianLaw.prodMk_prod {Ω₁ Ω₂ E F : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {μ : Measure Ω₁} {ν : Measure Ω₂}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopologyEither E F] {f : Ω₁ → E} {g : Ω₂ → F}
    (hf : HasGaussianLaw f μ) (hg : HasGaussianLaw g ν) :
    HasGaussianLaw (fun z : Ω₁ × Ω₂ => (f z.1, g z.2)) (μ.prod ν) := by
  have := hf.isProbabilityMeasure
  have := hg.isProbabilityMeasure
  have hfm : AEMeasurable (fun z : Ω₁ × Ω₂ => f z.1) (μ.prod ν) :=
    hf.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hgm : AEMeasurable (fun z : Ω₁ × Ω₂ => g z.2) (μ.prod ν) :=
    hg.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have h : (μ.prod ν).map (fun z : Ω₁ × Ω₂ => (f z.1, g z.2)) = (μ.map f).prod (ν.map g) := by
    have hae : (fun z : Ω₁ × Ω₂ => (f z.1, g z.2)) =ᵐ[μ.prod ν]
        Prod.map (hf.aemeasurable.mk f) (hg.aemeasurable.mk g) :=
      (Measure.quasiMeasurePreserving_fst.ae_eq_comp hf.aemeasurable.ae_eq_mk).prodMk
        (Measure.quasiMeasurePreserving_snd.ae_eq_comp hg.aemeasurable.ae_eq_mk)
    rw [Measure.map_congr hae, Measure.map_congr hf.aemeasurable.ae_eq_mk,
      Measure.map_congr hg.aemeasurable.ae_eq_mk]
    exact (Measure.map_prod_map μ ν hf.aemeasurable.measurable_mk
      hg.aemeasurable.measurable_mk).symm
  refine ⟨hfm.prodMk hgm, ?_⟩
  have := hf.isGaussian_map
  have := hg.isGaussian_map
  rw [h]
  infer_instance

/-- **Independent Gaussian vectors from different source spaces are jointly Gaussian.**  The
two index types may differ, as for a pair disorder and a site cavity field. For two copies of one
vector take `g = f` and `ν = μ`. -/
theorem HasGaussianLaw.sumElim_prod_of_independent {Ω₁ Ω₂ κ₁ κ₂ : Type*}
    {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂} {μ : Measure Ω₁} {ν : Measure Ω₂}
    [Finite κ₁] [Finite κ₂] {f : Ω₁ → κ₁ → ℝ} {g : Ω₂ → κ₂ → ℝ}
    (hf : HasGaussianLaw f μ) (hg : HasGaussianLaw g ν) :
    HasGaussianLaw (fun z : Ω₁ × Ω₂ => fun s : κ₁ ⊕ κ₂ =>
      Sum.elim (fun a => f z.1 a) (fun b => g z.2 b) s) (μ.prod ν) := by
  let _ := Fintype.ofFinite κ₁
  let _ := Fintype.ofFinite κ₂
  have hpair := HasGaussianLaw.prodMk_prod hf hg
  let L : ((κ₁ → ℝ) × (κ₂ → ℝ)) →L[ℝ] (κ₁ ⊕ κ₂ → ℝ) := ContinuousLinearMap.pi
    (Sum.elim
      (fun a => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ₁ => ℝ) a).comp
        (ContinuousLinearMap.fst ℝ (κ₁ → ℝ) (κ₂ → ℝ)))
      (fun b => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ₂ => ℝ) b).comp
        (ContinuousLinearMap.snd ℝ (κ₁ → ℝ) (κ₂ → ℝ))))
  convert hpair.map_fun L using 1
  ext z (a | b) <;> simp [L]

/-- **Adding an independent pair to a jointly Gaussian pair of fields.**  If `(X, Y)` is jointly
Gaussian under `P` and `(U, V)` under `P₂`, then `(X + U, Y + V)`, with the two pairs on the two
factors of `P ⊗ P₂`, is jointly Gaussian. -/
theorem HasGaussianLaw.sumElim_add_prod {κ Ω Ω₂ : Type*} [Finite κ] {mΩ : MeasurableSpace Ω}
    {mΩ₂ : MeasurableSpace Ω₂} {P : Measure Ω} {P₂ : Measure Ω₂} {X Y : κ → Ω → ℝ}
    {U V : κ → Ω₂ → ℝ} (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hUV : HasGaussianLaw (fun ω s => Sum.elim U V s ω) P₂) :
    HasGaussianLaw (fun ω s => Sum.elim (fun l (ω : Ω × Ω₂) => X l ω.1 + U l ω.2)
      (fun l ω => Y l ω.1 + V l ω.2) s ω) (P.prod P₂) := by
  have := Fintype.ofFinite κ
  have h := hXY.sumElim_prod_of_independent hUV
  let L : ((κ ⊕ κ) ⊕ (κ ⊕ κ) → ℝ) →L[ℝ] (κ ⊕ κ → ℝ) := ContinuousLinearMap.pi fun s =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (κ ⊕ κ) ⊕ (κ ⊕ κ) => ℝ) (Sum.inl s) +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (κ ⊕ κ) ⊕ (κ ⊕ κ) => ℝ) (Sum.inr s)
  refine (h.map_fun L).congr (ae_of_all _ fun ω => funext fun s => ?_)
  rcases s with l | l <;> simp [L]

/-- **Centering a Gaussian measure**: `ρ.map (· - ρ[id])` has mean zero. -/
theorem IsGaussian.integral_id_map_sub_integral_id {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E] (ρ : Measure E) [IsGaussian ρ] :
    (ρ.map (· - ρ[id]))[id] = 0 := by
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [id_eq]
  rw [integral_sub (f := fun x => x) (IsGaussian.integrable_id (μ := ρ)) (integrable_const _)]
  simp

/-- **Rotating two independent copies of a centered Gaussian measure.**  For a Gaussian measure
`ρ` on a separable Banach space with mean `m = ρ[id]` and centered version `ρ₀ = ρ.map (· - m)`,
`(ξ, ξ') ↦ m + cos s • ξ + sin s • ξ'` maps `ρ₀ ⊗ ρ₀` to `ρ` for every `s`. -/
theorem IsGaussian.map_add_cos_smul_add_sin_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E] (ρ : Measure E) [IsGaussian ρ] (s : ℝ) :
    ((ρ.map (· - ρ[id])).prod (ρ.map (· - ρ[id]))).map
      (fun p => ρ[id] + Real.cos s • p.1 + Real.sin s • p.2) = ρ := by
  have hc := IsGaussian.integral_id_map_sub_integral_id ρ
  have hrot : ((ρ.map (· - ρ[id])).prod (ρ.map (· - ρ[id]))).map
      (fun p : E × E => Real.cos s • p.1 + Real.sin s • p.2) = ρ.map (· - ρ[id]) := by
    rw [show (fun p : E × E => Real.cos s • p.1 + Real.sin s • p.2) =
        Prod.fst ∘ ContinuousLinearMap.rotation s from rfl,
      ← Measure.map_map measurable_fst (ContinuousLinearMap.rotation s).continuous.measurable,
      IsGaussian.map_rotation_eq_self hc, Measure.map_fst_prod, measure_univ, one_smul]
  rw [show (fun p : E × E => ρ[id] + Real.cos s • p.1 + Real.sin s • p.2) =
      (ρ[id] + ·) ∘ fun p : E × E => Real.cos s • p.1 + Real.sin s • p.2 from
      funext fun p => add_assoc _ _ _,
    ← Measure.map_map (by fun_prop) (by fun_prop), hrot, Measure.map_map (by fun_prop)
      (by fun_prop)]
  simp [Function.comp_def]

/-- **Two independent copies of a centered Gaussian vector** form centered, uncorrelated
interpolation data with equal covariances: for a jointly Gaussian centered family `g` under `P`,
the fields `g l ω.1` and `g l ω.2` under `P ⊗ P`. -/
theorem HasGaussianLaw.trig_data_prod_self {κ Ω : Type*} [Finite κ] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g : κ → Ω → ℝ} (hg : HasGaussianLaw (fun ω l => g l ω) P)
    (hc : ∀ l, ∫ ω, g l ω ∂P = 0) :
    HasGaussianLaw (fun ω s => Sum.elim (fun l (ω : Ω × Ω) => g l ω.1) (fun l ω => g l ω.2) s ω)
      (P.prod P) ∧
    (∀ l, ∫ ω, g l ω.1 ∂(P.prod P) = 0) ∧ (∀ l, ∫ ω, g l ω.2 ∂(P.prod P) = 0) ∧
    (∀ l k, ∫ ω, g l ω.1 * g k ω.2 ∂(P.prod P) = 0) ∧
    ∀ l k, ∫ ω, g l ω.1 * g k ω.1 ∂(P.prod P) = ∫ ω, g l ω.2 * g k ω.2 ∂(P.prod P) := by
  have := hg.isProbabilityMeasure
  refine ⟨(hg.sumElim_prod_of_independent hg).congr (ae_of_all _ fun ω => funext fun s => by
    rcases s with l | l <;> rfl), fun l => ?_, fun l => ?_, fun l k => ?_, fun l k => ?_⟩
  · rw [integral_fun_fst (g l), hc l, smul_zero]
  · rw [integral_fun_snd (g l), hc l, smul_zero]
  · rw [integral_prod_mul (g l) (g k), hc l, zero_mul]
  · rw [integral_fun_fst (fun ω => g l ω * g k ω), integral_fun_snd (fun ω => g l ω * g k ω)]

/-- **Adding an independent exchangeable pair to trigonometric interpolation data.**  Let `(X, Y)`
be jointly Gaussian, centered and uncorrelated under `P`, and `(U, V)` jointly Gaussian, centered
and uncorrelated under `P₂`, with `𝔼 U l U k = 𝔼 V l V k`.  Then `(X + U, Y + V)` on `P ⊗ P₂` is
again jointly Gaussian, centered and uncorrelated, and the difference of the covariances of the
two fields is unchanged. -/
theorem HasGaussianLaw.trig_data_add_prod {κ Ω Ω₂ : Type*} [Finite κ] {mΩ : MeasurableSpace Ω}
    {mΩ₂ : MeasurableSpace Ω₂} {P : Measure Ω} {P₂ : Measure Ω₂} {X Y : κ → Ω → ℝ}
    {U V : κ → Ω₂ → ℝ} (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P)
    (hX : ∀ l, ∫ ω, X l ω ∂P = 0) (hY : ∀ l, ∫ ω, Y l ω ∂P = 0)
    (h0 : ∀ l k, ∫ ω, X l ω * Y k ω ∂P = 0)
    (hUV : HasGaussianLaw (fun ω s => Sum.elim U V s ω) P₂)
    (hU : ∀ l, ∫ ω, U l ω ∂P₂ = 0) (hV : ∀ l, ∫ ω, V l ω ∂P₂ = 0)
    (hUV0 : ∀ l k, ∫ ω, U l ω * V k ω ∂P₂ = 0)
    (hUU : ∀ l k, ∫ ω, U l ω * U k ω ∂P₂ = ∫ ω, V l ω * V k ω ∂P₂) :
    HasGaussianLaw (fun ω s => Sum.elim (fun l (ω : Ω × Ω₂) => X l ω.1 + U l ω.2)
      (fun l ω => Y l ω.1 + V l ω.2) s ω) (P.prod P₂) ∧
    (∀ l, ∫ ω, (X l ω.1 + U l ω.2) ∂(P.prod P₂) = 0) ∧
    (∀ l, ∫ ω, (Y l ω.1 + V l ω.2) ∂(P.prod P₂) = 0) ∧
    (∀ l k, ∫ ω, (X l ω.1 + U l ω.2) * (Y k ω.1 + V k ω.2) ∂(P.prod P₂) = 0) ∧
    ∀ l k, (∫ ω, (Y l ω.1 + V l ω.2) * (Y k ω.1 + V k ω.2) ∂(P.prod P₂)) -
      ∫ ω, (X l ω.1 + U l ω.2) * (X k ω.1 + U k ω.2) ∂(P.prod P₂) =
      (∫ ω, Y l ω * Y k ω ∂P) - ∫ ω, X l ω * X k ω ∂P := by
  have := hXY.isProbabilityMeasure
  have := hUV.isProbabilityMeasure
  have hXi : ∀ l, MemLp (X l) 2 P := fun l => (hXY.eval (Sum.inl l)).memLp_two
  have hYi : ∀ l, MemLp (Y l) 2 P := fun l => (hXY.eval (Sum.inr l)).memLp_two
  have hUi : ∀ l, MemLp (U l) 2 P₂ := fun l => (hUV.eval (Sum.inl l)).memLp_two
  have hVi : ∀ l, MemLp (V l) 2 P₂ := fun l => (hUV.eval (Sum.inr l)).memLp_two
  refine ⟨hXY.sumElim_add_prod hUV, fun l => ?_, fun l => ?_, fun l k => ?_, fun l k => ?_⟩
  · rw [integral_add_prod ((hXi l).integrable one_le_two) ((hUi l).integrable one_le_two), hX l,
      hU l, add_zero]
  · rw [integral_add_prod ((hYi l).integrable one_le_two) ((hVi l).integrable one_le_two), hY l,
      hV l, add_zero]
  · rw [integral_add_mul_add_prod (hXi l) (hYi k) (hUi l) (hVi k) (hU l) (hV k), h0 l k,
      hUV0 l k, add_zero]
  · rw [integral_add_mul_add_prod (hYi l) (hYi k) (hVi l) (hVi k) (hV l) (hV k),
      integral_add_mul_add_prod (hXi l) (hXi k) (hUi l) (hUi k) (hU l) (hU k), hUU l k]
    ring

/-- **Sums of coordinates of two independent Gaussian vectors are jointly Gaussian.** The vectors
are functions on the two factors of a product space, and the two maps of indices are arbitrary. -/
theorem HasGaussianLaw.add_prod {Ω₁ Ω₂ κ₁ κ₂ κ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {μ : Measure Ω₁} {ν : Measure Ω₂} [Finite κ₁] [Finite κ₂] [Finite κ]
    {f : Ω₁ → κ₁ → ℝ} {g : Ω₂ → κ₂ → ℝ} (hf : HasGaussianLaw f μ) (hg : HasGaussianLaw g ν)
    (u : κ → κ₁) (v : κ → κ₂) :
    HasGaussianLaw (fun (z : Ω₁ × Ω₂) k => f z.1 (u k) + g z.2 (v k)) (μ.prod ν) := by
  let _ := Fintype.ofFinite κ₁
  let _ := Fintype.ofFinite κ₂
  let _ := Fintype.ofFinite κ
  let L : ((κ₁ → ℝ) × (κ₂ → ℝ)) →L[ℝ] (κ → ℝ) := ContinuousLinearMap.pi fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ₁ => ℝ) (u k)).comp (.fst ℝ _ _) +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ₂ => ℝ) (v k)).comp (.snd ℝ _ _)
  exact (hf.prodMk_prod hg).map_fun L

/-- **The sum of two independent centered Gaussian fields** is a centered Gaussian field, and its
covariance is the sum of the covariances. The fields are functions on the two factors of a product
space, and the two maps of indices are arbitrary. -/
theorem HasGaussianLaw.add_prod_of_centered {Ω₁ Ω₂ κ₁ κ₂ κ : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {μ : Measure Ω₁} {ν : Measure Ω₂} [Finite κ₁] [Finite κ₂] [Finite κ]
    {X : κ₁ → Ω₁ → ℝ} {Y : κ₂ → Ω₂ → ℝ} (hX : HasGaussianLaw (fun ω a => X a ω) μ)
    (hY : HasGaussianLaw (fun ω b => Y b ω) ν) (hX0 : ∀ a, ∫ ω, X a ω ∂μ = 0)
    (hY0 : ∀ b, ∫ ω, Y b ω ∂ν = 0) (u : κ → κ₁) (v : κ → κ₂) :
    HasGaussianLaw (fun (z : Ω₁ × Ω₂) k => X (u k) z.1 + Y (v k) z.2) (μ.prod ν) ∧
    (∀ k, ∫ z : Ω₁ × Ω₂, (X (u k) z.1 + Y (v k) z.2) ∂(μ.prod ν) = 0) ∧
    ∀ k k', ∫ z : Ω₁ × Ω₂, (X (u k) z.1 + Y (v k) z.2) * (X (u k') z.1 + Y (v k') z.2)
        ∂(μ.prod ν) =
      ∫ ω, X (u k) ω * X (u k') ω ∂μ + ∫ ω, Y (v k) ω * Y (v k') ω ∂ν := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have h1 : ∀ a, MemLp (X a) 2 μ := fun a => (hX.eval a).memLp_two
  have h2 : ∀ b, MemLp (Y b) 2 ν := fun b => (hY.eval b).memLp_two
  refine ⟨hX.add_prod hY u v, fun k => ?_, fun k k' =>
    integral_add_mul_add_prod (h1 _) (h1 _) (h2 _) (h2 _) (hY0 _) (hY0 _)⟩
  rw [integral_add_prod ((h1 _).integrable one_le_two) ((h2 _).integrable one_le_two), hX0, hY0,
    add_zero]

/-- **Sums of the values of two independent Gaussian processes form a Gaussian process.**  The
processes are functions on the two factors of a product space, and the two maps of indices are
arbitrary. -/
theorem IsGaussianProcess.add_prod {Ω₁ Ω₂ S₁ S₂ S : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {μ : Measure Ω₁} {ν : Measure Ω₂} {X : S₁ → Ω₁ → ℝ} {Y : S₂ → Ω₂ → ℝ}
    (hX : IsGaussianProcess X μ) (hY : IsGaussianProcess Y ν) (u : S → S₁) (v : S → S₂) :
    IsGaussianProcess (fun s (z : Ω₁ × Ω₂) => X (u s) z.1 + Y (v s) z.2) (μ.prod ν) :=
  ⟨fun I => ((hX.comp_right u).hasGaussianLaw I).add_prod ((hY.comp_right v).hasGaussianLaw I)
    id id⟩

/-- Deterministic coordinate scaling preserves the joint Gaussian law. -/
theorem HasGaussianLaw.mul {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Finite κ] {X : κ → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω k => X k ω) P) (c : κ → ℝ) :
    HasGaussianLaw (fun ω k => c k * X k ω) P :=
  hX.reindex_mul id c

/-- Linear combinations of the coordinates of a jointly Gaussian pair `(X, Y)` are again jointly
Gaussian: `(p X + q Y, r X + s Y)` is a Gaussian field on `α ⊕ α`. -/
theorem hasGaussianLaw_sumElim_lincomb {α Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : α → Ω → ℝ} [Finite α]
    (hXY : HasGaussianLaw (fun ω s => Sum.elim X Y s ω) P) (p q r s : ℝ) :
    HasGaussianLaw (fun ω c => Sum.elim (fun a ω => p * X a ω + q * Y a ω)
      (fun a ω => r * X a ω + s * Y a ω) c ω) P := by
  have := Fintype.ofFinite α
  let L : (α ⊕ α → ℝ) →L[ℝ] (α ⊕ α → ℝ) := ContinuousLinearMap.pi
    (Sum.elim (fun a => p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ⊕ α => ℝ)
        (Sum.inl a) + q • ContinuousLinearMap.proj (Sum.inr a))
      (fun a => r • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ⊕ α => ℝ) (Sum.inl a) +
        s • ContinuousLinearMap.proj (Sum.inr a)))
  convert hXY.map_fun L using 1
  ext ω (a | a) <;> simp [L]

/-- A linear combination `cos s · X + sin s · Y` of two jointly Gaussian blocks has Gaussian law. -/
theorem HasGaussianLaw.cos_sin_combination {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Finite κ] {X Y : κ → Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω s => Sum.elim (fun k (ω : Ω) => X k ω) (fun k ω => Y k ω) s ω) P)
    (s : ℝ) :
    HasGaussianLaw (fun ω k => Real.cos s * X k ω + Real.sin s * Y k ω) P := by
  let _ := Fintype.ofFinite κ
  let L : (κ ⊕ κ → ℝ) →L[ℝ] (κ → ℝ) := ContinuousLinearMap.pi fun k =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ⊕ κ => ℝ) (Sum.inl k)).smulRight
      (Real.cos s)) +
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ⊕ κ => ℝ) (Sum.inr k)).smulRight
      (Real.sin s))
  convert hXY.map_fun L using 1
  ext ω k
  simp [L, mul_comm]

/-- The coordinate evaluation of `multivariateGaussian 0 S` under `ofLp` has Gaussian law. -/
theorem hasGaussianLaw_ofLp_multivariateGaussian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) :
    HasGaussianLaw (fun z : EuclideanSpace ℝ κ => z.ofLp) (multivariateGaussian 0 S) :=
  (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian 0 S)).map_fun
    (ContinuousLinearEquiv.toContinuousLinearMap (PiLp.continuousLinearEquiv 2 ℝ fun _ : κ => ℝ))

/-- Coordinates of `multivariateGaussian 0 S` are centered. -/
theorem integral_eval_multivariateGaussian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Matrix κ κ ℝ) (x : κ) :
    ∫ z : EuclideanSpace ℝ κ, z x ∂(multivariateGaussian 0 S) = 0 := by
  simp [integral_id_multivariateGaussian']

/-- Second moments of the coordinates of `multivariateGaussian 0 S`. -/
theorem integral_mul_eval_multivariateGaussian {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (x y : κ) :
    ∫ z : EuclideanSpace ℝ κ, z x * z y ∂(multivariateGaussian 0 S) = S x y := by
  have h1 := hasGaussianLaw_ofLp_multivariateGaussian S
  have hx : MemLp (fun z : EuclideanSpace ℝ κ => z x) 2 (multivariateGaussian 0 S) :=
    (h1.eval x).memLp_two
  have hy : MemLp (fun z : EuclideanSpace ℝ κ => z y) 2 (multivariateGaussian 0 S) :=
    (h1.eval y).memLp_two
  have := covariance_eval_multivariateGaussian (μ := 0) hS x y
  rw [covariance_eq_sub hx hy, integral_eval_multivariateGaussian,
    integral_eval_multivariateGaussian] at this
  simpa using this

/-- **The values of a centered Gaussian field at given points.** The image of a centered Gaussian
law under `z ↦ z ∘ f` is the centered Gaussian law with the covariance `S (f i) (f j)`. -/
theorem map_comp_multivariateGaussian {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (f : κ' → κ) :
    (multivariateGaussian 0 S).map (fun z => WithLp.toLp 2 fun i => z (f i)) =
      multivariateGaussian 0 (S.submatrix f f) := by
  have h := map_toLp_eq_multivariateGaussian (P := multivariateGaussian 0 S)
    (X := fun i (z : EuclideanSpace ℝ κ) => z (f i))
    ((hasGaussianLaw_ofLp_multivariateGaussian S).map_fun (ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) (f i)))
    fun i => integral_eval_multivariateGaussian S (f i)
  rw [h]
  congr 1
  ext i j
  exact covariance_eval_multivariateGaussian hS _ _

section SiteFields

/-! ### Independent Gaussian site fields added to a Gaussian family -/

variable {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ}

/-- Independent Gaussian coordinates form a Gaussian vector. -/
theorem hasGaussianLaw_pi_id [∀ i, IsGaussian (μ i)] :
    HasGaussianLaw (fun η : ι → ℝ => η) (Measure.pi μ) :=
  iIndepFun.hasGaussianLaw (P := Measure.pi μ) (X := fun i (η : ι → ℝ) => η i)
    (fun i => (measurePreserving_eval μ i).hasLaw.hasGaussianLaw)
    (iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id)

/-- The variance of a linear form of independent coordinates. -/
theorem variance_dotProduct_pi [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, MemLp id 2 (μ i)) (x : ι → ℝ) :
    Var[fun η : ι → ℝ => x ⬝ᵥ η; Measure.pi μ] = ∑ i, x i ^ 2 * Var[id; μ i] := by
  have e : (fun η : ι → ℝ => x ⬝ᵥ η) = ∑ i, fun η : ι → ℝ => x i * η i := by
    ext η
    simp [dotProduct]
  rw [e, variance_sum_pi (X := fun i t => x i * t) fun i => (hμ i).const_mul (x i)]
  exact Finset.sum_congr rfl fun i _ => variance_const_mul (x i) id (μ i)

/-- **A Gaussian family plus independent Gaussian site fields.**  If `g` is a Gaussian family on
`(Ω, P)` and the site fields `η` have independent Gaussian coordinates, independent of `g`,
then `a ↦ g a + x a ⬝ᵥ η` is again a Gaussian family. -/
theorem HasGaussianLaw.add_dotProduct_pi [∀ i, IsGaussian (μ i)] {α : Type*} [Finite α]
    {g : α → Ω → ℝ} (hg : HasGaussianLaw (fun ω a => g a ω) P) (x : α → ι → ℝ) :
    HasGaussianLaw (fun p : (ι → ℝ) × Ω => fun a => g a p.2 + x a ⬝ᵥ p.1)
      ((Measure.pi μ).prod P) := by
  have := Fintype.ofFinite α
  have h := (hasGaussianLaw_pi_id (μ := μ)).sumElim_prod_of_independent (κ₁ := ι) (κ₂ := α) hg
  let L : (ι ⊕ α → ℝ) →L[ℝ] (α → ℝ) := ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (Sum.inr a) + ∑ i, x a i • ContinuousLinearMap.proj (Sum.inl i)
  refine (h.map_fun L).congr (ae_of_all _ fun p => funext fun a => ?_)
  simp [L, dotProduct]

/-- **Variance of a field plus independent site fields.**
`Var (g + x ⬝ᵥ η) = Var g + ∑ᵢ xᵢ² Var ηᵢ` when `η` has independent coordinates, independent
of `g`. -/
theorem variance_add_dotProduct_pi [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (μ i)]
    {g : Ω → ℝ} (hg : MemLp g 2 P) (hμ : ∀ i, MemLp id 2 (μ i)) (x : ι → ℝ) :
    Var[fun p : (ι → ℝ) × Ω => g p.2 + x ⬝ᵥ p.1; (Measure.pi μ).prod P] =
      Var[g; P] + ∑ i, x i ^ 2 * Var[id; μ i] := by
  have hx : MemLp (fun η : ι → ℝ => x ⬝ᵥ η) 2 (Measure.pi μ) := by
    simp only [dotProduct]
    exact memLp_finsetSum _ fun i _ =>
      ((hμ i).comp_measurePreserving (measurePreserving_eval μ i)).const_mul (x i)
  simp_rw [add_comm (g _)]
  rw [variance_add_prod hx hg, variance_dotProduct_pi hμ, add_comm]

end SiteFields

/-- **The sum of several values of a centered Gaussian field.** Let `X` be a centered Gaussian field
on a finite set and let `u k r` be points of this set, `r ∈ R`. Then `k ↦ ∑ r, X (u k r)` is a
centered Gaussian field, and its covariance is the double sum of the covariances of `X`. The energy
of several replicas in the same disorder has this form. -/
theorem HasGaussianLaw.sum_comp_of_centered {Ω α κ R : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Finite α] [Finite κ] [Fintype R] {X : α → Ω → ℝ} (hX : HasGaussianLaw (fun ω a => X a ω) P)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P = 0) (u : κ → R → α) :
    HasGaussianLaw (fun ω k => ∑ r, X (u k r) ω) P ∧ (∀ k, ∫ ω, ∑ r, X (u k r) ω ∂P = 0) ∧
      ∀ k k', ∫ ω, (∑ r, X (u k r) ω) * ∑ r, X (u k' r) ω ∂P =
        ∑ r, ∑ s, ∫ ω, X (u k r) ω * X (u k' s) ω ∂P := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite κ
  refine ⟨?_, fun k => ?_, fun k k' => ?_⟩
  · simpa using hX.map_fun (ContinuousLinearMap.pi fun k => ∑ r : R,
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) (u k r))
  · rw [integral_finsetSum _ fun r _ => (hX.eval (u k r)).integrable]
    exact Finset.sum_eq_zero fun r _ => hX0 _
  · have hi (a b : α) : Integrable (fun ω => X a ω * X b ω) P :=
      (hX.eval a).memLp_two.integrable_mul (hX.eval b).memLp_two
    simp only [Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ => hi _ _]
    exact Finset.sum_congr rfl fun r _ => integral_finsetSum _ fun s _ => hi _ _

end ProbabilityTheory
