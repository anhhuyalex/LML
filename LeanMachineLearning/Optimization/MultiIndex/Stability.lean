/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Matrix.TwoPositiveNorm
public import LeanMachineLearning.ForMathlib.Dynamics.FixedPointStability
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LinearEstimator
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LowSNR
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ScaledStdGaussianShift
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Stability of the uninformed fixed point of multi-index state evolution

A multi-index model observes a label `y` through `z = W x`, a standard Gaussian vector indexed by
`ι`. Its law is described here by the law `lam` of the label and the conditional law `ν y` of `z`
given `y`, so that no assumption is made on the output channel. The fixed point `M = 0` of state
evolution is *uninformed* when the posterior mean of `z` given `y` vanishes.

At overlap `M`, with `V = 1 - M`, the Bayes-optimal denoiser observes `o = A z + ξ`, where
`A² = M V⁻¹` and `ξ` is standard Gaussian, and state evolution is
`F(M) = (1 + X)⁻¹ X`, `X = α V⁻¹ (𝔼 m mᵀ - M) V⁻¹`, where `m = 𝔼 [z | y, o]`.

## Main results

* `MultiIndex.stateEvolution_zero_mulVec_eq_zero_iff`: the trivial subspace (Theorem 4.2.1).
* `MultiIndex.hasFDerivWithinAt_stateEvolution`: the derivative of `F` at zero is
  `M ↦ α 𝔼 [G M G]`, where `G y = Cov (z | y) - 1`.
* `MultiIndex.mapsTo_stateEvolution`: `F` preserves the overlaps `0 ≤ M < 1`.
* `MultiIndex.stability_stateEvolution`: with `‖T‖` the norm of `T M = 𝔼 [G M G]`, the fixed point
  `0` is stable if `α ‖T‖ < 1` and unstable if `α ‖T‖ > 1`, so that `α_c = 1 / ‖T‖`.

## References

* B. Loureiro, *Statistical physics of two-layer neural networks* (HDR), equation (4.17) and
  Lemma 4.2.2, after E. Troiani et al., *Fundamental computational limits of weak learnability in
  high-dimensional multi-index models* (2025), Lemmas 4.1 and D.2. The source assumes that the
  output function is twice continuously differentiable with bounded derivatives. No smoothness is
  assumed here.
-/

public section

open MeasureTheory Filter Real ProbabilityTheory
open scoped Topology RealInnerProductSpace Matrix.Norms.Frobenius MatrixOrder Asymptotics

namespace MultiIndex

variable {ι Y : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Y]

/-- The likelihood ratio of the observation `o` for the signal `z`. -/
local notation "ℒ[" A ", " o ", " z "]" => Real.exp (⟪o, A z⟫ - ‖A z‖ ^ 2 / 2)

/-- The density of the observation `o` given the label. -/
local notation "𝒟[" μ ", " A ", " o "]" => ∫ z, ℒ[A, o, z] ∂μ

/-- The unnormalised posterior mean of the coordinate `i`. -/
local notation "𝒩[" μ ", " A ", " o ", " i "]" => ∫ z, ℒ[A, o, z] * z i ∂μ

/-- The second moment `𝔼 m mᵀ` of the posterior mean. -/
local notation "𝒬[" lam ", " ν ", " A "]" => Matrix.of fun i j =>
  ∫ y, ∫ o, 𝒩[ν y, A, o, i] * 𝒩[ν y, A, o, j] / 𝒟[ν y, A, o] ∂(stdGaussian _) ∂lam

/-- The conditional second moment of the preactivations. -/
local notation "𝒞[" μ "]" => Matrix.of fun i j => ∫ z, z i * z j ∂μ

/-- The signal strength `A` at the overlap `M`. -/
local notation "𝒜[" M "]" => Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (M * (1 - M)⁻¹))

/-- The argument `X` of the state evolution map. -/
local notation "𝒳[" lam ", " ν ", " α ", " M "]" =>
  α • ((1 - M)⁻¹ * (𝒬[lam, ν, 𝒜[M]] - M) * (1 - M)⁻¹)

/-- The state evolution map. -/
local notation "ℱ[" lam ", " ν ", " α ", " M "]" =>
  (1 + 𝒳[lam, ν, α, M])⁻¹ * 𝒳[lam, ν, α, M]

omit [DecidableEq ι] in
/-- Powers of the norm are integrable. -/
private lemma integrable_norm_pow (n : ℕ) :
    Integrable (fun z : (EuclideanSpace ℝ ι) => ‖z‖ ^ n) (stdGaussian (EuclideanSpace ℝ ι)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h := (IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ ι)) n
    (by simp)).integrable_norm_pow hn
  simpa using h

/-- The overlaps `0 ≤ M < 1`. -/
local notation "𝒮" =>
  Set.ofPred fun M : Matrix _ _ ℝ => And (Matrix.PosSemidef M) (Matrix.PosDef (1 - M))

section Model

variable (lam : Measure Y) [IsProbabilityMeasure lam] (ν : Kernel Y (EuclideanSpace ℝ ι))
  [IsMarkovKernel ν]
  (hjoint : (lam ⊗ₘ ν).snd = stdGaussian (EuclideanSpace ℝ ι))

include hjoint

omit [DecidableEq ι] in
/-- Integrals over the preactivations may be computed by first conditioning on the label. -/
private lemma integral_condition {g : EuclideanSpace ℝ ι → ℝ} (hgm : Measurable g)
    (hg : Integrable g (stdGaussian (EuclideanSpace ℝ ι))) :
    (∀ᵐ y ∂lam, Integrable g (ν y)) ∧ Integrable (fun y => ∫ z, g z ∂ν y) lam ∧
      ∫ y, ∫ z, g z ∂ν y ∂lam = ∫ z, g z ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  have hc : ν ∘ₘ lam = stdGaussian (EuclideanSpace ℝ ι) := by rw [← Measure.snd_compProd, hjoint]
  rw [← hc] at hg
  have h1 := Measure.ae_integrable_of_integrable_comp hg
  refine ⟨h1, (Measure.integrable_integral_norm_of_integrable_comp hg).mono'
    (StronglyMeasurable.integral_kernel hgm.stronglyMeasurable).aestronglyMeasurable
    (ae_of_all _ fun y => norm_integral_le_integral_norm _), ?_⟩
  rw [← Measure.integral_compProd ((Measure.integrable_compProd_snd_iff hg.1).2 hg), ← hc,
    ← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable]
  rw [← Measure.snd, Measure.snd_compProd]
  exact hg.1

omit [DecidableEq ι] in
/-- A square-exponential moment of the preactivations, label by label. -/
private lemma exists_exp_moment :
    ∃ c : ℝ, 0 < c ∧ (∀ᵐ y ∂lam, Integrable (fun z => exp (c * ‖z‖ ^ 2)) (ν y)) ∧
      Integrable (fun y => ∫ z, exp (c * ‖z‖ ^ 2) ∂ν y) lam := by
  obtain ⟨c, hc, h⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian (EuclideanSpace ℝ ι))
  have h' := integral_condition lam ν hjoint (by fun_prop) h
  exact ⟨c, hc, h'.1, h'.2.1⟩

omit [DecidableEq ι] in
/-- The entries of the conditional second moment are square integrable over the label. -/
private lemma memLp_secondMoment (i j : ι) :
    MemLp (fun y => 𝒞[ν y] i j) 2 lam := by
  have h4 := integral_condition lam ν hjoint (by fun_prop) (integrable_norm_pow 4)
  have h2 := integral_condition lam ν hjoint (by fun_prop) (integrable_norm_pow 2)
  have hm : AEStronglyMeasurable (fun y => ∫ z, z i * z j ∂ν y) lam :=
    (StronglyMeasurable.integral_kernel (by fun_prop : Measurable _).stronglyMeasurable
      ).aestronglyMeasurable
  simp only [Matrix.of_apply]
  refine (memLp_two_iff_integrable_sq hm).2 (h4.2.1.mono' (hm.pow 2) ?_)
  filter_upwards [h4.1, h2.1] with y hy4 hy2
  have hle : |∫ z, z i * z j ∂ν y| ≤ ∫ z, ‖z‖ ^ 2 ∂ν y := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hy2 (ae_of_all _ fun z => ?_)
    rw [norm_mul, sq]
    exact mul_le_mul (PiLp.norm_apply_le z i) (PiLp.norm_apply_le z j) (norm_nonneg _)
      (norm_nonneg _)
  have hjensen : (∫ z, ‖z‖ ^ 2 ∂ν y) ^ 2 ≤ ∫ z, ‖z‖ ^ 4 ∂ν y := by
    have h := (convexOn_pow 2).map_integral_le (μ := ν y) (f := fun z => ‖z‖ ^ 2)
      (continuous_pow 2).continuousOn isClosed_Ici
      (ae_of_all _ fun z => Set.mem_Ici.2 (sq_nonneg _)) hy2
      (by simpa only [Function.comp_def, ← pow_mul] using hy4)
    simpa only [← pow_mul] using h
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans hjensen

/-- The conditional second moments average to the identity. -/
private lemma integral_secondMoment (i j : ι) :
    ∫ y, 𝒞[ν y] i j ∂lam = (1 : Matrix ι ι ℝ) i j := by
  have hint : Integrable (fun z : EuclideanSpace ℝ ι => z i * z j)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    refine (integrable_norm_pow 2).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
    rw [norm_mul, sq]
    exact mul_le_mul (PiLp.norm_apply_le z i) (PiLp.norm_apply_le z j) (norm_nonneg _)
      (norm_nonneg _)
  simp only [Matrix.of_apply]
  rw [(integral_condition lam ν hjoint (by fun_prop) hint).2.2]
  have h := integral_inner_mul_inner_stdGaussian (EuclideanSpace.single i (1 : ℝ))
    (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul] at h
  rw [h, PiLp.single_apply, Matrix.one_apply]

omit [DecidableEq ι] in
/-- The expansion of `𝔼 m mᵀ` at low signal strength, entry by entry. -/
private lemma isLittleO_posteriorMoment (h0 : ∀ᵐ y ∂lam, ∫ z, z ∂ν y = 0) (i j : ι) :
    (fun A : (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) => 𝒬[lam, ν, A] i j
      - ∫ y, ⟪A (∫ z, z i • z ∂ν y), A (∫ z, z j • z ∂ν y)⟫ ∂lam)
      =o[𝓝 0] fun A => ‖A‖ ^ 2 := by
  classical
  obtain ⟨c, hc, hint, hX⟩ := exists_exp_moment lam ν hjoint
  have h := tendsto_integral_posteriorMean_outer_lowSNR (F := (EuclideanSpace ℝ ι)) lam ν hc h0
    hint hX
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul] at h
  simp only [Matrix.of_apply]
  have hzero : (∫ y, ∫ o, 𝒩[ν y, (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι), o, i]
      * 𝒩[ν y, (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι), o, j]
      / 𝒟[ν y, (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι), o]
      ∂(stdGaussian (EuclideanSpace ℝ ι)) ∂lam) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0, hint] with y hy hiy
    have hz : Integrable (fun z : (EuclideanSpace ℝ ι) => z) (ν y) :=
      (hiy.const_mul (1 + c⁻¹)).mono' (by fun_prop) (ae_of_all _ fun z => by
        have h1 := add_one_le_exp (c * ‖z‖ ^ 2)
        have h2 : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
        refine h2.trans ?_
        have h3 : ‖z‖ ^ 2 ≤ c⁻¹ * exp (c * ‖z‖ ^ 2) := by
          rw [le_inv_mul_iff₀ hc]; linarith
        nlinarith [one_le_exp (by positivity : 0 ≤ c * ‖z‖ ^ 2)])
    have hi : ∫ z, z i ∂ν y = 0 := by
      have h4 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hz
      simpa [hy] using h4
    simp [hi]
  refine Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun A hA => ?_) |>.2 ?_
  · have hA0 : A = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hA)
    subst hA0
    rw [hzero]
    simp
  · rw [← nhdsNE_sup_pure (0 : (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι)), tendsto_sup]
    refine ⟨h, ?_⟩
    rw [tendsto_pure_left]
    intro s hs
    simpa using mem_of_mem_nhds hs

/-- The covariance fluctuation `G` is square integrable over the label. -/
private lemma memLp_fluctuation (i j : ι) :
    MemLp (fun y => (𝒞[ν y] - 1) i j) 2 lam := by
  simp only [Matrix.sub_apply]
  exact (memLp_secondMoment lam ν hjoint i j).sub (memLp_const _)

/-- The entries of `G M G` are integrable over the label. -/
private lemma integrable_fluctuation_conj (M : Matrix ι ι ℝ) (i j : ι) :
    Integrable (fun y => ((𝒞[ν y] - 1) * M * (𝒞[ν y] - 1)) i j) lam := by
  have hG := memLp_fluctuation lam ν hjoint
  simp only [Matrix.mul_apply (M := _ * M), Matrix.mul_apply (N := M), Finset.sum_mul]
  refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
  exact (((hG i l).integrable_mul (hG k j)).mul_const (M l k)).congr
    (ae_of_all _ fun y => by simp only [Pi.mul_apply]; ring)

/-- The linear operator `M ↦ 𝔼 [G M G]`. -/
private lemma exists_stability_operator :
    ∃ T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ, ∀ M i j,
      T M i j = ∫ y, ((𝒞[ν y] - 1) * M * (𝒞[ν y] - 1)) i j ∂lam := by
  have hint := integrable_fluctuation_conj lam ν hjoint
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun := fun M => Matrix.of fun i j => ∫ y, ((𝒞[ν y] - 1) * M * (𝒞[ν y] - 1)) i j ∂lam
      map_add' := fun M N => ?_
      map_smul' := fun a M => ?_ }, fun M i j => rfl⟩
  · ext i j
    rw [Matrix.add_apply, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply,
      ← integral_add (hint M i j) (hint N i j)]
    simp only [mul_add, add_mul, Matrix.add_apply]
  · ext i j
    rw [RingHom.id_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.of_apply, smul_eq_mul,
      ← integral_const_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

/-- `𝔼 [C S C] = S + 𝔼 [G S G]`, because `𝔼 G = 0`. -/
private lemma integral_covariance_conj {T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ}
    (hT : ∀ M i j, T M i j = ∫ y, ((𝒞[ν y] - 1) * M * (𝒞[ν y] - 1)) i j ∂lam)
    (S : Matrix ι ι ℝ) (i j : ι) :
    ∫ y, (𝒞[ν y] * S * 𝒞[ν y]) i j ∂lam = S i j + T S i j := by
  set G := fun y => 𝒞[ν y] - 1 with hGdef
  have hG (i j : ι) : MemLp (fun y => G y i j) 2 lam := by
    simp only [hGdef, Matrix.sub_apply]
    exact (memLp_secondMoment lam ν hjoint i j).sub (memLp_const _)
  have hG1 (i j : ι) : Integrable (fun y => G y i j) lam := (hG i j).integrable one_le_two
  have hG0 (i j : ι) : ∫ y, G y i j ∂lam = 0 := by
    have hC := (memLp_secondMoment lam ν hjoint i j).integrable one_le_two
    simp only [hGdef, Matrix.sub_apply]
    rw [integral_sub hC (integrable_const _), integral_secondMoment lam ν hjoint,
      integral_const, probReal_univ, one_smul, sub_self]
  have hGSG : Integrable (fun y => (G y * S * G y) i j) lam := by
    simp only [Matrix.mul_apply (M := _ * S), Matrix.mul_apply (N := S), Finset.sum_mul]
    refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
    exact (((hG i l).integrable_mul (hG k j)).mul_const (S l k)).congr
      (ae_of_all _ fun y => by simp only [Pi.mul_apply]; ring)
  have hGS : Integrable (fun y => (G y * S) i j) lam := by
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun k _ => (hG1 i k).mul_const _
  have hSG : Integrable (fun y => (S * G y) i j) lam := by
    simp only [Matrix.mul_apply]
    exact integrable_finsetSum _ fun k _ => (hG1 k j).const_mul _
  have hGS0 : ∫ y, (G y * S) i j ∂lam = 0 := by
    simp only [Matrix.mul_apply]
    rw [integral_finsetSum _ fun k _ => (hG1 i k).mul_const _]
    exact Finset.sum_eq_zero fun k _ => by rw [integral_mul_const, hG0, zero_mul]
  have hSG0 : ∫ y, (S * G y) i j ∂lam = 0 := by
    simp only [Matrix.mul_apply]
    rw [integral_finsetSum _ fun k _ => (hG1 k j).const_mul _]
    exact Finset.sum_eq_zero fun k _ => by rw [integral_const_mul, hG0, mul_zero]
  have hexpand : (fun y => (𝒞[ν y] * S * 𝒞[ν y]) i j)
      = fun y => (G y * S * G y) i j + (G y * S) i j + (S * G y) i j + S i j := by
    funext y
    have h : 𝒞[ν y] = G y + 1 := by rw [hGdef]; exact (sub_add_cancel _ _).symm
    rw [h]
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.add_apply]
    ring
  have h3 : Integrable (fun y => (G y * S * G y) i j + (G y * S) i j) lam := hGSG.add hGS
  have h4 : Integrable (fun y => (G y * S * G y) i j + (G y * S) i j + (S * G y) i j) lam :=
    h3.add hSG
  rw [hexpand, integral_add h4 (integrable_const _), integral_add h3 hSG, integral_add hGSG hGS,
    hGS0, hSG0, integral_const, probReal_univ, one_smul, add_zero, add_zero, add_comm,
    hT S i j]

/-- For a symmetric `B` with `B² = S`, the leading term of `𝔼 m mᵀ` is `𝔼 [C S C]`. -/
private lemma integral_inner_toEuclideanCLM {B S : Matrix ι ι ℝ} (hB : B.transpose = B)
    (hBS : B * B = S) (i j : ι) :
    ∫ y, ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) B (∫ z, z i • z ∂ν y),
        Matrix.toEuclideanCLM (𝕜 := ℝ) B (∫ z, z j • z ∂ν y)⟫ ∂lam
      = ∫ y, (𝒞[ν y] * S * 𝒞[ν y]) i j ∂lam := by
  have h2 := integral_condition lam ν hjoint (by fun_prop) (integrable_norm_pow (ι := ι) 2)
  refine integral_congr_ae (h2.1.mono fun y hy => ?_)
  have hcol (i : ι) : WithLp.ofLp (∫ z, z i • z ∂ν y) = fun k => 𝒞[ν y] i k := by
    have hz : Integrable (fun z : EuclideanSpace ℝ ι => z i • z) (ν y) :=
      hy.mono' (by fun_prop) (ae_of_all _ fun z => by
        rw [norm_smul, sq]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le z i) (norm_nonneg _))
    funext k
    have h := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hz
    simpa using h.symm
  have hCT : (𝒞[ν y]).transpose = 𝒞[ν y] := by
    ext k l
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  simp only
  rw [PiLp.inner_apply]
  simp only [Matrix.ofLp_toEuclideanCLM, hcol, RCLike.inner_apply, conj_trivial]
  have h : (B.mulVec fun k => 𝒞[ν y] j k) ⬝ᵥ (B.mulVec fun k => 𝒞[ν y] i k)
      = (𝒞[ν y] * S * 𝒞[ν y]) i j := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB, Matrix.mulVec_mulVec, hBS,
      dotProduct_comm, Matrix.mul_assoc, Matrix.mul_apply']
    congr 1
    funext k
    rw [Matrix.mul_apply']
    exact congrArg (S k ⬝ᵥ ·) (funext fun l => congrFun (congrFun hCT l) j)
  simpa only [dotProduct] using h

end Model

/-- The inverse `(1 - M)⁻¹` has derivative `M ↦ M` at zero. -/
private lemma hasFDerivAt_inv_one_sub :
    HasFDerivAt (fun M : Matrix ι ι ℝ => (1 - M)⁻¹)
      (ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) 0 := by
  have h1 : HasFDerivAt (fun M : Matrix ι ι ℝ => 1 - M)
      (-ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) 0 := (hasFDerivAt_id 0).const_sub 1
  have h2 := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (Matrix ι ι ℝ)ˣ))
  have h3 : HasFDerivAt (fun M : Matrix ι ι ℝ => Ring.inverse (1 - M))
      (ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) 0 := by
    have h2' : HasFDerivAt Ring.inverse
        (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ)) 1 1)
        ((fun M : Matrix ι ι ℝ => 1 - M) 0) := by
      have e : (fun M : Matrix ι ι ℝ => 1 - M) 0 = ((1 : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) := by
        exact (sub_zero _).trans Units.val_one.symm
      rw [e]
      exact h2.congr_fderiv (by simp)
    have h := h2'.comp (0 : Matrix ι ι ℝ) h1
    refine h.congr_fderiv (ContinuousLinearMap.ext fun M => ?_)
    change -((1 : Matrix ι ι ℝ) * -M * 1) = M
    rw [one_mul, mul_one, neg_neg]
  exact h3.congr_of_eventuallyEq (Eventually.of_forall fun M => Matrix.nonsing_inv_eq_ringInverse _)

/-- The ratio `M (1 - M)⁻¹` has derivative `M ↦ M` at zero. -/
private lemma hasFDerivAt_ratio :
    HasFDerivAt (fun M : Matrix ι ι ℝ => M * (1 - M)⁻¹)
      (ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) 0 := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) (0 : Matrix ι ι ℝ)).mul' (hasFDerivAt_inv_one_sub (ι := ι))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun M => ?_)
  change (0 : Matrix ι ι ℝ) * M + M * (1 - 0)⁻¹ = M
  rw [zero_mul, zero_add, sub_zero, inv_one, mul_one]

/-- For an overlap `0 ≤ M < 1`, the ratio `S = M (1 - M)⁻¹` is positive semidefinite and satisfies
`(1 - M)⁻¹ (1 - M) = 1`, `S (1 - M) = M`. -/
private lemma posSemidef_ratio {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (h1 : (1 - M).PosDef) :
    (M * (1 - M)⁻¹).PosSemidef ∧ (1 - M)⁻¹ * (1 - M) = 1 ∧ (1 - M) * (1 - M)⁻¹ = 1 ∧
      M * (1 - M)⁻¹ * (1 - M) = M ∧ (1 - M) * (M * (1 - M)⁻¹) = M := by
  have hu : IsUnit (1 - M).det := (Matrix.isUnit_iff_isUnit_det _).1 h1.isUnit
  have hl : (1 - M)⁻¹ * (1 - M) = 1 := Matrix.nonsing_inv_mul _ hu
  have hr : (1 - M) * (1 - M)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hcomm : (1 - M) * M = M * (1 - M) := by rw [sub_mul, mul_sub, one_mul, mul_one]
  have hS1 : M * (1 - M)⁻¹ * (1 - M) = M := by rw [mul_assoc, hl, mul_one]
  have hS2 : (1 - M) * (M * (1 - M)⁻¹) = M := by rw [← mul_assoc, hcomm, mul_assoc, hr, mul_one]
  refine ⟨?_, hl, hr, hS1, hS2⟩
  have hsum : ((1 - M) * M * (1 - M) + M * (1 - M) * M).PosSemidef := by
    have ha := hM.mul_mul_conjTranspose_same (1 - M)
    have hb := h1.posSemidef.mul_mul_conjTranspose_same M
    rw [h1.isHermitian.eq] at ha
    rw [hM.isHermitian.eq] at hb
    exact ha.add hb
  have hinv : ((1 - M)⁻¹).conjTranspose = (1 - M)⁻¹ := h1.isHermitian.inv.eq
  have h := hsum.mul_mul_conjTranspose_same (1 - M)⁻¹
  rw [hinv] at h
  have he : (1 - M) * M * (1 - M) + M * (1 - M) * M = M * (1 - M) := by noncomm_ring
  rw [he, ← hcomm, ← mul_assoc (1 - M)⁻¹, hl, one_mul] at h
  exact h

/-- The square of the norm of the signal strength is the norm of `S = M (1 - M)⁻¹`. -/
private lemma norm_sq_toEuclideanCLM_sqrt {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (CFC.sqrt S).transpose = CFC.sqrt S ∧ CFC.sqrt S * CFC.sqrt S = S ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ ^ 2
        = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖ := by
  have hBpos : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)
  have hBT : (CFC.sqrt S).transpose = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hBpos.isHermitian.eq
  have hBB : CFC.sqrt S * CFC.sqrt S = S :=
    CFC.sqrt_mul_sqrt_self S (Matrix.nonneg_iff_posSemidef.2 hS)
  refine ⟨hBT, hBB, ?_⟩
  have hstar : star (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S))
      = Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) := by
    rw [← map_star, Matrix.star_eq_conjTranspose, hBpos.isHermitian.eq]
  have h := CStarRing.norm_star_mul_self (x := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S))
  rw [hstar, ← map_mul, hBB] at h
  rw [h, sq]

/-- For positive semidefinite `X`, the matrix `(1 + X)⁻¹ X` is an overlap: `0 ≤ · < 1`. -/
private lemma posSemidef_inv_one_add_mul {X : Matrix ι ι ℝ} (hX : X.PosSemidef) :
    ((1 + X)⁻¹ * X).PosSemidef ∧ (1 - (1 + X)⁻¹ * X).PosDef := by
  have hP : (1 + X).PosDef := Matrix.PosDef.one.add_posSemidef hX
  have hu : IsUnit (1 + X).det := (Matrix.isUnit_iff_isUnit_det _).1 hP.isUnit
  have hl : (1 + X)⁻¹ * (1 + X) = 1 := Matrix.nonsing_inv_mul _ hu
  have hr : (1 + X) * (1 + X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have hPinv : ((1 + X)⁻¹).conjTranspose = (1 + X)⁻¹ := hP.isHermitian.inv.eq
  have h1 : 1 - (1 + X)⁻¹ * X = (1 + X)⁻¹ := by
    rw [sub_eq_iff_eq_add]
    calc (1 : Matrix ι ι ℝ) = (1 + X)⁻¹ * (1 + X) := hl.symm
      _ = (1 + X)⁻¹ + (1 + X)⁻¹ * X := by rw [mul_add, mul_one]
  refine ⟨?_, h1.symm ▸ hP.inv⟩
  have hXX : (X * (1 + X)).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self X
    rw [hX.isHermitian.eq] at h
    rw [mul_add, mul_one]
    exact hX.add h
  have h := hXX.mul_mul_conjTranspose_same (1 + X)⁻¹
  rw [hPinv] at h
  have he : (1 + X)⁻¹ * (X * (1 + X)) * (1 + X)⁻¹ = (1 + X)⁻¹ * X := by
    rw [← mul_assoc, mul_assoc _ (1 + X), hr, mul_one]
  rwa [he] at h

section Map

variable (lam : Measure Y) [IsProbabilityMeasure lam] (ν : Kernel Y (EuclideanSpace ℝ ι))
  [IsMarkovKernel ν] (hjoint : (lam ⊗ₘ ν).snd = stdGaussian (EuclideanSpace ℝ ι))

include hjoint

omit [DecidableEq ι] in
/-- Label by label, the preactivations have a finite second moment. -/
private lemma ae_memLp_norm :
    ∀ᵐ y ∂lam, MemLp (fun z : EuclideanSpace ℝ ι => ‖z‖) 2 (ν y) :=
  (integral_condition lam ν hjoint (by fun_prop) (integrable_norm_pow 2)).1.mono fun _ hy =>
    (memLp_two_iff_integrable_sq (by fun_prop)).2 hy

omit [DecidableEq ι] in
/-- The entries of `𝔼 m mᵀ` are finite, at every signal strength. -/
private lemma integrable_posteriorMoment_entry
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (i j : ι) :
    (∀ᵐ y ∂lam, Integrable (fun o => 𝒩[ν y, A, o, i] * 𝒩[ν y, A, o, j] / 𝒟[ν y, A, o])
        (stdGaussian (EuclideanSpace ℝ ι))) ∧
      Integrable (fun y => ∫ o, 𝒩[ν y, A, o, i] * 𝒩[ν y, A, o, j] / 𝒟[ν y, A, o]
        ∂(stdGaussian (EuclideanSpace ℝ ι))) lam := by
  have h2 := (integral_condition lam ν hjoint (by fun_prop) (integrable_norm_pow (ι := ι) 2)).2.1
  have hgood : ∀ᵐ y ∂lam,
      Integrable (fun o => 𝒩[ν y, A, o, i] * 𝒩[ν y, A, o, j] / 𝒟[ν y, A, o])
          (stdGaussian (EuclideanSpace ℝ ι)) ∧
        ‖∫ o, 𝒩[ν y, A, o, i] * 𝒩[ν y, A, o, j] / 𝒟[ν y, A, o]
          ∂(stdGaussian (EuclideanSpace ℝ ι))‖ ≤ ∫ z, ‖z‖ ^ 2 ∂ν y := by
    filter_upwards [ae_memLp_norm lam ν hjoint] with y hy
    have hc (k : ι) : MemLp (fun z : EuclideanSpace ℝ ι => z k) 2 (ν y) :=
      hy.of_le (by fun_prop) (ae_of_all _ fun z => by
        simpa using PiLp.norm_apply_le z k)
    have hsq (k : ι) : ∫ z : EuclideanSpace ℝ ι, z k ^ 2 ∂ν y ≤ ∫ z, ‖z‖ ^ 2 ∂ν y :=
      integral_mono (hc k).integrable_sq hy.integrable_sq fun z => by
        simpa using pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le z k) 2
    have hi := integrable_posteriorMean_sq_and_ge (ν y) A (hc i) hy 0
    have hj := integrable_posteriorMean_sq_and_ge (ν y) A (hc j) hy 0
    have hb := (hi.1.add hj.1).div_const 2
    have hle (o : EuclideanSpace ℝ ι) :
        ‖𝒩[ν y, A, o, i] * 𝒩[ν y, A, o, j] / 𝒟[ν y, A, o]‖
          ≤ (𝒩[ν y, A, o, i] ^ 2 / 𝒟[ν y, A, o] + 𝒩[ν y, A, o, j] ^ 2 / 𝒟[ν y, A, o]) / 2 := by
      have hD : 0 ≤ 𝒟[ν y, A, o] := integral_nonneg fun _ => (exp_pos _).le
      rw [norm_div, norm_mul, Real.norm_of_nonneg hD, ← add_div, div_right_comm]
      refine div_le_div_of_nonneg_right ?_ hD
      simp only [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|𝒩[ν y, A, o, i]| - |𝒩[ν y, A, o, j]|), sq_abs (𝒩[ν y, A, o, i]),
        sq_abs (𝒩[ν y, A, o, j])]
    have hm : AEStronglyMeasurable
        (fun o => 𝒩[ν y, A, o, i] * 𝒩[ν y, A, o, j] / 𝒟[ν y, A, o])
        (stdGaussian (EuclideanSpace ℝ ι)) := by
      refine (Measurable.aestronglyMeasurable ?_)
      have h (f : EuclideanSpace ℝ ι → ℝ) (hf : Measurable f) :
          Measurable fun o => ∫ z, ℒ[A, o, z] * f z ∂ν y :=
        (StronglyMeasurable.integral_prod_right (Measurable.stronglyMeasurable
          (by fun_prop))).measurable
      have hD : Measurable fun o => 𝒟[ν y, A, o] := by simpa using h (fun _ => 1) measurable_const
      exact ((h _ (by fun_prop)).mul (h _ (by fun_prop))).div hD
    refine ⟨hb.mono' hm (ae_of_all _ hle), ?_⟩
    refine (norm_integral_le_of_norm_le hb (ae_of_all _ hle)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_div, integral_add hi.1 hj.1]
    linarith [hi.2.1, hj.2.1, hsq i, hsq j]
  refine ⟨hgood.mono fun y h => h.1, h2.mono' ?_ (hgood.mono fun y h => h.2)⟩
  exact (stronglyMeasurable_integral_posteriorMean_mul ν A (g := fun z => z i) (k := fun z => z j)
    (by fun_prop) (by fun_prop)).aestronglyMeasurable

omit [DecidableEq ι] in
/-- The quadratic form of `𝔼 m mᵀ` is the second moment of the posterior mean of `⟪a, z⟫`. -/
private lemma sum_posteriorMoment_eq (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (a : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, a i * a j * 𝒬[lam, ν, A] i j
      = ∫ y, ∫ o, (∫ z, ℒ[A, o, z] * ⟪a, z⟫ ∂ν y) ^ 2 / 𝒟[ν y, A, o]
          ∂(stdGaussian (EuclideanSpace ℝ ι)) ∂lam := by
  have h (i j : ι) := integrable_posteriorMoment_entry lam ν hjoint A i j
  have e (i j : ι) : a i * a j * 𝒬[lam, ν, A] i j
      = ∫ y, a i * a j * ∫ o, 𝒩[ν y, A, o, i] * 𝒩[ν y, A, o, j] / 𝒟[ν y, A, o]
          ∂(stdGaussian (EuclideanSpace ℝ ι)) ∂lam := (integral_const_mul _ _).symm
  simp only [e]
  simp only [← integral_finsetSum _ fun j (_ : j ∈ Finset.univ) => (h _ j).2.const_mul _]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).2.const_mul _]
  have hae : ∀ᵐ y ∂lam, ∀ i j, Integrable
      (fun o => 𝒩[ν y, A, o, i] * 𝒩[ν y, A, o, j] / 𝒟[ν y, A, o])
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    simp only [ae_all_iff]
    exact fun i j => (h i j).1
  refine integral_congr_ae ?_
  filter_upwards [hae, ae_memLp_norm lam ν hjoint] with y hy hy2
  have hc (k : ι) : Integrable (fun z : EuclideanSpace ℝ ι => z k) (ν y) :=
    (hy2.integrable one_le_two).mono' (by fun_prop)
      (ae_of_all _ fun z => PiLp.norm_apply_le z k)
  have hlin (o : EuclideanSpace ℝ ι) :
      ∫ z, ℒ[A, o, z] * ⟪a, z⟫ ∂ν y = ∑ i, a i * 𝒩[ν y, A, o, i] := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ =>
      (integrable_exp_inner_clm_sub_mul (ν y) A o (hc i)).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e' (i j : ι) : a i * a j * ∫ o, 𝒩[ν y, A, o, i] * 𝒩[ν y, A, o, j] / 𝒟[ν y, A, o]
        ∂(stdGaussian (EuclideanSpace ℝ ι))
      = ∫ o, a i * a j * (𝒩[ν y, A, o, i] * 𝒩[ν y, A, o, j] / 𝒟[ν y, A, o])
          ∂(stdGaussian (EuclideanSpace ℝ ι)) := (integral_const_mul _ _).symm
  simp only [e']
  simp only [← integral_finsetSum _ fun j (_ : j ∈ Finset.univ) => (hy _ j).const_mul _]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hy i j).const_mul _]
  refine integral_congr_ae (ae_of_all _ fun o => ?_)
  simp only [hlin]
  rw [sq (∑ i, _), Finset.sum_mul_sum]
  simp only [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit hjoint [DecidableEq ι] in
/-- A linear functional of a signal with a finite second moment is square integrable. -/
private lemma memLp_inner_of_memLp_norm (a : EuclideanSpace ℝ ι)
    {μ : Measure (EuclideanSpace ℝ ι)} (hμ : MemLp (fun z => ‖z‖) 2 μ) :
    MemLp (fun z => ⟪a, z⟫) 2 μ :=
  MemLp.of_le_mul (c := ‖a‖) hμ (by fun_prop) (ae_of_all _ fun z => by
    simpa using norm_inner_le_norm (𝕜 := ℝ) a z)

omit [DecidableEq ι] in
/-- The posterior mean beats every linear estimator, averaged over the label. -/
private lemma le_sum_posteriorMoment (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (a w : EuclideanSpace ℝ ι) :
    2 * ⟪a, A w⟫ - (‖w‖ ^ 2 + ‖A w‖ ^ 2) ≤ ∑ i, ∑ j, a i * a j * 𝒬[lam, ν, A] i j := by
  rw [sum_posteriorMoment_eq lam ν hjoint]
  have hlin (b : EuclideanSpace ℝ ι) :
      MemLp (fun z => ⟪b, z⟫) 2 (stdGaussian (EuclideanSpace ℝ ι)) :=
    IsGaussian.memLp_two_id.const_inner b
  have h1 := integral_condition lam ν hjoint (by fun_prop)
    ((hlin a).integrable_mul (hlin (A w)))
  have h2 := integral_condition lam ν hjoint (by fun_prop) (hlin (A w)).integrable_sq
  have hb1 : ∫ z, ⟪a, z⟫ * ⟪A w, z⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) = ⟪a, A w⟫ :=
    integral_inner_mul_inner_stdGaussian a (A w)
  have hb2 : ∫ z, ⟪A w, z⟫ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) = ‖A w‖ ^ 2 := by
    have h := integral_inner_mul_inner_stdGaussian (A w) (A w)
    rw [real_inner_self_eq_norm_sq] at h
    simpa only [sq] using h
  have hint1 := h1.2.1.const_mul 2
  have hint2 := h2.2.1
  simp only [Pi.mul_apply] at h1 hint1
  have hlow : ∫ y, (2 * ∫ z, ⟪a, z⟫ * ⟪A w, z⟫ ∂ν y - (‖w‖ ^ 2 + ∫ z, ⟪A w, z⟫ ^ 2 ∂ν y)) ∂lam
      = 2 * ⟪a, A w⟫ - (‖w‖ ^ 2 + ‖A w‖ ^ 2) := by
    have hint3 : Integrable (fun y => ‖w‖ ^ 2 + ∫ z, ⟪A w, z⟫ ^ 2 ∂ν y) lam :=
      (integrable_const _).add hint2
    rw [integral_sub hint1 hint3, integral_const_mul, integral_add (integrable_const _) hint2,
      h1.2.2, h2.2.2, hb1, hb2, integral_const, probReal_univ, one_smul]
  have hgood : ∀ᵐ y ∂lam,
      Integrable (fun o => (∫ z, ℒ[A, o, z] * ⟪a, z⟫ ∂ν y) ^ 2 / 𝒟[ν y, A, o])
          (stdGaussian (EuclideanSpace ℝ ι)) ∧
        2 * ∫ z, ⟪a, z⟫ * ⟪A w, z⟫ ∂ν y - (‖w‖ ^ 2 + ∫ z, ⟪A w, z⟫ ^ 2 ∂ν y)
          ≤ ∫ o, (∫ z, ℒ[A, o, z] * ⟪a, z⟫ ∂ν y) ^ 2 / 𝒟[ν y, A, o]
            ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
    filter_upwards [ae_memLp_norm lam ν hjoint] with y hy
    have hg := memLp_inner_of_memLp_norm a hy
    have h := integrable_posteriorMean_sq_and_ge (ν y) A hg hy w
    have hsw (z : EuclideanSpace ℝ ι) : ⟪A z, w⟫ = ⟪A w, z⟫ := by
      rw [hA, real_inner_comm]
    simp only [hsw] at h
    exact ⟨h.1, h.2.2⟩
  have hR : Integrable (fun y => ∫ o, (∫ z, ℒ[A, o, z] * ⟪a, z⟫ ∂ν y) ^ 2 / 𝒟[ν y, A, o]
      ∂(stdGaussian (EuclideanSpace ℝ ι))) lam := by
    have hm := stronglyMeasurable_integral_posteriorMean_mul ν A (g := (⟪a, ·⟫))
      (k := (⟪a, ·⟫)) (by fun_prop) (by fun_prop)
    have hdom := (integral_condition lam ν hjoint (by fun_prop) (hlin a).integrable_sq).2.1
    refine hdom.mono' (by simpa only [sq] using hm.aestronglyMeasurable) ?_
    filter_upwards [ae_memLp_norm lam ν hjoint] with y hy
    have hg := memLp_inner_of_memLp_norm a hy
    rw [Real.norm_of_nonneg (integral_nonneg fun o =>
      div_nonneg (sq_nonneg _) (integral_nonneg fun _ => (exp_pos _).le))]
    exact (integrable_posteriorMean_sq_and_ge (ν y) A hg hy w).2.1
  rw [← hlow]
  exact integral_mono_ae (hint1.sub ((integrable_const _).add hint2)) hR
    (hgood.mono fun y h => h.2)

/-- `𝔼 m mᵀ - M` is positive semidefinite for every overlap `0 ≤ M < 1`: the Bayes denoiser is at
least as good as the linear one. -/
private lemma posSemidef_posteriorMoment_sub {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (h1 : (1 - M).PosDef) : (𝒬[lam, ν, 𝒜[M]] - M).PosSemidef := by
  obtain ⟨hS, -, -, hS1, -⟩ := posSemidef_ratio hM h1
  obtain ⟨hBT, hBB, -⟩ := norm_sq_toEuclideanCLM_sqrt hS
  set B := CFC.sqrt (M * (1 - M)⁻¹) with hB
  set A := Matrix.toEuclideanCLM (𝕜 := ℝ) B with hAdef
  have hMT : M.transpose = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hM.isHermitian.eq
  have hQ : (𝒬[lam, ν, A]).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, mul_comm]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hQ.sub hM.isHermitian) fun v => ?_
  have hA (x y : EuclideanSpace ℝ ι) : ⟪A x, y⟫ = ⟪x, A y⟫ := by
    simp only [hAdef, EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM,
      star_trivial]
    rw [dotProduct_comm (B.mulVec y.ofLp), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hBT]
    exact dotProduct_comm _ _
  set u := (1 - M).mulVec v with hu
  have hAw : A (A (WithLp.toLp 2 u)) = WithLp.toLp 2 (M.mulVec v) := by
    apply (WithLp.linearEquiv 2 ℝ (ι → ℝ)).injective
    change WithLp.ofLp (A (A (WithLp.toLp 2 u))) = M.mulVec v
    simp only [hAdef, Matrix.ofLp_toEuclideanCLM, hu, Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc B B, hBB, hS1]
  have h := le_sum_posteriorMoment lam ν hjoint A hA (WithLp.toLp 2 v) (A (WithLp.toLp 2 u))
  have hsum : ∑ i, ∑ j, (WithLp.toLp 2 v) i * (WithLp.toLp 2 v) j * 𝒬[lam, ν, A] i j
      = v ⬝ᵥ (𝒬[lam, ν, A]).mulVec v := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hw : ‖A (WithLp.toLp 2 u)‖ ^ 2 = u ⬝ᵥ M.mulVec v := by
    rw [← real_inner_self_eq_norm_sq, hA, hAw, EuclideanSpace.inner_toLp_toLp, star_trivial,
      dotProduct_comm]
  have hinner : ⟪WithLp.toLp 2 v, A (A (WithLp.toLp 2 u))⟫ = v ⬝ᵥ M.mulVec v := by
    rw [hAw, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
  have hAA : ‖A (A (WithLp.toLp 2 u))‖ ^ 2 = M.mulVec v ⬝ᵥ M.mulVec v := by
    rw [← real_inner_self_eq_norm_sq, hAw, EuclideanSpace.inner_toLp_toLp, star_trivial]
  have hsplit : u ⬝ᵥ M.mulVec v + M.mulVec v ⬝ᵥ M.mulVec v = v ⬝ᵥ M.mulVec v := by
    rw [← add_dotProduct, hu, Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
  rw [hsum, hw, hinner, hAA, hsplit] at h
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  linarith

/-- **State evolution preserves overlaps**: it maps `0 ≤ M < 1` into itself. -/
theorem mapsTo_stateEvolution {α : ℝ} (hα : 0 ≤ α) :
    Set.MapsTo (fun M => ℱ[lam, ν, α, M]) 𝒮 𝒮 := by
  intro M hM
  have hW := posSemidef_posteriorMoment_sub lam ν hjoint hM.1 hM.2
  have hV : ((1 - M)⁻¹).conjTranspose = (1 - M)⁻¹ := hM.2.isHermitian.inv.eq
  have hX : (𝒳[lam, ν, α, M]).PosSemidef := by
    have h := hW.mul_mul_conjTranspose_same (1 - M)⁻¹
    rw [hV] at h
    exact h.smul hα
  exact posSemidef_inv_one_add_mul hX

omit [DecidableEq ι] in
/-- The quadratic form of `𝔼 m mᵀ`, for the means `m` of the preactivations given the label. -/
private lemma dotProduct_secondMoment_mean (v : ι → ℝ) :
    let Q := Matrix.of fun i j => ∫ y, (∫ z, z i ∂ν y) * (∫ z, z j ∂ν y) ∂lam
    𝒬[lam, ν, (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)] = Q ∧ Q.PosSemidef ∧
      Integrable (fun y => (v ⬝ᵥ fun i => ∫ z, z i ∂ν y) ^ 2) lam ∧
      v ⬝ᵥ Q.mulVec v = ∫ y, (v ⬝ᵥ fun i => ∫ z, z i ∂ν y) ^ 2 ∂lam := by
  intro Q
  have hm (y : Y) (o : EuclideanSpace ℝ ι) (i : ι) :
      𝒩[ν y, (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι), o, i] = ∫ z, z i ∂ν y := by simp
  have hD (y : Y) (o : EuclideanSpace ℝ ι) :
      𝒟[ν y, (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι), o] = 1 := by simp
  have h0 (i j : ι) : Integrable (fun y => (∫ z, z i ∂ν y) * ∫ z, z j ∂ν y) lam :=
    (integrable_posteriorMoment_entry lam ν hjoint 0 i j).2.congr
      (ae_of_all _ fun y => by simp only [hm, hD, div_one, integral_const, probReal_univ, one_smul])
  have hQ : 𝒬[lam, ν, (0 : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)] = Q := by
    ext i j
    simp only [Matrix.of_apply, hm, hD, div_one, integral_const, probReal_univ, one_smul, Q]
  have hsq (v : ι → ℝ) (y : Y) : (v ⬝ᵥ fun i => ∫ z, z i ∂ν y) ^ 2 =
      ∑ i, ∑ j, v i * v j * ((∫ z, z i ∂ν y) * ∫ z, z j ∂ν y) := by
    rw [sq, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hint (v : ι → ℝ) : Integrable (fun y => (v ⬝ᵥ fun i => ∫ z, z i ∂ν y) ^ 2) lam := by
    simp only [hsq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (h0 i j).const_mul _
  have hform (v : ι → ℝ) :
      v ⬝ᵥ Q.mulVec v = ∫ y, (v ⬝ᵥ fun i => ∫ z, z i ∂ν y) ^ 2 ∂lam := by
    simp only [hsq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h0 i j).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (h0 i j).const_mul _, Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    simp only [Q, Matrix.of_apply]
    ring
  refine ⟨hQ, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_, hint v, hform v⟩
  · ext i j
    simp [Q, mul_comm]
  · rw [star_trivial, hform]
    exact integral_nonneg fun y => sq_nonneg _

/-- **The trivial subspace** (Theorem 4.2.1, at the level of state evolution): after one step
from the uninformed overlap, the directions without overlap are exactly those which are
uncorrelated with the preactivations given the label, at every sample ratio `α > 0`. -/
theorem stateEvolution_zero_mulVec_eq_zero_iff {α : ℝ} (hα : 0 < α) (v : ι → ℝ) :
    (ℱ[lam, ν, α, (0 : Matrix ι ι ℝ)]).mulVec v = 0 ↔
      ∀ᵐ y ∂lam, (v ⬝ᵥ fun i => ∫ z, z i ∂ν y) = 0 := by
  obtain ⟨hQ, hpsd, hint, hform⟩ := dotProduct_secondMoment_mean lam ν hjoint v
  have hA : 𝒜[(0 : Matrix ι ι ℝ)] = 0 := by simp
  set Q := Matrix.of fun i j => ∫ y, (∫ z, z i ∂ν y) * (∫ z, z j ∂ν y) ∂lam with hQdef
  have hX : 𝒳[lam, ν, α, (0 : Matrix ι ι ℝ)] = α • Q := by
    rw [hA, hQ]
    simp
  have hXpsd : (α • Q).PosSemidef := hpsd.smul hα.le
  have hu : IsUnit (1 + α • Q).det := (Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.PosDef.one.add_posSemidef hXpsd).isUnit
  have h1 : ((1 + α • Q)⁻¹ * (α • Q)).mulVec v = 0 ↔ (α • Q).mulVec v = 0 := by
    refine ⟨fun h => ?_, fun h => by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]⟩
    have h' := congrArg (1 + α • Q).mulVec h
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ hu,
      Matrix.mulVec_zero] at h'
  rw [hX, h1, ← hXpsd.dotProduct_mulVec_zero_iff, star_trivial, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right hα.ne', hform,
    integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _) hint]
  exact Filter.eventually_congr (ae_of_all _ fun y => by simp)

end Map

omit [DecidableEq ι] in
/-- `M ↦ G M G` is self-adjoint for the Frobenius inner product when `G` is symmetric. -/
private lemma sum_conj_mul_comm {G : Matrix ι ι ℝ} (hG : G.transpose = G)
    (M N : Matrix ι ι ℝ) :
    ∑ i, ∑ j, (G * M * G) i j * N i j = ∑ i, ∑ j, M i j * (G * N * G) i j := by
  have h (X Y : Matrix ι ι ℝ) : ∑ i, ∑ j, X i j * Y i j = (X * Y.transpose).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [h, h, Matrix.transpose_mul, Matrix.transpose_mul, hG, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]

/-- A positive semidefinite matrix of Frobenius norm one, scaled by `ε < 1`, is an overlap. -/
private lemma smul_mem_overlaps {P : Matrix ι ι ℝ} (hP : P.PosSemidef) (h1 : ‖P‖ = 1) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : ε • P ∈ 𝒮 := by
  refine ⟨hP.smul hε.1.le, Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_one.sub (hP.smul hε.1.le).isHermitian) fun x hx => ?_⟩
  have hsum : ∑ i, ∑ j, P i j ^ 2 = 1 := by
    have h : ∑ i, ∑ j, P i j * P i j = ‖P‖ ^ 2 := real_inner_self_eq_norm_sq P
    simpa only [h1, one_pow, ← sq] using h
  have hxx : 0 < x ⬝ᵥ x := by
    simpa using Matrix.dotProduct_star_self_pos_iff.2 hx
  have hle : x ⬝ᵥ P.mulVec x ≤ x ⬝ᵥ x := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
      (fun p => P p.1 p.2) (fun p => x p.1 * x p.2)
    have e1 : ∑ p : ι × ι, P p.1 p.2 * (x p.1 * x p.2) = x ⬝ᵥ P.mulVec x := by
      simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ p : ι × ι, (x p.1 * x p.2) ^ 2 = (x ⬝ᵥ x) ^ 2 := by
      simp only [Fintype.sum_prod_type, dotProduct, sq (∑ i, x i * x i), Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e3 : ∑ p : ι × ι, P p.1 p.2 ^ 2 = 1 := by rw [Fintype.sum_prod_type, hsum]
    rw [e1, e2, e3, one_mul] at h
    exact (abs_le_of_sq_le_sq' h hxx.le).2
  rw [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_pos]
  calc ε * (x ⬝ᵥ P.mulVec x) ≤ ε * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left hle hε.1.le
    _ < 1 * (x ⬝ᵥ x) := mul_lt_mul_of_pos_right hε.2 hxx
    _ = x ⬝ᵥ x := one_mul _

section Derivative

variable (lam : Measure Y) [IsProbabilityMeasure lam] (ν : Kernel Y (EuclideanSpace ℝ ι))
  [IsMarkovKernel ν] (hjoint : (lam ⊗ₘ ν).snd = stdGaussian (EuclideanSpace ℝ ι))
  (h0 : ∀ᵐ y ∂lam, ∫ z, z ∂ν y = 0)

include hjoint h0

/-- The remainder of `𝔼 m mᵀ` at the signal strength of the overlap `M` is `o(‖M‖)`. -/
private lemma isLittleO_posteriorMoment_overlap {T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ}
    (hT : ∀ M i j, T M i j = ∫ y, ((𝒞[ν y] - 1) * M * (𝒞[ν y] - 1)) i j ∂lam) (i j : ι) :
    (fun M : Matrix ι ι ℝ => 𝒬[lam, ν, 𝒜[M]] i j - (M * (1 - M)⁻¹ + T (M * (1 - M)⁻¹)) i j)
      =o[𝓝[𝒮] 0] fun M => M := by
  set S := fun M : Matrix ι ι ℝ => M * (1 - M)⁻¹ with hSdef
  have hSd : HasFDerivAt S (ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) 0 := hasFDerivAt_ratio
  have hSO : S =O[𝓝[𝒮] 0] fun M => M := by
    have h := hSd.isBigO_sub.mono (nhdsWithin_le_nhds (s := 𝒮))
    simp only [hSdef, zero_mul, sub_zero] at h ⊢
    exact h
  set L : Matrix ι ι ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanCLM (𝕜 := ℝ)).toAlgEquiv.toLinearMap
  have hnorm : ∀ᶠ M : Matrix ι ι ℝ in 𝓝[𝒮] 0, ‖𝒜[M]‖ ^ 2 = ‖L (S M)‖ :=
    eventually_nhdsWithin_of_forall fun M hM =>
      (norm_sq_toEuclideanCLM_sqrt (posSemidef_ratio hM.1 hM.2).1).2.2
  have hsqO : (fun M : Matrix ι ι ℝ => ‖𝒜[M]‖ ^ 2) =O[𝓝[𝒮] 0] fun M => M := by
    refine Asymptotics.IsBigO.congr' ((L.isBigO_comp S _).trans hSO).norm_left
      (hnorm.mono fun M h => h.symm) EventuallyEq.rfl
  have hA : Tendsto (fun M : Matrix ι ι ℝ => 𝒜[M]) (𝓝[𝒮] 0) (𝓝 0) := by
    have h1 : Tendsto (fun M : Matrix ι ι ℝ => ‖𝒜[M]‖ ^ 2) (𝓝[𝒮] 0) (𝓝 0) :=
      hsqO.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
    have h2 := h1.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h2
    exact tendsto_zero_iff_norm_tendsto_zero.2 h2
  have h := ((isLittleO_posteriorMoment lam ν hjoint h0 i j).comp_tendsto hA).trans_isBigO hsqO
  refine h.congr' (eventually_nhdsWithin_of_forall fun M hM => ?_) EventuallyEq.rfl
  have hS := norm_sq_toEuclideanCLM_sqrt (posSemidef_ratio hM.1 hM.2).1
  simp only [Function.comp_apply]
  rw [integral_inner_toEuclideanCLM lam ν hjoint hS.1 hS.2.1,
    integral_covariance_conj lam ν hjoint hT, Matrix.add_apply]

/-- The derivative of `M ↦ 𝔼 m mᵀ - M` at zero is `T`, and it vanishes there. -/
private lemma hasFDerivWithinAt_posteriorMoment_sub {T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ}
    (hT : ∀ M i j, T M i j = ∫ y, ((𝒞[ν y] - 1) * M * (𝒞[ν y] - 1)) i j ∂lam) :
    HasFDerivWithinAt (fun M => 𝒬[lam, ν, 𝒜[M]] - M) T 𝒮 0 ∧
      𝒬[lam, ν, 𝒜[(0 : Matrix ι ι ℝ)]] - 0 = 0 := by
  set S := fun M : Matrix ι ι ℝ => M * (1 - M)⁻¹ with hSdef
  have h00 : (0 : Matrix ι ι ℝ) ∈ 𝒮 := ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosDef.one⟩
  set R := fun M : Matrix ι ι ℝ => 𝒬[lam, ν, 𝒜[M]] - (S M + T (S M)) with hRdef
  have hR : R =o[𝓝[𝒮] 0] fun M => M := by
    have hsum : R = fun M => ∑ i, ∑ j, R M i j • Matrix.single i j (1 : ℝ) := by
      funext M
      conv_lhs => rw [Matrix.matrix_eq_sum_single (R M)]
      simp [Matrix.smul_single]
    rw [hsum]
    refine Asymptotics.IsLittleO.fun_sum fun i _ => Asymptotics.IsLittleO.fun_sum fun j _ => ?_
    have h := isLittleO_posteriorMoment_overlap lam ν hjoint h0 hT i j
    exact (((ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single i j (1 : ℝ))).isBigO_comp
      (fun M => R M i j) _).trans_isLittleO h
  have hSd : HasFDerivAt S (ContinuousLinearMap.id ℝ (Matrix ι ι ℝ)) 0 := hasFDerivAt_ratio
  have hR0 : R 0 = 0 := by
    refine hR.isBigO.eq_zero_imp.self_of_nhdsWithin h00 rfl
  have hRd : HasFDerivWithinAt R (0 : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ) 𝒮 0 := by
    refine HasFDerivWithinAt.of_isLittleO ?_
    refine hR.congr' (Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => (sub_zero x).symm)
    change R x = R x - R 0 - 0
    rw [hR0, sub_zero, sub_zero]
  have hfun : (fun M => 𝒬[lam, ν, 𝒜[M]] - M) = fun M => R M + (S M - M) + T (S M) := by
    funext M; simp only [hRdef]; abel
  have hS0 : S 0 = 0 := by simp [hSdef]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    have h := (hRd.add (hSd.hasFDerivWithinAt.sub (hasFDerivWithinAt_id (0 : Matrix ι ι ℝ) 𝒮))).add
      (T.hasFDerivAt.comp_hasFDerivWithinAt (0 : Matrix ι ι ℝ) hSd.hasFDerivWithinAt)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun M => ?_)
    simp
  · have := congrFun hfun 0
    simpa [hR0, hS0] using this

/-- **The linearisation of state evolution** (equation (4.17)): the derivative of the state
evolution map at the uninformed fixed point is `M ↦ α 𝔼 [G M G]`. -/
theorem hasFDerivWithinAt_stateEvolution (α : ℝ) :
    ∃ T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ,
      (∀ M i j, T M i j = ∫ y, ((𝒞[ν y] - 1) * M * (𝒞[ν y] - 1)) i j ∂lam) ∧
      HasFDerivWithinAt (fun M => ℱ[lam, ν, α, M]) (α • T) 𝒮 0 ∧
      ℱ[lam, ν, α, (0 : Matrix ι ι ℝ)] = 0 := by
  obtain ⟨T, hT⟩ := exists_stability_operator lam ν hjoint
  obtain ⟨hW, hW0⟩ := hasFDerivWithinAt_posteriorMoment_sub lam ν hjoint h0 hT
  have hV := (hasFDerivAt_inv_one_sub (ι := ι)).hasFDerivWithinAt (s := 𝒮)
  have hX0 : 𝒳[lam, ν, α, (0 : Matrix ι ι ℝ)] = 0 := by rw [hW0]; simp
  have hX : HasFDerivWithinAt (fun M => 𝒳[lam, ν, α, M]) (α • T) 𝒮 0 := by
    have h := ((hV.mul' hW).mul' hV).const_smul α
    refine h.congr_fderiv (ContinuousLinearMap.ext fun M => ?_)
    simp only [Pi.mul_apply]
    rw [hW0]
    have h1 : ((1 : Matrix ι ι ℝ) - 0)⁻¹ = 1 := by simp
    rw [h1]
    exact (by simp : α • ((1 : Matrix ι ι ℝ) * 0 * M + (1 * T M + M * 0) * 1) = α • T M)
  have hinv : DifferentiableWithinAt ℝ (fun M => (1 + 𝒳[lam, ν, α, M])⁻¹) 𝒮 0 := by
    have h1 : DifferentiableAt ℝ (Ring.inverse : Matrix ι ι ℝ → Matrix ι ι ℝ)
        (1 + 𝒳[lam, ν, α, (0 : Matrix ι ι ℝ)]) := by
      rw [hX0, add_zero]
      exact differentiableAt_inverse (𝕜 := ℝ) isUnit_one
    have h2 := h1.comp_differentiableWithinAt (0 : Matrix ι ι ℝ)
      (hX.differentiableWithinAt.const_add 1)
    simpa only [Matrix.nonsing_inv_eq_ringInverse, Function.comp_def] using h2
  refine ⟨T, hT, ?_, by rw [hX0]; simp⟩
  have h := hinv.hasFDerivWithinAt.mul' hX
  refine h.congr_fderiv (ContinuousLinearMap.ext fun M => ?_)
  rw [hX0, add_zero, inv_one]
  exact (by simp : (1 : Matrix ι ι ℝ) * (α • T M) + _ * (0 : Matrix ι ι ℝ) = α • T M)

/- The operator norm of `Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ`. Instance search does not find it,
because it expects the topology of the Frobenius norm and finds the product topology. The two are
definitionally equal. -/
local notation "‖" T "‖ₒ" =>
  @Norm.norm (Matrix _ _ ℝ →L[ℝ] Matrix _ _ ℝ) ContinuousLinearMap.hasOpNorm T

omit h0 in
/-- The norm of `T M = 𝔼 [G M G]` is attained at a positive semidefinite matrix. -/
private lemma exists_posSemidef_attaining_norm [Nonempty ι]
    {T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ}
    (hT : ∀ M i j, T M i j = ∫ y, ((𝒞[ν y] - 1) * M * (𝒞[ν y] - 1)) i j ∂lam) :
    ∃ P : Matrix ι ι ℝ, P.PosSemidef ∧ ‖P‖ = 1 ∧ ‖T P‖ = ‖T‖ₒ := by
  have hG (y : Y) : (𝒞[ν y] - 1).conjTranspose = 𝒞[ν y] - 1 := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.of_apply, star_trivial,
      Matrix.one_apply, eq_comm (a := j), mul_comm]
  have h2 : ∀ A B C D : Matrix ι ι ℝ, (Matrix.fromBlocks A B C D).PosSemidef →
      (Matrix.fromBlocks (T A) (T B) (T C) (T D)).PosSemidef := by
    intro A B C D h
    have e (M : Matrix ι ι ℝ) : (Matrix.of fun i j =>
        ∫ y, ((𝒞[ν y] - 1) * M * (𝒞[ν y] - 1).conjTranspose) i j ∂lam) = T M := by
      ext i j
      simp only [hG, Matrix.of_apply (m := ι) (n := ι)]
      exact (hT M i j).symm
    have h' := Matrix.posSemidef_fromBlocks_integral_mul_mul_conjTranspose (μ := lam)
      (fun y => 𝒞[ν y] - 1) (fun M i j => by
        simpa only [hG] using integrable_fluctuation_conj lam ν hjoint M i j) h
    rwa [e, e, e, e] at h'
  obtain ⟨P, hP, hP1, hPT⟩ := Matrix.exists_posSemidef_norm_one_forall_norm_apply_le
    (T := T.toLinearMap) h2
  refine ⟨P, hP, hP1, le_antisymm ?_ (T.opNorm_le_bound (norm_nonneg _) hPT)⟩
  have h := T.le_opNorm P
  rw [hP1, mul_one] at h
  exact h

omit h0 in
/-- The operator `M ↦ 𝔼 [G M G]` is self-adjoint. -/
private lemma isSymmetric_stability_operator {T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ}
    (hT : ∀ M i j, T M i j = ∫ y, ((𝒞[ν y] - 1) * M * (𝒞[ν y] - 1)) i j ∂lam) :
    (T : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ).IsSymmetric := by
  intro M N
  have hG (y : Y) : (𝒞[ν y] - 1).transpose = 𝒞[ν y] - 1 := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
      eq_comm (a := j), mul_comm]
  have hint := integrable_fluctuation_conj lam ν hjoint
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, ContinuousLinearMap.coe_coe]
  simp only [hT, ← integral_mul_const, ← integral_const_mul]
  have e1 (i : ι) := integral_finsetSum (μ := lam) Finset.univ
    fun j (_ : j ∈ Finset.univ) => (hint M i j).mul_const (N i j)
  have e2 (i : ι) := integral_finsetSum (μ := lam) Finset.univ
    fun j (_ : j ∈ Finset.univ) => (hint N i j).const_mul (M i j)
  simp only [← e1, ← e2]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint M i j).mul_const (N i j),
    ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hint N i j).const_mul (M i j)]
  exact integral_congr_ae (ae_of_all _ fun y => sum_conj_mul_comm (hG y) M N)

/-- **The weak recovery threshold** (Lemma 4.2.2). With `T M = 𝔼 [G M G]`, the uninformed fixed
point of state evolution is stable if `α ‖T‖ < 1` and unstable if `α ‖T‖ > 1`, along a positive
semidefinite direction. Hence the critical sample ratio is `α_c = 1 / ‖T‖`. -/
theorem stability_stateEvolution {α : ℝ} (hα : 0 ≤ α) :
    ∃ T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ,
      (∀ M i j, T M i j = ∫ y, ((𝒞[ν y] - 1) * M * (𝒞[ν y] - 1)) i j ∂lam) ∧
      (α * ‖T‖ₒ < 1 → ∀ᶠ M in 𝓝[𝒮] 0,
        Tendsto (fun n => (fun M => ℱ[lam, ν, α, M])^[n] M) atTop (𝓝 0)) ∧
      (1 < α * ‖T‖ₒ → ∃ P : Matrix ι ι ℝ, P.PosSemidef ∧ ‖P‖ = 1 ∧
        ∃ U ∈ 𝓝 (0 : Matrix ι ι ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ε • P ∈ U →
          ∃ n, (fun M => ℱ[lam, ν, α, M])^[n] (ε • P) ∉ U) := by
  obtain ⟨T, hT, hd, h00⟩ := hasFDerivWithinAt_stateEvolution lam ν hjoint h0 α
  have hmaps := mapsTo_stateEvolution lam ν hjoint hα
  have hsmul {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E →L[ℝ] E) :
      ‖α • f‖ = α * ‖f‖ := by rw [norm_smul, Real.norm_of_nonneg hα]
  have hnorm : ‖α • T‖ₒ = α * ‖T‖ₒ := hsmul T
  refine ⟨T, hT, fun h => hd.eventually_tendsto_iterate hmaps h00 (hnorm ▸ h), fun h => ?_⟩
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    have hT0 : T = 0 := Subsingleton.elim _ _
    have hz : ‖(0 : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ)‖ₒ = 0 := ContinuousLinearMap.opNorm_zero
    rw [hT0, hz, mul_zero] at h
    linarith
  obtain ⟨P, hP, hP1, hPT⟩ := exists_posSemidef_attaining_norm lam ν hjoint hT
  have hsym : ((α • T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ) :
      Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ).IsSymmetric :=
    (isSymmetric_stability_operator lam ν hjoint hT).smul (conj_trivial α)
  obtain ⟨U, hU, hesc⟩ := hd.exists_nhds_forall_exists_iterate_notMem_of_isSymmetric hmaps h00
    hsym (hnorm.symm ▸ h)
  refine ⟨P, hP, hP1, U, hU, fun ε hε hmem => ?_⟩
  refine hesc _ ⟨smul_mem_overlaps hP hP1 hε, hmem⟩ (smul_ne_zero hε.1.ne' ?_) ?_
  · exact norm_ne_zero_iff.1 (hP1 ▸ one_ne_zero)
  · have h1 : ‖T (ε • P)‖ = ε * ‖T‖ₒ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hε.1.le, hPT]
    have h2 : ‖ε • P‖ = ε := by rw [norm_smul, Real.norm_of_nonneg hε.1.le, hP1, mul_one]
    rw [sub_zero]
    change ‖α • T (ε • P)‖ = ‖α • T‖ₒ * ‖ε • P‖
    rw [norm_smul, Real.norm_of_nonneg hα, h1, h2, hnorm]
    ring

end Derivative

end MultiIndex
