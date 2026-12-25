/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.ExpSq
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianContinuity
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianPiLinearForm
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.IdentDistrib

/-!
# The law of a Gaussian family depends only on its Gram matrix

A centered Gaussian vector is determined in law by its covariance matrix
(`map_eq_of_integral_mul_eq`).  Linear forms `r ↦ a r ⬝ᵥ ξ` of i.i.d. standard Gaussians
`ξ ~ 𝒩(0,1)^K` are centered Gaussian with covariance `a r ⬝ᵥ a s`
(`hasGaussianLaw_dotProduct_family`), so any centered Gaussian family `X` with
`𝔼 X r X s = a r ⬝ᵥ a s` has the law of `r ↦ a r ⬝ᵥ ξ`:

* `ProbabilityTheory.map_toLp_dotProduct_pi_gaussianReal`: the law of `r ↦ a r ⬝ᵥ ξ` is
  `multivariateGaussian 0 (a r ⬝ᵥ a s)` and
  `map_toLp_dotProduct_pi_pi_gaussianReal` for the rows of a Gaussian matrix;
* `ProbabilityTheory.map_mulVec_multivariateGaussian`: `A g ~ 𝒩(A μ, A S Aᵀ)`;
* `ProbabilityTheory.tendsto_integral_dotProduct_pi_gaussianReal`: if the Gram matrices of the
  linear forms converge, then the laws of the linear forms converge weakly;
* `ProbabilityTheory.integral_comp_comp_eq_integral_multivariateGaussian`: for a subfamily
  `(X (j l))_l` of a centered Gaussian family, expectations are Gaussian integrals against
  `multivariateGaussian 0 (𝔼 X (j l) X (j l'))`;
* `ProbabilityTheory.identDistrib_dotProduct_family`: `X` and `r ↦ a r ⬝ᵥ ξ` are identically
  distributed, so integrals and integrability of measurable functions of them agree;
* `ProbabilityTheory.identDistrib_dotProduct_prod`: the same for two independent
  blocks `(u, v) ~ 𝒩(0,1)^{K₁} ⊗ 𝒩(0,1)^{K₂}` and `r ↦ a₁ r ⬝ᵥ u + a₂ r ⬝ᵥ v`, with Gram matrix
  `a₁ r ⬝ᵥ a₁ s + a₂ r ⬝ᵥ a₂ s`.
* `ProbabilityTheory.map_prod_add_gaussianReal`: for `X₁ ∼ 𝒩(m₁, v₁)` under `μ₁` and
  `X₂ ∼ 𝒩(m₂, v₂)` under `μ₂`, `X₁ ω.1 + X₂ ω.2 ∼ 𝒩(m₁ + m₂, v₁ + v₂)` under `μ₁ ⊗ μ₂`.
* `ProbabilityTheory.map_dotProduct_add_dotProduct_prod`: the single form
  `a₁ ⬝ᵥ u + a₂ ⬝ᵥ v` has law `𝒩(0, a₁ ⬝ᵥ a₁ + a₂ ⬝ᵥ a₂)`;
* `ProbabilityTheory.exists_measurePreserving_sqrt_mul_eq_dotProduct_inr`: a linear combination of
  variance `v > 0` is `√v` times one standard Gaussian, independent of the other coordinates.

This is how a Gaussian Hamiltonian is rewritten as a sum of independent Gaussian pieces *in law*
without any change of variables on the disorder
(see `SpinGlasses/Panchenko/AizenmanSimsStarr/AizenmanSimsStarr.lean`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction Matrix RealInnerProductSpace
open scoped Matrix

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

section Law

variable {A Ω Ω' : Type*} [Finite A] {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {P : Measure Ω} {Q : Measure Ω'}

/-- **Centered Gaussian vectors with the same second moments have the same law.** -/
theorem map_eq_of_integral_mul_eq {X : A → Ω → ℝ} {Y : A → Ω' → ℝ}
    (hX : HasGaussianLaw (fun ω a => X a ω) P) (hY : HasGaussianLaw (fun ω a => Y a ω) Q)
    (hX0 : ∀ a, ∫ ω, X a ω ∂P = 0) (hY0 : ∀ a, ∫ ω, Y a ω ∂Q = 0)
    (hcov : ∀ a b, ∫ ω, X a ω * X b ω ∂P = ∫ ω, Y a ω * Y b ω ∂Q) :
    P.map (fun ω a => X a ω) = Q.map (fun ω a => Y a ω) := by
  have := Fintype.ofFinite A
  classical
  have hP := hX.isProbabilityMeasure
  have hQ := hY.isProbabilityMeasure
  rw [map_eq_map_multivariateGaussian hX hX0, map_eq_map_multivariateGaussian hY hY0]
  congr 2
  ext a b
  simp only [Matrix.of_apply]
  rw [covariance_eq_sub (hX.eval a).memLp_two (hX.eval b).memLp_two,
    covariance_eq_sub (hY.eval a).memLp_two (hY.eval b).memLp_two, hX0, hY0]
  simpa using hcov a b

end Law

section Restrict

variable {ι κ : Type*} [Finite ι] {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Expectations of a subfamily of a centered Gaussian family are Gaussian integrals.**
For `j : κ → ι` and measurable `f`, valued in any real Banach space,
`𝔼 f ((X (j l))_l) = ∫ f d(multivariateGaussian 0 (𝔼 X (j l) X (j l')))`. -/
theorem integral_comp_comp_eq_integral_multivariateGaussian [Fintype κ] [DecidableEq κ]
    {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i => X i ω) P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0) (j : κ → ι)
    {f : (κ → ℝ) → E} (hf : Measurable f) :
    ∫ ω, f (fun l => X (j l) ω) ∂P =
      ∫ x : EuclideanSpace ℝ κ, f x.ofLp ∂(multivariateGaussian 0
        (Matrix.of fun l l' => ∫ ω, X (j l) ω * X (j l') ω ∂P)) := by
  have hY := hX.reindex j
  have hP := hX.isProbabilityMeasure
  have hmem : ∀ l, MemLp (fun ω => X (j l) ω) 2 P := fun l => (hY.eval l).memLp_two
  have hS : (Matrix.of fun l l' => cov[fun ω => X (j l) ω, fun ω => X (j l') ω; P]) =
      Matrix.of fun l l' => ∫ ω, X (j l) ω * X (j l') ω ∂P := by
    ext l l'
    simp only [Matrix.of_apply]
    rw [covariance_eq_sub (hmem l) (hmem l'), h0, h0, mul_zero, sub_zero]
    rfl
  have h := map_eq_map_multivariateGaussian hY fun l => h0 (j l)
  rw [hS] at h
  rw [← integral_map hY.aemeasurable hf.aestronglyMeasurable, h,
    integral_map (PiLp.continuous_ofLp 2 _).aemeasurable hf.aestronglyMeasurable]

end Restrict

section DotProduct

variable {A K : Type*} [Finite A] [Fintype K]

/-- **Linear forms of i.i.d. standard Gaussians form a Gaussian vector.** -/
theorem hasGaussianLaw_dotProduct_family (a : A → K → ℝ) :
    HasGaussianLaw (fun (ξ : K → ℝ) (r : A) => a r ⬝ᵥ ξ)
      (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have := Fintype.ofFinite A
  exact IsGaussian.hasGaussianLaw_id.map_fun (Matrix.of a).mulVecLin.toContinuousLinearMap

/-- **The law of the linear forms `r ↦ a r ⬝ᵥ ξ` of a standard Gaussian vector** is the centered
multivariate Gaussian with Gram matrix `a r ⬝ᵥ a s`. -/
theorem map_toLp_dotProduct_pi_gaussianReal [Fintype A] [DecidableEq A] (a : A → K → ℝ) :
    (Measure.pi fun _ : K => gaussianReal 0 1).map
        (fun ξ : K → ℝ => WithLp.toLp 2 (fun r => a r ⬝ᵥ ξ)) =
      multivariateGaussian (0 : EuclideanSpace ℝ A) (Matrix.of fun r s => a r ⬝ᵥ a s) := by
  have h := map_toLp_eq_multivariateGaussian (hasGaussianLaw_dotProduct_family a)
    (fun r => integral_dotProduct_pi_gaussianReal (a r))
  convert h using 3
  ext r s
  rw [covariance_eq_sub ((hasGaussianLaw_dotProduct_family a).eval r).memLp_two
    ((hasGaussianLaw_dotProduct_family a).eval s).memLp_two]
  simp only [Pi.mul_apply, integral_dotProduct_mul_dotProduct_pi_gaussianReal,
    integral_dotProduct_pi_gaussianReal, mul_zero, sub_zero]

/-- **Convergence in law of linear forms of standard Gaussians:** if the Gram matrices
`a n r ⬝ᵥ a n s` tend to `S`, then the laws of `r ↦ a n r ⬝ᵥ ξ` tend weakly to
`multivariateGaussian 0 S`. The number of Gaussians may depend on `n`. -/
theorem tendsto_integral_dotProduct_pi_gaussianReal {A γ E : Type*} [Fintype A] [DecidableEq A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : γ → Type*} [∀ n, Fintype (K n)] {l : Filter γ}
    {a : ∀ n, A → K n → ℝ} {S : Matrix A A ℝ} (hS : S.PosSemidef)
    (h : Tendsto (fun n => Matrix.of fun r s => a n r ⬝ᵥ a n s) l (𝓝 S))
    (F : EuclideanSpace ℝ A →ᵇ E) :
    Tendsto (fun n => ∫ ξ, F (WithLp.toLp 2 fun r => a n r ⬝ᵥ ξ)
        ∂(Measure.pi fun _ : K n => gaussianReal 0 1)) l
      (𝓝 (∫ x, F x ∂(multivariateGaussian 0 S))) := by
  have hpsd (n : γ) : (Matrix.of fun r s => a n r ⬝ᵥ a n s).PosSemidef := by
    have := Matrix.posSemidef_self_mul_conjTranspose (Matrix.of (a n))
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hlim := (continuousOn_integral_multivariateGaussian_of_bcf F S hS).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall hpsd⟩)
  refine hlim.congr fun n => ?_
  have hm : Measurable fun ξ : K n → ℝ => WithLp.toLp 2 fun r => a n r ⬝ᵥ ξ :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun r => by
      simp only [dotProduct]; fun_prop)).measurable
  rw [Function.comp_apply, ← map_toLp_dotProduct_pi_gaussianReal,
    integral_map hm.aemeasurable F.continuous.aestronglyMeasurable]

/-- **Linear images of Gaussian vectors:** if `g ~ 𝒩(μ, S)` then `A g ~ 𝒩(A μ, A S Aᵀ)`. -/
theorem map_mulVec_multivariateGaussian {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (A : Matrix κ ι ℝ) :
    Measure.map (fun x : EuclideanSpace ℝ ι => WithLp.toLp 2 (A *ᵥ x.ofLp))
        (multivariateGaussian μ S) =
      multivariateGaussian (WithLp.toLp 2 (A *ᵥ μ.ofLp)) (A * S * Aᵀ) := by
  have hAST : (A * S * Aᵀ).PosSemidef := by simpa using hS.mul_mul_conjTranspose_same A
  set F := fun x : EuclideanSpace ℝ ι => WithLp.toLp 2 (A *ᵥ x.ofLp) with hF_def
  have hF_cont : Continuous F :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (PiLp.continuous_apply 2 _ j))
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map hF_cont.measurable.aemeasurable (by fun_prop)]
  have h_inner : ∀ x : EuclideanSpace ℝ ι, ⟪F x, t⟫ = x.ofLp ⬝ᵥ (Aᵀ *ᵥ t.ofLp) := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm]
  simp_rw [h_inner]
  have h_as_charFun : (∫ x : EuclideanSpace ℝ ι,
      Complex.exp ((x.ofLp ⬝ᵥ (Aᵀ *ᵥ t.ofLp) : ℝ) * Complex.I) ∂(multivariateGaussian μ S)) =
      charFun (multivariateGaussian μ S) (WithLp.toLp 2 (Aᵀ *ᵥ t.ofLp)) := by
    rw [charFun_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h_as_charFun, charFun_multivariateGaussian hS, charFun_multivariateGaussian hAST]
  have h_mean : ⟪(WithLp.toLp 2 (Aᵀ *ᵥ t.ofLp) : EuclideanSpace ℝ ι), μ⟫ =
      ⟪t, (WithLp.toLp 2 (A *ᵥ μ.ofLp) : EuclideanSpace ℝ κ)⟫ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h_quad : (Aᵀ *ᵥ t.ofLp) ⬝ᵥ S *ᵥ (Aᵀ *ᵥ t.ofLp) = t.ofLp ⬝ᵥ (A * S * Aᵀ) *ᵥ t.ofLp := by
    conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rw [h_mean, h_quad]

/-- **A matrix with i.i.d. standard Gaussian entries applied to a family of vectors:** the rows
`i ↦ (r ↦ a r ⬝ᵥ W i)` are i.i.d. Gaussian vectors with the Gram matrix of `a`. -/
theorem map_toLp_dotProduct_pi_pi_gaussianReal {ρ A K : Type*} [Fintype ρ] [Fintype A]
    [DecidableEq A] [Fintype K] (a : A → K → ℝ) :
    (Measure.pi fun _ : ρ => Measure.pi fun _ : K => gaussianReal 0 1).map
        (fun W i => WithLp.toLp 2 (fun r => a r ⬝ᵥ W i)) =
      Measure.pi fun _ : ρ =>
        multivariateGaussian (0 : EuclideanSpace ℝ A) (Matrix.of fun r s => a r ⬝ᵥ a s) := by
  have hm : Measurable fun ξ : K → ℝ => WithLp.toLp 2 fun r => a r ⬝ᵥ ξ :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun r => by
      simp only [dotProduct]; fun_prop)).measurable
  have : IsProbabilityMeasure ((Measure.pi fun _ : K => gaussianReal 0 1).map
      fun ξ => WithLp.toLp 2 fun r => a r ⬝ᵥ ξ) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [← map_toLp_dotProduct_pi_gaussianReal a]
  exact Measure.pi_map_pi fun _ => hm.aemeasurable

/-- **The law of one linear form:** `a ⬝ᵥ ξ ∼ 𝒩(0, a ⬝ᵥ a)` for `ξ` a vector of i.i.d. standard
Gaussians. -/
theorem map_dotProduct_pi_gaussianReal (a : K → ℝ) :
    Measure.map (fun ξ : K → ℝ => a ⬝ᵥ ξ) (Measure.pi fun _ : K => gaussianReal 0 1) =
      gaussianReal 0 (a ⬝ᵥ a).toNNReal := by
  simpa only [dotProduct, ← sq] using map_pi_gaussianReal_sum_mul a

/-- A unit vector paired with i.i.d. standard Gaussians is a standard Gaussian. -/
theorem map_dotProduct_pi_gaussianReal_of_dotProduct_self {a : K → ℝ} (ha : a ⬝ᵥ a = 1) :
    Measure.map (fun ξ : K → ℝ => a ⬝ᵥ ξ) (Measure.pi fun _ : K => gaussianReal 0 1) =
      gaussianReal 0 1 := by
  rw [map_dotProduct_pi_gaussianReal, ha]
  simp

/-- A multivariate Gaussian with constant covariance `σ²` has all coordinates equal to `σ Z`. -/
theorem multivariateGaussian_const_sq {A : Type*} [Fintype A] [DecidableEq A] (σ : ℝ) :
    multivariateGaussian (0 : EuclideanSpace ℝ A) (Matrix.of fun _ _ => σ ^ 2) =
      (gaussianReal 0 1).map fun z => WithLp.toLp 2 fun _ => σ * z := by
  have hS : (Matrix.of fun _ _ : A => σ ^ 2) =
      Matrix.of fun _ _ : A => (fun _ : Unit => σ) ⬝ᵥ fun _ => σ := by simp [dotProduct, sq]
  have h := (measurePreserving_eval (fun _ : Unit => gaussianReal 0 1) ()).map_eq
  have hm : Measurable fun z : ℝ => WithLp.toLp 2 fun _ : A => σ * z :=
    (PiLp.continuous_toLp 2 _).measurable.comp (by fun_prop)
  rw [hS, ← map_toLp_dotProduct_pi_gaussianReal]
  conv_rhs => rw [← h]
  rw [Measure.map_map hm (measurable_pi_apply ())]
  simp [dotProduct, Function.comp_def]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Against a product with a multivariate Gaussian of constant covariance `σ²`, all the Gaussian
coordinates may be replaced by one `σ Z`. -/
theorem integral_prod_multivariateGaussian_const_sq {S A : Type*} [MeasurableSpace S] [Fintype A]
    [DecidableEq A] (ρ : Measure S) (σ : ℝ) {F : S × EuclideanSpace ℝ A → ℝ}
    (hF : Measurable F) :
    ∫ q, F q ∂ρ.prod (multivariateGaussian 0 (Matrix.of fun _ _ => σ ^ 2)) =
      ∫ q, F (q.1, WithLp.toLp 2 fun _ => σ * q.2) ∂ρ.prod (gaussianReal 0 1) := by
  have hm : Measurable fun z : ℝ => (WithLp.toLp 2 fun _ : A => σ * z) :=
    (PiLp.continuous_toLp 2 _).measurable.comp (by fun_prop)
  have h := Measure.map_prod_map ρ (gaussianReal 0 1) measurable_id hm
  rw [Measure.map_id] at h
  rw [multivariateGaussian_const_sq, h,
    integral_map (measurable_id.prodMap hm).aemeasurable hF.aestronglyMeasurable]
  rfl

/-- **Gram transfer.**  If `X` is a centered Gaussian family with `𝔼 X r X s = a r ⬝ᵥ a s`, then
it has the law of the linear forms `r ↦ a r ⬝ᵥ ξ` of i.i.d. standard Gaussians.  Composing with a
measurable `f` (`IdentDistrib.comp`) gives equality of the integrals and equivalence of the
integrability of `f X` and `f (r ↦ a r ⬝ᵥ ξ)`. -/
theorem identDistrib_dotProduct_family {X : A → Ω → ℝ} (a : A → K → ℝ)
    (hX : HasGaussianLaw (fun ω r => X r ω) P) (hX0 : ∀ r, ∫ ω, X r ω ∂P = 0)
    (hcov : ∀ r s, ∫ ω, X r ω * X s ω ∂P = a r ⬝ᵥ a s) :
    IdentDistrib (fun ω r => X r ω) (fun (ξ : K → ℝ) r => a r ⬝ᵥ ξ) P
      (Measure.pi fun _ : K => gaussianReal 0 1) where
  aemeasurable_fst := hX.aemeasurable
  aemeasurable_snd := (hasGaussianLaw_dotProduct_family a).aemeasurable
  map_eq := map_eq_of_integral_mul_eq (Y := fun r ξ => a r ⬝ᵥ ξ) hX
    (hasGaussianLaw_dotProduct_family a) hX0 (fun _ => integral_dotProduct_pi_gaussianReal _)
    fun r s => (hcov r s).trans (integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _).symm

end DotProduct

section Prod

variable {A K₁ K₂ : Type*} [Finite A] [Fintype K₁] [Fintype K₂] {Ω : Type*}
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A linear form of a pair of independent blocks of i.i.d. standard Gaussians is the linear form
of the combined block. -/
private lemma sumElim_dotProduct_comp (a₁ : K₁ → ℝ) (a₂ : K₂ → ℝ) (ξ : K₁ ⊕ K₂ → ℝ) :
    Sum.elim a₁ a₂ ⬝ᵥ ξ = a₁ ⬝ᵥ (ξ ∘ Sum.inl) + a₂ ⬝ᵥ (ξ ∘ Sum.inr) := by
  simp [dotProduct, Fintype.sum_sum_type]

omit [Finite A] in
/-- Linear forms of a pair of blocks are measurable. -/
theorem measurable_dotProduct_prod (a₁ : A → K₁ → ℝ) (a₂ : A → K₂ → ℝ) :
    Measurable fun (q : (K₁ → ℝ) × (K₂ → ℝ)) (r : A) => a₁ r ⬝ᵥ q.1 + a₂ r ⬝ᵥ q.2 := by
  refine measurable_pi_iff.2 fun r => ?_
  simp only [dotProduct]
  fun_prop

/-- **Gram transfer, two independent blocks:** a centered Gaussian family `X` with
`𝔼 X r X s = a₁ r ⬝ᵥ a₁ s + a₂ r ⬝ᵥ a₂ s` has the law of
`r ↦ a₁ r ⬝ᵥ u + a₂ r ⬝ᵥ v` for independent `u ~ 𝒩(0,1)^{K₁}`, `v ~ 𝒩(0,1)^{K₂}`.  This is
`identDistrib_dotProduct_family` for the concatenated coefficient vectors. -/
theorem identDistrib_dotProduct_prod {X : A → Ω → ℝ} (a₁ : A → K₁ → ℝ) (a₂ : A → K₂ → ℝ)
    (hX : HasGaussianLaw (fun ω r => X r ω) P) (hX0 : ∀ r, ∫ ω, X r ω ∂P = 0)
    (hcov : ∀ r s, ∫ ω, X r ω * X s ω ∂P = a₁ r ⬝ᵥ a₁ s + a₂ r ⬝ᵥ a₂ s) :
    IdentDistrib (fun ω r => X r ω)
      (fun (q : (K₁ → ℝ) × (K₂ → ℝ)) r => a₁ r ⬝ᵥ q.1 + a₂ r ⬝ᵥ q.2) P
      ((Measure.pi fun _ : K₁ => gaussianReal 0 1).prod
        (Measure.pi fun _ : K₂ => gaussianReal 0 1)) := by
  refine (identDistrib_dotProduct_family (fun r => Sum.elim (a₁ r) (a₂ r)) hX hX0 fun r s => by
    rw [hcov r s]; simp [dotProduct, Fintype.sum_sum_type]).trans ?_
  have hmp := measurePreserving_sumPiEquivProdPi (fun _ : K₁ ⊕ K₂ => gaussianReal 0 1)
  have hm := measurable_dotProduct_prod a₁ a₂
  refine ⟨(hasGaussianLaw_dotProduct_family fun r => Sum.elim (a₁ r) (a₂ r)).aemeasurable,
    hm.aemeasurable, ?_⟩
  rw [← hmp.map_eq, Measure.map_map hm hmp.measurable]
  congr 1
  funext ξ r
  exact sumElim_dotProduct_comp (a₁ r) (a₂ r) ξ

/-- **Independent Gaussians on a product space add.**  If `X₁` has law `𝒩(m₁, v₁)` under `μ₁`
and `X₂` has law `𝒩(m₂, v₂)` under `μ₂`, then `ω ↦ X₁ ω.1 + X₂ ω.2` has law
`𝒩(m₁ + m₂, v₁ + v₂)` under `μ₁ ⊗ μ₂`: its law is the convolution of the two laws. -/
theorem map_prod_add_gaussianReal {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂] {X₁ : Ω₁ → ℝ} {X₂ : Ω₂ → ℝ}
    {m₁ m₂ : ℝ} {v₁ v₂ : NNReal} (h₁ : HasLaw X₁ (gaussianReal m₁ v₁) μ₁)
    (h₂ : HasLaw X₂ (gaussianReal m₂ v₂) μ₂) :
    (μ₁.prod μ₂).map (fun ω => X₁ ω.1 + X₂ ω.2) = gaussianReal (m₁ + m₂) (v₁ + v₂) := by
  have hf : AEMeasurable (Prod.map X₁ X₂) (μ₁.prod μ₂) :=
    h₁.aemeasurable.comp_fst.prodMk h₂.aemeasurable.comp_snd
  have he : (fun ω : Ω₁ × Ω₂ => X₁ ω.1 + X₂ ω.2) =
      (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map X₁ X₂ := rfl
  rw [he, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hf,
    ← Measure.map_prod_map_of_aemeasurable μ₁ μ₂ h₁.aemeasurable h₂.aemeasurable, h₁.map_eq,
    h₂.map_eq]
  exact gaussianReal_conv_gaussianReal

/-- The sum `a₁ ⬝ ξ₁ + a₂ ⬝ ξ₂` of projections of two independent standard Gaussian vectors has
law `𝒩(0, a₁ ⬝ a₁ + a₂ ⬝ a₂)`. -/
theorem map_dotProduct_add_dotProduct_prod (a₁ : K₁ → ℝ) (a₂ : K₂ → ℝ) :
    ((Measure.pi fun _ : K₁ => gaussianReal 0 1).prod
        (Measure.pi fun _ : K₂ => gaussianReal 0 1)).map (fun q => a₁ ⬝ᵥ q.1 + a₂ ⬝ᵥ q.2) =
      gaussianReal 0 (a₁ ⬝ᵥ a₁ + a₂ ⬝ᵥ a₂).toNNReal := by
  have h₁ : HasLaw (fun ξ : K₁ → ℝ => a₁ ⬝ᵥ ξ) (gaussianReal 0 (a₁ ⬝ᵥ a₁).toNNReal)
      (Measure.pi fun _ : K₁ => gaussianReal 0 1) :=
    ⟨(by simp only [dotProduct]; fun_prop : Measurable _).aemeasurable,
      map_dotProduct_pi_gaussianReal a₁⟩
  have h₂ : HasLaw (fun ξ : K₂ → ℝ => a₂ ⬝ᵥ ξ) (gaussianReal 0 (a₂ ⬝ᵥ a₂).toNNReal)
      (Measure.pi fun _ : K₂ => gaussianReal 0 1) :=
    ⟨(by simp only [dotProduct]; fun_prop : Measurable _).aemeasurable,
      map_dotProduct_pi_gaussianReal a₂⟩
  have h0₁ : 0 ≤ a₁ ⬝ᵥ a₁ := Finset.sum_nonneg fun i _ => mul_self_nonneg (a₁ i)
  have h0₂ : 0 ≤ a₂ ⬝ᵥ a₂ := Finset.sum_nonneg fun i _ => mul_self_nonneg (a₂ i)
  rw [map_prod_add_gaussianReal h₁ h₂, add_zero, ← Real.toNNReal_add h0₁ h0₂]

/-- **Finite Gaussian two-block rotation.**  A coordinatewise linear combination of two
independent standard Gaussian vectors has the same law as a scaled standard Gaussian vector
when the squared coefficients agree.  This is stated entirely in terms of product Gaussian
measures, so it is reusable without an orthogonal-matrix wrapper. -/
theorem map_pi_gaussianReal_scale_eq_prod_linear_combo
    {ι : Type*} [Fintype ι] (a b c : ℝ) (h : c ^ 2 = a ^ 2 + b ^ 2) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (fun x i => c * x i) =
      ((Measure.pi fun _ : ι => gaussianReal 0 1).prod
        (Measure.pi fun _ : ι => gaussianReal 0 1)).map
          (fun q i => a * q.1 i + b * q.2 i) := by
  classical
  let δ : ι → ι → ℝ := fun i j => if i = j then 1 else 0
  let X : ι → (ι → ℝ) → ℝ := fun i ξ => (fun j => c * δ i j) ⬝ᵥ ξ
  have hX : HasGaussianLaw (fun ξ i => X i ξ)
      (Measure.pi fun _ : ι => gaussianReal 0 1) :=
    hasGaussianLaw_dotProduct_family (fun i j => c * δ i j)
  have hX0 : ∀ i, ∫ ξ, X i ξ ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 0 := by
    intro i
    exact integral_dotProduct_pi_gaussianReal _
  have hdot (d : ℝ) (i : ι) (x : ι → ℝ) :
      (fun k => d * δ i k) ⬝ᵥ x = d * x i := by
    simp [δ, dotProduct]
  have hcov : ∀ i j, ∫ ξ, X i ξ * X j ξ ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      (fun k => a * δ i k) ⬝ᵥ (fun k => a * δ j k) +
        (fun k => b * δ i k) ⬝ᵥ (fun k => b * δ j k) := by
    intro i j
    rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal]
    change (fun k => c * δ i k) ⬝ᵥ (fun k => c * δ j k) = _
    rw [hdot c i, hdot a i, hdot b i]
    by_cases hij : i = j
    · subst j
      simp [δ]
      simpa [pow_two] using h
    · have hji : j ≠ i := Ne.symm hij
      simp [δ, hji]
  have hmap := (identDistrib_dotProduct_prod (fun i k => a * δ i k) (fun i k => b * δ i k)
    hX hX0 hcov).map_eq
  simpa only [X, hdot] using hmap

/-- **Finite Gaussian two-block rotation, integral form.**  Any measurable observable, valued in
any real Banach space, of a scaled standard Gaussian vector has the same expectation after
replacing that vector by two independent standard Gaussian blocks with matching total variance. -/
theorem integral_pi_gaussianReal_scale_eq_prod_linear_combo
    {ι : Type*} [Fintype ι] (a b c : ℝ) (h : c ^ 2 = a ^ 2 + b ^ 2)
    {f : (ι → ℝ) → E} (hf : Measurable f) :
    ∫ x, f (fun i => c * x i) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∫ q, f (fun i => a * q.1 i + b * q.2 i)
        ∂((Measure.pi fun _ : ι => gaussianReal 0 1).prod
          (Measure.pi fun _ : ι => gaussianReal 0 1)) := by
  have hscale : Measurable (fun x : ι → ℝ => fun i => c * x i) :=
    measurable_pi_iff.2 fun i => measurable_const.mul (measurable_pi_apply i)
  have hcombo : Measurable (fun q : (ι → ℝ) × (ι → ℝ) =>
      fun i => a * q.1 i + b * q.2 i) :=
    measurable_pi_iff.2 fun i =>
      (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
        (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
  rw [← integral_map hscale.aemeasurable hf.aestronglyMeasurable,
    map_pi_gaussianReal_scale_eq_prod_linear_combo a b c h,
    integral_map hcombo.aemeasurable hf.aestronglyMeasurable]

end Prod

section Blocks

variable {ι K : Type*} [Fintype ι] [Fintype K]

/-- **Independent blocks of i.i.d. standard Gaussians give independent linear forms.**  For the
family `g : ι → K → ℝ` of i.i.d. standard Gaussian blocks and any coefficient vectors `a k`, the
forms `a k ⬝ᵥ g k` are independent. -/
theorem iIndepFun_dotProduct_pi_pi_gaussianReal (a : ι → K → ℝ) :
    iIndepFun (fun (k : ι) (g : ι → K → ℝ) => a k ⬝ᵥ g k)
      (Measure.pi fun _ : ι => Measure.pi fun _ : K => gaussianReal 0 1) :=
  iIndepFun_pi (X := fun k (x : K → ℝ) => a k ⬝ᵥ x)
    (μ := fun _ : ι => Measure.pi fun _ : K => gaussianReal 0 1)
    fun k => (by fun_prop : Measurable _).aemeasurable

/-- **Unit-norm linear forms of independent blocks are i.i.d. standard normal.**  If every
coefficient vector `a k` has `a k ⬝ᵥ a k = 1`, the forms `a k ⬝ᵥ g k` of i.i.d. standard Gaussian
blocks have the law `Measure.pi fun _ => gaussianReal 0 1`. -/
theorem map_dotProduct_pi_pi_gaussianReal_of_dotProduct_self {a : ι → K → ℝ}
    (ha : ∀ k, a k ⬝ᵥ a k = 1) :
    Measure.map (fun (g : ι → K → ℝ) (k : ι) => a k ⬝ᵥ g k)
        (Measure.pi fun _ : ι => Measure.pi fun _ : K => gaussianReal 0 1) =
      Measure.pi fun _ : ι => gaussianReal 0 1 := by
  rw [Measure.pi_map_pi (f := fun (k : ι) (x : K → ℝ) => a k ⬝ᵥ x)
    fun k => (by fun_prop : Measurable _).aemeasurable]
  simp only [map_dotProduct_pi_gaussianReal_of_dotProduct_self (ha _)]

end Blocks

section SumBlocks

variable {K : Type*} [Fintype K]

/-- Merging a block of standard Gaussians along a unit vector gives one standard Gaussian,
independent of the other block. This is the law identity between the original path and the
split path at each fixed time. -/
theorem measurePreserving_inl_dotProduct_inr {L : Type*} [Fintype L] {c : L → ℝ}
    (hc : c ⬝ᵥ c = 1) :
    MeasurePreserving (fun ω : K ⊕ L → ℝ => (fun k => ω (Sum.inl k), c ⬝ᵥ fun l => ω (Sum.inr l)))
      (Measure.pi fun _ : K ⊕ L => gaussianReal 0 1)
      ((Measure.pi fun _ : K => gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have h₁ := measurePreserving_sumPiEquivProdPi (fun _ : K ⊕ L => gaussianReal 0 1)
  have h₂ : MeasurePreserving (fun η : L → ℝ => c ⬝ᵥ η)
      (Measure.pi fun _ : L => gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨(Finset.measurable_sum _ fun l _ => (measurable_pi_apply l).const_mul _),
      map_dotProduct_pi_gaussianReal_of_dotProduct_self hc⟩
  exact ((MeasurePreserving.id _).prod h₂).comp h₁

/-- **A linear combination of independent standard Gaussians with variance `v > 0` is `√v` times one
standard Gaussian**, which is independent of a second block of coordinates. The new coordinates
`T ω` keep the block `K` and replace the block `L` by this one Gaussian. -/
theorem exists_measurePreserving_sqrt_mul_eq_dotProduct_inr {L : Type*} [Fintype L] {d : L → ℝ}
    {v : ℝ} (hv : 0 < v) (hd : d ⬝ᵥ d = v) :
    ∃ T : (K ⊕ L → ℝ) → (K ⊕ Unit → ℝ),
      MeasurePreserving T (Measure.pi fun _ : K ⊕ L => gaussianReal 0 1)
        (Measure.pi fun _ : K ⊕ Unit => gaussianReal 0 1) ∧
      (∀ ω k, T ω (Sum.inl k) = ω (Sum.inl k)) ∧
      ∀ ω, Real.sqrt v * T ω (Sum.inr ()) = d ⬝ᵥ fun l => ω (Sum.inr l) := by
  have hv' : Real.sqrt v ≠ 0 := Real.sqrt_ne_zero'.2 hv
  have hc : ((Real.sqrt v)⁻¹ • d) ⬝ᵥ ((Real.sqrt v)⁻¹ • d) = 1 := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hd]
    field_simp
    exact (Real.sq_sqrt hv.le).symm
  have h₁ := measurePreserving_inl_dotProduct_inr (K := K) hc
  have h₂ := (MeasurePreserving.id (Measure.pi fun _ : K => gaussianReal 0 1)).prod
    ((measurePreserving_funUnique (gaussianReal 0 1) Unit).symm _)
  have h₃ := (measurePreserving_sumPiEquivProdPi (fun _ : K ⊕ Unit => gaussianReal 0 1)).symm
    (MeasurableEquiv.sumPiEquivProdPi fun _ : K ⊕ Unit => ℝ)
  refine ⟨_, h₃.comp (h₂.comp h₁), fun _ _ => rfl, fun ω => ?_⟩
  exact (congrArg (Real.sqrt v * ·) (smul_dotProduct _ d _)).trans (mul_inv_cancel_left₀ hv' _)

end SumBlocks

end ProbabilityTheory
