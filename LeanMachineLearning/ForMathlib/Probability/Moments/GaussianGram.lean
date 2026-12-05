/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianPiLinearForm
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianVector
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The law of a Gaussian family depends only on its Gram matrix

A centered Gaussian vector is determined in law by its covariance matrix
(`map_eq_of_integral_mul_eq`).  Linear forms `r ↦ a r ⬝ᵥ ξ` of i.i.d. standard Gaussians
`ξ ~ 𝒩(0,1)^K` are centered Gaussian with covariance `a r ⬝ᵥ a s`
(`hasGaussianLaw_dotProduct_family`), so any centered Gaussian family `X` with
`𝔼 X r X s = a r ⬝ᵥ a s` has the law of `r ↦ a r ⬝ᵥ ξ`:

* `ProbabilityTheory.map_toLp_dotProduct_pi_gaussianReal`: the law of `r ↦ a r ⬝ᵥ ξ` is
  `multivariateGaussian 0 (a r ⬝ᵥ a s)` (used by `NTK.stdGaussian_inner_family`);
* `ProbabilityTheory.integral_comp_comp_eq_integral_multivariateGaussian`: for a subfamily
  `(X (j l))_l` of a centered Gaussian family, expectations are Gaussian integrals against
  `multivariateGaussian 0 (𝔼 X (j l) X (j l'))`;
* `ProbabilityTheory.integral_comp_eq_integral_dotProduct`: for measurable `f`,
  `𝔼 f (X) = 𝔼 f (a ⬝ᵥ ξ)` (and the matching `integrable_comp_iff_dotProduct`);
* `ProbabilityTheory.integral_comp_eq_integral_dotProduct_prod`: the same for two independent
  blocks `(u, v) ~ 𝒩(0,1)^{K₁} ⊗ 𝒩(0,1)^{K₂}` and `r ↦ a₁ r ⬝ᵥ u + a₂ r ⬝ᵥ v`, with Gram matrix
  `a₁ r ⬝ᵥ a₁ s + a₂ r ⬝ᵥ a₂ s`.

This is how a Gaussian Hamiltonian is rewritten as a sum of independent Gaussian pieces *in law*
without any change of variables on the disorder
(see `SpinGlasses/Panchenko/AizenmanSimsStarr/AizenmanSimsStarr.lean`).
-/

@[expose] public section

open MeasureTheory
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

/-- **A subfamily of a Gaussian family is Gaussian:** `(X (j l))_l` for `j : κ → ι`. -/
theorem hasGaussianLaw_comp_index [Finite κ] {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω i => X i ω) P) (j : κ → ι) :
    HasGaussianLaw (fun ω l => X (j l) ω) P := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  exact hX.map_fun (LinearMap.funLeft ℝ ℝ j).toContinuousLinearMap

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
  have hY := hasGaussianLaw_comp_index hX j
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
  have := isGaussian_pi_gaussianReal (κ := K)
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

/-- **The law of one linear form:** `a ⬝ᵥ ξ ∼ 𝒩(0, a ⬝ᵥ a)` for `ξ` a vector of i.i.d. standard
Gaussians. -/
theorem map_dotProduct_pi_gaussianReal (a : K → ℝ) :
    Measure.map (fun ξ : K → ℝ => a ⬝ᵥ ξ) (Measure.pi fun _ : K => gaussianReal 0 1) =
      gaussianReal 0 (a ⬝ᵥ a).toNNReal := by
  have hG : HasGaussianLaw (fun ξ : K → ℝ => a ⬝ᵥ ξ) (Measure.pi fun _ : K => gaussianReal 0 1) :=
    HasGaussianLaw.eval (X := fun (_ : Unit) (ξ : K → ℝ) => a ⬝ᵥ ξ)
      (hasGaussianLaw_dotProduct_family (A := Unit) fun _ => a) ()
  have hv : Var[fun ξ : K → ℝ => a ⬝ᵥ ξ; Measure.pi fun _ : K => gaussianReal 0 1] = a ⬝ᵥ a := by
    rw [variance_of_integral_eq_zero hG.aemeasurable (integral_dotProduct_pi_gaussianReal a)]
    simpa [sq] using integral_dotProduct_mul_dotProduct_pi_gaussianReal a a
  rw [hG.map_eq_gaussianReal, integral_dotProduct_pi_gaussianReal, hv]

/-- A unit vector paired with i.i.d. standard Gaussians is a standard Gaussian. -/
theorem map_dotProduct_pi_gaussianReal_of_dotProduct_self {a : K → ℝ} (ha : a ⬝ᵥ a = 1) :
    Measure.map (fun ξ : K → ℝ => a ⬝ᵥ ξ) (Measure.pi fun _ : K => gaussianReal 0 1) =
      gaussianReal 0 1 := by
  rw [map_dotProduct_pi_gaussianReal, ha]
  simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Gram transfer.**  If `X` is a centered Gaussian family with `𝔼 X r X s = a r ⬝ᵥ a s`, then
it has the law of the linear forms `r ↦ a r ⬝ᵥ ξ` of i.i.d. standard Gaussians. -/
theorem map_eq_map_dotProduct_family {X : A → Ω → ℝ} (a : A → K → ℝ)
    (hX : HasGaussianLaw (fun ω r => X r ω) P) (hX0 : ∀ r, ∫ ω, X r ω ∂P = 0)
    (hcov : ∀ r s, ∫ ω, X r ω * X s ω ∂P = a r ⬝ᵥ a s) :
    P.map (fun ω r => X r ω) =
      (Measure.pi fun _ : K => gaussianReal 0 1).map (fun ξ r => a r ⬝ᵥ ξ) :=
  map_eq_of_integral_mul_eq (Y := fun r ξ => a r ⬝ᵥ ξ) hX (hasGaussianLaw_dotProduct_family a)
    hX0 (fun _ => integral_dotProduct_pi_gaussianReal _)
    fun r s => (hcov r s).trans (integral_dotProduct_mul_dotProduct_pi_gaussianReal _ _).symm

/-- **Gram transfer, integrals:** for measurable `f`, valued in any real Banach space,
`𝔼 f (X) = 𝔼 f (r ↦ a r ⬝ᵥ ξ)` whenever `X` is a centered Gaussian family with Gram matrix
`a r ⬝ᵥ a s`. -/
theorem integral_comp_eq_integral_dotProduct {X : A → Ω → ℝ} (a : A → K → ℝ)
    (hX : HasGaussianLaw (fun ω r => X r ω) P) (hX0 : ∀ r, ∫ ω, X r ω ∂P = 0)
    (hcov : ∀ r s, ∫ ω, X r ω * X s ω ∂P = a r ⬝ᵥ a s) {f : (A → ℝ) → E} (hf : Measurable f) :
    ∫ ω, f (fun r => X r ω) ∂P =
      ∫ ξ, f (fun r => a r ⬝ᵥ ξ) ∂(Measure.pi fun _ : K => gaussianReal 0 1) := by
  have h := map_eq_map_dotProduct_family a hX hX0 hcov
  have h1 := integral_map hX.aemeasurable hf.aestronglyMeasurable
  rw [← h1, h, integral_map (hasGaussianLaw_dotProduct_family a).aemeasurable
    hf.aestronglyMeasurable]

omit [NormedSpace ℝ E] in
/-- **Gram transfer, integrability**, for `f` valued in any second-countable normed group. -/
theorem integrable_comp_iff_dotProduct {X : A → Ω → ℝ} (a : A → K → ℝ)
    (hX : HasGaussianLaw (fun ω r => X r ω) P) (hX0 : ∀ r, ∫ ω, X r ω ∂P = 0)
    (hcov : ∀ r s, ∫ ω, X r ω * X s ω ∂P = a r ⬝ᵥ a s) {f : (A → ℝ) → E} (hf : Measurable f) :
    Integrable (fun ω => f (fun r => X r ω)) P ↔
      Integrable (fun ξ => f (fun r => a r ⬝ᵥ ξ)) (Measure.pi fun _ : K => gaussianReal 0 1) := by
  have h := map_eq_map_dotProduct_family a hX hX0 hcov
  have h1 := integrable_map_measure (g := f) hf.aestronglyMeasurable hX.aemeasurable
  have h2 := integrable_map_measure (g := f) hf.aestronglyMeasurable
    (hasGaussianLaw_dotProduct_family a).aemeasurable
  rw [h] at h1
  exact h1.symm.trans h2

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
`r ↦ a₁ r ⬝ᵥ u + a₂ r ⬝ᵥ v` for independent `u ~ 𝒩(0,1)^{K₁}`, `v ~ 𝒩(0,1)^{K₂}`. -/
theorem map_eq_map_dotProduct_prod {X : A → Ω → ℝ} (a₁ : A → K₁ → ℝ) (a₂ : A → K₂ → ℝ)
    (hX : HasGaussianLaw (fun ω r => X r ω) P) (hX0 : ∀ r, ∫ ω, X r ω ∂P = 0)
    (hcov : ∀ r s, ∫ ω, X r ω * X s ω ∂P = a₁ r ⬝ᵥ a₁ s + a₂ r ⬝ᵥ a₂ s) :
    P.map (fun ω r => X r ω) =
      ((Measure.pi fun _ : K₁ => gaussianReal 0 1).prod
        (Measure.pi fun _ : K₂ => gaussianReal 0 1)).map
          (fun q r => a₁ r ⬝ᵥ q.1 + a₂ r ⬝ᵥ q.2) := by
  rw [map_eq_map_dotProduct_family (fun r => Sum.elim (a₁ r) (a₂ r)) hX hX0
    (fun r s => by
      rw [hcov r s]
      simp [dotProduct, Fintype.sum_sum_type])]
  have hmp := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : K₁ ⊕ K₂ => ℝ) (fun _ => gaussianReal 0 1)
  have hg : Measurable fun (ξ : K₁ ⊕ K₂ → ℝ) (r : A) => Sum.elim (a₁ r) (a₂ r) ⬝ᵥ ξ := by
    refine measurable_pi_iff.2 fun r => ?_
    simp only [dotProduct]
    fun_prop
  rw [← hmp.map_eq, Measure.map_map hg (MeasurableEquiv.measurable _)]
  congr 1
  funext ξ r
  simp only [Function.comp_apply, sumElim_dotProduct_comp]
  rfl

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
  have hmap := map_eq_map_dotProduct_prod (fun i k => a * δ i k) (fun i k => b * δ i k)
    hX hX0 hcov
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

/-- **Gram transfer, integrals, two independent blocks:** for measurable `f`, valued in any real
Banach space, `𝔼 f (X) = 𝔼 f (r ↦ a₁ r ⬝ᵥ u + a₂ r ⬝ᵥ v)`. -/
theorem integral_comp_eq_integral_dotProduct_prod {X : A → Ω → ℝ} (a₁ : A → K₁ → ℝ)
    (a₂ : A → K₂ → ℝ) (hX : HasGaussianLaw (fun ω r => X r ω) P)
    (hX0 : ∀ r, ∫ ω, X r ω ∂P = 0)
    (hcov : ∀ r s, ∫ ω, X r ω * X s ω ∂P = a₁ r ⬝ᵥ a₁ s + a₂ r ⬝ᵥ a₂ s) {f : (A → ℝ) → E}
    (hf : Measurable f) :
    ∫ ω, f (fun r => X r ω) ∂P =
      ∫ q, f (fun r => a₁ r ⬝ᵥ q.1 + a₂ r ⬝ᵥ q.2)
        ∂((Measure.pi fun _ : K₁ => gaussianReal 0 1).prod
          (Measure.pi fun _ : K₂ => gaussianReal 0 1)) := by
  rw [← integral_map hX.aemeasurable hf.aestronglyMeasurable,
    map_eq_map_dotProduct_prod a₁ a₂ hX hX0 hcov,
    integral_map (measurable_dotProduct_prod a₁ a₂).aemeasurable hf.aestronglyMeasurable]

omit [NormedSpace ℝ E] in
/-- **Gram transfer, integrability, two independent blocks**, for `f` valued in any
second-countable normed group. -/
theorem integrable_comp_iff_dotProduct_prod {X : A → Ω → ℝ} (a₁ : A → K₁ → ℝ)
    (a₂ : A → K₂ → ℝ) (hX : HasGaussianLaw (fun ω r => X r ω) P)
    (hX0 : ∀ r, ∫ ω, X r ω ∂P = 0)
    (hcov : ∀ r s, ∫ ω, X r ω * X s ω ∂P = a₁ r ⬝ᵥ a₁ s + a₂ r ⬝ᵥ a₂ s) {f : (A → ℝ) → E}
    (hf : Measurable f) :
    Integrable (fun ω => f (fun r => X r ω)) P ↔
      Integrable (fun q => f (fun r => a₁ r ⬝ᵥ q.1 + a₂ r ⬝ᵥ q.2))
        ((Measure.pi fun _ : K₁ => gaussianReal 0 1).prod
          (Measure.pi fun _ : K₂ => gaussianReal 0 1)) := by
  have h1 := integrable_map_measure (g := f) hf.aestronglyMeasurable hX.aemeasurable
  have h2 := integrable_map_measure (g := f)
    (μ := (Measure.pi fun _ : K₁ => gaussianReal 0 1).prod
      (Measure.pi fun _ : K₂ => gaussianReal 0 1)) hf.aestronglyMeasurable
    (measurable_dotProduct_prod a₁ a₂).aemeasurable
  rw [map_eq_map_dotProduct_prod a₁ a₂ hX hX0 hcov] at h1
  exact h1.symm.trans h2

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

end SumBlocks

end ProbabilityTheory
