/-
Copyright (c) 2027 Anh H. Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh H. Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.GammaProductTilt
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProductVector
public import
  LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.DesignMixtureZeroTemperature

/-!
# The zero-temperature posterior of a linear model with a product-of-averages scale

The weight vector is `√R • g`, with `g` standard Gaussian and `R = ∏ ℓ, x ℓ` a product of
independent gamma variables of shape and rate `n ℓ / 2` (the law of `χ² (n ℓ) / n ℓ`). This is the
law of the end-to-end weights of a deep linear network with Gaussian layers of widths `n ℓ`.

## Main results

* `ProbabilityTheory.tendsto_posteriorSecondMoment_productScale`: at zero temperature the posterior
  second moments are those of the minimum norm interpolator plus the residual covariance times the
  mean of `R` weighted by `R ^ (-p / 2) exp (-p s / (2 R))`, where `p` is the number of examples
  and `s = yᵀ (X Xᵀ)⁻¹ y / p`.
* `ProbabilityTheory.tendsto_posteriorSecondMoment_deepLinear`: the same for the end-to-end
  weights of a deep linear network with Gaussian layers.
* `ProbabilityTheory.tendsto_evidenceMean_of_widths`: as `p` and the widths grow proportionally,
  that mean tends to the root of `R = ∏ ℓ, (1 + (σ / R - 1) / α ℓ)`.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural
  networks*, PhD thesis, Harvard University, 2024, Proposition 13.1.1 (replica method).
-/

@[expose] public section

open Filter Topology Real MeasureTheory Matrix Set
open scoped Matrix Kronecker

namespace ProbabilityTheory

variable {κ p q n : Type*} [Fintype κ] [Fintype p] [DecidableEq p] [Finite q] [Fintype n]
  [DecidableEq n] {X : Matrix p n ℝ} {X' : Matrix q n ℝ} {b : κ → ℝ}

/-- The law of the independent averages. -/
local notation "Γ[" b "]" => (Measure.pi fun ℓ => gammaMeasure (b ℓ) (b ℓ))

/-- The Gaussian evidence of the scale `R`, with the number of examples `P`. -/
local notation "ω[" P ", " s ", " R "]" =>
  (R ^ (-((P : ℝ) / 2)) * Real.exp (-((P : ℝ) * s / (2 * R))))

private lemma integrable_prod_pi_gammaMeasure (hb : ∀ ℓ, 0 < b ℓ) :
    Integrable (fun x : κ → ℝ => ∏ ℓ, x ℓ) Γ[b] := by
  have := fun ℓ => isProbabilityMeasure_gammaMeasure (hb ℓ) (hb ℓ)
  refine Integrable.fintype_prod (f := fun _ : κ => fun x : ℝ => x) fun ℓ => ?_
  refine ((TauCeti.Probability.integrable_rpow_gammaMeasure_iff (hb ℓ) (hb ℓ) 1).2
    (by linarith [hb ℓ])).congr (.of_forall fun x => rpow_one x)

private lemma ae_prod_pos_pi_gammaMeasure (hb : ∀ ℓ, 0 < b ℓ) :
    ∀ᵐ x ∂Γ[b], 0 < ∏ ℓ, x ℓ := by
  have := fun ℓ => isProbabilityMeasure_gammaMeasure (hb ℓ) (hb ℓ)
  have h : ∀ᵐ x ∂Γ[b], ∀ ℓ, 0 < x ℓ := eventually_all.2 fun ℓ =>
    (measurePreserving_eval _ ℓ).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_gammaMeasure (b ℓ) (b ℓ))
  exact h.mono fun x hx => Finset.prod_pos fun ℓ _ => hx ℓ

omit [DecidableEq n] in
/-- The matrix evidence of the scalar design is the scalar evidence, up to a constant. -/
private lemma evidence_kronecker_scalar (hG : (X * Xᵀ).PosDef) (y : p → ℝ) {R : ℝ} (hR : 0 < R) :
    (√((X * Xᵀ) ⊗ₖ (Matrix.of fun _ _ : Unit => R)).det)⁻¹ *
        exp (-((fun k : p × Unit => y k.1) ⬝ᵥ ((X * Xᵀ) ⊗ₖ (Matrix.of fun _ _ : Unit => R))⁻¹ *ᵥ
          fun k : p × Unit => y k.1) / 2) =
      (√(X * Xᵀ).det)⁻¹ *
        ω[Fintype.card p, y ⬝ᵥ (X * Xᵀ)⁻¹ *ᵥ y / Fintype.card p, R] := by
  have hS : (Matrix.of fun _ _ : Unit => R) = R • (1 : Matrix Unit Unit ℝ) := by
    ext i j
    simp
  have hdet : ((X * Xᵀ) ⊗ₖ (Matrix.of fun _ _ : Unit => R)).det =
      (X * Xᵀ).det * R ^ Fintype.card p := by
    rw [det_kronecker, hS, det_smul, det_one]
    simp
  have hinv : ((X * Xᵀ) ⊗ₖ (Matrix.of fun _ _ : Unit => R))⁻¹ =
      (X * Xᵀ)⁻¹ ⊗ₖ (Matrix.of fun _ _ : Unit => R⁻¹) := by
    rw [inv_kronecker]
    congr 1
    refine inv_eq_right_inv ?_
    ext i j
    simp [Matrix.mul_apply, hR.ne']
  have hquad : (fun k : p × Unit => y k.1) ⬝ᵥ
      ((X * Xᵀ)⁻¹ ⊗ₖ (Matrix.of fun _ _ : Unit => R⁻¹)) *ᵥ (fun k : p × Unit => y k.1) =
        R⁻¹ * (y ⬝ᵥ (X * Xᵀ)⁻¹ *ᵥ y) := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, kroneckerMap_apply, of_apply,
      Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcard : (Fintype.card p : ℝ) * (y ⬝ᵥ (X * Xᵀ)⁻¹ *ᵥ y / Fintype.card p) =
      y ⬝ᵥ (X * Xᵀ)⁻¹ *ᵥ y := by
    rcases isEmpty_or_nonempty p with h | h
    · simp [dotProduct]
    · field_simp
  have hsqrt : √(R ^ Fintype.card p) = R ^ ((Fintype.card p : ℝ) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hR.le, mul_one_div]
  rw [hinv, hquad, hdet, sqrt_mul hG.det_pos.le, mul_inv, hsqrt, ← rpow_neg hR.le, hcard,
    mul_assoc]
  congr 3
  field_simp

omit [DecidableEq n] in
/-- A design `Z ⊗ Mᵀ` with a scalar `M` acts on the first index only. -/
private lemma kronecker_scalar_transpose_mulVec {r : Type*} (Z : Matrix r n ℝ) (c : ℝ)
    (w : n × Unit → ℝ) (a : r × Unit) :
    ((Z ⊗ₖ (Matrix.of fun _ _ : Unit => c)ᵀ) *ᵥ w) a = c * (Z *ᵥ fun k => w (k, ())) a.1 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, transpose_apply,
    of_apply, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [show (default : Unit) = () from rfl]
    ring

omit [DecidableEq n] in
/-- The evidence-weighted averages of the matrix model and of the scalar model agree. -/
private lemma integral_evidence_kronecker_scalar (hb : ∀ ℓ, 0 < b ℓ) (hG : (X * Xᵀ).PosDef)
    (y : p → ℝ) (h : (κ → ℝ) → ℝ) :
    (∫ x, (√((X * Xᵀ) ⊗ₖ ((Matrix.of fun _ _ : Unit => √(∏ ℓ, x ℓ))ᵀ *
          Matrix.of fun _ _ : Unit => √(∏ ℓ, x ℓ))).det)⁻¹ *
        exp (-((fun k : p × Unit => y k.1) ⬝ᵥ ((X * Xᵀ) ⊗ₖ
          ((Matrix.of fun _ _ : Unit => √(∏ ℓ, x ℓ))ᵀ *
            Matrix.of fun _ _ : Unit => √(∏ ℓ, x ℓ)))⁻¹ *ᵥ fun k : p × Unit => y k.1) / 2) *
        h x ∂Γ[b]) =
      (√(X * Xᵀ).det)⁻¹ * ∫ x, h x *
        ω[Fintype.card p, y ⬝ᵥ (X * Xᵀ)⁻¹ *ᵥ y / Fintype.card p, ∏ ℓ, x ℓ] ∂Γ[b] := by
  rw [← integral_const_mul]
  refine integral_congr_ae ((ae_prod_pos_pi_gammaMeasure hb).mono fun x hx => ?_)
  have hM : (Matrix.of fun _ _ : Unit => √(∏ ℓ, x ℓ))ᵀ *
      (Matrix.of fun _ _ : Unit => √(∏ ℓ, x ℓ)) = Matrix.of fun _ _ : Unit => ∏ ℓ, x ℓ := by
    ext i j
    simp [Matrix.mul_apply, mul_self_sqrt hx.le]
  simp only [hM]
  rw [evidence_kronecker_scalar hG y hx]
  ring

omit [DecidableEq p] [Finite q] [DecidableEq n] in
/-- The posterior moment of the matrix model with a `1 × 1` design factor is that of the scalar
model. -/
private lemma integral_tilted_kronecker_scalar {ν : Measure (κ → ℝ)} [SFinite ν] (y : p → ℝ)
    (i j : q) (β : ℝ) :
    (∫ z, ((X' ⊗ₖ (Matrix.of fun _ _ : Unit => √(∏ ℓ, z.1 ℓ))ᵀ) *ᵥ z.2.ofLp) (i, ()) *
          ((X' ⊗ₖ (Matrix.of fun _ _ : Unit => √(∏ ℓ, z.1 ℓ))ᵀ) *ᵥ z.2.ofLp) (j, ())
        ∂(ν.prod (stdGaussian (EuclideanSpace ℝ (n × Unit)))).tilted (fun z =>
          -(β / 2) * (((fun k : p × Unit => y k.1) -
              (X ⊗ₖ (Matrix.of fun _ _ : Unit => √(∏ ℓ, z.1 ℓ))ᵀ) *ᵥ z.2.ofLp) ⬝ᵥ
            ((fun k : p × Unit => y k.1) -
              (X ⊗ₖ (Matrix.of fun _ _ : Unit => √(∏ ℓ, z.1 ℓ))ᵀ) *ᵥ z.2.ofLp)))) =
      ∫ z, √(∏ ℓ, z.1 ℓ) * (X' *ᵥ z.2.ofLp) i * (√(∏ ℓ, z.1 ℓ) * (X' *ᵥ z.2.ofLp) j)
        ∂(ν.prod (stdGaussian (EuclideanSpace ℝ n))).tilted (fun z =>
          -(β / 2) * ((y - √(∏ ℓ, z.1 ℓ) • X *ᵥ z.2.ofLp) ⬝ᵥ
            (y - √(∏ ℓ, z.1 ℓ) • X *ᵥ z.2.ofLp))) := by
  classical
  set e : EuclideanSpace ℝ (n × Unit) ≃ₗᵢ[ℝ] EuclideanSpace ℝ n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.prodPUnit n) with he
  have hmp : MeasurePreserving (Prod.map id e.toHomeomorph.toMeasurableEquiv)
      (ν.prod (stdGaussian (EuclideanSpace ℝ (n × Unit))))
      (ν.prod (stdGaussian (EuclideanSpace ℝ n))) :=
    (MeasurePreserving.id _).prod ⟨e.continuous.measurable, stdGaussian_map e⟩
  have hew (w : EuclideanSpace ℝ (n × Unit)) : (e w).ofLp = fun k => w (k, ()) := by
    funext k
    simp [he, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  have hemb : MeasurableEmbedding (Prod.map (id : (κ → ℝ) → κ → ℝ) e) :=
    (MeasurableEquiv.prodCongr (.refl _) e.toHomeomorph.toMeasurableEquiv).measurableEmbedding
  rw [integral_tilted, integral_tilted]
  have key (F : (κ → ℝ) × EuclideanSpace ℝ n → ℝ) :
      (∫ z, F z ∂ν.prod (stdGaussian (EuclideanSpace ℝ n))) =
        ∫ z, F (z.1, e z.2) ∂ν.prod (stdGaussian (EuclideanSpace ℝ (n × Unit))) :=
    (MeasurePreserving.integral_comp (f := Prod.map id e) hmp hemb F).symm
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  rw [key, key]
  have hexp (z : (κ → ℝ) × EuclideanSpace ℝ (n × Unit)) :
      ((fun k : p × Unit => y k.1) -
            (X ⊗ₖ (Matrix.of fun _ _ : Unit => √(∏ ℓ, z.1 ℓ))ᵀ) *ᵥ z.2.ofLp) ⬝ᵥ
          ((fun k : p × Unit => y k.1) -
            (X ⊗ₖ (Matrix.of fun _ _ : Unit => √(∏ ℓ, z.1 ℓ))ᵀ) *ᵥ z.2.ofLp) =
        (y - √(∏ ℓ, z.1 ℓ) • X *ᵥ (e z.2).ofLp) ⬝ᵥ
          (y - √(∏ ℓ, z.1 ℓ) • X *ᵥ (e z.2).ofLp) := by
    simp only [dotProduct, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
      Pi.sub_apply, kronecker_scalar_transpose_mulVec, hew]
    simp [Pi.smul_apply]
  congr 1 <;> refine integral_congr_ae (ae_of_all _ fun z => ?_) <;> dsimp only <;>
    rw [hexp z]
  simp only [kronecker_scalar_transpose_mulVec, hew]

omit [DecidableEq p] [Finite q] in
/-- The posterior moment of the deep network is that of the product-scale model. -/
private lemma integral_tilted_deepLinear (n : ℕ → ℕ) (L : ℕ) (hn : ∀ ℓ < L, 0 < n (ℓ + 1))
    {X : Matrix p (Fin (n 0)) ℝ} {X' : Matrix q (Fin (n 0)) ℝ} (y : p → ℝ) (i j : q) (β : ℝ) :
    let b : Fin L → ℝ := fun ℓ => (n (ℓ.val + 1) : ℝ) / 2
    (∫ z, (X' *ᵥ ((matrixProduct n L z.1)ᵀ *ᵥ z.2)) i *
          (X' *ᵥ ((matrixProduct n L z.1)ᵀ *ᵥ z.2)) j
        ∂((Measure.pi fun ℓ : Fin L => Measure.pi fun _ : Fin (n (ℓ.val + 1)) =>
            Measure.pi fun _ : Fin (n ℓ.val) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (n L) => gaussianReal 0 1)).tilted (fun z =>
          -(β / 2) * ((y - X *ᵥ ((matrixProduct n L z.1)ᵀ *ᵥ z.2)) ⬝ᵥ
            (y - X *ᵥ ((matrixProduct n L z.1)ᵀ *ᵥ z.2))))) =
      ∫ z, √(∏ ℓ, z.1 ℓ) * (X' *ᵥ z.2.ofLp) i * (√(∏ ℓ, z.1 ℓ) * (X' *ᵥ z.2.ofLp) j)
        ∂(Γ[b].prod (stdGaussian (EuclideanSpace ℝ (Fin (n 0))))).tilted (fun z =>
          -(β / 2) * ((y - √(∏ ℓ, z.1 ℓ) • X *ᵥ z.2.ofLp) ⬝ᵥ
            (y - √(∏ ℓ, z.1 ℓ) • X *ᵥ z.2.ofLp))) := by
  intro b
  have hb (ℓ : Fin L) : 0 < b ℓ := half_pos (by exact_mod_cast hn _ ℓ.isLt)
  have := fun ℓ => isProbabilityMeasure_gammaMeasure (hb ℓ) (hb ℓ)
  set μ := (Measure.pi fun ℓ : Fin L => Measure.pi fun _ : Fin (n (ℓ.val + 1)) =>
    Measure.pi fun _ : Fin (n ℓ.val) => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (n L) => gaussianReal 0 1) with hμ
  set N := Measure.pi fun _ : Fin (n 0) => gaussianReal 0 1 with hN
  set F : (∀ ℓ : Fin L, Fin (n (ℓ.val + 1)) → Fin (n ℓ.val) → ℝ) × (Fin (n L) → ℝ) →
      Fin (n 0) → ℝ := fun z => (matrixProduct n L z.1)ᵀ *ᵥ z.2 with hF
  set S : (Fin L → ℝ) × (Fin (n 0) → ℝ) → Fin (n 0) → ℝ := fun q => √(∏ ℓ, q.1 ℓ) • q.2 with hS
  have hFm : Measurable F := by
    refine Measurable.of_eval fun k => ?_
    simp only [hF, mulVec, dotProduct, transpose_apply]
    exact Finset.measurable_sum _ fun l _ =>
      (((measurable_matrixProduct n L).comp measurable_fst).eval_matrix).mul (by fun_prop)
  have hSm : Measurable S := by fun_prop
  have hlaw : μ.map F = (Γ[b].prod N).map S := map_transpose_matrixProduct_mulVec n L hn
  have htr (φ : (Fin (n 0) → ℝ) → ℝ) (hφ : Measurable φ) :
      ∫ z, φ (F z) ∂μ = ∫ z, φ (√(∏ ℓ, z.1 ℓ) • z.2.ofLp)
        ∂Γ[b].prod (stdGaussian (EuclideanSpace ℝ (Fin (n 0)))) := by
    have hmp : MeasurePreserving (Prod.map id (WithLp.toLp 2))
        (Γ[b].prod N) (Γ[b].prod (stdGaussian (EuclideanSpace ℝ (Fin (n 0))))) :=
      (MeasurePreserving.id _).prod ⟨by fun_prop, map_pi_eq_stdGaussian⟩
    have hemb : MeasurableEmbedding (Prod.map (id : (Fin L → ℝ) → Fin L → ℝ)
        (WithLp.toLp 2 : (Fin (n 0) → ℝ) → EuclideanSpace ℝ (Fin (n 0)))) :=
      (MeasurableEquiv.prodCongr (.refl _) (MeasurableEquiv.toLp 2 _)).measurableEmbedding
    rw [← integral_map hFm.aemeasurable hφ.aestronglyMeasurable, hlaw,
      integral_map hSm.aemeasurable hφ.aestronglyMeasurable, ← hmp.integral_comp hemb]
    rfl
  rw [integral_tilted, integral_tilted]
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
  congr 1
  · refine (htr (fun f => exp (-(β / 2) * ((y - X *ᵥ f) ⬝ᵥ (y - X *ᵥ f))) *
      ((X' *ᵥ f) i * (X' *ᵥ f) j)) (by unfold mulVec dotProduct; fun_prop)).trans ?_
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  · refine (htr (fun f => exp (-(β / 2) * ((y - X *ᵥ f) ⬝ᵥ (y - X *ᵥ f))))
      (by unfold mulVec dotProduct; fun_prop)).trans ?_
    simp only [mulVec_smul]

omit [DecidableEq n] in
/-- **Posterior second moments at zero temperature** when the weights are `√R • g` with `R` a
product of gamma averages: the minimum norm interpolator, plus the residual covariance times the
evidence-weighted mean of `R`. -/
theorem tendsto_posteriorSecondMoment_productScale (hb : ∀ ℓ, 0 < b ℓ) (hG : (X * Xᵀ).PosDef)
    {y : p → ℝ} (hy : y ≠ 0) (i j : q) :
    Tendsto (fun β => ∫ z, √(∏ ℓ, z.1 ℓ) * (X' *ᵥ z.2.ofLp) i *
          (√(∏ ℓ, z.1 ℓ) * (X' *ᵥ z.2.ofLp) j)
        ∂(Γ[b].prod (stdGaussian (EuclideanSpace ℝ n))).tilted (fun z =>
          -(β / 2) * ((y - √(∏ ℓ, z.1 ℓ) • X *ᵥ z.2.ofLp) ⬝ᵥ
            (y - √(∏ ℓ, z.1 ℓ) • X *ᵥ z.2.ofLp))))
      atTop (𝓝 ((X' * Xᵀ * (X * Xᵀ)⁻¹) *ᵥ y |> fun m => m i * m j +
        (X' * X'ᵀ - X' * Xᵀ * (X * Xᵀ)⁻¹ * (X * X'ᵀ)) i j *
          ((∫ x, (∏ ℓ, x ℓ) *
              ω[Fintype.card p, y ⬝ᵥ (X * Xᵀ)⁻¹ *ᵥ y / Fintype.card p, ∏ ℓ, x ℓ] ∂Γ[b]) /
            ∫ x, ω[Fintype.card p, y ⬝ᵥ (X * Xᵀ)⁻¹ *ᵥ y / Fintype.card p, ∏ ℓ, x ℓ]
              ∂Γ[b]))) := by
  classical
  have := fun ℓ => isProbabilityMeasure_gammaMeasure (hb ℓ) (hb ℓ)
  set M : (κ → ℝ) → Matrix Unit Unit ℝ := fun x => Matrix.of fun _ _ => √(∏ ℓ, x ℓ) with hMdef
  have hMm : Measurable M := Measurable.of_eval_matrix _ fun _ _ => by
    simp only [hMdef, of_apply]
    fun_prop
  have hMM : ∀ᵐ x ∂Γ[b], (M x)ᵀ * M x = (∏ ℓ, x ℓ) • (1 : Matrix Unit Unit ℝ) :=
    (ae_prod_pos_pi_gammaMeasure hb).mono fun x hx => by
      ext a c
      simp [hMdef, Matrix.mul_apply, mul_self_sqrt hx.le]
  have hL : ∀ᵐ x ∂Γ[b], ((M x)ᵀ * M x).PosDef := by
    filter_upwards [hMM, ae_prod_pos_pi_gammaMeasure hb] with x hx h0
    exact hx ▸ PosDef.one.smul h0
  have hint : Integrable (fun x => ((M x)ᵀ * M x) () ()) Γ[b] :=
    (integrable_prod_pi_gammaMeasure hb).congr (hMM.mono fun x hx => by simp [hx])
  set Y : Matrix p Unit ℝ := Matrix.of fun k _ => y k with hY
  have hYpos : (Yᵀ * Y).PosDef := by
    have : Yᵀ * Y = (y ⬝ᵥ y) • (1 : Matrix Unit Unit ℝ) := by
      ext a c
      simp [hY, Matrix.mul_apply, dotProduct]
    rw [this]
    exact PosDef.one.smul (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (Ne.symm (mt dotProduct_self_eq_zero.1 hy)))
  have h := tendsto_posteriorSecondMoment_kroneckerDesign (X' := X') (ν := Γ[b])
    (IsProbabilityMeasure.ne_zero _) hMm hG hYpos hL (i, ()) (j, ()) hint hint
  have hint' := integral_evidence_kronecker_scalar hb hG y (fun x => ∏ ℓ, x ℓ)
  have hint0 := integral_evidence_kronecker_scalar hb hG y (fun _ => 1)
  simp only [mul_one, one_mul] at hint0
  have hent : (fun x => (√((X * Xᵀ) ⊗ₖ ((M x)ᵀ * M x)).det)⁻¹ *
        exp (-((fun k : p × Unit => Y k.1 k.2) ⬝ᵥ ((X * Xᵀ) ⊗ₖ ((M x)ᵀ * M x))⁻¹ *ᵥ
          fun k : p × Unit => Y k.1 k.2) / 2) * ((M x)ᵀ * M x) () ()) =ᵐ[Γ[b]]
      fun x => (√((X * Xᵀ) ⊗ₖ ((M x)ᵀ * M x)).det)⁻¹ *
        exp (-((fun k : p × Unit => y k.1) ⬝ᵥ ((X * Xᵀ) ⊗ₖ ((M x)ᵀ * M x))⁻¹ *ᵥ
          fun k : p × Unit => y k.1) / 2) * ∏ ℓ, x ℓ :=
    hMM.mono fun x hx => by simp [hY, hx]
  have hC : (√(X * Xᵀ).det)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 hG.det_pos)
  have hent0 : (∫ x, (√((X * Xᵀ) ⊗ₖ ((M x)ᵀ * M x)).det)⁻¹ *
        exp (-((fun k : p × Unit => Y k.1 k.2) ⬝ᵥ ((X * Xᵀ) ⊗ₖ ((M x)ᵀ * M x))⁻¹ *ᵥ
          fun k : p × Unit => Y k.1 k.2) / 2) ∂Γ[b]) =
      (√(X * Xᵀ).det)⁻¹ * ∫ x,
        ω[Fintype.card p, y ⬝ᵥ (X * Xᵀ)⁻¹ *ᵥ y / Fintype.card p, ∏ ℓ, x ℓ] ∂Γ[b] := hint0
  rw [integral_congr_ae hent, hent0, hint', mul_div_mul_left _ _ hC] at h
  have hTY (k : q) : (X' * Xᵀ * (X * Xᵀ)⁻¹ * Y) k () = ((X' * Xᵀ * (X * Xᵀ)⁻¹) *ᵥ y) k := by
    simp [Matrix.mul_apply, mulVec, dotProduct, hY]
  simp only [hTY] at h
  exact h.congr fun β => integral_tilted_kronecker_scalar y i j β

/-- **Posterior second moments of a deep linear network at zero temperature**: standard Gaussian
layers of widths `n ℓ` and readout `w`, with end-to-end weights `(matrixProduct n L X)ᵀ *ᵥ w`. -/
theorem tendsto_posteriorSecondMoment_deepLinear (n : ℕ → ℕ) (L : ℕ)
    (hn : ∀ ℓ < L, 0 < n (ℓ + 1)) {X : Matrix p (Fin (n 0)) ℝ} {X' : Matrix q (Fin (n 0)) ℝ}
    (hG : (X * Xᵀ).PosDef) {y : p → ℝ} (hy : y ≠ 0) (i j : q) :
    let b : Fin L → ℝ := fun ℓ => (n (ℓ.val + 1) : ℝ) / 2
    let s := y ⬝ᵥ (X * Xᵀ)⁻¹ *ᵥ y / Fintype.card p
    let m := (X' * Xᵀ * (X * Xᵀ)⁻¹) *ᵥ y
    Tendsto (fun β => ∫ z, (X' *ᵥ ((matrixProduct n L z.1)ᵀ *ᵥ z.2)) i *
          (X' *ᵥ ((matrixProduct n L z.1)ᵀ *ᵥ z.2)) j
        ∂((Measure.pi fun ℓ : Fin L => Measure.pi fun _ : Fin (n (ℓ.val + 1)) =>
            Measure.pi fun _ : Fin (n ℓ.val) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (n L) => gaussianReal 0 1)).tilted (fun z =>
          -(β / 2) * ((y - X *ᵥ ((matrixProduct n L z.1)ᵀ *ᵥ z.2)) ⬝ᵥ
            (y - X *ᵥ ((matrixProduct n L z.1)ᵀ *ᵥ z.2)))))
      atTop (𝓝 (m i * m j + (X' * X'ᵀ - X' * Xᵀ * (X * Xᵀ)⁻¹ * (X * X'ᵀ)) i j *
        ((∫ x, (∏ ℓ, x ℓ) * ω[Fintype.card p, s, ∏ ℓ, x ℓ] ∂Γ[b]) /
          ∫ x, ω[Fintype.card p, s, ∏ ℓ, x ℓ] ∂Γ[b]))) := by
  intro b s m
  have hb (ℓ : Fin L) : 0 < b ℓ := half_pos (by exact_mod_cast hn _ ℓ.isLt)
  refine (tendsto_posteriorSecondMoment_productScale (X' := X') hb hG hy i j).congr fun β => ?_
  exact (integral_tilted_deepLinear n L hn y i j β).symm

/-- **The network variance at large width**: with `P` examples and layer widths `w ℓ`,
`w ℓ / P → α ℓ` and `s → σ`, the factor multiplying the residual covariance at zero temperature
tends to the root of `R = ∏ ℓ, (1 + (σ / R - 1) / α ℓ)`. -/
theorem tendsto_evidenceMean_of_widths {ι : Type*} {l : Filter ι} {P : ι → ℕ} {w : ι → κ → ℕ}
    {s : ι → ℝ} {α : κ → ℝ} {σ R : ℝ} (hP : Tendsto (fun i => (P i : ℝ)) l atTop)
    (hP0 : ∀ i, 0 < P i) (hw : ∀ i ℓ, 0 < w i ℓ) (hs0 : ∀ i, 0 ≤ s i)
    (ha : ∀ ℓ, Tendsto (fun i => (w i ℓ : ℝ) / P i) l (𝓝 (α ℓ))) (hs : Tendsto s l (𝓝 σ))
    (hα : ∀ ℓ, 0 < α ℓ) (hσ : 0 ≤ σ) (hpos : ∀ ℓ, 0 < 1 + (σ / R - 1) / α ℓ)
    (hR : R = ∏ ℓ, (1 + (σ / R - 1) / α ℓ)) :
    Tendsto (fun i =>
      (∫ x, (∏ ℓ, x ℓ) * ω[P i, s i, ∏ ℓ, x ℓ] ∂Γ[fun ℓ => (w i ℓ : ℝ) / 2]) /
        ∫ x, ω[P i, s i, ∏ ℓ, x ℓ] ∂Γ[fun ℓ => (w i ℓ : ℝ) / 2]) l (𝓝 R) := by
  have hP' (i : ι) : (0 : ℝ) < P i := by exact_mod_cast hP0 i
  refine (tendsto_integral_prod_gammaMeasure_evidence hP hP'
    (a := fun i ℓ => (w i ℓ : ℝ) / P i)
    (fun i ℓ => div_pos (by exact_mod_cast hw i ℓ) (hP' i)) hs0 (tendsto_pi_nhds.2 ha) hs hα hσ
    hpos hR).congr fun i => ?_
  have hb : (fun ℓ => (P i : ℝ) * ((w i ℓ : ℝ) / P i) / 2) = fun ℓ => (w i ℓ : ℝ) / 2 :=
    funext fun ℓ => by rw [mul_div_cancel₀ _ (hP' i).ne']
  simp only [fun ℓ => congrFun hb ℓ]

end ProbabilityTheory
