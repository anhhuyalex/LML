/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.Countable
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MatrixPosSemidef
public import LeanMachineLearning.ForMathlib.Topology.TietzeExtension

/-!
# Theorem 1.3 of Panchenko with a bounded continuous function of the Gram matrix

In `ProbabilityTheory.exists_continuousOn_gram_approx_countable` the function `F` of the Gram matrix
is continuous on the closed set of matrices `Q` for which `(Cz (Q l l'))` and `(Cy (Q l l'))` are
positive semidefinite. The book has a bounded continuous function of all the entries, and it uses
this form with weak convergence of overlap arrays in Section 3.6. The Tietze extension theorem gives
this form. The statement is for atomic measures on the unit sphere, as in the book: the bounds on
the variances are then `Cz 1` and `Cy 1`, and the covariance functions are only needed on `[-1, 1]`.

## Main declarations

* `ProbabilityTheory.exists_boundedContinuousFunction_gram_approx`: Theorem 1.3.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 1.3, Theorem 1.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Matrix BoundedContinuousFunction RealInnerProductSpace

universe u u' v

namespace ProbabilityTheory

/-- The matrices `Q` for which the entrywise image `(C (Q l l'))` is positive semidefinite form a
closed set, for a continuous function `C`. -/
theorem isClosed_setOf_posSemidef_map {n : Type*} {C : ℝ → ℝ} (hC : Continuous C) :
    IsClosed {Q : n → n → ℝ | (Matrix.of fun l l' => C (Q l l')).PosSemidef} :=
  isClosed_setOfPred_posSemidef.preimage
    (show Continuous fun Q : n → n → ℝ => Matrix.of fun l l' => C (Q l l') by fun_prop)

/-- The second moments of a Gaussian process at finitely many indices form a positive semidefinite
matrix. -/
theorem posSemidef_of_integral_mul_eq {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : ι → Ω → ℝ} (hz : IsGaussianProcess z P) {D : ℝ → ℝ} {q : ι → ι → ℝ}
    (hD : ∀ i j, ∫ ω, z i ω * z j ω ∂P = D (q i j)) {n : Type*} [Finite n] (j : n → ι) :
    (Matrix.of fun l l' => D (q (j l) (j l'))).PosSemidef := by
  have hL : ∀ l, MemLp (z (j l)) 2 P := fun l => (hz.hasGaussianLaw_eval (j l)).memLp_two
  have h := Matrix.posSemidef_integral_of_posSemidef P (fun ω l l' => z (j l) ω * z (j l') ω)
    (fun ω => Matrix.posSemidef_vecMulVec_self_star fun l => z (j l) ω)
    fun l l' => (hL l).integrable_mul (hL l')
  simpa only [hD] using h

/-- **Theorem 1.3 with a bounded continuous function of the Gram matrix (Panchenko Eq. (1.64)).**
Let `Cz`, `Cy` be continuous on `[-1, 1]`. For every `ε > 0` there are `m` and a bounded continuous
function `F` of `m × m` matrices, depending only on `ε`, `Cz` and `Cy`, with the following property.
Let `Γ = ∑ i, w i δ_{ρ i}` be an atomic probability measure on the unit sphere of a real inner
product space, and let `z`, `y` be centered Gaussian processes on the atoms with
`𝔼 zᵢ zⱼ = Cz ⟪ρᵢ, ρⱼ⟫` and `𝔼 yᵢ yⱼ = Cy ⟪ρᵢ, ρⱼ⟫`. Then `𝔼 log ⟨2 cosh z⟩ - 𝔼 log ⟨exp y⟩`
differs by at most `ε` from the `Γ`-average of `F` at the Gram matrix of `m` replicas. -/
theorem exists_boundedContinuousFunction_gram_approx {Cz Cy : ℝ → ℝ}
    (hCz : ContinuousOn Cz (Icc (-1) 1)) (hCy : ContinuousOn Cy (Icc (-1) 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (m : ℕ) (F : (Fin m → Fin m → ℝ) →ᵇ ℝ),
      ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (ι : Type u) [Countable ι]
        (w : ι → ℝ) (ρ : ι → H), (∀ i, 0 ≤ w i) → HasSum w 1 → (∀ i, ‖ρ i‖ = 1) →
        ∀ (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (z : ι → Ω → ℝ)
          (Ω' : Type u') [MeasurableSpace Ω'] (P' : Measure Ω') (y : ι → Ω' → ℝ),
        IsGaussianProcess z P → (∀ i, ∫ ω, z i ω ∂P = 0) →
        (∀ i j, ∫ ω, z i ω * z j ω ∂P = Cz ⟪ρ i, ρ j⟫) →
        IsGaussianProcess y P' → (∀ i, ∫ ω, y i ω ∂P' = 0) →
        (∀ i j, ∫ ω, y i ω * y j ω ∂P' = Cy ⟪ρ i, ρ j⟫) →
        |((∫ ω, Real.log (∑' i, w i * (2 * Real.cosh (z i ω))) ∂P) -
            ∫ ω, Real.log (∑' i, w i * Real.exp (y i ω)) ∂P') -
          ∑' j : Fin m → ι, (∏ l, w (j l)) * F (fun l l' => ⟪ρ (j l), ρ (j l')⟫)| ≤ ε := by
  have hI : (-1 : ℝ) ≤ 1 := by norm_num
  set Dz : ℝ → ℝ := IccExtend hI ((Icc (-1 : ℝ) 1).domRestrict Cz) with hDz
  set Dy : ℝ → ℝ := IccExtend hI ((Icc (-1 : ℝ) 1).domRestrict Cy) with hDy
  have hDzc : Continuous Dz := hCz.domRestrict.Icc_extend'
  have hDyc : Continuous Dy := hCy.domRestrict.Icc_extend'
  obtain ⟨m, F, hF, ⟨M, hM⟩, happ⟩ := exists_continuousOn_gram_approx_countable.{u, u'} hDzc hDyc
    (Cz 1).toNNReal (Cy 1).toNNReal hε
  obtain ⟨G, hG⟩ := ContinuousOn.exists_boundedContinuousFunction_eqOn
    ((isClosed_setOf_posSemidef_map hDzc).inter (isClosed_setOf_posSemidef_map hDyc)) hF
    fun Q _ => hM Q
  refine ⟨m, G, fun H _ _ ι _ w ρ hw0 hw hρ Ω _ P z Ω' _ P' y hz hz0 hzc hy hy0 hyc => ?_⟩
  have hmem : ∀ i j, ⟪ρ i, ρ j⟫ ∈ Icc (-1 : ℝ) 1 := fun i j => abs_le.1 <| by
    simpa [hρ] using abs_real_inner_le_norm (ρ i) (ρ j)
  have hzD : ∀ i j, ∫ ω, z i ω * z j ω ∂P = Dz ⟪ρ i, ρ j⟫ := fun i j => by
    rw [hzc, hDz, IccExtend_of_mem _ _ (hmem i j), domRestrict_apply]
  have hyD : ∀ i j, ∫ ω, y i ω * y j ω ∂P' = Dy ⟪ρ i, ρ j⟫ := fun i j => by
    rw [hyc, hDy, IccExtend_of_mem _ _ (hmem i j), domRestrict_apply]
  have hzv : ∀ i, ∫ ω, z i ω ^ 2 ∂P ≤ (Cz 1).toNNReal := fun i => by
    simp_rw [sq, hzc, real_inner_self_eq_norm_sq, hρ, one_pow]
    exact Real.le_coe_toNNReal _
  have hyv : ∀ i, ∫ ω, y i ω ^ 2 ∂P' ≤ (Cy 1).toNNReal := fun i => by
    simp_rw [sq, hyc, real_inner_self_eq_norm_sq, hρ, one_pow]
    exact Real.le_coe_toNNReal _
  have h := happ ι w (fun i j => ⟪ρ i, ρ j⟫) hw0 hw Ω P z Ω' P' y
    (fun t => hz.hasGaussianLaw t) hz0 hzv hzD (fun t => hy.hasGaussianLaw t) hy0 hyv hyD
  have hFG : ∀ j : Fin m → ι, G (fun l l' => ⟪ρ (j l), ρ (j l')⟫) =
      F fun l l' => ⟪ρ (j l), ρ (j l')⟫ := fun j => hG
    ⟨posSemidef_of_integral_mul_eq hz hzD j, posSemidef_of_integral_mul_eq hy hyD j⟩
  simpa only [hFG] using h

end ProbabilityTheory
