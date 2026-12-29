/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.Countable
public import TauCeti.MeasureTheory.Integral.PosSemidef
import LeanMachineLearning.ForMathlib.Topology.TietzeExtension
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.LogAverageTruncation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.ProbabilityMeasure
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp

/-!
# Theorem 1.3 of Panchenko with a bounded continuous function of the Gram matrix

In `ProbabilityTheory.exists_continuousOn_gram_approx_two_cosh_exp_measure` the function `F` of the
overlaps is continuous on the closed set of arrays `Q` for which `(Cz (Q l l'))` and `(Cy (Q l l'))`
are positive semidefinite. The book has a bounded continuous function of all the entries, and it
uses this form with weak convergence of overlap arrays in Section 3.6. The Tietze extension theorem
gives this form. The statement is for probability measures on the unit sphere of a real inner
product space, as in the book: the bounds on the variances are then `Cz 1` and `Cy 1`, and the
covariance functions are only needed on `[-1, 1]`. The book assumes that the measure is atomic. This
is not needed if the two processes are jointly measurable.

## Main declarations

* `ProbabilityTheory.exists_boundedContinuousFunction_gram_approx_comp_measure`: the approximation
  of `𝔼 log ∫ φ (g s) dG(s)` for one process and any `φ` with exponential bounds.
* `ProbabilityTheory.exists_boundedContinuousFunction_gram_approx_measure`: Theorem 1.3 for every
  probability measure on the unit sphere.
* `ProbabilityTheory.exists_boundedContinuousFunction_gram_approx`: Theorem 1.3 for atomic measures.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 1.3, Theorem 1.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal Matrix BoundedContinuousFunction RealInnerProductSpace

universe u u' v

namespace ProbabilityTheory

/-- The matrices `Q` for which the entrywise image `(C (Q l l'))` is positive semidefinite form a
closed set, for a continuous function `C`. -/
theorem isClosed_setOf_posSemidef_map {n X : Type*} [TopologicalSpace X] {C : X → ℝ}
    (hC : Continuous C) :
    IsClosed {Q : n → n → X | (Matrix.of fun l l' => C (Q l l')).PosSemidef} :=
  isClosed_setOfPred_posSemidef.preimage
    (show Continuous fun Q : n → n → X => Matrix.of fun l l' => C (Q l l') by fun_prop)

/-- The second moments of a Gaussian process form a positive semidefinite matrix. The index type can
be infinite. -/
theorem posSemidef_of_integral_mul_eq {ι Ω X : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : ι → Ω → ℝ} (hz : IsGaussianProcess z P) {D : X → ℝ} {q : ι → ι → X}
    (hD : ∀ i j, ∫ ω, z i ω * z j ω ∂P = D (q i j)) {n : Type*} (j : n → ι) :
    (Matrix.of fun l l' => D (q (j l) (j l'))).PosSemidef := by
  refine Matrix.posSemidef_iff_submatrix_finset.2 fun J => ?_
  have hL : ∀ l, MemLp (z (j l)) 2 P := fun l => (hz.hasGaussianLaw_eval (j l)).memLp_two
  have h := TauCeti.posSemidef_integral (μ := P)
    (M := fun ω => Matrix.of fun l l' : J => z (j l) ω * z (j l') ω)
    (ae_of_all _ fun ω => Matrix.posSemidef_vecMulVec_self_star fun l : J => z (j l) ω)
    fun l l' => (hL l).integrable_mul (hL l')
  simpa only [Matrix.of_apply, hD] using! h

/-- **The free energy of one Gaussian process, with a bounded continuous function.** The function
`F` of `exists_continuousOn_gram_approx_measure` can be taken bounded and continuous on the space of
all arrays in `X^{m × m}` if this space is normal, for example if `X` is metrizable. -/
theorem exists_boundedContinuousFunction_gram_approx_comp_measure {X : Type*}
    [TopologicalSpace X] [∀ m : ℕ, NormalSpace (Fin m → Fin m → X)] {C : X → ℝ}
    (hC : Continuous C) (v : ℝ≥0) {φ : ℝ → ℝ} {A B : ℝ} (hφc : Continuous φ) (hφ : ∀ x, 0 < φ x)
    (hA : ∀ x, φ x ≤ A * Real.exp |x|) (hB : ∀ x, (φ x)⁻¹ ≤ B * Real.exp |x|) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (m : ℕ) (F : (Fin m → Fin m → X) →ᵇ ℝ),
      ∀ (S : Type u) [MeasurableSpace S] (G : Measure S) [IsProbabilityMeasure G]
        (q : S → S → X) (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (g : S → Ω → ℝ),
        AEMeasurable (uncurry g) (G.prod P) → IsGaussianProcess g P →
        (∀ s, ∫ ω, g s ω ∂P = 0) → (∀ s, ∫ ω, g s ω ^ 2 ∂P ≤ v) →
        (∀ s t, ∫ ω, g s ω * g t ω ∂P = C (q s t)) →
        |∫ ω, Real.log (∫ s, φ (g s ω) ∂G) ∂P -
          ∫ s : Fin m → S, F (fun l l' => q (s l) (s l')) ∂(Measure.pi fun _ => G)| ≤ ε := by
  obtain ⟨m, F, hF, ⟨M, hM⟩, happ⟩ :=
    exists_continuousOn_gram_approx_measure.{u, u'} hC v hφc hφ hA hB hε
  obtain ⟨F', hF'⟩ := hF.exists_boundedContinuousFunction_eqOn (isClosed_setOf_posSemidef_map hC)
    fun Q _ => hM Q
  refine ⟨m, F', fun S _ G _ q Ω _ P g hgm hg h0 hv hc => ?_⟩
  simpa only [fun s : Fin m → S => hF' (posSemidef_of_integral_mul_eq hg hc s)] using
    (happ S G q Ω P g hgm hg h0 hv hc).2

/-- **Theorem 1.3 with a bounded continuous function, for a general overlap space.** The function
`F` of `exists_continuousOn_gram_approx_two_cosh_exp_measure` can be taken bounded and continuous on
the space of all arrays in `X^{m × m}` if this space is normal, for example if `X` is metrizable. -/
theorem exists_boundedContinuousFunction_gram_approx_two_cosh_exp_measure {X : Type*}
    [TopologicalSpace X] [∀ m : ℕ, NormalSpace (Fin m → Fin m → X)] {Cz Cy : X → ℝ}
    (hCz : Continuous Cz) (hCy : Continuous Cy) (vz vy : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (F : (Fin m → Fin m → X) →ᵇ ℝ),
      ∀ (S : Type u) [MeasurableSpace S] (G : Measure S) [IsProbabilityMeasure G] (q : S → S → X)
        (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (z : S → Ω → ℝ)
        (Ω' : Type u') [MeasurableSpace Ω'] (P' : Measure Ω') (y : S → Ω' → ℝ),
        AEMeasurable (uncurry z) (G.prod P) → IsGaussianProcess z P →
        (∀ s, ∫ ω, z s ω ∂P = 0) → (∀ s, ∫ ω, z s ω ^ 2 ∂P ≤ vz) →
        (∀ s t, ∫ ω, z s ω * z t ω ∂P = Cz (q s t)) →
        AEMeasurable (uncurry y) (G.prod P') → IsGaussianProcess y P' →
        (∀ s, ∫ ω, y s ω ∂P' = 0) → (∀ s, ∫ ω, y s ω ^ 2 ∂P' ≤ vy) →
        (∀ s t, ∫ ω, y s ω * y t ω ∂P' = Cy (q s t)) →
        |((∫ ω, Real.log (∫ s, 2 * Real.cosh (z s ω) ∂G) ∂P) -
            ∫ ω, Real.log (∫ s, Real.exp (y s ω) ∂G) ∂P') -
          ∫ s : Fin m → S, F (fun l l' => q (s l) (s l')) ∂(Measure.pi fun _ => G)| ≤ ε := by
  obtain ⟨m, F, hF, ⟨M, hM⟩, happ⟩ :=
    exists_continuousOn_gram_approx_two_cosh_exp_measure.{u, u'} hCz hCy vz vy hε
  obtain ⟨F', hF'⟩ := ContinuousOn.exists_boundedContinuousFunction_eqOn
    ((isClosed_setOf_posSemidef_map hCz).inter (isClosed_setOf_posSemidef_map hCy)) hF
    fun Q _ => hM Q
  refine ⟨m, F', fun S _ G _ q Ω _ P z Ω' _ P' y hzm hz hz0 hzv hzc hym hy hy0 hyv hyc => ?_⟩
  have h := happ S G q Ω P z Ω' P' y hzm hz hz0 hzv hzc hym hy hy0 hyv hyc
  have hFF : ∀ s : Fin m → S, F' (fun l l' => q (s l) (s l')) = F fun l l' => q (s l) (s l') :=
    fun s => hF' ⟨posSemidef_of_integral_mul_eq hz hzc s, posSemidef_of_integral_mul_eq hy hyc s⟩
  simpa only [hFF] using h

/-- **Theorem 1.3 (Panchenko Eq. (1.64)) for every probability measure on the unit sphere.** Let
`Cz`, `Cy` be continuous on `[-1, 1]`. For every `ε > 0` there are `m` and a bounded continuous
function `F` of `m × m` matrices, depending only on `ε`, `Cz` and `Cy`, with the following property.
Let `G` be a probability measure on a measurable space `S` and `ρ` a map of `S` to the unit sphere
of a real inner product space. Let `z`, `y` be jointly measurable centered Gaussian processes
indexed by `S` with `𝔼 z s z t = Cz ⟪ρ s, ρ t⟫` and `𝔼 y s y t = Cy ⟪ρ s, ρ t⟫`. Then
`𝔼 log ∫ 2 cosh (z s) dG(s) - 𝔼 log ∫ exp (y s) dG(s)` differs by at most `ε` from the average of
`F` at the Gram matrix of `m` replicas. -/
theorem exists_boundedContinuousFunction_gram_approx_measure {Cz Cy : ℝ → ℝ}
    (hCz : ContinuousOn Cz (Icc (-1) 1)) (hCy : ContinuousOn Cy (Icc (-1) 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (m : ℕ) (F : (Fin m → Fin m → ℝ) →ᵇ ℝ),
      ∀ (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : Type u)
        [MeasurableSpace S] (G : Measure S) [IsProbabilityMeasure G] (ρ : S → H),
        (∀ s, ‖ρ s‖ = 1) →
        ∀ (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (z : S → Ω → ℝ)
          (Ω' : Type u') [MeasurableSpace Ω'] (P' : Measure Ω') (y : S → Ω' → ℝ),
        AEMeasurable (uncurry z) (G.prod P) → IsGaussianProcess z P →
        (∀ s, ∫ ω, z s ω ∂P = 0) → (∀ s t, ∫ ω, z s ω * z t ω ∂P = Cz ⟪ρ s, ρ t⟫) →
        AEMeasurable (uncurry y) (G.prod P') → IsGaussianProcess y P' →
        (∀ s, ∫ ω, y s ω ∂P' = 0) → (∀ s t, ∫ ω, y s ω * y t ω ∂P' = Cy ⟪ρ s, ρ t⟫) →
        |((∫ ω, Real.log (∫ s, 2 * Real.cosh (z s ω) ∂G) ∂P) -
            ∫ ω, Real.log (∫ s, Real.exp (y s ω) ∂G) ∂P') -
          ∫ s : Fin m → S, F (fun l l' => ⟪ρ (s l), ρ (s l')⟫) ∂(Measure.pi fun _ => G)| ≤ ε := by
  obtain ⟨m, F, h⟩ := exists_boundedContinuousFunction_gram_approx_two_cosh_exp_measure.{u, u'}
    (X := Icc (-1 : ℝ) 1) (Cz := (Icc (-1 : ℝ) 1).domRestrict Cz)
    (Cy := (Icc (-1 : ℝ) 1).domRestrict Cy) hCz.domRestrict hCy.domRestrict
    (Cz 1).toNNReal (Cy 1).toNNReal hε
  have hI : (-1 : ℝ) ≤ 1 := by norm_num
  refine ⟨m, F.compContinuous ⟨fun Q l l' => projIcc (-1) 1 hI (Q l l'), by fun_prop⟩,
    fun H _ _ S _ G _ ρ hρ Ω _ P z Ω' _ P' y hzm hz hz0 hzc hym hy hy0 hyc => ?_⟩
  have hmem : ∀ s t, ⟪ρ s, ρ t⟫ ∈ Icc (-1 : ℝ) 1 := fun s t => abs_le.1 <| by
    simpa [hρ] using abs_real_inner_le_norm (ρ s) (ρ t)
  have hq : ∀ s t, projIcc (-1) 1 hI ⟪ρ s, ρ t⟫ = ⟨⟪ρ s, ρ t⟫, hmem s t⟩ := fun s t =>
    projIcc_of_mem hI (hmem s t)
  have h1 : ∀ s, ⟪ρ s, ρ s⟫ = 1 := fun s => by rw [real_inner_self_eq_norm_sq, hρ, one_pow]
  have h' := h S G (fun s t => projIcc (-1) 1 hI ⟪ρ s, ρ t⟫) Ω P z Ω' P' y hzm hz hz0
    (fun s => by simp_rw [sq, hzc, h1]; exact Real.le_coe_toNNReal _)
    (fun s t => by rw [hzc, hq, domRestrict_apply]) hym hy hy0
    (fun s => by simp_rw [sq, hyc, h1]; exact Real.le_coe_toNNReal _)
    (fun s t => by rw [hyc, hq, domRestrict_apply])
  simpa using h'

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
  obtain ⟨m, F, h⟩ :=
    exists_boundedContinuousFunction_gram_approx_measure.{u, u', v} hCz hCy hε
  refine ⟨m, F, fun H _ _ ι _ w ρ hw0 hw hρ Ω _ P z Ω' _ P' y hz hz0 hzc hy hy0 hyc => ?_⟩
  have hP := hz.isProbabilityMeasure
  have hP' := hy.isProbabilityMeasure
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  obtain ⟨G, hG, hG1, hGk⟩ := exists_isProbabilityMeasure_integral_eq_tsum hw0 hw
  have hzm : AEMeasurable (uncurry z) (G.prod P) :=
    aemeasurable_uncurry_of_countable hz.aemeasurable
  have hym : AEMeasurable (uncurry y) (G.prod P') :=
    aemeasurable_uncurry_of_countable hy.aemeasurable
  have key := h H ι G ρ hρ Ω P z Ω' P' y hzm hz hz0 hzc hym hy hy0 hyc
  have h1 : ∀ i, ⟪ρ i, ρ i⟫ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, hρ, one_pow]
  rwa [integral_log_integral_comp_eq_tsum (φ := fun x => 2 * Real.cosh x) hG1 hzm
      (fun i => (hz.hasGaussianLaw_eval i).hasSubgaussianMGF_of_integral_sq_le (hz0 i)
        (by simp_rw [sq, hzc, h1]; exact le_rfl))
      (by fun_prop) (fun x => by positivity) Real.two_cosh_le_exp_abs_mul
      Real.inv_two_cosh_le_exp_abs_mul,
    integral_log_integral_comp_eq_tsum hG1 hym
      (fun i => (hy.hasGaussianLaw_eval i).hasSubgaussianMGF_of_integral_sq_le (hy0 i)
        (by simp_rw [sq, hyc, h1]; exact le_rfl))
      Real.measurable_exp Real.exp_pos exp_le_exp_abs_mul inv_exp_le_exp_abs_mul,
    hGk m _ (Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ‖F‖
      (ae_of_all _ fun j => F.norm_coe_le_norm _))] at key

end ProbabilityTheory
