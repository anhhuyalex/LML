/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianConvexConcentration
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrixNorm
import LeanMachineLearning.ForMathlib.Probability.Moments.GrowthCentredMoment
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.GradientBound
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.StdGaussianRadial
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Convex.Measurable
import LeanMachineLearning.ForMathlib.Probability.Kernel.MeasurableIntegral
import LeanMachineLearning.ForMathlib.Probability.Moments.ReplicaInnerProduct
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Moments
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapConcentration
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# The Shcherbina--Tirozzi model: the overlaps are nearly constant

Averaged over the disorder, the Gibbs averages `⟨R_{1,1}⟩` and `⟨R_{1,2}⟩` concentrate at rate
`(K k / N)^k` (Talagrand, Proposition 3.1.17): they are Lipschitz with constant of order `1 / √N`
on a convex set of the disorder space carrying all but exponentially little Gaussian mass, and
Maurey's inequality applies to the Gaussian measure conditioned on that set. Combined with the
concentration under the Gibbs measure this gives Theorem 3.1.18 (and Theorem 3.1.1): for
`4 k ≤ N`, `ν ((R_{1,1} - ν R_{1,1}) ^ (2 k)) ≤ (K k / N) ^ k` and the same for `R_{1,2}`, where
`ν (f) = 𝔼 ⟨f⟩` and `K` depends only on `κ₀, h₀, D`.

## Main declarations

* `SpinGlasses.measurePreserving_stdGaussian_shcherbinaTirozziDisorder`: the disorder
  `(g, g₀)` as a standard Gaussian vector.
* `SpinGlasses.exists_integral_sub_integral_pow_le_of_disorder_gradient`: concentration of a
  function of the disorder with the growth and gradient bounds of the overlaps.
* `SpinGlasses.exists_integral_shcherbinaTirozzi_selfOverlap_sub_pow_le`: Eqs. (3.8), (3.57).
* `SpinGlasses.exists_integral_shcherbinaTirozzi_overlap_sub_pow_le`: Eqs. (3.9), (3.58).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module Matrix
open scoped RealInnerProductSpace Real Matrix.Norms.L2Operator SpinGlasses.DisorderNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- The standard Gaussian vector indexed by all the disorder variables has the law of the
independent standard Gaussians `(g, g₀)`. -/
theorem measurePreserving_stdGaussian_shcherbinaTirozziDisorder (N M : ℕ) :
    MeasurePreserving (fun ω : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ Fin N) =>
        ((fun k i => ω (Sum.inl (k, i)), fun i => ω (Sum.inr i)) :
          (Fin M → Fin N → ℝ) × (Fin N → ℝ)))
      (stdGaussian (EuclideanSpace ℝ ((Fin M × Fin N) ⊕ Fin N)))
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := by
  have h1 : MeasurePreserving
      (fun ω : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ Fin N) => ω.ofLp)
      (stdGaussian (EuclideanSpace ℝ ((Fin M × Fin N) ⊕ Fin N)))
      (Measure.pi fun _ : (Fin M × Fin N) ⊕ Fin N => gaussianReal 0 1) :=
    TauCeti.Probability.measurePreserving_ofLp_stdGaussian
  have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : (Fin M × Fin N) ⊕ Fin N => ℝ)
    fun _ => gaussianReal 0 1
  have h3 := (measurePreserving_curry_symm (X := ℝ)
    (fun (_ : Fin M) (_ : Fin N) => gaussianReal 0 1)).symm
    (MeasurableEquiv.curry (Fin M) (Fin N) ℝ).symm
  have h4 := (h3.prod (MeasurePreserving.id
    (Measure.pi fun _ : Fin N => gaussianReal 0 1))).comp (h2.comp h1)
  exact h4

/-- Bounds on the radius `B^*` and on the operator norm of `g` define a convex set of the disorder,
as both are convex functions of the vector of all disorder variables. -/
private theorem convex_setOf_disorder_radius_le_and_norm_le (N M : ℕ) (a b : ℝ) :
    Convex ℝ {ω : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ Fin N) |
      (N : ℝ) + √(∑ k, ∑ i, ω (Sum.inl (k, i)) ^ 2) + ∑ i, ω (Sum.inr i) ^ 2 ≤ a ∧
        ‖Matrix.of fun k i => ω (Sum.inl (k, i))‖ ≤ b} := by
  let p₁ : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin M × Fin N) :=
    { toFun := fun ω => WithLp.toLp 2 fun p => ω (Sum.inl p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let p₂ : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun ω => WithLp.toLp 2 fun i => ω (Sum.inr i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let p₃ : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ Fin N) →ₗ[ℝ] Matrix (Fin M) (Fin N) ℝ :=
    { toFun := fun ω => Matrix.of fun k i => ω (Sum.inl (k, i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hconv : ConvexOn ℝ Set.univ fun ω => (N : ℝ) + ‖p₁ ω‖ + ‖p₂ ω‖ ^ 2 :=
    ((convexOn_const _ convex_univ).add (convexOn_univ_norm.comp_linearMap p₁)).add
      ((convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).comp_linearMap p₂)
  have h := (hconv.convex_le a).inter ((convexOn_univ_norm.comp_linearMap p₃).convex_le b)
  simp only [EuclideanSpace.norm_eq (p₁ _), EuclideanSpace.real_norm_sq_eq, Real.norm_eq_abs,
    sq_abs, Fintype.sum_prod_type, Set.preimage_univ, Set.mem_univ, true_and] at h
  exact h

/-- **The exceptional set of the disorder**: outside an event of probability at most `3 exp (-2 N)`,
the radius is at most `768 N` and the operator norm of `g` is at most `√(768 N)`. -/
private theorem measureReal_compl_disorder_radius_le_and_norm_le (hM : M ≤ 10 * N) (hN : 1 ≤ N) :
    law[N, M].real {d | N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2 ≤ 768 * N ∧
      ‖Matrix.of d.1‖ ≤ √(768 * N)}ᶜ ≤ 3 * Real.exp (-(2 * N)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : law[N, M].real {d | 768 * N ≤ N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2} ≤
      Real.exp (-(2 * N)) := by
    obtain ⟨hi, hb⟩ := integral_exp_shcherbinaTirozzi_radius_div_four_le (N := N) (M := M)
      (by omega)
    simp only [div_eq_inv_mul] at hi hb
    refine (measure_ge_le_exp_mul_mgf _ (by norm_num : (0 : ℝ) ≤ 4⁻¹) hi).trans
      ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hN1]
  have h₂ : law[N, M].real ({g | √(768 * N) < ‖Matrix.of g‖} ×ˢ Set.univ) ≤
      2 * Real.exp (-(2 * N)) := by
    rw [measureReal_prod_prod, probReal_univ, mul_one]
    refine (measureReal_l2_opNorm_gaussian_gt_le (ι := Fin N) (κ := Fin M)
      (Real.sqrt_nonneg _)).trans ?_
    rw [Fintype.card_fin, Fintype.card_fin, Real.sq_sqrt (by positivity), mul_assoc]
    have hexp : (5 : ℝ) ≤ Real.exp 2 := by
      linarith only [Real.quadratic_le_exp_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hexp _) (Real.exp_pos _).le).trans ?_) zero_le_two
    rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    have hMN : (M : ℝ) ≤ 10 * N := by exact_mod_cast hM
    push_cast
    linarith only [hMN, hN1]
  refine (measureReal_mono (fun d hd => ?_) (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring)))
  by_contra h
  rw [Set.mem_union, not_or] at h
  exact hd ⟨(not_le.1 h.1).le, le_of_not_gt fun hlt => h.2 ⟨hlt, Set.mem_univ _⟩⟩

/-- Fourth-order moments around a centre: if `|f| ≤ K₉ B^* / N` and `|m| ≤ 768 K₉`, then for
`4 k ≤ N` the moment of order `4 k` of `f - m` is at most the square of `Q^{2k}`, where
`Q = 2 K₉ (40 + 768) + 1`. -/
private theorem integral_sub_pow_four_mul_le_of_disorder_growth {K₉ : ℝ} (hK₉ : 0 ≤ K₉) {k : ℕ}
    (hM : M ≤ 10 * N) (hN : 1 ≤ N) (hk0 : k ≠ 0) (hk : 4 * k ≤ N)
    {f : (Fin M → Fin N → ℝ) × (Fin N → ℝ) → ℝ} (hf : Measurable f)
    (hgrowth : ∀ d,
      |f d| ≤ K₉ * (N + Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / N)
    {m : ℝ} (hmb : |m| ≤ K₉ * 768) :
    Integrable (fun d => (f d - m) ^ (4 * k))
        ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ∧
      ∫ d, (f d - m) ^ (4 * k) ∂((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1).prod (Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤
        ((2 * (K₉ * (40 + 768))) ^ (2 * k)) ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hrad := integral_shcherbinaTirozzi_radius_pow_le (N := N) (M := M) hM hk
  refine (integrable_and_integral_sub_pow_le_of_abs_le_mul (a := K₉ / N) (b := K₉ * 768)
    (c := 40 * K₉) ⟨2 * k, by ring⟩ (by omega) (by positivity)
    hf.aestronglyMeasurable
    (ae_of_all _ fun d => (hgrowth d).trans_eq ?_) hrad.1 ?_ hmb).imp_right fun h =>
    h.trans ?_
  · ring
  · refine (mul_le_mul_of_nonneg_left hrad.2 (pow_nonneg (div_nonneg hK₉ hN0.le) _)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    field_simp
  · rw [← pow_mul, show 2 * k * 2 = 4 * k by ring]
    refine le_of_eq ?_
    congr 1
    ring

/-- **A function of the disorder is Lipschitz on the good set.** Under the gradient bound of
Talagrand's Proposition 3.1.16, `f` is Lipschitz with constant `√(K₁₆ (L + L³) / N)` on the convex
set where `B^* ≤ L N` and `‖g‖ ≤ √(L N)`. -/
private theorem abs_sub_le_mul_norm_of_disorder_gradient {K₁₆ L : ℝ} (hK₁₆ : 0 ≤ K₁₆) (hN : 1 ≤ N)
    (hL : 0 ≤ L) {f : Dis[N, M] → ℝ}
    (hgrad : ∀ d Δ : Dis[N, M], ∃ f' : ℝ, HasDerivAt (fun t : ℝ => f (d + t • Δ)) f' 0 ∧
      f' ^ 2 ≤ K₁₆ * ((N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / (N : ℝ) ^ 2 +
        (N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) ^ 2 * ‖Matrix.of d.1‖ ^ 2 /
          (N : ℝ) ^ 4) * ((∑ k, ∑ i, Δ.1 k i ^ 2) + ∑ i, Δ.2 i ^ 2))
    {x y : EuclideanSpace ℝ ((Fin M × Fin N) ⊕ Fin N)}
    (hx : (N : ℝ) + √(∑ k, ∑ i, x (Sum.inl (k, i)) ^ 2) + ∑ i, x (Sum.inr i) ^ 2 ≤ L * N ∧
      ‖Matrix.of fun k i => x (Sum.inl (k, i))‖ ≤ √(L * N))
    (hy : (N : ℝ) + √(∑ k, ∑ i, y (Sum.inl (k, i)) ^ 2) + ∑ i, y (Sum.inr i) ^ 2 ≤ L * N ∧
      ‖Matrix.of fun k i => y (Sum.inl (k, i))‖ ≤ √(L * N)) :
    |f (fun k i => x (Sum.inl (k, i)), fun i => x (Sum.inr i)) -
        f (fun k i => y (Sum.inl (k, i)), fun i => y (Sum.inr i))| ≤
      √(K₁₆ * (L + L ^ 3) / N) * ‖x - y‖ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : (∑ k, ∑ i, (y (Sum.inl (k, i)) - x (Sum.inl (k, i))) ^ 2) +
      ∑ i, (y (Sum.inr i) - x (Sum.inr i)) ^ 2 = ‖x - y‖ ^ 2 := by
    rw [norm_sub_rev, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    rfl
  rw [abs_sub_comm]
  refine (convex_setOf_disorder_radius_le_and_norm_le N M (L * N) √(L * N))
    |>.norm_sub_le_of_forall_hasDerivAt_line (g := fun ω => f (fun k i => ω (Sum.inl (k, i)),
      fun i => ω (Sum.inr i))) hx hy fun z hz => ?_
  obtain ⟨d, hd, hdb⟩ := hgrad (fun k i => z (Sum.inl (k, i)), fun i => z (Sum.inr i))
    (fun k i => y (Sum.inl (k, i)) - x (Sum.inl (k, i)), fun i => y (Sum.inr i) - x (Sum.inr i))
  refine ⟨d, hd, abs_le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine hdb.trans ((mul_le_mul_of_nonneg_left hδ.le ?_).trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  · positivity
  · have h2 := div_sq_add_sq_mul_div_pow_four_le hN0 (by positivity) hz.1
      ((Real.le_sqrt (norm_nonneg _) (by positivity)).1 hz.2)
    exact (mul_le_mul_of_nonneg_left h2 hK₁₆).trans_eq (by ring)

/-- **Concentration of a function of the disorder.** Suppose `|f| ≤ K₉ B^* / N` and that along
every line of the disorder the derivative `f'` of `f` satisfies
`f'² ≤ K₁₆ (B^* / N² + B^{*2} ‖g‖² / N⁴) ‖(Δ, Δ₀)‖²`. Then for `4 k ≤ N`,
`𝔼 (f - 𝔼 f) ^ (2 k) ≤ (K k / N) ^ k`, with `K` depending only on `K₉, K₁₆`. This is the proof
of Talagrand's Proposition 3.1.17. -/
theorem exists_integral_sub_integral_pow_le_of_disorder_gradient (K₉ K₁₆ : ℝ) (hK₉ : 0 ≤ K₉)
    (hK₁₆ : 0 ≤ K₁₆) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ), M ≤ 10 * N → 4 * k ≤ N →
      ∀ f : Dis[N, M] → ℝ, Measurable f →
      (∀ d, |f d| ≤ K₉ * (N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / N) →
      (∀ d Δ : Dis[N, M], ∃ f' : ℝ, HasDerivAt (fun t : ℝ => f (d + t • Δ)) f' 0 ∧
        f' ^ 2 ≤ K₁₆ * ((N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / (N : ℝ) ^ 2 +
          (N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) ^ 2 * ‖Matrix.of d.1‖ ^ 2 /
            (N : ℝ) ^ 4) * ((∑ k, ∑ i, Δ.1 k i ^ 2) + ∑ i, Δ.2 i ^ 2)) →
      Integrable (fun d => (f d - ∫ e, f e ∂law[N, M]) ^ (2 * k)) law[N, M] ∧
        ∫ d, (f d - ∫ e, f e ∂law[N, M]) ^ (2 * k) ∂law[N, M] ≤ (K * k / N) ^ k := by
  refine ⟨4 * (64 * (K₁₆ * (768 + 768 ^ 3)) + 2 * (2 * (K₉ * (40 + 768))) ^ 2), by positivity,
    fun N M k hM hk f hf hgrowth hgrad => ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have hN : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hmp := measurePreserving_stdGaussian_shcherbinaTirozziDisorder N M
  have hCconv := convex_setOf_disorder_radius_le_and_norm_le N M (768 * N) √(768 * N)
  have hBm : Measurable fun d : Dis[N, M] => N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2 := by
    fun_prop
  have hGm : Measurable fun d : Dis[N, M] => ‖Matrix.of d.1‖ := (continuous_norm.comp
    (continuous_matrix fun k i => by fun_prop : Continuous fun d : Dis[N, M] =>
      Matrix.of d.1)).measurable
  have hS : MeasurableSet {d : Dis[N, M] | N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2 ≤
      768 * N ∧ ‖Matrix.of d.1‖ ≤ √(768 * N)} :=
    (measurableSet_le hBm measurable_const).inter (measurableSet_le hGm measurable_const)
  have hbad := measureReal_compl_disorder_radius_le_and_norm_le (N := N) (M := M) hM hN
  rw [← hmp.measureReal_preimage hS.compl.nullMeasurableSet] at hbad
  refine integrable_and_integral_sub_integral_pow_le_of_lipschitzOn_comp
    (A := √(K₁₆ * (768 + 768 ^ 3) / N)) (B := K₉ * 768) hmp hf hCconv (hmp.measurable hS) ?_ hk0
    hN0 (Real.sqrt_nonneg _) (Real.sq_sqrt (by positivity)).le hbad ?_ (fun ω hω => ?_)
    fun m hmb => integral_sub_pow_four_mul_le_of_disorder_growth hK₉ hM hN hk0 hk hf hgrowth hmb
  · have h := (probReal_compl_eq_one_sub (hmp.measurable hS)).symm.trans_le hbad
    have hexp := Real.add_one_lt_exp (by positivity : 2 * (N : ℝ) ≠ 0)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h3 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 3)
      (by linarith only [hexp, hN1] : 3 < Real.exp (2 * N))
    rw [← Real.exp_neg] at h3
    have h4 := sub_pos.2 (h.trans_lt (by linarith only [h3] : _ < (1 : ℝ)))
    rw [sub_sub_cancel] at h4
    exact h4
  · exact fun x hx y hy => abs_sub_le_mul_norm_of_disorder_gradient hK₁₆ hN (by norm_num) hgrad
      hx hy
  · refine (hgrowth _).trans ?_
    rw [div_le_iff₀ hN0, mul_assoc]
    exact mul_le_mul_of_nonneg_left hω.1 hK₉

/-- **Concentration of an observable under a random measure driven by the disorder.** The
probability measures `Γ d` depend measurably on the disorder `d = (g, g₀)`. If the averages
`m d = ∫ f ∂(Γ d)` have the growth and the derivatives of
`exists_integral_sub_integral_pow_le_of_disorder_gradient`, and `f` is concentrated around `m d`
under `Γ d`, then `f` is concentrated around the average of `m`. This gives Theorem 3.1.18 for
`R_{1,1}` with `Γ d = G d` and for `R_{1,2}` with `Γ d = G d ⊗ G d`. -/
theorem exists_integral_integral_sub_pow_le_of_disorder_gradient
    {K₉ K₁₁ K₁₆ : ℝ} (hK₉ : 0 ≤ K₉) (hK₁₁ : 0 ≤ K₁₁) (hK₁₆ : 0 ≤ K₁₆) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ), M ≤ 10 * N → 4 * k ≤ N →
      ∀ {X : Type} [MeasurableSpace X] (Γ : Dis[N, M] → Measure X)
        [∀ d, IsProbabilityMeasure (Γ d)] {f : X → ℝ}, Measurable Γ → Measurable f →
      (∀ d, |∫ p, f p ∂(Γ d)| ≤
        K₉ * (N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / N) →
      (∀ d Δ : Dis[N, M], ∃ f' : ℝ, HasDerivAt (fun t : ℝ => ∫ p, f p ∂(Γ (d + t • Δ))) f' 0 ∧
        f' ^ 2 ≤ K₁₆ * ((N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / (N : ℝ) ^ 2 +
          (N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) ^ 2 * ‖Matrix.of d.1‖ ^ 2 /
            (N : ℝ) ^ 4) * ((∑ k, ∑ i, Δ.1 k i ^ 2) + ∑ i, Δ.2 i ^ 2)) →
      (∀ d, Integrable (fun p => (f p - ∫ q, f q ∂(Γ d)) ^ (2 * k)) (Γ d) ∧
        ∫ p, (f p - ∫ q, f q ∂(Γ d)) ^ (2 * k) ∂(Γ d) ≤
          (K₁₁ * k * (N + √(∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / (N : ℝ) ^ 2) ^ k) →
      Integrable (fun d => ∫ p, (f p - ∫ e, ∫ q, f q ∂(Γ e) ∂law[N, M]) ^ (2 * k) ∂(Γ d))
          law[N, M] ∧
        ∫ d, ∫ p, (f p - ∫ e, ∫ q, f q ∂(Γ e) ∂law[N, M]) ^ (2 * k) ∂(Γ d) ∂law[N, M] ≤
          (K * k / N) ^ k := by
  obtain ⟨K₁₇, hK₁₇, h317⟩ :=
    exists_integral_sub_integral_pow_le_of_disorder_gradient K₉ K₁₆ hK₉ hK₁₆
  refine ⟨4 * (40 * K₁₁ + K₁₇), by positivity,
    fun N M k hM hk X _ Γ _ f hΓ hf hgrowth hgrad hquench => ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  have h12 := integral_integral_sub_integral_pow_le_of_radius hK₁₁ hM (by omega) Γ hΓ hf hquench
  obtain ⟨m, hm⟩ : ∃ m : Dis[N, M] → ℝ, ∀ d, ∫ q, f q ∂(Γ d) = m d := ⟨_, fun _ => rfl⟩
  have hmm : Measurable m := (funext hm) ▸
    (StronglyMeasurable.integral_of_measurable hΓ (f := fun _ => f)
      (hf.comp measurable_snd).stronglyMeasurable).measurable
  simp only [hm] at hgrowth hgrad hquench h12 ⊢
  have h17 := h317 N M k hM hk m hmm hgrowth hgrad
  set c : ℝ := ∫ e, m e ∂law[N, M]
  have hmc : Measurable fun d => ∫ p, (f p - c) ^ (2 * k) ∂(Γ d) :=
    (StronglyMeasurable.integral_of_measurable hΓ (f := fun _ p => (f p - c) ^ (2 * k))
      (((hf.sub_const c).pow_const _).comp measurable_snd).stronglyMeasurable).measurable
  have h := integral_integral_sub_pow_le_of_center (P := law[N, M]) (G := Γ) hf hk0 c hmc
    (fun d => (hquench d).1) (a := 40 * K₁₁ * k / N) (b := K₁₇ * k / N) (by positivity)
    (by positivity) h12.1 h12.2 h17.1 h17.2
  refine ⟨h.1, h.2.trans_eq ?_⟩
  congr 1
  ring

/-- **Theorem 3.1.18 (Theorem 3.1.1) for `R_{1,1}`, Eqs. (3.8), (3.57):** for `4 k ≤ N`,
`ν ((R_{1,1} - ν (R_{1,1})) ^ (2 k)) ≤ (K k / N) ^ k`, where `ν f = 𝔼 ⟨f⟩` and `K` depends only
on `κ₀, h₀, D`. -/
theorem exists_integral_shcherbinaTirozzi_selfOverlap_sub_pow_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ), κ₀ ≤ κ → |h| ≤ h₀ →
      M ≤ 10 * N → 4 * k ≤ N → (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -D * (1 + |x|) ≤ u k x) → (∀ k, Differentiable ℝ (u k)) →
      (∀ k x, |deriv (u k) x| ≤ D) → (∀ k a b, |deriv (u k) a - deriv (u k) b| ≤ D * |a - b|) →
      ∀ G : (Fin M → Fin N → ℝ) × (Fin N → ℝ) → Measure (ℝ^N),
        (∀ d, G d = volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ) →
        ∀ P : Measure ((Fin M → Fin N → ℝ) × (Fin N → ℝ)),
        P = (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1) →
        Integrable (fun d => ∫ σ, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 -
              ∫ e, ∫ τ, (N : ℝ)⁻¹ * ‖τ‖ ^ 2 ∂(G e) ∂P) ^ (2 * k) ∂(G d)) P ∧
          ∫ d, ∫ σ, ((N : ℝ)⁻¹ * ‖σ‖ ^ 2 -
              ∫ e, ∫ τ, (N : ℝ)⁻¹ * ‖τ‖ ^ 2 ∂(G e) ∂P) ^ (2 * k) ∂(G d) ∂P ≤
            (K * k / N) ^ k := by
  obtain ⟨K₉, hK₉, h319⟩ := exists_integral_sq_norm_pow_shcherbinaTirozziGibbs_le κ₀ h₀ D hκ₀
  obtain ⟨K₁₆, hK₁₆, h316⟩ :=
    exists_hasDerivAt_integral_shcherbinaTirozzi_selfOverlap_line κ₀ h₀ D hκ₀
  obtain ⟨K₁₁, hK₁₁, h335⟩ :=
    exists_integral_shcherbinaTirozzi_selfOverlap_sub_mean_pow_le κ₀ h₀ D hκ₀
  obtain ⟨K, hK, hmain⟩ :=
    exists_integral_integral_sub_pow_le_of_disorder_gradient hK₉ hK₁₁ hK₁₆
  refine ⟨K, hK, fun N M k κ h u hκ hh hM hk hu hu0 hD hud hD1 hD2 G hG P hP => ?_⟩
  subst hP
  have hum := fun k => (hu k).measurable_of_univ
  have hprob (d : Dis[N, M]) : IsProbabilityMeasure (G d) := by
    rw [hG d]
    exact isProbabilityMeasure_shcherbinaTirozziGibbs (hκ₀.trans_le hκ) hum hu0 d.1 d.2
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : k = 0 := by omega
    simp
  have hE : Measurable fun p : Dis[N, M] × ℝ^N =>
      -shcherbinaTirozziHamiltonian κ h u p.1.1 p.1.2 p.2 :=
    (measurable_shcherbinaTirozziHamiltonian κ h hum).neg
  have hsq (d : Dis[N, M]) := h319 N M 1 κ h u d.1 d.2 hκ hh hM (by omega) hum hu0 hD
  simp only [← hG, mul_one, pow_one] at hsq
  refine hmain N M k hM hk G (funext hG ▸ Measure.measurable_tilted volume hE) (by fun_prop)
    (fun d => ?_) (fun d Δ => ?_)
    fun d => h335 N M k κ h u d.1 d.2 hκ hh hM (by omega) hu hu0 hD (G d) (hG d)
  · rw [abs_of_nonneg (integral_nonneg fun τ => by positivity), integral_const_mul,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hsq d).2 (by positivity)
  · simp only [hG]
    exact h316 N M κ h u d.1 Δ.1 d.2 Δ.2 hκ hh hM hN hu hu0 hD hud hD1 hD2

/-- **Theorem 3.1.18 (Theorem 3.1.1) for `R_{1,2}`, Eqs. (3.9), (3.58):** for `4 k ≤ N`,
`ν ((R_{1,2} - ν (R_{1,2})) ^ (2 k)) ≤ (K k / N) ^ k`, where `ν f = 𝔼 ⟨f⟩` and `K` depends only
on `κ₀, h₀, D`. -/
theorem exists_integral_shcherbinaTirozzi_overlap_sub_pow_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M k : ℕ) (κ h : ℝ) (u : Fin M → ℝ → ℝ), κ₀ ≤ κ → |h| ≤ h₀ →
      M ≤ 10 * N → 4 * k ≤ N → (∀ k, ConcaveOn ℝ Set.univ (u k)) → (∀ k x, u k x ≤ 0) →
      (∀ k x, -D * (1 + |x|) ≤ u k x) → (∀ k, Differentiable ℝ (u k)) →
      (∀ k x, |deriv (u k) x| ≤ D) → (∀ k a b, |deriv (u k) a - deriv (u k) b| ≤ D * |a - b|) →
      ∀ G : (Fin M → Fin N → ℝ) × (Fin N → ℝ) → Measure (ℝ^N),
        (∀ d, G d = volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ) →
        ∀ P : Measure ((Fin M → Fin N → ℝ) × (Fin N → ℝ)),
        P = (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin N => gaussianReal 0 1) →
        Integrable (fun d => ∫ p, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ -
              ∫ e, ∫ q, (N : ℝ)⁻¹ * ⟪q.1, q.2⟫ ∂((G e).prod (G e)) ∂P) ^ (2 * k)
              ∂((G d).prod (G d))) P ∧
          ∫ d, ∫ p, ((N : ℝ)⁻¹ * ⟪p.1, p.2⟫ -
              ∫ e, ∫ q, (N : ℝ)⁻¹ * ⟪q.1, q.2⟫ ∂((G e).prod (G e)) ∂P) ^ (2 * k)
              ∂((G d).prod (G d)) ∂P ≤ (K * k / N) ^ k := by
  obtain ⟨K₉, hK₉, h319⟩ := exists_integral_sq_norm_pow_shcherbinaTirozziGibbs_le κ₀ h₀ D hκ₀
  obtain ⟨K₁₆, hK₁₆, h316⟩ :=
    exists_hasDerivAt_integral_shcherbinaTirozzi_overlap_line κ₀ h₀ D hκ₀
  obtain ⟨K₁₁, hK₁₁, h334⟩ :=
    exists_integral_shcherbinaTirozzi_overlap_sub_mean_pow_le κ₀ h₀ D hκ₀
  obtain ⟨K, hK, hmain⟩ :=
    exists_integral_integral_sub_pow_le_of_disorder_gradient hK₉ hK₁₁ hK₁₆
  refine ⟨K, hK, fun N M k κ h u hκ hh hM hk hu hu0 hD hud hD1 hD2 G hG P hP => ?_⟩
  subst hP
  have hum := fun k => (hu k).measurable_of_univ
  have hprob (d : Dis[N, M]) : IsProbabilityMeasure (G d) := by
    rw [hG d]
    exact isProbabilityMeasure_shcherbinaTirozziGibbs (hκ₀.trans_le hκ) hum hu0 d.1 d.2
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : k = 0 := by omega
    simp
  have hE : Measurable fun p : Dis[N, M] × ℝ^N =>
      -shcherbinaTirozziHamiltonian κ h u p.1.1 p.1.2 p.2 :=
    (measurable_shcherbinaTirozziHamiltonian κ h hum).neg
  have hsq (d : Dis[N, M]) := h319 N M 1 κ h u d.1 d.2 hκ hh hM (by omega) hum hu0 hD
  simp only [← hG, mul_one, pow_one] at hsq
  have hid (d : Dis[N, M]) : MemLp (fun σ : ℝ^N => σ) 2 (G d) :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 (hsq d).1
  have h1 (d : Dis[N, M]) := (hid d).integrable one_le_two
  have hGm : Measurable G := funext hG ▸ Measure.measurable_tilted volume hE
  refine hmain N M k hM hk (fun d => (G d).prod (G d)) (hGm.measure_prod hGm) (by fun_prop)
    (fun d => ?_)
    (fun d Δ => h316 N M κ h u d.1 Δ.1 d.2 Δ.2 hκ hh hM hN hu hu0 hD hud hD1 hD2
      (fun t => G (d + t • Δ)) fun t => hG _)
    fun d => h334 N M k κ h u d.1 d.2 hκ hh hM (by omega) hu hu0 hD (G d) (hG d)
  rw [integral_const_mul_inner_prod_self (h1 d), abs_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left
    ((sq_norm_integral_le_integral_sq_norm (hid d)).trans (hsq d).2) (by positivity)

end SpinGlasses
