/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMean
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.TiltedChainSquaredResponse
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.RealizedGainVariance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.TiltedChainCovariance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.TiltedChainResponse
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LevelOverlapCovariance
import LeanMachineLearning.ForMathlib.Probability.Gibbs.OverlapCovarianceBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainHessian
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMartingale
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainSampled
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LinearEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted

/-!
# The matrix inequality for the fluctuations of overlaps

This file proves the matrix inequality of Marinari, Mourrat and Parisi for a recursion of Parisi
type with finitely many levels and Gaussian steps. A small Gaussian field at every spin makes the
overlaps of two replicas concentrate: their covariance matrix, averaged over the levels, is at most
a multiple of the identity plus a matrix with a small diagonal. No assumption on the interactions is
needed, except for the symmetry.

With `δ = 1 / K` and a field of variance `c² = 2 κ / n` at each level, the average over the levels
is at most `5 / (2 κ δ²)` times the identity plus a matrix with a diagonal of at most
`13 δ + 10 / (δ² n)`. The last term is not in the paper. It comes from the finite number of levels.

## Main results

* `ProbabilityTheory.exists_posSemidef_sum_overlap_covariance_le_of_symmetry`: the inequality.

## References

* E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards–Anderson model in large dimension*,
  Proposition 3.1.
-/

public section

open MeasureTheory Function
open scoped NNReal

namespace ProbabilityTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {n : ℕ}
  {L : Fin n → F →L[ℝ] E} {ζ : ℕ → ℝ} {V : ℕ → E → ℝ} {D : ℝ≥0}
  {𝒢 : Type*} [Group 𝒢] [MeasurableSpace 𝒢] [MeasurableMul 𝒢] {ρ : Measure 𝒢}
  [ρ.IsMulLeftInvariant] [IsProbabilityMeasure ρ] {v : 𝒢 → E →L[ℝ] ℝ} {R : 𝒢 → E →L[ℝ] E}
  {Θ : 𝒢 → Fin n → F ≃ₗᵢ[ℝ] F}
  (hV : ∀ (i : Fin n) x,
    V i x = logMeanExp (fun z => V (i + 1) (x + L i z)) (stdGaussian F) (ζ i))
  (hVn : ∀ x, V n x = Real.log (∫ σ, Real.exp (v σ x) ∂ρ))
  (hvm : StronglyMeasurable v) (hvD : ∀ σ, ‖v σ‖ ≤ D)
  (hR : ∀ τ i z, R τ (L i z) = L i (Θ τ i z)) (hv : ∀ τ σ x, v (τ * σ) (R τ x) = v σ x)
  {κ : Type*} {χ : κ → 𝒢 →* ℤˣ} {e : κ → E} (he : ∀ τ k, R τ (e k) = ((χ k τ : ℤ) : ℝ) • e k)
  (he1 : ∀ k, v 1 (e k) = 1) (hχ : ∀ k, Measurable fun σ => ((χ k σ : ℤ) : ℝ))

/-- The law of the chain. -/
local notation "𝐏" => Measure.tilted (Measure.pi fun _ : Fin n => stdGaussian F)
  (tiltedChainLogDensity (fun i => L i) ζ V n)

/-- The law of the chain given that the sampled configuration is `1`. -/
local notation "𝐆" => Measure.tilted (Measure.tilted (Measure.pi fun _ : Fin n => stdGaussian F)
  (tiltedChainLogDensity (fun i => L i) ζ V n)) fun y =>
    v 1 (tiltedChainPosition (fun i => L i) n y) - V n (tiltedChainPosition (fun i => L i) n y)

/-- The mean of the character `χ` at the level `j`, as a function of the steps. -/
local notation "⟪" χ "⟫[" j "]" => fun y => tiltedChainMean (fun i => L i)
  (fun _ : Fin n => stdGaussian F) ζ V
    (fun x => ∫ σ, ((Units.val (χ σ) : ℤ) : ℝ) ∂Measure.tilted ρ fun σ => v σ x) j
      (tiltedChainPosition (fun i => L i) j y)

/-- The matrix of the second derivatives at the level `j`, as a function of the steps. -/
local notation "𝐁[" j ", " y "]" => Matrix.of fun k l => fderiv ℝ (fderiv ℝ (V j))
  (tiltedChainPosition (fun i => L i) j y) (e k) (e l)

/-- The matrix of the conditional covariances of the characters at the level `j`. -/
local notation "𝐂[" j ", " y "]" => Matrix.of fun k l =>
  ⟪(χ k * χ l)⟫[j] y - ⟪(χ k)⟫[j] y * ⟪(χ l)⟫[j] y

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Group 𝒢] [MeasurableMul 𝒢]
  [ρ.IsMulLeftInvariant] in
include hVn hvm hvD in
/-- The last function of the recursion is convex with a bounded and Lipschitz second derivative. -/
private theorem regular_and_convex_last : (∃ D₂ K, HasLipschitzHessian D D₂ K (V n)) ∧
    ∀ x u, 0 ≤ fderiv ℝ (fderiv ℝ (V n)) x u u := by
  rw [funext hVn]
  exact ⟨exists_hasLipschitzHessian_log_integral_exp_clm hvm.aestronglyMeasurable hvD,
    fderiv_fderiv_log_integral_exp_clm_self_nonneg hvm.aestronglyMeasurable hvD⟩

include hV hVn hvm hvD hR hv

/-- The symmetries act on a chain with Gaussian steps by measure preserving maps, and the regularity
assumptions of the general theorems about chains with symmetries hold. -/
private theorem chain_symmetry_facts : (∀ j ≤ n, Measurable (V j)) ∧
    (∀ (i : Fin n) x, Integrable (fun z => Real.exp (ζ i * V (i + 1) (x + L i z)))
      (stdGaussian F)) ∧ IsProbabilityMeasure 𝐆 ∧ IsProbabilityMeasure 𝐏 ∧
    (∀ {f : (Fin n → F) → ℝ}, Measurable f → ∀ {C : ℝ}, (∀ y, |f y| ≤ C) →
      (∀ τ y, f (fun i => Θ τ i (y i)) = f y) → ∫ y, f y ∂𝐆 = ∫ y, f y ∂𝐏) ∧
    (∀ {ψ : 𝒢 →* ℤˣ}, (Measurable fun σ => ((ψ σ : ℤ) : ℝ)) → ∀ j ≤ n, Measurable ⟪ψ⟫[j] ∧
      (∀ y, |⟪ψ⟫[j] y| ≤ 1) ∧ ∀ τ y, ⟪ψ⟫[j] (fun i => Θ τ i (y i)) = (ψ τ : ℤ) * ⟪ψ⟫[j] y) ∧
    ∀ {ψ φ : 𝒢 →* ℤˣ}, (Measurable fun σ => ((ψ σ : ℤ) : ℝ)) →
      (Measurable fun σ => ((φ σ : ℤ) : ℝ)) → ∀ j ≤ n,
        ∫ y, ⟪(ψ * φ)⟫[j] y ^ 2 ∂𝐆 - (∫ y, ⟪ψ⟫[j] y ^ 2 ∂𝐆) * ∫ y, ⟪φ⟫[j] y ^ 2 ∂𝐆 =
          ∫ y, (⟪(ψ * φ)⟫[j] y - ⟪ψ⟫[j] y * ⟪φ⟫[j] y) ^ 2 ∂𝐆 +
            cov[fun y => 2 * ⟪ψ⟫[j] y - ⟪ψ⟫[j] y ^ 2, fun y => 2 * ⟪φ⟫[j] y - ⟪φ⟫[j] y ^ 2; 𝐆] -
              2 * ∫ y, ⟪ψ⟫[j] y * ⟪φ⟫[j] y * (⟪(ψ * φ)⟫[j] y - ⟪ψ⟫[j] y * ⟪φ⟫[j] y) ∂𝐆 := by
  obtain ⟨hn, -⟩ := regular_and_convex_last hVn hvm hvD
  have hA (i : Fin n) : Measurable (L i) := (L i).continuous.measurable
  have hexp (i : Fin n) := integrable_exp_mul_norm_clm_stdGaussian (L i)
  have hVm (j : ℕ) (hj : j ≤ n) : Measurable (V j) := by
    obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn hj
    exact h.differentiable.continuous.measurable
  have hvu : Measurable (uncurry fun σ x => v σ x) :=
    (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      ((hvm.comp_measurable measurable_fst).prodMk measurable_snd.stronglyMeasurable)).measurable
  have hΘ (τ : 𝒢) (i : Fin n) : MeasurePreserving (Θ τ i).toHomeomorph.toMeasurableEquiv
      (stdGaussian F) (stdGaussian F) :=
    ⟨(Θ τ i).continuous.measurable, stdGaussian_map (Θ τ i)⟩
  have hR' (τ : 𝒢) (i : Fin n) (x : E) (z : F) :
      R τ (x + L i z) = R τ x + L i ((Θ τ i).toHomeomorph.toMeasurableEquiv z) :=
    (map_add _ _ _).trans (congrArg _ (hR τ i z))
  have hvi := integrable_exp_clm_apply (hvm.aestronglyMeasurable (μ := ρ)) hvD
  have hi := integrable_exp_mul_recursion hA hexp hV hn
  refine ⟨hVm, hi, isProbabilityMeasure_tilted_tiltedChain_of_symmetry (ρ := ρ)
    (A := fun i => L i) (v := fun σ x => v σ x) hV hVn hΘ hR' hv hvu hvi hA hVm hi
      fun τ => map_zero _, isProbabilityMeasure_tilted_tiltedChainLogDensity hA hVm hi hV le_rfl,
    fun hf _ hC hfΘ => integral_tilted_tiltedChain_eq_of_symmetry (ρ := ρ) (A := fun i => L i)
      (v := fun σ x => v σ x) hV hVn hΘ hR' hv hvu hvi hA hVm hi (fun τ => map_zero _) hf hC hfΘ,
    fun hψ j hj => ?_, fun hψ hφ j hj => integral_sq_levelMean_mul_sub_eq (ρ := ρ)
      (A := fun i => L i) (v := fun σ x => v σ x) hV hVn hΘ hR' hv hvu hvi hψ hφ hA hVm hi
        (fun τ => map_zero _) hj⟩
  obtain ⟨h1, h2, -, h3⟩ := levelMean_character_symmetry (ρ := ρ) (A := fun i => L i)
    (v := fun σ x => v σ x) hV hVn hΘ hR' hv hvu hvi hψ hA hVm hi (fun τ => map_zero _) hj
  exact ⟨h1, h2, h3⟩

include he he1

/-- At every level and every position, the first and the second derivative in the direction `e k`
are at most `1`. -/
private theorem fderiv_le_one (hζ : ∀ i < n, ζ i ≤ ζ (i + 1)) (hζn : ζ n = 1) {j : ℕ} (hj : j ≤ n)
    (x : E) (k : κ) :
    |fderiv ℝ (V j) x (e k)| ≤ 1 ∧ fderiv ℝ (fderiv ℝ (V j)) x (e k) (e k) ≤ 1 := by
  obtain ⟨-, hi, -⟩ := chain_symmetry_facts hV hVn hvm hvD hR hv
  have hv1 (σ : 𝒢) : v σ (e k) ^ 2 = 1 := by
    rw [energy_apply_eq_character hv he he1]
    rcases Int.units_eq_one_or (χ k σ) with h | h <;> simp [h]
  have h1 := le_of_abs_le (abs_tiltedChainMean_le (f := fun x => ∫ σ, v σ (e k) ^ 2
    ∂Measure.tilted ρ fun σ => v σ x) (C := 1) hi (fun x => norm_integral_tilted_le_of_ae_norm_le
      (Y := fun σ => v σ (e k) ^ 2) (integrable_exp_clm_apply hvm.aestronglyMeasurable hvD x)
        (ae_of_all _ fun σ => by simp [hv1])) hj x)
  obtain ⟨h2, -, h3⟩ := fderiv_fderiv_recursion_mem_Icc hV hVn hvm hvD hζ hζn hj x (e k)
  exact ⟨(sq_le_one_iff_abs_le_one _).1 (h2.trans h1),
    h3.trans ((sub_le_self _ (sq_nonneg _)).trans h1)⟩

omit [MeasurableMul 𝒢] [ρ.IsMulLeftInvariant] hR in
/-- The response matrix and the conditional covariance matrix of the characters are comparable. -/
private theorem posSemidef_level_matrices [Finite κ] (hζ : ∀ i < n, ζ i ≤ ζ (i + 1))
    (hζn : ζ n = 1) {j : ℕ} (hj : j ≤ n) (y : Fin n → F) :
    (𝐂[j, y] : Matrix κ κ ℝ).PosSemidef ∧
      ((𝐁[j, y] : Matrix κ κ ℝ) - ζ j • 𝐂[j, y]).PosSemidef := by
  obtain ⟨h1, h2, -⟩ := posSemidef_covariance_and_response hV hVn hvm hvD hζ hζn hj e
    (tiltedChainPosition (fun i => L i) j y) (B := 𝐁[j, y]) (C := 𝐂[j, y]) (fun _ _ => rfl)
    fun k l => by
      simp only [fderiv_recursion_eq_levelMean hV hVn hvm hvD hv he he1 hj,
        energy_apply_eq_character hv he he1, Matrix.of_apply, mul_apply, Units.val_mul,
        Int.cast_mul]
  exact ⟨h1, h2⟩

include hχ

omit he he1 in
/-- The entries of the two matrices are square integrable. -/
private theorem memLp_level_matrices {j : ℕ} (hj : j ≤ n) (k l : κ) :
    MemLp (fun y => (𝐁[j, y] : Matrix κ κ ℝ) k l) 2 𝐆 ∧
      MemLp (fun y => (𝐂[j, y] : Matrix κ κ ℝ) k l) 2 𝐆 := by
  obtain ⟨-, -, hP, -, -, hmean, -⟩ := chain_symmetry_facts hV hVn hvm hvD hR hv
  obtain ⟨hn, -⟩ := regular_and_convex_last hVn hvm hvD
  have hA (i : Fin n) : Measurable (L i) := (L i).continuous.measurable
  obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA
    (fun i => integrable_exp_mul_norm_clm_stdGaussian (L i)) hV hn hj
  have hχψ : Measurable fun σ => (((χ k * χ l) σ : ℤ) : ℝ) := by
    simp only [mul_apply, Units.val_mul, Int.cast_mul]
    exact (hχ k).mul (hχ l)
  obtain ⟨m1, b1, -⟩ := hmean (hχ k) j hj
  obtain ⟨m2, b2, -⟩ := hmean (hχ l) j hj
  obtain ⟨m3, b3, -⟩ := hmean hχψ j hj
  exact ⟨.of_bound ((h.continuous_fderiv_fderiv_apply (e k) (e l)).measurable.comp
      (measurable_tiltedChainPosition hA j)).aestronglyMeasurable _
        (ae_of_all _ fun y => h.norm_fderiv_fderiv_apply_le _ _ _),
    .of_bound (m3.sub (m1.mul m2)).aestronglyMeasurable (1 + 1 * 1) (ae_of_all _ fun y =>
      (norm_sub_le _ _).trans (add_le_add (b3 y) (norm_mul_le_of_le (b1 y) (b2 y))))⟩

omit he he1 in
/-- The means of the products of level means of characters are the same for both laws, and the
increments of the level means of one character are orthogonal. -/
private theorem integral_levelMean_sq_facts : (∀ j ≤ n, ∀ k l,
      ∫ y, ⟪(χ k * χ l)⟫[j] y ^ 2 ∂𝐆 = ∫ y, ⟪(χ k * χ l)⟫[j] y ^ 2 ∂𝐏) ∧
    (∀ j ≤ n, ∀ k, ∫ y, ⟪(χ k)⟫[j] y ^ 2 ∂𝐆 = ∫ y, ⟪(χ k)⟫[j] y ^ 2 ∂𝐏) ∧
    ∀ i j, i ≤ j → j ≤ n → ∀ k, ∫ y, (⟪(χ k)⟫[j] y - ⟪(χ k)⟫[i] y) ^ 2 ∂𝐆 =
      ∫ y, ⟪(χ k)⟫[j] y ^ 2 ∂𝐆 - ∫ y, ⟪(χ k)⟫[i] y ^ 2 ∂𝐆 := by
  obtain ⟨hVm, hi, -, -, hinv, hmean, -⟩ := chain_symmetry_facts hV hVn hvm hvD hR hv
  have hu (ψ : 𝒢 →* ℤˣ) (τ : 𝒢) : ((ψ τ : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (ψ τ) with h | h <;> simp [h]
  have hsq {ψ : 𝒢 →* ℤˣ} (hψ : Measurable fun σ => ((ψ σ : ℤ) : ℝ)) (j : ℕ) (hj : j ≤ n) :
      ∫ y, ⟪ψ⟫[j] y ^ 2 ∂𝐆 = ∫ y, ⟪ψ⟫[j] y ^ 2 ∂𝐏 := by
    obtain ⟨m1, b1, s1⟩ := hmean hψ j hj
    refine hinv (m1.pow_const 2) (C := 1) (fun y => ?_) fun τ y => ?_
    · rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (b1 y)
    · exact (congrArg (· ^ 2) (s1 τ y)).trans (by rw [mul_pow, hu, one_mul])
  refine ⟨fun j hj k l => hsq ?_ j hj, fun j hj k => hsq (hχ k) j hj, fun i j hij hj k => ?_⟩
  · simp only [mul_apply, Units.val_mul, Int.cast_mul]
    exact (hχ k).mul (hχ l)
  · obtain ⟨m1, b1, s1⟩ := hmean (hχ k) j hj
    obtain ⟨m2, b2, s2⟩ := hmean (hχ k) i (hij.trans hj)
    have hA (i : Fin n) : Measurable (L i) := (L i).continuous.measurable
    have hvu : Measurable (uncurry fun σ x => v σ x) :=
      (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable ((hvm.comp_measurable
        measurable_fst).prodMk measurable_snd.stronglyMeasurable)).measurable
    have hm := measurable_integral_tilted_uncurry (ρ := ρ) (v := fun σ x => v σ x) hvu (hχ k)
    have hb := abs_integral_character_tilted_le (ρ := ρ) (v := fun σ x => v σ x)
      (integrable_exp_clm_apply hvm.aestronglyMeasurable hvD) (χ k)
    rw [hsq (hχ k) j hj, hsq (hχ k) i (hij.trans hj)]
    refine (hinv ((m1.sub m2).pow_const 2) (C := (1 + 1) ^ 2) (fun y => ?_) fun τ y => ?_).trans
      (integral_sq_sub_levelAverage_eq hA hVm hi hV
        (fun j hj => measurable_tiltedChainMean hA hVm hm hj)
        (fun j hj => abs_tiltedChainMean_le hi hb hj) (fun i => tiltedChainMean_apply i) hij hj)
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (b1 y) (b2 y))) 2
    · have hr {t : ℝ} (ht : t ^ 2 = 1) (a b : ℝ) : (t * a - t * b) ^ 2 = (a - b) ^ 2 := by
        rw [← mul_sub, mul_pow, ht, one_mul]
      exact (congrArg (· ^ 2) (congrArg₂ (· - ·) (s1 τ y) (s2 τ y))).trans (hr (hu _ τ) _ _)

/-- The variance of a weighted sum of squared residuals over a set `s` of levels, if the levels are
`j / n`. -/
private theorem variance_sum_sq_residual_le [Fintype κ] (hζ0 : 0 ≤ ζ 0)
    (hstep : ∀ i < n, ζ (i + 1) - ζ i = 1 / n) (hζ1 : ∀ i < n, ζ i < ζ (i + 1)) (hζn : ζ n = 1)
    (w : κ → ℝ) (s : Finset (Fin n)) :
    Var[fun y => ∑ i ∈ s, ∑ k, w k * (1 - ⟪(χ k)⟫[(i + 1 : ℕ)] y) ^ 2; 𝐆] ≤
      4 * n * ∑ i ∈ s, ∑ k, ∑ l, w k * w l * ∫ y, (𝐁[(i + 1 : ℕ), y] : Matrix κ κ ℝ) k l *
        (𝐂[(i + 1 : ℕ), y] : Matrix κ κ ℝ) k l ∂𝐆 := by
  have h := variance_sum_sq_residual_character_le hV hVn hvm hvD hR hv he he1 hζ0 hζ1 hζn
    hχ Finset.univ w fun i => if i ∈ s then 1 else 0
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h
  have hs (X : Fin n → ℝ) : 4 * ∑ i, (if i ∈ s then (1 : ℝ) else 0) ^ 2 /
      (ζ (i + 1) - ζ i) * X i = 4 * n * ∑ i ∈ s, X i := by
    rw [mul_assoc, Finset.mul_sum s, ← Finset.univ_inter s, ← Finset.sum_ite_mem]
    refine congrArg (4 * ·) (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hi : i ∈ s <;> simp [hi, hstep i i.isLt]
  exact h.trans_eq (hs _)

omit he1 hχ in
/-- The means of the squared second derivatives are the same for both laws. -/
private theorem integral_sq_fderiv_fderiv_eq {j : ℕ} (hj : j ≤ n) (k l : κ) :
    ∫ y, (𝐁[j, y] : Matrix κ κ ℝ) k l * (𝐁[j, y] : Matrix κ κ ℝ) k l ∂𝐆 =
      ∫ y, fderiv ℝ (fderiv ℝ (V j)) (tiltedChainPosition (fun i => L i) j y) (e k) (e l) ^ 2
        ∂𝐏 := by
  obtain ⟨-, -, -, -, hinv, -⟩ := chain_symmetry_facts hV hVn hvm hvD hR hv
  obtain ⟨hreg, -⟩ := regular_and_convex_last hVn hvm hvD
  obtain ⟨D₂, K', h⟩ := exists_hasLipschitzHessian_of_recursion
    (fun i => (L i).continuous.measurable)
    (fun i => integrable_exp_mul_norm_clm_stdGaussian (L i)) hV hreg hj
  refine (integral_congr_ae (ae_of_all _ fun y => (pow_two _).symm)).trans
    (hinv (((h.continuous_fderiv_fderiv_apply (e k) (e l)).measurable.comp
      (measurable_tiltedChainPosition (fun i => (L i).continuous.measurable) j)).pow_const 2)
        (C := (D₂ * ‖e k‖ * ‖e l‖) ^ 2) (fun y => ?_) fun τ y => ?_)
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.norm_fderiv_fderiv_apply_le _ _ _) 2
  · have h1 := fderiv_fderiv_level_comp_symmetry hV hVn hvm hvD hR hv he hj k l τ y
    refine (congrArg (· ^ 2) h1).trans ?_
    rcases Int.units_eq_one_or (χ k τ) with h2 | h2 <;>
      rcases Int.units_eq_one_or (χ l τ) with h3 | h3 <;> simp [h2, h3]

/-- **The matrix inequality for the fluctuations of the overlaps.** Let `V 0, …, V n` be a recursion
of Parisi type with Gaussian steps `L i z` and the weights `ζ j = j / n`, where `n = K * q`. It
starts from the log-partition function `V n` of linear energies `v σ`, for an invariant probability
measure on a group, and a symmetry of the group acts by the linear maps `R τ` and by isometries of
the steps. Let `χ k` be finitely many characters with values `±1`, let `e k` be the corresponding
directions, and let every step map `L i` send an orthonormal family `f i` to `c` times the family
`e`.

Let `⟨χ⟩ j` be the mean of a character at the level `j`. The matrix with the entries
`𝔼 ⟨χ k χ l⟩² - 𝔼 ⟨χ k⟩² 𝔼 ⟨χ l⟩²` is the covariance matrix of the overlaps of two replicas that
separate at the level `j`. The sum of these matrices over the levels `1, …, n` is at most
`5 K² / c²` times the identity plus a positive semidefinite matrix whose diagonal entries are at
most `13 q + 10 K²`. -/
theorem exists_posSemidef_sum_overlap_covariance_le_of_symmetry [Finite κ] [DecidableEq κ]
    {K q : ℕ} (hn : n = K * q) (hq : 0 < q) (hK : 0 < K) (hζ : ∀ j ≤ n, ζ j = j / n)
    {f : Fin n → κ → F} (hf : ∀ i, Orthonormal ℝ (f i)) {c : ℝ} (hc : c ≠ 0)
    (hL : ∀ i k, L i (f i k) = c • e k) :
    ∃ S : Matrix κ κ ℝ, S.PosSemidef ∧ (∀ k, S k k ≤ 13 * q + 10 * K ^ 2) ∧
      ((5 * K ^ 2 * (c ^ 2)⁻¹) • (1 : Matrix κ κ ℝ) + S - ∑ i : Fin n, Matrix.of fun k l =>
        ∫ y, ⟪(χ k * χ l)⟫[(i + 1 : ℕ)] y ^ 2 ∂𝐏 -
          (∫ y, ⟪(χ k)⟫[(i + 1 : ℕ)] y ^ 2 ∂𝐏) *
            ∫ y, ⟪(χ l)⟫[(i + 1 : ℕ)] y ^ 2 ∂𝐏).PosSemidef := by
  have := Fintype.ofFinite κ
  have hn0 : (0 : ℝ) < n := by rw [hn]; exact_mod_cast Nat.mul_pos hK hq
  have hstep (i : ℕ) (hi : i < n) : ζ (i + 1) - ζ i = 1 / n := by
    rw [hζ _ hi, hζ _ hi.le]
    push_cast
    ring
  have hζ1 (i : ℕ) (hi : i < n) : ζ i < ζ (i + 1) := by
    rw [← sub_pos, hstep i hi]
    positivity
  have hζn : ζ n = 1 := by rw [hζ n le_rfl, div_self hn0.ne']
  have hζ0 (i : ℕ) (hi : i < n) : 0 ≤ ζ i := by
    rw [hζ i hi.le]
    positivity
  obtain ⟨-, -, hP, -, hinv, hmean, hcov⟩ := chain_symmetry_facts hV hVn hvm hvD hR hv
  obtain ⟨hs1, hs2, hinc⟩ := integral_levelMean_sq_facts hV hVn hvm hvD hR hv hχ
  have hmat {j : ℕ} (hj : j ≤ n) (y : Fin n → F) := posSemidef_level_matrices (κ := κ) hV hVn hvm
    hvD hv he he1 (fun i hi => (hζ1 i hi).le) hζn hj y
  have hmem {j : ℕ} (hj : j ≤ n) (k l : κ) := memLp_level_matrices (e := e) hV hVn hvm hvD hR hv hχ
    hj k l
  have hder {j : ℕ} (hj : j ≤ n) (x : E) (k : κ) := fderiv_le_one hV hVn hvm hvD hR hv he he1
    (fun i hi => (hζ1 i hi).le) hζn hj x k
  obtain ⟨hreg, hpos⟩ := regular_and_convex_last hVn hvm hvD
  obtain ⟨R', hR', hd, hBB⟩ := exists_posSemidef_sum_integral_sq_fderiv_fderiv_le (e := e) hV hreg
    hζ0 hpos (fun x k => (hder le_rfl x k).1) (fun j hj x k => (hder hj x k).2) hf hc hL
  have hC1 (j : ℕ) (hj : j ≤ n) (y : Fin n → F) (k : κ) : (𝐂[j, y] : Matrix κ κ ℝ) k k ≤ 1 := by
    have h : Measurable fun σ => (((χ k * χ k) σ : ℤ) : ℝ) := by simp
    exact (sub_le_self _ (mul_self_nonneg _)).trans (le_of_abs_le ((hmean h j hj).2.1 y))
  have key := exists_posSemidef_sum_overlap_covariance_le (μ := 𝐆) (m := fun j k => ⟪(χ k)⟫[j])
    (B := fun j y => 𝐁[j, y]) (C := fun j y => 𝐂[j, y]) (r := (c ^ 2)⁻¹) (R := R')
    (W := fun j => Matrix.of fun k l => ∫ y, ⟪(χ k * χ l)⟫[j] y ^ 2 ∂𝐆 -
      (∫ y, ⟪(χ k)⟫[j] y ^ 2 ∂𝐆) * ∫ y, ⟪(χ l)⟫[j] y ^ 2 ∂𝐆) hn hq hK
    (fun j hj k => (hmean (hχ k) j hj).1) (fun j hj k => (hmean (hχ k) j hj).2.1)
    (fun j hj k l => (hmem hj k l).1) (fun j hj k l => (hmem hj k l).2)
    (fun j hj y => (hmat hj y).1) hC1
    (fun j hj y => by simpa only [hζ j hj] using (hmat hj y).2)
    (fun j hj k l => by simpa only [Matrix.of_apply, pow_two] using hcov (hχ k) (hχ l) j hj)
    (variance_sum_sq_residual_le hV hVn hvm hvD hR hv he he1 hχ
      (hζ0 0 (by exact_mod_cast hn0)) hstep hζ1 hζn) hinc hR' hd (by
      convert hBB using 2
      ext k l
      simp only [Matrix.sum_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun j hj => integral_sq_fderiv_fderiv_eq hV hVn hvm hvD
        hR hv he (j := j) (by
        rw [Finset.mem_range] at hj; omega) k l)
  obtain ⟨S, h1, h2, h3⟩ := key
  refine ⟨S, h1, h2, ?_⟩
  convert h3 using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  ext k l
  simp only [Matrix.of_apply, hs1 _ i.isLt, hs2 _ i.isLt]

end ProbabilityTheory
