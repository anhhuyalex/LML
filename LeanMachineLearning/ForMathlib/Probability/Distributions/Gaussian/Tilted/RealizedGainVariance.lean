/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainMean
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.TiltedChainResponse
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tilted.TiltedChainVariance
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LevelOverlapCovariance
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SampledConfiguration
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainHessian
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainSampled
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedChainSymmetry
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.LinearEnergy

/-!
# Concentration of the realized gain

Let `V 0, …, V n` be a recursion of Parisi type with Gaussian steps `L i z`, where
`V n x = log ∫ exp (v σ x) ∂ρ(σ)` for bounded linear energies `v σ` and an invariant probability
measure `ρ` on a group of configurations. For a spin glass, `x` contains the couplings and the
external field, and the spins are characters `χ k` of the group. A direction `e k` of the space of
fields with `v σ (e k) = χ k σ` makes the mean of the spin `χ k` at a level a derivative of the
function of this level.

The energy is invariant under spin flips if the group acts on the fields by linear maps `R τ` that
preserve the Gaussian steps. The squared error `(χ k σ - ⟨χ k⟩) ^ 2` of the prediction of a spin by
its mean at a level is then independent of the sampled configuration `σ`, so we may take `σ = 1`.

## Main results

* `ProbabilityTheory.fderiv_recursion_eq_levelMean`: the level means of the characters are
  derivatives.
* `ProbabilityTheory.variance_sum_sq_residual_character_le`: the bound for the variance of weighted
  sums, over the levels and over the characters, of the squared errors.

## References

* E. Marinari, J.-C. Mourrat, G. Parisi, *The Edwards–Anderson model in large dimension*, Lemma 3.4.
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
  (he1 : ∀ k, v 1 (e k) = 1)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace 𝒢]
  [MeasurableMul 𝒢] in
include hv he he1 in
/-- The energies of the directions `e k` are the characters. -/
theorem energy_apply_eq_character (k : κ) (σ : 𝒢) : v σ (e k) = ((χ k σ : ℤ) : ℝ) := by
  have h : ((χ k σ : ℤ) : ℝ) * v σ (e k) = 1 := by
    simpa only [mul_one, he, map_smul, he1, smul_eq_mul] using hv σ 1 (e k)
  rcases Int.units_eq_one_or (χ k σ) with h' | h' <;> simp only [h'] at h ⊢ <;> simp at h ⊢ <;>
    linarith

/-- The law of the chain given that the sampled configuration is `1`. -/
local notation "𝐆" => Measure.tilted (Measure.tilted (Measure.pi fun _ : Fin n => stdGaussian F)
  (tiltedChainLogDensity (fun i => L i) ζ V n)) fun y =>
    v 1 (tiltedChainPosition (fun i => L i) n y) - V n (tiltedChainPosition (fun i => L i) n y)

/-- The mean of the character `χ` at the level `j`, as a function of the steps. -/
local notation "⟪" χ "⟫[" j "]" => fun y => tiltedChainMean (fun i => L i)
  (fun _ : Fin n => stdGaussian F) ζ V
    (fun x => ∫ σ, ((Units.val (χ σ) : ℤ) : ℝ) ∂Measure.tilted ρ fun σ => v σ x) j
      (tiltedChainPosition (fun i => L i) j y)

include hV hVn hvm hvD hv he he1 in
omit [MeasurableMul 𝒢] [ρ.IsMulLeftInvariant] in
/-- The derivative of a level in the direction `e k` is the level mean of the character `χ k`. -/
theorem fderiv_recursion_eq_levelMean {j : ℕ} (hj : j ≤ n) (k : κ) (y : Fin n → F) :
    fderiv ℝ (V j) (tiltedChainPosition (fun i => L i) j y) (e k) = ⟪(χ k)⟫[j] y := by
  have hn : ∃ D₂ K, HasLipschitzHessian D D₂ K (V n) := by
    rw [funext hVn]
    exact exists_hasLipschitzHessian_log_integral_exp_clm hvm.aestronglyMeasurable hvD
  rw [fderiv_recursion_eq_tiltedChainMean (fun i => (L i).continuous.measurable)
    (fun i => integrable_exp_mul_norm_clm_stdGaussian (L i)) hV hn hj]
  simp only [funext hVn, fderiv_log_integral_exp_clm hvm.aestronglyMeasurable hvD,
    energy_apply_eq_character hv he he1]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The mean of a weighted sum of quadratic forms, written in coordinates. -/
private theorem integral_sum_mul_bilin_sum_smul_eq {Ω ι : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [Fintype ι] (b : ι → ℝ) (B : ι → Ω → E →L[ℝ] E →L[ℝ] ℝ) (s : Finset κ) (w : κ → ℝ)
    (θ : ι → κ → Ω → ℝ)
    (h : ∀ i k l, Integrable (fun y => B i y (e k) (e l) * (θ i k y * θ i l y)) Q) :
    ∫ y, ∑ i, b i * B i y (∑ k ∈ s, (w k * θ i k y) • e k) (∑ k ∈ s, (w k * θ i k y) • e k) ∂Q =
      ∑ i, b i * ∑ k ∈ s, ∑ l ∈ s, w k * w l *
        ∫ y, B i y (e k) (e l) * (θ i k y * θ i l y) ∂Q := by
  have exp (i : ι) (y : Ω) :
      B i y (∑ k ∈ s, (w k * θ i k y) • e k) (∑ k ∈ s, (w k * θ i k y) • e k) =
        ∑ k ∈ s, ∑ l ∈ s, w k * w l * (B i y (e k) (e l) * (θ i k y * θ i l y)) := by
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have i2 (i : ι) (k : κ) := integrable_finsetSum s fun l _ => (h i k l).const_mul (w k * w l)
  simp only [exp]
  rw [integral_finsetSum _ fun i _ => (integrable_finsetSum s fun k _ => i2 i k).const_mul (b i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ => i2 i k]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [integral_finsetSum _ fun l _ => (h i k l).const_mul (w k * w l)]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

include hVn hvm hvD in
omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [Group 𝒢] [MeasurableMul 𝒢] [ρ.IsMulLeftInvariant] in
/-- The last function of the recursion has a bounded first and a Lipschitz second derivative. -/
private theorem exists_hasLipschitzHessian_last : ∃ D₂ K, HasLipschitzHessian D D₂ K (V n) := by
  rw [funext hVn]
  exact exists_hasLipschitzHessian_log_integral_exp_clm hvm.aestronglyMeasurable hvD

include hV hVn hvm hvD hR hv he in
/-- Under the symmetry `τ`, the second derivative of a level in the directions `e k` and `e l` is
multiplied by the values of the characters `χ k` and `χ l` at `τ`. -/
theorem fderiv_fderiv_level_comp_symmetry {j : ℕ} (hj : j ≤ n) (k l : κ)
    (τ : 𝒢) (y : Fin n → F) :
    fderiv ℝ (fderiv ℝ (V j)) (tiltedChainPosition (fun i => L i) j fun i => Θ τ i (y i))
        (e k) (e l) = ((χ k τ : ℤ) : ℝ) * ((χ l τ : ℤ) : ℝ) *
      fderiv ℝ (fderiv ℝ (V j)) (tiltedChainPosition (fun i => L i) j y) (e k) (e l) := by
  obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion
    (fun i => (L i).continuous.measurable) (fun i => integrable_exp_mul_norm_clm_stdGaussian (L i))
    hV (exists_hasLipschitzHessian_last hVn hvm hvD) hj
  have hΘ (τ : 𝒢) (i : Fin n) : MeasurePreserving (Θ τ i).toHomeomorph.toMeasurableEquiv
      (stdGaussian F) (stdGaussian F) :=
    ⟨(Θ τ i).continuous.measurable, stdGaussian_map (Θ τ i)⟩
  have hR' (τ : 𝒢) (i : Fin n) (x : E) (z : F) :
      R τ (x + L i z) = R τ x + L i ((Θ τ i).toHomeomorph.toMeasurableEquiv z) :=
    (map_add _ _ _).trans (congrArg _ (hR τ i z))
  have h1 := h.fderiv_fderiv_map_of_invariant (R τ) (recursion_comp_eq_of_symmetry (hΘ τ) (hR' τ)
    hV (fun x => by rw [hVn, hVn, integral_exp_comp_of_mul_symmetry (e := fun σ x => v σ x)
      (Θ := fun τ => R τ) hv]) hj) (tiltedChainPosition (fun i => L i) j y) (e k) (e l)
  have h4 := tiltedChainPosition_comp_symmetry (map_zero (R τ)) (hR' τ) hj y
  rw [he, he] at h1
  simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h1
  refine (congrArg (fun x => fderiv ℝ (fderiv ℝ (V j)) x (e k) (e l)) h4).trans ?_
  rw [← h1]
  rcases Int.units_eq_one_or (χ k τ) with h2 | h2 <;>
    rcases Int.units_eq_one_or (χ l τ) with h3 | h3 <;> simp [h2, h3]

include hV hVn hvm hvD hR hv he he1 in
/-- For the law given that the sampled configuration is `1`, the product of two residuals with the
weight `V j''(X j)(e k, e l)` is integrable, and the conditional covariance can replace it. -/
private theorem integrable_and_integral_mul_residual_eq
    (hχ : ∀ k, Measurable fun σ => ((χ k σ : ℤ) : ℝ)) {j : ℕ} (hj : j ≤ n) (k l : κ) :
    Integrable (fun y => fderiv ℝ (fderiv ℝ (V j)) (tiltedChainPosition (fun i => L i) j y)
        (e k) (e l) * ((1 - ⟪(χ k)⟫[j] y) * (1 - ⟪(χ l)⟫[j] y))) 𝐆 ∧
      ∫ y, fderiv ℝ (fderiv ℝ (V j)) (tiltedChainPosition (fun i => L i) j y) (e k) (e l) *
          ((1 - ⟪(χ k)⟫[j] y) * (1 - ⟪(χ l)⟫[j] y)) ∂𝐆 =
        ∫ y, fderiv ℝ (fderiv ℝ (V j)) (tiltedChainPosition (fun i => L i) j y) (e k) (e l) *
          (⟪(χ k * χ l)⟫[j] y - ⟪(χ k)⟫[j] y * ⟪(χ l)⟫[j] y) ∂𝐆 := by
  have hn := exists_hasLipschitzHessian_last hVn hvm hvD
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
  obtain ⟨D₂, K, h⟩ := exists_hasLipschitzHessian_of_recursion hA hexp hV hn hj
  have hB := (h.continuous_fderiv_fderiv_apply (e k) (e l)).measurable.comp
    (measurable_tiltedChainPosition hA j)
  have hBb (y : Fin n → F) := h.norm_fderiv_fderiv_apply_le
    (tiltedChainPosition (fun i => L i) j y) (e k) (e l)
  have := isProbabilityMeasure_tilted_tiltedChain_of_symmetry (ρ := ρ) (A := fun i => L i)
    (v := fun σ x => v σ x) hV hVn hΘ hR' hv hvu hvi hA hVm hi fun τ => map_zero _
  refine ⟨?_, integral_mul_residual_mul_residual_eq (ρ := ρ) (A := fun i => L i)
    (v := fun σ x => v σ x) hV hVn hΘ hR' hv hvu hvi (hχ k) (hχ l) hA hVm hi (fun τ => map_zero _)
    hj hB hBb (fun y y' hy => ?_) fun τ y => ?_⟩
  · have h2 (k : κ) := (h.lipschitzWith_fderiv_apply (e k)).continuous.measurable.comp
      (measurable_tiltedChainPosition hA j)
    have h3 (k : κ) (y : Fin n → F) := (norm_sub_le (1 : ℝ) _).trans (add_le_add norm_one.le
      (ContinuousLinearMap.le_of_opNorm_le _ (h.norm_fderiv_le
        (tiltedChainPosition (fun i => L i) j y)) (e k)))
    simp only [← fderiv_recursion_eq_levelMean hV hVn hvm hvD hv he he1 hj]
    exact .of_bound (hB.mul (((h2 k).const_sub 1).mul ((h2 l).const_sub 1))).aestronglyMeasurable _
      (ae_of_all _ fun y => norm_mul_le_of_le (hBb y) (norm_mul_le_of_le (h3 k y) (h3 l y)))
  · simp only [dependsOn_tiltedChainPosition (fun i => L i) j hy]
  · exact fderiv_fderiv_level_comp_symmetry hV hVn hvm hvD hR hv he hj k l τ y

include hV hVn hvm hvD hR hv he he1 in
/-- **Concentration of level averages of the realized gain.** Let `m k i` be the mean of the
character `χ k` at the level `i + 1`. Given that the sampled configuration is `1`, the realized gain
is `1 - (1 - m k i) ^ 2`. The variance of `∑ i, a i * ∑ k ∈ s, w k * (1 - m k i) ^ 2` is at most
`4 * ∑ i, a i ^ 2 / (ζ (i + 1) - ζ i)` times the quadratic form in `w` of the matrix with the
entries `𝔼 B k l * C k l`, where `B k l = V (i + 1)''(X (i + 1))(e k, e l)` is the response and
`C k l` the conditional covariance of the characters `χ k` and `χ l`. -/
theorem variance_sum_sq_residual_character_le (hζ0 : 0 ≤ ζ 0) (hζ : ∀ i < n, ζ i < ζ (i + 1))
    (hζn : ζ n = 1) (hχ : ∀ k, Measurable fun σ => ((χ k σ : ℤ) : ℝ)) (s : Finset κ) (w : κ → ℝ)
    (a : Fin n → ℝ) :
    Var[fun y => ∑ i, a i * ∑ k ∈ s, w k * (1 - ⟪(χ k)⟫[(i + 1 : ℕ)] y) ^ 2; 𝐆] ≤
      4 * ∑ i : Fin n, a i ^ 2 / (ζ (i + 1) - ζ i) * ∑ k ∈ s, ∑ l ∈ s, w k * w l *
        ∫ y, fderiv ℝ (fderiv ℝ (V (i + 1)))
            (tiltedChainPosition (fun i => L i) (i + 1) y) (e k) (e l) *
          (⟪(χ k * χ l)⟫[(i + 1 : ℕ)] y - ⟪(χ k)⟫[(i + 1 : ℕ)] y * ⟪(χ l)⟫[(i + 1 : ℕ)] y) ∂𝐆 := by
  have key (i : Fin n) (k l : κ) :=
    integrable_and_integral_mul_residual_eq hV hVn hvm hvD hR hv he he1 hχ i.isLt k l
  have hpos (x u : E) : 0 ≤ fderiv ℝ (fderiv ℝ (V n)) x u u := by
    rw [funext hVn]
    exact fderiv_fderiv_log_integral_exp_clm_self_nonneg hvm.aestronglyMeasurable hvD x u
  obtain ⟨X, hX⟩ := exists_clm_eq_tiltedChainPosition L
  have h := (memLp_and_variance_sum_sq_residual_le hV
    (exists_hasLipschitzHessian_last hVn hvm hvD) hζ0 hζ hζn hpos (v 1) hX s e (fun _ => 1) w a
    fun _ _ => rfl).2
  simp only [hX, fderiv_recursion_eq_levelMean hV hVn hvm hvD hv he he1 (Fin.isLt _)] at h
  refine h.trans_eq (congrArg (4 * ·) ?_)
  exact (integral_sum_mul_bilin_sum_smul_eq _ _ s w _ fun i k l => (key i k l).1).trans (by
    simp only [fun i k l => (key i k l).2])

end ProbabilityTheory
