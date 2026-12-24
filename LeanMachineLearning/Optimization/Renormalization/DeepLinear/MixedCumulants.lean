/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.MixedConcentration
public import LeanMachineLearning.ForMathlib.Probability.Moments.ThirdMoment
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector

/-!
# Third cumulants of the kernels of deep linear networks

The third joint cumulant of kernel entries is `O(width⁻²)` at every depth, for fully connected
networks and for any mixing (convolution, skip). This is the statement used in Appendix D.3 of
Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*
(2024), following S. Yaida, *Non-Gaussian processes and neural networks at finite widths* (2020).
The fourth cumulant is then also `O(width⁻²)` by the fourth moment concentration.

## Main results

* `NeuralNetwork.DeepLinear.integral_normalizedGram_layer_third`: at width `n` the third central
  moment of one layer is `n⁻²` times that at width one.
* `NeuralNetwork.DeepLinear.exists_abs_integral_third_mixedLinearLaw_le`: the bound at every
  depth.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace NeuralNetwork.DeepLinear

variable {A C : Type*} [Fintype C]

variable {v : C → ℝ}

/-- The third central moment of one layer of width `n`, as an integral over one output row. -/
private lemma integral_layer_third_eq {ι : Type*} [Fintype ι] {n : ℕ} (Cw : ℝ≥0) (D : A → ι → ℝ)
    (hn : 0 < n) (g : Fin 6 → A) :
    let S : Matrix (Fin 6) (Fin 6) ℝ := fun e f => (Cw : ℝ) * normalizedGram (D ∘ g) e f
    let φ := fun (e f : Fin 6) (u : EuclideanSpace ℝ (Fin 6)) => u e * u f - S e f
    ∫ y : A → Fin n → ℝ, (normalizedGram y (g 0) (g 1) - (Cw : ℝ) * normalizedGram D (g 0) (g 1))
          * (normalizedGram y (g 2) (g 3) - (Cw : ℝ) * normalizedGram D (g 2) (g 3))
          * (normalizedGram y (g 4) (g 5) - (Cw : ℝ) * normalizedGram D (g 4) (g 5))
        ∂(layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
          (fun q e => (DenseLayer.ofParams q).preactivation (D e))
      = (∫ u, φ 0 1 u * φ 2 3 u * φ 4 5 u ∂multivariateGaussian 0 S) / n ^ 2 := by
  intro S φ
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 6)) S
  have hS : S.PosSemidef := (normalizedGram_posSemidef _).smul Cw.val_nonneg
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hc : ∀ i : Fin 6, MemLp (fun u : EuclideanSpace ℝ (Fin 6) => u i) 6 γ := fun i =>
    IsGaussian.memLp_dual γ (EuclideanSpace.proj i) 6 (by simp)
  have : ENNReal.HolderTriple 6 6 3 := by
    simpa only [show (2 : ℝ≥0∞) * 3 = 6 by norm_num] using ENNReal.holderTriple_two_mul 3
  have hm : ∀ e f, MemLp (φ e f) 3 γ := fun e f => by
    exact ((hc e).fun_mul (r := 3) (hc f)).sub (memLp_const (S e f))
  have h0 : ∀ e f, ∫ u, φ e f u ∂γ = 0 := fun e f => by
    have hi : Integrable (fun u : EuclideanSpace ℝ (Fin 6) => u e * u f) γ :=
      ((hc e).mono_exponent (p := 2) (by norm_num)).integrable_mul
        ((hc f).mono_exponent (p := 2) (by norm_num))
    rw [integral_sub hi (integrable_const _), integral_mul_eval_multivariateGaussian hS,
      integral_const, probReal_univ, one_smul, sub_self]
  have hT := measurePreserving_layer_rows (n := n) Cw D g
  have h' := integral_map (μ := (layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
      fun q e => (DenseLayer.ofParams q).preactivation (D e)) hT.measurable.aemeasurable
    (f := fun w => (∑ j, φ 0 1 (w j)) * (∑ j, φ 2 3 (w j)) * (∑ j, φ 4 5 (w j)) / (n : ℝ) ^ 3)
    (by fun_prop)
  rw [hT.map_eq] at h'
  have e : ∀ (y : A → Fin n → ℝ) (a b : Fin 6),
      normalizedGram y (g a) (g b) - (Cw : ℝ) * normalizedGram D (g a) (g b)
        = (∑ j, (y (g a) j * y (g b) j - S a b)) / n := fun y a b => by
    have hS' : S a b = (Cw : ℝ) * normalizedGram D (g a) (g b) := rfl
    simp only [normalizedGram_def y, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hS', sub_div, mul_div_cancel_left₀ _ hn0]
  have hY : ∀ y : A → Fin n → ℝ,
      (normalizedGram y (g 0) (g 1) - (Cw : ℝ) * normalizedGram D (g 0) (g 1))
          * (normalizedGram y (g 2) (g 3) - (Cw : ℝ) * normalizedGram D (g 2) (g 3))
          * (normalizedGram y (g 4) (g 5) - (Cw : ℝ) * normalizedGram D (g 4) (g 5))
        = (∑ j, (y (g 0) j * y (g 1) j - S 0 1)) * (∑ j, (y (g 2) j * y (g 3) j - S 2 3))
          * (∑ j, (y (g 4) j * y (g 5) j - S 4 5)) / (n : ℝ) ^ 3 := fun y => by
    rw [e, e, e]
    ring
  simp only [hY]
  refine h'.symm.trans ?_
  rw [integral_div, integral_pi_sum_mul_sum_mul_sum (hm 0 1) (hm 2 3) (hm 4 5) (h0 0 1) (h0 2 3)
    (h0 4 5), Fintype.card_fin]
  field_simp

/-- **The third central moment of one layer** of width `n` is `n⁻²` times that of the layer of
width one. -/
theorem integral_normalizedGram_layer_third {ι : Type*} [Fintype ι] {n : ℕ} (Cw : ℝ≥0)
    (D : A → ι → ℝ) (hn : 0 < n) (a b c d e f : A) :
    let F := fun (m : ℕ) (y : A → Fin m → ℝ) (a b : A) =>
      normalizedGram y a b - (Cw : ℝ) * normalizedGram D a b
    let μ := fun m : ℕ => (layerGaussianInit (⟨0, Cw⟩) ι (Fin m)).map
      (fun q e => (DenseLayer.ofParams q).preactivation (D e))
    ∫ y, F n y a b * F n y c d * F n y e f ∂μ n
      = (∫ y, F 1 y a b * F 1 y c d * F 1 y e f ∂μ 1) / n ^ 2 := by
  intro F μ
  have h := integral_layer_third_eq Cw D hn ![a, b, c, d, e, f]
  have h1 := integral_layer_third_eq Cw D one_pos ![a, b, c, d, e, f]
  simp only [Nat.cast_one, one_pow, div_one] at h1
  refine h.trans (congrArg (· / (n : ℝ) ^ 2) h1.symm)

private lemma isProbabilityMeasure_layer {ι : Type*} [Fintype ι] {n : ℕ} (Cw : ℝ≥0)
    (D : A → ι → ℝ) : IsProbabilityMeasure ((layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
      fun q e => (DenseLayer.ofParams q).preactivation (D e)) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval fun _ =>
    DenseLayer.measurable_preactivation.comp
      (measurable_id.prodMk measurable_const)).aemeasurable).2 inferInstance

/-- The kernel entries of one layer have fourth moments. -/
private lemma memLp_normalizedGram_layer {ι : Type*} [Fintype ι] {n : ℕ} (Cw : ℝ≥0)
    (D : A → ι → ℝ) (a b : A) :
    MemLp (fun y : A → Fin n → ℝ => normalizedGram y a b) 4
      ((layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
        fun q e => (DenseLayer.ofParams q).preactivation (D e)) := by
  have h8 : ∀ (e : A) (j : Fin n), MemLp (fun y : A → Fin n → ℝ => y e j) 8
      ((layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
        fun q e => (DenseLayer.ofParams q).preactivation (D e)) := fun e j => by
    set S : Matrix (Fin 1) (Fin 1) ℝ :=
      fun i k => (Cw : ℝ) * normalizedGram (D ∘ ![e]) i k
    have hc : MemLp (fun u : EuclideanSpace ℝ (Fin 1) => u 0) 8 (multivariateGaussian 0 S) :=
      by exact IsGaussian.memLp_dual _ (EuclideanSpace.proj (0 : Fin 1)) 8 (by simp)
    exact (hc.comp_measurePreserving (measurePreserving_eval
      (fun _ : Fin n => multivariateGaussian 0 S) j)).comp_measurePreserving
      (measurePreserving_layer_rows Cw D ![e])
  have : ENNReal.HolderTriple 8 8 4 := by
    simpa only [show (2 : ℝ≥0∞) * 4 = 8 by norm_num] using ENNReal.holderTriple_two_mul 4
  simp only [normalizedGram_def, div_eq_inv_mul _ ((Fintype.card _ : ℕ) : ℝ)]
  exact (memLp_finsetSum _ fun j _ => (h8 a j).fun_mul (h8 b j)).const_mul _

/-- The centred covariance of two kernel entries after one layer. -/
private lemma integral_layer_sub_mul_sub {ι : Type*} [Fintype ι] {n : ℕ} (Cw : ℝ≥0)
    (D : A → ι → ℝ) (hn : 0 < n) (a b c d : A) :
    ∫ y, (normalizedGram y a b - Cw * normalizedGram D a b)
          * (normalizedGram y c d - Cw * normalizedGram D c d)
        ∂(layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
          (fun q e => (DenseLayer.ofParams q).preactivation (D e))
      = (Cw : ℝ) ^ 2 * (normalizedGram D a c * normalizedGram D b d
          + normalizedGram D a d * normalizedGram D b c) / n := by
  set μ := (layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
    (fun q e => (DenseLayer.ofParams q).preactivation (D e))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_layer Cw D
  have h := (integral_normalizedGram_layer Cw D hn a b c d).2
  have h1 := (integral_normalizedGram_layer Cw D hn a b c d).1
  have h2 := (integral_normalizedGram_layer Cw D hn c d a b).1
  have hi : ∀ a b, Integrable (fun y : A → Fin n → ℝ => normalizedGram y a b) μ :=
    fun a b => (memLp_normalizedGram_layer Cw D a b).integrable (by norm_num)
  have hii : Integrable (fun y : A → Fin n → ℝ =>
      normalizedGram y a b * normalizedGram y c d) μ :=
    ((memLp_normalizedGram_layer Cw D a b).mono_exponent (p := 2) (by norm_num)).integrable_mul
      ((memLp_normalizedGram_layer Cw D c d).mono_exponent (p := 2) (by norm_num))
  set p := Cw * normalizedGram D a b
  set q := Cw * normalizedGram D c d
  have hexp : ∀ y : A → Fin n → ℝ, (normalizedGram y a b - p) * (normalizedGram y c d - q)
      = normalizedGram y a b * normalizedGram y c d - q * normalizedGram y a b
        - p * normalizedGram y c d + p * q := fun y => by ring
  simp only [hexp]
  rw [integral_add _ (integrable_const _), integral_sub _ ((hi c d).const_mul _),
    integral_sub hii ((hi a b).const_mul _), integral_const_mul, integral_const_mul, h, h1, h2,
    integral_const, probReal_univ, one_smul]
  · simp only [p, q]
    ring
  · exact hii.sub ((hi a b).const_mul _)
  · exact (hii.sub ((hi a b).const_mul _)).sub ((hi c d).const_mul _)

/-- **The third moment of one layer about arbitrary centres** `k`: the third moment of the
fluctuation, the covariance of the fluctuation times the deviations `Δ = Cw G - k` of the
conditional means, and the product of the deviations. -/
private lemma integral_layer_prod_sub_eq {ι : Type*} [Fintype ι] {n : ℕ} (Cw : ℝ≥0)
    (D : A → ι → ℝ) (hn : 0 < n) (a b c d e f : A) (k₁ k₂ k₃ : ℝ) :
    let μ := fun m : ℕ => (layerGaussianInit (⟨0, Cw⟩) ι (Fin m)).map
      (fun q e => (DenseLayer.ofParams q).preactivation (D e))
    let G := fun e f => normalizedGram D e f
    let cov := fun a b c d => (Cw : ℝ) ^ 2 * (G a c * G b d + G a d * G b c)
    ∫ y, (normalizedGram y a b - k₁) * (normalizedGram y c d - k₂)
          * (normalizedGram y e f - k₃) ∂μ n
      = (∫ y, (normalizedGram y a b - Cw * G a b) * (normalizedGram y c d - Cw * G c d)
            * (normalizedGram y e f - Cw * G e f) ∂μ 1) / n ^ 2
        + (cov a b c d * (Cw * G e f - k₃) + cov a b e f * (Cw * G c d - k₂)
            + cov c d e f * (Cw * G a b - k₁)) / n
        + (Cw * G a b - k₁) * (Cw * G c d - k₂) * (Cw * G e f - k₃) := by
  intro μ G cov
  have : IsProbabilityMeasure (μ n) := isProbabilityMeasure_layer Cw D
  set F := fun (y : A → Fin n → ℝ) a b => normalizedGram y a b - Cw * G a b with hF
  have hF4 : ∀ a b, MemLp (fun y => F y a b) 4 (μ n) := fun a b =>
    (memLp_normalizedGram_layer Cw D a b).sub (memLp_const _)
  have hmean : ∀ a b, ∫ y, F y a b ∂μ n = 0 := fun a b => by
    have h := (integral_normalizedGram_layer Cw D hn a b a b).1
    rw [integral_sub ((memLp_normalizedGram_layer Cw D a b).integrable (by norm_num))
      (integrable_const _), h, integral_const, probReal_univ, one_smul, sub_self]
  have hcov : ∀ a b c d, ∫ y, F y a b * F y c d ∂μ n = cov a b c d / n := fun a b c d =>
    integral_layer_sub_mul_sub Cw D hn a b c d
  have hexp : ∀ y, (normalizedGram y a b - k₁) * (normalizedGram y c d - k₂)
      * (normalizedGram y e f - k₃) = (F y a b + (Cw * G a b - k₁))
        * (F y c d + (Cw * G c d - k₂)) * (F y e f + (Cw * G e f - k₃)) := fun y => by
    simp only [hF]
    ring
  simp only [hexp]
  rw [integral_add_const_mul_add_const_mul_add_const (hF4 a b) (hF4 c d) (hF4 e f)
    (hmean a b) (hmean c d) (hmean e f), hcov, hcov, hcov,
    show ∫ y, F y a b * F y c d * F y e f ∂μ n = _ from
      integral_normalizedGram_layer_third Cw D hn a b c d e f]
  ring

private lemma abs_mul_mul_le_one_add (x y z : ℝ) :
    |x * y * z| ≤ 1 + x ^ 4 + y ^ 4 + z ^ 4 := by
  have h4 : ∀ t : ℝ, t ^ 4 = |t| ^ 4 := fun t => (Even.pow_abs (by decide) t).symm
  rw [abs_mul, abs_mul, h4 x, h4 y, h4 z]
  have key : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
    intro a b c ha hb hc
    nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
      (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a)))]
  have h3 : ∀ t : ℝ, 0 ≤ t → t ^ 3 ≤ 1 + t ^ 4 := fun t ht => by
    nlinarith [sq_nonneg (t ^ 2 - t), sq_nonneg (t - 1), pow_nonneg ht 3]
  have := key _ _ _ (abs_nonneg x) (abs_nonneg y) (abs_nonneg z)
  have := h3 _ (abs_nonneg x)
  have := h3 _ (abs_nonneg y)
  have := h3 _ (abs_nonneg z)
  have := pow_nonneg (abs_nonneg x) 4
  have := pow_nonneg (abs_nonneg y) 4
  have := pow_nonneg (abs_nonneg z) 4
  linarith

/-- The third moment of the fluctuation of a layer of width one, bounded by the diagonal of its
covariance. -/
private lemma abs_integral_layer_third_one_le {ι : Type*} [Fintype ι] (Cw : ℝ≥0) (D : A → ι → ℝ)
    (a b c d e f : A) :
    let G := fun e f => normalizedGram D e f
    let s := fun a => (Cw : ℝ) * G a a
    |∫ y : A → Fin 1 → ℝ, (normalizedGram y a b - Cw * G a b)
          * (normalizedGram y c d - Cw * G c d) * (normalizedGram y e f - Cw * G e f)
        ∂(layerGaussianInit (⟨0, Cw⟩) ι (Fin 1)).map
          (fun q e => (DenseLayer.ofParams q).preactivation (D e))|
      ≤ 1 + 27136 * ((s a ^ 4 + s b ^ 4) + (s c ^ 4 + s d ^ 4) + (s e ^ 4 + s f ^ 4)) := by
  intro G s
  set μ := (layerGaussianInit (⟨0, Cw⟩) ι (Fin 1)).map
    (fun q e => (DenseLayer.ofParams q).preactivation (D e))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_layer Cw D
  have h4 : ∀ a b, Integrable (fun y : A → Fin 1 → ℝ =>
      (normalizedGram y a b - Cw * G a b) ^ 4) μ ∧
      ∫ y, (normalizedGram y a b - Cw * G a b) ^ 4 ∂μ ≤ 27136 * (s a ^ 4 + s b ^ 4) := by
    intro a b
    refine ⟨(((memLp_normalizedGram_layer Cw D a b).sub
      (memLp_const (Cw * G a b))).integrable_norm_pow four_ne_zero).congr
        (.of_forall fun y => by simp [Even.pow_abs (show Even 4 by decide)]), ?_⟩
    have h := integral_normalizedGram_layer_pow_four_le Cw D one_pos a b
    simp only [Nat.cast_one, one_pow, div_one] at h
    exact h
  have h1 := ((integrable_const (1 : ℝ) (μ := μ)).add (h4 a b).1)
  have h2 := h1.add (h4 c d).1
  have h3 := h2.add (h4 e f).1
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h3 (.of_forall fun y => ?_)).trans ?_
  · exact abs_mul_mul_le_one_add _ _ _
  simp only [Pi.add_apply]
  rw [integral_add _ (h4 e f).1, integral_add _ (h4 c d).1,
    integral_add (integrable_const _) (h4 a b).1, integral_const, probReal_univ, one_smul]
  · linarith [(h4 a b).2, (h4 c d).2, (h4 e f).2]
  · exact h1
  · exact h2

/-- The fluctuation of one layer about its conditional mean, pointwise in the inputs. -/
private lemma abs_integral_layer_prod_sub_sub_le {ι : Type*} [Fintype ι] {n : ℕ} (Cw : ℝ≥0)
    (D : A → ι → ℝ) (hn : 0 < n) (a b c d e f : A) (k₁ k₂ k₃ : ℝ) :
    let G := fun e f => normalizedGram D e f
    let cov := fun a b c d => (Cw : ℝ) ^ 2 * (G a c * G b d + G a d * G b c)
    |∫ y, (normalizedGram y a b - k₁) * (normalizedGram y c d - k₂)
          * (normalizedGram y e f - k₃)
        ∂(layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
          (fun q e => (DenseLayer.ofParams q).preactivation (D e))
      - ((cov a b c d * (Cw * G e f - k₃) + cov a b e f * (Cw * G c d - k₂)
            + cov c d e f * (Cw * G a b - k₁)) / n
          + (Cw * G a b - k₁) * (Cw * G c d - k₂) * (Cw * G e f - k₃))|
      ≤ (1 + 27136 * (((Cw * G a a) ^ 4 + (Cw * G b b) ^ 4) + ((Cw * G c c) ^ 4
          + (Cw * G d d) ^ 4) + ((Cw * G e e) ^ 4 + (Cw * G f f) ^ 4))) / (n : ℝ) ^ 2 := by
  intro G cov
  rw [integral_layer_prod_sub_eq Cw D hn, add_assoc, add_sub_cancel_right, abs_div,
    abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity)]
  exact div_le_div_of_nonneg_right (abs_integral_layer_third_one_le Cw D a b c d e f)
    (by positivity)

section RandomInputs

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
  (Cw : ℝ≥0) (D : Ω → A → ι → ℝ)

/-- The mean of the Wishart covariance of the input kernels against a centred input kernel. -/
private lemma abs_integral_cov_mul_sub_le
    (h4 : ∀ a b, MemLp (fun ω => normalizedGram (D ω) a b) 4 μ) {g : A → A → ℝ}
    (hg : ∀ a b, g a b = ∫ ω, normalizedGram (D ω) a b ∂μ) {M κ T : ℝ} {m : ℕ}
    (hm : 0 < m) (hM : ∀ a b, |g a b| ≤ M)
    (h2 : ∀ a b c d, |∫ ω, (normalizedGram (D ω) a b - g a b)
      * (normalizedGram (D ω) c d - g c d) ∂μ| ≤ κ / m)
    (h3 : ∀ a b c d e f, |∫ ω, (normalizedGram (D ω) a b - g a b)
      * (normalizedGram (D ω) c d - g c d) * (normalizedGram (D ω) e f - g e f) ∂μ|
        ≤ T / m ^ 2) (a b c d e f : A) :
    let G := fun ω a b => normalizedGram (D ω) a b
    let J := fun ω => (G ω a c * G ω b d + G ω a d * G ω b c) * (G ω e f - g e f)
    Integrable J μ ∧ |∫ ω, J ω ∂μ| ≤ 2 * (T + 2 * M * κ) / m := by
  intro G J
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hT : 0 ≤ T := by
    have h := (abs_nonneg _).trans (h3 a a a a a a)
    exact (div_nonneg_iff.1 h).elim And.left fun h' => absurd h'.2 (not_le.2 (by positivity))
  have hb : ∀ a b c d e f, Integrable (fun ω => G ω a b * G ω c d * (G ω e f - g e f)) μ ∧
      |∫ ω, G ω a b * G ω c d * (G ω e f - g e f) ∂μ| ≤ (T + 2 * M * κ) / m := by
    intro a b c d e f
    refine ⟨((h4 a b).fun_mul (r := 2) (h4 c d)).integrable_mul
      (((h4 e f).sub (memLp_const (g e f))).mono_exponent (p := 2) (by norm_num)), ?_⟩
    have h := abs_integral_mul_mul_sub_integral_le (h4 a b) (h4 c d) (h4 e f) (M := M)
      (c := κ / m) (t := T / m ^ 2)
    simp only [← hg] at h
    refine (h (hM _ _) (hM _ _) (h2 _ _ _ _) (h2 _ _ _ _) (h3 _ _ _ _ _ _)).trans ?_
    have : T / (m : ℝ) ^ 2 ≤ T / m := div_le_div_of_nonneg_left hT hm'
      (le_self_pow₀ (Nat.one_le_cast.2 hm) two_ne_zero)
    rw [add_div, mul_div_assoc]
    linarith
  have h1 := hb a c b d e f
  have h1' := hb a d b c e f
  simp only [J, add_mul]
  refine ⟨h1.1.add h1'.1, ?_⟩
  rw [integral_add h1.1 h1'.1]
  exact ((abs_add_le _ _).trans (add_le_add h1.2 h1'.2)).trans_eq (by ring)

/-- The mean of the bound on the fluctuation of one layer of width at least `m`. -/
private lemma integral_one_add_pow_four_le
    (h4 : ∀ a b, MemLp (fun ω => normalizedGram (D ω) a b) 4 μ) {S : ℝ}
    (hS : ∀ a, ∫ ω, (Cw * normalizedGram (D ω) a a) ^ 4 ∂μ ≤ S) {m n : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (a b c d e f : A) :
    let s := fun ω a => (Cw : ℝ) * normalizedGram (D ω) a a
    let U := fun ω => 1 + 27136 * ((s ω a ^ 4 + s ω b ^ 4) + (s ω c ^ 4 + s ω d ^ 4)
      + (s ω e ^ 4 + s ω f ^ 4))
    Integrable (fun ω => U ω / (n : ℝ) ^ 2) μ ∧
      ∫ ω, U ω / (n : ℝ) ^ 2 ∂μ ≤ (1 + 27136 * (6 * S)) / m ^ 2 := by
  intro s U
  have hi : ∀ a, Integrable (fun ω => s ω a ^ 4) μ := fun a =>
    (((h4 a a).const_mul (Cw : ℝ)).integrable_norm_pow four_ne_zero).congr
      (.of_forall fun ω => by simp [s, mul_pow, Even.pow_abs (show Even 4 by decide)])
  have hab := (hi a).add (hi b)
  have hcd := (hi c).add (hi d)
  have hef := (hi e).add (hi f)
  have h2 := hab.add hcd
  have h3 := h2.add hef
  have hU : Integrable U μ := (integrable_const (μ := μ) (1 : ℝ)).add (h3.const_mul 27136)
  refine ⟨hU.div_const _, ?_⟩
  have h : ∫ ω, U ω ∂μ ≤ 1 + 27136 * (6 * S) := by
    simp only [U]
    rw [integral_add (integrable_const _) (by exact h3.const_mul 27136), integral_const,
      probReal_univ, one_smul, integral_const_mul,
      integral_add (by exact h2) (by exact hef), integral_add (by exact hab) (by exact hcd),
      integral_add (hi a) (hi b), integral_add (hi c) (hi d), integral_add (hi e) (hi f)]
    linarith [show ∫ ω, s ω a ^ 4 ∂μ ≤ S from hS a, show ∫ ω, s ω b ^ 4 ∂μ ≤ S from hS b,
      show ∫ ω, s ω c ^ 4 ∂μ ≤ S from hS c, show ∫ ω, s ω d ^ 4 ∂μ ≤ S from hS d,
      show ∫ ω, s ω e ^ 4 ∂μ ≤ S from hS e, show ∫ ω, s ω f ^ 4 ∂μ ≤ S from hS f]
  have h0 : 0 ≤ 1 + 27136 * (6 * S) := le_trans (integral_nonneg fun ω =>
    add_nonneg zero_le_one (mul_nonneg (by norm_num) (by simp only; positivity))) h
  rw [integral_div]
  exact div_le_div₀ h0 h (by have := Nat.cast_pos (α := ℝ).2 hm; positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hmn) 2)

/-- **The third moment of the kernels after one layer with random inputs** is of order
`m⁻²` when the input kernels have mean `g`, second central moments of order `1 / m`, third ones of
order `1 / m²`, and the layer has width at least `m`. -/
private lemma abs_integral_integral_layer_prod_sub_le
    (h4 : ∀ a b, MemLp (fun ω => normalizedGram (D ω) a b) 4 μ) {g : A → A → ℝ}
    (hg : ∀ a b, g a b = ∫ ω, normalizedGram (D ω) a b ∂μ) {M κ T S : ℝ} {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) (hM : ∀ a b, |g a b| ≤ M)
    (h2 : ∀ a b c d, |∫ ω, (normalizedGram (D ω) a b - g a b)
      * (normalizedGram (D ω) c d - g c d) ∂μ| ≤ κ / m)
    (h3 : ∀ a b c d e f, |∫ ω, (normalizedGram (D ω) a b - g a b)
      * (normalizedGram (D ω) c d - g c d) * (normalizedGram (D ω) e f - g e f) ∂μ|
        ≤ T / m ^ 2)
    (hS : ∀ a, ∫ ω, (Cw * normalizedGram (D ω) a a) ^ 4 ∂μ ≤ S) (a b c' d e f : A)
    (hI : Integrable (fun ω => ∫ y, (normalizedGram y a b - Cw * g a b)
        * (normalizedGram y c' d - Cw * g c' d) * (normalizedGram y e f - Cw * g e f)
      ∂(layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
        (fun q e => (DenseLayer.ofParams q).preactivation (D ω e))) μ) :
    |∫ ω, ∫ y, (normalizedGram y a b - Cw * g a b) * (normalizedGram y c' d - Cw * g c' d)
        * (normalizedGram y e f - Cw * g e f)
      ∂(layerGaussianInit (⟨0, Cw⟩) ι (Fin n)).map
        (fun q e => (DenseLayer.ofParams q).preactivation (D ω e)) ∂μ|
      ≤ (1 + 27136 * (6 * S) + (Cw : ℝ) ^ 3 * (6 * (T + 2 * M * κ) + T)) / m ^ 2 := by
  have hn : 0 < n := hm.trans_le hmn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hmn' : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
  set G := fun ω a b => normalizedGram (D ω) a b
  set J := fun ω (a b c d e f : A) =>
    (G ω a c * G ω b d + G ω a d * G ω b c) * (G ω e f - g e f)
  have hJ := abs_integral_cov_mul_sub_le D h4 hg hm hM h2 h3
  set Δ3 := fun ω => (G ω a b - g a b) * (G ω c' d - g c' d) * (G ω e f - g e f)
  have hΔ3 : Integrable Δ3 μ :=
    (((h4 a b).sub (memLp_const _)).fun_mul (r := 2)
      ((h4 c' d).sub (memLp_const _))).integrable_mul
      (((h4 e f).sub (memLp_const _)).mono_exponent (p := 2) (by norm_num))
  set rest := fun ω => (Cw : ℝ) ^ 3 * ((J ω a b c' d e f + J ω a b e f c' d
    + J ω c' d e f a b) / n + Δ3 ω)
  have hJsum := ((hJ a b c' d e f).1.add (hJ a b e f c' d).1).add (hJ c' d e f a b).1
  have hrest : Integrable rest μ := ((hJsum.div_const _).add hΔ3).const_mul _
  have hrestB : |∫ ω, rest ω ∂μ| ≤ (Cw : ℝ) ^ 3 * (6 * (T + 2 * M * κ) + T) / m ^ 2 := by
    have hJint : |∫ ω, (J ω a b c' d e f + J ω a b e f c' d + J ω c' d e f a b) ∂μ|
        ≤ 6 * (T + 2 * M * κ) / m := by
      have h1 := (hJ a b c' d e f).1.add (hJ a b e f c' d).1
      rw [integral_add (by exact h1) (hJ c' d e f a b).1,
        integral_add (hJ a b c' d e f).1 (hJ a b e f c' d).1]
      refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (hJ a b c' d e f).2
        (hJ a b e f c' d).2) (hJ c' d e f a b).2).trans_eq (by ring))
    simp only [rest]
    rw [integral_const_mul, integral_add (by exact hJsum.div_const _) hΔ3, integral_div,
      abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (Cw : ℝ) ^ 3 by positivity), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
    rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)]
    refine (add_le_add (div_le_div₀ ((abs_nonneg _).trans hJint) hJint hm' hmn')
      (h3 a b c' d e f)).trans_eq ?_
    field_simp
  have hbound := integral_one_add_pow_four_le Cw D h4 hS hm hmn a b c' d e f
  have hsplit := fun I : Ω → ℝ => fun hI : Integrable I μ =>
    show ∫ ω, I ω ∂μ = ∫ ω, (I ω - rest ω) ∂μ + ∫ ω, rest ω ∂μ by
      rw [integral_sub hI hrest, sub_add_cancel]
  rw [hsplit _ hI, add_div]
  refine (abs_add_le _ _).trans (add_le_add ?_ hrestB)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hbound.1 (.of_forall fun ω => ?_)).trans hbound.2
  refine le_of_eq_of_le ?_ (abs_integral_layer_prod_sub_sub_le Cw (D ω) hn a b c' d e f
    (Cw * g a b) (Cw * g c' d) (Cw * g e f))
  rw [Real.norm_eq_abs]
  congr 2
  simp only [rest, J, Δ3, G]
  ring

end RandomInputs

variable (Cw : ℝ≥0) (τ : C → A → A) (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ)

/-- The mean of a kernel entry is bounded by the fourth moments of the diagonal entries. -/
private lemma abs_integral_normalizedGram_le {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] (z : Ω → A → κ → ℝ) {S : ℝ} (a b : A)
    (hi : ∀ e, Integrable (fun ω => normalizedGram (z ω) e e ^ 4) μ)
    (hS : ∀ e, ∫ ω, normalizedGram (z ω) e e ^ 4 ∂μ ≤ S) :
    |∫ ω, normalizedGram (z ω) a b ∂μ| ≤ 1 + 2 * S := by
  have hpt : ∀ ω, ‖normalizedGram (z ω) a b‖
      ≤ 1 + (normalizedGram (z ω) a a ^ 4 + normalizedGram (z ω) b b ^ 4) := fun ω => by
    have hsq : ∀ s : ℝ, |s| = 1 → 0 ≤ normalizedGram (z ω) a a
        + 2 * s * normalizedGram (z ω) a b + normalizedGram (z ω) b b := fun s hs => by
      have h : 0 ≤ ∑ j, (z ω a j + s * z ω b j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
      have e : ∑ j, (z ω a j + s * z ω b j) ^ 2 = ∑ j, z ω a j * z ω a j
          + 2 * s * ∑ j, z ω a j * z ω b j + ∑ j, z ω b j * z ω b j := by
        have hs2 : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          linear_combination (z ω b j * z ω b j) * hs2
      rw [e] at h
      have := div_nonneg h (Nat.cast_nonneg (α := ℝ) (Fintype.card κ))
      simp only [add_div, mul_div_assoc] at this
      simpa only [normalizedGram_def] using this
    have h3 : ∀ t : ℝ, t ≤ 1 + t ^ 4 := fun t => by
      nlinarith [sq_nonneg (t ^ 2 - 1), sq_nonneg (t - 1)]
    have := hsq 1 abs_one
    have := hsq (-1) (by rw [abs_neg, abs_one])
    have := h3 (normalizedGram (z ω) a a)
    have := h3 (normalizedGram (z ω) b b)
    have : 0 ≤ normalizedGram (z ω) a a ^ 4 := Even.pow_nonneg (by decide) _
    have : 0 ≤ normalizedGram (z ω) b b ^ 4 := Even.pow_nonneg (by decide) _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hsum := (hi a).add (hi b)
  have hsum1 := (integrable_const (μ := μ) (1 : ℝ)).add hsum
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hsum1 (.of_forall hpt)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (by exact hsum), integral_add (hi a) (hi b),
    integral_const, probReal_univ, one_smul]
  linarith [hS a, hS b]

private lemma integral_mix_pow_four_bound (hv : ∀ c, 0 ≤ v c) (ℓ : ℕ) (a : A) {S : ℝ}
    (hS : ∀ e, ∫ z, normalizedGram z e e ^ 4 ∂mixedLinearLaw Cw τ v n D ℓ ≤ S) :
    ∫ z, ((Cw : ℝ) * ∑ c, v c * normalizedGram z (τ c a) (τ c a)) ^ 4
        ∂mixedLinearLaw Cw τ v n D ℓ ≤ ((Cw : ℝ) * ∑ c, v c) ^ 4 * S := by
  set V := ∑ c, v c
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun c _ => hv c
  have hK4 : ∀ e, Integrable (fun z => normalizedGram z e e ^ 4)
      (mixedLinearLaw Cw τ v n D ℓ) := fun e =>
    ((memLp_normalizedGram_mixedLinearLaw Cw τ n D ℓ e e).integrable_norm_pow
      four_ne_zero).congr (.of_forall fun z => by simp [Even.pow_abs (show Even 4 by decide)])
  have hpt : ∀ x : C → ℝ, (∑ c, v c * x c) ^ 4 ≤ V ^ 3 * ∑ c, v c * x c ^ 4 := fun x => by
    have key : ∀ x : C → ℝ, (∑ c, v c * x c) ^ 2 ≤ V * ∑ c, v c * x c ^ 2 := fun x =>
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun c _ => hv c)
        (fun c _ => mul_nonneg (hv c) (sq_nonneg _)) fun c _ => le_of_eq (by ring)
    calc (∑ c, v c * x c) ^ 4 = ((∑ c, v c * x c) ^ 2) ^ 2 := by ring
      _ ≤ (V * ∑ c, v c * x c ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (key x) 2
      _ = V ^ 2 * (∑ c, v c * x c ^ 2) ^ 2 := by ring
      _ ≤ V ^ 2 * (V * ∑ c, v c * (x c ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left (key _) (sq_nonneg _)
      _ = _ := by simp only [← pow_mul]; ring
  have hsum : Integrable (fun z => ∑ c, v c * normalizedGram z (τ c a) (τ c a) ^ 4)
      (mixedLinearLaw Cw τ v n D ℓ) :=
    integrable_finsetSum _ fun c _ => (hK4 _).const_mul _
  refine (integral_mono_of_nonneg (.of_forall fun z => Even.pow_nonneg (by decide) _)
    ((hsum.const_mul (V ^ 3)).const_mul ((Cw : ℝ) ^ 4)) (.of_forall fun z => ?_)).trans ?_
  · simp only [mul_pow]
    exact mul_le_mul_of_nonneg_left (hpt fun c => normalizedGram z (τ c a) (τ c a))
      (by positivity)
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun c _ => (hK4 _).const_mul _]
  have h : ∑ c, ∫ z, v c * normalizedGram z (τ c a) (τ c a) ^ 4 ∂mixedLinearLaw Cw τ v n D ℓ
      ≤ V * S := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun c _ => by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hS _) (hv c)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (pow_nonneg hV0 3))
    (by positivity)).trans_eq ?_
  ring

/-- The second and third central moments of the mixed kernels of layer `ℓ`, from those of the
kernels. -/
private lemma abs_integral_mix_le (hv : ∀ c, 0 ≤ v c) (ℓ : ℕ) {c₂ T : ℝ}
    (h2 : ∀ a b c d, |∫ z, (normalizedGram z a b
        - ∫ y, normalizedGram y a b ∂mixedLinearLaw Cw τ v n D ℓ) * (normalizedGram z c d
        - ∫ y, normalizedGram y c d ∂mixedLinearLaw Cw τ v n D ℓ)
      ∂mixedLinearLaw Cw τ v n D ℓ| ≤ c₂)
    (h3 : ∀ a b c d e f, |∫ z, (normalizedGram z a b
        - ∫ y, normalizedGram y a b ∂mixedLinearLaw Cw τ v n D ℓ) * (normalizedGram z c d
        - ∫ y, normalizedGram y c d ∂mixedLinearLaw Cw τ v n D ℓ) * (normalizedGram z e f
        - ∫ y, normalizedGram y e f ∂mixedLinearLaw Cw τ v n D ℓ)
      ∂mixedLinearLaw Cw τ v n D ℓ| ≤ T) :
    let H := fun (z : A → Fin (n ℓ) → ℝ) a b => ∑ h, v h * normalizedGram z (τ h a) (τ h b)
    let g := fun a b => ∫ z, H z a b ∂mixedLinearLaw Cw τ v n D ℓ
    (∀ a b c d, |∫ z, (H z a b - g a b) * (H z c d - g c d) ∂mixedLinearLaw Cw τ v n D ℓ|
        ≤ (∑ c, v c) ^ 2 * c₂)
      ∧ ∀ a b c d e f, |∫ z, (H z a b - g a b) * (H z c d - g c d) * (H z e f - g e f)
          ∂mixedLinearLaw Cw τ v n D ℓ| ≤ (∑ c, v c) ^ 3 * T := by
  intro H g
  set μ := mixedLinearLaw Cw τ v n D ℓ
  set X := fun (z : A → Fin (n ℓ) → ℝ) a b =>
    normalizedGram z a b - ∫ y, normalizedGram y a b ∂μ
  have hK4 : ∀ a b, MemLp (fun z => normalizedGram z a b) 4 μ := fun a b =>
    memLp_normalizedGram_mixedLinearLaw Cw τ n D ℓ a b
  have hX4 : ∀ a b, MemLp (fun z => X z a b) 4 μ := fun a b => (hK4 a b).sub (memLp_const _)
  have hsub : ∀ z a b, H z a b - g a b = ∑ h, v h * X z (τ h a) (τ h b) := fun z a b => by
    have hg : g a b = ∑ h, v h * ∫ y, normalizedGram y (τ h a) (τ h b) ∂μ := by
      simp only [g, H]
      rw [integral_finsetSum _ fun h _ => ((hK4 _ _).integrable (by norm_num)).const_mul _]
      simp_rw [integral_const_mul]
    rw [hg, ← Finset.sum_sub_distrib]
    simp only [X, mul_sub]
  simp only [hsub]
  refine ⟨fun a b c d => ?_, fun a b c d e f => abs_integral_sum_mul_sum_mul_sum_le hv
    (fun _ _ _ => ((hX4 _ _).fun_mul (r := 2) (hX4 _ _)).integrable_mul
      ((hX4 _ _).mono_exponent (p := 2) (by norm_num))) fun _ _ _ => h3 _ _ _ _ _ _⟩
  -- the bilinear bound is the trilinear one with a constant third family
  have h := abs_integral_sum_mul_sum_mul_sum_le (μ := μ) (B := c₂) hv
    (f := fun h z => X z (τ h a) (τ h b)) (g := fun h z => X z (τ h c) (τ h d))
    (h := fun _ _ => (1 : ℝ))
    (fun _ _ _ => by
      simp only [mul_one]
      exact ((hX4 _ _).mono_exponent (p := 2) (by norm_num)).integrable_mul
        ((hX4 _ _).mono_exponent (p := 2) (by norm_num)))
    fun _ _ _ => by simpa only [mul_one] using h2 _ _ _ _
  simp only [mul_one] at h
  rw [integral_mul_const, abs_mul,
    abs_of_nonneg (Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => hv c)] at h
  rcases (Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => hv c).eq_or_lt with hV | hV
  · have hv0 : ∀ h, v h = 0 := fun h =>
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hv c).1 hV.symm h (Finset.mem_univ _)
    simp [hv0]
  · exact le_of_mul_le_mul_right (h.trans_eq (by ring)) hV

/-- The means of the mixed kernels are bounded. -/
private lemma abs_integral_mix_mean_le (hv : ∀ c, 0 ≤ v c) (ℓ : ℕ) {S : ℝ}
    (hS : ∀ e, ∫ z, normalizedGram z e e ^ 4 ∂mixedLinearLaw Cw τ v n D ℓ ≤ S) (a b : A) :
    |∫ z, ∑ c, v c * normalizedGram z (τ c a) (τ c b) ∂mixedLinearLaw Cw τ v n D ℓ|
      ≤ (∑ c, v c) * (1 + 2 * S) := by
  have hK4 : ∀ a b, MemLp (fun z => normalizedGram z a b) 4 (mixedLinearLaw Cw τ v n D ℓ) :=
    fun a b => memLp_normalizedGram_mixedLinearLaw Cw τ n D ℓ a b
  have hi : ∀ a b, Integrable (fun z => normalizedGram z a b) (mixedLinearLaw Cw τ v n D ℓ) :=
    fun a b => (hK4 a b).integrable (by norm_num)
  have hb : ∀ c, |∫ z, normalizedGram z (τ c a) (τ c b) ∂mixedLinearLaw Cw τ v n D ℓ|
      ≤ 1 + 2 * S := fun c =>
    abs_integral_normalizedGram_le (fun z => z) _ _ (fun e =>
      ((hK4 e e).integrable_norm_pow four_ne_zero).congr
        (.of_forall fun z => by simp [Even.pow_abs (show Even 4 by decide)])) hS
  rw [integral_finsetSum _ fun c _ => (hi _ _).const_mul _, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [integral_const_mul, abs_mul, abs_of_nonneg (hv c)]
  exact mul_le_mul_of_nonneg_left (hb c) (hv c)

/-- At the input layer the kernels are deterministic. -/
private lemma integral_third_mixedLinearLaw_zero (a b c d e f : A) :
    let k := fun a b => ∫ y, normalizedGram y a b ∂mixedLinearLaw Cw τ v n D 0
    ∫ z, (normalizedGram z a b - k a b) * (normalizedGram z c d - k c d)
        * (normalizedGram z e f - k e f) ∂mixedLinearLaw Cw τ v n D 0 = 0 := by
  intro k
  have hk : ∀ a b, k a b = normalizedGram D a b := fun a b => by
    simp only [k, mixedLinearLaw_zero]
    exact integral_dirac' _ _ (measurable_normalizedGram_apply a b).stronglyMeasurable
  set F := fun z : A → Fin (n 0) → ℝ => (normalizedGram z a b - k a b)
    * (normalizedGram z c d - k c d) * (normalizedGram z e f - k e f) with hF
  have hFm : Measurable F := (((measurable_normalizedGram_apply a b).sub_const _).mul
    ((measurable_normalizedGram_apply c d).sub_const _)).mul
    ((measurable_normalizedGram_apply e f).sub_const _)
  have h0 : ∫ z, F z ∂mixedLinearLaw Cw τ v n D 0 = 0 := by
    rw [mixedLinearLaw_zero, integral_dirac' F D hFm.stronglyMeasurable]
    simp only [F, hk, sub_self, zero_mul]
  exact h0

variable [Nonempty C]

/-- One step of the induction on the depth for the third cumulants. -/
private lemma abs_integral_third_mixedLinearLaw_succ_le (hv : ∀ c, 0 ≤ v c) (ℓ : ℕ)
    {T F S : ℝ} {m : ℕ} (hm0 : 0 < m) (hm : ∀ i, m ≤ n i)
    (hT : ∀ a b c d e f : A,
      let k := fun a b => ∫ y, normalizedGram y a b ∂mixedLinearLaw Cw τ v n D ℓ
      |∫ z, (normalizedGram z a b - k a b) * (normalizedGram z c d - k c d)
          * (normalizedGram z e f - k e f) ∂mixedLinearLaw Cw τ v n D ℓ| ≤ T / m ^ 2)
    (hF : ∀ a b : A, ∫ z, (normalizedGram z a b
        - ∫ y, normalizedGram y a b ∂mixedLinearLaw Cw τ v n D ℓ) ^ 4
        ∂mixedLinearLaw Cw τ v n D ℓ ≤ F / m ^ 2)
    (hS : ∀ a, ∫ z, normalizedGram z a a ^ 4 ∂mixedLinearLaw Cw τ v n D ℓ ≤ S)
    (a b c d e f : A) :
    let k := fun a b => ∫ y, normalizedGram y a b ∂mixedLinearLaw Cw τ v n D (ℓ + 1)
    let V := ∑ c, v c
    |∫ z, (normalizedGram z a b - k a b) * (normalizedGram z c d - k c d)
        * (normalizedGram z e f - k e f) ∂mixedLinearLaw Cw τ v n D (ℓ + 1)|
      ≤ (1 + 27136 * (6 * (((Cw : ℝ) * V) ^ 4 * S))
        + (Cw : ℝ) ^ 3 * (6 * (V ^ 3 * T + 2 * (V * (1 + 2 * S)) * (V ^ 2 * ((F + 1) / 2)))
          + V ^ 3 * T)) / m ^ 2 := by
  intro k V
  have hn : ∀ i, 0 < n i := fun i => hm0.trans_le (hm i)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  set μ := mixedLinearLaw Cw τ v n D ℓ
  have hK4 : ∀ a b, MemLp (fun z => normalizedGram z a b) 4 μ := fun a b =>
    memLp_normalizedGram_mixedLinearLaw Cw τ n D ℓ a b
  obtain ⟨h2, h3⟩ := abs_integral_mix_le Cw τ n D hv ℓ (c₂ := (F + 1) / 2 / m)
    (T := T / m ^ 2)
    (fun a b c d => abs_integral_mul_le_of_integral_pow_four_le hm'
      ((hK4 a b).sub (memLp_const _)) ((hK4 c d).sub (memLp_const _)) (hF a b) (hF c d))
    hT
  set H := fun (z : A → Fin (n ℓ) → ℝ) a b => ∑ h, v h * normalizedGram z (τ h a) (τ h b)
  set h := fun a b => ∫ z, H z a b ∂μ with hh
  have hgram : ∀ z a b, normalizedGram (mixFeatures τ v z) a b = H z a b := fun z a b =>
    normalizedGram_mixFeatures τ hv (hn ℓ) z a b
  have hk : ∀ a b, k a b = Cw * h a b := fun a b => by
    have e := integral_normalizedGram_mixedLinearLaw_succ Cw τ n D hv hn ℓ a b
    simp only [k, hh, H]
    rw [e, integral_finsetSum _ fun c _ => ((hK4 _ _).integrable (by norm_num)).const_mul _]
    simp_rw [integral_const_mul]
    rfl
  have hH4 : ∀ a b, MemLp (fun z => H z a b) 4 μ := fun a b =>
    memLp_finsetSum _ fun c _ => (hK4 _ _).const_mul _
  have hM : ∀ a b, |h a b| ≤ V * (1 + 2 * S) := fun a b =>
    abs_integral_mix_mean_le Cw τ n D hv ℓ hS a b
  set G := fun y : A → Fin (n (ℓ + 1)) → ℝ => (normalizedGram y a b - k a b)
    * (normalizedGram y c d - k c d) * (normalizedGram y e f - k e f) with hG
  have hGm : Measurable G := (((measurable_normalizedGram_apply a b).sub_const _).mul
    ((measurable_normalizedGram_apply c d).sub_const _)).mul
    ((measurable_normalizedGram_apply e f).sub_const _)
  have hGi : Integrable G (mixedLinearLaw Cw τ v n D (ℓ + 1)) := by
    have h4 : ∀ a b, MemLp (fun y => normalizedGram y a b - k a b) 4
        (mixedLinearLaw Cw τ v n D (ℓ + 1)) := fun a b =>
      (memLp_normalizedGram_mixedLinearLaw Cw τ n D _ a b).sub (memLp_const _)
    exact ((h4 a b).fun_mul (r := 2) (h4 c d)).integrable_mul
      ((h4 e f).mono_exponent (p := 2) (by norm_num))
  have hIi := integrable_integral_mixedLinearLaw_succ Cw τ n D ℓ hGm hGi
  rw [integral_mixedLinearLaw_succ Cw τ n D ℓ hGm hGi]
  simp only [G, hk] at hIi ⊢
  refine (abs_integral_integral_layer_prod_sub_le Cw (fun z => mixFeatures τ v z) (μ := μ)
    (g := h) (M := V * (1 + 2 * S)) (κ := V ^ 2 * ((F + 1) / 2)) (T := V ^ 3 * T)
    (S := ((Cw : ℝ) * V) ^ 4 * S) ?_ ?_ hm0 (hm (ℓ + 1)) hM ?_ ?_ ?_ a b c d e f hIi)
  · simpa only [hgram] using hH4
  · simp only [hgram, h, implies_true]
  · simp only [hgram]
    exact fun a b c d => (h2 a b c d).trans_eq (by simp only [V]; ring)
  · simp only [hgram]
    exact fun a b c d e f => (h3 a b c d e f).trans_eq (by simp only [V]; ring)
  · simp only [hgram]
    exact fun a => integral_mix_pow_four_bound Cw τ n D hv ℓ a hS

/-- **Third cumulants of the kernels are of order `width⁻²`** at every depth, uniformly in the
widths and the inputs, as used in Appendix D.3 of the thesis. -/
theorem exists_abs_integral_third_mixedLinearLaw_le (hv : ∀ c, 0 ≤ v c) (g : ℝ) (ℓ : ℕ) :
    ∃ B : ℝ, ∀ (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ), (∀ a, normalizedGram D a a ≤ g) →
      ∀ m : ℕ, 0 < m → (∀ i, m ≤ n i) → ∀ a b c d e f : A,
        let k := fun a b => ∫ y, normalizedGram y a b ∂mixedLinearLaw Cw τ v n D ℓ
        |∫ z, (normalizedGram z a b - k a b) * (normalizedGram z c d - k c d)
            * (normalizedGram z e f - k e f) ∂mixedLinearLaw Cw τ v n D ℓ| ≤ B / m ^ 2 := by
  induction ℓ with
  | zero =>
    refine ⟨0, ?_⟩
    intro n D _ m _ _ a b c d e f k
    rw [integral_third_mixedLinearLaw_zero, abs_zero, zero_div]
  | succ ℓ ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨F, hF⟩ := exists_integral_sub_pow_four_mixedLinearLaw_le Cw τ hv g ℓ
    set V := ∑ c, v c
    set S := (105 * ((Cw : ℝ) * V) ^ 4) ^ ℓ * g ^ 4
    refine ⟨1 + 27136 * (6 * (((Cw : ℝ) * V) ^ 4 * S))
      + (Cw : ℝ) ^ 3 * (6 * (V ^ 3 * T + 2 * (V * (1 + 2 * S)) * (V ^ 2 * ((F + 1) / 2)))
        + V ^ 3 * T), ?_⟩
    intro n D hg m hm0 hm a b c d e f
    exact abs_integral_third_mixedLinearLaw_succ_le Cw τ n D hv ℓ hm0 hm (hT n D hg m hm0 hm)
      (hF n D hg m hm0 hm) (integral_normalizedGram_self_pow_four_mixedLinearLaw_le Cw τ n D hv
        (fun i => hm0.trans_le (hm i)) hg ℓ) a b c d e f

end NeuralNetwork.DeepLinear
