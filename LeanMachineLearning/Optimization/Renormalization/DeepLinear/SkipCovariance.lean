/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PiNormPow
public import LeanMachineLearning.ForMathlib.Probability.Moments.ReweightedMean
public import LeanMachineLearning.Optimization.Renormalization.DeepLinear.SkipKernel

/-!
# Large width posterior kernels of deep linear networks with skip connections

For the networks of `SkipKernel.lean`, the covariance of the kernels of two layers is
`g l l' (G_ac G_bd + G_ad G_bc) / r` to leading order, where `g` solves a linear recursion. Hence a
reweighting of the output kernel changes the mean kernel of every layer by a multiple of
`G (Φ + Φᵀ) G`, with `Φ` the derivative of the reweighting. This is Conjecture 1 for linear
networks with skip connections, argued in Appendix D.5 of J. Zavatone-Veth, *Statistical mechanics
of Bayesian inference and learning in neural networks* (2024).

## Main results

* `NeuralNetwork.DeepLinear.tendsto_mul_covariance_skipLinearLaw`: the covariance limit.
* `NeuralNetwork.DeepLinear.tendsto_mul_reweighted_kernel_sub_skipLinearLaw`: the posterior mean
  kernel of every layer.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal

namespace NeuralNetwork.DeepLinear

variable {A : Type*} (Cw : ℝ≥0) {v : ℕ → ℕ → ℝ} (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ) {k : ℕ → ℝ}

/-- The product of two centred kernels of given layers. -/
lemma integrable_centred_mul (t l l' : ℕ) (a b c d : A) (x y : ℝ) :
    Integrable (fun z => (normalizedGram (z l) a b - x) * (normalizedGram (z l') c d - y))
      (skipLinearLaw Cw v n D t) :=
  (((memLp_normalizedGram_skipLinearLaw Cw n D t l a b).sub (memLp_const x)).mono_exponent
    (p := 2) (by norm_num)).integrable_mul
    (((memLp_normalizedGram_skipLinearLaw Cw n D t l' c d).sub (memLp_const y)).mono_exponent
      (p := 2) (by norm_num))

/-- A weighted sum of centred kernels against a centred kernel. -/
private lemma integral_sum_centred_mul (t : ℕ) (s : Finset ℕ) (w μ : ℕ → ℝ) (l' : ℕ)
    (a b c d : A) (y : ℝ) :
    Integrable (fun z => (∑ l ∈ s, w l * (normalizedGram (z l) a b - μ l))
      * (normalizedGram (z l') c d - y)) (skipLinearLaw Cw v n D t) ∧
    ∫ z, (∑ l ∈ s, w l * (normalizedGram (z l) a b - μ l)) * (normalizedGram (z l') c d - y)
        ∂skipLinearLaw Cw v n D t
      = ∑ l ∈ s, w l * ∫ z, (normalizedGram (z l) a b - μ l) * (normalizedGram (z l') c d - y)
          ∂skipLinearLaw Cw v n D t := by
  have hi : ∀ l, Integrable (fun z => w l * ((normalizedGram (z l) a b - μ l)
      * (normalizedGram (z l') c d - y))) (skipLinearLaw Cw v n D t) := fun l =>
    (integrable_centred_mul Cw n D t l l' a b c d _ _).const_mul _
  simp only [sum_mul, mul_assoc]
  refine ⟨integrable_finsetSum _ fun l _ => hi l, ?_⟩
  rw [integral_finsetSum _ fun l _ => hi l]
  simp_rw [integral_const_mul]

/-- **The cross covariance of a new layer** with an earlier one, at finite width. -/
private lemma integral_centred_mul_succ (hv : ∀ t l, 0 ≤ v t l) (hn : ∀ l, 0 < n l)
    (hk : ∀ t, k (t + 1) = Cw * ∑ l ∈ range (t + 1), v t l * k l) (t : ℕ) {l' : ℕ} (hl' : l' ≤ t)
    (a b c d : A) :
    ∫ z, (normalizedGram (z (t + 1)) a b - k (t + 1) * normalizedGram D a b)
        * (normalizedGram (z l') c d - k l' * normalizedGram D c d)
        ∂skipLinearLaw Cw v n D (t + 1)
      = Cw * ∑ l ∈ range (t + 1), v t l *
          ∫ z, (normalizedGram (z l) a b - k l * normalizedGram D a b)
            * (normalizedGram (z l') c d - k l' * normalizedGram D c d)
            ∂skipLinearLaw Cw v n D t := by
  set G := normalizedGram D
  have hF : Measurable fun z : (l : ℕ) → A → Fin (n l) → ℝ =>
      (normalizedGram (z (t + 1)) a b - k (t + 1) * G a b)
        * (normalizedGram (z l') c d - k l' * G c d) := by fun_prop
  rw [(integral_skipLinearLaw_succ Cw n D t hF
    (integrable_centred_mul Cw n D _ _ _ a b c d _ _)).2,
    ← (integral_sum_centred_mul Cw n D t _ _ _ l' a b c d _).2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have : IsProbabilityMeasure ((layerGaussianInit (⟨0, Cw⟩ : InitHyperparams)
      (Σ l : Fin (t + 1), Fin (n l)) (Fin (n (t + 1)))).map
        (fun q e => (DenseLayer.ofParams q).preactivation (skipFeatures v n t z e))) :=
    (Measure.isProbabilityMeasure_map_iff (Measurable.of_eval fun _ =>
      DenseLayer.measurable_preactivation.comp
        (measurable_id.prodMk measurable_const)).aemeasurable).2 inferInstance
  simp only [Function.update_self, Function.update_of_ne (show l' ≠ t + 1 by omega)]
  rw [integral_mul_const, integral_sub
    ((memLp_normalizedGram_layer Cw _ a b).integrable (by norm_num)) (integrable_const _),
    (integral_normalizedGram_layer Cw (skipFeatures v n t z) (hn (t + 1)) a b a b).1,
    integral_const, probReal_univ, one_smul]
  dsimp only
  rw [normalizedGram_skipFeatures n hv hn, ← mul_assoc]
  congr 1
  simp only [hk, mul_sub, sum_sub_distrib, mul_assoc, sum_mul]

/-- **The covariance of a new layer** with itself, at finite width: the Wishart term and the
propagated fluctuations. -/
private lemma integral_centred_mul_self_succ (hv : ∀ t l, 0 ≤ v t l) (hn : ∀ l, 0 < n l)
    (hk : ∀ t, k (t + 1) = Cw * ∑ l ∈ range (t + 1), v t l * k l) (t : ℕ) (a b c d : A) :
    let H := fun (z : (l : ℕ) → A → Fin (n l) → ℝ) (p q : A) =>
      ∑ l ∈ range (t + 1), v t l * normalizedGram (z l) p q
    let δ := fun (z : (l : ℕ) → A → Fin (n l) → ℝ) (p q : A) =>
      ∑ l ∈ range (t + 1), v t l * (normalizedGram (z l) p q - k l * normalizedGram D p q)
    ∫ z, (normalizedGram (z (t + 1)) a b - k (t + 1) * normalizedGram D a b)
        * (normalizedGram (z (t + 1)) c d - k (t + 1) * normalizedGram D c d)
        ∂skipLinearLaw Cw v n D (t + 1)
      = ∫ z, ((Cw : ℝ) ^ 2 * (H z a c * H z b d + H z a d * H z b c) / n (t + 1)
          + (Cw : ℝ) ^ 2 * (δ z a b * δ z c d)) ∂skipLinearLaw Cw v n D t := by
  intro H δ
  set G := normalizedGram D
  have hF : Measurable fun z : (l : ℕ) → A → Fin (n l) → ℝ =>
      (normalizedGram (z (t + 1)) a b - k (t + 1) * G a b)
        * (normalizedGram (z (t + 1)) c d - k (t + 1) * G c d) := by fun_prop
  rw [(integral_skipLinearLaw_succ Cw n D t hF
    (integrable_centred_mul Cw n D _ _ _ a b c d _ _)).2]
  refine integral_congr_ae (.of_forall fun z => ?_)
  set ν := (layerGaussianInit (⟨0, Cw⟩ : InitHyperparams) (Σ l : Fin (t + 1), Fin (n l))
    (Fin (n (t + 1)))).map
      (fun q e => (DenseLayer.ofParams q).preactivation (skipFeatures v n t z e))
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_eval fun _ => DenseLayer.measurable_preactivation.comp
      (measurable_id.prodMk measurable_const)).aemeasurable).2 inferInstance
  have hK4 : ∀ p q, MemLp (fun y : A → Fin (n (t + 1)) → ℝ => normalizedGram y p q) 4 ν :=
    fun p q => memLp_normalizedGram_layer Cw _ p q
  set X := fun (y : A → Fin (n (t + 1)) → ℝ) p q => normalizedGram y p q - Cw * H z p q
  have hX4 : ∀ p q, MemLp (fun y => X y p q) 4 ν := fun p q => (hK4 p q).sub (memLp_const _)
  have hX0 : ∀ p q, ∫ y, X y p q ∂ν = 0 := fun p q => by
    rw [integral_sub ((hK4 p q).integrable (by norm_num)) (integrable_const _),
      (integral_normalizedGram_layer Cw (skipFeatures v n t z) (hn (t + 1)) p q p q).1,
      integral_const, probReal_univ, one_smul]
    dsimp only
    rw [normalizedGram_skipFeatures n hv hn, sub_self]
  have hcov : ∫ y, X y a b * X y c d ∂ν
      = (Cw : ℝ) ^ 2 * (H z a c * H z b d + H z a d * H z b c) / n (t + 1) := by
    have h := integral_normalizedGram_layer_sub_mul_sub Cw (skipFeatures v n t z) (hn (t + 1))
      a b c d
    simpa only [normalizedGram_skipFeatures n hv hn] using h
  have hΔ : ∀ p q, Cw * H z p q - k (t + 1) * G p q = Cw * δ z p q := fun p q => by
    simp only [hk, H, δ, mul_sub, sum_sub_distrib, mul_assoc, sum_mul]
    rfl
  have hsplit : ∀ y : A → Fin (n (t + 1)) → ℝ,
      (normalizedGram y a b - k (t + 1) * G a b) * (normalizedGram y c d - k (t + 1) * G c d)
        = X y a b * X y c d + Cw * δ z c d * X y a b + Cw * δ z a b * X y c d
          + Cw * δ z a b * (Cw * δ z c d) := fun y => by
    simp only [← hΔ, X]
    ring
  have hXX : Integrable (fun y => X y a b * X y c d) ν :=
    ((hX4 a b).mono_exponent (p := 2) (by norm_num)).integrable_mul
      ((hX4 c d).mono_exponent (p := 2) (by norm_num))
  have h1 : ∀ x p q, Integrable (fun y => x * X y p q) ν := fun x p q =>
    ((hX4 p q).integrable (by norm_num)).const_mul x
  simp only [Function.update_self, hsplit]
  rw [integral_add _ (integrable_const _), integral_add _ (h1 _ _ _), integral_add hXX (h1 _ _ _),
    integral_const_mul, integral_const_mul, hX0, hX0, hcov, integral_const, probReal_univ,
    one_smul]
  · ring
  · exact hXX.add (h1 _ _ _)
  · exact (hXX.add (h1 _ _ _)).add (h1 _ _ _)

/-- The mean of the product of two mixed kernels, from the centred ones. -/
private lemma integral_mix_mul_mix_eq (hv : ∀ t l, 0 ≤ v t l) (hn : ∀ l, 0 < n l)
    (hk0 : k 0 = 1) (hk : ∀ t, k (t + 1) = Cw * ∑ l ∈ range (t + 1), v t l * k l) (t : ℕ)
    (a b c d : A) :
    let G := normalizedGram D
    let H := fun (z : (l : ℕ) → A → Fin (n l) → ℝ) (p q : A) =>
      ∑ l ∈ range (t + 1), v t l * normalizedGram (z l) p q
    let δ := fun (z : (l : ℕ) → A → Fin (n l) → ℝ) (p q : A) =>
      ∑ l ∈ range (t + 1), v t l * (normalizedGram (z l) p q - k l * G p q)
    ∫ z, H z a b * H z c d ∂skipLinearLaw Cw v n D t
      = ∫ z, δ z a b * δ z c d ∂skipLinearLaw Cw v n D t
        + (∑ l ∈ range (t + 1), v t l * k l) ^ 2 * (G a b * G c d) := by
  intro G H δ
  set κ := ∑ l ∈ range (t + 1), v t l * k l
  set μ := skipLinearLaw Cw v n D t
  have hsplit : ∀ (z : (l : ℕ) → A → Fin (n l) → ℝ) (p q : A), H z p q = δ z p q + κ * G p q :=
    fun z p q => by
      simp only [H, δ, κ, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun l _ => by ring
  have h2 : ∀ p q, MemLp (fun z => δ z p q) 2 μ := fun p q =>
    memLp_finsetSum _ fun l _ =>
      (((memLp_normalizedGram_skipLinearLaw Cw n D t l p q).sub
        (memLp_const _)).mono_exponent (by norm_num)).const_mul _
  have h1 : ∀ p q, Integrable (fun z => δ z p q) μ := fun p q => (h2 p q).integrable (by norm_num)
  have h00 : ∀ p q, ∫ z, δ z p q ∂μ = 0 := fun p q => by
    have hK : ∀ l, Integrable (fun z => normalizedGram (z l) p q) μ := fun l =>
      (memLp_normalizedGram_skipLinearLaw Cw n D t l p q).integrable (by norm_num)
    have hKc : ∀ l, Integrable (fun z => v t l * (normalizedGram (z l) p q - k l * G p q)) μ :=
      fun l => ((hK l).sub (integrable_const _)).const_mul _
    simp only [δ]
    rw [integral_finsetSum _ fun l _ => hKc l]
    refine sum_eq_zero fun l hl => ?_
    rw [integral_const_mul, integral_sub (hK l) (integrable_const _),
      integral_normalizedGram_skipLinearLaw Cw n D hv hn hk0 hk t
        (Nat.lt_succ_iff.1 (mem_range.1 hl)), integral_const, probReal_univ, one_smul,
      sub_self, mul_zero]
  have hXY : Integrable (fun z => δ z a b * δ z c d) μ := (h2 a b).integrable_mul (h2 c d)
  have hX := (h1 a b).mul_const (κ * G c d)
  have hY := (h1 c d).const_mul (κ * G a b)
  have hexp : ∀ z : (l : ℕ) → A → Fin (n l) → ℝ,
      (δ z a b + κ * G a b) * (δ z c d + κ * G c d) = δ z a b * δ z c d
        + δ z a b * (κ * G c d) + κ * G a b * δ z c d + κ ^ 2 * (G a b * G c d) :=
    fun z => by ring
  simp only [hsplit, hexp]
  rw [integral_add _ (integrable_const _), integral_add _ hY, integral_add hXY hX,
    integral_mul_const, integral_const_mul, h00, h00, zero_mul, mul_zero, add_zero, add_zero,
    integral_const, probReal_univ, one_smul]
  · exact hXY.add hX
  · exact (hXY.add hX).add hY

/-- The mean of the product of two mixed kernels tends to the product of the means, when the
rescaled covariance of the centred ones converges. -/
private lemma tendsto_integral_mix_mul_mix {I : Type*} {l : Filter I} {r : I → ℝ}
    (hr : Tendsto r l atTop) (n : I → ℕ → ℕ) (D : (i : I) → A → Fin (n i 0) → ℝ)
    (hv : ∀ t l, 0 ≤ v t l) (hn : ∀ i l, 0 < n i l) {G : Matrix A A ℝ}
    (hG : ∀ i, normalizedGram (D i) = G) (hk0 : k 0 = 1)
    (hk : ∀ t, k (t + 1) = Cw * ∑ l ∈ range (t + 1), v t l * k l) (t : ℕ) (a b c d : A) {L : ℝ}
    (h : Tendsto (fun i => r i * ∫ z,
      (∑ l ∈ range (t + 1), v t l * (normalizedGram (z l) a b - k l * G a b))
        * (∑ l ∈ range (t + 1), v t l * (normalizedGram (z l) c d - k l * G c d))
        ∂skipLinearLaw Cw v (n i) (D i) t) l (𝓝 L)) :
    Tendsto (fun i => ∫ z, (∑ l ∈ range (t + 1), v t l * normalizedGram (z l) a b)
        * (∑ l ∈ range (t + 1), v t l * normalizedGram (z l) c d)
        ∂skipLinearLaw Cw v (n i) (D i) t) l
      (𝓝 ((∑ l ∈ range (t + 1), v t l * k l) ^ 2 * (G a b * G c d))) := by
  set κ := ∑ l ∈ range (t + 1), v t l * k l
  set δ := fun (i : I) (z : (l : ℕ) → A → Fin (n i l) → ℝ) (p q : A) =>
    ∑ l ∈ range (t + 1), v t l * (normalizedGram (z l) p q - k l * G p q)
  have h0 : Tendsto (fun i => ∫ z, δ i z a b * δ i z c d ∂skipLinearLaw Cw v (n i) (D i) t) l
      (𝓝 0) := by
    have h' := h.mul hr.inv_tendsto_atTop
    rw [mul_zero] at h'
    refine h'.congr' ((hr.eventually_gt_atTop 0).mono fun i hi => ?_)
    rw [Pi.inv_apply, mul_comm (r i), mul_assoc, mul_inv_cancel₀ hi.ne', mul_one]
  have h' := h0.add_const (κ ^ 2 * (G a b * G c d))
  rw [zero_add] at h'
  refine h'.congr fun i => ?_
  have e := integral_mix_mul_mix_eq Cw (n i) (D i) hv (hn i) hk0 hk t a b c d
  simp only [hG i] at e
  exact e.symm

/-- A weighted double sum of covariances. -/
private lemma integral_sum_centred_mul_sum (t : ℕ) (s : Finset ℕ) (w μ ν : ℕ → ℝ)
    (a b c d : A) :
    Integrable (fun z => (∑ l ∈ s, w l * (normalizedGram (z l) a b - μ l))
      * (∑ l ∈ s, w l * (normalizedGram (z l) c d - ν l))) (skipLinearLaw Cw v n D t) ∧
    ∫ z, (∑ l ∈ s, w l * (normalizedGram (z l) a b - μ l))
        * (∑ l ∈ s, w l * (normalizedGram (z l) c d - ν l)) ∂skipLinearLaw Cw v n D t
      = ∑ m ∈ s, ∑ m' ∈ s, w m * w m' *
          ∫ z, (normalizedGram (z m) a b - μ m) * (normalizedGram (z m') c d - ν m')
          ∂skipLinearLaw Cw v n D t := by
  have hi : ∀ m m', Integrable (fun z => w m * w m' * ((normalizedGram (z m) a b - μ m)
      * (normalizedGram (z m') c d - ν m'))) (skipLinearLaw Cw v n D t) := fun m m' =>
    (integrable_centred_mul Cw n D t m m' a b c d _ _).const_mul _
  have hexp : ∀ z : (l : ℕ) → A → Fin (n l) → ℝ,
      (∑ l ∈ s, w l * (normalizedGram (z l) a b - μ l))
        * (∑ l ∈ s, w l * (normalizedGram (z l) c d - ν l))
      = ∑ m ∈ s, ∑ m' ∈ s, w m * w m' * ((normalizedGram (z m) a b - μ m)
          * (normalizedGram (z m') c d - ν m')) := fun z => by
    rw [sum_mul_sum]
    exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => by ring
  simp only [hexp]
  refine ⟨integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ => hi m m', ?_⟩
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun m' _ => hi m m']
  refine sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum _ fun m' _ => hi m m']
  simp_rw [integral_const_mul]

/-- The covariance limit of a new layer with itself. -/
private lemma tendsto_mul_covariance_self_succ {I : Type*} {l : Filter I} {r : I → ℝ}
    (hr : Tendsto r l atTop) (n : I → ℕ → ℕ) (D : (i : I) → A → Fin (n i 0) → ℝ)
    (hv : ∀ t l, 0 ≤ v t l) (hn : ∀ i l, 0 < n i l) {G : Matrix A A ℝ}
    (hG : ∀ i, normalizedGram (D i) = G) (hk0 : k 0 = 1)
    (hk : ∀ t, k (t + 1) = Cw * ∑ l ∈ range (t + 1), v t l * k l) {α : ℕ → ℝ}
    (hα : ∀ t, Tendsto (fun i => r i / n i (t + 1)) l (𝓝 (α t))) {g : ℕ → ℕ → ℝ} (t : ℕ)
    (ih : ∀ l₁ ≤ t, ∀ l₂ ≤ t, ∀ a b c d : A,
      Tendsto (fun i => r i * ∫ z, (normalizedGram (z l₁) a b - k l₁ * G a b)
          * (normalizedGram (z l₂) c d - k l₂ * G c d) ∂skipLinearLaw Cw v (n i) (D i) t) l
        (𝓝 (g l₁ l₂ * (G a c * G b d + G a d * G b c)))) (a b c d : A) :
    Tendsto (fun i => r i * ∫ z, (normalizedGram (z (t + 1)) a b - k (t + 1) * G a b)
        * (normalizedGram (z (t + 1)) c d - k (t + 1) * G c d)
        ∂skipLinearLaw Cw v (n i) (D i) (t + 1)) l
      (𝓝 (((Cw : ℝ) ^ 2 * ∑ m ∈ range (t + 1), ∑ m' ∈ range (t + 1), v t m * v t m' * g m m'
        + α t * k (t + 1) ^ 2) * (G a c * G b d + G a d * G b c))) := by
  have hδ : ∀ a b c d : A, Tendsto (fun i => r i * ∫ z,
      (∑ m ∈ range (t + 1), v t m * (normalizedGram (z m) a b - k m * G a b))
        * (∑ m ∈ range (t + 1), v t m * (normalizedGram (z m) c d - k m * G c d))
        ∂skipLinearLaw Cw v (n i) (D i) t) l
      (𝓝 ((∑ m ∈ range (t + 1), ∑ m' ∈ range (t + 1), v t m * v t m' * g m m')
        * (G a c * G b d + G a d * G b c))) := fun a b c d => by
    have h := tendsto_finsetSum (range (t + 1)) fun m hm =>
      tendsto_finsetSum (range (t + 1)) fun m' hm' =>
        (ih m (Nat.lt_succ_iff.1 (mem_range.1 hm)) m' (Nat.lt_succ_iff.1 (mem_range.1 hm'))
          a b c d).const_mul (v t m * v t m')
    have e : (∑ m ∈ range (t + 1), ∑ m' ∈ range (t + 1), v t m * v t m' * g m m')
        * (G a c * G b d + G a d * G b c) = ∑ m ∈ range (t + 1), ∑ m' ∈ range (t + 1),
          v t m * v t m' * (g m m' * (G a c * G b d + G a d * G b c)) := by
      simp only [sum_mul, mul_assoc]
    rw [e]
    refine h.congr fun i => ?_
    rw [(integral_sum_centred_mul_sum Cw (n i) (D i) t _ _ _ _ a b c d).2, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun m' _ => by ring
  have hHH := fun a b c d => tendsto_integral_mix_mul_mix Cw hr n D hv hn hG hk0 hk t a b c d
    (hδ a b c d)
  have hlim := (((hα t).mul (((hHH a c b d).add (hHH a d b c)))).const_mul ((Cw : ℝ) ^ 2)).add
    ((hδ a b c d).const_mul ((Cw : ℝ) ^ 2))
  convert hlim.congr fun i => ?_ using 2
  · rw [hk]
    ring
  have e := integral_centred_mul_self_succ Cw (n i) (D i) hv (hn i) hk t a b c d
  simp only [hG] at e
  have hH : ∀ p q : A, MemLp (fun z => ∑ m ∈ range (t + 1), v t m * normalizedGram (z m) p q) 2
      (skipLinearLaw Cw v (n i) (D i) t) := fun p q => memLp_finsetSum _ fun m _ =>
    ((memLp_normalizedGram_skipLinearLaw Cw (n i) (D i) t m p q).mono_exponent
      (by norm_num)).const_mul _
  have hi1 := ((hH a c).integrable_mul (hH b d))
  have hi2 := ((hH a d).integrable_mul (hH b c))
  have hi3 := (integral_sum_centred_mul_sum Cw (v := v) (n i) (D i) t (range (t + 1)) (v t)
    (fun m => k m * G a b) (fun m => k m * G c d) a b c d).1
  have hi4 := ((hi1.add hi2).const_mul ((Cw : ℝ) ^ 2)).div_const (n i (t + 1) : ℝ)
  simp only [Pi.add_apply, Pi.mul_apply] at hi4
  rw [e, integral_add hi4 (hi3.const_mul _), integral_div, integral_const_mul,
    integral_const_mul, integral_add (by exact hi1) (by exact hi2)]
  ring

/-- **Large-width limit of the kernel covariance with skip connections.** For all pairs of layers
`r Cov(K⁽ˡ⁾_ab, K⁽ˡ'⁾_cd) → g l l' (G_ac G_bd + G_ad G_bc)`, where `g` solves a linear
recursion. -/
theorem tendsto_mul_covariance_skipLinearLaw {I : Type*} {l : Filter I} {r : I → ℝ}
    (hr : Tendsto r l atTop) (n : I → ℕ → ℕ) (D : (i : I) → A → Fin (n i 0) → ℝ)
    (hv : ∀ t l, 0 ≤ v t l) (hn : ∀ i l, 0 < n i l) {G : Matrix A A ℝ}
    (hG : ∀ i, normalizedGram (D i) = G) (hk0 : k 0 = 1)
    (hk : ∀ t, k (t + 1) = Cw * ∑ l ∈ range (t + 1), v t l * k l) {α : ℕ → ℝ}
    (hα : ∀ t, Tendsto (fun i => r i / n i (t + 1)) l (𝓝 (α t))) {g : ℕ → ℕ → ℝ}
    (hg0 : g 0 0 = 0)
    (hg : ∀ t, ∀ l' ≤ t, g (t + 1) l' = Cw * ∑ m ∈ range (t + 1), v t m * g m l')
    (hgs : ∀ l l', g l l' = g l' l)
    (hgg : ∀ t, g (t + 1) (t + 1)
      = (Cw : ℝ) ^ 2 * ∑ m ∈ range (t + 1), ∑ m' ∈ range (t + 1), v t m * v t m' * g m m'
        + α t * k (t + 1) ^ 2) (t : ℕ) :
    ∀ l₁ ≤ t, ∀ l₂ ≤ t, ∀ a b c d : A,
      Tendsto (fun i => r i * ∫ z, (normalizedGram (z l₁) a b - k l₁ * G a b)
          * (normalizedGram (z l₂) c d - k l₂ * G c d) ∂skipLinearLaw Cw v (n i) (D i) t) l
        (𝓝 (g l₁ l₂ * (G a c * G b d + G a d * G b c))) := by
  induction t with
  | zero =>
    intro l₁ h₁ l₂ h₂ a b c d
    obtain rfl := Nat.le_zero.1 h₁
    obtain rfl := Nat.le_zero.1 h₂
    rw [hg0, zero_mul]
    refine tendsto_const_nhds.congr fun i => ?_
    have hF : Measurable fun z : (l : ℕ) → A → Fin (n i l) → ℝ =>
        (normalizedGram (z 0) a b - k 0 * G a b) * (normalizedGram (z 0) c d - k 0 * G c d) := by
      fun_prop
    rw [skipLinearLaw_zero, integral_dirac' _ _ hF.stronglyMeasurable, Function.update_self,
      hG, hk0,
      one_mul, sub_self, zero_mul, mul_zero]
  | succ t ih =>
    have hcross : ∀ l₂ ≤ t, ∀ a b c d : A, Tendsto (fun i => r i *
        ∫ z, (normalizedGram (z (t + 1)) a b - k (t + 1) * G a b)
          * (normalizedGram (z l₂) c d - k l₂ * G c d) ∂skipLinearLaw Cw v (n i) (D i) (t + 1)) l
        (𝓝 (g (t + 1) l₂ * (G a c * G b d + G a d * G b c))) := by
      intro l₂ h₂ a b c d
      have h := (tendsto_finsetSum (range (t + 1)) fun m hm => (ih m
        (Nat.lt_succ_iff.1 (mem_range.1 hm)) l₂ h₂ a b c d).const_mul (v t m)).const_mul (Cw : ℝ)
      rw [hg t l₂ h₂, mul_assoc, sum_mul]
      simp only [mul_assoc (v t _)]
      refine h.congr fun i => ?_
      have e := integral_centred_mul_succ Cw (n i) (D i) hv (hn i) hk t h₂ a b c d
      simp only [hG] at e
      rw [e, mul_left_comm (r i), mul_sum _ _ (r i)]
      exact congrArg _ (sum_congr rfl fun m _ => by ring)
    intro l₁ h₁ l₂ h₂ a b c d
    rcases l.eq_or_neBot with rfl | hl
    · exact tendsto_bot
    obtain ⟨i₀⟩ := l.nonempty_of_neBot
    have hsymm : ∀ x y : A, G x y = G y x := fun x y => hG i₀ ▸ (normalizedGram_symm
      (D i₀)).apply y x
    rcases Nat.le_succ_iff.1 h₁ with h₁ | rfl <;> rcases Nat.le_succ_iff.1 h₂ with h₂ | rfl
    · refine (ih l₁ h₁ l₂ h₂ a b c d).congr fun i => ?_
      rw [integral_kernel_pair_succ Cw (n i) (D i) t h₁ h₂ a b c d
        (fun x => x - k l₁ * G a b) (fun x => x - k l₂ * G c d) (by fun_prop) (by fun_prop)
        (integrable_centred_mul Cw (n i) (D i) _ _ _ a b c d _ _)]
    · rw [hgs, show G a c * G b d + G a d * G b c = G c a * G d b + G c b * G d a by
        rw [hsymm c a, hsymm d b, hsymm c b, hsymm d a, mul_comm (G b c)]]
      refine (hcross l₁ h₁ c d a b).congr fun i => ?_
      exact congrArg _ (integral_congr_ae (.of_forall fun z => mul_comm _ _))
    · exact hcross l₂ h₂ a b c d
    rw [hgg]
    exact tendsto_mul_covariance_self_succ Cw hr n D hv hn hG hk0 hk hα t ih a b c d

/-- The rescaled fourth moment of the centred kernels of all layers is bounded. -/
private lemma exists_eventually_sq_mul_integral_norm_sub_pow_four_skip_le [Fintype A] {I : Type*}
    {l : Filter I} {r : I → ℝ} (hr : Tendsto r l atTop) (n : I → ℕ → ℕ)
    (D : (i : I) → A → Fin (n i 0) → ℝ) (hv : ∀ t l, 0 ≤ v t l) (hn : ∀ i l, 0 < n i l)
    {G : Matrix A A ℝ} (hG : ∀ i, normalizedGram (D i) = G) (hk0 : k 0 = 1)
    (hk : ∀ t, k (t + 1) = Cw * ∑ l ∈ range (t + 1), v t l * k l) {c : ℝ}
    (hrm : ∀ᶠ i in l, ∃ m : ℕ, 0 < m ∧ (∀ j, m ≤ n i j) ∧ r i ≤ c * m) (T : ℕ) :
    ∃ B : ℝ, ∀ᶠ i in l, r i ^ 2 * ∫ z, ‖(fun (t : Fin (T + 1)) a b => normalizedGram (z t) a b)
        - fun (t : Fin (T + 1)) a b => k t * G a b‖ ^ 4
          ∂skipLinearLaw Cw v (n i) (D i) T ≤ B := by
  choose B hB using fun a b : A =>
    exists_integral_sub_pow_four_skipLinearLaw_le Cw (v := v) hv hk0 hk G T a b
  set S := ∑ _t : Fin (T + 1), ∑ a, ∑ b, max (B a b) 0
  refine ⟨c ^ 2 * S, ?_⟩
  filter_upwards [hrm, hr.eventually_ge_atTop 0] with i ⟨m, hm0, hm, hrc⟩ hr0
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  set μ := skipLinearLaw Cw v (n i) (D i) T
  have hi : ∀ (t : Fin (T + 1)) (a b : A), Integrable
      (fun z => (normalizedGram (z t) a b - k t * G a b) ^ 4) μ := fun t a b =>
    integrable_pow_four_sub Cw (n i) (D i) _ _ a b _
  have hsum := integrable_finsetSum univ fun t _ => integrable_finsetSum univ fun a _ =>
    integrable_finsetSum univ fun b _ => hi t a b
  have hle : ∫ z, ‖(fun (t : Fin (T + 1)) a b => normalizedGram (z t) a b)
      - fun (t : Fin (T + 1)) a b => k t * G a b‖ ^ 4 ∂μ ≤ S / m ^ 2 := by
    refine (integral_mono_of_nonneg (.of_forall fun z => by positivity) hsum
      (.of_forall fun z => ?_)).trans ?_
    · refine (Pi.norm_pow_le_sum_norm_pow _ four_ne_zero).trans (sum_le_sum fun t _ => ?_)
      refine (Pi.norm_pow_le_sum_norm_pow _ four_ne_zero).trans (sum_le_sum fun a _ => ?_)
      refine (Pi.norm_pow_le_sum_norm_pow _ four_ne_zero).trans_eq (sum_congr rfl fun b _ => ?_)
      rw [Real.norm_eq_abs, Even.pow_abs (show Even 4 by decide)]
      rfl
    rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => hi t a b]
    simp only [S, sum_div]
    refine sum_le_sum fun t _ => ?_
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi t a b]
    refine sum_le_sum fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hi t a b]
    exact sum_le_sum fun b _ => (hB a b (n i) (D i) (hn i) (hG i) m hm0 hm t
      (Nat.lt_succ_iff.1 t.isLt)).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  refine (mul_le_mul (pow_le_pow_left₀ hr0 hrc 2) hle (integral_nonneg fun z => by positivity)
    (by positivity)).trans_eq ?_
  field_simp

/-- A continuous linear map grows at most quadratically about any point. -/
private lemma _root_.ContinuousLinearMap.le_opNorm_mul_one_add_sq {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (e : E →L[ℝ] F) (y t : E) : ‖e t‖ ≤ ‖e‖ * (1 + ‖y‖) * (1 + ‖t - y‖ ^ 2) := by
  have h1 : ‖t‖ ≤ ‖t - y‖ + ‖y‖ := norm_le_norm_sub_add t y
  have h2 : ‖t - y‖ ≤ 1 + ‖t - y‖ ^ 2 := by nlinarith [sq_nonneg (‖t - y‖ - 1)]
  refine (e.le_opNorm t).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  nlinarith [norm_nonneg y, mul_nonneg (norm_nonneg y) (sq_nonneg ‖t - y‖)]

/-- The second derivative of a continuous linear map vanishes. -/
private lemma fderiv_fderiv_clm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E →L[ℝ] ℝ) (y u : E) : fderiv ℝ (fderiv ℝ e) y u u = 0 := by
  rw [show fderiv ℝ e = fun _ => e from funext fun t => e.fderiv, fderiv_const_apply]
  rfl

/-- A linear functional paired with the Wishart covariance is a congruence by `G`. -/
private lemma sum_mul_wishart_eq_mul_mul [Fintype A] {G Φ : Matrix A A ℝ}
    (hG : ∀ x y, G x y = G y x) (a b : A) :
    ∑ c, ∑ d, Φ c d * (G a c * G b d + G a d * G b c) = (G * (Φ + Φ.transpose) * G) a b := by
  have e : (G * (Φ + Φ.transpose) * G) a b
      = ∑ d, ∑ c, G a c * Φ c d * G d b + ∑ d, ∑ c, G a c * Φ d c * G d b := by
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, mul_add,
      sum_add_distrib, add_mul, sum_mul]
  rw [e, sum_comm (f := fun d c => G a c * Φ c d * G d b)]
  simp only [mul_add, sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by rw [hG d b]; ring
  · exact sum_congr rfl fun d _ => sum_congr rfl fun c _ => by rw [hG d b]; ring

/-- A linear functional of the kernel, expanded in the entries. -/
private lemma clm_eq_sum_single [Fintype A] [DecidableEq A] (L : (A → A → ℝ) →L[ℝ] ℝ)
    (u : A → A → ℝ) : L u = ∑ c, ∑ d, u c d * L (Pi.single c (Pi.single d 1)) := by
  have hu : u = ∑ c, ∑ d, u c d • Pi.single c (Pi.single d (1 : ℝ)) := by
    ext a b
    simp [Finset.sum_apply, Pi.single_apply, ite_apply]
  conv_lhs => rw [hu]
  simp [map_sum]

/-- The kernels of all layers are centred at their means. -/
private lemma integral_kernelHistory_sub_eq_zero [Fintype A] (hv : ∀ t l, 0 ≤ v t l)
    (hn : ∀ l, 0 < n l) (hk0 : k 0 = 1)
    (hk : ∀ t, k (t + 1) = Cw * ∑ l ∈ range (t + 1), v t l * k l) (T : ℕ) :
    ∫ z, ((fun (t : Fin (T + 1)) a b => normalizedGram (z t) a b)
        - fun (t : Fin (T + 1)) a b => k t * normalizedGram D a b)
      ∂skipLinearLaw Cw v n D T = 0 := by
  have hint : Integrable (fun z => (fun (t : Fin (T + 1)) a b => normalizedGram (z t) a b)
      - fun (t : Fin (T + 1)) a b => k t * normalizedGram D a b) (skipLinearLaw Cw v n D T) :=
    ((MemLp.of_eval (ι := Fin (T + 1)) fun t => MemLp.of_eval fun a => MemLp.of_eval fun b =>
      memLp_normalizedGram_skipLinearLaw Cw n D T (t : ℕ) a b).sub (memLp_const _)).integrable
        (by norm_num)
  ext t c d
  rw [eval_integral fun t => hint.eval t, eval_integral fun c => (hint.eval t).eval c,
    eval_integral fun d => ((hint.eval t).eval c).eval d]
  change ∫ z, normalizedGram (z t) c d - k t * normalizedGram D c d
    ∂skipLinearLaw Cw v n D T = 0
  rw [integral_sub ((memLp_normalizedGram_skipLinearLaw Cw n D T t c d).integrable
    (by norm_num)) (integrable_const _), integral_normalizedGram_skipLinearLaw Cw n D
    hv hn hk0 hk T (Nat.lt_succ_iff.1 t.isLt), integral_const, probReal_univ, one_smul,
    sub_self]

/-- The limit of the rescaled covariance of an earlier kernel entry with a linear functional of
the output kernel. -/
private lemma tendsto_mul_integral_centred_mul_clm [Fintype A] [DecidableEq A] {I : Type*}
    {l : Filter I} {r : I → ℝ} (n : I → ℕ → ℕ) (D : (i : I) → A → Fin (n i 0) → ℝ)
    {G : Matrix A A ℝ} {T ℓ : ℕ} (a b : A) {S : A → A → ℝ}
    (L : (A → A → ℝ) →L[ℝ] ℝ)
    (h : ∀ c d, Tendsto (fun i => r i * ∫ z, (normalizedGram (z ℓ) a b - k ℓ * G a b)
      * (normalizedGram (z T) c d - k T * G c d) ∂skipLinearLaw Cw v (n i) (D i) T) l
        (𝓝 (S c d))) :
    Tendsto (fun i => r i * ∫ z, (normalizedGram (z ℓ) a b - k ℓ * G a b)
        * L ((fun c d => normalizedGram (z T) c d) - fun c d => k T * G c d)
        ∂skipLinearLaw Cw v (n i) (D i) T) l
      (𝓝 (∑ c, ∑ d, L (Pi.single c (Pi.single d 1)) * S c d)) := by
  set Φ := fun c d : A => L (Pi.single c (Pi.single d 1))
  refine (tendsto_finsetSum univ fun c _ => tendsto_finsetSum univ fun d _ =>
    (h c d).const_mul (Φ c d)).congr fun i => ?_
  have hint : ∀ c d, Integrable (fun z : (l : ℕ) → A → Fin (n i l) → ℝ =>
      Φ c d * ((normalizedGram (z ℓ) a b - k ℓ * G a b)
        * (normalizedGram (z T) c d - k T * G c d))) (skipLinearLaw Cw v (n i) (D i) T) :=
    fun c d => (integrable_centred_mul Cw (n i) (D i) _ _ _ a b c d _ _).const_mul _
  have hexp : ∀ z : (l : ℕ) → A → Fin (n i l) → ℝ,
      (normalizedGram (z ℓ) a b - k ℓ * G a b)
        * L ((fun c d => normalizedGram (z T) c d) - fun c d => k T * G c d)
      = ∑ c, ∑ d, Φ c d * ((normalizedGram (z ℓ) a b - k ℓ * G a b)
          * (normalizedGram (z T) c d - k T * G c d)) := fun z => by
    rw [clm_eq_sum_single L, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    change (normalizedGram (z ℓ) a b - k ℓ * G a b)
      * ((normalizedGram (z T) c d - k T * G c d) * Φ c d) = _
    ring
  simp only [hexp]
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hint c d, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ fun d _ => hint c d, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [integral_const_mul, mul_left_comm]

/-- **Posterior mean kernel of every layer of a network with skip connections.** Reweight the law
by a function `w` of the output kernel `K⁽ᵀ⁾` which is bounded on positive semidefinite matrices,
`C²` and nonzero at the mean `k T • G`, and let `Φ` be its derivative there. Then for every layer
`ℓ ≤ T`, `r (E[K⁽ℓ⁾ w] / E[w] - k ℓ • G) → g ℓ T • G (Φ + Φᵀ) G / w`. -/
theorem tendsto_mul_reweighted_kernel_sub_skipLinearLaw [Fintype A] [DecidableEq A] {I : Type*}
    {l : Filter I} {r : I → ℝ} (hr : Tendsto r l atTop) (n : I → ℕ → ℕ)
    (D : (i : I) → A → Fin (n i 0) → ℝ) (hv : ∀ t l, 0 ≤ v t l) (hn : ∀ i l, 0 < n i l)
    {G : Matrix A A ℝ} (hG : ∀ i, normalizedGram (D i) = G) (hk0 : k 0 = 1)
    (hk : ∀ t, k (t + 1) = Cw * ∑ l ∈ range (t + 1), v t l * k l) {α : ℕ → ℝ}
    (hα : ∀ t, Tendsto (fun i => r i / n i (t + 1)) l (𝓝 (α t))) {c : ℝ}
    (hrm : ∀ᶠ i in l, ∃ m : ℕ, 0 < m ∧ (∀ j, m ≤ n i j) ∧ r i ≤ c * m) {g : ℕ → ℕ → ℝ}
    (hg0 : g 0 0 = 0)
    (hg : ∀ t, ∀ l' ≤ t, g (t + 1) l' = Cw * ∑ m ∈ range (t + 1), v t m * g m l')
    (hgs : ∀ l l', g l l' = g l' l)
    (hgg : ∀ t, g (t + 1) (t + 1)
      = (Cw : ℝ) ^ 2 * ∑ m ∈ range (t + 1), ∑ m' ∈ range (t + 1), v t m * v t m' * g m m'
        + α t * k (t + 1) ^ 2) {T ℓ : ℕ} (hℓ : ℓ ≤ T) {w : (A → A → ℝ) → ℝ} {M : ℝ}
    (hw : ContDiffAt ℝ 2 w fun a b => k T * G a b) (hwm : Measurable w)
    (hwb : ∀ t : A → A → ℝ, (Matrix.of t).PosSemidef → ‖w t‖ ≤ M)
    (hwk : w (fun a b => k T * G a b) ≠ 0) (a b : A) :
    let Φ : Matrix A A ℝ := Matrix.of fun c d =>
      fderiv ℝ w (fun a b => k T * G a b) (Pi.single c (Pi.single d 1))
    Tendsto (fun i => r i *
      ((∫ z, normalizedGram (z ℓ) a b * w (fun a b => normalizedGram (z T) a b)
            ∂skipLinearLaw Cw v (n i) (D i) T)
          / (∫ z, w (fun a b => normalizedGram (z T) a b) ∂skipLinearLaw Cw v (n i) (D i) T)
        - k ℓ * G a b)) l
      (𝓝 (g ℓ T * (G * (Φ + Φ.transpose) * G) a b / w fun a b => k T * G a b)) := by
  intro Φ
  set ℓ' : Fin (T + 1) := ⟨ℓ, Nat.lt_succ_of_le hℓ⟩
  set y : Fin (T + 1) → A → A → ℝ := fun t a b => k t * G a b with hy
  set Y := fun (i : I) (z : (l : ℕ) → A → Fin (n i l) → ℝ) (t : Fin (T + 1)) (a b : A) =>
    normalizedGram (z t) a b
  set πT := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (T + 1) => A → A → ℝ) (Fin.last T)
  set e := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) b).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => A → ℝ) a)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (T + 1) => A → A → ℝ) ℓ')
  have hY4 : ∀ i, MemLp (fun z => Y i z - y) 4 (skipLinearLaw Cw v (n i) (D i) T) := fun i =>
    (MemLp.of_eval (ι := Fin (T + 1)) fun t => MemLp.of_eval fun a => MemLp.of_eval fun b =>
      memLp_normalizedGram_skipLinearLaw Cw (n i) (D i) T (t : ℕ) a b).sub (memLp_const y)
  have hmean : ∀ i, ∫ z, Y i z - y ∂skipLinearLaw Cw v (n i) (D i) T = 0 := fun i => by
    have h := integral_kernelHistory_sub_eq_zero Cw (n i) (D i) hv (hn i) hk0 hk T
    simpa only [hG i] using h
  obtain ⟨B, hB⟩ := exists_eventually_sq_mul_integral_norm_sub_pow_four_skip_le Cw hr n D hv hn
    hG hk0 hk hrm T
  have hwy : ContDiffAt ℝ 2 (fun t => w (πT t)) y := ContDiffAt.comp y (by exact hw)
    πT.contDiff.contDiffAt
  have hwd : DifferentiableAt ℝ w (πT y) := by exact hw.differentiableAt two_ne_zero
  have hDw : fderiv ℝ (fun t => w (πT t)) y = (fderiv ℝ w (πT y)).comp πT :=
    (hwd.hasFDerivAt.comp y πT.hasFDerivAt).fderiv
  have h := tendsto_mul_reweighted_mean_comp_sub (E := Fin (T + 1) → A → A → ℝ) (y := y)
    (P := fun i => skipLinearLaw Cw v (n i) (D i) T) (Y := Y) (r := r) (l := l) (g := e)
    (w := fun t => w (πT t)) (s := {t | (Matrix.of (πT t)).PosSemidef}) (Mg := ‖e‖ * (1 + ‖y‖))
    (Mw := M) (B := B) (c₁ := 0)
    (c₂ := ∑ c, ∑ d, Φ c d * (g ℓ T * (G a c * G b d + G a d * G b c)))
    e.contDiff.contDiffAt e.continuous.measurable (fun t _ => ?_) hwy
    (hwm.comp πT.continuous.measurable) (fun t ht => hwb _ ht) (by exact hwk) hr
    (fun i => .of_forall fun z => normalizedGram_posSemidef (z _)) hY4 hmean hB
    (by simp only [fderiv_fderiv_clm_apply, integral_zero, mul_zero]; exact tendsto_const_nhds) ?_
  · rcases l.eq_or_neBot with rfl | hl
    · exact tendsto_bot
    rw [zero_div, zero_add, show ∑ c, ∑ d, Φ c d * (g ℓ T * (G a c * G b d + G a d * G b c))
      = g ℓ T * (G * (Φ + Φ.transpose) * G) a b by
        obtain ⟨i⟩ := l.nonempty_of_neBot
        rw [← sum_mul_wishart_eq_mul_mul (fun x y => hG i ▸ (normalizedGram_symm (D i)).apply y x),
          mul_sum]
        simp only [mul_sum, mul_left_comm (g ℓ T)]] at h
    exact h
  · exact e.le_opNorm_mul_one_add_sq y t
  · have h := tendsto_mul_integral_centred_mul_clm Cw (v := v) (k := k) n D (G := G) a b
      (S := fun c d => g ℓ T * (G a c * G b d + G a d * G b c)) (l := l) (r := r)
      (fderiv ℝ w (πT y)) fun c d => tendsto_mul_covariance_skipLinearLaw Cw hr n D hv hn hG hk0
        hk hα hg0 hg hgs hgg T ℓ hℓ T le_rfl a b c d
    refine h.congr fun i => ?_
    refine congrArg _ (integral_congr_ae (.of_forall fun z => ?_))
    change _ = fderiv ℝ e y (Y i z - y) * fderiv ℝ (fun t => w (πT t)) y (Y i z - y)
    rw [e.fderiv, hDw]
    rfl

end NeuralNetwork.DeepLinear
