/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.CovarianceLipschitz
public import LeanMachineLearning.Optimization.Renormalization.FeatureKernelConcentration
public import TauCeti.MeasureTheory.Integral.PosSemidef
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# The feature kernel concentrates for Lipschitz activations, such as the ReLU

For a fully connected network with Gaussian weights and biases and a Lipschitz activation, the
empirical kernel at any depth is within `C / m²` of the infinite width kernel in fourth moment, if
the infinite width covariances `C_b + C_w k⁽ʲ⁾` of the earlier layers are positive definite. The
activation need not be bounded or differentiable.

Compared with the bounded case there are two differences. The features have no uniform bound, so
one first bounds the fourth moments of the kernel diagonals uniformly in the widths. The mean
kernel is Lipschitz in the covariance only near a nondegenerate covariance, but it is so uniformly
over all positive semidefinite perturbations, so no event of small probability is needed.

## Main results

* `NeuralNetwork.exists_lintegral_featureKernel_diag_pow_four_le`: bounded moments at all widths.
* `NeuralNetwork.exists_integral_featureKernel_sub_pow_four_le_of_lipschitzWith`: the rate.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open Matrix (normalizedGram)
open scoped NNReal ENNReal

namespace NeuralNetwork

variable {A : Type*} [Fintype A] [DecidableEq A] {φ : ℝ → ℝ} {L : ℝ≥0}

private lemma abs_apply_le_of_lipschitzWith (hφ : LipschitzWith L φ) (x : ℝ) :
    |φ x| ≤ |φ 0| + L * |x| := by
  have h := hφ.dist_le_mul x 0
  rw [Real.dist_eq, Real.dist_eq, sub_zero] at h
  linarith [abs_sub_abs_le_abs_sub (φ x) (φ 0)]

/-- The eighth moment of a feature is at most `c (1 + variance⁴)`. -/
private lemma exists_integral_feature_pow_eight_le (hφ : LipschitzWith L φ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ S : Matrix A A ℝ, S.PosSemidef → ∀ a,
      ∫ h, φ (h a) ^ 8 ∂multivariateGaussian 0 S ≤ c * (1 + S a a ^ 4) := by
  set m := ∫ x, x ^ 8 ∂gaussianReal 0 1 with hm
  have hm0 : 0 ≤ m := integral_nonneg fun x => Even.pow_nonneg (by decide) _
  have hmi : Integrable (fun x : ℝ => x ^ 8) (gaussianReal 0 1) := by
    have h := (IsGaussian.memLp_id (gaussianReal 0 1) 8 (by simp)).integrable_norm_pow
      (p := 8) (by norm_num)
    simpa [Even.pow_abs (show Even 8 by decide)] using h
  refine ⟨128 * (|φ 0| ^ 8 + L ^ 8 * m), by positivity, fun S hS a => ?_⟩
  set s := S a a with hs
  have hs0 : 0 ≤ s := hS.diag_nonneg
  have hlaw : (gaussianReal 0 1).map (√s * ·)
      = (multivariateGaussian 0 S).map fun h => h a := by
    rw [(measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := a)).map_eq,
      gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt hs0, ← hs, hs0]
  have hc : Continuous fun x => φ x ^ 8 := hφ.continuous.pow 8
  rw [← integral_map (φ := fun h : EuclideanSpace ℝ A => h a) (by fun_prop)
    hc.aestronglyMeasurable, ← hlaw, integral_map (by fun_prop) hc.aestronglyMeasurable]
  have hpt : ∀ x, φ (√s * x) ^ 8 ≤ 128 * (|φ 0| ^ 8 + L ^ 8 * s ^ 4 * x ^ 8) := fun x => by
    have h1 := abs_apply_le_of_lipschitzWith hφ (√s * x)
    have h8 : Even 8 := by decide
    rw [← h8.pow_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 8).trans ?_
    refine (add_pow_le (abs_nonneg _) (by positivity) 8).trans (le_of_eq ?_)
    have e : √s ^ 8 = s ^ 4 := by
      rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt hs0]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, e]
    simp only [h8.pow_abs]
    ring
  refine (integral_mono_of_nonneg (.of_forall fun x => Even.pow_nonneg (by decide) _)
    (((integrable_const _).add (hmi.const_mul _)).const_mul 128) (.of_forall hpt)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (integrable_const _) (hmi.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, ← hm, mul_assoc (128 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 128)
  have h1 : 0 ≤ |φ 0| ^ 8 * s ^ 4 := by positivity
  have h2 : 0 ≤ (L : ℝ) ^ 8 * m := by positivity
  nlinarith

variable (p : InitHyperparams)

/-- The eighth moment of a feature of the next layer, in terms of the current kernel. -/
private lemma exists_integral_feature_next_le (hφ : LipschitzWith L φ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ K : Matrix A A ℝ, K.PosSemidef → ∀ a,
      ∫ h, φ (h a) ^ 8 ∂multivariateGaussian 0
          (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * K a b)
        ≤ c * (1 + K a a ^ 4) := by
  obtain ⟨c, hc, h⟩ := exists_integral_feature_pow_eight_le (A := A) hφ
  set b : ℝ := (p.biasVariance : ℝ) with hbdef
  set w : ℝ := (p.weightVariance : ℝ) with hwdef
  refine ⟨c * (1 + 8 * (b ^ 4 + w ^ 4)), by positivity, fun K hK a => ?_⟩
  refine (h _ (posSemidef_bias_add_weight p hK) a).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hK0 : 0 ≤ K a a := hK.diag_nonneg
  have h4 := add_pow_le (show 0 ≤ b from p.biasVariance.coe_nonneg)
    (mul_nonneg (show 0 ≤ w from p.weightVariance.coe_nonneg) hK0) 4
  have hx : 0 ≤ K a a ^ 4 := by positivity
  have hb : 0 ≤ b ^ 4 := by positivity
  have hw : 0 ≤ w ^ 4 := by positivity
  simp only [Matrix.of_apply]
  change (b + w * K a a) ^ 4 ≤ _ at h4
  change 1 + (b + w * K a a) ^ 4 ≤ _
  rw [mul_pow] at h4
  norm_num at h4
  nlinarith [mul_nonneg hb hx]

variable (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ)

omit [Fintype A] [DecidableEq A] in
/-- Jensen's inequality for the diagonal of an empirical kernel. -/
private lemma normalizedGram_diag_pow_four_le {N : ℕ} (hN : 0 < N) (h : A → Fin N → ℝ) (a : A) :
    normalizedGram h a a ^ 4 ≤ (∑ j, h a j ^ 8) / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hj := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun j => h a j ^ 2)
    (fun _ _ => sq_nonneg _) 3
  simp only [← pow_mul, Finset.card_univ, Fintype.card_fin] at hj
  rw [normalizedGram_apply, Fintype.card_fin, div_pow, div_le_div_iff₀ (by positivity) hN']
  simp only [← sq]
  refine (mul_le_mul_of_nonneg_right hj hN'.le).trans_eq ?_
  ring

/-- Given the current kernel, the next diagonal has a fourth moment affine in the current one. -/
private lemma lintegral_next_diag_le (hφ : LipschitzWith L φ) {c : ℝ} (hc : 0 ≤ c)
    (hnext : ∀ K : Matrix A A ℝ, K.PosSemidef → ∀ a,
      ∫ h, φ (h a) ^ 8 ∂multivariateGaussian 0
          (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * K a b)
        ≤ c * (1 + K a a ^ 4))
    {N : ℕ} (hN : 0 < N) {K : Matrix A A ℝ} (hK : K.PosSemidef) (a : A) :
    ∫⁻ u, ENNReal.ofReal (normalizedGram (fun a j => φ (u j a)) a a ^ 4)
        ∂(Measure.pi fun _ : Fin N => multivariateGaussian 0 (Matrix.of fun a b =>
          (p.biasVariance : ℝ) + p.weightVariance * K a b))
      ≤ ENNReal.ofReal c + ENNReal.ofReal c * ENNReal.ofReal (K a a ^ 4) := by
  set ν := multivariateGaussian 0 (Matrix.of fun a b =>
    (p.biasVariance : ℝ) + p.weightVariance * K a b)
  have hi : Integrable (fun h : EuclideanSpace ℝ A => φ (h a) ^ 8) ν := by
    have h8 : MemLp (fun h : EuclideanSpace ℝ A => φ (h a)) 8 ν :=
      hφ.memLp_comp_apply_multivariateGaussian _ a (by simp)
    have h := h8.integrable_norm_pow (p := 8) (by norm_num)
    simpa [ν, Even.pow_abs (show Even 8 by decide)] using h
  have hiπ : ∀ j : Fin (N), Integrable
      (fun u : Fin (N) → EuclideanSpace ℝ A => φ (u j a) ^ 8)
      (Measure.pi fun _ => ν) := fun j => integrable_comp_eval (μ := fun _ => ν) (i := j)
      (f := fun h => φ (h a) ^ 8) hi
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine (lintegral_mono fun u => ENNReal.ofReal_le_ofReal
    (normalizedGram_diag_pow_four_le (Nat.cast_pos.1 hN) _ a)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_finsetSum _ fun j _ => hiπ
      j).div_const _)
    (.of_forall fun u => div_nonneg (Finset.sum_nonneg fun j _ =>
      Even.pow_nonneg (by decide) _) hN.le), ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_add hc (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ∀ j : Fin (N), ∫ u, φ (u j a) ^ 8 ∂(Measure.pi fun _ => ν)
      = ∫ h, φ (h a) ^ 8 ∂ν := fun j =>
    integral_comp_eval (μ := fun _ => ν) (i := j) (f := fun h => φ (h a) ^ 8)
      hi.aestronglyMeasurable
  rw [integral_div, integral_finsetSum _ fun j _ => hiπ j]
  simp_rw [e]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hN.ne']
  exact (hnext _ hK a).trans_eq (by ring)

omit [Fintype A] [DecidableEq A] in
/-- **The moments of the kernel diagonals are bounded uniformly in the widths**, at every depth. -/
theorem exists_lintegral_featureKernel_diag_pow_four_le (hφ : LipschitzWith L φ)
    [Finite A] (k₀ : Matrix A A ℝ) (ℓ : ℕ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ), normalizedGram D = k₀ →
      (∀ j, 0 < n j) → ∀ a,
        ∫⁻ z, ENNReal.ofReal (normalizedGram z a a ^ 4) ∂featureLaw φ p n D ℓ
          ≤ ENNReal.ofReal R := by
  classical
  have := Fintype.ofFinite A
  have hm := hφ.continuous.measurable
  have hmeas : ∀ (N : ℕ) (a : A),
      Measurable fun z : A → Fin N → ℝ => ENNReal.ofReal (normalizedGram z a a ^ 4) :=
    fun N a => ((measurable_normalizedGram_apply a a).pow_const 4).ennreal_ofReal
  induction ℓ with
  | zero =>
    refine ⟨∑ a, k₀ a a ^ 4, Finset.sum_nonneg fun a _ => by positivity, fun n D hD _ a => ?_⟩
    rw [show featureLaw φ p n D 0 = .dirac D from rfl, lintegral_dirac' _ (hmeas _ a), hD]
    exact ENNReal.ofReal_le_ofReal <| Finset.single_le_sum (f := fun a => k₀ a a ^ 4)
      (fun _ _ => by positivity) (Finset.mem_univ a)
  | succ ℓ ih =>
    obtain ⟨R, hR0, hR⟩ := ih
    obtain ⟨c, hc, hnext⟩ := exists_integral_feature_next_le (A := A) p hφ
    refine ⟨c * (1 + R), by positivity, fun n D hD hn a => ?_⟩
    have := isProbabilityMeasure_featureLaw p n D hm ℓ
    rw [lintegral_featureLaw_succ p n D hm ℓ (hmeas _ a)]
    have hstep := fun x : A → Fin (n ℓ) → ℝ =>
      lintegral_next_diag_le p hφ hc hnext (hn (ℓ + 1)) (Matrix.normalizedGram_posSemidef x) a
    refine (lintegral_mono hstep).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ (hmeas _ a), mul_add, mul_one, ENNReal.ofReal_add hc (by positivity),
      ENNReal.ofReal_mul hc]
    exact add_le_add le_rfl (mul_le_mul_right (hR n D hD hn a) _)

omit [DecidableEq A] in
/-- A product of two features is pseudo-Lipschitz of order two. -/
private lemma abs_feature_mul_sub_le (hφ : LipschitzWith L φ) (a b : A)
    (x y : EuclideanSpace ℝ A) :
    |φ (x a) * φ (x b) - φ (y a) * φ (y b)|
      ≤ L * (2 * |φ 0| + L) * ‖x - y‖ * (1 + ‖x‖ + ‖y‖) := by
  have hb : ∀ (z : EuclideanSpace ℝ A) c, |φ (z c)| ≤ |φ 0| + L * ‖z‖ := fun z c =>
    (abs_apply_le_of_lipschitzWith hφ _).trans <| add_le_add le_rfl <|
      mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z c) L.coe_nonneg
  have hd : ∀ c, |φ (x c) - φ (y c)| ≤ L * ‖x - y‖ := fun c => by
    have h := hφ.dist_le_mul (x c) (y c)
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h.trans <| mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) c) L.coe_nonneg
  have e : φ (x a) * φ (x b) - φ (y a) * φ (y b)
      = (φ (x a) - φ (y a)) * φ (x b) + φ (y a) * (φ (x b) - φ (y b)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul (hd a) (hb x b) (abs_nonneg _) (by positivity))
    (mul_le_mul (hb y a) (hd b) (abs_nonneg _) (by positivity))).trans ?_
  have h0 : 0 ≤ (L : ℝ) * ‖x - y‖ := by positivity
  have key : (|φ 0| + L * ‖x‖) + (|φ 0| + L * ‖y‖)
      ≤ (2 * |φ 0| + L) * (1 + ‖x‖ + ‖y‖) := by
    nlinarith [mul_nonneg (abs_nonneg (φ 0)) (add_nonneg (norm_nonneg x) (norm_nonneg y)),
      L.coe_nonneg]
  refine le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left key h0).trans_eq (by ring))

/-- The centred fourth moment of a product of two features, from their eighth moments. -/
private lemma memLp_and_integral_feature_mul_sub_pow_four_le (hφ : LipschitzWith L φ)
    (S : Matrix A A ℝ) (a b : A) :
    MemLp (fun h : EuclideanSpace ℝ A => φ (h a) * φ (h b)) 4 (multivariateGaussian 0 S) ∧
      ∫ h, (φ (h a) * φ (h b) - ∫ h', φ (h' a) * φ (h' b) ∂multivariateGaussian 0 S) ^ 4
          ∂multivariateGaussian 0 S
        ≤ 8 * ((∫ h, φ (h a) ^ 8 ∂multivariateGaussian 0 S)
          + ∫ h, φ (h b) ^ 8 ∂multivariateGaussian 0 S) := by
  set ν := multivariateGaussian 0 S
  set f : EuclideanSpace ℝ A → ℝ := fun h => φ (h a) * φ (h b) with hf
  have h8 : ∀ c, Integrable (fun h : EuclideanSpace ℝ A => φ (h c) ^ 8) ν := fun c => by
    have h8' : MemLp (fun h : EuclideanSpace ℝ A => φ (h c)) 8 ν :=
      hφ.memLp_comp_apply_multivariateGaussian _ c (by simp)
    have h := h8'.integrable_norm_pow (p := 8) (by norm_num)
    simpa [Even.pow_abs (show Even 8 by decide)] using h
  have hfm : AEStronglyMeasurable f ν :=
    ((hφ.continuous.comp (by fun_prop : Continuous fun h : EuclideanSpace ℝ A => h a)).mul
      (hφ.continuous.comp (by fun_prop : Continuous fun h : EuclideanSpace ℝ A => h b)))
      |>.aestronglyMeasurable
  have hpt : ∀ h, f h ^ 4 ≤ (φ (h a) ^ 8 + φ (h b) ^ 8) / 2 := fun h => by
    rw [hf]
    dsimp only
    nlinarith [sq_nonneg (φ (h a) ^ 4 - φ (h b) ^ 4)]
  have hbi : Integrable (fun h => (φ (h a) ^ 8 + φ (h b) ^ 8) / 2) ν :=
    ((h8 a).add (h8 b)).div_const 2
  have h4 : Integrable (fun h => f h ^ 4) ν :=
    hbi.mono' (hfm.pow 4) (.of_forall fun h => by
      rw [Real.norm_of_nonneg (Even.pow_nonneg (by decide) _)]
      exact hpt h)
  have hL4 : MemLp f 4 ν := by
    refine (integrable_norm_rpow_iff hfm (by norm_num) (by norm_num)).1 ?_
    simpa [Even.pow_abs (show Even 4 by decide)] using h4
  refine ⟨hL4, ?_⟩
  set F := ∫ h, f h ∂ν
  have hF : F ^ 4 ≤ ∫ h, f h ^ 4 ∂ν :=
    (Even.convexOn_pow (show Even 4 by decide)).map_integral_le (continuousOn_pow 4)
      isClosed_univ (.of_forall fun _ => Set.mem_univ _) (hL4.integrable (by norm_num)) h4
  have hc4 : Integrable (fun h => (f h - F) ^ 4) ν := by
    have h := (hL4.sub (memLp_const F)).integrable_norm_pow (p := 4) (by norm_num)
    simpa [Even.pow_abs (show Even 4 by decide)] using h
  have hsub : ∀ h, (f h - F) ^ 4 ≤ 8 * (f h ^ 4 + F ^ 4) := fun h => by
    have h4 := add_pow_le (abs_nonneg (f h)) (abs_nonneg F) 4
    have e : Even 4 := by decide
    simp only [e.pow_abs] at h4
    refine le_trans ?_ (h4.trans_eq (by norm_num))
    rw [← e.pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 4
  refine (integral_mono hc4 ((h4.add (integrable_const _)).const_mul 8) hsub).trans ?_
  have h2 : ∫ h, f h ^ 4 ∂ν ≤ ((∫ h, φ (h a) ^ 8 ∂ν) + ∫ h, φ (h b) ^ 8 ∂ν) / 2 := by
    rw [← integral_add (h8 a) (h8 b), ← integral_div]
    exact integral_mono h4 hbi hpt
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add h4 (integrable_const _), integral_const, probReal_univ,
    one_smul]
  linarith

omit [Fintype A] [DecidableEq A] in
/-- Every entry of an empirical kernel is controlled by its diagonal. -/
private lemma normalizedGram_pow_four_le {N : ℕ} (h : A → Fin N → ℝ) (a b : A) :
    normalizedGram h a b ^ 4
      ≤ (normalizedGram h a a ^ 4 + normalizedGram h b b ^ 4) / 2 := by
  have hcs : normalizedGram h a b ^ 2 ≤ normalizedGram h a a * normalizedGram h b b := by
    simp only [normalizedGram_apply, div_pow, div_mul_div_comm]
    rw [sq (Fintype.card (Fin N) : ℝ)]
    refine div_le_div_of_nonneg_right ?_ (mul_self_nonneg _)
    simp only [← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
  nlinarith [sq_nonneg (normalizedGram h a a ^ 2 - normalizedGram h b b ^ 2)]

/-- The conditional fourth moment of the next kernel error around a nondegenerate target. -/
private lemma lintegral_next_kernel_sub_pow_four_le (hφ : LipschitzWith L φ)
    {S : Matrix A A ℝ} {N : ℕ} (hN : 0 < N) (a b : A) (t : ℝ) {V E : ℝ}
    (hV : (∫ h, φ (h a) ^ 8 ∂multivariateGaussian 0 S)
      + ∫ h, φ (h b) ^ 8 ∂multivariateGaussian 0 S ≤ V)
    (hE : ((∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0 S) - t) ^ 4 ≤ E) :
    ∫⁻ u, ENNReal.ofReal (((∑ j : Fin N, φ (u j a) * φ (u j b)) / (N : ℝ) - t) ^ 4)
        ∂(Measure.pi fun _ : Fin N => multivariateGaussian 0 S)
      ≤ ENNReal.ofReal (8 * (64 * (8 * V) / (N : ℝ) ^ 2 + E)) := by
  set ν := multivariateGaussian 0 S
  set f : EuclideanSpace ℝ A → ℝ := fun h => φ (h a) * φ (h b) with hf
  obtain ⟨hL4, h4⟩ := memLp_and_integral_feature_mul_sub_pow_four_le hφ S a b
  set F := ∫ h, f h ∂ν with hF
  have hfl := integral_iid_average_sub_pow_four_le hL4 hN
  have hmem : MemLp (fun u : Fin N → EuclideanSpace ℝ A => (∑ j, f (u j)) / (N : ℝ) - F) 4
      (Measure.pi fun _ : Fin N => ν) := by
    have h := memLp_finsetSum (Finset.univ : Finset (Fin N)) (p := 4)
      (μ := Measure.pi fun _ : Fin N => ν) (f := fun j u => f (u j)) fun j _ =>
        hL4.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => ν) j)
    refine ((h.const_mul (N : ℝ)⁻¹).sub (memLp_const F)).ae_eq (.of_forall fun u => ?_)
    simp only [Pi.sub_apply, div_eq_inv_mul]
  have hi : Integrable (fun u : Fin N → EuclideanSpace ℝ A =>
      ((∑ j, f (u j)) / (N : ℝ) - F) ^ 4) (Measure.pi fun _ : Fin N => ν) := by
    have h := hmem.integrable_norm_pow (p := 4) (by norm_num)
    simpa [Even.pow_abs (show Even 4 by decide)] using h
  have hpt : ∀ u : Fin N → EuclideanSpace ℝ A, ((∑ j, f (u j)) / (N : ℝ) - t) ^ 4
      ≤ 8 * (((∑ j, f (u j)) / (N : ℝ) - F) ^ 4 + (F - t) ^ 4) := fun u => by
    have e : Even 4 := by decide
    have h := add_pow_le (abs_nonneg ((∑ j, f (u j)) / (N : ℝ) - F)) (abs_nonneg (F - t)) 4
    simp only [e.pow_abs] at h
    refine le_trans ?_ (h.trans_eq (by norm_num))
    rw [← e.pow_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
    refine le_of_eq_of_le (congrArg _ (by ring)) (abs_add_le _ _)
  have hGi : Integrable (fun u : Fin N → EuclideanSpace ℝ A =>
      8 * (((∑ j, f (u j)) / (N : ℝ) - F) ^ 4 + (F - t) ^ 4)) (Measure.pi fun _ : Fin N => ν) :=
    (hi.add (integrable_const _)).const_mul 8
  have hG0 : ∀ u : Fin N → EuclideanSpace ℝ A,
      0 ≤ 8 * (((∑ j, f (u j)) / (N : ℝ) - F) ^ 4 + (F - t) ^ 4) := fun u =>
    mul_nonneg (by norm_num) (add_nonneg (Even.pow_nonneg (by decide) _)
      (Even.pow_nonneg (by decide) _))
  refine (lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hpt u)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hGi (.of_forall hG0)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul, integral_add hi (integrable_const _), integral_const, probReal_univ,
    one_smul]
  refine mul_le_mul_of_nonneg_left (add_le_add (hfl.trans ?_) hE) (by norm_num)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h4.trans (by linarith))
    (by norm_num)) (sq_nonneg _)

omit [DecidableEq A] in
/-- The covariance perturbation in fourth power, in terms of the kernel errors. -/
private lemma sum_abs_covariance_sub_pow_four_le (S K : Matrix A A ℝ) :
    (∑ i, ∑ j, |(p.biasVariance + p.weightVariance * S i j : ℝ)
        - (p.biasVariance + p.weightVariance * K i j)|) ^ 4
      ≤ (p.weightVariance : ℝ) ^ 4 * (Fintype.card (A × A) : ℝ) ^ 3
        * ∑ q : A × A, (S q.1 q.2 - K q.1 q.2) ^ 4 := by
  have e : (∑ i, ∑ j, |(p.biasVariance + p.weightVariance * S i j : ℝ)
        - (p.biasVariance + p.weightVariance * K i j)|)
      = p.weightVariance * ∑ q : A × A, |S q.1 q.2 - K q.1 q.2| := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, NNReal.abs_eq]
  rw [e, mul_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun _ _ => abs_nonneg _) 3).trans_eq ?_
  simp [Even.pow_abs (show Even 4 by decide)]

omit [Fintype A] [DecidableEq A] in
/-- A bound on the lower integral of a kernel diagonal is a bound on its fourth moment. -/
private lemma integrable_and_integral_diag_pow_four_le {ℓ : ℕ} {R : ℝ} (hR0 : 0 ≤ R) {a : A}
    (hR : ∫⁻ z, ENNReal.ofReal (normalizedGram z a a ^ 4) ∂featureLaw φ p n D ℓ
      ≤ ENNReal.ofReal R) :
    Integrable (fun z => normalizedGram z a a ^ 4) (featureLaw φ p n D ℓ) ∧
      ∫ z, normalizedGram z a a ^ 4 ∂featureLaw φ p n D ℓ ≤ R := by
  have h0 : ∀ z : A → Fin (n ℓ) → ℝ, 0 ≤ normalizedGram z a a ^ 4 := fun z =>
    Even.pow_nonneg (by decide) _
  have hi : Integrable (fun z => normalizedGram z a a ^ 4) (featureLaw φ p n D ℓ) := by
    refine ⟨((measurable_normalizedGram_apply a a).pow_const 4).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall h0)]
    exact hR.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff hR0, ofReal_integral_eq_lintegral_ofReal hi (.of_forall h0)]

omit [Fintype A] [DecidableEq A] in
/-- The moment bounds make every kernel error integrable. -/
private lemma integrable_featureKernel_sub_pow_of_diag (hφ : LipschitzWith L φ) (ℓ : ℕ) {R : ℝ}
    (hR0 : 0 ≤ R)
    (hR : ∀ a, ∫⁻ z, ENNReal.ofReal (normalizedGram z a a ^ 4) ∂featureLaw φ p n D ℓ
      ≤ ENNReal.ofReal R) (a b : A) (c : ℝ) :
    Integrable (fun z => (normalizedGram z a b - c) ^ 4) (featureLaw φ p n D ℓ) := by
  have := isProbabilityMeasure_featureLaw p n D hφ.continuous.measurable ℓ
  have hm : ∀ a b : A, AEStronglyMeasurable (fun z : A → Fin (n ℓ) → ℝ => normalizedGram z a b)
      (featureLaw φ p n D ℓ) := fun a b =>
    (measurable_normalizedGram_apply a b).aestronglyMeasurable
  have hd := fun a => (integrable_and_integral_diag_pow_four_le p n D hR0 (hR a)).1
  have h4 : Integrable (fun z => normalizedGram z a b ^ 4) (featureLaw φ p n D ℓ) :=
    (((hd a).add (hd b)).div_const 2).mono' ((hm a b).pow 4) (.of_forall fun z => by
      rw [Real.norm_of_nonneg (Even.pow_nonneg (by decide) _)]
      exact normalizedGram_pow_four_le z a b)
  refine ((h4.add (integrable_const (c ^ 4))).const_mul 8).mono'
    (((hm a b).sub aestronglyMeasurable_const).pow 4) (.of_forall fun z => ?_)
  have e : Even 4 := by decide
  rw [Real.norm_of_nonneg (e.pow_nonneg _)]
  have h := add_pow_le (abs_nonneg (normalizedGram z a b)) (abs_nonneg c) 4
  simp only [e.pow_abs] at h
  refine le_trans ?_ (h.trans_eq (by norm_num))
  rw [← e.pow_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) 4

/-- The mean of a product of two features is Lipschitz in the covariance near any `T` whose
`2 × 2` blocks are positive definite. -/
private lemma exists_abs_integral_feature_mul_sub_le (hφ : LipschitzWith L φ) {T : Matrix A A ℝ}
    (hT : T.PosSemidef)
    (hpd : ∀ a b : A, (T.submatrix (Subtype.val : ({a, b} : Finset A) → A) Subtype.val).PosDef) :
    ∃ Cl : ℝ, ∀ (a b : A) (S : Matrix A A ℝ), S.PosSemidef →
      |(∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0 S)
          - ∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0 T|
        ≤ Cl * ∑ i, ∑ j, |S i j - T i j| := by
  have h : ∀ q : A × A, ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Matrix A A ℝ, S.PosSemidef →
      |(∫ h, φ (h q.1) * φ (h q.2) ∂multivariateGaussian 0 S)
          - ∫ h, φ (h q.1) * φ (h q.2) ∂multivariateGaussian 0 T|
        ≤ C * ∑ i, ∑ j, |S i j - T i j| := fun ⟨a, b⟩ => by
    set e : ({a, b} : Finset A) → A := Subtype.val with he
    set a' : ({a, b} : Finset A) := ⟨a, Finset.mem_insert_self _ _⟩ with ha'
    set b' : ({a, b} : Finset A) := ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      with hb'
    set f : EuclideanSpace ℝ ({a, b} : Finset A) → ℝ := fun g => φ (g a') * φ (g b') with hf
    have hfc : Continuous f :=
      (hφ.continuous.comp (by fun_prop : Continuous fun g : EuclideanSpace ℝ ({a, b} : Finset A) =>
        g a')).mul (hφ.continuous.comp (by fun_prop))
    have hmarg : ∀ S : Matrix A A ℝ, S.PosSemidef →
        ∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0 S
          = ∫ g, f g ∂multivariateGaussian 0 (S.submatrix e e) := fun S hS => by
      have h := TauCeti.Probability.map_comp_multivariateGaussian 0 hS e
      rw [show (WithLp.toLp 2 fun k => (0 : EuclideanSpace ℝ A) (e k)) = 0 from rfl] at h
      rw [← h, integral_map (by fun_prop) hfc.aestronglyMeasurable]
    obtain ⟨C, hC0, hC⟩ := exists_abs_integral_multivariateGaussian_sub_le (hpd a b)
      (L * (2 * |φ 0| + L)) (by positivity)
    refine ⟨C, hC0, fun S hS => ?_⟩
    rw [hmarg S hS, hmarg T hT]
    refine (hC f hfc (abs_feature_mul_sub_le hφ a' b') _ (hS.submatrix e)).trans
      (mul_le_mul_of_nonneg_left ?_ hC0)
    have hinj : Function.Injective e := Subtype.val_injective
    calc ∑ i, ∑ j, |S.submatrix e e i j - T.submatrix e e i j|
        = ∑ q : ({a, b} : Finset A) × ({a, b} : Finset A),
            |S (e q.1) (e q.2) - T (e q.1) (e q.2)| :=
          (Fintype.sum_prod_type' fun i j => |S (e i) (e j) - T (e i) (e j)|).symm
      _ ≤ ∑ q : A × A, |S q.1 q.2 - T q.1 q.2| := by
          refine (Finset.sum_image (f := fun q : A × A => |S q.1 q.2 - T q.1 q.2|)
            (g := Prod.map e e) (hinj.prodMap hinj).injOn).symm.trans_le ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
      _ = ∑ i, ∑ j, |S i j - T i j| := Fintype.sum_prod_type' fun i j => |S i j - T i j|
  choose C hC0 hC using h
  refine ⟨∑ q, C q, fun a b S hS => (hC (a, b) S hS).trans
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _))⟩
  exact Finset.single_le_sum (fun q _ => hC0 q) (Finset.mem_univ (a, b))

/-- The infinite width kernel is positive semidefinite at every depth. -/
theorem posSemidef_infiniteKernel {A : Type*} [Fintype A] [DecidableEq A] {φ : ℝ → ℝ} {L : ℝ≥0}
    {k : ℕ → Matrix A A ℝ} (hφ : LipschitzWith L φ)
    (hk : ∀ ℓ a b, k (ℓ + 1) a b = ∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0
      (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k ℓ a b))
    (h0 : (k 0).PosSemidef) : ∀ ℓ, (k ℓ).PosSemidef
  | 0 => h0
  | ℓ + 1 => by
    have h := TauCeti.posSemidef_integral_mul_star (φ := fun a (h : EuclideanSpace ℝ A) => φ (h a))
      (μ := multivariateGaussian 0
        (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k ℓ a b))
      fun a => hφ.memLp_comp_apply_multivariateGaussian _ a (by simp)
    refine (congrArg Matrix.PosSemidef ?_).mp h
    ext a b
    simp [hk ℓ a b]

/-- The conditional step: given the current kernel `K`, the next kernel error is controlled by
the diagonals of `K` and the distance of `K` to the infinite width kernel `k`. -/
private lemma lintegral_next_featureKernel_sub_pow_four_le (hφ : LipschitzWith L φ)
    {k k' : Matrix A A ℝ}
    (hk : ∀ a b, k' a b = ∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0
      (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k a b))
    {c Cl : ℝ} (hc : 0 ≤ c)
    (hnext : ∀ K : Matrix A A ℝ, K.PosSemidef → ∀ a,
      ∫ h, φ (h a) ^ 8 ∂multivariateGaussian 0
          (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * K a b)
        ≤ c * (1 + K a a ^ 4))
    (hlip : ∀ (a b : A) (S : Matrix A A ℝ), S.PosSemidef →
      |(∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0 S) - ∫ h, φ (h a) * φ (h b)
          ∂multivariateGaussian 0
            (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k a b)|
        ≤ Cl * ∑ i, ∑ j, |S i j - (Matrix.of fun a b =>
          (p.biasVariance : ℝ) + p.weightVariance * k a b) i j|)
    {m N : ℕ} (hm0 : 0 < m) (hmN : m ≤ N) {K : Matrix A A ℝ} (hK : K.PosSemidef) (a b : A) :
    ∫⁻ u, ENNReal.ofReal ((normalizedGram (fun a j => φ (u j a)) a b - k' a b) ^ 4)
        ∂(Measure.pi fun _ : Fin N => multivariateGaussian 0 (Matrix.of fun a b =>
          (p.biasVariance : ℝ) + p.weightVariance * K a b))
      ≤ ENNReal.ofReal (8 * (64 * (8 * (c * (1 + K a a ^ 4) + c * (1 + K b b ^ 4))) / (m : ℝ) ^ 2
        + Cl ^ 4 * ((p.weightVariance : ℝ) ^ 4 * (Fintype.card (A × A) : ℝ) ^ 3)
          * ∑ q : A × A, (K q.1 q.2 - k q.1 q.2) ^ 4)) := by
  have hS := posSemidef_bias_add_weight p hK
  have hbias := hlip a b _ hS
  rw [← hk a b] at hbias
  have hE := pow_le_pow_left₀ (abs_nonneg _) hbias 4
  rw [Even.pow_abs (show Even 4 by decide), mul_pow] at hE
  have hE' := hE.trans (mul_le_mul_of_nonneg_left
    (sum_abs_covariance_sub_pow_four_le p K k) (by positivity))
  rw [← mul_assoc (Cl ^ 4)] at hE'
  have h := lintegral_next_kernel_sub_pow_four_le hφ (S := Matrix.of fun a b =>
    (p.biasVariance : ℝ) + p.weightVariance * K a b) (hm0.trans_le hmN) a b (k' a b)
    (add_le_add (hnext _ hK a) (hnext _ hK b)) hE'
  refine (le_of_eq (lintegral_congr fun u => ?_)).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  · rw [normalizedGram_apply, Fintype.card_fin]
  · have h4 : ∀ y : A, 0 ≤ K y y ^ 4 := fun y => Even.pow_nonneg (by decide) _
    have := h4 a
    have := h4 b
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hmN) 2)

/-- Averaging the conditional bound over the current layer. -/
private lemma integrable_and_integral_kernel_bound_le {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} [IsProbabilityMeasure μ] {U V : α → ℝ} {W : ι → α → ℝ} (hU : Integrable U μ)
    (hV : Integrable V μ) (hW : ∀ i, Integrable (W i) μ) {c E R C M : ℝ} (hc : 0 ≤ c)
    (hE : 0 ≤ E) (hM : 0 ≤ M) (hUR : ∫ x, U x ∂μ ≤ R) (hVR : ∫ x, V x ∂μ ≤ R)
    (hWC : ∀ i, ∫ x, W i x ∂μ ≤ C / M) :
    Integrable (fun x => 8 * (64 * (8 * (c * (1 + U x) + c * (1 + V x))) / M
        + E * ∑ i, W i x)) μ ∧
      ∫ x, 8 * (64 * (8 * (c * (1 + U x) + c * (1 + V x))) / M + E * ∑ i, W i x) ∂μ
        ≤ 8 * (64 * (8 * (c * (2 + 2 * R))) + E * (Fintype.card ι * C)) / M := by
  have h1 : ∀ U : α → ℝ, Integrable U μ → Integrable (fun x => c * (1 + U x)) μ :=
    fun U hU => ((integrable_const 1).add hU).const_mul c
  have h2 : ∀ U : α → ℝ, Integrable U μ → ∫ x, U x ∂μ ≤ R → ∫ x, c * (1 + U x) ∂μ ≤ c * (1 + R) :=
    fun U hU hUR => by
      rw [integral_const_mul, integral_add (integrable_const _) hU, integral_const, probReal_univ,
        one_smul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hUR) hc
  have hsum := integrable_finsetSum Finset.univ fun i _ => hW i
  have hD : Integrable (fun x => 64 * (8 * (c * (1 + U x) + c * (1 + V x))) / M) μ :=
    ((((h1 U hU).add (h1 V hV)).const_mul 8).const_mul 64).div_const M
  refine ⟨(hD.add (hsum.const_mul E)).const_mul 8, ?_⟩
  have hab : ∫ x, (c * (1 + U x) + c * (1 + V x)) ∂μ ≤ c * (2 + 2 * R) := by
    rw [integral_add (h1 U hU) (h1 V hV)]
    exact (add_le_add (h2 U hU hUR) (h2 V hV hVR)).trans_eq (by ring)
  have hS : ∑ i, ∫ x, W i x ∂μ ≤ Fintype.card ι * (C / M) :=
    (Finset.sum_le_card_nsmul _ _ (C / M) fun i _ => hWC i).trans_eq
      (by rw [nsmul_eq_mul, Finset.card_univ])
  rw [integral_const_mul, integral_add hD (hsum.const_mul _), integral_div, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hW i]
  refine (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab (by norm_num)) (by norm_num)) hM)
    (mul_le_mul_of_nonneg_left hS hE)) (by norm_num)).trans_eq (by ring)

/-- **The feature kernel concentrates at every depth for Lipschitz activations.** If the infinite
width covariances of each pair of inputs are nondegenerate at the first `ℓ` layers, then
`E (K⁽ˡ⁾_ab - k⁽ˡ⁾_ab)⁴ ≤ C / m²` when all widths are at least `m`. -/
theorem exists_integral_featureKernel_sub_pow_four_le_of_lipschitzWith (hφ : LipschitzWith L φ)
    {k : ℕ → Matrix A A ℝ}
    (hk : ∀ ℓ a b, k (ℓ + 1) a b = ∫ h, φ (h a) * φ (h b) ∂multivariateGaussian 0
      (Matrix.of fun a b => (p.biasVariance : ℝ) + p.weightVariance * k ℓ a b)) (ℓ : ℕ)
    (hpd : ∀ j < ℓ, ∀ a b : A, ((Matrix.of fun a b =>
      (p.biasVariance : ℝ) + p.weightVariance * k j a b).submatrix
        (Subtype.val : ({a, b} : Finset A) → A) Subtype.val).PosDef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ → ℕ) (D : A → Fin (n 0) → ℝ), normalizedGram D = k 0 →
      ∀ m : ℕ, 0 < m → (∀ j, m ≤ n j) → ∀ a b,
        Integrable (fun z => (normalizedGram z a b - k ℓ a b) ^ 4) (featureLaw φ p n D ℓ) ∧
          ∫ z, (normalizedGram z a b - k ℓ a b) ^ 4 ∂featureLaw φ p n D ℓ ≤ C / m ^ 2 := by
  have hm := hφ.continuous.measurable
  induction ℓ with
  | zero =>
    refine ⟨0, le_rfl, fun n D hD m _ _ a b => ?_⟩
    rw [show featureLaw φ p n D 0 = .dirac D from rfl]; refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac' _ _ ((measurable_normalizedGram_apply a b).sub_const
      _ |>.pow_const 4).stronglyMeasurable, hD]
    simp
  | succ ℓ ih =>
    by_cases h0 : (k 0).PosSemidef; swap
    · exact ⟨0, le_rfl, fun n D hD => (h0 (hD ▸ Matrix.normalizedGram_posSemidef D)).elim⟩
    obtain ⟨C, hC0, hC⟩ := ih fun j hj => hpd j (by omega)
    obtain ⟨Cl, hlip⟩ := exists_abs_integral_feature_mul_sub_le hφ
      (posSemidef_bias_add_weight p (posSemidef_infiniteKernel p hφ hk h0 ℓ))
      (hpd ℓ (Nat.lt_succ_self ℓ))
    obtain ⟨c, hc, hnext⟩ := exists_integral_feature_next_le (A := A) p hφ
    obtain ⟨R, hR0, hR⟩ := exists_lintegral_featureKernel_diag_pow_four_le p hφ (k 0) ℓ
    set N : ℝ := (Fintype.card (A × A) : ℝ); set w : ℝ := (p.weightVariance : ℝ) with hw
    set E := Cl ^ 4 * (w ^ 4 * N ^ 3)
    refine ⟨8 * (64 * (8 * (c * (2 + 2 * R))) + E * (N * C)), by positivity,
      fun n D hD m hm0 hmn a b => ?_⟩
    have hn : ∀ j, 0 < n j := fun j => hm0.trans_le (hmn j)
    have := isProbabilityMeasure_featureLaw p n D hm ℓ
    obtain ⟨R', hR'0, hR'⟩ := exists_lintegral_featureKernel_diag_pow_four_le p hφ (k 0) (ℓ + 1)
    have hint := integrable_featureKernel_sub_pow_of_diag p n D hφ (ℓ + 1) hR'0
      (hR' n D hD hn) a b (k (ℓ + 1) a b)
    refine ⟨hint, ?_⟩
    have hd := fun a => integrable_and_integral_diag_pow_four_le p n D hR0 (hR n D hD hn a)
    have he : ∀ q : A × A, Integrable (fun x => (normalizedGram x q.1 q.2 - k ℓ q.1 q.2) ^ 4)
        (featureLaw φ p n D ℓ) := fun q => (hC n D hD m hm0 hmn q.1 q.2).1
    have hstep := fun x : A → Fin (n ℓ) → ℝ => lintegral_next_featureKernel_sub_pow_four_le p hφ
      (hk ℓ) hc hnext hlip hm0 (hmn (ℓ + 1)) (Matrix.normalizedGram_posSemidef x) a b
    obtain ⟨hGi, hGle⟩ := integrable_and_integral_kernel_bound_le (μ := featureLaw φ p n D ℓ)
      (hd a).1 (hd b).1 he hc (E := E) (M := (m : ℝ) ^ 2) (by positivity) (by positivity)
      (hd a).2 (hd b).2 fun q => (hC n D hD m hm0 hmn q.1 q.2).2
    have hG0 : ∀ x : A → Fin (n ℓ) → ℝ, 0 ≤ 8 * (64 * (8 * (c * (1 + normalizedGram x a a ^ 4)
        + c * (1 + normalizedGram x b b ^ 4))) / (m : ℝ) ^ 2
        + E * ∑ q : A × A, (normalizedGram x q.1 q.2 - k ℓ q.1 q.2) ^ 4) := fun x => by
      have h : ∀ y : A, 0 ≤ normalizedGram x y y ^ 4 := fun y => Even.pow_nonneg (by decide) _
      have h' : 0 ≤ ∑ q : A × A, (normalizedGram x q.1 q.2 - k ℓ q.1 q.2) ^ 4 :=
        Finset.sum_nonneg fun q _ => Even.pow_nonneg (by decide) _
      have := h a; have := h b
      positivity
    refine le_trans ?_ hGle
    rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg hG0),
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun z => Even.pow_nonneg (by decide) _),
      ofReal_integral_eq_lintegral_ofReal hGi (.of_forall hG0),
      lintegral_featureLaw_succ p n D hm ℓ (g := fun z => ENNReal.ofReal _)
        (((measurable_normalizedGram_apply a b).sub_const _).pow_const 4).ennreal_ofReal]
    exact lintegral_mono hstep

end NeuralNetwork
