/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPParameters
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPRecursion
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ArctanTruncation
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianContinuity

/-!
# Truncating Lipschitz denoisers of approximate message passing

State evolution is first proved for bounded denoisers. A Lipschitz denoiser `f` is approximated by
the bounded ones `T arctan (f / T)`, which satisfy the hypotheses for bounded denoisers, and the
state evolution parameters of the truncated denoisers converge to those of `f` as `T → ∞`.

## Main results

* `ProbabilityTheory.IsAmpLipschitzDenoisers`: the hypotheses on Lipschitz denoisers.
* `ProbabilityTheory.IsAmpLipschitzDenoisers.isAmpMemParameters_truncation`: the truncated
  denoisers satisfy the hypotheses of the bounded case.
* `ProbabilityTheory.IsAmpLipschitzDenoisers.tendsto_ampMemCov_truncation`: the state evolution
  parameters of the truncated denoisers converge.
* `ProbabilityTheory.IsAmpLipschitzDenoisers.posSemidef_ampMemCov`: the state evolution
  covariances of Lipschitz denoisers are positive semidefinite.

## References

The sources below treat Lipschitz denoisers directly. The reduction to bounded denoisers by
truncation is not taken from them.

* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57 (2011).
* A. Javanmard and A. Montanari, *State evolution for general approximate message passing
  algorithms, with applications to spatial coupling*, Information and Inference 2 (2013).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal Matrix Matrix.Norms.L2Operator MatrixOrder

namespace ProbabilityTheory

/-! ### Lipschitz denoisers -/

variable {S : Type*} [MeasurableSpace S]

/-- Denoisers of the whole history which are Lipschitz, of linear growth, with bounded and
Lipschitz partial derivatives. -/
structure IsAmpLipschitzDenoisers (f : ∀ k, S → (Fin k → ℝ) → ℝ)
    (f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ) (C L M : ℕ → ℝ≥0) : Prop where
  measurable : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1
  abs_zero_le : ∀ k s, |f k s 0| ≤ C k
  hasFDerivAt : ∀ k s x, HasFDerivAt (f k s)
    (∑ a, f' k s x a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a) x
  abs_deriv_le : ∀ k s x a, |f' k s x a| ≤ L k
  lipschitzWith_deriv : ∀ k s, LipschitzWith (M k) (f' k s)

namespace IsAmpLipschitzDenoisers

variable {f : ∀ k, S → (Fin k → ℝ) → ℝ} {f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ}
  {C L M : ℕ → ℝ≥0}

theorem lipschitzWith (h : IsAmpLipschitzDenoisers f f' C L M) (k : ℕ) (s : S) :
    LipschitzWith (k * L k) (f k s) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (fun x => (h.hasFDerivAt k s x).differentiableAt)
    fun x => ?_
  rw [(h.hasFDerivAt k s x).fderiv]
  refine (nnNorm_sum_le _ _).trans ?_
  have h1 (a : Fin k) : ‖f' k s x a • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin k => ℝ) a‖₊ ≤ L k := by
    refine ContinuousLinearMap.opNNNorm_le_bound _ _ fun y => ?_
    rw [_root_.smul_apply, ContinuousLinearMap.proj_apply, nnNorm_smul]
    refine mul_le_mul' ?_ (nnNorm_le_pi_nnNorm y a)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact h.abs_deriv_le k s x a
  simpa using sum_le_card_nsmul univ _ (L k) fun a _ => h1 a

theorem abs_le (h : IsAmpLipschitzDenoisers f f' C L M) (k : ℕ) (s : S) (x : Fin k → ℝ) :
    |f k s x| ≤ C k + k * L k * ‖x‖ := by
  have h1 := (h.lipschitzWith k s).dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right, NNReal.coe_mul, NNReal.coe_natCast] at h1
  have h2 := h.abs_zero_le k s
  have h3 := abs_sub_abs_le_abs_sub (f k s x) (f k s 0)
  linarith

/-- The partial derivatives of the truncated denoisers are Lipschitz. -/
theorem lipschitzWith_truncation_deriv (h : IsAmpLipschitzDenoisers f f' C L M) {T : ℝ}
    (hT : 0 < T) (k : ℕ) (s : S) :
    LipschitzWith (M k + L k * (2 * (k * L k) / T.toNNReal))
      fun x a => (1 + (f k s x / T) ^ 2)⁻¹ * f' k s x a := by
  refine LipschitzWith.of_dist_le_mul fun x y => (dist_pi_le_iff (by positivity)).2 fun a => ?_
  set g := fun u : ℝ => (1 + (u / T) ^ 2)⁻¹ with hg
  have hg1 (u : ℝ) : |g u| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  have hg2 (u v : ℝ) : |g u - g v| ≤ 2 / T * |u - v| := by
    have h1 : g u - g v = (v / T - u / T) * ((u / T + v / T) * g u * g v) := by
      have e1 : (1 + (u / T) ^ 2) ≠ 0 := by positivity
      have e2 : (1 + (v / T) ^ 2) ≠ 0 := by positivity
      simp only [hg]
      field_simp
      ring
    have h2 : |(u / T + v / T) * g u * g v| ≤ 2 := by
      have h3 (w : ℝ) : |w / T| * g w ≤ 1 := by
        rw [hg]
        refine (mul_inv_le_iff₀ (by positivity)).2 ?_
        nlinarith [sq_nonneg (|w / T| - 1), sq_abs (w / T)]
      have h4 : 0 ≤ g u := by positivity
      have h5 : 0 ≤ g v := by positivity
      rw [abs_mul, abs_mul, abs_of_nonneg h4, abs_of_nonneg h5]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_add_le _ _) h4)
        h5).trans ?_
      have h6 := mul_le_mul (h3 u) ((le_abs_self (g v)).trans (hg1 v)) h5 zero_le_one
      have h7 := mul_le_mul (h3 v) ((le_abs_self (g u)).trans (hg1 u)) h4 zero_le_one
      nlinarith
    rw [h1, abs_mul, abs_sub_comm, ← sub_div, abs_div, abs_of_pos hT]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    ring
  have hf := (h.lipschitzWith k s).dist_le_mul x y
  have hf' := (dist_le_pi_dist _ _ a).trans ((h.lipschitzWith_deriv k s).dist_le_mul x y)
  rw [Real.dist_eq] at hf hf' ⊢
  have e : g (f k s x) * f' k s x a - g (f k s y) * f' k s y a =
      g (f k s x) * (f' k s x a - f' k s y a) + (g (f k s x) - g (f k s y)) * f' k s y a := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have b1 := mul_le_mul (hg1 (f k s x)) hf' (abs_nonneg _) zero_le_one
  have b2 := mul_le_mul ((hg2 (f k s x) (f k s y)).trans
    (mul_le_mul_of_nonneg_left hf (by positivity))) (h.abs_deriv_le k s y a) (abs_nonneg _)
    (by positivity)
  refine (add_le_add b1 b2).trans_eq ?_
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat,
    Real.coe_toNNReal _ hT.le, NNReal.coe_natCast]
  ring

/-- The truncated denoisers satisfy the hypotheses of the bounded case. -/
theorem isAmpMemParameters_truncation (h : IsAmpLipschitzDenoisers f f' C L M) {lam : ℝ}
    {lamSeq : ℕ → ℝ} (hlam : Tendsto lamSeq atTop (𝓝 lam)) {T : ℝ} (hT : 0 < T) :
    IsAmpMemParameters lam lamSeq (fun k s x => T * Real.arctan (f k s x / T))
      (fun k s x a => (1 + (f k s x / T) ^ 2)⁻¹ * f' k s x a)
      (fun _ k s x => T * Real.arctan (f k s x / T))
      (fun _ k s x a => (1 + (f k s x / T) ^ 2)⁻¹ * f' k s x a)
      (fun _ => (T * (Real.pi / 2)).toNNReal) L
      (fun k => M k + L k * (2 * (k * L k) / T.toNNReal)) where
  lam_tendsto := hlam
  denoiser_tendsto k := Metric.tendstoUniformly_iff.2 fun ε hε =>
    .of_forall fun _ _ => by simpa using hε
  denoiser'_tendsto k j := Metric.tendstoUniformly_iff.2 fun ε hε =>
    .of_forall fun _ _ => by simpa using hε
  measurable _ k := ((Real.continuous_arctan.measurable.comp
    ((h.measurable k).div_const T))).const_mul T
  abs_le _ k s x := (Real.abs_mul_arctan_div_le hT _).trans (Real.le_coe_toNNReal _)
  hasFDerivAt _ k s x := by
    refine ((Real.hasDerivAt_mul_arctan_div hT _).comp_hasFDerivAt x
      (h.hasFDerivAt k s x)).congr_fderiv ?_
    rw [smul_sum]
    exact sum_congr rfl fun a _ => smul_smul _ _ _
  abs_deriv_le _ k s x a := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))).trans
      (h.abs_deriv_le k s x a)
  lipschitzWith_deriv _ k s := h.lipschitzWith_truncation_deriv hT k s

end IsAmpLipschitzDenoisers

/-! ### Convergence of the state evolution parameters -/

namespace IsAmpLipschitzDenoisers

variable {f : ∀ k, S → (Fin k → ℝ) → ℝ} {f' : ∀ k, S → (Fin k → ℝ) → Fin k → ℝ}
  {C L M : ℕ → ℝ≥0} {ν : Measure S} [IsProbabilityMeasure ν] {σ : S → ℝ} {R lam : ℝ}

/-- The denoisers truncated at the level `n + 1`. -/
local notation "g[" n "]" => fun k s x =>
  (((n : ℕ) : ℝ) + 1) * Real.arctan (f k s x / (((n : ℕ) : ℝ) + 1))

omit [IsProbabilityMeasure ν] in
/-- A truncated denoiser read along a Gaussian channel grows at most linearly in the noise. -/
private theorem exists_abs_truncation_channel_le (h : IsAmpLipschitzDenoisers f f' C L M)
    (hR : ∀ᵐ s ∂ν, |σ s| ≤ R) {k K : ℕ} (hk : k ≤ K) {μ : ℕ → Fin k → ℝ} {m : ℝ}
    (hμ : ∀ n j, |μ n j| ≤ m) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ᵐ s ∂ν, ∀ n (z : EuclideanSpace ℝ (Fin K)),
      |g[n] k s fun j => μ n j * σ s + z (Fin.castLE hk j)| ≤ P * (1 + ‖z‖) := by
  set P := C k + k * L k * (|m| * |R|) + k * L k with hP
  refine ⟨P, by positivity, ?_⟩
  filter_upwards [hR] with s hs n z
  refine (Real.abs_mul_arctan_div_le_abs (by positivity) _).trans ((h.abs_le k s _).trans ?_)
  have h1 : ‖fun j => μ n j * σ s + z (Fin.castLE hk j)‖ ≤ |m| * |R| + ‖z‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (norm_add_le _ _).trans
      (add_le_add ?_ (PiLp.norm_apply_le z _))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hμ n j).trans (le_abs_self m)) (hs.trans (le_abs_self R)) (abs_nonneg _)
      (abs_nonneg _)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by positivity))).trans ?_
  have h2 : 0 ≤ (C k + k * L k * (|m| * |R|)) * ‖z‖ := by positivity
  have h3 : (0 : ℝ) ≤ k * L k := by positivity
  rw [hP]
  nlinarith

/-- A truncated denoiser read along a convergent Gaussian channel converges. -/
private theorem tendsto_truncation_channel (h : IsAmpLipschitzDenoisers f f' C L M) {k K : ℕ}
    (hk : k ≤ K) {μ : ℕ → Fin k → ℝ} {μ₀ : Fin k → ℝ} (hμ : Tendsto μ atTop (𝓝 μ₀)) (s : S)
    {z : ℕ → EuclideanSpace ℝ (Fin K)} {z₀ : EuclideanSpace ℝ (Fin K)}
    (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun n => g[n] k s fun j => μ n j * σ s + z n (Fin.castLE hk j)) atTop
      (𝓝 (f k s fun j => μ₀ j * σ s + z₀ (Fin.castLE hk j))) := by
  refine Real.tendsto_mul_arctan_div (((h.lipschitzWith k s).continuous.tendsto _).comp ?_)
  exact tendsto_pi_nhds.2 fun j => ((tendsto_pi_nhds.1 hμ j).mul_const _).add
    (((PiLp.continuous_apply 2 _ _).tendsto _).comp hz)

private theorem measurable_channel (h : IsAmpLipschitzDenoisers f f' C L M) (hσ : Measurable σ)
    {k K : ℕ} (hk : k ≤ K) (μ : Fin k → ℝ) :
    Measurable fun p : S × EuclideanSpace ℝ (Fin K) =>
      f k p.1 fun j => μ j * σ p.1 + p.2 (Fin.castLE hk j) :=
  (h.measurable k).comp (by fun_prop : Measurable fun p : S × EuclideanSpace ℝ (Fin K) =>
    (fun j => μ j * σ p.1 + p.2 (Fin.castLE hk j), p.1))

private theorem measurable_truncation_channel (h : IsAmpLipschitzDenoisers f f' C L M)
    (hσ : Measurable σ) (n : ℕ) {k K : ℕ} (hk : k ≤ K) (μ : Fin k → ℝ) :
    Measurable fun p : S × EuclideanSpace ℝ (Fin K) =>
      g[n] k p.1 fun j => μ j * σ p.1 + p.2 (Fin.castLE hk j) :=
  (Real.continuous_arctan.measurable.comp
    ((h.measurable_channel hσ hk μ).div_const _)).const_mul _

private theorem posSemidef_truncation (h : IsAmpLipschitzDenoisers f f' C L M)
    (hσ : Measurable σ) (n K : ℕ) :
    (Matrix.of fun a b : Fin K => ampMemCov ν σ lam (g[n]) a b).PosSemidef :=
  ProbabilityTheory.posSemidef_ampMemCov (ν := ν) (lam := lam) hσ
    (fun k => (Real.continuous_arctan.measurable.comp
      ((h.measurable k).div_const _)).const_mul _)
    (B := fun _ => (((n : ℝ) + 1) * (Real.pi / 2)).toNNReal)
    (fun _ _ _ => (Real.abs_mul_arctan_div_le (by positivity) _).trans (Real.le_coe_toNNReal _)) K

/-- Limits of the truncated covariances form positive semidefinite matrices. -/
private theorem posSemidef_of_tendsto_truncation (h : IsAmpLipschitzDenoisers f f' C L M)
    (hσ : Measurable σ) {K : ℕ} (hC : ∀ x < K, ∀ y < K,
      Tendsto (fun n : ℕ => ampMemCov ν σ lam (g[n]) x y) atTop (𝓝 (ampMemCov ν σ lam f x y))) :
    (Matrix.of fun a b : Fin K => ampMemCov ν σ lam f a b).PosSemidef := by
  have hlim : Tendsto (fun n : ℕ => Matrix.of fun a b : Fin K => ampMemCov ν σ lam (g[n]) a b)
      atTop (𝓝 (Matrix.of fun a b : Fin K => ampMemCov ν σ lam f a b)) :=
    tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => hC a a.isLt b b.isLt
  exact isClosed_setOfPred_posSemidef.mem_of_tendsto hlim
    (.of_forall fun n => h.posSemidef_truncation hσ n K)

/-- The means of the truncated denoisers converge at the next time. -/
private theorem tendsto_ampMemMean_truncation_step (h : IsAmpLipschitzDenoisers f f' C L M)
    (hσ : Measurable σ) (hR : ∀ᵐ s ∂ν, |σ s| ≤ R) {k : ℕ}
    (hC : ∀ x < k, ∀ y < k,
      Tendsto (fun n : ℕ => ampMemCov ν σ lam (g[n]) x y) atTop (𝓝 (ampMemCov ν σ lam f x y)))
    (hμ : ∀ j < k,
      Tendsto (fun n : ℕ => ampMemMean ν σ lam (g[n]) j) atTop (𝓝 (ampMemMean ν σ lam f j))) :
    Tendsto (fun n : ℕ => ampMemMean ν σ lam (g[n]) k) atTop (𝓝 (ampMemMean ν σ lam f k)) := by
  have hμv : Tendsto (fun (n : ℕ) (j : Fin k) => ampMemMean ν σ lam (g[n]) j) atTop
      (𝓝 fun j : Fin k => ampMemMean ν σ lam f j) := tendsto_pi_nhds.2 fun j => hμ j j.isLt
  obtain ⟨m, hm⟩ := hμv.norm.bddAbove_range
  obtain ⟨P, hP0, hP⟩ := h.exists_abs_truncation_channel_le hR (le_refl k) (m := m)
    fun n j => (norm_le_pi_norm _ j).trans (hm ⟨n, rfl⟩)
  rw [ampMemMean_eq (f := f)]
  refine Tendsto.congr (fun n => (ampMemMean_eq (f := g[n]) k).symm) ?_
  refine (tendsto_integral_prod_multivariateGaussian
    (fun n => h.posSemidef_truncation hσ n k) (h.posSemidef_of_tendsto_truncation hσ hC)
    (tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => hC a a.isLt b b.isLt)
    (fun n => ((hσ.comp measurable_fst).mul
      (h.measurable_truncation_channel hσ n (le_refl k) _)).stronglyMeasurable)
    ((hσ.comp measurable_fst).mul (h.measurable_channel hσ (le_refl k) _)).stronglyMeasurable
    (D := |R| * P * 2) (p := 2) ?_ fun s z z₀ hz =>
      (h.tendsto_truncation_channel _ hμv s hz).const_mul _
    ).const_mul _
  filter_upwards [hR, hP] with s hs hs' n z
  rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  refine (mul_le_mul (hs.trans (le_abs_self R)) (hs' n z) (abs_nonneg _) (abs_nonneg _)).trans ?_
  have h1 : 1 + ‖z‖ ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg (‖z‖ - 1)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hP0) (abs_nonneg R)).trans_eq
    (by ring)

/-- The covariances of the truncated denoisers converge at the next times. -/
private theorem tendsto_ampMemCov_truncation_step (h : IsAmpLipschitzDenoisers f f' C L M)
    (hσ : Measurable σ) (hR : ∀ᵐ s ∂ν, |σ s| ≤ R) {a b : ℕ}
    (hC : ∀ x < max a b, ∀ y < max a b,
      Tendsto (fun n : ℕ => ampMemCov ν σ lam (g[n]) x y) atTop (𝓝 (ampMemCov ν σ lam f x y)))
    (hμ : ∀ j < max a b,
      Tendsto (fun n : ℕ => ampMemMean ν σ lam (g[n]) j) atTop (𝓝 (ampMemMean ν σ lam f j))) :
    Tendsto (fun n : ℕ => ampMemCov ν σ lam (g[n]) a b) atTop (𝓝 (ampMemCov ν σ lam f a b)) := by
  have hv (c : ℕ) (hc : c ≤ max a b) :
      Tendsto (fun (n : ℕ) (j : Fin c) => ampMemMean ν σ lam (g[n]) j) atTop
        (𝓝 fun j : Fin c => ampMemMean ν σ lam f j) :=
    tendsto_pi_nhds.2 fun j => hμ j (j.isLt.trans_le hc)
  have hP (c : ℕ) (hc : c ≤ max a b) : ∃ P : ℝ, 0 ≤ P ∧ ∀ᵐ s ∂ν, ∀ n
      (z : EuclideanSpace ℝ (Fin (max a b))),
      |g[n] c s fun j => ampMemMean ν σ lam (g[n]) j * σ s + z (Fin.castLE hc j)| ≤
        P * (1 + ‖z‖) := by
    obtain ⟨m, hm⟩ := (hv c hc).norm.bddAbove_range
    exact h.exists_abs_truncation_channel_le hR hc (m := m)
      fun n j => (norm_le_pi_norm _ j).trans (hm ⟨n, rfl⟩)
  obtain ⟨Pa, hPa0, hPa⟩ := hP a (le_max_left a b)
  obtain ⟨Pb, hPb0, hPb⟩ := hP b (le_max_right a b)
  rw [ampMemCov_eq (f := f)]
  refine Tendsto.congr (fun n => (ampMemCov_eq (f := g[n]) a b).symm) ?_
  refine tendsto_integral_prod_multivariateGaussian
    (fun n => h.posSemidef_truncation hσ n _) (h.posSemidef_of_tendsto_truncation hσ hC)
    (tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y => hC x x.isLt y y.isLt)
    (fun n => ((h.measurable_truncation_channel hσ n (le_max_left a b) _).mul
      (h.measurable_truncation_channel hσ n (le_max_right a b) _)).stronglyMeasurable)
    ((h.measurable_channel hσ (le_max_left a b) _).mul
      (h.measurable_channel hσ (le_max_right a b) _)).stronglyMeasurable
    (D := Pa * Pb * 2) (p := 2) ?_ fun s z z₀ hz =>
      (h.tendsto_truncation_channel _ (hv a (le_max_left a b)) s hz).mul
        (h.tendsto_truncation_channel _ (hv b (le_max_right a b)) s hz)
  filter_upwards [hPa, hPb] with s ha hb n z
  rw [Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul (ha n z) (hb n z) (abs_nonneg _) (by positivity)).trans ?_
  have h1 : (1 + ‖z‖) * (1 + ‖z‖) ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg (‖z‖ - 1)]
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left h1
    (mul_nonneg hPa0 hPb0)).trans_eq (by ring))

/-- **The state evolution parameters of the truncated denoisers converge** to those of the
Lipschitz denoisers. -/
theorem tendsto_ampMemCov_truncation (h : IsAmpLipschitzDenoisers f f' C L M)
    (hσ : Measurable σ) (hR : ∀ᵐ s ∂ν, |σ s| ≤ R) (K : ℕ) :
    (∀ x < K, ∀ y < K,
      Tendsto (fun n : ℕ => ampMemCov ν σ lam (g[n]) x y) atTop (𝓝 (ampMemCov ν σ lam f x y))) ∧
      ∀ j < K,
        Tendsto (fun n : ℕ => ampMemMean ν σ lam (g[n]) j) atTop (𝓝 (ampMemMean ν σ lam f j)) := by
  induction K with
  | zero => exact ⟨fun x hx => absurd hx (Nat.not_lt_zero x), fun j hj => absurd hj
      (Nat.not_lt_zero j)⟩
  | succ K ih =>
    have hμ (j : ℕ) (hj : j < K + 1) :
        Tendsto (fun n : ℕ => ampMemMean ν σ lam (g[n]) j) atTop (𝓝 (ampMemMean ν σ lam f j)) := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact ih.2 j hj
      · exact h.tendsto_ampMemMean_truncation_step hσ hR ih.1 ih.2
    refine ⟨fun x hx y hy => ?_, hμ⟩
    have hxy : max x y ≤ K := max_le (Nat.lt_succ_iff.1 hx) (Nat.lt_succ_iff.1 hy)
    refine h.tendsto_ampMemCov_truncation_step hσ hR (fun x' hx' y' hy' => ?_)
      fun j hj => hμ j (hj.trans_le (hxy.trans (Nat.le_succ K)))
    exact ih.1 x' (hx'.trans_le hxy) y' (hy'.trans_le hxy)

/-- **The state evolution covariances of Lipschitz denoisers are positive semidefinite.** -/
theorem posSemidef_ampMemCov (h : IsAmpLipschitzDenoisers f f' C L M) (hσ : Measurable σ)
    (hR : ∀ᵐ s ∂ν, |σ s| ≤ R) (K : ℕ) :
    (Matrix.of fun a b : Fin K => ampMemCov ν σ lam f a b).PosSemidef :=
  h.posSemidef_of_tendsto_truncation hσ (h.tendsto_ampMemCov_truncation hσ hR K).1

end IsAmpLipschitzDenoisers

end ProbabilityTheory
