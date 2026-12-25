/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.AnisotropicProjectorLimit

/-!
# The bias of minimum norm interpolation with anisotropic Gaussian covariates

Take `r` samples of `d` Gaussian covariates with covariance `diag(s)`, `r < d`, and noiseless
labels of a target `u`. The minimum norm interpolator misses `(1 - P) u`, where `P` projects on the
columns of `diag(√s) G`, so its excess risk is `∑ᵢ sᵢ ((1 - P) u)ᵢ²`. This is not a quadratic form
in `P`. It is the derivative at `t = 0` of `g t = u_tᵀ (1 - P_t) u_t`, for the variances
`sᵢ (1 + t sᵢ)` and the target `uᵢ √(1 + t sᵢ)`. The function `g` is a minimum of affine functions
of `t`, hence concave, and converges to an explicit limit `L t` by
`tendsto_measure_projector_quadForm_deviation`; so its derivative converges to `L' 0`.

## Main results

* `LinearRegression.DoubleDescent.tendsto_measure_interpolationBias_deviation`: the excess risk
  converges in probability to `L' 0`.

## References

* T. Hastie, A. Montanari, S. Rosset, R. J. Tibshirani, *Surprises in high-dimensional ridgeless
  least squares interpolation*, arXiv:1903.08560, Theorem 2: the bias of the minimum norm
  interpolator with a general covariance. Here the covariates are Gaussian, the covariance is
  diagonal and the hypothesis is the convergence of `L`; the proof by concavity in `t` is not in
  that paper.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology

namespace LinearRegression.DoubleDescent

local notation "γ[" d ", " r "]" => Measure.pi fun _ : Fin d => Measure.pi fun _ : Fin r =>
  gaussianReal 0 1

/-- The features `diag(√s) G`. -/
local notation "𝐅[" s ", " G "]" => (diagonal (fun i => √(s i)) * Matrix.of G)

/-- The projector off the features. -/
local notation "𝐐[" s ", " G "]" => (1 - gramProjector 𝐅[s, G])

/-- **Concavity in the perturbation parameter.** With variances `sᵢ (1 + t sᵢ)` and target
`uᵢ √(1 + t sᵢ)` the residual is at most its value at `t = 0` plus `t` times the excess risk. -/
private lemma quadForm_perturbed_le {d r : ℕ} {s u : Fin d → ℝ} {t : ℝ} (hs : ∀ i, 0 < s i)
    (ht : ∀ i, 0 < 1 + t * s i) {G : Fin d → Fin r → ℝ}
    (hG : IsUnit ((Matrix.of G)ᵀ * Matrix.of G).det) :
    (fun i => u i * √(1 + t * s i)) ⬝ᵥ (𝐐[fun i => s i * (1 + t * s i), G] *ᵥ
        fun i => u i * √(1 + t * s i)) ≤
      u ⬝ᵥ (𝐐[s, G] *ᵥ u) + t * ∑ i, s i * ((𝐐[s, G] *ᵥ u) i) ^ 2 := by
  have h0 := isUnit_det_gram_features hs hG
  have h1 := isUnit_det_gram_features (fun i => mul_pos (hs i) (ht i)) hG
  set z := (((𝐅[s, G])ᵀ * 𝐅[s, G])⁻¹ * (𝐅[s, G])ᵀ) *ᵥ u with hz
  have hres : 𝐐[s, G] *ᵥ u = u - 𝐅[s, G] *ᵥ z := one_sub_gramProjector_mulVec _ _
  refine (dotProduct_one_sub_gramProjector_mulVec_le _ h1 _ z).trans_eq ?_
  have e : (fun i => u i * √(1 + t * s i)) - 𝐅[fun i => s i * (1 + t * s i), G] *ᵥ z =
      fun i => √(1 + t * s i) * (𝐐[s, G] *ᵥ u) i := by
    ext i
    rw [hres]
    simp only [Pi.sub_apply, ← mulVec_mulVec, mulVec_diagonal]
    rw [Real.sqrt_mul (hs i).le]
    ring
  have hsq : u ⬝ᵥ (𝐐[s, G] *ᵥ u) = (𝐐[s, G] *ᵥ u) ⬝ᵥ (𝐐[s, G] *ᵥ u) := by
    rw [dotProduct_one_sub_gramProjector_mulVec_self, sub_mulVec, one_mulVec, dotProduct_sub]
  rw [e, hsq]
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (ht i).le]
  ring

/-- A small step at which both difference quotients of a function are close to its derivative. -/
private lemma exists_step_of_hasDerivAt {L : ℝ → ℝ} {b δ c η : ℝ} (hL : HasDerivAt L b 0)
    (hδ : 0 < δ) (hc : 0 ≤ c) (hη : 0 < η) :
    ∃ τ, 0 < τ ∧ τ < δ ∧ τ * c ≤ 1 / 2 ∧ (L τ - L 0) / τ ∈ Set.Ioo (b - η) (b + η) ∧
      (L 0 - L (-τ)) / τ ∈ Set.Ioo (b - η) (b + η) := by
  have h := Metric.tendsto_nhdsWithin_nhds.1 hL.tendsto_slope_zero η hη
  obtain ⟨ρ, hρ, h⟩ := h
  set τ := min (min ρ δ) (1 / (2 * c + 1)) / 2 with hτdef
  have hm : 0 < min (min ρ δ) (1 / (2 * c + 1)) := lt_min (lt_min hρ hδ) (by positivity)
  have hτ : 0 < τ := half_pos hm
  have hlt : τ < min (min ρ δ) (1 / (2 * c + 1)) := half_lt_self hm
  have hτρ : τ < ρ := hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hτc : τ * (2 * c + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (hlt.le.trans (min_le_right _ _))
  have hq (t : ℝ) (ht : t ≠ 0) (htρ : |t| < ρ) :
      t⁻¹ * (L t - L 0) ∈ Set.Ioo (b - η) (b + η) := by
    have h' := h (x := t) ht (by rwa [dist_zero_right, Real.norm_eq_abs])
    rw [zero_add, smul_eq_mul, Real.dist_eq, abs_sub_lt_iff] at h'
    exact ⟨by linarith [h'.2], by linarith [h'.1]⟩
  refine ⟨τ, hτ, hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
    by nlinarith, ?_, ?_⟩
  · simpa only [inv_mul_eq_div] using hq τ hτ.ne' (by rwa [abs_of_pos hτ])
  · have h' := hq (-τ) (neg_ne_zero.2 hτ.ne') (by rwa [abs_neg, abs_of_pos hτ])
    rwa [inv_neg, neg_mul, ← mul_neg, neg_sub, inv_mul_eq_div] at h'

/-- If `V (±τ) ≤ V 0 ± τ B` and `V` is close to `L` at `-τ, 0, τ`, then `B` is close to the
difference quotients of `L`. -/
private lemma abs_sub_lt_of_difference_quotients {Vp V0 Vm Lp L0 Lm B b τ ε : ℝ} (hτ : 0 < τ)
    (hp : Vp ≤ V0 + τ * B) (hm : Vm ≤ V0 - τ * B)
    (h1 : -(ε * τ / 4) < Vp - Lp ∧ Vp - Lp < ε * τ / 4)
    (h2 : -(ε * τ / 4) < V0 - L0 ∧ V0 - L0 < ε * τ / 4)
    (h3 : -(ε * τ / 4) < Vm - Lm ∧ Vm - Lm < ε * τ / 4)
    (hup : (Lp - L0) / τ ∈ Set.Ioo (b - ε / 2) (b + ε / 2))
    (hlow : (L0 - Lm) / τ ∈ Set.Ioo (b - ε / 2) (b + ε / 2)) : |B - b| < ε := by
  have hu := (div_lt_iff₀ hτ).1 hlow.2
  have hl := (lt_div_iff₀ hτ).1 hup.1
  refine abs_sub_lt_iff.2 ⟨?_, ?_⟩
  · have : τ * B < τ * (b + ε) := by linarith [h2.2, h3.1]
    linarith [lt_of_mul_lt_mul_left this hτ.le]
  · have : τ * (b - ε) < τ * B := by linarith [h1.1, h2.2]
    linarith [lt_of_mul_lt_mul_left this hτ.le]

/-- The residual for the perturbed variances and target converges to the limit `ℓ` of its
deterministic equivalent. -/
private lemma tendsto_measure_perturbed_residual {d r : ℕ → ℕ} {ρ h s0 s1 t ℓ : ℝ} (hρ1 : ρ < 1)
    (hr0 : ∀ k, 0 < r k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (s : ∀ k, Fin (d k) → ℝ)
    (hs0 : 0 < s0) (hs : ∀ k i, s k i ∈ Set.Icc s0 s1) (u : ∀ k, Fin (d k) → ℝ)
    (hu : ∀ k, u k ⬝ᵥ u k ≤ h) (κ : ℕ → ℝ) (hκ0 : ∀ k, 0 < κ k)
    (hκ : ∀ k, ∑ i, s k i * (1 + t * s k i) / (s k i * (1 + t * s k i) + κ k) = r k)
    (hts : ∀ k i, 1 + t * s k i ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hℓ : Tendsto (fun k => ∑ i, u k i ^ 2 *
      (1 + t * s k i) * (κ k / (s k i * (1 + t * s k i) + κ k))) atTop (𝓝 ℓ))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun k => γ[d k, r k] {G | η ≤
      |(fun i => u k i * √(1 + t * s k i)) ⬝ᵥ (𝐐[fun i => s k i * (1 + t * s k i), G] *ᵥ
        fun i => u k i * √(1 + t * s k i)) - ℓ|}) atTop (𝓝 0) := by
  have hpos (k i) : 0 ≤ 1 + t * s k i := le_trans (by norm_num) (hts k i).1
  have hst (k i) : s k i * (1 + t * s k i) ∈ Set.Icc (s0 * (1 / 2)) (s1 * 2) :=
    ⟨mul_le_mul (hs k i).1 (hts k i).1 (by norm_num) (hs0.le.trans (hs k i).1),
      mul_le_mul (hs k i).2 (hts k i).2 (hpos k i) (hs0.le.trans ((hs k i).1.trans (hs k i).2))⟩
  have hut (k) : (fun i => u k i * √(1 + t * s k i)) ⬝ᵥ (fun i => u k i * √(1 + t * s k i)) ≤
      2 * h := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu k) zero_le_two)
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hpos k i), mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hts k i).2 (mul_self_nonneg _)
  have hc : Tendsto (fun k => ∑ i, (u k i * √(1 + t * s k i)) ^ 2 *
      (κ k / (s k i * (1 + t * s k i) + κ k))) atTop (𝓝 ℓ) := by
    refine hℓ.congr fun k => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (hpos k i)]
  refine tendsto_measure_le_abs_sub_of_tendsto_integral_sq
    (X := fun k G => (fun i => u k i * √(1 + t * s k i)) ⬝ᵥ
      (𝐐[fun i => s k i * (1 + t * s k i), G] *ᵥ fun i => u k i * √(1 + t * s k i)))
    (fun k => memLp_projector_quadForm _ _) ?_ hc hη
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun k =>
    ha.trans_le (integral_nonneg fun _ => sq_nonneg _), fun a ha => ?_⟩
  exact (eventually_integral_sq_projector_quadForm_lt hρ1 hr0 hd hratio
    (fun k i => s k i * (1 + t * s k i)) (mul_pos hs0 one_half_pos) hst κ hκ0 hκ ha).mono
    fun k hk => hk _ (hut k)

/-- **The excess risk of minimum norm interpolation with anisotropic Gaussian covariates** (Hastie,
Montanari, Rosset and Tibshirani, Theorem 2, bias term, for diagonal Gaussian covariance). Let
`d → ∞` be the number of covariates, `r` the number of samples with `r / d → ρ < 1`, variances in
`[s₀, s₁]` and `‖u‖² ≤ h`. For `|t| < δ` let `κ t` solve
`∑ᵢ sᵢ (1 + t sᵢ) / (sᵢ (1 + t sᵢ) + κ t) = r`, and suppose
`∑ᵢ uᵢ² (1 + t sᵢ) κ t / (sᵢ (1 + t sᵢ) + κ t) → L t`, with `L` differentiable at `0`. Then the
excess risk `∑ᵢ sᵢ ((1 - P) u)ᵢ²` converges in probability to `L' 0`. -/
theorem tendsto_measure_interpolationBias_deviation {d r : ℕ → ℕ} {ρ b h s0 s1 δ : ℝ}
    (hρ1 : ρ < 1) (hr0 : ∀ k, 0 < r k) (hd : Tendsto d atTop atTop)
    (hratio : Tendsto (fun k => (r k : ℝ) / (d k : ℝ)) atTop (𝓝 ρ)) (s : ∀ k, Fin (d k) → ℝ)
    (hs0 : 0 < s0) (hs : ∀ k i, s k i ∈ Set.Icc s0 s1) (u : ∀ k, Fin (d k) → ℝ)
    (hu : ∀ k, u k ⬝ᵥ u k ≤ h) (hδ : 0 < δ) (κ : ℝ → ℕ → ℝ)
    (hκ0 : ∀ t ∈ Set.Ioo (-δ) δ, ∀ k, 0 < κ t k)
    (hκ : ∀ t ∈ Set.Ioo (-δ) δ, ∀ k,
      ∑ i, s k i * (1 + t * s k i) / (s k i * (1 + t * s k i) + κ t k) = r k)
    (L : ℝ → ℝ) (hL : ∀ t ∈ Set.Ioo (-δ) δ, Tendsto (fun k => ∑ i, u k i ^ 2 *
      (1 + t * s k i) * (κ t k / (s k i * (1 + t * s k i) + κ t k))) atTop (𝓝 (L t)))
    (hLd : HasDerivAt L b 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[d k, r k] {G | ε ≤
      |∑ i, s k i * ((𝐐[s k, G] *ᵥ u k) i) ^ 2 - b|}) atTop (𝓝 0) := by
  have hs' (k i) : 0 < s k i := hs0.trans_le (hs k i).1
  have hh : 0 ≤ h := (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).trans (hu 0)
  have hs1 : 0 ≤ s1 := by
    obtain ⟨k, hk⟩ := (hd.eventually_ge_atTop 1).exists
    exact hs0.le.trans ((hs k ⟨0, hk⟩).1.trans (hs k ⟨0, hk⟩).2)
  -- a step `τ` at which both difference quotients of `L` are within `ε / 2` of `b`
  obtain ⟨τ, hτ, hτδ, hτs, hup, hlow⟩ :
      ∃ τ, 0 < τ ∧ τ < δ ∧ τ * s1 ≤ 1 / 2 ∧ (L τ - L 0) / τ ∈ Set.Ioo (b - ε / 2) (b + ε / 2) ∧
        (L 0 - L (-τ)) / τ ∈ Set.Ioo (b - ε / 2) (b + ε / 2) :=
    exists_step_of_hasDerivAt hLd hδ hs1 (half_pos hε)
  have hts (t : ℝ) (ht : |t| ≤ τ) (k i) : 1 + t * s k i ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    have h1 : |t * s k i| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (hs' k i)]
      exact (mul_le_mul ht (hs k i).2 (hs' k i).le hτ.le).trans hτs
    rw [abs_le] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  -- the residuals at `t ∈ {τ, 0, -τ}` concentrate
  have hV (t : ℝ) (ht : |t| ≤ τ) : Tendsto (fun k => γ[d k, r k] {G | ε * τ / 4 ≤
      |(fun i => u k i * √(1 + t * s k i)) ⬝ᵥ (𝐐[fun i => s k i * (1 + t * s k i), G] *ᵥ
        fun i => u k i * √(1 + t * s k i)) - L t|}) atTop (𝓝 0) := by
    have htδ : t ∈ Set.Ioo (-δ) δ := by
      have := abs_le.1 ht
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    exact tendsto_measure_perturbed_residual hρ1 hr0 hd hratio s hs0 hs u hu (κ t)
      (hκ0 t htδ) (hκ t htδ) (hts t ht) (hL t htδ) (by positivity)
  have hτ' : |τ| ≤ τ := (abs_of_pos hτ).le
  have hsum := ((hV τ hτ').add (hV 0 (by rw [abs_zero]; exact hτ.le))).add
    (hV (-τ) (by rwa [abs_neg]))
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_lt_sub_one hρ1 hd hratio] with k hk
  refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))
  filter_upwards [ae_isUnit_det_gram_gaussianMatrix (r k) (d k) (by omega)] with G hG
  intro (hbad : ε ≤ |∑ i, s k i * ((𝐐[s k, G] *ᵥ u k) i) ^ 2 - b|)
  by_contra hgood
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq] at hgood
  obtain ⟨⟨h1, h2⟩, h3⟩ := hgood
  replace h1 := abs_lt.1 (not_le.1 h1)
  replace h2 := abs_lt.1 (not_le.1 h2)
  replace h3 := abs_lt.1 (not_le.1 h3)
  simp only [zero_mul, add_zero, mul_one, Real.sqrt_one] at h2
  have hp (t : ℝ) (ht : |t| ≤ τ) := quadForm_perturbed_le (u := u k) (hs' k)
    (fun i => lt_of_lt_of_le (by norm_num) (hts t ht k i).1) hG
  have hmτ := hp (-τ) (by rwa [abs_neg])
  rw [neg_mul, ← sub_eq_add_neg] at hmτ
  exact hbad.not_gt (abs_sub_lt_of_difference_quotients hτ (hp τ hτ') hmτ h1 h2 h3 hup hlow)

end LinearRegression.DoubleDescent

end
