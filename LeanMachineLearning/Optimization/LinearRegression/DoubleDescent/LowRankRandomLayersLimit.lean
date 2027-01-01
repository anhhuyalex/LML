/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MeasurePreservingTendsto
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProductBias
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.LowRankRandomLayers

/-!
# The limit of the risk for deep random layers: equation (12.25)

Deep linear random features through widths `n₀, …, n_{l+u}` with isotropic Gaussian layers and
`p` samples, in the proportional regime `n_j / p → α_j > 1` with `α_l` the strictly smallest
ratio. The minimum norm risk tends to
`|θ|² (1 - 1/α₀) (1 + ∑_(j = 1)^(l + u) 1/(α_j - 1)) + σ² ∑_(j = 0)^(l + u) 1/(α_j - 1)`.

## Main results

* `LinearRegression.DoubleDescent.exists_ridgeParameter_layers`: the ridge parameter of the
  feature covariance exists and is close to its limit.
* `LinearRegression.DoubleDescent.exists_tendsto_measure_lowRankRisk_sub_limit`: the limit of the
  risk.

## References

* J. A. Zavatone-Veth, *Statistical mechanics of learning in neural networks*, PhD thesis,
  Corollary 12.3.2, equation (12.25), derived there with the replica method.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace LinearRegression.DoubleDescent

local notation "γ[" a ", " b "]" => Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b =>
  gaussianReal 0 1

local notation "Γ[" n ", " L "]" => Measure.pi fun ℓ : Fin L =>
  Measure.pi fun _ : Fin (n (Fin.val ℓ + 1)) => Measure.pi fun _ : Fin (n (Fin.val ℓ)) =>
    gaussianReal 0 1

/-- The law of the layers below and above the level `l`. -/
local notation "ν[" n ", " l ", " u "]" =>
  Measure.prod (Γ[n, l]) (Γ[fun j => n (l + j), u])

/-- The matrix of the deep linear features `M = (W_l ⋯ W₁)ᵀ (W_{l+u} ⋯ W_{l+1})ᵀ`. -/
local notation "𝐌[" n ", " l ", " u ", " y "]" =>
  ((matrixProduct n l (Prod.fst y))ᵀ * (matrixProduct (fun j => n (l + j)) u (Prod.snd y))ᵀ)

local notation "𝐊[" n ", " L ", " X "]" =>
  ((matrixProduct n L X)ᵀ * matrixProduct n L X)

/-- `T = K (K + κ)⁻¹`. -/
local notation "𝐓[" K ", " κ "]" => (K * (K + κ • 1)⁻¹)

/-- The equivalent `p / (p - S) · |κ (K + κ)⁻¹ θ|² + σ² S / (p - S)` of the risk, `S = tr T²`. -/
local notation "𝐄[" σ ", " p ", " K ", " θ ", " κ "]" =>
  ((p : ℝ) / (p - Matrix.trace (𝐓[K, κ] * 𝐓[K, κ])) *
      ((κ • ((K + κ • 1)⁻¹ *ᵥ θ)) ⬝ᵥ (κ • ((K + κ • 1)⁻¹ *ᵥ θ))) +
    σ * (Matrix.trace (𝐓[K, κ] * 𝐓[K, κ]) / (p - Matrix.trace (𝐓[K, κ] * 𝐓[K, κ]))))

/-- Outside a set of layers of vanishing probability, the ridge parameter with `p` degrees of
freedom exists and is within `η` of `α₀ ∏ (1 - 1 / α_j)`. -/
theorem exists_ridgeParameter_layers {n : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {α : ℕ → ℝ} {l u : ℕ}
    (hp : Tendsto p atTop atTop) (hα : ∀ j ≤ l + u, 1 < α j)
    (hmin : ∀ j ≤ l + u, j ≠ l → α l < α j)
    (hratio : ∀ j ≤ l + u, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j))) {η : ℝ}
    (hη : 0 < η) :
    ∃ F : ∀ k, Set ((∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
        (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ)),
      Tendsto (fun k => ν[n k, l, u] (F k)ᶜ) atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ y ∈ F k, (∃ t : ℝ, 0 < t ∧ (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
          (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + t • 1)⁻¹).trace = (p k : ℝ)) ∧
        ∀ t : ℝ, 0 < t → (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
            (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + t • 1)⁻¹).trace = (p k : ℝ) →
          |t - α 0 * ∏ j ∈ Finset.range (l + u + 1), (1 - (α j)⁻¹)| < η := by
  have hl : l ≤ l + u := Nat.le_add_right l u
  have hα0 (j : ℕ) (hj : j ≤ l + u) : 0 < α j := one_pos.trans (hα j hj)
  obtain ⟨s0, s1, hs0, hframe⟩ := exists_tendsto_measure_not_frame_layers (l := l) (u := u) hp hα0
    hmin hratio
  choose g hg hprod _ using fun k => exists_measurePreserving_join_matrixProduct (n k) l u
  have hfar := tendsto_measureReal_ridgeParameter_gaussianProduct (L := l + u) hp hα hratio hη
  set T := α 0 * ∏ j ∈ Finset.range (l + u + 1), (1 - (α j)⁻¹)
  set B : ∀ k, Set (∀ ℓ : Fin (l + u), Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) := fun k =>
    {X | ∃ t : ℝ, 0 < t ∧ ((matrixProduct (n k) (l + u) X)ᵀ * matrixProduct (n k) (l + u) X *
      ((matrixProduct (n k) (l + u) X)ᵀ * matrixProduct (n k) (l + u) X + t • 1)⁻¹).trace =
        (p k : ℝ) ∧ η ≤ |t - T|}
  have hM (k y) : 𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ =
      (matrixProduct (n k) (l + u) (g k y))ᵀ * matrixProduct (n k) (l + u) (g k y) := by
    rw [hprod, ← transpose_mul, transpose_transpose]
  have hB : Tendsto (fun k => ν[n k, l, u] (g k ⁻¹' B k)) atTop (𝓝 0) :=
    MeasurePreserving.tendsto_measure_preimage_zero hg hfar
  set E : ∀ k, Set ((∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
      (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ)) := fun k => {y |
    ∃ (U : Matrix (Fin (n k 0)) (Fin (n k l)) ℝ) (s : Fin (n k l) → ℝ), Uᵀ * U = 1 ∧
      (∀ i, s i ∈ Set.Icc s0 s1) ∧ 𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ = U * diagonal s * Uᵀ}
  have hE : Tendsto (fun k => ν[n k, l, u] (E k)ᶜ) atTop (𝓝 0) := hframe
  refine ⟨fun k => E k ∩ (g k ⁻¹' B k)ᶜ, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hE.add hB) (fun _ => zero_le) fun k => ?_
    rw [Set.compl_inter, compl_compl]
    exact measure_union_le _ _
  filter_upwards [hp.eventually_gt_atTop 0,
    (hratio l hl).eventually_const_lt (hα l hl)] with k hp0 hlt y ⟨⟨U, s, hU, hs, hUs⟩, hyB⟩
  have hpos (i : Fin (n k l)) : 0 < s i := hs0.trans_le (hs i).1
  have hpR : (0 : ℝ) < p k := Nat.cast_pos.2 hp0
  obtain ⟨t, ⟨ht, hsum⟩, -⟩ := existsUnique_sum_div_add_eq (n := (p k : ℝ)) hpos hpR (by
    rw [Fintype.card_fin]
    exact (one_lt_div hpR).1 hlt)
  refine ⟨⟨t, ht, (lowRank_resolvent_statistics hU hpos ht hUs 0).1.trans hsum⟩,
    fun t' ht' htr => lt_of_not_ge fun hge => hyB ⟨t', ht', ?_, hge⟩⟩
  rw [← hM]
  exact htr

/-- The deterministic step of (12.25): if `S / p ≈ D / (1 + D)` and the squared bias `b` is
close to `x a`, then `p / (p - S) b + σ² S / (p - S)` is close to `(1 + D) x a + σ² D`. -/
private lemma exists_tolerance_risk_limit {D : ℝ} (hD : 0 ≤ D) (a σ_sq h : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η > 0, ∀ p S x b : ℝ, 0 < p → 0 ≤ x → x ≤ h → |S / p - D / (1 + D)| < η →
      |b - x * a| < η →
      |p / (p - S) * b + σ_sq * (S / (p - S)) - (x * a * (1 + D) + σ_sq * D)| < ε := by
  have hD1 : 0 < 1 + D := by linarith
  have h1 : 1 - D / (1 + D) = (1 + D)⁻¹ := by field_simp; ring
  have hcont : ContinuousAt (fun s : ℝ => (1 - s)⁻¹) (D / (1 + D)) :=
    (continuousAt_const.sub continuousAt_id).inv₀ (show 1 - D / (1 + D) ≠ 0 by
      rw [h1]
      exact (inv_pos.2 hD1).ne')
  set C := max h 0 * |a| + |σ_sq| + 1 with hC
  have hC0 : 0 < C := by positivity
  set τ := min 1 (ε / (2 * C)) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  obtain ⟨δ, hδ, hq⟩ := Metric.continuousAt_iff.1 hcont τ hτ0
  refine ⟨min δ (ε / (2 * (2 + D))), lt_min hδ (by positivity),
    fun p S x b hp hx hxh hS hb => ?_⟩
  have hq' := hq (by rw [Real.dist_eq]; exact hS.trans_le (min_le_left _ _))
  rw [Real.dist_eq, h1, inv_inv] at hq'
  set q := (1 - S / p)⁻¹ with hqdef
  have hqτ : |q - (1 + D)| < 1 := hq'.trans_le (min_le_left _ _)
  have hq0 : 0 < q := by linarith [(abs_lt.1 hqτ).1]
  have hqD : q ≤ 2 + D := by linarith [(abs_lt.1 hqτ).2]
  have hpS : p - S ≠ 0 := by
    intro h0
    refine hq0.ne' ?_
    rw [hqdef, sub_eq_zero.1 h0 |>.symm, div_self hp.ne', sub_self, _root_.inv_zero]
  have e1 : p / (p - S) = q := by
    rw [hqdef]
    field_simp
  have e2 : S / (p - S) = q - 1 := by
    rw [← e1]
    field_simp
    ring
  rw [e1, e2, show q * b + σ_sq * (q - 1) - (x * a * (1 + D) + σ_sq * D) =
    (x * a + σ_sq) * (q - (1 + D)) + q * (b - x * a) by ring]
  have hcoef : |x * a + σ_sq| ≤ C := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hx, hC]
    have := mul_le_mul_of_nonneg_right (hxh.trans (le_max_left h 0)) (abs_nonneg a)
    linarith
  have t1 : |(x * a + σ_sq) * (q - (1 + D))| ≤ ε / 2 := by
    rw [abs_mul]
    refine (mul_le_mul hcoef (hq'.le.trans (min_le_right _ _)) (abs_nonneg _) hC0.le).trans_eq ?_
    field_simp
  have t2 : |q * (b - x * a)| < ε / 2 := by
    rw [abs_mul, abs_of_pos hq0]
    refine (mul_le_mul_of_nonneg_right hqD (abs_nonneg _)).trans_lt ?_
    have h2D : 0 < 2 + D := by linarith
    refine (mul_lt_mul_of_pos_left (hb.trans_le (min_le_right _ _)) h2D).trans_eq ?_
    field_simp
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- The limit `(1 - 1/α₀) (1 + ∑_(j ≥ 1) 1/(α_j - 1))` of equation (12.25) written with
`D = ∑_(j ≥ 0) 1/(α_j - 1)`. -/
private lemma bias_limit_eq {α : ℕ → ℝ} {L : ℕ} (hα : 1 < α 0) {D : ℝ}
    (hD : D = ∑ j ∈ Finset.range (L + 1), (α j - 1)⁻¹) (hD0 : 1 + D ≠ 0) :
    (1 - (2 + D) / (α 0 * (1 + D))) * (1 + D) =
      (1 - (α 0)⁻¹) * (1 + ∑ j ∈ Finset.range L, (α (j + 1) - 1)⁻¹) := by
  have h0 : α 0 ≠ 0 := (one_pos.trans hα).ne'
  have h1 : α 0 - 1 ≠ 0 := (sub_pos.2 hα).ne'
  have e : ∑ j ∈ Finset.range L, (α (j + 1) - 1)⁻¹ = D - (α 0 - 1)⁻¹ := by
    rw [hD, Finset.sum_range_succ', add_sub_cancel_right]
  rw [e]
  field_simp
  ring

/-- Outside a vanishing set of layers the ridge parameter exists, and at it `S / p` and the
squared bias are within `η` of their limits. -/
private lemma exists_ridgeLimits_layers {n : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {α : ℕ → ℝ} {l u : ℕ} {h : ℝ}
    (hp : Tendsto p atTop atTop) (hα : ∀ j ≤ l + u, 1 < α j)
    (hmin : ∀ j ≤ l + u, j ≠ l → α l < α j)
    (hratio : ∀ j ≤ l + u, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j)))
    (θ : ∀ k, Fin (n k 0) → ℝ) (hθ : ∀ k, θ k ⬝ᵥ θ k ≤ h) {D a η : ℝ}
    (hD : D = ∑ j ∈ Finset.range (l + u + 1), (α j - 1)⁻¹)
    (ha : a = 1 - (2 + D) / (α 0 * (1 + D))) (hη : 0 < η) :
    ∃ F : ∀ k, Set ((∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
        (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ)),
      Tendsto (fun k => ν[n k, l, u] (F k)ᶜ) atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ y ∈ F k, (∃ t : ℝ, 0 < t ∧ (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
          (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + t • 1)⁻¹).trace = (p k : ℝ)) ∧
        ∀ t : ℝ, 0 < t → (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
            (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + t • 1)⁻¹).trace = (p k : ℝ) →
          |(𝐓[𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ, t] *
              𝐓[𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ, t]).trace / p k - D / (1 + D)| < η ∧
          |(t • ((𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + t • 1)⁻¹ *ᵥ θ k)) ⬝ᵥ
              (t • ((𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + t • 1)⁻¹ *ᵥ θ k)) -
            θ k ⬝ᵥ θ k * a| < η := by
  obtain ⟨F, hF, hFκ⟩ := exists_ridgeParameter_layers (l := l) (u := u) hp hα hmin hratio one_pos
  choose g hg hprod _ using fun k => exists_measurePreserving_join_matrixProduct (n k) l u
  have hM (k y) : 𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ =
      (matrixProduct (n k) (l + u) (g k y))ᵀ * matrixProduct (n k) (l + u) (g k y) := by
    rw [hprod, ← transpose_mul, transpose_transpose]
  set BS : ∀ k, Set (∀ ℓ : Fin (l + u), Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) := fun k =>
    {X | ∃ t : ℝ, 0 < t ∧
      (𝐊[n k, l + u, X] * (𝐊[n k, l + u, X] + t • 1)⁻¹).trace = (p k : ℝ) ∧
      η ≤ |((𝐊[n k, l + u, X] * (𝐊[n k, l + u, X] + t • 1)⁻¹) ^ 2).trace / p k -
        D / (1 + D)|}
  set BQ : ∀ k, Set (∀ ℓ : Fin (l + u), Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) := fun k =>
    {X | ∃ t : ℝ, 0 < t ∧
      (𝐊[n k, l + u, X] * (𝐊[n k, l + u, X] + t • 1)⁻¹).trace = (p k : ℝ) ∧
      η ≤ |((t • (𝐊[n k, l + u, X] + t • 1)⁻¹) *ᵥ θ k) ⬝ᵥ
          ((t • (𝐊[n k, l + u, X] + t • 1)⁻¹) *ᵥ θ k) - θ k ⬝ᵥ θ k * a|}
  have hS : Tendsto (fun k => ν[n k, l, u] (g k ⁻¹' BS k)) atTop (𝓝 0) := by
    refine MeasurePreserving.tendsto_measure_preimage_zero hg ?_
    simp only [BS, hD]
    exact tendsto_measureReal_secondTrace_gaussianProduct (L := l + u) hp hα hratio hη
  have hQ : Tendsto (fun k => ν[n k, l, u] (g k ⁻¹' BQ k)) atTop (𝓝 0) := by
    refine MeasurePreserving.tendsto_measure_preimage_zero hg ?_
    simp only [BQ, ha, hD]
    exact tendsto_measureReal_ridgeBias_gaussianProduct (L := l + u) hp hα hratio θ hθ hη
  refine ⟨fun k => F k ∩ (g k ⁻¹' BS k)ᶜ ∩ (g k ⁻¹' BQ k)ᶜ, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hF.add hS).add hQ) (fun _ => zero_le) fun k => ?_
    simp only [Set.compl_inter, compl_compl]
    exact (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
  filter_upwards [hFκ] with k hk y ⟨⟨hyF, hyS⟩, hyQ⟩
  refine ⟨(hk y hyF).1, fun t ht htr => ⟨?_, ?_⟩⟩
  · have h1 := lt_of_not_ge fun hge => hyS ⟨t, ht, hM k y ▸ htr, hge⟩
    rwa [← hM, sq] at h1
  · have h1 := lt_of_not_ge fun hge => hyQ ⟨t, ht, hM k y ▸ htr, hge⟩
    rwa [← hM, smul_mulVec] at h1

/-- **Equation (12.25) for deep Gaussian layers** (Zavatone-Veth, Corollary 12.3.2, unstructured
weights, all depths). In the proportional regime `n_j / p → α_j > 1` with `α_l` the strictly
smallest ratio, outside a set of layers of probability tending to zero the minimum norm risk is
within `ε` of `|θ|² (1 - 1/α₀) (1 + ∑_(j ≥ 1) 1/(α_j - 1)) + σ² ∑_(j ≥ 0) 1/(α_j - 1)` with
data probability tending to one, uniformly over that set. -/
theorem exists_tendsto_measure_lowRankRisk_sub_limit {n : ℕ → ℕ → ℕ} {p : ℕ → ℕ} {α : ℕ → ℝ}
    {l u : ℕ} {h : ℝ} (σ_sq : ℝ) (hp : Tendsto p atTop atTop) (hα : ∀ j ≤ l + u, 1 < α j)
    (hmin : ∀ j ≤ l + u, j ≠ l → α l < α j)
    (hratio : ∀ j ≤ l + u, Tendsto (fun k => (n k j : ℝ) / p k) atTop (𝓝 (α j)))
    (θ : ∀ k, Fin (n k 0) → ℝ) (hθ : ∀ k, θ k ⬝ᵥ θ k ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ∀ k, Set ((∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
        (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ)),
      Tendsto (fun k => ν[n k, l, u] (G k)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun k => ⨆ y ∈ G k, γ[p k, n k 0] {Z | ε ≤
        |conditionalRisk σ_sq (θ k) (Matrix.of Z) 𝐌[n k, l, u, y] -
          (θ k ⬝ᵥ θ k * ((1 - (α 0)⁻¹) *
              (1 + ∑ j ∈ Finset.range (l + u), (α (j + 1) - 1)⁻¹)) +
            σ_sq * ∑ j ∈ Finset.range (l + u + 1), (α j - 1)⁻¹)|}) atTop (𝓝 0) := by
  set D := ∑ j ∈ Finset.range (l + u + 1), (α j - 1)⁻¹ with hD
  have hα0 (j : ℕ) (hj : j ≤ l + u) : 0 < α j := one_pos.trans (hα j hj)
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j hj =>
    inv_nonneg.2 (sub_pos.2 (hα j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))).le
  set a := 1 - (2 + D) / (α 0 * (1 + D)) with ha
  obtain ⟨η, hη, htol⟩ := exists_tolerance_risk_limit hD0 a σ_sq h (half_pos hε)
  set κ : ∀ k, (∀ ℓ : Fin l, Fin (n k (ℓ + 1)) → Fin (n k ℓ) → ℝ) ×
      (∀ ℓ : Fin u, Fin (n k (l + (ℓ + 1))) → Fin (n k (l + ℓ)) → ℝ) → ℝ := fun k y =>
    Classical.epsilon fun t => 0 < t ∧ (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
      (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + t • 1)⁻¹).trace = (p k : ℝ) with hκdef
  have hκ k y (hex : ∃ t : ℝ, 0 < t ∧ (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
        (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + t • 1)⁻¹).trace = (p k : ℝ)) :
      0 < κ k y ∧ (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ *
        (𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ + κ k y • 1)⁻¹).trace = (p k : ℝ) :=
    Classical.epsilon_spec hex
  obtain ⟨G, hG, hsup⟩ := exists_tendsto_measure_lowRankRisk_layers (l := l) (u := u) σ_sq hp hα0
    (hα l (Nat.le_add_right l u)) hmin hratio θ hθ κ hκ
  obtain ⟨F, hF, hFκ⟩ := exists_ridgeLimits_layers (l := l) (u := u) hp hα hmin hratio θ hθ hD ha
    hη
  refine ⟨fun k => G k ∩ F k, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hG.add hF) (fun _ => zero_le) fun k => ?_
    rw [Set.compl_inter]
    exact measure_union_le _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hsup _ (half_pos hε)) (.of_forall fun _ => zero_le) ?_
  filter_upwards [hFκ, hp.eventually_gt_atTop 0] with k hk hp0
  refine iSup₂_le fun y hy => le_iSup₂_of_le y hy.1 (measure_mono fun Z hZ => ?_)
  obtain ⟨hex, hlim⟩ := hk y hy.2
  obtain ⟨hκ0, htr⟩ := hκ k y hex
  obtain ⟨hSk, hQk⟩ := hlim _ hκ0 htr
  have hclose := htol _ _ (θ k ⬝ᵥ θ k) _ (Nat.cast_pos.2 hp0)
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (θ k i)) (hθ k) hSk hQk
  have e : θ k ⬝ᵥ θ k * a * (1 + D) = θ k ⬝ᵥ θ k *
      ((1 - (α 0)⁻¹) * (1 + ∑ j ∈ Finset.range (l + u), (α (j + 1) - 1)⁻¹)) := by
    rw [mul_assoc, ha, bias_limit_eq (hα 0 (Nat.zero_le _)) hD (by linarith : (0 : ℝ) < 1 + D).ne']
  rw [e] at hclose
  rw [Set.mem_ofPred_eq] at hZ ⊢
  refine le_of_not_gt fun hsmall => hZ.not_gt ?_
  refine (abs_sub_le _ (𝐄[σ_sq, p k, 𝐌[n k, l, u, y] * (𝐌[n k, l, u, y])ᵀ, θ k, κ k y])
    _).trans_lt ?_
  linarith

end LinearRegression.DoubleDescent
