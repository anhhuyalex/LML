/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Adaptive interpolation paths

In the adaptive interpolation method a free energy `φ (t, Q, r)` is followed along a path whose
slopes `Q'` and `r'` may depend on the current point. Along the path the derivative is a function of
the slopes plus a product `(S - r') * (R - Q')`. If one factor vanishes, the difference of the two
end values is known. This file has the part of the method that does not depend on a model.

The path is a polygon with steps of length `1 / n`. The rule for the slopes can be any function; it
need not be continuous, and no differential equation is solved. The value `φ θ` may be a minimum
`Φ θ (m θ)` over a further parameter, and the derivative of the minimum is not needed: the
hypothesis is `Φ θ θ ≤ Φ θ θ'`, where the second argument names the minimizer.

## Main results

* `exists_forall_abs_diag_sub_sub_le`: an expansion of `θ ↦ Φ θ θ` to first order, uniform in the
  point and in the direction.
* `exists_forall_abs_diag_polygon_sub_sum_le`: the sum rule along polygons.
* `exists_abs_sub_sum_le_of_product_error`: if the derivative is
  `c * r' * (ρ - q') + c * (S - r') * (R - q')` up to `η`, then the difference of the end values is
  the mean of `c * r' * (ρ - q')` up to `η + ε`, for every rule `q' = ψ r'`.
* `exists_abs_sub_le_of_sum_rule`, `exists_abs_sub_le_of_product_error_right`: for every constant
  slope `q` there is an `r`, and for every constant slope `r` there is a `q`, such that the
  difference of the end values is `c * r * (ρ - q)`.
* `exists_forall_add_sub_le_of_sum_rule`: with a rule `ψ` that almost maximizes a concave function
  of `q`, the value at the origin is at least a maximum over `q`, for some `r`.
* `exists_abs_min_sub_le_of_product_error`: the sum rules for a minimum over a further parameter,
  from the derivatives in the directions of the path.
* `abs_sub_saddle_le`: the two rules with constant slopes determine the value at a saddle point.
-/

@[expose] public section

open Set

section Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Uniform expansion of a minimum to first order.** Let `K` be compact and convex, and `V` a
compact set of directions. For `θ' ∈ K` let `θ ↦ Φ θ θ'` be continuous on `K`, with the directional
derivative `g θ v θ'` inside every segment in `K` of direction `v ∈ V`, where `g` is continuous. If
`Φ θ θ ≤ Φ θ θ'`, then `Φ (θ + h v) (θ + h v) - Φ θ θ = h * g θ v θ + o(h)`, uniformly in `θ` and
`v`. -/
theorem exists_forall_abs_diag_sub_sub_le {K V : Set E} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hV : IsCompact V) {Φ : E → E → ℝ} {g : E → E → E → ℝ}
    (hmin : ∀ θ ∈ K, ∀ θ' ∈ K, Φ θ θ ≤ Φ θ θ')
    (hg : ContinuousOn (fun p : E × E × E => g p.1 p.2.1 p.2.2) (K ×ˢ V ×ˢ K))
    (hc : ∀ θ' ∈ K, ContinuousOn (fun θ => Φ θ θ') K)
    (hd : ∀ θ ∈ K, ∀ v ∈ V, ∀ θ' ∈ K, ∀ h > 0, θ + h • v ∈ K → ∀ r ∈ Ioo 0 h,
      HasDerivAt (fun q : ℝ => Φ (θ + q • v) θ') (g (θ + r • v) v θ') r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ θ ∈ K, ∀ v ∈ V, ∀ h ∈ Ioc 0 δ, θ + h • v ∈ K →
      |Φ (θ + h • v) (θ + h • v) - Φ θ θ - h * g θ v θ| ≤ ε * h := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    ((hK.prod (hV.prod hK)).uniformContinuousOn_of_continuous hg) ε hε
  obtain ⟨C, hC⟩ := hV.isBounded.exists_norm_le
  have hC1 : 0 < |C| + 1 := by positivity
  refine ⟨δ / 2 / (|C| + 1), by positivity, fun θ hθ v hv h hh hθh => ?_⟩
  have hseg (r : ℝ) (hr : r ∈ Icc 0 h) : θ + r • v ∈ K := by
    have h1 := hKc.add_smul_mem hθ hθh (t := r / h)
      ⟨div_nonneg hr.1 hh.1.le, (div_le_one hh.1).2 hr.2⟩
    rwa [smul_smul, div_mul_cancel₀ _ hh.1.ne'] at h1
  have hdist (r : ℝ) (hr : r ∈ Icc 0 h) : dist (θ + r • v) θ < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.1]
    have h1 : ‖v‖ ≤ |C| + 1 := (hC v hv).trans ((le_abs_self C).trans (by linarith))
    have h2 := (le_div_iff₀ hC1).1 (hr.2.trans hh.2)
    linarith [mul_le_mul_of_nonneg_left h1 hr.1]
  -- the mean value theorem, with the minimizer of the point `θ + s v`
  have key (s : ℝ) (hs : s ∈ Icc 0 h) :
      |Φ (θ + h • v) (θ + s • v) - Φ θ (θ + s • v) - h * g θ v θ| ≤ ε * h := by
    have hcont : ContinuousOn (fun q : ℝ => Φ (θ + q • v) (θ + s • v)) (Icc 0 h) :=
      (hc _ (hseg s hs)).comp (by fun_prop) hseg
    obtain ⟨r, hr, hr'⟩ := exists_hasDerivAt_eq_slope _ _ hh.1 hcont
      fun r hr => hd θ hθ v hv _ (hseg s hs) h hh.1 hθh r hr
    have hrI := Ioo_subset_Icc_self hr
    have h1 := hu (θ + r • v, v, θ + s • v) ⟨hseg r hrI, hv, hseg s hs⟩ (θ, v, θ) ⟨hθ, hv, hθ⟩ (by
      simpa only [Prod.dist_eq, dist_self, sup_lt_iff] using ⟨hdist r hrI, hδ, hdist s hs⟩)
    rw [Real.dist_eq] at h1
    rw [sub_zero, zero_smul, add_zero, eq_div_iff hh.1.ne'] at hr'
    rw [← hr', mul_comm h, ← sub_mul, abs_mul, abs_of_pos hh.1]
    exact mul_le_mul_of_nonneg_right h1.le hh.1.le
  have h0 := abs_le.1 (key 0 ⟨le_rfl, hh.1.le⟩)
  have h1 := abs_le.1 (key h ⟨hh.1.le, le_rfl⟩)
  rw [zero_smul, add_zero] at h0
  exact abs_le.2 ⟨by linarith [hmin θ hθ _ hθh], by linarith [hmin _ hθh θ hθ]⟩

/-- **Sum rule along polygons.** Under the hypotheses of `exists_forall_abs_diag_sub_sub_le`, the
difference of the values of `θ ↦ Φ θ θ` at the ends of a polygon in `K` with `n` steps
`n⁻¹ • v i`, `v i ∈ V`, is the mean of the directional derivatives at the vertices, up to an error
that vanishes for `n → ∞` uniformly in the polygon. -/
theorem exists_forall_abs_diag_polygon_sub_sum_le {K V : Set E} (hK : IsCompact K)
    (hKc : Convex ℝ K) (hV : IsCompact V) {Φ : E → E → ℝ} {g : E → E → E → ℝ}
    (hmin : ∀ θ ∈ K, ∀ θ' ∈ K, Φ θ θ ≤ Φ θ θ')
    (hg : ContinuousOn (fun p : E × E × E => g p.1 p.2.1 p.2.2) (K ×ˢ V ×ˢ K))
    (hc : ∀ θ' ∈ K, ContinuousOn (fun θ => Φ θ θ') K)
    (hd : ∀ θ ∈ K, ∀ v ∈ V, ∀ θ' ∈ K, ∀ h > 0, θ + h • v ∈ K → ∀ r ∈ Ioo 0 h,
      HasDerivAt (fun q : ℝ => Φ (θ + q • v) θ') (g (θ + r • v) v θ') r) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ θ v : ℕ → E, (∀ i ≤ n, θ i ∈ K) → (∀ i < n, v i ∈ V) →
      (∀ i < n, θ (i + 1) = θ i + (n : ℝ)⁻¹ • v i) →
      |Φ (θ n) (θ n) - Φ (θ 0) (θ 0) - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (θ i) (v i) (θ i)| ≤
        ε := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_abs_diag_sub_sub_le hK hKc hV hmin hg hc hd hε
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt δ⁻¹
  have hpos : (0 : ℝ) < n₀ := (inv_pos.2 hδ).trans hn₀
  refine ⟨n₀, Nat.cast_pos.1 hpos, fun n hn θ v hθ hv hstep => ?_⟩
  have hn' : (n₀ : ℝ) ≤ n := Nat.cast_le.2 hn
  have hnp := hpos.trans_le hn'
  rw [← Finset.sum_range_sub (fun i => Φ (θ i) (θ i)), Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ε * (n : ℝ)⁻¹)
    fun i hi => ?_).trans_eq ?_)
  · have hi := Finset.mem_range.1 hi
    have h1 := h (θ i) (hθ i hi.le) (v i) (hv i hi) (n : ℝ)⁻¹
      ⟨inv_pos.2 hnp, inv_le_of_inv_le₀ hδ (hn₀.le.trans hn')⟩ (hstep i hi ▸ hθ _ hi)
    rwa [← hstep i hi] at h1
  · rw [Finset.card_range, nsmul_eq_mul, mul_left_comm, mul_inv_cancel₀ hnp.ne', mul_one]

end Polygon

section ProductError

/-- The points `(t, a, b)` that paths with slopes in `[0, X] × [0, R]` can reach at the times
`t ∈ [0, 1]`, if they start in the square `[s, 2 s] ^ 2` at time `0`. -/
def adaptiveRegion (s X R : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {θ | θ.1 ∈ Icc 0 1 ∧ θ.2.1 ∈ Icc s (2 * s + θ.1 * X) ∧ θ.2.2 ∈ Icc s (2 * s + θ.1 * R)}

theorem mem_adaptiveRegion {s X R : ℝ} {θ : ℝ × ℝ × ℝ} : θ ∈ adaptiveRegion s X R ↔
    θ.1 ∈ Icc 0 1 ∧ θ.2.1 ∈ Icc s (2 * s + θ.1 * X) ∧ θ.2.2 ∈ Icc s (2 * s + θ.1 * R) :=
  .rfl

/-- The region for the start at the origin. -/
theorem mem_adaptiveRegion_zero {X R : ℝ} {θ : ℝ × ℝ × ℝ} : θ ∈ adaptiveRegion 0 X R ↔
    θ.1 ∈ Icc 0 1 ∧ θ.2.1 ∈ Icc 0 (θ.1 * X) ∧ θ.2.2 ∈ Icc 0 (θ.1 * R) := by
  simp only [mem_adaptiveRegion, mul_zero, zero_add]

theorem convex_adaptiveRegion (s X R : ℝ) : Convex ℝ (adaptiveRegion s X R) := by
  rintro ⟨t, a, b⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ ⟨t', a', b'⟩ ⟨⟨k1, k2⟩, ⟨k3, k4⟩, k5, k6⟩
    x y hx hy hxy
  dsimp only at h1 h2 h3 h4 h5 h6 k1 k2 k3 k4 k5 k6
  obtain rfl : y = 1 - x := by linarith
  simp only [mem_adaptiveRegion, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mem_Icc]
  refine ⟨⟨by positivity, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h2 hx, mul_le_mul_of_nonneg_left k2 hy]
  · linarith [mul_le_mul_of_nonneg_left h3 hx, mul_le_mul_of_nonneg_left k3 hy]
  · linarith [mul_le_mul_of_nonneg_left h4 hx, mul_le_mul_of_nonneg_left k4 hy]
  · linarith [mul_le_mul_of_nonneg_left h5 hx, mul_le_mul_of_nonneg_left k5 hy]
  · linarith [mul_le_mul_of_nonneg_left h6 hx, mul_le_mul_of_nonneg_left k6 hy]

theorem adaptiveRegion_subset_prod {s X R : ℝ} (hX : 0 ≤ X) (hR : 0 ≤ R) :
    adaptiveRegion s X R ⊆ Icc 0 1 ×ˢ Icc s (2 * s + X) ×ˢ Icc s (2 * s + R) :=
  fun _ h => ⟨h.1, ⟨h.2.1.1, h.2.1.2.trans (by linarith [mul_le_of_le_one_left hX h.1.2])⟩,
    h.2.2.1, h.2.2.2.trans (by linarith [mul_le_of_le_one_left hR h.1.2])⟩

theorem isCompact_adaptiveRegion {s X R : ℝ} (hX : 0 ≤ X) (hR : 0 ≤ R) :
    IsCompact (adaptiveRegion s X R) := by
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset ?_
    (adaptiveRegion_subset_prod hX hR)
  simp only [adaptiveRegion, mem_Icc]
  exact ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop)
    (by fun_prop))).inter (((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))).inter
        ((isClosed_le (by fun_prop) (by fun_prop)).inter
          (isClosed_le (by fun_prop) (by fun_prop))))

variable {q₁ r₁ : ℝ}

/-- For every rule with slopes in `[0, q₁] × [0, r₁]` the polygon with step `n⁻¹` from the origin
stays in the region up to time one, where its last two coordinates are the means of the slopes. -/
theorem exists_polygon_mem_adaptiveRegion {n : ℕ} (hn : 0 < n) (v : ℝ × ℝ × ℝ → ℝ × ℝ)
    (hv : ∀ θ ∈ adaptiveRegion 0 q₁ r₁, (v θ).1 ∈ Icc 0 q₁ ∧ (v θ).2 ∈ Icc 0 r₁) :
    ∃ θ : ℕ → ℝ × ℝ × ℝ, θ 0 = 0 ∧ (∀ i, θ (i + 1) = θ i + (n : ℝ)⁻¹ • (1, v (θ i))) ∧
      (∀ i ≤ n, θ i ∈ adaptiveRegion 0 q₁ r₁) ∧
      θ n = (1, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (v (θ i)).1,
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (v (θ i)).2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let θ : ℕ → ℝ × ℝ × ℝ := fun i => Nat.rec 0 (fun _ θ => θ + (n : ℝ)⁻¹ • (1, v θ)) i
  have hstep (i : ℕ) : θ (i + 1) = θ i + (n : ℝ)⁻¹ • (1, v (θ i)) := rfl
  have hsum (m : ℕ) : θ m = ((n : ℝ)⁻¹ * m, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (v (θ i)).1,
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range m, (v (θ i)).2) := by
    induction m with
    | zero => simp [θ]; rfl
    | succ m ih =>
      rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Nat.cast_succ, congrArg Prod.fst ih]
        ring
      · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add]
        rw [congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) ih]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_add]
        rw [congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) ih]
  refine ⟨θ, rfl, hstep, fun i hi => ?_, by rw [hsum n, inv_mul_cancel₀ hn'.ne']⟩
  induction i with
  | zero => simp [θ, mem_adaptiveRegion_zero]
  | succ i ih =>
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := mem_adaptiveRegion_zero.1 (ih (Nat.le_of_succ_le hi))
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hv _ (ih (Nat.le_of_succ_le hi))
    have hi0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := (inv_pos.2 hn').le
    have ht : (θ (i + 1)).1 ≤ 1 := by
      rw [hsum (i + 1)]
      exact (inv_mul_le_one₀ hn').2 (Nat.cast_le.2 hi)
    rw [hstep] at ht ⊢
    simp only [mem_adaptiveRegion_zero, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, mem_Icc, mul_one, add_mul] at ht ⊢
    exact ⟨⟨by positivity, ht⟩,
      ⟨by positivity, add_le_add h4 (mul_le_mul_of_nonneg_left k2 hi0)⟩,
      by positivity, add_le_add h6 (mul_le_mul_of_nonneg_left k4 hi0)⟩

variable {φ : ℝ × ℝ × ℝ → ℝ} {d : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ} {R S : ℝ × ℝ × ℝ → ℝ} {c ρ η : ℝ}

/-- The sum rule for the polygon of a rule for which the product error vanishes. -/
private theorem exists_abs_sub_sum_le_of_rule
    (hsum : ∀ ε > 0, ∃ n : ℕ, 0 < n ∧ ∀ θ v : ℕ → ℝ × ℝ × ℝ,
      (∀ i ≤ n, θ i ∈ adaptiveRegion 0 q₁ r₁) → (∀ i < n, v i ∈ {1} ×ˢ Icc 0 q₁ ×ˢ Icc 0 r₁) →
      (∀ i < n, θ (i + 1) = θ i + (n : ℝ)⁻¹ • v i) →
      |φ (θ n) - φ (θ 0) - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, d (θ i) (v i)| ≤ ε)
    (herr : ∀ θ ∈ adaptiveRegion 0 q₁ r₁, ∀ q ∈ Icc 0 q₁, ∀ r ∈ Icc 0 r₁,
      |d θ (1, q, r) - (c * r * (ρ - q) + c * (S θ - r) * (R θ - q))| ≤ η)
    (v : ℝ × ℝ × ℝ → ℝ × ℝ)
    (hv : ∀ θ ∈ adaptiveRegion 0 q₁ r₁, (v θ).1 ∈ Icc 0 q₁ ∧ (v θ).2 ∈ Icc 0 r₁)
    (hv0 : ∀ θ, (S θ - (v θ).2) * (R θ - (v θ).1) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ w : ℕ → ℝ × ℝ, (∀ i < n, ∃ θ ∈ adaptiveRegion 0 q₁ r₁, w i = v θ) ∧
      |φ (1, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (w i).1, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (w i).2)
        - φ 0 - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c * (w i).2 * (ρ - (w i).1)| ≤ η + ε := by
  obtain ⟨n, hn, h⟩ := hsum ε hε
  obtain ⟨θ, h0, hstep, hmem, hend⟩ := exists_polygon_mem_adaptiveRegion hn v hv
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨n, hn, fun i => v (θ i), fun i hi => ⟨θ i, hmem i hi.le, rfl⟩, ?_⟩
  have h1 := h θ (fun i => (1, v (θ i))) hmem
    (fun i hi => ⟨rfl, hv _ (hmem i hi.le)⟩) fun i _ => hstep i
  rw [hend, h0] at h1
  have h2 : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, d (θ i) (1, v (θ i)) -
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c * (v (θ i)).2 * (ρ - (v (θ i)).1)| ≤ η := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hn'),
      inv_mul_le_iff₀ hn', ← nsmul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ η
      fun i hi => ?_).trans_eq (by rw [Finset.card_range]))
    have hi := hmem i (Finset.mem_range.1 hi).le
    have h3 := herr _ hi _ (hv _ hi).1 _ (hv _ hi).2
    rwa [mul_assoc c (S _ - _), hv0, mul_zero, add_zero] at h3
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  exact abs_le.2 ⟨by linarith [h3.1, h4.1], by linarith [h3.2, h4.2]⟩

/-- A mean of numbers in `[0, b]` is in `[0, b]`. -/
private theorem inv_mul_sum_mem_Icc {n : ℕ} (hn : 0 < n) {x : ℕ → ℝ} {b : ℝ}
    (hx : ∀ i < n, x i ∈ Icc 0 b) : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i ∈ Icc 0 b := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine ⟨mul_nonneg (inv_pos.2 hn').le (Finset.sum_nonneg fun i hi =>
    (hx i (Finset.mem_range.1 hi)).1), (inv_mul_le_iff₀ hn').2 ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ b fun i hi => (hx i (Finset.mem_range.1 hi)).2).trans_eq ?_
  rw [Finset.card_range, nsmul_eq_mul]

/-- **Sum rule with a slope `q` that depends on the slope `r`.** Let `d θ (1, q', r')` be the
directional derivative of the free energy `φ`, so that `hsum` holds for the polygons in the region,
for instance by `exists_forall_abs_diag_polygon_sub_sum_le`. Suppose that it equals
`c * r' * (ρ - q') + c * (S - r') * (R - q')` up to `η`, where `S θ ∈ [0, r₁]`. Let `ψ` be any
function from `[0, r₁]` to `[0, q₁]`. Then there are finitely many slopes `r i ∈ [0, r₁]` such that
`φ (1, mean of ψ (r i), mean of r i) - φ 0` is the mean of `c * r i * (ρ - ψ (r i))`, up to `η + ε`.
The path has the slopes `q' = ψ S` and `r' = S`. -/
theorem exists_abs_sub_sum_le_of_product_error
    (hsum : ∀ ε > 0, ∃ n : ℕ, 0 < n ∧ ∀ θ v : ℕ → ℝ × ℝ × ℝ,
      (∀ i ≤ n, θ i ∈ adaptiveRegion 0 q₁ r₁) → (∀ i < n, v i ∈ {1} ×ˢ Icc 0 q₁ ×ˢ Icc 0 r₁) →
      (∀ i < n, θ (i + 1) = θ i + (n : ℝ)⁻¹ • v i) →
      |φ (θ n) - φ (θ 0) - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, d (θ i) (v i)| ≤ ε)
    (herr : ∀ θ ∈ adaptiveRegion 0 q₁ r₁, ∀ q ∈ Icc 0 q₁, ∀ r ∈ Icc 0 r₁,
      |d θ (1, q, r) - (c * r * (ρ - q) + c * (S θ - r) * (R θ - q))| ≤ η)
    (hS : ∀ θ ∈ adaptiveRegion 0 q₁ r₁, S θ ∈ Icc 0 r₁) {ψ : ℝ → ℝ}
    (hψ : ∀ r ∈ Icc 0 r₁, ψ r ∈ Icc 0 q₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ r : ℕ → ℝ, (∀ i < n, r i ∈ Icc 0 r₁) ∧
      |φ (1, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (r i), (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, r i) -
        φ 0 - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c * r i * (ρ - ψ (r i))| ≤ η + ε := by
  obtain ⟨n, hn, w, hw, h⟩ := exists_abs_sub_sum_le_of_rule hsum herr
    (fun θ => (ψ (S θ), S θ)) (fun θ hθ => ⟨hψ _ (hS θ hθ), hS θ hθ⟩) (fun θ => by simp) hε
  have hw1 (i) (hi : i < n) : (w i).1 = ψ (w i).2 ∧ (w i).2 ∈ Icc 0 r₁ := by
    obtain ⟨θ, hθ, h⟩ := hw i hi
    rw [h]
    exact ⟨rfl, hS θ hθ⟩
  refine ⟨n, hn, fun i => (w i).2, fun i hi => (hw1 i hi).2, ?_⟩
  rwa [Finset.sum_congr rfl fun i hi => (hw1 i (Finset.mem_range.1 hi)).1,
    Finset.sum_congr rfl fun i hi => congrArg (fun x => c * (w i).2 * (ρ - x))
      (hw1 i (Finset.mem_range.1 hi)).1] at h

/-- **Sum rule with a constant slope `q`.** This is the case of a constant function `ψ` in
`exists_abs_sub_sum_le_of_product_error`. For every `q ∈ [0, q₁]` there is an `r ∈ [0, r₁]` with
`φ (1, q, r) - φ 0 = c * r * (ρ - q)` up to `η`. -/
theorem exists_abs_sub_le_of_sum_rule {φ₀ : ℝ}
    (H : ∀ ψ : ℝ → ℝ, (∀ r ∈ Icc 0 r₁, ψ r ∈ Icc 0 q₁) → ∃ n : ℕ, 0 < n ∧ ∃ r : ℕ → ℝ,
      (∀ i < n, r i ∈ Icc 0 r₁) ∧ ∀ θ : ℝ × ℝ × ℝ,
      θ = (1, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (r i), (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, r i) →
      |φ θ - φ₀ - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c * r i * (ρ - ψ (r i))| ≤ η)
    {q : ℝ} (hq : q ∈ Icc 0 q₁) :
    ∃ r ∈ Icc 0 r₁, |φ (1, q, r) - φ₀ - c * r * (ρ - q)| ≤ η := by
  obtain ⟨n, hn, r, hr, h⟩ := H (fun _ => q) fun _ _ => hq
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  replace h := h _ rfl
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn'] at h
  refine ⟨_, inv_mul_sum_mem_Icc hn hr, ?_⟩
  convert h using 2
  ring

/-- **Sum rule with a constant slope `r`.** The companion of
`exists_abs_sub_sum_le_of_product_error` for the slopes `q' = R` and `r' = r`, where
`R θ ∈ [0, q₁]`. -/
theorem exists_abs_sub_le_of_product_error_right
    (hsum : ∀ ε > 0, ∃ n : ℕ, 0 < n ∧ ∀ θ v : ℕ → ℝ × ℝ × ℝ,
      (∀ i ≤ n, θ i ∈ adaptiveRegion 0 q₁ r₁) → (∀ i < n, v i ∈ {1} ×ˢ Icc 0 q₁ ×ˢ Icc 0 r₁) →
      (∀ i < n, θ (i + 1) = θ i + (n : ℝ)⁻¹ • v i) →
      |φ (θ n) - φ (θ 0) - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, d (θ i) (v i)| ≤ ε)
    (herr : ∀ θ ∈ adaptiveRegion 0 q₁ r₁, ∀ q ∈ Icc 0 q₁, ∀ r ∈ Icc 0 r₁,
      |d θ (1, q, r) - (c * r * (ρ - q) + c * (S θ - r) * (R θ - q))| ≤ η)
    (hR : ∀ θ ∈ adaptiveRegion 0 q₁ r₁, R θ ∈ Icc 0 q₁) {r : ℝ} (hr : r ∈ Icc 0 r₁) {ε : ℝ}
    (hε : 0 < ε) : ∃ q ∈ Icc 0 q₁, |φ (1, q, r) - φ 0 - c * r * (ρ - q)| ≤ η + ε := by
  obtain ⟨n, hn, w, hw, h⟩ := exists_abs_sub_sum_le_of_rule hsum herr
    (fun θ => (R θ, r)) (fun θ hθ => ⟨hR θ hθ, hr⟩) (fun θ => by simp) hε
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hw2 (i) (hi : i ∈ Finset.range n) : (w i).2 = r := by
    obtain ⟨θ, -, h⟩ := hw i (Finset.mem_range.1 hi)
    rw [h]
  have h1 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (w i).2 = r := by
    rw [Finset.sum_congr rfl hw2, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      inv_mul_cancel_left₀ hn']
  have h2 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c * (w i).2 * (ρ - (w i).1) =
      c * r * (ρ - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (w i).1) := by
    rw [Finset.sum_congr rfl fun i hi => congrArg (fun x => c * x * (ρ - (w i).1)) (hw2 i hi),
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [h1, h2] at h
  refine ⟨_, inv_mul_sum_mem_Icc hn (x := fun i => (w i).1) fun i hi => ?_, h⟩
  obtain ⟨θ, hθ, h⟩ := hw i hi
  simpa only [h] using hR θ hθ

/-- **The sum rules for a minimum over a further parameter.** Let `F θ x` be continuous in `θ`
in the region, with the derivative `g θ x q r` in the direction `(1, q, r)`, where `g` is jointly
continuous. Let `m θ` be a continuous choice of minimizers. If at the minimizer the derivative is
`c * r * (ρ - q) + c * (S - r) * (R - q)` up to `η`, with `S θ ∈ [0, r₁]` and `R θ ∈ [0, q₁]`, then
the conclusions of `exists_abs_sub_sum_le_of_product_error` and
`exists_abs_sub_le_of_product_error_right` hold for the minimum. -/
theorem exists_abs_min_sub_le_of_product_error {𝓜 : Type*} [TopologicalSpace 𝓜] {I : Set 𝓜}
    {F : ℝ × ℝ × ℝ → 𝓜 → ℝ} {m : ℝ × ℝ × ℝ → 𝓜} {g : ℝ × ℝ × ℝ → 𝓜 → ℝ → ℝ → ℝ} (hq₁ : 0 ≤ q₁)
    (hr₁ : 0 ≤ r₁) (hm : ContinuousOn m (adaptiveRegion 0 q₁ r₁))
    (hmI : ∀ θ ∈ adaptiveRegion 0 q₁ r₁, m θ ∈ I)
    (hmin : ∀ θ ∈ adaptiveRegion 0 q₁ r₁, ∀ x ∈ I, F θ (m θ) ≤ F θ x)
    (hF : ∀ x ∈ I, ContinuousOn (fun θ => F θ x) (adaptiveRegion 0 q₁ r₁))
    (hg : ContinuousOn (fun p : ((ℝ × ℝ × ℝ) × 𝓜) × ℝ × ℝ => g p.1.1 p.1.2 p.2.1 p.2.2)
      ((adaptiveRegion 0 q₁ r₁ ×ˢ I) ×ˢ univ))
    (hd : ∀ θ ∈ adaptiveRegion 0 q₁ r₁, ∀ x ∈ I, ∀ q ∈ Icc 0 q₁, ∀ r ∈ Icc 0 r₁, ∀ l,
      θ + l • ((1, q, r) : ℝ × ℝ × ℝ) ∈ adaptiveRegion 0 q₁ r₁ → ∀ s ∈ Ioo 0 l,
      HasDerivAt (fun y : ℝ => F (θ + y • ((1, q, r) : ℝ × ℝ × ℝ)) x)
        (g (θ + s • ((1, q, r) : ℝ × ℝ × ℝ)) x q r) s)
    (herr : ∀ θ ∈ adaptiveRegion 0 q₁ r₁, ∀ q ∈ Icc 0 q₁, ∀ r ∈ Icc 0 r₁,
      |g θ (m θ) q r - (c * r * (ρ - q) + c * (S θ - r) * (R θ - q))| ≤ η)
    (hS : ∀ θ ∈ adaptiveRegion 0 q₁ r₁, S θ ∈ Icc 0 r₁)
    (hR : ∀ θ ∈ adaptiveRegion 0 q₁ r₁, R θ ∈ Icc 0 q₁) {ε : ℝ} (hε : 0 < ε) :
    (∀ ψ : ℝ → ℝ, (∀ r ∈ Icc 0 r₁, ψ r ∈ Icc 0 q₁) → ∃ n : ℕ, 0 < n ∧ ∃ r : ℕ → ℝ,
      (∀ i < n, r i ∈ Icc 0 r₁) ∧ ∀ θ : ℝ × ℝ × ℝ,
      θ = (1, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (r i), (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, r i) →
      |F θ (m θ) - F 0 (m 0) -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c * r i * (ρ - ψ (r i))| ≤ η + ε) ∧
    ∀ r ∈ Icc 0 r₁, ∃ q ∈ Icc 0 q₁,
      |F (1, q, r) (m (1, q, r)) - F 0 (m 0) - c * r * (ρ - q)| ≤ η + ε := by
  have hm' : ContinuousOn (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => m p.2.2)
      (adaptiveRegion 0 q₁ r₁ ×ˢ ({1} ×ˢ Icc 0 q₁ ×ˢ Icc 0 r₁) ×ˢ adaptiveRegion 0 q₁ r₁) :=
    hm.comp (by fun_prop) fun p hp => hp.2.2
  have hsum (ε : ℝ) (hε : 0 < ε) := exists_forall_abs_diag_polygon_sub_sum_le
    (isCompact_adaptiveRegion hq₁ hr₁) (convex_adaptiveRegion 0 q₁ r₁)
    (isCompact_singleton.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact (({1} : Set ℝ) ×ˢ Icc 0 q₁ ×ˢ Icc 0 r₁))
    (Φ := fun θ θ' => F θ (m θ')) (g := fun θ v θ' => g θ (m θ') v.2.1 v.2.2)
    (fun θ hθ θ' hθ' => hmin θ hθ _ (hmI θ' hθ'))
    (hg.comp (f := fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ => ((p.1, m p.2.2), p.2.1.2))
      ((continuousOn_fst.prodMk hm').prodMk (by fun_prop))
      fun p hp => ⟨⟨hp.1, hmI _ hp.2.2⟩, mem_univ _⟩)
    (fun θ' hθ' => hF _ (hmI θ' hθ'))
    (by
      rintro θ hθ ⟨_, q, r⟩ ⟨rfl, hq, hr⟩ θ' hθ' l - hl s hs
      exact hd θ hθ _ (hmI θ' hθ') q hq r hr l hl s hs) hε
  have hsum' (ε : ℝ) (hε : 0 < ε) : ∃ n : ℕ, 0 < n ∧ ∀ θ v : ℕ → ℝ × ℝ × ℝ,
      (∀ i ≤ n, θ i ∈ adaptiveRegion 0 q₁ r₁) → (∀ i < n, v i ∈ {1} ×ˢ Icc 0 q₁ ×ˢ Icc 0 r₁) →
      (∀ i < n, θ (i + 1) = θ i + (n : ℝ)⁻¹ • v i) →
      |F (θ n) (m (θ n)) - F (θ 0) (m (θ 0)) -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (θ i) (m (θ i)) (v i).2.1 (v i).2.2| ≤ ε := by
    obtain ⟨n, hn, h⟩ := hsum ε hε
    exact ⟨n, hn, h n le_rfl⟩
  exact ⟨fun ψ hψ => by
      obtain ⟨n, hn, r, hr, h⟩ := exists_abs_sub_sum_le_of_product_error (φ := fun θ => F θ (m θ))
        (d := fun θ v => g θ (m θ) v.2.1 v.2.2) hsum' herr hS hψ hε
      exact ⟨n, hn, r, hr, fun θ hθ => hθ ▸ h⟩,
    fun r hr => exists_abs_sub_le_of_product_error_right (φ := fun θ => F θ (m θ))
      (d := fun θ v => g θ (m θ) v.2.1 v.2.2) hsum' herr hR hr hε⟩

end ProductError

/-- **From the sum rule to a minimum over `r` of a maximum over `q`.** Suppose that the value at the
end of the path is at least `G r + P q`, with a function `P ≤ 0` that is concave on `[0, q₁)`. Take
the rule `q' = ψ r'`, where `ψ r` maximizes `P q + c r q` up to `ε`. By Jensen's inequality there is
an `r ∈ [0, r₁]` such that `G r + P q - c r (ρ - q)` is at most the value `φ₀` at the origin, up to
`η + ε`, for all `q ∈ [0, q₁)` at the same time. -/
theorem exists_forall_add_sub_le_of_sum_rule {q₁ r₁ c ρ η φ₀ : ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    {P G : ℝ → ℝ} (hq₁ : 0 < q₁) (hP : ConcaveOn ℝ (Ico 0 q₁) P) (hP0 : ∀ q ∈ Ico 0 q₁, P q ≤ 0)
    (hφ : ∀ q ∈ Ico 0 q₁, ∀ r ∈ Icc 0 r₁, G r + P q ≤ φ (1, q, r))
    (H : ∀ ψ : ℝ → ℝ, (∀ r ∈ Icc 0 r₁, ψ r ∈ Icc 0 q₁) → ∃ n : ℕ, 0 < n ∧ ∃ r : ℕ → ℝ,
      (∀ i < n, r i ∈ Icc 0 r₁) ∧ ∀ θ : ℝ × ℝ × ℝ,
      θ = (1, (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ψ (r i), (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, r i) →
      φ θ - φ₀ - (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, c * r i * (ρ - ψ (r i)) ≤ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Icc 0 r₁, ∀ q ∈ Ico 0 q₁, G r + P q - c * r * (ρ - q) ≤ φ₀ + η + ε := by
  -- the almost maximizer
  have hmax (r : ℝ) : ∃ q ∈ Ico 0 q₁, ∀ q' ∈ Ico 0 q₁, P q' + c * r * q' ≤ P q + c * r * q + ε := by
    have hne : ((fun q => P q + c * r * q) '' Ico 0 q₁).Nonempty := ⟨_, 0, ⟨le_rfl, hq₁⟩, rfl⟩
    have hb : BddAbove ((fun q => P q + c * r * q) '' Ico 0 q₁) := by
      refine ⟨|c * r| * q₁, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      have h1 := mul_le_mul_of_nonneg_right (le_abs_self (c * r)) hq.1
      have h2 := mul_le_mul_of_nonneg_left hq.2.le (abs_nonneg (c * r))
      dsimp only
      linarith [hP0 q hq]
    obtain ⟨_, ⟨q, hq, rfl⟩, h⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hε)
    exact ⟨q, hq, fun q' hq' => by linarith [le_csSup hb ⟨q', hq', rfl⟩]⟩
  choose ψ hψ hψm using hmax
  obtain ⟨n, hn, r, hr, h⟩ := H ψ fun r _ => Ico_subset_Icc_self (hψ r)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hw : ∑ _i ∈ Finset.range n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hn'.ne']
  have hQ := (convex_Ico 0 q₁).sum_mem (fun _ _ => (inv_pos.2 hn').le) hw fun i _ => hψ (r i)
  have hJ := hP.le_map_sum (fun _ _ => (inv_pos.2 hn').le) hw fun i _ => hψ (r i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hQ hJ
  refine ⟨_, inv_mul_sum_mem_Icc hn hr, fun q hq => ?_⟩
  have h1 := (add_le_add_right hJ _).trans (hφ _ hQ _ (inv_mul_sum_mem_Icc hn hr))
  have h2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) =>
    hψm (r i) q hq) (inv_pos.2 hn').le
  have h3 := h _ rfl
  have e1 (x : ℝ) : (n : ℝ)⁻¹ * (n * x) = x := inv_mul_cancel_left₀ hn'.ne' x
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_add, e1, ← Finset.sum_mul, ← Finset.mul_sum] at h2 h3 ⊢
  linarith

/-- **From the two sum rules to the value at a saddle point.** Suppose that for every `x ∈ A` there
is a `y ∈ B` with `|F - Ψ x y| ≤ η`, and for every `y ∈ B` there is an `x ∈ A` with
`|F - Ψ x y| ≤ η`. If `(x₀, y₀)` is a saddle point of `Ψ` on `A × B`, a minimum in `x` and a maximum
in `y`, then `|F - Ψ x₀ y₀| ≤ η`. -/
theorem abs_sub_saddle_le {α β : Type*} {A : Set α} {B : Set β} {Ψ : α → β → ℝ} {F η : ℝ}
    (h₁ : ∀ x ∈ A, ∃ y ∈ B, |F - Ψ x y| ≤ η) (h₂ : ∀ y ∈ B, ∃ x ∈ A, |F - Ψ x y| ≤ η)
    {x₀ : α} {y₀ : β} (hx₀ : x₀ ∈ A) (hy₀ : y₀ ∈ B) (hmin : ∀ x ∈ A, Ψ x₀ y₀ ≤ Ψ x y₀)
    (hmax : ∀ y ∈ B, Ψ x₀ y ≤ Ψ x₀ y₀) : |F - Ψ x₀ y₀| ≤ η := by
  obtain ⟨y, hy, h⟩ := h₁ x₀ hx₀
  obtain ⟨x, hx, h'⟩ := h₂ y₀ hy₀
  exact abs_le.2 ⟨by linarith [(abs_le.1 h').1, hmin x hx], by linarith [(abs_le.1 h).2, hmax y hy]⟩
