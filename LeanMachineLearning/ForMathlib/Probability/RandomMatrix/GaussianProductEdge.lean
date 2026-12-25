/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProduct
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.StieltjesEdge

/-!
# The right spectral edge of a product of Gaussian matrices

Let `ρ` be a probability measure on `[0, ∞)` solving the product equation of
`ProbabilityTheory.exists_measure_tendsto_eigenvalues_gaussianProduct`, and let
`f A = (1 + 1 / A) ∏_ℓ (1 + c_ℓ A)`. If `ρ` has bounded support, then its right edge is the
infimum of `f` over `A > 0`.

## Main results

* `ProbabilityTheory.exists_pos_productEdge_of_measure_Ioi_eq_zero`: the edge is at least the
  infimum.
* `ProbabilityTheory.measure_Ioi_productEdge_eq_zero`: the edge is at most `f A` for every `A > 0`.
* `ProbabilityTheory.exists_pos_criticalPoint_productEdge`,
  `ProbabilityTheory.isLeast_productEdge`, `ProbabilityTheory.isLeast_productEdge_equalWidth`: the
  edge at the critical point of `f`, thesis (3.48), and the closed form (3.49), (3.50).
* `ProbabilityTheory.exists_measure_productEdge_gaussianProduct`: both bounds for the limit
  spectrum of the product.

## References

* J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning in neural networks*,
  PhD thesis, Harvard University, 2024, equation (3.47), derived there with replicas. The proofs
  here are not in the thesis.
-/

@[expose] public section

open Filter MeasureTheory Matrix
open scoped Topology ComplexConjugate

namespace ProbabilityTheory

/-- The transform `∫ (z + t)⁻¹ ∂ρ` is continuous at `z = -y` along `re z = -y`, for `y` beyond
the support. -/
private lemma tendsto_integral_inv_add_of_dist_le {ρ : Measure ℝ} [IsFiniteMeasure ρ] {y δ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ᵐ t ∂ρ, δ ≤ |t - y|) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {w : ι → ℂ} (hwt : Tendsto w l (𝓝 (-(y : ℂ))))
    (hre : ∀ i, (w i).re = -y) :
    Tendsto (fun i => ∫ t, (w i + (t : ℂ))⁻¹ ∂ρ) l (𝓝 ((∫ t, (t - y)⁻¹ ∂ρ : ℝ) : ℂ)) := by
  rw [← integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => δ⁻¹)
    (.of_forall fun i => (by fun_prop : Measurable fun t : ℝ => (w i + (t : ℂ))⁻¹)
      |>.aestronglyMeasurable) (.of_forall fun i => ?_) (integrable_const _) ?_
  · filter_upwards [hgap] with t ht
    rw [norm_inv]
    refine inv_anti₀ hδ (ht.trans (le_of_eq_of_le ?_ (Complex.abs_re_le_norm _)))
    congr 1
    simp [hre]
    ring
  · filter_upwards [hgap] with t ht
    have ht0 : (-(y : ℂ) + t) ≠ 0 := by
      rw [neg_add_eq_sub, sub_ne_zero]
      refine fun h => hδ.not_ge (ht.trans ?_)
      rw [Complex.ofReal_injective h, sub_self, abs_zero]
    have e : ((t - y)⁻¹ : ℝ) = (-(y : ℂ) + t)⁻¹ := by push_cast; rw [neg_add_eq_sub]
    rw [e]
    exact (hwt.add_const _).inv₀ ht0

/-- `∫ t / (y - t) ∂ρ`, written through the transform. -/
private lemma neg_one_add_mul_integral_inv_sub {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {y δ : ℝ} (hδ : 0 < δ) (hgap : ∀ᵐ t ∂ρ, δ ≤ |t - y|) :
    -(1 + y * ∫ t, (t - y)⁻¹ ∂ρ) = ∫ t, t / (y - t) ∂ρ := by
  have hi : Integrable (fun t => (t - y)⁻¹) ρ := by
    refine .of_bound (by fun_prop) δ⁻¹ ?_
    filter_upwards [hgap] with t ht
    rw [norm_inv, Real.norm_eq_abs]
    exact inv_anti₀ hδ ht
  have e : -(1 + y * ∫ t, (t - y)⁻¹ ∂ρ) = ∫ t, -(1 + y * (t - y)⁻¹) ∂ρ := by
    rw [integral_neg, integral_add (integrable_const _) (hi.const_mul _), integral_const_mul]
    simp
  rw [e]
  refine integral_congr_ae ?_
  filter_upwards [hgap] with t ht
  have h2 : t - y ≠ 0 := fun h => by rw [h, abs_zero] at ht; exact hδ.not_ge ht
  have h1 : y - t ≠ 0 := fun h => h2 (by linarith)
  field_simp
  ring

/-- **Off the support the product equation holds on the real axis**: `A = ∫ t / (y - t) ∂ρ` is
nonzero and `(1 + 1 / A) ∏ (1 + c ℓ * A) = y`. -/
lemma productEdge_eq_of_dist_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {y δ : ℝ} (hδ : 0 < δ) (hgap : ∀ᵐ t ∂ρ, δ ≤ |t - y|) :
    (∫ t, t / (y - t) ∂ρ) ≠ 0 ∧ (1 + (∫ t, t / (y - t) ∂ρ)⁻¹)
      * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * ∫ t, t / (y - t) ∂ρ) = y := by
  -- approach `-y` from the upper half plane
  set w : ℝ → ℂ := fun η => -(y : ℂ) + η * Complex.I with hw
  have hwt : Tendsto w (𝓝[>] 0) (𝓝 (-(y : ℂ))) := by
    have hc' : Continuous w := by fun_prop
    simpa [hw] using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds
  set G : ℝ := ∫ t, (t - y)⁻¹ ∂ρ with hG
  have hGt : Tendsto (fun η => ∫ t, (w η + (t : ℂ))⁻¹ ∂ρ) (𝓝[>] 0) (𝓝 (G : ℂ)) :=
    tendsto_integral_inv_add_of_dist_le hδ hgap hwt fun η => by simp [hw]
  set m : ℂ := 1 - (-(y : ℂ)) * G with hm
  have hmt : Tendsto (fun η => 1 - w η * ∫ t, (w η + (t : ℂ))⁻¹ ∂ρ) (𝓝[>] 0) (𝓝 m) :=
    tendsto_const_nhds.sub (hwt.mul hGt)
  have heq : -(y : ℂ) * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) := by
    refine tendsto_nhds_unique_of_eventuallyEq (hwt.mul hmt)
      ((tendsto_const_nhds.sub hmt).mul (tendsto_finsetProd _ fun ℓ _ =>
        tendsto_const_nhds.sub (tendsto_const_nhds.mul hmt))) ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact productEquation_of_mem_slitPlane h0 L hc h
      (Complex.mem_slitPlane_iff.2 (.inr (by simpa [hw] using hη.ne')))
  set P : ℝ := -(1 + y * G) with hP
  have hmP : m = ((-P : ℝ) : ℂ) := by rw [hm, hP]; push_cast; ring
  have hreal : y * P = (1 + P) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * P) := by
    rw [hmP] at heq
    have e : ∀ ℓ, (1 : ℂ) - c ℓ * ((-P : ℝ) : ℂ) = ((1 + c ℓ * P : ℝ) : ℂ) := fun ℓ => by
      push_cast; ring
    simp only [e] at heq
    rw [← Complex.ofReal_inj]
    push_cast at heq ⊢
    linear_combination heq
  have hP0 : P ≠ 0 := fun h => by
    rw [h] at hreal
    simp at hreal
  rw [← neg_one_add_mul_integral_inv_sub hδ hgap, ← hG, ← hP]
  refine ⟨hP0, ?_⟩
  rw [show 1 + P⁻¹ = (1 + P) / P by field_simp; ring, div_mul_eq_mul_div, div_eq_iff hP0]
  linear_combination -hreal

/-- Beyond the support, `A = ∫ t / (y - t) ∂ρ` is positive and solves the product equation. -/
private lemma productEdge_integral_div_sub {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {x y : ℝ} (hsupp : ∀ᵐ t ∂ρ, t ∈ Set.Icc 0 x) (hxy : x < y) :
    0 < ∫ t, t / (y - t) ∂ρ ∧ (1 + (∫ t, t / (y - t) ∂ρ)⁻¹)
      * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * ∫ t, t / (y - t) ∂ρ) = y := by
  obtain ⟨hne, heq⟩ := productEdge_eq_of_dist_le h0 L hc h (y := y) (sub_pos.2 hxy) (by
    filter_upwards [hsupp] with t ht
    rw [abs_sub_comm]
    exact le_trans (by linarith [ht.2]) (le_abs_self _))
  refine ⟨lt_of_le_of_ne ?_ hne.symm, heq⟩
  refine integral_nonneg_of_ae ?_
  filter_upwards [hsupp] with t ht
  exact div_nonneg ht.1 (by linarith [ht.2])

/-- **Beyond the support, the spectral argument is a value of the edge function.** If the limit
law `ρ` of the product ensemble gives no mass to `(x, ∞)`, then every `y > x` is
`(1 + 1 / A) ∏ (1 + c ℓ * A)` for some `A > 0`, namely `A = ∫ t / (y - t) ∂ρ`. Hence the right
edge of the support is at least the infimum of this function over `A > 0`, the edge (3.47) of
Zavatone-Veth's thesis, obtained there with replicas. -/
theorem exists_pos_productEdge_of_measure_Ioi_eq_zero {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {x y : ℝ} (hx : ρ (Set.Ioi x) = 0) (hxy : x < y) :
    ∃ A : ℝ, 0 < A ∧ y = (1 + A⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * A) := by
  have hsupp : ∀ᵐ t ∂ρ, t ∈ Set.Icc 0 x := by
    filter_upwards [h0, measure_eq_zero_iff_ae_notMem.1 hx] with t ht ht'
    exact ⟨ht, not_lt.1 ht'⟩
  obtain ⟨hpos, heq⟩ := productEdge_integral_div_sub h0 L hc h hsupp hxy
  exact ⟨_, hpos, heq.symm⟩

/-- The edge function is analytic away from `0`. -/
lemma analyticAt_productEdge (L : ℕ) (c : ℕ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * w)) z :=
  (analyticAt_const.add (analyticAt_id.inv hz)).mul
    (Finset.analyticAt_fun_prod _ fun _ _ =>
      analyticAt_const.add (analyticAt_const.mul analyticAt_id))

/-- The logarithmic derivative of the edge function `z ↦ (1 + z⁻¹) ∏ (1 + c_ℓ z)`. -/
lemma hasStrictDerivAt_productEdge {𝕜 : Type*} [NontriviallyNormedField 𝕜] (L : ℕ)
    (c : ℕ → 𝕜) {z : 𝕜} (hz : z ≠ 0) (hz1 : 1 + z ≠ 0) (hcz : ∀ ℓ < L, 1 + c ℓ * z ≠ 0) :
    HasStrictDerivAt (fun w => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * w))
      (((1 + z⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * z))
        * ((∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * z)) - (z * (1 + z))⁻¹)) z := by
  induction L with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, Finset.sum_empty, zero_sub]
    refine ((hasStrictDerivAt_inv hz).const_add 1).congr_deriv ?_
    field_simp
    ring
  | succ L ih =>
    have h := (ih fun ℓ hℓ => hcz ℓ (by omega)).mul
      (((hasStrictDerivAt_id z).const_mul (c L)).const_add 1)
    simp only [Finset.prod_range_succ, Finset.sum_range_succ, ← mul_assoc]
    refine h.congr_deriv ?_
    have := hcz L (by omega)
    simp only [id_eq, mul_one]
    generalize (∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * z)) = T
    generalize (∏ ℓ ∈ Finset.range L, (1 + c ℓ * z)) = Q
    generalize (z * (1 + z))⁻¹ = v
    generalize 1 + z⁻¹ = u
    field_simp
    ring

/-- `z` times the logarithmic derivative of the edge function increases with `z` on every
interval avoiding `0` and `-1` where the factors `1 + c_ℓ z` stay positive. -/
lemma mul_logDeriv_productEdge_lt (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    {P B : ℝ} (hPB : P < B) (hP : P ≠ 0) (hB : B ≠ 0) (hside : 0 < (1 + P) * (1 + B))
    (hcP : ∀ ℓ < L, 0 < 1 + c ℓ * P) :
    P * ((∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * P)) - (P * (1 + P))⁻¹)
      < B * ((∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * B)) - (B * (1 + B))⁻¹) := by
  have e : ∀ B : ℝ, B ≠ 0 → B * ((∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * B)) - (B * (1 + B))⁻¹)
      = (∑ ℓ ∈ Finset.range L, c ℓ * B / (1 + c ℓ * B)) - (1 + B)⁻¹ := fun B hB => by
    rw [mul_sub, Finset.mul_sum, mul_inv, mul_inv_cancel_left₀ hB]
    congr 1
    exact Finset.sum_congr rfl fun ℓ _ => by ring
  have h3 : ∑ ℓ ∈ Finset.range L, c ℓ * P / (1 + c ℓ * P)
      ≤ ∑ ℓ ∈ Finset.range L, c ℓ * B / (1 + c ℓ * B) := Finset.sum_le_sum fun ℓ hℓ => by
    have h2 := mul_le_mul_of_nonneg_left hPB.le (hc ℓ (Finset.mem_range.1 hℓ))
    have h1 := hcP ℓ (Finset.mem_range.1 hℓ)
    rw [div_le_div_iff₀ h1 (by linarith)]
    linarith
  have h4 : (1 + B)⁻¹ < (1 + P)⁻¹ := by
    rcases mul_pos_iff.1 hside with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact inv_strictAnti₀ h1 (by linarith)
    · exact (inv_lt_inv_of_neg h2 (by linarith)).2 (by linarith)
  rw [e P hP, e B hB]
  linarith

/-- The derivative of the edge function at `B > 0`. -/
private lemma hasDerivAt_productEdge (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ) {B : ℝ}
    (hB : 0 < B) :
    HasDerivAt (fun w => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * w))
      (((1 + B⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * B))
        * ((∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * B)) - (B * (1 + B))⁻¹)) B :=
  (hasStrictDerivAt_productEdge L c hB.ne' (by positivity) fun ℓ hℓ =>
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hc ℓ hℓ) hB.le)).ne').hasDerivAt

private lemma productEdge_prefactor_pos (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ) {B : ℝ}
    (hB : 0 < B) : 0 < (1 + B⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * B) :=
  mul_pos (by positivity) (Finset.prod_pos fun ℓ hℓ =>
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hc ℓ (Finset.mem_range.1 hℓ)) hB.le))

/-- If the derivative of the edge function is nonnegative at `P`, the function increases after
`P`. -/
private lemma productEdge_lt_of_nonneg_logDeriv (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    {P A : ℝ} (hP : 0 < P) (hPA : P < A)
    (hd : 0 ≤ (∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * P)) - (P * (1 + P))⁻¹) :
    (1 + P⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * P)
      < (1 + A⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * A) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc P A)
    (fun B hB => (hasDerivAt_productEdge L hc (hP.trans_le hB.1)).continuousAt.continuousWithinAt)
    (fun B hB => ?_) (Set.left_mem_Icc.2 hPA.le) (Set.right_mem_Icc.2 hPA.le) hPA
  rw [interior_Icc] at hB
  have hB0 := hP.trans hB.1
  rw [(hasDerivAt_productEdge L hc hB0).deriv]
  refine mul_pos (productEdge_prefactor_pos L hc hB0) (pos_of_mul_pos_right ?_ hB0.le)
  refine (mul_nonneg hP.le hd).trans_lt (mul_logDeriv_productEdge_lt L hc hB.1 hP.ne' hB0.ne'
    (by positivity) fun ℓ hℓ => ?_)
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hc ℓ hℓ) hP.le)

/-- If the derivative of the edge function is nonpositive at `P`, the function decreases before
`P`. -/
private lemma productEdge_lt_of_nonpos_logDeriv (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    {P A : ℝ} (hA : 0 < A) (hAP : A < P)
    (hd : (∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * P)) - (P * (1 + P))⁻¹ ≤ 0) :
    (1 + P⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * P)
      < (1 + A⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * A) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc A P)
    (fun B hB => (hasDerivAt_productEdge L hc (hA.trans_le hB.1)).continuousAt.continuousWithinAt)
    (fun B hB => ?_) (Set.left_mem_Icc.2 hAP.le) (Set.right_mem_Icc.2 hAP.le) hAP
  rw [interior_Icc] at hB
  have hB0 := hA.trans hB.1
  rw [(hasDerivAt_productEdge L hc hB0).deriv]
  refine mul_neg_of_pos_of_neg (productEdge_prefactor_pos L hc hB0)
    (neg_of_mul_neg_right ?_ hB0.le)
  have hP := hB0.trans hB.2
  refine (mul_logDeriv_productEdge_lt L hc hB.2 hB0.ne' hP.ne' (by positivity)
    fun ℓ hℓ => ?_).trans_le (mul_nonpos_of_nonneg_of_nonpos hP.le hd)
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hc ℓ hℓ) hB0.le)

/-- **The critical point of the edge function**, thesis (3.48): it exists as soon as one width
ratio is nonzero. -/
theorem exists_pos_criticalPoint_productEdge (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (hpos : ∃ ℓ < L, 0 < c ℓ) :
    ∃ A : ℝ, 0 < A ∧ ∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * A) = (A * (1 + A))⁻¹ := by
  obtain ⟨j, hj, hcj⟩ := hpos
  set g : ℝ → ℝ := fun A => (∑ ℓ ∈ Finset.range L, c ℓ * A / (1 + c ℓ * A)) - (1 + A)⁻¹ with hg
  set B := (c j)⁻¹ + 1 with hB
  have hB0 : 0 ≤ B := by positivity
  have hden : ∀ A : ℝ, 0 ≤ A → ∀ ℓ ∈ Finset.range L, 0 < 1 + c ℓ * A := fun A hA ℓ hℓ =>
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hc ℓ (Finset.mem_range.1 hℓ)) hA)
  have hcont : ContinuousOn g (Set.Icc 0 B) := by
    refine (continuousOn_finsetSum _ fun ℓ hℓ => ?_).sub
      ((by fun_prop : Continuous fun A : ℝ => 1 + A).continuousOn.inv₀ fun A hA => ?_)
    · exact (by fun_prop : Continuous fun A => c ℓ * A).continuousOn.div
        (by fun_prop : Continuous fun A => 1 + c ℓ * A).continuousOn
        fun A hA => (hden A hA.1 ℓ hℓ).ne'
    · linarith [hA.1]
  have h0 : g 0 = -1 := by simp [hg]
  have h1 : 0 ≤ g B := by
    have hcB : 1 ≤ c j * B := by
      rw [hB, mul_add, mul_inv_cancel₀ hcj.ne']; linarith
    have hj2 : (2 : ℝ)⁻¹ ≤ c j * B / (1 + c j * B) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hB1 : (1 + B)⁻¹ ≤ 2⁻¹ := by
      refine inv_anti₀ two_pos ?_
      have := inv_pos.2 hcj
      linarith
    refine sub_nonneg.2 (hB1.trans (hj2.trans (Finset.single_le_sum
      (f := fun ℓ => c ℓ * B / (1 + c ℓ * B)) (fun ℓ hℓ => ?_) (Finset.mem_range.2 hj))))
    exact div_nonneg (mul_nonneg (hc ℓ (Finset.mem_range.1 hℓ)) hB0) (hden B hB0 ℓ hℓ).le
  obtain ⟨A, hA, hgA⟩ := intermediate_value_Icc hB0 hcont ⟨by rw [h0]; norm_num, h1⟩
  have hA0 : 0 < A := hA.1.lt_of_ne fun h => by rw [← h, h0] at hgA; norm_num at hgA
  refine ⟨A, hA0, mul_left_cancel₀ hA0.ne' ?_⟩
  rw [mul_inv, mul_inv_cancel_left₀ hA0.ne', Finset.mul_sum, ← sub_eq_zero.1 hgA]
  exact Finset.sum_congr rfl fun ℓ _ => by ring

/-- For `ρ` on `[0, s]`, the transform `x ↦ ∫ t / (x - t) ∂ρ` is bounded, continuous and
decreasing on `(s, ∞)`. -/
private lemma integral_div_sub_bounds {ρ : Measure ℝ} [IsFiniteMeasure ρ] {s : ℝ} (hs0 : 0 < s)
    (hsupp : ∀ᵐ t ∂ρ, t ∈ Set.Icc 0 s) :
    (∀ x, s < x → ∀ᵐ t ∂ρ, ‖t / (x - t)‖ ≤ s / (x - s))
      ∧ ContinuousOn (fun x => ∫ t, t / (x - t) ∂ρ) (Set.Ioi s)
      ∧ AntitoneOn (fun x => ∫ t, t / (x - t) ∂ρ) (Set.Ioi s) := by
  have hle : ∀ x, s < x → ∀ᵐ t ∂ρ, ‖t / (x - t)‖ ≤ s / (x - s) := fun x hx => by
    filter_upwards [hsupp] with t ht
    have h1 : 0 < x - t := by linarith [ht.2]
    rw [Real.norm_of_nonneg (div_nonneg ht.1 h1.le)]
    exact div_le_div₀ hs0.le ht.2 (sub_pos.2 hx) (by linarith [ht.2])
  have hcont : ContinuousOn (fun x => ∫ t, t / (x - t) ∂ρ) (Set.Ioi s) := fun x (hx : s < x) => by
    obtain ⟨u, hsu, hux⟩ := exists_between hx
    refine (continuousAt_of_dominated (bound := fun _ => s / (u - s))
      (.of_forall fun y => (by fun_prop : Measurable fun t : ℝ => t / (y - t))
        |>.aestronglyMeasurable) ?_ (integrable_const _) ?_).continuousWithinAt
    · filter_upwards [lt_mem_nhds hux] with y hy
      filter_upwards [hle y (hsu.trans hy)] with t ht
      exact ht.trans (div_le_div_of_nonneg_left hs0.le (sub_pos.2 hsu) (by linarith))
    · filter_upwards [hsupp] with t ht
      exact continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (show x - t ≠ 0 by linarith [ht.2])
  have hanti : AntitoneOn (fun x => ∫ t, t / (x - t) ∂ρ) (Set.Ioi s) := fun x (hx : s < x) y
      (hy : s < y) hxy => by
    have hi : ∀ w, s < w → Integrable (fun t => t / (w - t)) ρ := fun w hw =>
      .of_bound (by fun_prop : Measurable fun t : ℝ => t / (w - t)).aestronglyMeasurable
        _ (hle w hw)
    refine integral_mono_ae (hi y hy) (hi x hx) ?_
    filter_upwards [hsupp] with t ht
    exact div_le_div_of_nonneg_left ht.1 (by linarith [ht.2]) (by linarith)
  exact ⟨hle, hcont, hanti⟩

/-- Above the value `f A₀`, the transform `∫ t / (x - t) ∂ρ` stays below `A₀`, decreases, and
tends to a limit `P` at `s+` with `f P = s`. -/
private lemma exists_tendsto_productEdge {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {s A₀ : ℝ} (hs0 : 0 < s) (hsupp : ∀ᵐ t ∂ρ, t ∈ Set.Icc 0 s) (hA : 0 < A₀)
    (hlt : (1 + A₀⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * A₀) < s) :
    ∃ P : ℝ, 0 < P ∧ P ≤ A₀ ∧ Tendsto (fun x => ∫ t, t / (x - t) ∂ρ) (𝓝[>] s) (𝓝 P)
      ∧ (1 + P⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * P) = s := by
  set p : ℝ → ℝ := fun x => ∫ t, t / (x - t) ∂ρ with hp
  have hsol : ∀ x, s < x → 0 < p x ∧ (1 + (p x)⁻¹)
      * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * p x) = x := fun x hx =>
    productEdge_integral_div_sub h0 L hc h hsupp hx
  obtain ⟨hle, hcont, hanti⟩ := integral_div_sub_bounds hs0 hsupp
  have hbelow : ∀ x, s < x → p x < A₀ := fun x hx => by
    by_contra hge
    have hlim : Tendsto (fun y => s / (y - s)) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ (-s) tendsto_id).const_div_atTop s
    obtain ⟨X, hX, hxX⟩ := ((hlim.eventually_lt_const hA).and (eventually_ge_atTop x)).exists
    have hpX : p X ≤ A₀ := by
      have := norm_integral_le_of_norm_le_const (hle X (hx.trans_le hxX))
      rw [probReal_univ, mul_one] at this
      exact (le_abs_self _).trans (this.trans hX.le)
    obtain ⟨z, hz, hpz⟩ := intermediate_value_Icc' hxX
      (hcont.mono fun w hw => hx.trans_le hw.1) ⟨hpX, not_lt.1 hge⟩
    have hsz := hx.trans_le hz.1
    change p z = A₀ at hpz
    have := (hsol z hsz).2
    rw [hpz] at this
    linarith
  have hbdd : BddAbove (p '' Set.Ioi s) :=
    ⟨A₀, Set.forall_mem_image.2 fun x hx => (hbelow x hx).le⟩
  have hP := hanti.tendsto_nhdsGT hbdd
  set P := sSup (p '' Set.Ioi s)
  have hP0 : 0 < P := (hsol (s + 1) (by linarith)).1.trans_le
    (le_csSup hbdd ⟨s + 1, by simp, rfl⟩)
  refine ⟨P, hP0, csSup_le (Set.Nonempty.image _ Set.nonempty_Ioi)
    (Set.forall_mem_image.2 fun x hx => (hbelow x hx).le), hP, ?_⟩
  have hf : ContinuousAt (fun w => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * w)) P :=
    (continuousAt_const.add (continuousAt_inv₀ hP0.ne')).mul
      (by fun_prop : Continuous fun w => ∏ ℓ ∈ Finset.range L, (1 + c ℓ * w)).continuousAt
  refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp hP)
    (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hsol x hx).2

/-- The transform of `t ρ(dt)` is `x ↦ ∫ t / (x - t) ∂ρ`. -/
lemma integral_inv_sub_withDensity_ofReal {ρ : Measure ℝ} (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (x : ℝ) :
    ∫ t, (x - t)⁻¹ ∂(ρ.withDensity fun t => ENNReal.ofReal t) = ∫ t, t / (x - t) ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [h0] with t ht
  rw [ENNReal.toReal_ofReal ht, smul_eq_mul, div_eq_mul_inv]

/-- The mass of `ρ` cannot reach beyond a value `f A₀` of the edge function. -/
private lemma exists_lt_measure_Ioi_eq_zero_of_productEdge_lt {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (L : ℕ) {c : ℕ → ℝ}
    (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {s A₀ : ℝ} (hs0 : 0 < s) (hs : ρ (Set.Ioi s) = 0) (hA : 0 < A₀)
    (hlt : (1 + A₀⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * A₀) < s) :
    ∃ a, 0 ≤ a ∧ a < s ∧ ρ (Set.Ioi a) = 0 := by
  have hsupp : ∀ᵐ t ∂ρ, t ∈ Set.Icc 0 s := by
    filter_upwards [h0, measure_eq_zero_iff_ae_notMem.1 hs] with t ht ht'
    exact ⟨ht, not_lt.1 ht'⟩
  obtain ⟨P, hP0, hPA, hP, hfP⟩ := exists_tendsto_productEdge h0 L hc h hs0 hsupp hA hlt
  have hPpos : ∀ ℓ ∈ Finset.range L, 0 < 1 + c ℓ * P := fun ℓ hℓ => by
    have := mul_nonneg (hc ℓ (Finset.mem_range.1 hℓ)) hP0.le
    linarith
  -- the derivative at `P` is negative, else `f P < f A₀ < s`
  have hd : (∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * P)) - (P * (1 + P))⁻¹ < 0 := by
    by_contra hd
    rcases hPA.lt_or_eq with hPA | rfl
    · have := productEdge_lt_of_nonneg_logDeriv L hc hP0 hPA (not_lt.1 hd)
      linarith
    · exact hlt.ne hfP
  -- the measure `t ρ(dt)`, whose transform is `∫ t / (x - t) ∂ρ`
  set ν := ρ.withDensity fun t => ENNReal.ofReal t with hν
  have hνt : ∀ x : ℝ, ∫ t, (x - t)⁻¹ ∂ν = ∫ t, t / (x - t) ∂ρ :=
    integral_inv_sub_withDensity_ofReal h0
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal
    (Integrable.of_bound (C := s) (by fun_prop) (by
      filter_upwards [hsupp] with t ht
      rw [Real.norm_of_nonneg ht.1]; exact ht.2)).hasFiniteIntegral
  set F : ℂ → ℂ := fun w => (1 + w⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + (c ℓ : ℂ) * w) with hF
  have hFd := hasStrictDerivAt_productEdge L (fun ℓ => (c ℓ : ℂ)) (z := (P : ℂ))
    (mod_cast hP0.ne') (mod_cast (by positivity : (1 + P : ℝ) ≠ 0))
    (fun ℓ hℓ => mod_cast (hPpos ℓ (Finset.mem_range.2 hℓ)).ne')
  have hF' : deriv F P ≠ 0 := by
    rw [hFd.hasDerivAt.deriv]
    have h1 : (1 + P⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * P) ≠ 0 := by rw [hfP]; exact hs0.ne'
    exact_mod_cast mul_ne_zero h1 hd.ne
  have hFan : AnalyticAt ℂ F P :=
    analyticAt_productEdge L (fun ℓ => (c ℓ : ℂ)) (mod_cast hP0.ne')
  obtain ⟨a, ha, hνa⟩ := exists_lt_measure_Ioi_eq_zero_of_deriv_ne_zero (ν := ν) (s := s) (P := P)
    (withDensity_absolutelyContinuous _ _ hs) hFan hF'
    (.of_forall fun z => by simp [hF, map_prod]) (by simpa only [hνt] using hP) (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : s < x)
      rw [hνt]
      simp only [hF]
      exact_mod_cast (productEdge_integral_div_sub h0 L hc h hsupp hx).2)
  refine ⟨max a 0, le_max_right _ _, max_lt ha hs0, ?_⟩
  rw [hν, withDensity_apply_eq_zero (by fun_prop)] at hνa
  refine measure_mono_null (fun t (ht : max a 0 < t) => ?_) hνa
  exact ⟨(ENNReal.ofReal_pos.2 ((le_max_right _ _).trans_lt ht)).ne',
    (le_max_left _ _).trans_lt ht⟩

/-- **The right edge of the limit law is at most every value of the edge function.** If the law
`ρ` of the product ensemble has bounded support, then it gives no mass above
`(1 + 1 / A) ∏ (1 + c ℓ * A)` for any `A > 0`. With
`exists_pos_productEdge_of_measure_Ioi_eq_zero`, the right edge is the infimum of this function,
Zavatone-Veth's (3.47). -/
theorem measure_Ioi_productEdge_eq_zero {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {R : ℝ} (hR : ρ (Set.Ioi R) = 0) {A : ℝ} (hA : 0 < A) :
    ρ (Set.Ioi ((1 + A⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * A))) = 0 := by
  set y := (1 + A⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * A) with hy
  set S : Set ℝ := {x | 0 ≤ x ∧ ρ (Set.Ioi x) = 0} with hS
  have hne : S.Nonempty := ⟨max R 0, le_max_right _ _,
    measure_mono_null (Set.Ioi_subset_Ioi (le_max_left _ _)) hR⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  set s := sInf S with hs
  -- the infimum is attained
  have hsS : ρ (Set.Ioi s) = 0 := by
    obtain ⟨u, hu, hus, huS⟩ := exists_seq_tendsto_sInf hne hbdd
    refine measure_mono_null (fun t (ht : s < t) => ?_)
      (measure_iUnion_null fun n => (huS n).2)
    obtain ⟨n, hn⟩ := (hus.eventually_lt_const ht).exists
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  refine measure_mono_null (Set.Ioi_subset_Ioi (not_lt.1 fun hlt => ?_)) hsS
  have hy0 : 0 < y := by
    refine mul_pos (by positivity) (Finset.prod_pos fun ℓ hℓ => ?_)
    have := mul_nonneg (hc ℓ (Finset.mem_range.1 hℓ)) hA.le
    linarith
  obtain ⟨a, ha0, has, ha⟩ := exists_lt_measure_Ioi_eq_zero_of_productEdge_lt h0 L hc h
    (hy0.trans hlt) hsS hA hlt
  exact has.not_ge (csInf_le hbdd ⟨ha0, ha⟩)

/-- **The right edge is the value of the edge function at its critical point**, thesis (3.47)
with (3.48). -/
theorem isLeast_productEdge {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) (L : ℕ) {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 ≤ c ℓ)
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, c ℓ * m < 1) →
      lam * m = (1 - m) * ∏ ℓ ∈ Finset.range L, (1 - c ℓ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {R : ℝ} (hR : ρ (Set.Ioi R) = 0) {A : ℝ} (hA : 0 < A)
    (hcrit : ∑ ℓ ∈ Finset.range L, c ℓ / (1 + c ℓ * A) = (A * (1 + A))⁻¹) :
    IsLeast {x | ρ (Set.Ioi x) = 0}
      ((1 + A⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * A)) := by
  refine ⟨measure_Ioi_productEdge_eq_zero h0 L hc h hR hA, fun x hx => ?_⟩
  refine le_of_forall_gt_imp_ge_of_dense fun y hy => ?_
  obtain ⟨B, hB, rfl⟩ := exists_pos_productEdge_of_measure_Ioi_eq_zero h0 L hc h hx hy
  have hd := sub_eq_zero.2 hcrit
  rcases lt_trichotomy B A with hlt | rfl | hlt
  · exact (productEdge_lt_of_nonpos_logDeriv L hc hB hlt hd.le).le
  · exact le_rfl
  · exact (productEdge_lt_of_nonneg_logDeriv L hc hA hlt hd.ge).le

/-- **The right edge for equal widths**, thesis (3.49) and (3.50): with `n₀ / n_ℓ → 1 / α` for
all `L ≥ 1` layers, `A = (√(4 L α + (L - 1)²) - (L - 1)) / (2 L)` and the edge is
`(α + A) / (α - (L - 1) A) * (1 + A / α) ^ L`. -/
theorem isLeast_productEdge_equalWidth {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (h0 : ∀ᵐ t ∂ρ, 0 ≤ t) {L : ℕ} (hL : L ≠ 0) {α A : ℝ} (hα : 0 < α)
    (hAdef : A = (√(4 * L * α + (L - 1) ^ 2) - (L - 1)) / (2 * L))
    (h : ∀ lam m : ℝ, 0 < lam → 0 ≤ m → (∀ ℓ < L, α⁻¹ * m < 1) →
      lam * m = (1 - m) * ∏ _ℓ ∈ Finset.range L, (1 - α⁻¹ * m) →
      ∫ t, (t + lam)⁻¹ ∂ρ = (1 - m) / lam)
    {R : ℝ} (hR : ρ (Set.Ioi R) = 0) :
    IsLeast {x | ρ (Set.Ioi x) = 0} ((α + A) / (α - (L - 1) * A) * (1 + A / α) ^ L) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hL
  have hsq : √(4 * L * α + (L - 1) ^ 2) ^ 2 = 4 * L * α + (L - 1) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hA : 0 < A := by
    rw [hAdef]
    refine div_pos (sub_pos.2 (Real.lt_sqrt_of_sq_lt ?_)) (by positivity)
    have : 0 < 4 * L * α := by positivity
    linarith
  -- the quadratic equation (3.49) solves
  have hquad : L * A ^ 2 + (L - 1) * A - α = 0 := by
    have e : 2 * L * A + (L - 1) = √(4 * L * α + (L - 1) ^ 2) := by
      rw [hAdef]; field_simp; ring
    have := congrArg (· ^ 2) e
    simp only [hsq] at this
    refine mul_left_cancel₀ (show (4 * L : ℝ) ≠ 0 by positivity) ?_
    linear_combination this
  have hden : α - (L - 1) * A = L * A ^ 2 := by linear_combination -hquad
  have e : (1 + A⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + α⁻¹ * A)
      = (α + A) / (α - (L - 1) * A) * (1 + A / α) ^ L := by
    rw [Finset.prod_const, Finset.card_range, inv_mul_eq_div, hden]
    congr 1
    have hL0 : (L : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination hquad
  rw [← e]
  refine isLeast_productEdge h0 L (fun _ _ => (inv_pos.2 hα).le) h hR hA ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : α + A ≠ 0 := by positivity
  field_simp
  linear_combination hquad

/-- **The edge of the limit spectrum of a product of Gaussian matrices.** The eigenvalue
distribution of `Yᵀ Y` converges weakly, in mean, to a probability measure on `[0, ∞)` with no
mass above any value `(1 + 1 / A) ∏ (1 + c ℓ * A)`, `A > 0`, and whose right edge is at least the
infimum of these values: it equals Zavatone-Veth's (3.47). -/
theorem exists_measure_productEdge_gaussianProduct (n : ℕ → ℕ → ℕ) (L : ℕ)
    {c : ℕ → ℝ} (hc : ∀ ℓ < L, 0 < c ℓ) (hn0 : Tendsto (fun k => n k 0) atTop atTop)
    (hratio : ∀ ℓ < L, Tendsto (fun k => (n k 0 : ℝ) / n k (ℓ + 1)) atTop (𝓝 (c ℓ)))
    (hpos : ∀ k, 0 < n k 0) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ, 0 ≤ x)
      ∧ (∀ f : ℝ → ℝ, Continuous f → ∀ C : ℝ, (∀ x, ‖f x‖ ≤ C) →
        Tendsto (fun k => ∫ X, ‖∫ x, f x ∂(TauCeti.Probability.empiricalFiniteMeasure
          (isHermitian_conjTranspose_mul_self (matrixProduct (n k) L X)).eigenvalues : Measure ℝ)
          - ∫ x, f x ∂ρ‖ ∂(Measure.pi fun ℓ : Fin L => Measure.pi fun _ : Fin (n k (ℓ + 1)) =>
            Measure.pi fun _ : Fin (n k ℓ) => gaussianReal 0 1)) atTop (𝓝 0))
      ∧ (∀ A : ℝ, 0 < A →
        ρ (Set.Ioi ((1 + A⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * A))) = 0)
      ∧ ∀ x y : ℝ, ρ (Set.Ioi x) = 0 → x < y →
        ∃ A : ℝ, 0 < A ∧ y = (1 + A⁻¹) * ∏ ℓ ∈ Finset.range L, (1 + c ℓ * A) := by
  obtain ⟨ρ, hρ, h0, h, hlim⟩ :=
    exists_measure_tendsto_eigenvalues_gaussianProduct n L hc hn0 hratio hpos
  have hc0 : ∀ ℓ < L, 0 ≤ c ℓ := fun ℓ hℓ => (hc ℓ hℓ).le
  obtain ⟨R, hR⟩ := exists_measure_Ioi_eq_zero_of_tendsto_eigenvalues_gaussianProduct n L hc hn0
    hratio hlim
  exact ⟨ρ, hρ, h0, hlim, fun A hA => measure_Ioi_productEdge_eq_zero h0 L hc0 h hR hA,
    fun x y hx hxy => exists_pos_productEdge_of_measure_Ioi_eq_zero h0 L hc0 h hx hxy⟩

end ProbabilityTheory
