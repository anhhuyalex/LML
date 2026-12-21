/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.FreeEntropyLimit
public import Mathlib.Probability.StrongLaw
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# The free-entropy limit for fixed fields, and almost sure convergence

Krzakala--Zdeborová, Section 2.3. The two bounds behind the replica-symmetric formula hold for
every fixed field, so the limit needs no probability: if the averages
`N⁻¹ ∑ᵢ log (2 cosh (β (hᵢ + m)))` converge to `Λ m` for every `m`, then
`N⁻¹ log Z_N → sup_m (Λ m - β m² / 2)`.

* `SpinGlasses.tendsto_inv_mul_log_rfimPartition_of_tendsto`: this deterministic statement.
* `SpinGlasses.ae_tendsto_inv_mul_log_rfimPartition`: almost sure convergence for pairwise
  independent, identically distributed, integrable fields on any probability space, by the strong
  law of large numbers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace SpinGlasses

variable {β : ℝ}

/-- **The free-entropy limit for fixed fields.** Let `β ≥ 0` and let `h N` be arbitrary fields on
`N` sites such that `N⁻¹ ∑ᵢ log (2 cosh (β (h N i + m))) → Λ m` for every `m`. Then
`N⁻¹ log Z_N (h N) → sup_m (Λ m - β m² / 2)`. -/
theorem tendsto_inv_mul_log_rfimPartition_of_tendsto (hβ : 0 ≤ β) (h : ∀ N : ℕ, Fin N → ℝ)
    {Λ : ℝ → ℝ}
    (hΛ : ∀ m, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ i, Real.log (2 * Real.cosh (β * (h N i + m))))
      atTop (𝓝 (Λ m))) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (rfimPartition β (h N))) atTop
      (𝓝 (⨆ m : ℝ, (Λ m - β * m ^ 2 / 2))) := by
  have hinv (c : ℝ) : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * c) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const c
  have lower (m : ℝ) : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * ∑ i, Real.log (2 * Real.cosh
      (β * (h N i + m))) - β * m ^ 2 / 2 ≤ (N : ℝ)⁻¹ * Real.log (rfimPartition β (h N)) :=
    (eventually_ne_atTop 0).mono fun N hN =>
      inv_mul_sum_log_two_mul_cosh_sub_le_inv_mul_log_rfimPartition hβ hN
  -- the cover of `[-1, 1]` by the single ball of radius `1` around `0` bounds the supremum
  have hbdd : BddAbove (Set.range fun m => Λ m - β * m ^ 2 / 2) := by
    refine ⟨β / 2 + Λ 0, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hlim := ((hinv (Real.log (Fintype.card Unit))).const_add (β * 1 ^ 2 / 2)).add (hΛ 0)
    refine (le_of_tendsto_of_tendsto ((hΛ m).sub_const _) hlim ?_).trans_eq (by ring)
    filter_upwards [lower m, eventually_gt_atTop 0] with N h1 hN
    exact h1.trans (inv_mul_log_rfimPartition_le hβ hN (fun _ : Unit => (0 : ℝ))
      (fun s hs => ⟨(), by simpa using abs_le.2 hs⟩) fun _ => by simp)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup ha
    filter_upwards [lower m, ((hΛ m).sub_const _).eventually_const_lt hm] with N h1 h2
    exact h2.trans_le h1
  · set S := ⨆ m : ℝ, (Λ m - β * m ^ 2 / 2)
    set η := (b - S) / 3 with hη
    have hη0 : 0 < η := by linarith
    obtain ⟨s, δ, hs, hδ⟩ := exists_finset_Icc_net_mul_sq_div_two_lt β hη0
    have hnet : ∀ᶠ N : ℕ in atTop, ∀ j : s, (N : ℝ)⁻¹ * ∑ i, Real.log (2 * Real.cosh
        (β * (h N i + j))) - β * (j : ℝ) ^ 2 / 2 ≤ S + η :=
      eventually_all.2 fun j => ((hΛ j).sub_const _).eventually_le_const
        (by linarith [le_ciSup hbdd (j : ℝ)])
    filter_upwards [hnet, (hinv (Real.log (Fintype.card s))).eventually_lt_const hη0,
      eventually_gt_atTop 0] with N h1 h2 hN
    have h3 := inv_mul_log_rfimPartition_le hβ hN (fun j : s => (j : ℝ)) hs h1
    linarith

/-- The map `m ↦ N⁻¹ ∑ᵢ log (2 cosh (β (hᵢ + m)))` is `|β|`-Lipschitz, for every field `h`. -/
theorem lipschitzWith_inv_mul_sum_log_two_mul_cosh (β : ℝ) {N : ℕ} (h : Fin N → ℝ) :
    LipschitzWith ‖β‖₊ fun m : ℝ =>
      (N : ℝ)⁻¹ * ∑ i, Real.log (2 * Real.cosh (β * (h i + m))) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hd (i : Fin N) : |Real.log (2 * Real.cosh (β * (h i + x))) -
      Real.log (2 * Real.cosh (β * (h i + y)))| ≤ |β| * |x - y| := by
    refine (Real.abs_log_two_mul_cosh_sub_le _ _).trans_eq ?_
    rw [← abs_mul]
    congr 1
    ring
  rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.2 N.cast_nonneg)]
  calc (N : ℝ)⁻¹ * |∑ i, (Real.log (2 * Real.cosh (β * (h i + x))) -
        Real.log (2 * Real.cosh (β * (h i + y))))|
      ≤ (N : ℝ)⁻¹ * (N * (|β| * |x - y|)) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hd i).trans_eq (by simp))
    _ ≤ |β| * |x - y| := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_left (by positivity) (inv_mul_le_one)

/-- **Almost sure convergence of the free entropy.** Let `β ≥ 0` and let `H 0, H 1, …` be pairwise
independent, identically distributed, integrable random fields on any measure space. Then almost
surely `N⁻¹ log Z_N (H 0, …, H (N - 1)) → sup_m (𝔼 log (2 cosh (β (H 0 + m))) - β m² / 2)`. -/
theorem ae_tendsto_inv_mul_log_rfimPartition {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : 0 ≤ β) {H : ℕ → Ω → ℝ} (hint : Integrable (H 0) P)
    (hindep : Pairwise (Function.onFun (fun X Y => X ⟂ᵢ[P] Y) H))
    (hident : ∀ i, IdentDistrib (H i) (H 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log (rfimPartition β fun i : Fin N => H i ω))
      atTop (𝓝 (⨆ m : ℝ, (∫ ω, Real.log (2 * Real.cosh (β * (H 0 ω + m))) ∂P -
        β * m ^ 2 / 2))) := by
  have hφ (m : ℝ) : Measurable fun x : ℝ => Real.log (2 * Real.cosh (β * (x + m))) :=
    (Real.continuous_log_two_mul_cosh.comp (by fun_prop)).measurable
  have hae : ∀ᵐ ω ∂P, ∀ q : ℚ, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ i : Fin N,
      Real.log (2 * Real.cosh (β * (H i ω + q)))) atTop
        (𝓝 (∫ ω, Real.log (2 * Real.cosh (β * (H 0 ω + q))) ∂P)) := by
    refine ae_all_iff.2 fun q => ?_
    have hL : Integrable (fun ω => Real.log (2 * Real.cosh (β * (H 0 ω + q)))) P := by
      simpa only [mul_add] using integrable_log_two_mul_cosh_add (hint.const_mul β) (β * q)
    filter_upwards [strong_law_ae (fun i ω => Real.log (2 * Real.cosh (β * (H i ω + q)))) hL
      (fun i j hij => (hindep hij).comp (hφ q) (hφ q)) fun i => (hident i).comp (hφ q)] with ω hω
    simpa only [smul_eq_mul, ← Fin.sum_univ_eq_sum_range
      (fun i => Real.log (2 * Real.cosh (β * (H i ω + q))))] using hω
  have hcont : Continuous fun m : ℝ => ∫ ω, Real.log (2 * Real.cosh (β * (H 0 ω + m))) ∂P := by
    have h1 : Continuous fun y : ℝ => ∫ ω, Real.log (2 * Real.cosh (β * H 0 ω + y)) ∂P :=
      continuous_iff_continuousAt.2 fun y =>
        (hasDerivAt_integral_log_two_mul_cosh_add (hint.const_mul β) y).continuousAt
    simp only [mul_add]
    exact h1.comp (continuous_const_mul β)
  filter_upwards [hae] with ω hω
  refine tendsto_inv_mul_log_rfimPartition_of_tendsto hβ (fun N i => H i ω) fun m => ?_
  have hclosed := (LipschitzWith.uniformEquicontinuous _ ‖β‖₊ fun N : ℕ =>
    lipschitzWith_inv_mul_sum_log_two_mul_cosh β fun i : Fin N =>
      H i ω).equicontinuous.isClosed_setOfPred_tendsto (l := atTop) hcont
  exact hclosed.closure_subset_iff.2 (Set.range_subset_iff.2 hω)
    (Rat.denseRange_cast (𝕜 := ℝ) m)

end SpinGlasses
