/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# The strong law, uniformly over an equi-Lipschitz family

For pairwise independent, identically distributed `Y 0, Y 1, …` and functions `f t`, indexed by a
separable pseudometric space, such that `t ↦ f t x` is `e x`-Lipschitz with `e` integrable, almost
surely `N⁻¹ ∑ᵢ f t (Y i) → 𝔼 f t (Y 0)` for every parameter `t` at once, and the convergence holds
along any sequence of parameters in a compact set.

## Main results

* `tendsto_sub_of_tendsto_of_dist_le`: pointwise convergence of eventually equi-Lipschitz functions
  holds along moving arguments in a compact set.
* `ProbabilityTheory.ae_forall_tendsto_inv_smul_sum_of_dist_le`
* `ProbabilityTheory.ae_forall_isCompact_tendsto_inv_smul_sum_sub`

## References

* N. Etemadi, *An elementary proof of the strong law of large numbers*, 1981.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped NNReal

/-- If `F n t → Φ t` for every `t`, with `F n` Lipschitz with a convergent constant and `Φ`
continuous, then `F n (t n) - Φ (t n) → 0` for every sequence `t` in a compact set. -/
theorem tendsto_sub_of_tendsto_of_dist_le {T F : Type*} [PseudoMetricSpace T]
    [SeminormedAddCommGroup F] {Fn : ℕ → T → F} {Φ : T → F} {C : ℕ → ℝ} {c : ℝ}
    (hC : Tendsto C atTop (𝓝 c)) (hF : ∀ n t t', ‖Fn n t - Fn n t'‖ ≤ C n * dist t t')
    (h : ∀ t, Tendsto (fun n => Fn n t) atTop (𝓝 (Φ t))) (hΦ : Continuous Φ) {K : Set T}
    (hK : IsCompact K) {t : ℕ → T} (ht : ∀ n, t n ∈ K) :
    Tendsto (fun n => Fn n (t n) - Φ (t n)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨a, -, φ, hφ, hta⟩ := hK.tendsto_subseq fun n => ht (ns n)
  refine ⟨φ, ?_⟩
  have hidx := hns.comp hφ.tendsto_atTop
  have hdist : Tendsto (fun n => dist (t (ns (φ n))) a) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hta
  have h0 : Tendsto (fun n => Fn (ns (φ n)) (t (ns (φ n))) - Fn (ns (φ n)) a) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => hF _ _ _) ?_
    simpa only [mul_zero, Function.comp_def] using (hC.comp hidx).mul hdist
  have h1 := (h0.add ((h a).comp hidx)).sub ((hΦ.tendsto a).comp hta)
  rw [zero_add, sub_self] at h1
  exact h1.congr fun n => by simp only [Function.comp_apply, sub_add_cancel]

namespace ProbabilityTheory

variable {Ω S T F : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [PseudoMetricSpace T]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Measure Ω} {Y : ℕ → Ω → S} {f : T → S → F}
  {e : S → ℝ}

omit [MeasurableSpace Ω] [MeasurableSpace S] in
private theorem norm_inv_smul_sum_sub_le (hL : ∀ x t t', ‖f t x - f t' x‖ ≤ e x * dist t t')
    (ω : Ω) (N : ℕ) (t t' : T) :
    ‖(N : ℝ)⁻¹ • ∑ i ∈ range N, f t (Y i ω) - (N : ℝ)⁻¹ • ∑ i ∈ range N, f t' (Y i ω)‖ ≤
      ((N : ℝ)⁻¹ * ∑ i ∈ range N, e (Y i ω)) * dist t t' := by
  rw [← smul_sub, ← sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
    sum_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun i _ => hL _ _ _) (by positivity)

variable [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [IsProbabilityMeasure P]
  [TopologicalSpace.SeparableSpace T]

omit [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] [IsProbabilityMeasure P]
  [TopologicalSpace.SeparableSpace T] [MeasurableSpace S] in
private theorem continuous_integral_of_dist_le
    (hL : ∀ x t t', ‖f t x - f t' x‖ ≤ e x * dist t t')
    (hei : Integrable (fun ω => e (Y 0 ω)) P) (hint : ∀ t, Integrable (fun ω => f t (Y 0 ω)) P) :
    Continuous fun t => ∫ ω, f t (Y 0 ω) ∂P := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (∫ ω, e (Y 0 ω) ∂P))
    fun t t' => ?_).continuous
  rw [dist_eq_norm, ← integral_sub (hint t) (hint t')]
  refine (norm_integral_le_of_norm_le (hei.mul_const _) (.of_forall fun ω => hL _ _ _)).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg

omit [IsProbabilityMeasure P] in
/-- **The strong law of large numbers, simultaneously for all parameters** of a family that is
Lipschitz in the parameter with an integrable constant. -/
theorem ae_forall_tendsto_inv_smul_sum_of_dist_le
    (hindep : Pairwise (Function.onFun (fun X X' => X ⟂ᵢ[P] X') Y))
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hf : ∀ t, Measurable (f t))
    (hL : ∀ x t t', ‖f t x - f t' x‖ ≤ e x * dist t t') (he : Measurable e)
    (hei : Integrable (fun ω => e (Y 0 ω)) P) (hint : ∀ t, Integrable (fun ω => f t (Y 0 ω)) P) :
    ∀ᵐ ω ∂P, ∀ t, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ i ∈ range N, f t (Y i ω)) atTop
      (𝓝 (∫ ω, f t (Y 0 ω) ∂P)) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense T
  have hae : ∀ᵐ ω ∂P, ∀ t ∈ D, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ i ∈ range N, f t (Y i ω))
      atTop (𝓝 (∫ ω, f t (Y 0 ω) ∂P)) :=
    (ae_ball_iff hDc).2 fun t _ => strong_law_ae (fun i ω => f t (Y i ω)) (hint t)
      (fun i j hij => (hindep hij).comp (hf t) (hf t)) fun i => (hident i).comp (hf t)
  have hae_e := strong_law_ae (fun i ω => e (Y i ω)) hei
    (fun i j hij => (hindep hij).comp he he) fun i => (hident i).comp he
  have hcont := continuous_integral_of_dist_le hL hei hint
  filter_upwards [hae, hae_e] with ω hω hω' t
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set C := |∫ ω, e (Y 0 ω) ∂P| + 1 with hC
  have hC0 : 0 < C := by positivity
  have hnhds : ∀ᶠ d in 𝓝 t, C * dist t d < ε / 3 ∧
      ‖∫ ω, f d (Y 0 ω) ∂P - ∫ ω, f t (Y 0 ω) ∂P‖ < ε / 3 := by
    refine .and ?_ ?_
    · have h : Tendsto (fun d => C * dist t d) (𝓝 t) (𝓝 (C * dist t t)) :=
        ((continuous_const.dist continuous_id).const_mul C).tendsto t
      rw [dist_self, mul_zero] at h
      exact h.eventually_lt_const (by positivity)
    · exact (tendsto_iff_norm_sub_tendsto_zero.1 (hcont.tendsto t)).eventually_lt_const
        (by positivity)
  obtain ⟨d, ⟨hd1, hd2⟩, hdD⟩ := mem_closure_iff_nhds.1 (hDd t) _ hnhds
  have hev : ∀ᶠ N : ℕ in atTop, (N : ℝ)⁻¹ * ∑ i ∈ range N, e (Y i ω) < C := by
    simp only [smul_eq_mul] at hω'
    exact hω'.eventually_lt_const (lt_of_le_of_lt (le_abs_self _) (lt_add_one _))
  have hevd := (tendsto_iff_norm_sub_tendsto_zero.1 (hω d hdD)).eventually_lt_const
    (show (0 : ℝ) < ε / 3 by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hev.and hevd)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  have h3 := (norm_inv_smul_sum_sub_le (Y := Y) hL ω N t d).trans
    (mul_le_mul_of_nonneg_right h1.le dist_nonneg)
  rw [dist_eq_norm]
  set a := (N : ℝ)⁻¹ • ∑ i ∈ range N, f t (Y i ω)
  set b := (N : ℝ)⁻¹ • ∑ i ∈ range N, f d (Y i ω)
  set x := ∫ ω, f d (Y 0 ω) ∂P
  set y := ∫ ω, f t (Y 0 ω) ∂P
  calc ‖a - y‖ = ‖(a - b) + (b - x) + (x - y)‖ := by congr 1; abel
    _ ≤ ‖a - b‖ + ‖b - x‖ + ‖x - y‖ := norm_add₃_le
    _ < ε := by linarith

omit [IsProbabilityMeasure P] in
/-- **The uniform strong law**: almost surely, the empirical averages are close to the expectation
along every sequence of parameters in a compact set. -/
theorem ae_forall_isCompact_tendsto_inv_smul_sum_sub
    (hindep : Pairwise (Function.onFun (fun X X' => X ⟂ᵢ[P] X') Y))
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (hf : ∀ t, Measurable (f t))
    (hL : ∀ x t t', ‖f t x - f t' x‖ ≤ e x * dist t t') (he : Measurable e)
    (hei : Integrable (fun ω => e (Y 0 ω)) P) (hint : ∀ t, Integrable (fun ω => f t (Y 0 ω)) P) :
    ∀ᵐ ω ∂P, ∀ K : Set T, IsCompact K → ∀ t : ℕ → T, (∀ n, t n ∈ K) →
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ i ∈ range N, f (t N) (Y i ω) - ∫ ω, f (t N) (Y 0 ω) ∂P)
        atTop (𝓝 0) := by
  have hae_e := strong_law_ae (fun i ω => e (Y i ω)) hei
    (fun i j hij => (hindep hij).comp he he) fun i => (hident i).comp he
  filter_upwards [ae_forall_tendsto_inv_smul_sum_of_dist_le hindep hident hf hL he hei hint,
    hae_e] with ω hω hω' K hK t ht
  exact tendsto_sub_of_tendsto_of_dist_le
    (Fn := fun N s => (N : ℝ)⁻¹ • ∑ i ∈ range N, f s (Y i ω)) hω'
    (fun N s s' => norm_inv_smul_sum_sub_le hL ω N s s') hω
    (continuous_integral_of_dist_le hL hei hint) hK ht

end ProbabilityTheory
