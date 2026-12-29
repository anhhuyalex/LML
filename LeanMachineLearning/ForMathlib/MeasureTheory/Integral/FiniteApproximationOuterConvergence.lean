/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.MeasureTheory.Integral.OuterIntegral.WeakConvergence
public import TauCeti.MeasureTheory.Measure.BoundedFn.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormSubLe
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Convergence of random bounded functions from finite approximations

Let `X i` be random elements of the space `ℓ^∞(T)` of bounded functions on a set `T`, not
necessarily measurable as such. Suppose that their values at finitely many points converge in
distribution to those of a law `L` on `ℓ^∞(T)`, with bounded second moments, and that both `X i`
and `L` are approximated, uniformly over `T` and in mean, by their values at finitely many points.
Then `E H(X i)` converges to `∫ H dL` for every Lipschitz functional `H` on `ℓ^∞(T)`, bounded or
not, where `E` is the outer expectation. In particular `X i` converges weakly to `L`.

## Main results

* `MeasureTheory.abs_outerIntegral_sub_integral_le`: an outer integral differs from an integral by
  at most the integral of a bound for the difference.
* `MeasureTheory.lipschitzWith_ofCoeffs`: a Lipschitz criterion for maps to `ℓ^∞(T)`.
* `MeasureTheory.tendsto_outerIntegral_comp_of_marginal`: convergence for Lipschitz functionals.
* `MeasureTheory.tendstoInOuterDistribution_of_marginal`: weak convergence in `ℓ^∞(T)`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.11.
-/

public section

open Filter TauCeti Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-- The outer integral of a function differs from the integral of a measurable function by at most
the integral of a measurable bound for the difference. -/
theorem abs_outerIntegral_sub_integral_le {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f g D : α → ℝ} (hgm : Measurable g) (hg : Integrable g μ) (hDm : Measurable D)
    (hD : Integrable D μ) (h : ∀ x, |f x - g x| ≤ D x) :
    |outerIntegral μ f - ∫ x, g x ∂μ| ≤ ∫ x, D x ∂μ := by
  rw [← outerIntegral_eq_integral_of_measurable hgm hg]
  refine (abs_outerIntegral_sub_le ⟨g + D, hgm.add hDm, hg.add hD, fun x => ?_⟩
    ⟨g - D, hgm.sub hDm, hg.sub hD, fun x => ?_⟩ ⟨g, hgm, hg, le_rfl⟩ ⟨g, hgm, hg, le_rfl⟩).trans
      (outerIntegral_le_integral hDm hD h
        ⟨0, integrable_zero _ _ _, .of_forall fun x => abs_nonneg _⟩)
  · rw [Pi.add_apply]
    linarith [(abs_le.1 (h x)).2]
  · rw [Pi.sub_apply]
    linarith [(abs_le.1 (h x)).1]

/-- A family of bounded functions which depends on a parameter in a Lipschitz way at each point,
with a common constant, is Lipschitz as a map to `ℓ^∞(T)`. -/
theorem lipschitzWith_ofCoeffs {E T : Type*} [PseudoMetricSpace E] {K : ℝ≥0} {a : E → T → ℝ}
    (hm : ∀ v, Memℓp (a v) ∞) (h : ∀ v w s, |a v s - a w s| ≤ K * dist v w) :
    LipschitzWith K fun v => (lp.ofCoeffs ∞ (a v) : BoundedFn T) :=
  .of_dist_le_mul fun v w => by
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le (mul_nonneg K.coe_nonneg dist_nonneg) fun s => ?_
    rw [FunLike.coe_sub, Pi.sub_apply, lp.ofCoeffs_apply (hm v), lp.ofCoeffs_apply (hm w)]
    exact h v w s

variable {ι T : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {X : ∀ i, Ω i → BoundedFn T} {l : Filter ι} {L : Measure (BoundedFn T)}

/-- The function on `T` which takes the value `v (p s)` at `s` depends on the vector `v` in a
Lipschitz way. -/
private lemma exists_lipschitz_extension {m : ℕ} (p : T → Fin m) :
    ∃ ψ : EuclideanSpace ℝ (Fin m) → BoundedFn T, LipschitzWith 1 ψ ∧ ∀ v s, ψ v s = v (p s) := by
  have hmem (v : EuclideanSpace ℝ (Fin m)) : Memℓp (fun s => v (p s)) ∞ :=
    memℓp_infty ⟨‖v‖, Set.forall_mem_range.2 fun s => PiLp.norm_apply_le v (p s)⟩
  refine ⟨_, lipschitzWith_ofCoeffs hmem fun v w s => ?_, fun v s => lp.ofCoeffs_apply (hmem v) s⟩
  rw [NNReal.coe_one, one_mul, dist_eq_norm]
  exact PiLp.norm_apply_le (v - w) (p s)

private lemma measurable_marginal {α : Type*} [MeasurableSpace α] {Y : α → BoundedFn T}
    (hY : ∀ s, Measurable fun ω => Y ω s) {m : ℕ} (t : Fin m → T) :
    Measurable fun ω => BoundedFn.marginal t (Y ω) := by
  simp only [BoundedFn.marginal_apply]
  exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun a => hY (t a))

/-- The second moments of a Lipschitz function of the marginals stay bounded. -/
private lemma exists_eLpNorm_comp_marginal_le [∀ i, IsProbabilityMeasure (μ i)]
    (hX : ∀ i s, Measurable fun ω => X i ω s)
    (hmom : ∀ s, ∃ M : ℝ≥0, ∀ᶠ i in l, eLpNorm (fun ω => X i ω s) 2 (μ i) ≤ M) {m : ℕ}
    (t : Fin m → T) {G : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ≥0} (hG : LipschitzWith K G) :
    ∃ M : ℝ≥0, ∀ᶠ i in l,
      eLpNorm (G ∘ fun ω => BoundedFn.marginal t (X i ω)) (.ofReal 2) (μ i) ≤ M := by
  choose M hM using hmom
  refine ⟨‖G 0‖₊ + K * ∑ a, M (t a), ?_⟩
  filter_upwards [eventually_all.2 fun a => hM (t a)] with i hi
  have hpt (ω) : ‖G (BoundedFn.marginal t (X i ω))‖ ≤ ‖G 0‖ + K * ∑ a, ‖X i ω (t a)‖ := by
    have h := hG.dist_le_mul (BoundedFn.marginal t (X i ω)) 0
    rw [dist_zero_right] at h
    have hn : ‖BoundedFn.marginal t (X i ω)‖ ≤ ∑ a, ‖X i ω (t a)‖ := by
      rw [BoundedFn.marginal_apply, EuclideanSpace.norm_eq]
      exact Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun a _ => norm_nonneg _,
        Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => norm_nonneg _⟩
    calc ‖G (BoundedFn.marginal t (X i ω))‖
        ≤ ‖G 0‖ + dist (G (BoundedFn.marginal t (X i ω))) (G 0) := by
          rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' _ _
      _ ≤ _ := by gcongr; exact h.trans (by gcongr)
  rw [ENNReal.ofReal_ofNat]
  calc eLpNorm (G ∘ fun ω => BoundedFn.marginal t (X i ω)) 2 (μ i)
      ≤ eLpNorm ((fun _ => ‖G 0‖) + (K : ℝ) • ∑ a, fun ω => ‖X i ω (t a)‖) 2 (μ i) :=
        eLpNorm_mono_real (hG.continuous.measurable.comp
          (measurable_marginal (hX i) t)).aestronglyMeasurable fun ω => by simpa using hpt ω
    _ ≤ eLpNorm (fun _ => ‖G 0‖) 2 (μ i) +
          eLpNorm ((K : ℝ) • ∑ a, fun ω => ‖X i ω (t a)‖) 2 (μ i) :=
        eLpNorm_add_le one_le_two
    _ ≤ ‖G 0‖₊ + K * ∑ a, (M (t a) : ℝ≥0∞) := by
        rw [eLpNorm_const_smul, eLpNorm_const _ two_ne_zero (NeZero.ne _), measure_univ]
        gcongr
        · simp
        · simp
        · refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun a _ => ?_)
          rw [eLpNorm_norm _ (hX i (t a)).aestronglyMeasurable]
          exact hi a
    _ = _ := by push_cast; rfl

/-- **Convergence of Lipschitz functionals from finite approximations** (van Handel,
Problem 7.11(e), in general form). -/
theorem tendsto_outerIntegral_comp_of_marginal [∀ i, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure L] (hX : ∀ i s, Measurable fun ω => X i ω s)
    (hmarg : ∀ (m : ℕ) (t : Fin m → T), TendstoInOuterDistribution
      (fun i ω => BoundedFn.marginal t (X i ω)) l (L.map (BoundedFn.marginal t)) μ)
    (hmom : ∀ s, ∃ M : ℝ≥0, ∀ᶠ i in l, eLpNorm (fun ω => X i ω s) 2 (μ i) ≤ M)
    (happrox : ∀ ε > 0, ∃ (m : ℕ) (t : Fin m → T) (p : T → Fin m),
      (∀ᶠ i in l, ∃ D : Ω i → ℝ, Measurable D ∧ Integrable D (μ i) ∧ ∫ ω, D ω ∂μ i ≤ ε ∧
        ∀ ω s, |X i ω s - X i ω (t (p s))| ≤ D ω) ∧
      ∃ D : BoundedFn T → ℝ, Integrable D L ∧ ∫ y, D y ∂L ≤ ε ∧
        ∀ᵐ y ∂L, ∀ s, |y s - y (t (p s))| ≤ D y)
    {H : BoundedFn T → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H) :
    Tendsto (fun i => outerIntegral (μ i) fun ω => H (X i ω)) l (𝓝 (∫ y, H y ∂L)) := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨s₀⟩⟩
  · have hc (y : BoundedFn T) : H y = H 0 := congrArg H (Subsingleton.elim _ _)
    simp only [hc, outerIntegral_const, integral_const, probReal_univ, one_smul, mul_one]
    exact tendsto_const_nhds
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨η, hη, hKη⟩ := exists_pos_mul_lt (show 0 < ε / 3 by positivity) (K : ℝ)
  obtain ⟨m, t, p, hXD, D, hDi, hDε, hD⟩ := happrox η hη
  obtain ⟨ψ, hψ, hψa⟩ := exists_lipschitz_extension p
  have hG : LipschitzWith K (H ∘ ψ) := by simpa using hH.comp hψ
  -- the functional of the finite approximation differs little from the functional
  have hdist (y : BoundedFn T) {c : ℝ} (h : ∀ s, |y s - y (t (p s))| ≤ c) :
      |H y - H (ψ (BoundedFn.marginal t y))| ≤ K * c := by
    have hc : 0 ≤ c := (abs_nonneg _).trans (h s₀)
    refine (hH.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le hc fun s => ?_
    rw [FunLike.coe_sub, Pi.sub_apply, hψa, BoundedFn.marginal_apply]
    exact h s
  obtain ⟨M, hM⟩ := exists_eLpNorm_comp_marginal_le hX hmom t hG
  have hmeas (i) := measurable_marginal (hX i) t
  have hmap := (BoundedFn.marginal t).continuous.measurable
  have hlim := ((tendstoInOuterDistribution_iff_tendstoInDistribution
    fun i => (hmeas i).aemeasurable).1 (hmarg m t)).tendsto_integral_comp_of_bound
      hG.continuous one_lt_two hM
  simp only [id_eq] at hlim
  rw [integral_map hmap.aemeasurable hG.continuous.aestronglyMeasurable] at hlim
  have hLdiff : |∫ y, H y ∂L - ∫ y, (H ∘ ψ) (BoundedFn.marginal t y) ∂L| ≤ K * η := by
    refine (norm_integral_sub_integral_le_of_ae_norm_sub_le
      hH.continuous.measurable.aestronglyMeasurable
      (hG.continuous.measurable.comp hmap).aestronglyMeasurable (hDi.const_mul K)
        (hD.mono fun y hy => hdist y hy)).trans ?_
    rw [integral_const_mul]
    gcongr
  filter_upwards [hXD, hM, Metric.tendsto_nhds.1 hlim (ε / 3) (by positivity)] with i hi hMi hli
  obtain ⟨D', hDm', hDi', hDε', hD'⟩ := hi
  -- the functional of the finite approximation is integrable
  let Q (ω : Ω i) : ℝ := (H ∘ ψ) (BoundedFn.marginal t (X i ω))
  have hQm : Measurable Q := hG.continuous.measurable.comp (hmeas i)
  have hQi : Integrable Q (μ i) :=
    MemLp.integrable (q := .ofReal 2) (by simp)
      ((memLp_iff_eLpNorm_of_ne_zero (by simp)).2 (hMi.trans_lt ENNReal.coe_lt_top))
  have hout := abs_outerIntegral_sub_integral_le hQm hQi (hDm'.const_mul (K : ℝ))
    (hDi'.const_mul _) fun ω => hdist (X i ω) (hD' ω)
  rw [integral_const_mul] at hout
  have hK' := mul_le_mul_of_nonneg_left hDε' K.coe_nonneg
  rw [Real.dist_eq, abs_lt] at hli ⊢
  have h1 := abs_le.1 hout
  have h2 := abs_le.1 hLdiff
  simp only [Q, Function.comp_apply] at hli h1 h2
  constructor <;> linarith

/-- **Weak convergence in `ℓ^∞(T)` from finite approximations.** Under the hypotheses of
`MeasureTheory.tendsto_outerIntegral_comp_of_marginal`, the random bounded functions converge weakly
to `L`. -/
theorem tendstoInOuterDistribution_of_marginal [∀ i, IsProbabilityMeasure (μ i)]
    [IsProbabilityMeasure L] (hX : ∀ i s, Measurable fun ω => X i ω s)
    (hmarg : ∀ (m : ℕ) (t : Fin m → T), TendstoInOuterDistribution
      (fun i ω => BoundedFn.marginal t (X i ω)) l (L.map (BoundedFn.marginal t)) μ)
    (hmom : ∀ s, ∃ M : ℝ≥0, ∀ᶠ i in l, eLpNorm (fun ω => X i ω s) 2 (μ i) ≤ M)
    (happrox : ∀ ε > 0, ∃ (m : ℕ) (t : Fin m → T) (p : T → Fin m),
      (∀ᶠ i in l, ∃ D : Ω i → ℝ, Measurable D ∧ Integrable D (μ i) ∧ ∫ ω, D ω ∂μ i ≤ ε ∧
        ∀ ω s, |X i ω s - X i ω (t (p s))| ≤ D ω) ∧
      ∃ D : BoundedFn T → ℝ, Integrable D L ∧ ∫ y, D y ∂L ≤ ε ∧
        ∀ᵐ y ∂L, ∀ s, |y s - y (t (p s))| ≤ D y) :
    TendstoInOuterDistribution X l L μ :=
  tendstoInOuterDistribution_iff_forall_lipschitz.2 fun _ ⟨_, hK⟩ =>
    tendsto_outerIntegral_comp_of_marginal hX hmarg hmom happrox hK

end MeasureTheory
