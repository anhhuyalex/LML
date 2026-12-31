/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathContinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula

/-!
# Perturbations of the variational problem over monotone paths

Let `V` be a functional of monotone paths that is continuous for convergence almost everywhere, and
let `P` be the minimum of `V + S`, where `S` is the Ising entropy. Suppose that `V` is replaced by
`V + c + s κ` up to an error `o(s)`, where `c` is a constant, `κ` is a continuous functional, and
`s → 0` with `s > 0`. Then the minimum changes by `c + s κ(p) + o(s)`, where `p` is a minimizer of
`V + S` with the least value of `κ`. So the first-order change of the minimum is determined by the
minimizers of the unperturbed problem, which need not be unique. For a jointly continuous function
on a compact set this is `hasDerivWithinAt_Ioi_sSup_image`. Here the entropy is only lower
semicontinuous and can be infinite.

## Main results

* `SpinGlasses.IsPathContinuous.exists_isMinimizer_tendsto_sub_div`: the first-order change of the
  minimum.
* `SpinGlasses.IsPathContinuous.hasDerivAt_iInf_of_forall_eq`: the minimum is differentiable in a
  parameter, if the first-order term has the same value at all minimizers.
* `SpinGlasses.IsPathContinuous.isCompact_image_isMinimizer`: the set of minimizers is compact.
* `SpinGlasses.isPathContinuous_integral_comp`: the integral of a continuous function of the path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics

namespace SpinGlasses

/-- The integral of a function `K` of the path is continuous along monotone paths with values in
`[0, T]`, if `K` is continuous on `[0, T]`. -/
theorem isPathContinuous_integral_comp {K : ℝ → ℝ} {T : ℝ} (hK : ContinuousOn K (Icc 0 T)) :
    IsPathContinuous T fun p => ∫ s in (0 : ℝ)..1, K (p s) := by
  intro q p hq hp hlim
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hmem {p : ℝ → ℝ} (hp : IsMonotonePath T p) :
      ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), p s ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioo).mono hp.mem_Icc
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hq n).aestronglyMeasurable_comp hK)
    (integrable_const C) (fun n => (hmem (hq n)).mono fun s hs => hC _ hs) ?_
  filter_upwards [hlim, hmem hp, ae_all_iff.2 fun n => hmem (hq n)] with s h1 h2 h3
  exact (hK _ h2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, .of_forall h3⟩)

namespace IsPathContinuous

variable {T P₀ : ℝ} {V κ : (ℝ → ℝ) → ℝ}

/-- **The set of minimizers is compact.** Let `G` be a function of the path with values in a
metrizable space, which is continuous for convergence almost everywhere. Then the image under `G` of
the set of all minimizers of `V + S` is compact. -/
theorem isCompact_image_isMinimizer (hV : IsPathContinuous T V)
    (hP : (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath T q), (V q : EReal) + isingEntropy q) = P₀)
    {X : Type*} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] {G : (ℝ → ℝ) → X}
    (hG : ∀ {q : ℕ → ℝ → ℝ} {p : ℝ → ℝ}, (∀ n, IsMonotonePath T (q n)) → IsMonotonePath T p →
      (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => q n s) atTop (𝓝 (p s))) →
        Tendsto (fun n => G (q n)) atTop (𝓝 (G p))) :
    IsCompact (G '' {p | IsMonotonePath T p ∧ (V p : EReal) + isingEntropy p = P₀}) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  refine IsSeqCompact.isCompact fun x hx => ?_
  choose q hq hqx using hx
  obtain ⟨φ, p, hφ, hp, hlim⟩ := exists_subseq_isMonotonePath_tendsto fun n => (hq n).1
  have hlim := (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono hlim
  refine ⟨G p, ⟨p, ⟨hp, le_antisymm ?_ (hP ▸ iInf₂_le p hp)⟩, rfl⟩, φ, hφ, ?_⟩
  · exact hV.add_isingEntropy_le_of_ae_tendsto (fun n => (hq (φ n)).1) hp hlim
      (c := fun _ => P₀) tendsto_const_nhds (.of_forall fun n => (hq (φ n)).2.le)
  · simpa only [Function.comp_def, ← hqx] using hG (fun n => (hq (φ n)).1) hp hlim

/-- Among the minimizers of `V + S`, there is one with the least value of `κ`. -/
theorem exists_isMinimizer_forall_le (hV : IsPathContinuous T V) (hκ : IsPathContinuous T κ)
    (hP : (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath T q), (V q : EReal) + isingEntropy q) = P₀) :
    ∃ p, IsMonotonePath T p ∧ (V p : EReal) + isingEntropy p = P₀ ∧
      ∀ p', IsMonotonePath T p' → (V p' : EReal) + isingEntropy p' = P₀ → κ p ≤ κ p' := by
  obtain ⟨p₀, hp₀⟩ := hV.exists_isMonotonePath_eq hP
  obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ :=
    (hV.isCompact_image_isMinimizer hP (G := κ) fun hq hp h => hκ hq hp h).exists_isLeast
      ⟨_, p₀, hp₀, rfl⟩
  exact ⟨p, hp.1, hp.2, fun p' hp' h' => h ⟨p', ⟨hp', h'⟩, rfl⟩⟩

variable {ι : Type*} {l : Filter ι} {W : ι → (ℝ → ℝ) → ℝ} {P c s r : ι → ℝ}

/-- If a sequence of paths has `V + S ≤ P₀ + o(1)` up to a term `s (κ₀ - κ)` with `s → 0`, then `κ`
at the paths is eventually at least the least value `κ₀` at the minimizers, up to any `η > 0`. -/
private theorem eventually_lt_of_forall_le (hV : IsPathContinuous T V)
    (hκ : IsPathContinuous T κ)
    (hP : (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath T q), (V q : EReal) + isingEntropy q) = P₀)
    [l.IsCountablyGenerated] {κ₀ : ℝ}
    (hmin : ∀ p, IsMonotonePath T p → (V p : EReal) + isingEntropy p = P₀ → κ₀ ≤ κ p)
    {q : ι → ℝ → ℝ} (hq : ∀ i, IsMonotonePath T (q i)) (hs : Tendsto s l (𝓝 0))
    (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ i in l, (V (q i) : EReal) + isingEntropy (q i) ≤
      ((P₀ + s i * (κ₀ - κ (q i)) + r i : ℝ) : EReal)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, κ₀ - η < κ (q i) := by
  by_contra hne
  obtain ⟨i, hi, hiκ⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hne).and_eventually h)
  obtain ⟨φ, p, hφ, hp, hlim⟩ := exists_subseq_isMonotonePath_tendsto fun n => hq (i n)
  have hlim := (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono hlim
  have hiφ := hi.comp hφ.tendsto_atTop
  have h1 := hκ (fun n => hq (i (φ n))) hp hlim
  have h2 : (V p : EReal) + isingEntropy p = P₀ := by
    refine le_antisymm (hV.add_isingEntropy_le_of_ae_tendsto (fun n => hq (i (φ n))) hp hlim ?_
      (.of_forall fun n => (hiκ (φ n)).2)) (hP ▸ iInf₂_le p hp)
    simpa using (((hs.comp hiφ).mul (h1.const_sub κ₀)).const_add P₀).add (hr.comp hiφ)
  have h3 := le_of_tendsto' h1 fun n => not_lt.1 (hiκ (φ n)).1
  linarith [hmin p hp h2]

/-- If `U + S(q)` is at most a real number, then the entropy `S(q)` is a real number. -/
private theorem exists_isingEntropy_eq_coe {U R : ℝ} {q : ℝ → ℝ}
    (hR : (U : EReal) + isingEntropy q ≤ R) : ∃ S : ℝ, isingEntropy q = S ∧ U + S ≤ R := by
  have ht : isingEntropy q ≠ ⊤ := fun ht => by
    rw [ht, EReal.coe_add_top, top_le_iff] at hR
    exact EReal.coe_ne_top _ hR
  lift isingEntropy q to ℝ using ⟨ht, (EReal.bot_lt_zero.trans_le (isingEntropy_nonneg _)).ne'⟩
    with S
  exact ⟨S, rfl, by exact_mod_cast hR⟩

/-- **The first-order change of the minimum.** Let `V` and `κ` be continuous along monotone paths,
and let `P₀` be the infimum of `V + S`. Let `P i` be the infimum of `W i + S`, where
`W i = V + c i + s i κ` up to an error `r i`, uniformly in the path, with `s i > 0`, `s i → 0` and
`r i / s i → 0`. Then `V + S` has a minimizer `p` with the least value of `κ` among all minimizers,
and `(P i - P₀ - c i) / s i → κ p`. -/
theorem exists_isMinimizer_tendsto_sub_div [l.IsCountablyGenerated] (hV : IsPathContinuous T V)
    (hκ : IsPathContinuous T κ)
    (hP₀ : (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath T q), (V q : EReal) + isingEntropy q) = P₀)
    (hP : ∀ i, (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath T q), (W i q : EReal) + isingEntropy q) = P i)
    (hs0 : ∀ᶠ i in l, 0 < s i) (hs : Tendsto s l (𝓝 0))
    (hr : Tendsto (fun i => r i / s i) l (𝓝 0))
    (h : ∀ᶠ i in l, ∀ p, IsMonotonePath T p → |W i p - (V p + c i + s i * κ p)| ≤ r i) :
    ∃ p, IsMonotonePath T p ∧ (V p : EReal) + isingEntropy p = P₀ ∧
      (∀ p', IsMonotonePath T p' → (V p' : EReal) + isingEntropy p' = P₀ → κ p ≤ κ p') ∧
      Tendsto (fun i => (P i - P₀ - c i) / s i) l (𝓝 (κ p)) := by
  obtain ⟨p, hp, hpP, hmin⟩ := hV.exists_isMinimizer_forall_le hκ hP₀
  refine ⟨p, hp, hpP, hmin, ?_⟩
  have hexists (i : ι) : ∃ q, IsMonotonePath T q ∧ (0 < s i →
      (W i q : EReal) + isingEntropy q ≤ ((P i + s i ^ 2 : ℝ) : EReal)) := by
    by_cases hi : 0 < s i
    · obtain ⟨q, hq⟩ := iInf_lt_iff.1 ((hP i).trans_lt
        (EReal.coe_lt_coe_iff.2 (lt_add_of_pos_right (P i) (pow_pos hi 2))))
      obtain ⟨hq, h⟩ := iInf_lt_iff.1 hq
      exact ⟨q, hq, fun _ => h.le⟩
    · exact ⟨p, hp, fun h => (hi h).elim⟩
  choose q hq hqW using hexists
  -- the upper bound at the minimizer `p`
  have hup : ∀ᶠ i in l, P i - P₀ - c i ≤ s i * κ p + r i := by
    filter_upwards [h] with i hi
    obtain ⟨S, hS, hS'⟩ := exists_isingEntropy_eq_coe hpP.le
    have h1 := (hP i).symm.trans_le (iInf₂_le p hp)
    rw [hS, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    linarith [(abs_le.1 (hi p hp)).2]
  -- the lower bound at the paths `q i`
  have hlo : ∀ᶠ i in l, ∃ S : ℝ, isingEntropy (q i) = S ∧
      V (q i) + S ≤ P i - c i - s i * κ (q i) + s i ^ 2 + r i := by
    filter_upwards [h, hs0] with i hi hi0
    obtain ⟨S, hS, hS'⟩ := exists_isingEntropy_eq_coe (hqW i hi0)
    exact ⟨S, hS, by linarith [(abs_le.1 (hi (q i) (hq i))).1]⟩
  have hlo' : ∀ᶠ i in l, s i * κ (q i) - s i ^ 2 - r i ≤ P i - P₀ - c i := by
    filter_upwards [hlo] with i ⟨S, hS, hi⟩
    have h1 := hP₀.symm.trans_le (iInf₂_le (q i) (hq i))
    rw [hS, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    linarith
  have hr0 : Tendsto r l (𝓝 0) := by
    simpa using (hr.mul hs).congr' (hs0.mono fun i hi => div_mul_cancel₀ _ hi.ne')
  have hκq := fun η (hη : (0 : ℝ) < η) => hV.eventually_lt_of_forall_le hκ hP₀ hmin hq hs
    (r := fun i => s i ^ 2 + 2 * r i) (by simpa using (hs.pow 2).add (hr0.const_mul 2)) (by
      filter_upwards [hlo, hup] with i ⟨S, hS, hi⟩ hi'
      rw [hS, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith) hη
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  filter_upwards [hs0, hup, hlo', hκq (η / 3) (by positivity),
    hs.eventually_lt_const (show 0 < η / 3 by positivity),
    hr.eventually_lt_const (show 0 < η / 3 by positivity)] with i h0 h1 h2 h3 h4 h5
  rw [div_lt_iff₀ h0] at h5
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  rw [lt_div_iff₀ h0, div_lt_iff₀ h0]
  constructor <;> nlinarith [mul_lt_mul_of_pos_left h3 h0, mul_lt_mul_of_pos_left h4 h0]

/-- **The derivative of the minimum in a parameter.** Let `W t` be functionals of the path, and let
`P t` be the infimum of `W t + S`. Suppose that `W t = W t₀ + (t - t₀) κ` up to an error `r t`,
uniformly in the path, with `r t = o(t - t₀)`, and that `W t₀` and `κ` are continuous along monotone
paths. If `κ` has the same value `k` at all minimizers of `W t₀ + S`, then `P` has the derivative
`k` at `t₀`. The minimizer need not be unique. -/
theorem hasDerivAt_iInf_of_forall_eq {W : ℝ → (ℝ → ℝ) → ℝ} {κ : (ℝ → ℝ) → ℝ} {P r : ℝ → ℝ}
    {t₀ k : ℝ} (hW : IsPathContinuous T (W t₀)) (hκ : IsPathContinuous T κ)
    (hP : ∀ t, (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath T q), (W t q : EReal) + isingEntropy q) = P t)
    (hr : r =o[𝓝 t₀] fun t => t - t₀)
    (h : ∀ᶠ t in 𝓝 t₀, ∀ p, IsMonotonePath T p → |W t p - (W t₀ p + (t - t₀) * κ p)| ≤ r t)
    (hk : ∀ p, IsMonotonePath T p → (W t₀ p : EReal) + isingEntropy p = P t₀ → κ p = k) :
    HasDerivAt P k t₀ := by
  -- the derivative in one direction, for the sign `c` of `t - t₀`
  have key {l : Filter ℝ} [l.IsCountablyGenerated] (hl : l ≤ 𝓝 t₀) {c : ℝ} (hc : c * c = 1)
      (h0 : ∀ᶠ t in l, 0 < c * (t - t₀)) :
      Tendsto (fun t => (P t - P t₀) / (t - t₀)) l (𝓝 k) := by
    have hs : Tendsto (fun t => c * (t - t₀)) l (𝓝 0) :=
      ((Continuous.tendsto' (by fun_prop) _ _ (by simp) :
        Tendsto (fun t => c * (t - t₀)) (𝓝 t₀) (𝓝 0))).mono_left hl
    have hr' : Tendsto (fun t => r t / (c * (t - t₀))) l (𝓝 0) := by
      have := (hr.tendsto_div_nhds_zero.mono_left hl).const_mul c⁻¹
      rw [mul_zero] at this
      exact this.congr fun t => by rw [← div_div, div_right_comm, inv_mul_eq_div]
    obtain ⟨p, hp, hpP, -, hlim⟩ := hW.exists_isMinimizer_tendsto_sub_div (hκ.const_mul c)
      (hP t₀) hP (c := 0) h0 hs hr' ((h.filter_mono hl).mono fun t ht p hp => by
        refine (congrArg abs ?_).trans_le (ht p hp)
        simp only [Pi.zero_apply]
        linear_combination (t - t₀) * κ p * (-hc))
    have h2 := hlim.const_mul c
    rw [hk p hp hpP, ← mul_assoc, hc, one_mul] at h2
    refine h2.congr' (h0.mono fun t ht => ?_)
    have hc0 : c ≠ 0 := left_ne_zero_of_mul ht.ne'
    simp only [Pi.zero_apply, sub_zero]
    rw [← mul_div_assoc, mul_div_mul_left _ _ hc0]
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field, ← nhdsLT_sup_nhdsGT]
  exact (key nhdsWithin_le_nhds (c := -1) (by norm_num) (eventually_mem_nhdsWithin.mono
      fun t ht => by linarith [mem_Iio.1 ht])).sup
    (key nhdsWithin_le_nhds (one_mul 1) (eventually_mem_nhdsWithin.mono
      fun t ht => by linarith [mem_Ioi.1 ht]))

end IsPathContinuous

end SpinGlasses
