/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PressureDifferentiability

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

The file also gives the continuity of the functional and the formula for the infimum over monotone
paths for finitely many random activation functions of linear growth.

## Main results

* `SpinGlasses.IsPathContinuous.exists_isMinimizer_tendsto_sub_div`: the first-order change of the
  minimum.
* `SpinGlasses.isPathContinuous_integral_comp`: the integral of a continuous function of the path.
* `SpinGlasses.isPathContinuous_integral_monotonePathRecursion_of_finite`,
  `SpinGlasses.iInf_isMonotonePath_eq_randomPerceptronParisiValue_of_finite`: finitely many
  activation functions of linear growth.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace SpinGlasses

/-- The integral of a continuous function of the path is continuous along monotone paths. -/
theorem isPathContinuous_integral_comp {K : ℝ → ℝ} (hK : Continuous K) (T : ℝ) :
    IsPathContinuous T fun p => ∫ s in (0 : ℝ)..1, K (p s) := by
  intro q p hq hp hlim
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hK.continuousOn
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hK.measurable.comp_aemeasurable (hq n).aemeasurable).aestronglyMeasurable)
    (integrable_const C) (fun n => (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
      hC _ ((hq n).mem_Icc s hs)) (hlim.mono fun s hs => (hK.tendsto _).comp hs)

namespace IsPathContinuous

variable {T P₀ : ℝ} {V κ : (ℝ → ℝ) → ℝ}

/-- Among the minimizers of `V + S`, there is one with the least value of `κ`. -/
theorem exists_isMinimizer_forall_le (hV : IsPathContinuous T V) (hκ : IsPathContinuous T κ)
    (hP : (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath T q), (V q : EReal) + isingEntropy q) = P₀) :
    ∃ p, IsMonotonePath T p ∧ (V p : EReal) + isingEntropy p = P₀ ∧
      ∀ p', IsMonotonePath T p' → (V p' : EReal) + isingEntropy p' = P₀ → κ p ≤ κ p' := by
  let A : Set EReal := (fun p => (κ p : EReal)) ''
    {p | IsMonotonePath T p ∧ (V p : EReal) + isingEntropy p = P₀}
  obtain ⟨p₀, hp₀⟩ := hV.exists_isMonotonePath_eq hP
  obtain ⟨u, -, hu, huA⟩ := exists_seq_tendsto_sInf (S := A) ⟨_, p₀, hp₀, rfl⟩ (OrderBot.bddBelow A)
  choose q hq hqu using huA
  obtain ⟨φ, p, hφ, hp, hlim⟩ := exists_subseq_isMonotonePath_tendsto fun n => (hq n).1
  have hlim := (ae_restrict_mem (μ := volume) measurableSet_Ioo).mono hlim
  have h1 : sInf A = κ p := by
    refine tendsto_nhds_unique (hu.comp hφ.tendsto_atTop) ?_
    simp only [Function.comp_def, ← hqu]
    exact (continuous_coe_real_ereal.tendsto _).comp (hκ (fun n => (hq (φ n)).1) hp hlim)
  refine ⟨p, hp, le_antisymm (hV.add_isingEntropy_le_of_ae_tendsto (fun n => (hq (φ n)).1) hp hlim
    tendsto_const_nhds (.of_forall fun n => (hq (φ n)).2.le)) (hP ▸ iInf₂_le p hp),
    fun p' hp' h' => ?_⟩
  rw [← EReal.coe_le_coe_iff, ← h1]
  exact sInf_le ⟨p', ⟨hp', h'⟩, rfl⟩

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

end IsPathContinuous

/-! ### Finitely many random activation functions of linear growth -/

section Finite

variable {Θ : Type*} [Finite Θ] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {ν : Measure Θ}
  {f : Θ → ℝ → ℝ}

/-- **The mean value over finitely many activation functions of linear growth is continuous** along
monotone paths. -/
theorem isPathContinuous_integral_monotonePathRecursion_of_finite [IsFiniteMeasure ν]
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) (T : ℝ) :
    IsPathContinuous T fun p => ∫ θ, monotonePathRecursion (f θ) T p ∂ν := by
  have := Fintype.ofFinite Θ
  simp only [integral_fintype .of_finite]
  exact fun _ _ hq hp hlim => tendsto_finsetSum _ fun θ _ =>
    (isPathContinuous_monotonePathRecursion (hf θ).1 (hf θ).2 T hq hp hlim).const_smul _

/-- **The variational value is the infimum over monotone paths** for finitely many activation
functions of linear growth. -/
theorem iInf_isMonotonePath_eq_randomPerceptronParisiValue_of_finite [IsFiniteMeasure ν]
    (hf : ∀ θ, f θ ∈ measurableLinearGrowth) {α : ℝ} (hα : 0 ≤ α) :
    (⨅ (q : ℝ → ℝ) (_ : IsMonotonePath 1 q),
      ((α * ∫ θ, monotonePathRecursion (f θ) 1 q ∂ν : ℝ) : EReal) + isingEntropy q) =
    randomPerceptronParisiValue ν f α := by
  have := Fintype.ofFinite Θ
  rw [randomPerceptronParisiValue_def, coe_isingParisiValue
    (c := α * ∫ θ, ∫ y, f θ (√1 * y) ∂gaussianReal 0 1 ∂ν) fun k ζ q hq hq1 =>
      mul_le_mul_of_nonneg_left (integral_mono .of_finite .of_finite fun θ =>
        integral_le_stepPathRecursion (hf θ).1 (hf θ).2 hq hq1) hα]
  refine iInf_isMonotonePath_eq_of_tendsto
    (W := fun q => α * ∫ θ, monotonePathRecursion (f θ) 1 q ∂ν) (fun k ζ p hp hp1 => by
      simp only [monotonePathRecursion_stepPath (hf _).1 (hf _).2 hp hp1])
    fun _ hq _ _ _ hp hp1 hlim => .const_mul α ?_
  simp only [integral_fintype .of_finite]
  exact tendsto_finsetSum _ fun θ _ => (tendsto_stepPathRecursion_monotonePathRecursion (hf θ).1
    (hf θ).2 hq hp hp1 hlim).const_smul _

end Finite

end SpinGlasses
