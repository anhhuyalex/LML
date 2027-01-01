/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Statistics.Samples.EmpiricalMean
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IndicatorConst
import LeanMachineLearning.ForMathlib.Probability.UniformLawLowerBound
import LeanMachineLearning.ForMathlib.Probability.UniformLawLowerTail
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.EntropyIntegralCoveringExponent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProductMeasure

/-!
# The rate of empirical risk minimization under a margin condition is sharp

For `β < α`, a margin condition with exponent `α` and an entropy integral of order `δ ^ β` bound the
excess risk of an empirical risk minimizer by a multiple of `n ^ (-α / (2 (α - β)))`, with high
probability (`ProbabilityTheory.measure_pi_exists_rpow_lt_excessRisk_le`). Here we show that the
excess risk need not be of smaller order.

The class consists of `0` and of the functions `h = δ ^ α - δ (1_s - ν s)` on many scales `δ`. On
each scale, `s` runs through all subsets of a set with `N ≈ δ ^ (2 β - 2)` points, and `ν` is the
uniform law. The risk of `h` is `δ ^ α` and its norm is at most `2 δ`. For a sample of size `n ≈ δ ^
(2 β - 2 α)` some `s` has a frequency which exceeds `ν s` by a multiple of `√(N / n) ≈ δ ^ (α - 1)`.
So some `h` on this scale has the empirical risk at most `-δ ^ α`. The functions on the smaller
scales are too small to have this empirical risk. Hence the risk of every empirical risk minimizer
is at least `δ ^ α ≈ n ^ (-α / (2 (α - β)))`.

## Main results

* `ProbabilityTheory.exists_isCompact_rpow_le_integral_of_isMinOn_empiricalMean`: the example.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 5.12(e), where
  the excess risk is claimed to be of smaller order.
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### The scales -/

/-- The scale `δ_j = exp (-2 (α + 1) ^ j)`. -/
private noncomputable def scale (α : ℝ) (j : ℕ) : ℝ := exp (-(2 * (α + 1) ^ j))

/-- The number `⌈δ_j ^ (-p)⌉ + j + 1` of points on the scale `δ_j`. -/
private noncomputable def numPoints (α p : ℝ) (j : ℕ) : ℕ := ⌈scale α j ^ (-p)⌉₊ + j + 1

section Scales

variable {α p : ℝ}

private lemma scale_pos (j : ℕ) : 0 < scale α j := exp_pos _

private lemma add_one_le_pow (hα : 1 < α) (j : ℕ) : (j : ℝ) + 1 ≤ (α + 1) ^ j := by
  have h := one_add_mul_le_pow (a := α) (by linarith) j
  rw [add_comm 1 α] at h
  nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

private lemma scale_le_exp (hα : 1 < α) (j : ℕ) : scale α j ≤ exp (-(2 * (j + 1))) := by
  have := add_one_le_pow hα j
  exact exp_le_exp.2 (by linarith)

private lemma scale_le_one (hα : 1 < α) (j : ℕ) : scale α j ≤ 1 :=
  (scale_le_exp hα j).trans (exp_le_one_iff.2 (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))

private lemma tendsto_scale (hα : 1 < α) : Tendsto (scale α) atTop (𝓝 0) := by
  refine squeeze_zero (fun j => (scale_pos j).le) (scale_le_exp hα)
    (tendsto_exp_neg_atTop_nhds_zero.comp ?_)
  exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop two_pos

private lemma antitone_scale (hα : 1 < α) : Antitone (scale α) := fun i j hij => by
  refine exp_le_exp.2 (neg_le_neg ?_)
  gcongr
  linarith

/-- The next scale is much smaller than the risk `δ_j ^ α`. -/
private lemma four_mul_scale_succ_le (hα : 1 < α) (j : ℕ) :
    4 * scale α (j + 1) ≤ scale α j ^ α := by
  have h1 : (1 : ℝ) ≤ (α + 1) ^ j := one_le_pow₀ (by linarith)
  have h4 : (4 : ℝ) ≤ exp 2 := by
    have := add_one_le_exp (1 : ℝ)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith
  rw [scale, scale, ← exp_mul]
  refine (mul_le_mul_of_nonneg_right h4 (exp_pos _).le).trans ?_
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  rw [pow_succ]
  nlinarith

private lemma one_le_scale_rpow_neg (hα : 1 < α) (hp : 0 < p) (j : ℕ) : 1 ≤ scale α j ^ (-p) :=
  one_le_rpow_of_pos_of_le_one_of_nonpos (scale_pos j) (scale_le_one hα j) (by linarith)

private lemma numPoints_add_one_le (hα : 1 < α) (hp : 0 < p) (j : ℕ) :
    (numPoints α p j : ℝ) + 1 ≤ (3 + 1 / (2 * p)) * scale α j ^ (-p) := by
  have h1 := one_le_scale_rpow_neg hα hp j
  have h2 : 2 * p * (j + 1) ≤ scale α j ^ (-p) := by
    have h := add_one_le_exp (2 * (α + 1) ^ j * p)
    have h' : scale α j ^ (-p) = exp (2 * (α + 1) ^ j * p) := by
      rw [scale, ← exp_mul]
      congr 1
      ring
    rw [h']
    nlinarith [add_one_le_pow hα j]
  have h3 : (j : ℝ) + 1 ≤ 1 / (2 * p) * scale α j ^ (-p) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have h4 := (Nat.ceil_lt_add_one (zero_le_one.trans h1)).le
  rw [numPoints]
  push_cast
  linarith

private lemma strictMono_numPoints (hα : 1 < α) (hp : 0 < p) : StrictMono (numPoints α p) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have h : scale α j ^ (-p) ≤ scale α (j + 1) ^ (-p) :=
    rpow_le_rpow_of_nonpos (scale_pos _) (antitone_scale hα j.le_succ) (by linarith)
  have := Nat.ceil_mono h
  rw [numPoints, numPoints]
  omega

end Scales

/-! ### Covering numbers of a class with many scales -/

section Covering

variable {V : Type*} [SeminormedAddCommGroup V] {σ : ℕ → Type*} [∀ j, Fintype (σ j)]
  {h : ∀ j, σ j → V} {δ : ℕ → ℝ} {N : ℕ → ℕ}

private lemma one_add_sum_two_pow_le (hN : StrictMono N) (k : ℕ) :
    1 + ∑ i ∈ Finset.range (k + 1), 2 ^ N i ≤ 2 ^ (N k + 1) := by
  induction k with
  | zero =>
    have := Nat.one_le_two_pow (n := N 0)
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_succ]
    omega
  | succ k ih =>
    have := Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt (hN k.lt_succ_self))
    rw [Finset.sum_range_succ, pow_succ 2 (N (k + 1))]
    simp only [Nat.succ_eq_add_one] at this
    omega

/-- The covering numbers of a sequence of finite sets which converges to `0`. -/
private lemma exists_externalCoveringNumber_le_two_pow (hN : StrictMono N)
    (hcard : ∀ j, Fintype.card (σ j) ≤ 2 ^ N j) (hh : ∀ j s, ‖h j s‖ ≤ 2 * δ j)
    (hδ0 : Antitone δ) (hδ : Tendsto δ atTop (𝓝 0)) {C p : ℝ} (hC : 0 ≤ C) (hp : 0 < p)
    (hNC : ∀ j, (N j : ℝ) + 1 ≤ C * δ j ^ (-p)) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ m : ℕ, externalCoveringNumber ε (insert 0 (range fun x : Σ j, σ j => h x.1 x.2)) ≤
      ((2 ^ m : ℕ) : ℕ∞) ∧ (m : ℝ) ≤ C * ((ε : ℝ) / 2) ^ (-p) := by
  classical
  have hε' : (0 : ℝ) < ε := hε
  have hex : ∃ k, 2 * δ k ≤ ε :=
    ((hδ.const_mul 2).eventually_le_const (by simpa using hε')).exists
  set k := Nat.find hex with hk
  set A : Finset V := insert 0 ((Finset.range k).biUnion fun i => Finset.univ.image (h i)) with hA
  have hcov : IsCover ε (insert 0 (range fun x : Σ j, σ j => h x.1 x.2)) (A : Set V) := by
    intro v hv
    rcases hv with rfl | ⟨⟨j, s⟩, rfl⟩
    · exact ⟨0, by simp [hA], by simp⟩
    rcases lt_or_ge j k with hj | hj
    · refine ⟨h j s, ?_, by simp⟩
      simp only [hA, Finset.coe_insert, Finset.coe_biUnion]
      exact .inr (mem_biUnion (by simpa using hj) (by simp))
    · refine ⟨0, by simp [hA], ?_⟩
      have h1 : ‖h j s‖ ≤ ε :=
        (hh j s).trans ((mul_le_mul_of_nonneg_left (hδ0 hj) two_pos.le).trans (Nat.find_spec hex))
      simp only [mem_ofPred_eq, edist_zero_right]
      exact eNorm_le_coe.2 h1
  have hAcard : A.card ≤ 1 + ∑ i ∈ Finset.range k, 2 ^ N i := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [add_comm]
    refine Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)) _
    exact Finset.card_image_le.trans (hcard i)
  have hle : externalCoveringNumber ε (insert 0 (range fun x : Σ j, σ j => h x.1 x.2)) ≤
      A.card := by
    simpa using hcov.externalCoveringNumber_le_encard
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · refine ⟨0, hle.trans (by exact_mod_cast hAcard.trans (by simp [hk0])), ?_⟩
    simpa using mul_nonneg hC (rpow_nonneg (by positivity) _)
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  have hlε : (ε : ℝ) / 2 ≤ δ l := by
    have := Nat.find_min hex (m := l) (by omega)
    linarith
  refine ⟨N l + 1, hle.trans (by
    exact_mod_cast hAcard.trans (by rw [hl]; exact one_add_sum_two_pow_le hN l)), ?_⟩
  push_cast
  exact (hNC l).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (by positivity) hlε (by linarith)) hC)

end Covering

/-! ### The class of functions -/

section RiskClass

variable {α β p : ℝ}

private instance nonempty_fin_numPoints (j : ℕ) : Nonempty (Fin (numPoints α p j)) :=
  ⟨⟨0, by rw [numPoints]; omega⟩⟩

/-- The sample space: one point on every scale, all independent and uniform. -/
private abbrev SampleSpace (α p : ℝ) : Type := ∀ j, Fin (numPoints α p j)

/-- The uniform law on the sample space. -/
private noncomputable abbrev sampleLaw (α p : ℝ) : Measure (SampleSpace α p) :=
  Measure.infinitePi fun _ => uniformOn univ

/-- The sample size for the scale `δ_j`. -/
private noncomputable def sampleSize (α β : ℝ) (j : ℕ) : ℕ :=
  ⌊scale α j ^ (-(2 * α - 2 * β)) / 640⌋₊

private lemma nontrivial_fin_numPoints (hα : 1 < α) (hp : 0 < p) (j : ℕ) :
    Nontrivial (Fin (numPoints α p j)) := by
  have := Nat.one_le_ceil_iff.2 (zero_lt_one.trans_le (one_le_scale_rpow_neg hα hp j))
  exact Fin.nontrivial_iff_two_le.2 (by rw [numPoints]; omega)

private lemma scale_rpow_le (hα : 1 < α) (j : ℕ) : scale α j ^ α ≤ scale α j := by
  simpa using rpow_le_rpow_of_exponent_ge (scale_pos j) (scale_le_one hα j) hα.le

/-- The function `δ_j ^ α - δ_j (1_s - ν s)` of the `j`-th coordinate. -/
private noncomputable def riskFun (hα : 1 < α) (j : ℕ)
    (s : Finset (Fin (numPoints α p j))) :
    SampleSpace α p →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun x => scale α j ^ α - scale α j *
      ((s : Set (Fin (numPoints α p j))).indicator 1 (x j) -
        (uniformOn univ).real (s : Set (Fin (numPoints α p j)))))
    (by
      have h : Continuous fun x : SampleSpace α p =>
          (s : Set (Fin (numPoints α p j))).indicator (1 : Fin (numPoints α p j) → ℝ) (x j) :=
        (continuous_of_discreteTopology
          (f := (s : Set (Fin (numPoints α p j))).indicator (1 : Fin (numPoints α p j) → ℝ))).comp
          (continuous_apply j)
      fun_prop)
    (2 * scale α j) fun x => by
      have h1 := scale_rpow_le hα j
      have h2 := rpow_nonneg (scale_pos (α := α) j).le α
      have h3 := abs_indicator_one_sub_measureReal_le_one (uniformOn univ)
        (s : Set (Fin (numPoints α p j))) (x j)
      rw [norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h2, abs_of_pos (scale_pos j)]
      linarith [mul_le_of_le_one_right (scale_pos (α := α) j).le h3]

variable (hα : 1 < α)

private lemma riskFun_apply (j : ℕ) (s : Finset (Fin (numPoints α p j))) (x : SampleSpace α p) :
    riskFun hα j s x = scale α j ^ α - scale α j *
      ((s : Set (Fin (numPoints α p j))).indicator 1 (x j) -
        (uniformOn univ).real (s : Set (Fin (numPoints α p j)))) := rfl

private lemma norm_riskFun_le (j : ℕ) (s : Finset (Fin (numPoints α p j))) :
    ‖riskFun hα j s‖ ≤ 2 * scale α j :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg two_pos.le (scale_pos j).le) _

private lemma integral_riskFun (j : ℕ) (s : Finset (Fin (numPoints α p j))) :
    ∫ x, riskFun hα j s x ∂sampleLaw α p = scale α j ^ α := by
  set ν : Measure (Fin (numPoints α p j)) := uniformOn univ
  have h := integral_map (μ := sampleLaw α p) (φ := Function.eval j)
    (f := fun y => scale α j ^ α - scale α j *
      ((s : Set (Fin (numPoints α p j))).indicator 1 y - ν.real s))
    (measurable_pi_apply j).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable
  rw [(measurePreserving_eval_infinitePi _ j).map_eq] at h
  refine h.symm.trans ?_
  rw [integral_sub (integrable_const _) .of_finite, integral_const_mul,
    integral_sub .of_finite (integrable_const _), integral_indicator_one s.measurableSet]
  simp [ν]

private lemma empiricalMean_riskFun (j : ℕ) (s : Finset (Fin (numPoints α p j))) {n : ℕ}
    (hn : n ≠ 0) (z : Fin n → SampleSpace α p) :
    TauCeti.empiricalMean (riskFun hα j s) z = scale α j ^ α - scale α j *
      ((n : ℝ)⁻¹ * ∑ i, (s : Set (Fin (numPoints α p j))).indicator 1 (z i j) -
        (uniformOn univ).real (s : Set (Fin (numPoints α p j)))) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [TauCeti.empiricalMean_def, riskFun_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- With high probability some function on the scale `δ_j` has a negative empirical risk. -/
private lemma one_sub_exp_le_measureReal_exists_empiricalMean_le (hp : 0 < p)
    (hpβ : p = 2 - 2 * β) {j : ℕ} (hn : numPoints α p j ≤ sampleSize α β j) :
    1 - exp (-(numPoints α p j / 80)) ≤
      (Measure.pi fun _ : Fin (sampleSize α β j) => sampleLaw α p).real
        {z | ∃ s, TauCeti.empiricalMean (riskFun hα j s) z ≤ -scale α j ^ α} := by
  have hnt := nontrivial_fin_numPoints hα hp j
  set n := sampleSize α β j with hn_def
  have hN : 0 < numPoints α p j := by rw [numPoints]; omega
  have hn0 : 0 < n := hN.trans_le hn
  have hδ := scale_pos (α := α) j
  have hsqrt : 4 * scale α j ^ α ≤ scale α j * √(numPoints α p j / (40 * n)) := by
    rw [← div_le_iff₀' hδ]
    refine le_sqrt_of_sq_le ?_
    have h1 : (n : ℝ) ≤ scale α j ^ (-(2 * α - 2 * β)) / 640 :=
      Nat.floor_le (div_nonneg (rpow_nonneg hδ.le _) (by norm_num))
    have h2 : scale α j ^ (-p) ≤ numPoints α p j := by
      rw [numPoints]
      push_cast
      linarith [Nat.le_ceil (scale α j ^ (-p)), (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have h3 : (scale α j ^ α) ^ 2 * scale α j ^ (-(2 * α - 2 * β)) =
        scale α j ^ (-p) * scale α j ^ 2 := by
      simp only [← rpow_natCast, ← rpow_mul hδ.le, ← rpow_add hδ]
      congr 1
      rw [hpβ]
      push_cast
      ring
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (4 * scale α j ^ α) ^ 2 * (40 * n) = (scale α j ^ α) ^ 2 * (640 * n) := by ring
      _ ≤ (scale α j ^ α) ^ 2 * scale α j ^ (-(2 * α - 2 * β)) := by gcongr; linarith
      _ ≤ _ := by rw [h3]; gcongr
  have hmp : MeasurePreserving (fun (z : Fin n → SampleSpace α p) i => z i j)
      (Measure.pi fun _ => sampleLaw α p) (Measure.pi fun _ => uniformOn univ) :=
    measurePreserving_pi _ _ fun _ => measurePreserving_eval_infinitePi _ j
  have h := one_sub_exp_le_measureReal_exists_le_frequency_sub
    (Z := Fin (numPoints α p j)) (n := n) (by simpa using hn)
  rw [Fintype.card_fin,
    ← hmp.measureReal_preimage (toFinite _).measurableSet.nullMeasurableSet] at h
  refine h.trans (measureReal_mono fun z hz => ?_)
  obtain ⟨s, hs⟩ := hz
  refine ⟨s, ?_⟩
  rw [empiricalMean_riskFun hα j s hn0.ne']
  linarith [mul_le_mul_of_nonneg_left hs hδ.le]

/-- For large `j` the sample size is at least the number of points, and at least half of its value
before rounding. -/
private lemma eventually_le_sampleSize (hα : 1 < α) (hp : 0 < p) (hpβ : p = 2 - 2 * β) :
    ∀ᶠ j in atTop, numPoints α p j ≤ sampleSize α β j ∧
      scale α j ^ (-(2 * α - 2 * β)) / 1280 ≤ sampleSize α β j := by
  set C := 3 + 1 / (2 * p) with hC
  have hC3 : 3 ≤ C := by rw [hC]; linarith [show 0 ≤ 1 / (2 * p) by positivity]
  have hlim : Tendsto (fun j => scale α j ^ (2 * α - 2)) atTop (𝓝 0) := by
    have h := (tendsto_scale hα).rpow_const (p := 2 * α - 2) (.inr (by linarith))
    rwa [zero_rpow (by linarith)] at h
  filter_upwards [hlim.eventually_le_const (show 0 < 1 / (1280 * C) by positivity)] with j hj
  have hδ := scale_pos (α := α) j
  set y := scale α j ^ (-(2 * α - 2 * β)) with hy
  have h1 : C * scale α j ^ (-p) ≤ y / 1280 := by
    have h2 : scale α j ^ (-p) = scale α j ^ (2 * α - 2) * y := by
      rw [hy, ← rpow_add hδ]
      congr 1
      rw [hpβ]
      ring
    have hy0 : 0 ≤ y := rpow_nonneg hδ.le _
    calc C * scale α j ^ (-p) = C * (scale α j ^ (2 * α - 2) * y) := by rw [← h2]
      _ ≤ C * (1 / (1280 * C) * y) := by gcongr
      _ = y / 1280 := by field_simp
  have h3 := one_le_scale_rpow_neg hα hp j
  have h4 : y / 1280 ≤ sampleSize α β j := by
    have h5 : y / 640 < sampleSize α β j + 1 := Nat.lt_floor_add_one _
    nlinarith
  refine ⟨?_, h4⟩
  have h6 := numPoints_add_one_le hα hp j
  have h7 : (numPoints α p j : ℝ) ≤ sampleSize α β j := by linarith
  exact_mod_cast h7

/-- The class of functions. -/
private noncomputable def riskClass (hα : 1 < α) (p : ℝ) : Set (SampleSpace α p →ᵇ ℝ) :=
  insert 0 (range fun x : Σ j, Finset (Fin (numPoints α p j)) => riskFun hα x.1 x.2)

private lemma isCompact_riskClass : IsCompact (riskClass hα p) := by
  refine Tendsto.isCompact_insert_range_of_cofinite (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun x => ha.trans_le (norm_nonneg _),
    fun a ha => ?_⟩
  obtain ⟨k, hk⟩ := eventually_atTop.1
    (((tendsto_scale hα).const_mul 2).eventually_lt_const (by simpa using ha))
  refine ((Finset.range k).sigma fun _ => Finset.univ).finite_toSet.subset fun x hx => ?_
  by_contra h
  simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, mem_Iio, Finset.coe_univ,
    mem_univ, and_true, not_lt] at h
  exact hx ((norm_riskFun_le hα _ _).trans_lt (hk _ h))

/-- The margin condition. -/
private lemma rpow_norm_div_two_le_integral {f : SampleSpace α p →ᵇ ℝ} (hf : f ∈ riskClass hα p) :
    (‖f‖ / 2) ^ α ≤ ∫ x, f x ∂sampleLaw α p := by
  rcases hf with rfl | ⟨⟨j, s⟩, rfl⟩
  · simp [zero_rpow (show α ≠ 0 by linarith)]
  · rw [integral_riskFun]
    exact rpow_le_rpow (by positivity) (by linarith [norm_riskFun_le hα j s]) (by linarith)

/-- If some function on the scale `δ_j` has the empirical risk at most `-δ_j ^ α`, then the risk of
an empirical risk minimizer is at least `δ_j ^ α`. -/
private lemma scale_rpow_le_integral_of_isMinOn {j n : ℕ} {z : Fin n → SampleSpace α p}
    (hz : ∃ s, TauCeti.empiricalMean (riskFun hα (p := p) j s) z ≤ -scale α j ^ α)
    {f : SampleSpace α p →ᵇ ℝ} (hf : f ∈ riskClass hα p)
    (hmin : IsMinOn (fun f : SampleSpace α p →ᵇ ℝ => TauCeti.empiricalMean f z)
      (riskClass hα p) f) :
    scale α j ^ α ≤ ∫ x, f x ∂sampleLaw α p := by
  obtain ⟨s, hs⟩ := hz
  have hρ := rpow_pos_of_pos (scale_pos (α := α) j) α
  have h1 : TauCeti.empiricalMean f z ≤ -scale α j ^ α :=
    (hmin (mem_insert_of_mem _ ⟨⟨j, s⟩, rfl⟩)).trans hs
  rcases hf with rfl | ⟨⟨i, s'⟩, rfl⟩
  · simp [TauCeti.empiricalMean_def] at h1
    linarith
  rw [integral_riskFun]
  refine rpow_le_rpow (scale_pos j).le (antitone_scale hα ?_) (by linarith)
  by_contra! hij
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h1
      linarith
    · exact_mod_cast hn
  have h2 : -(2 * scale α i) ≤ TauCeti.empiricalMean (riskFun hα i s') z := by
    rw [TauCeti.empiricalMean_def, le_div_iff₀ hn]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun l _ =>
      (neg_le_neg (norm_riskFun_le hα i s')).trans
        (neg_le_of_abs_le ((riskFun hα i s').norm_coe_le_norm (z l))))
    simp
    ring
  have h3 := antitone_scale hα (Nat.succ_le_of_lt hij)
  have h4 := four_mul_scale_succ_le hα j
  simp only [Nat.succ_eq_add_one] at h3
  dsimp only at h1
  linarith

/-- The entropy integral of the class. -/
private lemma setLIntegral_sqrt_log_riskClass_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (r : ℝ≥0) :
    ∫⁻ ε in Ioc (0 : ℝ) r, (ENNReal.log (externalCoveringNumber ε.toNNReal
        (riskClass hα (2 - 2 * β)) : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤
      ENNReal.ofReal (√((3 + 1 / (2 * (2 - 2 * β))) * 2 ^ (2 - 2 * β)) / β * (r : ℝ) ^ β) := by
  have hp : 0 < 2 - 2 * β := by linarith
  have hC : 0 ≤ 3 + 1 / (2 * (2 - 2 * β)) := by positivity
  refine (setLIntegral_sqrt_log_externalCoveringNumber_le_of_log_le_rpow (p := 2 - 2 * β)
    (C := (3 + 1 / (2 * (2 - 2 * β))) * 2 ^ (2 - 2 * β)) (by linarith) (by positivity)
    fun ε hε _ => ?_).trans_eq ?_
  · obtain ⟨m, hm, hmC⟩ := exists_externalCoveringNumber_le_two_pow
      (h := fun j s => riskFun hα (p := 2 - 2 * β) j s) (strictMono_numPoints hα hp)
      (fun j => by simp) (norm_riskFun_le hα) (antitone_scale hα) (tendsto_scale hα) hC hp
      (numPoints_add_one_le hα hp) hε
    refine ⟨2 ^ m, by positivity, hm, ?_⟩
    rw [Nat.cast_pow, log_pow, Nat.cast_ofNat]
    refine (mul_le_of_le_one_right m.cast_nonneg (by linarith [log_two_lt_d9])).trans
      (hmC.trans_eq ?_)
    rw [div_rpow ε.coe_nonneg two_pos.le, rpow_neg two_pos.le, div_inv_eq_mul]
    ring
  · congr 1
    rw [show 1 - (2 - 2 * β) / 2 = β by ring]
    ring

end RiskClass

/-- **The rate of empirical risk minimization under a margin condition is sharp.** Let `1 < α` and
`0 < β < 1`. There are a law `μ` on a space `X` and a compact set `K` of bounded continuous
functions which contains `0`, such that the risk satisfies the margin condition `(‖f‖ / 2) ^ α ≤ ∫ f
dμ` and the entropy integral of `K` up to `r` is at most `c₂ r ^ β`. But for a sequence of sample
sizes `n j → ∞`, with a probability which tends to one, every empirical risk minimizer has the risk
at least `c (n j) ^ (-α / (2 (α - β)))`. So the excess risk is not of smaller order in probability.
-/
theorem exists_isCompact_rpow_le_integral_of_isMinOn_empiricalMean {α β : ℝ} (hα : 1 < α)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : BorelSpace X)
      (μ : Measure X) (K : Set (X →ᵇ ℝ)) (c₂ : ℝ≥0) (c : ℝ) (n : ℕ → ℕ),
      IsProbabilityMeasure μ ∧ IsCompact K ∧ 0 ∈ K ∧ (∀ f ∈ K, (‖f‖ / 2) ^ α ≤ ∫ x, f x ∂μ) ∧
      (∀ r : ℝ≥0, ∫⁻ ε in Ioc (0 : ℝ) r,
        (ENNReal.log (externalCoveringNumber ε.toNNReal K : ℝ≥0∞)).toENNReal ^ (2⁻¹ : ℝ) ≤
          (c₂ * r ^ β : ℝ≥0)) ∧
      0 < c ∧ Tendsto n atTop atTop ∧
      Tendsto (fun j => (Measure.pi fun _ : Fin (n j) => μ).real {z | ∀ f ∈ K,
        IsMinOn (fun f : X →ᵇ ℝ => TauCeti.empiricalMean f z) K f →
          c * (n j : ℝ) ^ (-(α / (2 * (α - β)))) ≤ ∫ x, f x ∂μ}) atTop (𝓝 1) := by
  have hp : 0 < 2 - 2 * β := by linarith
  set γ := α / (2 * (α - β)) with hγ
  have hγ0 : 0 < γ := div_pos (by linarith) (by linarith)
  have hev := eventually_le_sampleSize hα hp rfl
  have hN : Tendsto (numPoints α (2 - 2 * β)) atTop atTop :=
    (strictMono_numPoints hα hp).tendsto_atTop
  refine ⟨SampleSpace α (2 - 2 * β), inferInstance, inferInstance, inferInstance,
    sampleLaw α (2 - 2 * β), riskClass hα (2 - 2 * β),
    (√((3 + 1 / (2 * (2 - 2 * β))) * 2 ^ (2 - 2 * β)) / β).toNNReal, 1280 ^ (-γ),
    sampleSize α β, inferInstance, isCompact_riskClass hα, mem_insert _ _,
    fun f hf => rpow_norm_div_two_le_integral hα hf, fun r => ?_, by positivity,
    tendsto_atTop_mono' _ (hev.mono fun _ h => h.1) hN, ?_⟩
  · refine (setLIntegral_sqrt_log_riskClass_le hα hβ0 hβ1 r).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.coe_mul]
    simp only [ENNReal.ofReal, Real.toNNReal_rpow_of_nonneg r.coe_nonneg, Real.toNNReal_coe]
  have hexp : Tendsto (fun j => 1 - exp (-(numPoints α (2 - 2 * β) j / 80 : ℝ))) atTop (𝓝 1) := by
    have h := tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hN).atTop_div_const (show (0 : ℝ) < 80 by norm_num))
    simpa using h.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp tendsto_const_nhds
    (hev.mono fun j hj => ?_) (.of_forall fun j => measureReal_le_one)
  refine (one_sub_exp_le_measureReal_exists_empiricalMean_le hα hp rfl hj.1).trans
    (measureReal_mono fun z hz f hf hmin => ?_)
  refine le_trans ?_ (scale_rpow_le_integral_of_isMinOn hα hz hf hmin)
  have hδ := scale_pos (α := α) j
  have hy : 0 < scale α j ^ (-(2 * α - 2 * β)) := rpow_pos_of_pos hδ _
  calc 1280 ^ (-γ) * (sampleSize α β j : ℝ) ^ (-γ)
      ≤ 1280 ^ (-γ) * (scale α j ^ (-(2 * α - 2 * β)) / 1280) ^ (-γ) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) hj.2 (by linarith))
          (by positivity)
    _ = scale α j ^ α := by
        rw [← mul_rpow (by norm_num) (by positivity), mul_div_cancel₀ _ (by norm_num),
          ← rpow_mul hδ.le]
        congr 1
        rw [hγ]
        field_simp [show α - β ≠ 0 by linarith]

end ProbabilityTheory
