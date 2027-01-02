/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import TauCeti.Topology.Order.Monotone.Helly
import LeanMachineLearning.ForMathlib.Analysis.Convex.MonotonePrimitive
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.IntegrableStepPath
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRecursion
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathRefinement

/-!
# The recursion at monotone paths

The order parameter of the Ising perceptron is a nondecreasing function `q : (0, 1) → [0, 1]`. The
recursion is defined for step paths. Its value at a monotone path `q` is defined here as the infimum
of the values at the step paths `p ≤ q`. This is the continuous extension in `L¹`: step paths
`p ≤ q ≤ p'` with `∫ (p' - p) = T / n` exist for every `n`, the recursion is nonincreasing in the
path, and it is uniformly continuous in `L¹`. So the bounds for step paths hold for monotone paths.
It is enough that `f(√T G)` and `exp f(√T G)` are integrable for a standard Gaussian `G`; functions
of linear growth are a special case.

## Main declarations

* `SpinGlasses.IsMonotonePath`: nondecreasing on `(0, 1)`, with values in `[0, T]`.
* `SpinGlasses.IsMonotonePath.exists_isStepPath_le_le`,
  `SpinGlasses.IsMonotonePath.exists_seq_isStepPath`: step paths below and above a monotone path.
* `SpinGlasses.IsMonotonePath.isProbabilityMeasure_map`,
  `SpinGlasses.IsMonotonePath.ae_map_mem_Icc`: the law of a path is a probability measure on
  `[0, T]`.
* `SpinGlasses.monotonePathRecursion`: the value at a monotone path.
* `SpinGlasses.monotonePathRecursion_stepPath`,
  `SpinGlasses.tendsto_stepPathRecursion_monotonePathRecursion_of_integrable`: it agrees with the
  recursion at step paths, and it is the only continuous extension.
* `SpinGlasses.monotonePathRecursion_antitone_of_integrable`: the value is nonincreasing in the
  path.
* `SpinGlasses.abs_monotonePathRecursion_sub_le_of_forall_stepPath`,
  `SpinGlasses.monotonePathRecursion_congr_of_ae_eq`: a bound for two functions passes from step
  paths to monotone paths, and the value depends on the function only up to null sets.
* `SpinGlasses.abs_monotonePathRecursion_sub_le`,
  `SpinGlasses.exists_pos_forall_abs_monotonePathRecursion_sub_lt`,
  `SpinGlasses.monotonePathRecursion_le_of_forall_integral_le`: continuity and tail order.
* `SpinGlasses.IsStepPath.integral_le_of_forall_node`,
  `SpinGlasses.monotonePathRecursion_le_stepPathRecursion_of_forall_node`: against a step path, the
  tail order needs to be checked only at the nodes of its partition (end of the proof of
  Proposition 5.1).

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Propositions 3.2 and 5.1,
  Lemma 8.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set
open scoped NNReal

namespace SpinGlasses

/-- **A monotone path with values in `[0, T]`:** a function that is nondecreasing on `(0, 1)` with
`0 ≤ q u ≤ T` for `0 < u < 1`. The values outside `(0, 1)` are arbitrary. -/
structure IsMonotonePath (T : ℝ) (q : ℝ → ℝ) : Prop where
  monotoneOn : MonotoneOn q (Ioo 0 1)
  mem_Icc : ∀ u ∈ Ioo (0 : ℝ) 1, q u ∈ Icc 0 T

/-- **The value of the recursion at a monotone path** `q`: the infimum of the values at the step
paths that lie below `q` on `(0, 1)`. -/
noncomputable def monotonePathRecursion (f : ℝ → ℝ) (T : ℝ) (q : ℝ → ℝ) : ℝ :=
  ⨅ p : {p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) // IsStepPath p.1 p.2.1 p.2.2 ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, stepPath p.1 p.2.1 p.2.2 u ≤ q u},
      stepPathRecursion f T p.val.1 p.val.2.1 p.val.2.2

variable {f : ℝ → ℝ} {T : ℝ} {k : ℕ} {ζ p : ℕ → ℝ} {q q' : ℝ → ℝ}

theorem monotonePathRecursion_def (f : ℝ → ℝ) (T : ℝ) (q : ℝ → ℝ) : monotonePathRecursion f T q =
    ⨅ p : {p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) // IsStepPath p.1 p.2.1 p.2.2 ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, stepPath p.1 p.2.1 p.2.2 u ≤ q u},
        stepPathRecursion f T p.val.1 p.val.2.1 p.val.2.2 := rfl

/-! ### Monotone paths -/

/-- A step path with the largest value at most `T` is a monotone path with values in `[0, T]`. -/
theorem IsStepPath.isMonotonePath (h : IsStepPath k ζ p) (hT : p k ≤ T) :
    IsMonotonePath T (stepPath k ζ p) :=
  ⟨h.monotone_stepPath.monotoneOn _, fun u _ => ⟨h.stepPath_nonneg u, (h.stepPath_le u).trans hT⟩⟩

namespace IsMonotonePath

variable (h : IsMonotonePath T q)
include h

/-- The upper bound of the values can be increased. -/
theorem mono {S : ℝ} (hTS : T ≤ S) : IsMonotonePath S q :=
  ⟨h.monotoneOn, fun u hu => Icc_subset_Icc_right hTS (h.mem_Icc u hu)⟩

/-- The minimum of a monotone path and a constant `v ≥ 0` is a monotone path. -/
theorem min_const {v : ℝ} (hv : 0 ≤ v) : IsMonotonePath v fun u => min (q u) v :=
  ⟨fun _ hu _ hw huw => min_le_min_right _ (h.monotoneOn hu hw huw), fun u hu =>
    ⟨le_min (h.mem_Icc u hu).1 hv, min_le_right _ _⟩⟩

/-- The powers of the values of a monotone path are a monotone path. -/
theorem pow (d : ℕ) : IsMonotonePath (T ^ d) fun u => q u ^ d :=
  ⟨fun u hu _ hw huw => pow_le_pow_left₀ (h.mem_Icc u hu).1 (h.monotoneOn hu hw huw) d, fun u hu =>
    ⟨pow_nonneg (h.mem_Icc u hu).1 d, pow_le_pow_left₀ (h.mem_Icc u hu).1 (h.mem_Icc u hu).2 d⟩⟩

theorem nonneg_total : 0 ≤ T :=
  have h := h.mem_Icc (1 / 2) ⟨by norm_num, by norm_num⟩
  h.1.trans h.2

/-- The product of two monotone paths is a monotone path. -/
theorem mul {T' : ℝ} {p : ℝ → ℝ} (hp : IsMonotonePath T' p) :
    IsMonotonePath (T * T') fun u => q u * p u :=
  ⟨fun u hu v hv huv => mul_le_mul (h.monotoneOn hu hv huv) (hp.monotoneOn hu hv huv)
    (hp.mem_Icc u hu).1 (h.mem_Icc v hv).1, fun u hu =>
      ⟨mul_nonneg (h.mem_Icc u hu).1 (hp.mem_Icc u hu).1, mul_le_mul (h.mem_Icc u hu).2
        (hp.mem_Icc u hu).2 (hp.mem_Icc u hu).1 h.nonneg_total⟩⟩

omit h in
/-- A constant path is a monotone path. -/
theorem const {c : ℝ} (hc : c ∈ Icc 0 T) : IsMonotonePath T fun _ => c :=
  ⟨monotoneOn_const, fun _ _ => hc⟩

/-- A monotone path is measurable up to null sets. -/
theorem aemeasurable : AEMeasurable q (volume.restrict (Ioo 0 1)) :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo h.monotoneOn

/-- The law of a monotone path at a uniform point of `(0, 1)` is a probability measure. -/
theorem isProbabilityMeasure_map :
    IsProbabilityMeasure (Measure.map q (volume.restrict (Ioo (0 : ℝ) 1))) :=
  (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance

/-- The law of a monotone path with values in `[0, T]` lives on `[0, T]`. -/
theorem ae_map_mem_Icc :
    ∀ᵐ x ∂Measure.map q (volume.restrict (Ioo (0 : ℝ) 1)), x ∈ Icc 0 T :=
  (ae_map_iff h.aemeasurable measurableSet_Icc).2
    ((ae_restrict_mem measurableSet_Ioo).mono h.mem_Icc)

/-- A monotone path is integrable on the open interval. -/
theorem integrableOn_Ioo : IntegrableOn q (Ioo 0 1) := by
  refine Integrable.of_bound h.aemeasurable.aestronglyMeasurable T
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
  rw [Real.norm_of_nonneg (h.mem_Icc u hu).1]
  exact (h.mem_Icc u hu).2

/-- A monotone path is integrable. -/
theorem intervalIntegrable : IntervalIntegrable q volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 h.integrableOn_Ioo

/-- A function that is continuous on `[0, T]` is integrable for the law of a monotone path with
values in `[0, T]`. -/
theorem integrable_map_of_continuousOn {K : ℝ → ℝ} (hK : ContinuousOn K (Icc 0 T)) :
    Integrable K (Measure.map q (volume.restrict (Ioo (0 : ℝ) 1))) := by
  have := h.isProbabilityMeasure_map
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hK
  have hm := hK.aestronglyMeasurable (μ := (volume.restrict (Ioo (0 : ℝ) 1)).map q)
    measurableSet_Icc
  rw [Measure.restrict_eq_self_of_ae_mem h.ae_map_mem_Icc] at hm
  exact .of_bound hm C (h.ae_map_mem_Icc.mono hC)

/-- A continuous function of a monotone path is integrable. -/
theorem intervalIntegrable_comp {K : ℝ → ℝ} (hK : ContinuousOn K (Icc 0 T)) :
    IntervalIntegrable (fun u => K (q u)) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
    ((h.integrable_map_of_continuousOn hK).comp_aemeasurable h.aemeasurable)

/-- A continuous function of a monotone path is measurable. -/
theorem aestronglyMeasurable_comp {K : ℝ → ℝ} (hK : ContinuousOn K (Icc 0 T)) :
    AEStronglyMeasurable (fun u => K (q u)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (h.integrable_map_of_continuousOn hK).aestronglyMeasurable.comp_aemeasurable h.aemeasurable

/-- The mean of a monotone path with values in `[0, T]` is in `[0, T]`. -/
theorem integral_mem_Icc : ∫ u in (0 : ℝ)..1, q u ∈ Icc 0 T := by
  constructor
  · simpa using intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (intervalIntegrable_const (c := (0 : ℝ))) h.intervalIntegrable fun u hu => (h.mem_Icc u hu).1
  · simpa using intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one h.intervalIntegrable
      (intervalIntegrable_const (c := T)) fun u hu => (h.mem_Icc u hu).2

/-- If a monotone path with values in `[0, T]` is almost everywhere equal to a constant `c`, then
`c` is in `[0, T]`. -/
theorem mem_Icc_of_ae_eq_const {c : ℝ} (hc : q =ᵐ[volume.restrict (Ioo 0 1)] fun _ => c) :
    c ∈ Icc 0 T := by
  have : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := ae_neBot.2 (by simp)
  obtain ⟨u, h1, h2⟩ := (hc.and (ae_restrict_mem measurableSet_Ioo)).exists
  simpa only [h1] using h.mem_Icc u h2

/-- A monotone path with values in `[0, T]` and the mean `T` is almost everywhere equal to `T`. -/
theorem ae_eq_of_integral_eq (hT : ∫ u in (0 : ℝ)..1, q u = T) :
    ∀ᵐ u ∂volume.restrict (Ioo 0 1), q u = T := by
  have h0 : ∫ u in Ioo (0 : ℝ) 1, (T - q u) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const h.intervalIntegrable, hT]
    simp
  exact ((integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
    sub_nonneg.2 (h.mem_Icc u hu).2) ((integrable_const T).sub h.integrableOn_Ioo)).1 h0).mono
      fun u hu => (sub_eq_zero.1 hu).symm

/-- The square of the distance of a monotone path to a constant is integrable. -/
theorem intervalIntegrable_sq_sub (c : ℝ) :
    IntervalIntegrable (fun u => (q u - c) ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine .of_bound (by simp) ((h.aemeasurable.sub_const c).pow_const 2).aestronglyMeasurable
    ((T + |c|) ^ 2) (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_)
  have hu := h.mem_Icc u hu
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left
    (abs_le.2 ⟨by linarith [hu.1, hu.2], hu.2⟩) _)) 2

/-- The second moment of a monotone path about a number `a`. -/
theorem integral_sq_sub_eq (a : ℝ) :
    ∫ u in (0 : ℝ)..1, (q u - a) ^ 2 =
      (∫ u in (0 : ℝ)..1, q u ^ 2) - 2 * a * (∫ u in (0 : ℝ)..1, q u) + a ^ 2 := by
  have i1 : IntervalIntegrable (fun u => q u ^ 2) volume 0 1 := by
    simpa only [sub_zero] using h.intervalIntegrable_sq_sub 0
  have i2 := h.intervalIntegrable.const_mul (2 * a)
  calc ∫ u in (0 : ℝ)..1, (q u - a) ^ 2 =
        ∫ u in (0 : ℝ)..1, (q u ^ 2 - 2 * a * q u + a ^ 2) :=
        intervalIntegral.integral_congr fun u _ => sub_sq' _ _ |>.trans (by ring)
    _ = _ := by
        rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
          intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul]
        simp

/-- The variance of a path is the second moment minus the square of the mean. -/
theorem integral_sub_mean_sq {c : ℝ} (hc : c = ∫ u in (0 : ℝ)..1, q u) :
    ∫ u in (0 : ℝ)..1, (q u - c) ^ 2 = (∫ u in (0 : ℝ)..1, q u ^ 2) - c ^ 2 := by
  rw [h.integral_sq_sub_eq, ← hc]
  ring

/-- The second moment of the distance to a constant `d` is the variance plus the square of the
distance of the mean to `d`. -/
theorem integral_sq_sub_eq_add {c : ℝ} (hc : c = ∫ u in (0 : ℝ)..1, q u) (d : ℝ) :
    ∫ u in (0 : ℝ)..1, (q u - d) ^ 2 = (∫ u in (0 : ℝ)..1, (q u - c) ^ 2) + (c - d) ^ 2 := by
  rw [h.integral_sub_mean_sq hc, h.integral_sq_sub_eq, ← hc]
  ring

/-- If monotone paths `p n` converge in mean to `q`, then their integrals converge. -/
theorem tendsto_integral {p : ℕ → ℝ → ℝ} (hp : ∀ n, IsMonotonePath T (p n))
    (hlim : Tendsto (fun n => ∫ u in (0 : ℝ)..1, |p n u - q u|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, p n u) atTop (𝓝 (∫ u in (0 : ℝ)..1, q u)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hlim)
  rw [← intervalIntegral.integral_sub (hp n).intervalIntegrable h.intervalIntegrable]
  exact intervalIntegral.abs_integral_le_integral_abs zero_le_one

/-- **Step paths on both sides of a monotone path.** For the partition of `[0, 1]` into `n` equal
intervals there are step paths `p ≤ q ≤ p'` with values in `[0, T]` and `∫ (p' - p) = T / n`. The
path `p` has on every interval the value of `q` at the left end point, and the value `0` on the
first interval. The path `p'` has the value of `q` at the right end point, and the value `T` on the
last interval. -/
theorem exists_isStepPath_le_le {n : ℕ} (hn : 0 < n) : ∃ ζ p p' : ℕ → ℝ,
    IsStepPath n ζ p ∧ IsStepPath n ζ p' ∧ p n ≤ T ∧ p' n ≤ T ∧
      (∀ u ∈ Ioo (0 : ℝ) 1, stepPath n ζ p u ≤ q u ∧ q u ≤ stepPath n ζ p' u) ∧
        ∫ u in (0 : ℝ)..1, (stepPath n ζ p' u - stepPath n ζ p u) = T / n := by
  have hT := h.nonneg_total
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- the extension of `q` by `0` and `T`
  set g : ℝ → ℝ := fun u => if u ≤ 0 then 0 else if 1 ≤ u then T else q u
  have hgq : ∀ u ∈ Ioo (0 : ℝ) 1, g u = q u := fun u hu => by
    simp [g, not_le.2 hu.1, not_le.2 hu.2]
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = T := by simp [g]
  have hgmem : ∀ u, g u ∈ Icc 0 T := fun u => by
    simp only [g]
    split_ifs with h0 h1
    exacts [⟨le_rfl, hT⟩, ⟨hT, le_rfl⟩, h.mem_Icc u ⟨not_le.1 h0, not_le.1 h1⟩]
  have hg : Monotone g := fun u v huv => by
    rcases le_or_gt u 0 with hu | hu
    · simpa [g, hu] using (hgmem v).1
    rcases le_or_gt 1 v with hv | hv
    · rw [show g v = T by simp [g, hv, not_le.2 (hu.trans_le huv)]]
      exact (hgmem u).2
    rw [hgq u ⟨hu, huv.trans_lt hv⟩, hgq v ⟨hu.trans_le huv, hv⟩]
    exact h.monotoneOn ⟨hu, huv.trans_lt hv⟩ ⟨hu.trans_le huv, hv⟩ huv
  clear_value g
  have ha : Monotone fun i : ℕ => g (i / n) := fun i j hij => hg (by gcongr)
  have hw : StrictMonoOn (fun i : ℕ => (i / n : ℝ)) (Iic n) := fun i _ j _ hij => by
    dsimp only; gcongr
  have h1 : IsStepPath n (fun i => i / n) fun i => g ((i - 1 : ℕ) / n) :=
    ⟨by simp, div_self hn'.ne', hw, by simp [hg0],
      (ha.comp fun i j hij => Nat.sub_le_sub_right hij 1).monotoneOn _⟩
  have h2 : IsStepPath n (fun i => i / n) fun i => g (i / n) :=
    ⟨by simp, div_self hn'.ne', hw, by simp [hg0], ha.monotoneOn _⟩
  refine ⟨_, _, _, h1, h2, (hgmem _).2, (hgmem _).2, fun u hu => ?_, ?_⟩
  · obtain ⟨i, hi, hiu⟩ := h1.exists_mem_Ico ⟨hu.1.le, hu.2⟩
    rw [h1.stepPath_of_mem_Ico hi hiu, h2.stepPath_of_mem_Ico hi hiu, ← hgq u hu]
    exact ⟨hg hiu.1, hg hiu.2.le⟩
  · have := h1.integral_eq_sum (g := fun u => stepPath n (fun i => i / n) (fun i => g (i / n)) u -
      stepPath n (fun i => i / n) (fun i => g ((i - 1 : ℕ) / n)) u)
      (c := fun i => g ((i + 1 : ℕ) / n) - g (i / n)) (fun i hi u hu => by
        rw [h1.stepPath_of_mem_Ico hi hu, h2.stepPath_of_mem_Ico hi hu]; simp) n.zero_le
    simp only [CharP.cast_eq_zero, zero_div] at this
    have hw (i : ℕ) : ((i + 1 : ℕ) : ℝ) / n - i / n = 1 / n := by push_cast; ring
    have htel := Finset.sum_range_sub (fun i : ℕ => g (i / n)) n
    simp only [div_self hn'.ne', hg1, Nat.cast_zero, zero_div, hg0, sub_zero] at htel
    simp only [this, hw, ← Finset.mul_sum, Nat.Ico_zero_eq_range, htel]
    ring

/-- **Density:** there are step paths `p n ≤ q ≤ p' n` with values in `[0, T]` that converge to `q`
in `L¹`. -/
theorem exists_seq_isStepPath : ∃ ζ p p' : ℕ → ℕ → ℝ,
    (∀ n, IsStepPath (n + 1) (ζ n) (p n) ∧ p n (n + 1) ≤ T ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, stepPath (n + 1) (ζ n) (p n) u ≤ q u) ∧
    (∀ n, IsStepPath (n + 1) (ζ n) (p' n) ∧ p' n (n + 1) ≤ T ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, q u ≤ stepPath (n + 1) (ζ n) (p' n) u) ∧
    Tendsto (fun n => ∫ u in (0 : ℝ)..1, |stepPath (n + 1) (ζ n) (p n) u - q u|) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ u in (0 : ℝ)..1, |stepPath (n + 1) (ζ n) (p' n) u - q u|) atTop
        (𝓝 0) := by
  choose ζ p p' hp hp' hT hT' hle hint using fun n : ℕ => h.exists_isStepPath_le_le n.succ_pos
  have hb : ∀ n, ∀ r : ℝ → ℝ, IntervalIntegrable r volume 0 1 → (∀ u ∈ Ioo (0 : ℝ) 1,
      |r u| ≤ stepPath (n + 1) (ζ n) (p' n) u - stepPath (n + 1) (ζ n) (p n) u) →
        ∫ u in (0 : ℝ)..1, |r u| ≤ T / (n + 1) := fun n r hr hru => by
    have hi := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hr.abs
      ((hp' n).monotone_stepPath.intervalIntegrable.sub
        (hp n).monotone_stepPath.intervalIntegrable) hru
    exact hi.trans_eq ((hint n).trans (by push_cast; rfl))
  have h0 : ∀ r : ℝ → ℝ, 0 ≤ ∫ u in (0 : ℝ)..1, |r u| := fun r =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  have hlim : Tendsto (fun n : ℕ => T / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T
  refine ⟨ζ, p, p', fun n => ⟨hp n, hT n, fun u hu => (hle n u hu).1⟩,
    fun n => ⟨hp' n, hT' n, fun u hu => (hle n u hu).2⟩,
    squeeze_zero (fun n => h0 _) (fun n => hb n _ ((hp n).monotone_stepPath.intervalIntegrable.sub
      h.intervalIntegrable) fun u hu => ?_) hlim,
    squeeze_zero (fun n => h0 _) (fun n => hb n _ ((hp' n).monotone_stepPath.intervalIntegrable.sub
      h.intervalIntegrable) fun u hu => ?_) hlim⟩
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hle n u hu).1)]
    linarith [(hle n u hu).2]
  · rw [abs_of_nonneg (sub_nonneg.2 (hle n u hu).2)]
    linarith [(hle n u hu).1]

end IsMonotonePath

/-- **Compactness of the monotone paths** (Helly's selection theorem): a sequence of monotone paths
with values in `[0, T]` has a subsequence that converges at every point of `(0, 1)` to a monotone
path. -/
theorem exists_subseq_isMonotonePath_tendsto {q : ℕ → ℝ → ℝ} (hq : ∀ n, IsMonotonePath T (q n)) :
    ∃ (φ : ℕ → ℕ) (ρ : ℝ → ℝ), StrictMono φ ∧ IsMonotonePath T ρ ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, Tendsto (fun n => q (φ n) u) atTop (𝓝 (ρ u)) := by
  obtain ⟨φ, hφ, ρ, hlim⟩ := TauCeti.exists_strictMono_forall_tendsto_of_monotoneOn
    (fun n => (hq n).monotoneOn) fun n u hu =>
      (abs_of_nonneg ((hq n).mem_Icc u hu).1).trans_le ((hq n).mem_Icc u hu).2
  exact ⟨φ, ρ, hφ, ⟨fun u hu v hv huv => le_of_tendsto_of_tendsto' (hlim u hu) (hlim v hv) fun n =>
    (hq _).monotoneOn hu hv huv, fun u hu => isClosed_Icc.mem_of_tendsto (hlim u hu)
      (.of_forall fun n => (hq _).mem_Icc u hu)⟩, hlim⟩

/-! ### The value at a monotone path -/

/-- A step path below `q` on `(0, 1)` has at least the value of `q`. -/
theorem monotonePathRecursion_le_stepPathRecursion (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (hq : ∀ u ∈ Ioo (0 : ℝ) 1, q u ≤ T) (h : IsStepPath k ζ p)
    (hle : ∀ u ∈ Ioo (0 : ℝ) 1, stepPath k ζ p u ≤ q u) :
    monotonePathRecursion f T q ≤ stepPathRecursion f T k ζ p := by
  refine ciInf_le (f := fun p : {p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) // IsStepPath p.1 p.2.1 p.2.2 ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, stepPath p.1 p.2.1 p.2.2 u ≤ q u} =>
      stepPathRecursion f T p.val.1 p.val.2.1 p.val.2.2) ⟨∫ y, f (√T * y) ∂gaussianReal 0 1, ?_⟩
    ⟨(k, ζ, p), h, hle⟩
  rintro _ ⟨r, rfl⟩
  exact (stepPathRecursion_mem_Icc_of_integrable hf hfi hfe r.property.1
    (r.property.1.value_le_of_forall_stepPath_le fun u hu =>
      (r.property.2 u hu).trans (hq u hu))).1

/-- There is a step path below every nonnegative path. -/
theorem nonempty_stepPath_le (hq : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ q u) :
    Nonempty {p : ℕ × (ℕ → ℝ) × (ℕ → ℝ) // IsStepPath p.1 p.2.1 p.2.2 ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, stepPath p.1 p.2.1 p.2.2 u ≤ q u} :=
  ⟨⟨(1, fun p => p, fun p => if p = 0 then 0 else 0), isStepPath_const le_rfl, fun u hu => by
    simpa [stepPath_def] using hq u hu⟩⟩

/-- The value at a monotone path is nonincreasing in the path, if `f(√T G)` and
`exp f(√T G)` are integrable. -/
theorem monotonePathRecursion_antitone_of_integrable (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (hq : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ q u) (hq' : ∀ u ∈ Ioo (0 : ℝ) 1, q' u ≤ T)
    (hle : ∀ u ∈ Ioo (0 : ℝ) 1, q u ≤ q' u) :
    monotonePathRecursion f T q' ≤ monotonePathRecursion f T q := by
  have := nonempty_stepPath_le hq
  exact le_ciInf fun r => monotonePathRecursion_le_stepPathRecursion hf hfi hfe hq' r.property.1
    fun u hu => (r.property.2 u hu).trans (hle u hu)

/-- A step path above `q` on `(0, 1)` has at most the value of `q`. -/
theorem stepPathRecursion_le_monotonePathRecursion (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (hq : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ q u) (h : IsStepPath k ζ p)
    (hT : p k ≤ T) (hle : ∀ u ∈ Ioo (0 : ℝ) 1, q u ≤ stepPath k ζ p u) :
    stepPathRecursion f T k ζ p ≤ monotonePathRecursion f T q := by
  have := nonempty_stepPath_le hq
  refine le_ciInf fun r => ?_
  have hr := fun u hu => (r.property.2 u hu).trans (hle u hu)
  refine stepPathRecursion_le_of_forall_integral_le_of_integrable hf hfi hfe r.property.1 h
    (r.property.1.value_le_of_forall_stepPath_le fun u hu => (hr u hu).trans
        ((h.stepPath_le u).trans hT))
    hT fun s hs => ?_
  exact intervalIntegral.integral_mono_on_of_le_Ioo hs.2
    r.property.1.monotone_stepPath.intervalIntegrable h.monotone_stepPath.intervalIntegrable
      fun u hu => hr u ⟨hs.1.trans_lt hu.1, hu.2⟩

/-- **Agreement:** at a step path the value is the value of the recursion. -/
theorem monotonePathRecursion_stepPath_of_integrable (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (h : IsStepPath k ζ p) (hT : p k ≤ T) :
    monotonePathRecursion f T (stepPath k ζ p) = stepPathRecursion f T k ζ p :=
  le_antisymm
    (monotonePathRecursion_le_stepPathRecursion hf hfi hfe
      (fun u _ => (h.stepPath_le u).trans hT) h fun _ _ => le_rfl)
    (stepPathRecursion_le_monotonePathRecursion hf hfi hfe (fun u _ => h.stepPath_nonneg u) h hT
      fun _ _ => le_rfl)

/-- **Agreement at step paths** for functions of linear growth. -/
theorem monotonePathRecursion_stepPath (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (h : IsStepPath k ζ p) (hT : p k ≤ T) :
    monotonePathRecursion f T (stepPath k ζ p) = stepPathRecursion f T k ζ p :=
  have hi := integrable_mul_and_integrable_exp_of_isBigO hf hO √T
  monotonePathRecursion_stepPath_of_integrable hf hi.1 hi.2 h hT

/-- The triangle inequality in `L¹(0, 1)`. -/
private theorem integral_abs_sub_le {a b c : ℝ → ℝ} (ha : IntervalIntegrable a volume 0 1)
    (hb : IntervalIntegrable b volume 0 1) (hc : IntervalIntegrable c volume 0 1) :
    ∫ u in (0 : ℝ)..1, |a u - c u| ≤
      (∫ u in (0 : ℝ)..1, |a u - b u|) + ∫ u in (0 : ℝ)..1, |c u - b u| := by
  rw [← intervalIntegral.integral_add (ha.sub hb).abs (hc.sub hb).abs]
  refine intervalIntegral.integral_mono_on zero_le_one (ha.sub hc).abs
    ((ha.sub hb).abs.add (hc.sub hb).abs) fun u _ => ?_
  rw [abs_sub_comm (c u)]
  exact abs_sub_le _ _ _

/-- **The value at a monotone path is the continuous extension** of the values at step paths: if
step paths with values in `[0, T]` converge to `q` in `L¹`, then their values converge to the value
at `q`. By the density of the step paths this property determines the value at `q`. -/
theorem tendsto_stepPathRecursion_monotonePathRecursion_of_integrable (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (h : IsMonotonePath T q) {ι : Type*} {l : Filter ι}
    {k : ι → ℕ} {ζ p : ι → ℕ → ℝ} (hp : ∀ i, IsStepPath (k i) (ζ i) (p i))
    (hT : ∀ i, p i (k i) ≤ T)
    (hlim : Tendsto (fun i => ∫ u in (0 : ℝ)..1, |stepPath (k i) (ζ i) (p i) u - q u|) l (𝓝 0)) :
    Tendsto (fun i => stepPathRecursion f T (k i) (ζ i) (p i)) l
      (𝓝 (monotonePathRecursion f T q)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hb⟩ :=
    exists_pos_forall_abs_stepPathRecursion_sub_lt_of_integrable hf hfi hfe (half_pos hε)
  obtain ⟨ξ, r, r', hr, hr', hlr, hlr'⟩ := h.exists_seq_isStepPath
  obtain ⟨n, hn, hn'⟩ := ((hlr.eventually_lt_const (half_pos hδ)).and
    (hlr'.eventually_lt_const (half_pos hδ))).exists
  have hqi := h.intervalIntegrable
  have hi := fun {k ζ p} (h : IsStepPath k ζ p) =>
    h.monotone_stepPath.intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have h1 := hb (hr n).1 (hr' n).1 (hr n).2.1 (hr' n).2.1
    ((integral_abs_sub_le (hi (hr' n).1) hqi (hi (hr n).1)).trans_lt (by linarith))
  have h2 := monotonePathRecursion_le_stepPathRecursion hf hfi hfe
    (fun u hu => (h.mem_Icc u hu).2) (hr n).1 (hr n).2.2
  have h3 := stepPathRecursion_le_monotonePathRecursion hf hfi hfe
    (fun u hu => (h.mem_Icc u hu).1) (hr' n).1 (hr' n).2.1 (hr' n).2.2
  filter_upwards [hlim.eventually_lt_const (half_pos hδ)] with i hi'
  have h4 := hb (hr n).1 (hp i) (hr n).2.1 (hT i)
    ((integral_abs_sub_le (hi (hp i)) hqi (hi (hr n).1)).trans_lt (by linarith))
  rw [Real.dist_eq]
  have h1 := abs_lt.1 h1
  have h4 := abs_lt.1 h4
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- **The value at a monotone path is the continuous extension** of the values at step paths, for
functions of linear growth. -/
theorem tendsto_stepPathRecursion_monotonePathRecursion (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (h : IsMonotonePath T q) {ι : Type*} {l : Filter ι}
    {k : ι → ℕ} {ζ p : ι → ℕ → ℝ} (hp : ∀ i, IsStepPath (k i) (ζ i) (p i))
    (hT : ∀ i, p i (k i) ≤ T)
    (hlim : Tendsto (fun i => ∫ u in (0 : ℝ)..1, |stepPath (k i) (ζ i) (p i) u - q u|) l (𝓝 0)) :
    Tendsto (fun i => stepPathRecursion f T (k i) (ζ i) (p i)) l
      (𝓝 (monotonePathRecursion f T q)) :=
  have hi := integrable_mul_and_integrable_exp_of_isBigO hf hO √T
  tendsto_stepPathRecursion_monotonePathRecursion_of_integrable hf hi.1 hi.2 h hp hT hlim

/-- A bound of the function is a bound of the value at every monotone path. -/
theorem abs_monotonePathRecursion_le (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    (h : IsMonotonePath T q) : |monotonePathRecursion f T q| ≤ C := by
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := h.exists_seq_isStepPath
  exact le_of_tendsto' (tendsto_stepPathRecursion_monotonePathRecursion hf
    (isBigO_one_add_abs_of_forall_abs_le hC) h (fun n => (hr n).1) (fun n => (hr n).2.1) hlr).abs
      fun _ => abs_stepPathRecursion_le hf hC _ _ _ _

/-- The value at every monotone path is zero for the function zero. -/
theorem monotonePathRecursion_zero (h : IsMonotonePath T q) :
    monotonePathRecursion (fun _ => 0) T q = 0 := by
  simpa using abs_monotonePathRecursion_le (f := fun _ => 0) measurable_const (C := 0) (by simp) h

/-- **The tail order** (Eq. (3.9)) for monotone paths, if `f(√T G)` and `exp f(√T G)` are
integrable: if `∫ q ≤ ∫ q'` over `[s, 1]` for every `s ∈ [0, 1]`, then the value at `q'` is at most
the value at `q`. -/
theorem monotonePathRecursion_le_of_forall_integral_le (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (h : IsMonotonePath T q) (h' : IsMonotonePath T q')
    (hle : ∀ s ∈ Icc (0 : ℝ) 1, ∫ u in s..1, q u ≤ ∫ u in s..1, q' u) :
    monotonePathRecursion f T q' ≤ monotonePathRecursion f T q := by
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := h.exists_seq_isStepPath
  obtain ⟨ξ', -, r', -, hr', -, hlr'⟩ := h'.exists_seq_isStepPath
  refine le_of_tendsto_of_tendsto'
    (tendsto_stepPathRecursion_monotonePathRecursion_of_integrable hf hfi hfe h'
      (fun n => (hr' n).1) (fun n => (hr' n).2.1) hlr')
    (tendsto_stepPathRecursion_monotonePathRecursion_of_integrable hf hfi hfe h
      (fun n => (hr n).1) (fun n => (hr n).2.1) hlr) fun n => ?_
  refine stepPathRecursion_le_of_forall_integral_le_of_integrable hf hfi hfe (hr n).1 (hr' n).1
    (hr n).2.1 (hr' n).2.1 fun s hs => ?_
  have hsub : uIcc s 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hs.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hs.1
  calc ∫ u in s..1, stepPath (n + 1) (ξ n) (r n) u ≤ ∫ u in s..1, q u :=
        intervalIntegral.integral_mono_on_of_le_Ioo hs.2
          (hr n).1.monotone_stepPath.intervalIntegrable (h.intervalIntegrable.mono_set hsub)
            fun u hu => (hr n).2.2 u ⟨hs.1.trans_lt hu.1, hu.2⟩
    _ ≤ ∫ u in s..1, q' u := hle s hs
    _ ≤ _ := intervalIntegral.integral_mono_on_of_le_Ioo hs.2
          (h'.intervalIntegrable.mono_set hsub) (hr' n).1.monotone_stepPath.intervalIntegrable
            fun u hu => (hr' n).2.2 u ⟨hs.1.trans_lt hu.1, hu.2⟩

/-- **The tail order follows from the nodes.** Let `q` be nondecreasing on `(0, 1)` and integrable.
If the tail integrals of a step path are at most those of `q` at the nodes `ζ j` of its partition,
then they are at most those of `q` at every `s ∈ [0, 1]`: on each interval of the partition, the
difference of the tails is concave in `s`. -/
theorem IsStepPath.integral_le_of_forall_node (h : IsStepPath k ζ p) (hq : MonotoneOn q (Ioo 0 1))
    (hqi : IntervalIntegrable q volume 0 1)
    (hle : ∀ j ≤ k, ∫ u in ζ j..1, stepPath k ζ p u ≤ ∫ u in ζ j..1, q u) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∫ u in s..1, stepPath k ζ p u ≤ ∫ u in s..1, q u := by
  have hpi : IntervalIntegrable (stepPath k ζ p) volume 0 1 :=
    h.monotone_stepPath.intervalIntegrable
  have hsub : ∀ {c d : ℝ}, c ∈ Icc (0 : ℝ) 1 → d ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun u => q u - stepPath k ζ p u) volume c d := fun hc hd =>
    (hqi.sub hpi).mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hc) (Icc_subset_uIcc hd))
  have hD : ∀ s ∈ Icc (0 : ℝ) 1, (∫ u in s..1, q u) - ∫ u in s..1, stepPath k ζ p u =
      ∫ u in s..1, (q u - stepPath k ζ p u) := fun s hs =>
    (intervalIntegral.integral_sub (hqi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hs)
      (Icc_subset_uIcc (right_mem_Icc.2 zero_le_one))))
      (hpi.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hs)
      (Icc_subset_uIcc (right_mem_Icc.2 zero_le_one))))).symm
  have hmem : ∀ {j}, j ≤ k → ζ j ∈ Icc (0 : ℝ) 1 := fun hj =>
    ⟨h.weight_nonneg hj, h.weight_le_one hj⟩
  have hnode : ∀ s ∈ Icc (ζ 0) (ζ k),
      0 ≤ (∫ u in s..1, q u) - ∫ u in s..1, stepPath k ζ p u := by
    refine nonneg_of_forall_concaveOn_Icc_succ (h.strictMonoOn_weight.monotoneOn)
      (fun i hi => ?_) (fun j hj => sub_nonneg.2 (hle j hj))
    have ha := hmem hi.le
    have hb := hmem (Nat.succ_le_of_lt hi)
    have hmono : MonotoneOn (fun u => q u - stepPath k ζ p u) (Ioo (ζ i) (ζ (i + 1))) :=
      fun u hu v hv huv => by
        have hIoo : Ioo (ζ i) (ζ (i + 1)) ⊆ Ioo 0 1 := Ioo_subset_Ioo ha.1 hb.2
        simp only [h.stepPath_of_mem_Ico hi (Ioo_subset_Ico_self hu),
          h.stepPath_of_mem_Ico hi (Ioo_subset_Ico_self hv)]
        exact sub_le_sub_right (hq (hIoo hu) (hIoo hv) huv) _
    refine ((hmono.concaveOn_intervalIntegral_left (hsub ha hb)).add_const
      (∫ u in ζ (i + 1)..1, (q u - stepPath k ζ p u))).congr fun s hs => ?_
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
    rw [hD s hs01, ← intervalIntegral.integral_add_adjacent_intervals (hsub hs01 hb)
      (hsub hb (right_mem_Icc.2 zero_le_one)), Pi.add_apply]
  intro s hs
  rw [h.weight_zero, h.weight_last] at hnode
  exact sub_nonneg.1 (hnode s hs)

/-- **The tail order at the nodes** (OpenAI, end of the proof of Proposition 5.1): if a monotone
path `q` has tail integrals at least those of a step path at the nodes of its partition, then the
value of the recursion at `q` is at most the value at the step path. -/
theorem monotonePathRecursion_le_stepPathRecursion_of_forall_node (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (h : IsStepPath k ζ p) (hT : p k ≤ T) (hq : IsMonotonePath T q)
    (hle : ∀ j ≤ k, ∫ u in ζ j..1, stepPath k ζ p u ≤ ∫ u in ζ j..1, q u) :
    monotonePathRecursion f T q ≤ stepPathRecursion f T k ζ p := by
  rw [← monotonePathRecursion_stepPath_of_integrable hf hfi hfe h hT]
  exact monotonePathRecursion_le_of_forall_integral_le hf hfi hfe (h.isMonotonePath hT) hq
    (h.integral_le_of_forall_node hq.monotoneOn hq.intervalIntegrable hle)

/-- The value depends only on the path almost everywhere on `(0, 1)`, if `f(√T G)` and
`exp f(√T G)` are integrable. -/
theorem monotonePathRecursion_congr_ae_of_integrable (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (h : IsMonotonePath T q) (h' : IsMonotonePath T q') (hae : q =ᵐ[volume.restrict (Ioo 0 1)] q') :
    monotonePathRecursion f T q = monotonePathRecursion f T q' := by
  have e : ∀ s ∈ Icc (0 : ℝ) 1, ∫ u in s..1, q u = ∫ u in s..1, q' u := fun s hs => by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hs.2, ← ae_restrict_iff' measurableSet_Ioc,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hs.1) le_rfl) hae
  exact le_antisymm
    (monotonePathRecursion_le_of_forall_integral_le hf hfi hfe h' h fun s hs => (e s hs).ge)
    (monotonePathRecursion_le_of_forall_integral_le hf hfi hfe h h' fun s hs => (e s hs).le)

/-- The value depends only on the path almost everywhere on `(0, 1)`, for functions of linear
growth. -/
theorem monotonePathRecursion_congr_ae (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (h : IsMonotonePath T q) (h' : IsMonotonePath T q') (hae : q =ᵐ[volume.restrict (Ioo 0 1)] q') :
    monotonePathRecursion f T q = monotonePathRecursion f T q' :=
  have hi := integrable_mul_and_integrable_exp_of_isBigO hf hO √T
  monotonePathRecursion_congr_ae_of_integrable hf hi.1 hi.2 h h' hae

/-- A bound that depends continuously on the `L¹` distance passes from step paths to monotone
paths. -/
private theorem abs_monotonePathRecursion_sub_le_of_tendsto (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (h : IsMonotonePath T q) (h' : IsMonotonePath T q') {δ C : ℝ}
    (hlt : ∫ u in (0 : ℝ)..1, |q' u - q u| < δ)
    (hb : ∀ {k k' : ℕ} {ζ ζ' p p' : ℕ → ℝ}, IsStepPath k ζ p → IsStepPath k' ζ' p' → p k ≤ T →
      p' k' ≤ T → ∫ u in (0 : ℝ)..1, |stepPath k' ζ' p' u - stepPath k ζ p u| < δ →
        |stepPathRecursion f T k' ζ' p' - stepPathRecursion f T k ζ p| ≤ C) :
    |monotonePathRecursion f T q' - monotonePathRecursion f T q| ≤ C := by
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := h.exists_seq_isStepPath
  obtain ⟨ξ', r', -, hr', -, hlr', -⟩ := h'.exists_seq_isStepPath
  have hi := fun {k ζ p} (h : IsStepPath k ζ p) =>
    h.monotone_stepPath.intervalIntegrable (μ := volume) (a := 0) (b := 1)
  refine le_of_tendsto ((tendsto_stepPathRecursion_monotonePathRecursion_of_integrable hf hfi hfe h'
    (fun n => (hr' n).1) (fun n => (hr' n).2.1) hlr').sub
      (tendsto_stepPathRecursion_monotonePathRecursion_of_integrable hf hfi hfe h
        (fun n => (hr n).1) (fun n => (hr n).2.1) hlr)).abs ?_
  have hlim := (hlr'.add_const (∫ u in (0 : ℝ)..1, |q' u - q u|)).add hlr
  rw [zero_add, add_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hlt] with n hn
  refine hb (hr n).1 (hr' n).1 (hr n).2.1 (hr' n).2.1 (lt_of_le_of_lt ?_ hn)
  refine (integral_abs_sub_le (hi (hr' n).1) h.intervalIntegrable (hi (hr n).1)).trans
    (add_le_add_left ?_ _)
  refine (integral_abs_sub_le (hi (hr' n).1) h'.intervalIntegrable h.intervalIntegrable).trans_eq ?_
  simp only [abs_sub_comm]

/-- **The value is Lipschitz in `L¹`** (Eq. (3.7)) on monotone paths, for a Lipschitz function. -/
theorem abs_monotonePathRecursion_sub_le {D : ℝ≥0} (hf : LipschitzWith D f)
    (h : IsMonotonePath T q) (h' : IsMonotonePath T q') :
    |monotonePathRecursion f T q' - monotonePathRecursion f T q| ≤
      D ^ 2 / 2 * ∫ u in (0 : ℝ)..1, |q' u - q u| := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hi := integrable_mul_and_integrable_exp_of_isBigO hf.continuous.measurable
    hf.isBigO_one_add_abs √T
  refine abs_monotonePathRecursion_sub_le_of_tendsto hf.continuous.measurable hi.1 hi.2 h h'
    (δ := (∫ u in (0 : ℝ)..1, |q' u - q u|) + ε / (D ^ 2 + 1))
    (lt_add_of_pos_right _ (by positivity)) fun hp hp' hT hT' hlt => ?_
  calc _ ≤ _ := abs_stepPathRecursion_sub_le hf hp hp' hT hT'
    _ ≤ (D : ℝ) ^ 2 / 2 * ((∫ u in (0 : ℝ)..1, |q' u - q u|) + ε / (D ^ 2 + 1)) := by gcongr
    _ ≤ _ := by
        have : (D : ℝ) ^ 2 / 2 * (ε / (D ^ 2 + 1)) ≤ (D ^ 2 + 1) * (ε / (D ^ 2 + 1)) := by
          gcongr; linarith [sq_nonneg (D : ℝ)]
        rw [mul_div_cancel₀ ε (by positivity : (D : ℝ) ^ 2 + 1 ≠ 0)] at this
        linarith

/-- **The value is uniformly continuous in `L¹`** on monotone paths, if `f(√T G)` and
`exp f(√T G)` are integrable. -/
theorem exists_pos_forall_abs_monotonePathRecursion_sub_lt_of_integrable (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {q q' : ℝ → ℝ}, IsMonotonePath T q → IsMonotonePath T q' →
      ∫ u in (0 : ℝ)..1, |q' u - q u| < δ →
        |monotonePathRecursion f T q' - monotonePathRecursion f T q| < ε := by
  obtain ⟨δ, hδ, hb⟩ :=
    exists_pos_forall_abs_stepPathRecursion_sub_lt_of_integrable hf hfi hfe (half_pos hε)
  exact ⟨δ, hδ, fun h h' hlt => (abs_monotonePathRecursion_sub_le_of_tendsto hf hfi hfe h h' hlt
    fun hp hp' hT hT' hlt => (hb hp hp' hT hT' hlt).le).trans_lt (half_lt_self hε)⟩

/-- **The value is uniformly continuous in `L¹`** on monotone paths, for every measurable function
of linear growth. -/
theorem exists_pos_forall_abs_monotonePathRecursion_sub_lt (hf : Measurable f)
    (hO : f =O[⊤] fun x => 1 + |x|) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {q q' : ℝ → ℝ}, IsMonotonePath T q → IsMonotonePath T q' →
      ∫ u in (0 : ℝ)..1, |q' u - q u| < δ →
        |monotonePathRecursion f T q' - monotonePathRecursion f T q| < ε :=
  have hi := integrable_mul_and_integrable_exp_of_isBigO hf hO √T
  exists_pos_forall_abs_monotonePathRecursion_sub_lt_of_integrable hf hi.1 hi.2 hε

/-- **The value at a monotone path is between `𝔼 f(√T G)` and `log 𝔼 exp f(√T G)`.** -/
theorem monotonePathRecursion_mem_Icc_of_integrable (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (h : IsMonotonePath T q) : monotonePathRecursion f T q ∈
      Icc (∫ y, f (√T * y) ∂gaussianReal 0 1)
        (Real.log (∫ y, Real.exp (f (√T * y)) ∂gaussianReal 0 1)) := by
  obtain ⟨ξ, r, -, hr, -, hlr, -⟩ := h.exists_seq_isStepPath
  exact isClosed_Icc.mem_of_tendsto (tendsto_stepPathRecursion_monotonePathRecursion_of_integrable
    hf hfi hfe h (fun n => (hr n).1) (fun n => (hr n).2.1) hlr) (.of_forall fun n =>
      stepPathRecursion_mem_Icc_of_integrable hf hfi hfe (hr n).1 (hr n).2.1)

/-- **The bounds of the value at a monotone path** for functions of linear growth. -/
theorem monotonePathRecursion_mem_Icc (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (h : IsMonotonePath T q) : monotonePathRecursion f T q ∈
      Icc (∫ y, f (√T * y) ∂gaussianReal 0 1)
        (Real.log (∫ y, Real.exp (f (√T * y)) ∂gaussianReal 0 1)) :=
  have hi := integrable_mul_and_integrable_exp_of_isBigO hf hO √T
  monotonePathRecursion_mem_Icc_of_integrable hf hi.1 hi.2 h

/-- **A bound for two functions passes from step paths to monotone paths.** No condition on the
functions is needed, because the value at a monotone path is an infimum over step paths. With
`eventually_forall_abs_stepPathRecursion_sub_lt` this gives the uniform approximation of the value
over all monotone paths (Lemma 8.1). -/
theorem abs_monotonePathRecursion_sub_le_of_forall_stepPath {g : ℝ → ℝ} {C : ℝ}
    (hC : ∀ (k : ℕ) (ζ p : ℕ → ℝ), IsStepPath k ζ p → p k ≤ T →
      |stepPathRecursion g T k ζ p - stepPathRecursion f T k ζ p| ≤ C) (h : IsMonotonePath T q) :
    |monotonePathRecursion g T q - monotonePathRecursion f T q| ≤ C := by
  have := nonempty_stepPath_le fun u hu => (h.mem_Icc u hu).1
  exact abs_iInf_sub_iInf_le fun r => hC _ _ _ r.property.1
    (r.property.1.value_le_of_forall_stepPath_le fun u hu =>
      (r.property.2 u hu).trans (h.mem_Icc u hu).2)

/-- The value at a monotone path is nondecreasing in the function, for integrable functions. -/
theorem monotonePathRecursion_le_monotonePathRecursion_of_integrable {g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfg : ∀ x, f x ≤ g x)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (hgi : Integrable (fun y => g (√T * y)) (gaussianReal 0 1))
    (hge : Integrable (fun y => Real.exp (g (√T * y))) (gaussianReal 0 1))
    (h : IsMonotonePath T q) : monotonePathRecursion f T q ≤ monotonePathRecursion g T q := by
  have := nonempty_stepPath_le fun u hu => (h.mem_Icc u hu).1
  refine le_ciInf fun r => (monotonePathRecursion_le_stepPathRecursion hf hfi hfe
    (fun u hu => (h.mem_Icc u hu).2) r.property.1 r.property.2).trans ?_
  exact stepPathRecursion_le_stepPathRecursion_of_integrable hf hg hfg hfi hgi hge r.property.1
    (r.property.1.value_le_of_forall_stepPath_le fun u hu =>
      (r.property.2 u hu).trans (h.mem_Icc u hu).2)

/-- **The value at a monotone path depends only on the terminal function up to null sets:** two
measurable functions with `f(√T G) = g(√T G)` almost surely have the same value, if `f(√T G)` and
`exp f(√T G)` are integrable. -/
theorem monotonePathRecursion_congr_of_ae_eq {g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (hfg : (fun y => f (√T * y)) =ᵐ[gaussianReal 0 1] fun y => g (√T * y))
    (h : IsMonotonePath T q) : monotonePathRecursion f T q = monotonePathRecursion g T q :=
  (sub_eq_zero.1 (abs_nonpos_iff.1 (abs_monotonePathRecursion_sub_le_of_forall_stepPath
    (fun k ζ p hp hT => by
      rw [stepPathRecursion_congr_of_ae_eq hf hg hfi hfe hfg hp hT, sub_self, abs_zero]) h))).symm

/-- The value of the recursion at a constant path, if `f(√T G)` and `exp f(√T G)` are
integrable. -/
theorem monotonePathRecursion_const_of_integrable {c : ℝ} (hf : Measurable f)
    (hfi : Integrable (fun y => f (√T * y)) (gaussianReal 0 1))
    (hfe : Integrable (fun y => Real.exp (f (√T * y))) (gaussianReal 0 1))
    (hc : c ∈ Icc 0 T) :
    monotonePathRecursion f T (fun _ => c) = ∫ x, Real.log (∫ y, Real.exp
      (f (√c * x + √(T - c) * y)) ∂gaussianReal 0 1) ∂gaussianReal 0 1 := by
  have hs := isStepPath_const hc.1
  rw [← monotonePathRecursion_congr_ae_of_integrable hf hfi hfe
    (hs.isMonotonePath (by simpa using hc.2)) (.const hc)
    ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => stepPath_const c hu.1.le),
    monotonePathRecursion_stepPath_of_integrable hf hfi hfe hs (by simpa using hc.2),
    stepPathRecursion_of_one_interval _ _ hs]
  simp

/-- The value of the recursion at a constant path, for a bounded function. -/
theorem monotonePathRecursion_const_of_abs_le {f : ℝ → ℝ} {C T c : ℝ} (hf : Measurable f)
    (hC : ∀ x, |f x| ≤ C) (hc : c ∈ Icc 0 T) :
    monotonePathRecursion f T (fun _ => c) = ∫ x, Real.log (∫ y, Real.exp
      (f (√c * x + √(T - c) * y)) ∂gaussianReal 0 1) ∂gaussianReal 0 1 :=
  have hi := integrable_mul_and_integrable_exp_of_isBigO hf
    (isBigO_one_add_abs_of_forall_abs_le hC) √T
  monotonePathRecursion_const_of_integrable hf hi.1 hi.2 hc

end SpinGlasses
