/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.OverlapLawFunctional
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ConvexityInLaw
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PathFunctionalSemicontinuity
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathVariance

/-!
# The Parisi functional is convex in the order parameter

The Parisi functional of the Sherrington-Kirkpatrick model and of the mixed `p`-spin models has one
continuous extension `F` to all laws `μ` on `[0, 1]`. Let `q` be the quantile path of `μ`. This file
proves the formula
`F(μ) = V(Cz ∘ q) - (Cy 1 - ∫ Cy dμ) / 2`,
where `V` is the value of the recursion at a monotone path, with the function `log 2 cosh` and the
total variance `Cz 1`. The levels of the Parisi functional start at the variance `Cz 0`. In the
formula for `V` the root variable of the variance `Cz 0` is one more level with the weight `0`.

The second term is affine in `μ`, and `V` is convex in the law of the path. So `F` is convex. For
the Sherrington-Kirkpatrick model this is a theorem of Auffinger and Chen. Their proof uses a
stochastic control problem in continuous time. The proof here uses only the recursion with finitely
many levels.

## Main results

* `SpinGlasses.parisiFunctional_eq_monotonePathRecursion_sub`: the formula for discrete laws.
* `SpinGlasses.parisiFunctional_extension_eq_monotonePathRecursion_sub`: the formula for all laws.
* `SpinGlasses.parisiFunctional_extension_le_sum`: the convexity of the extension.

## References

* A. Auffinger, W.-K. Chen, *The Parisi formula has a unique minimizer*, 2015.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace SpinGlasses

variable {Cz Cy : ℝ → ℝ} {r : ℕ} {ζ q : ℕ → ℝ}

/-- The function `log 2 cosh` is convex. -/
private theorem convexOn_log_two_mul_cosh :
    ConvexOn ℝ univ fun x => Real.log (2 * Real.cosh x) :=
  (Real.convexOn_log_cosh.add_const (Real.log 2)).congr fun x _ => by
    rw [Pi.add_apply, Real.log_mul two_ne_zero (Real.cosh_pos x).ne', add_comm]

/-- A nondecreasing function `C` with `0 ≤ C 0` maps monotone paths to monotone paths. -/
theorem IsMonotonePath.comp_monotoneOn {C p : ℝ → ℝ} {T : ℝ} (hp : IsMonotonePath T p)
    (hC : MonotoneOn C (Icc 0 T)) (h0 : 0 ≤ C 0) : IsMonotonePath (C T) fun u => C (p u) where
  monotoneOn := fun u hu v hv huv => hC (hp.mem_Icc u hu) (hp.mem_Icc v hv)
    (hp.monotoneOn hu hv huv)
  mem_Icc := fun u hu => by
    have h := hp.mem_Icc u hu
    exact ⟨h0.trans (hC ⟨le_rfl, hp.nonneg_total⟩ h h.1), hC h ⟨hp.nonneg_total, le_rfl⟩ h.2⟩

/-- Summation by parts for the values `a` and the increments of `P`. -/
private theorem sum_increment_mul_eq (P a : ℕ → ℝ) (r : ℕ) :
    ∑ p ∈ Finset.range (r + 1), (P (p + 1) - P p) * a p =
      P (r + 1) * a r - P 0 * a 0 - ∑ p ∈ Finset.range r, P (p + 1) * (a (p + 1) - a p) := by
  induction r with
  | zero => simp [sub_mul]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ r]
    ring

/-- The second term of the Parisi functional is an integral over the step path of the cascade. -/
private theorem sum_mul_sub_eq_sub_integral
    (hstep : IsStepPath (r + 1) cascadePartition[r, ζ] fun i => q (i - 1)) :
    ∑ p ∈ Finset.range r, ζ p * (Cy (q (p + 1)) - Cy (q p)) = Cy (q r) - ∫ u in (0 : ℝ)..1,
      Cy (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u) := by
  have h4 := sum_increment_mul_eq cascadePartition[r, ζ] (fun p => Cy (q p)) r
  have h5 : ∑ p ∈ Finset.range r, cascadePartition[r, ζ] (p + 1) *
      (Cy (q (p + 1)) - Cy (q p)) = ∑ p ∈ Finset.range r, ζ p * (Cy (q (p + 1)) - Cy (q p)) :=
    Finset.sum_congr rfl fun p hp => by
      simp [Nat.succ_le_of_lt (Finset.mem_range.1 hp)]
  rw [h5] at h4
  rw [(hstep.integral_comp_eq_sum Cy).trans h4, hstep.weight_last, hstep.weight_zero]
  ring

/-- **The Parisi functional of a discrete order parameter as a value at a path.** The order
parameter is the step path of the cascade with the parameters `ζ` and `q`. The root variable, with
the variance `Cz 0`, is a level with the weight `0`. -/
theorem parisiFunctional_eq_monotonePathRecursion_sub (Cy : ℝ → ℝ)
    (hzm : MonotoneOn Cz (Icc 0 1)) (hz0 : 0 ≤ Cz 0) (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Iio r)) (hq : MonotoneOn q (Iic r))
    (hq0 : q 0 = 0) (hqr : q r = 1) :
    parisiFunctional Cz Cy r ζ q =
      monotonePathRecursion (fun x => Real.log (2 * Real.cosh x)) (Cz 1)
          (fun u => Cz (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u)) -
        (Cy 1 - ∫ u in (0 : ℝ)..1,
          Cy (stepPath (r + 1) cascadePartition[r, ζ] (fun i => q (i - 1)) u)) / 2 := by
  have hstep := isStepPath_cascade hζ0 hζ1 hmono hq hq0
  have hqm (p : ℕ) (hp : p ≤ r) : q p ∈ Icc (0 : ℝ) 1 :=
    ⟨hq0 ▸ hq (Nat.zero_le r) hp p.zero_le, hqr ▸ hq hp (le_refl r) hp⟩
  set τ : ℕ → ℝ := fun p => if p = 0 then 0 else Cz (q (p - 1)) with hτd
  have hτ : MonotoneOn τ (Iic (r + 1)) := fun a ha b hb hab => by
    rw [mem_Iic] at ha hb
    simp only [hτd]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hz0.trans (hzm ⟨le_rfl, zero_le_one⟩ (hqm _ (by omega)) (hqm _ (by omega)).1)
    · omega
    · exact hzm (hqm _ (by omega)) (hqm _ (by omega)) (hq (by rw [mem_Iic]; omega)
        (by rw [mem_Iic]; omega) (by omega))
  have hstep' : IsStepPath (r + 1) cascadePartition[r, ζ] τ :=
    ⟨hstep.weight_zero, hstep.weight_last, hstep.strictMonoOn_weight, by simp [hτd], hτ⟩
  have h1 := parisiRecursion_eq_monotonePathRecursion (r := r + 1) (τ := τ)
    (ζ := cascadePartition[r, ζ]) Real.lipschitzWith_log_two_mul_cosh
    (fun p hp => ⟨hstep.weight_nonneg hp.le, hstep.weight_le_one hp.le⟩)
    (hstep.strictMonoOn_weight.monotoneOn.mono fun _ hp => mem_Iic.2 (le_of_lt hp)) hτ
    (by simp [hτd])
  have hlast : τ (r + 1) = Cz 1 := by simp [hτd, hqr]
  have h2 : ∫ x, parisiRecursion (fun y => Real.log (2 * Real.cosh y)) r ζ
      (fun p => √(Cz (q (p + 1)) - Cz (q p))) (√(Cz (q 0)) * x) ∂gaussianReal 0 1 =
        parisiRecursion (fun x => Real.log (2 * Real.cosh x)) (r + 1) cascadePartition[r, ζ]
          (fun p => √(τ (p + 1) - τ p)) 0 := by
    rw [parisiRecursion_succ, ite_eq_left rfl, logMeanExp_zero]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [show 0 + √(τ (0 + 1) - τ 0) * x = √(Cz (q 0)) * x by simp [hτd]]
    refine congrFun (parisiRecursion_congr _ (fun p hp => ?_) fun p _ => ?_) _
    · simp [Nat.succ_le_of_lt hp]
    · simp [hτd]
  rw [parisiFunctional, h2, h1, hlast]
  congr 1
  · refine monotonePathRecursion_congr_ae
      Real.lipschitzWith_log_two_mul_cosh.continuous.measurable
      Real.lipschitzWith_log_two_mul_cosh.isBigO_one_add_abs
      (hlast ▸ isMonotonePath_sum_ite hτ (by simp [hτd]) _) ?_
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
    · exact (hstep.isMonotonePath (by simp [hqr])).comp_monotoneOn hzm hz0
    · obtain ⟨i, hi, hui⟩ := hstep.exists_mem_Ico ⟨hu.1.le, hu.2⟩
      dsimp only
      rw [hstep.stepPath_of_mem_Ico hi hui]
      refine (hstep'.stepPath_of_mem_Ico hi hui).trans ?_
      simp [hτd]
  · rw [sum_mul_sub_eq_sub_integral hstep, hqr]

/-- Every law on `[0, 1]` is the law of a monotone path, its quantile path. -/
theorem exists_isMonotonePath_map_eq (ν : ProbabilityMeasure (Icc (0 : ℝ) 1)) :
    ∃ q, IsMonotonePath 1 q ∧
      (volume.restrict (Ioo (0 : ℝ) 1)).map q = (ν : Measure (Icc (0 : ℝ) 1)).map (↑) := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := (ν : Measure (Icc (0 : ℝ) 1)))
    measurable_subtypeVal.aemeasurable).2 inferInstance
  obtain ⟨q, h1, h2, h3⟩ := exists_monotoneOn_map_restrict_Ioo_eq
    ((ae_map_iff (μ := (ν : Measure (Icc (0 : ℝ) 1))) measurable_subtypeVal.aemeasurable
      measurableSet_Icc).2 (ae_of_all _ fun x => x.property))
  exact ⟨q, ⟨h1, h2⟩, h3⟩

/-- The integral of a continuous function along a monotone path is an integral for the law of the
path. -/
theorem IsMonotonePath.integral_comp_eq_integral {C q : ℝ → ℝ} (hq : IsMonotonePath 1 q)
    (hC : ContinuousOn C (Icc 0 1)) {μ : ProbabilityMeasure (Icc (0 : ℝ) 1)}
    (hμ : (volume.restrict (Ioo (0 : ℝ) 1)).map q = (μ : Measure (Icc (0 : ℝ) 1)).map (↑)) :
    ∫ u in (0 : ℝ)..1, C (q u) = ∫ x, C x ∂(μ : Measure (Icc (0 : ℝ) 1)) := by
  have hm : AEStronglyMeasurable C ((μ : Measure (Icc (0 : ℝ) 1)).map (↑)) := by
    have h1 := hC.aestronglyMeasurable (μ :=
      (μ : Measure (Icc (0 : ℝ) 1)).map (↑)) measurableSet_Icc
    rwa [Measure.restrict_eq_self_of_ae_mem ((ae_map_iff measurable_subtypeVal.aemeasurable
      measurableSet_Icc).2 (ae_of_all _ fun x => x.property))] at h1
  rw [← integral_map measurable_subtypeVal.aemeasurable hm, ← hμ,
    integral_map hq.aemeasurable (hμ ▸ hm), intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- **The Parisi functional of a law as a value at its quantile path.** Let `F` be the continuous
extension of the Parisi functional to all laws `μ` on `[0, 1]`, and let `q` be a monotone path with
the law `μ`. Then `F(μ) = V(Cz ∘ q) - (Cy 1 - ∫ Cy dμ) / 2`. -/
theorem parisiFunctional_extension_eq_monotonePathRecursion_sub
    (hCz : ContinuousOn Cz (Icc (-1) 1)) (hCy : ContinuousOn Cy (Icc (-1) 1))
    (hzm : MonotoneOn Cz (Icc 0 1)) (hym : MonotoneOn Cy (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (hy0 : Cy 0 = 0) {F : C(ProbabilityMeasure (Icc (0 : ℝ) 1), ℝ)}
    (hF : ∀ {r : ℕ} {ζ q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
      StrictMonoOn ζ (Iio r) → MonotoneOn q (Iic r) → q 0 = 0 → q r = 1 →
      ∀ μ : ProbabilityMeasure (Icc (0 : ℝ) 1), ((μ : Measure (Icc (0 : ℝ) 1)).map (↑)) =
        Measure.sum (fun p : Fin (r + 1) => ENNReal.ofReal
          ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
            Measure.dirac (q p)) → F μ = parisiFunctional Cz Cy r ζ q)
    {q : ℝ → ℝ} (hq : IsMonotonePath 1 q) {μ : ProbabilityMeasure (Icc (0 : ℝ) 1)}
    (hμ : (volume.restrict (Ioo (0 : ℝ) 1)).map q = (μ : Measure (Icc (0 : ℝ) 1)).map (↑)) :
    F μ = monotonePathRecursion (fun x => Real.log (2 * Real.cosh x)) (Cz 1) (fun u => Cz (q u)) -
      (Cy 1 - ∫ x, Cy x ∂(μ : Measure (Icc (0 : ℝ) 1))) / 2 := by
  have hsub : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc_left (by norm_num)
  obtain ⟨Φ, -, hΦ⟩ := exists_continuousMap_eq_parisiFunctional hCz hCy hzm hym hz0 hy0
  obtain ⟨Γ, hΓ, hΓμ⟩ := exists_isGhirlandaGuerraOverlapLaw (q := 1)
    (ζ := μ.map ((↑) : Icc (0 : ℝ) 1 → ℝ))
    ((ae_map_iff measurable_subtypeVal.aemeasurable measurableSet_Icc).2
      (ae_of_all _ fun x => x.property))
  have hΓμ' : (Γ : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) =
      (μ : Measure (Icc (0 : ℝ) 1)).map (↑) := congrArg ProbabilityMeasure.toMeasure hΓμ
  obtain ⟨Γ', hΓ', h⟩ := exists_tendsto_cascade_overlapLaw hΓ
  choose hgg r ζ p hζ0 hζ1 hmono hp hp0 hp1 hlaw using h
  have hpath (n : ℕ) := isQuantilePath_cascade (hζ0 n) (hζ1 n) (hmono n) (hp n).monotoneOn (hp0 n)
    (hp1 n) (hlaw n)
  have hlim := IsQuantilePath.ae_tendsto hΓ' hpath ⟨hq, hμ.trans hΓμ'.symm⟩
  have hcomp {C : ℝ → ℝ} (hC : ContinuousOn C (Icc (-1) 1)) :
      ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun n => C (stepPath (r n + 1)
        cascadePartition[r n, ζ n] (fun i => p n (i - 1)) u)) atTop (𝓝 (C (q u))) := by
    filter_upwards [hlim, ae_restrict_mem measurableSet_Ioo] with u hu hu'
    exact ((hC.mono hsub) _ (hq.mem_Icc u hu')).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hu, .of_forall fun n => (hpath n).isMonotonePath.mem_Icc u hu'⟩)
  have hV := isPathContinuous_monotonePathRecursion
    Real.lipschitzWith_log_two_mul_cosh.continuous.measurable
    Real.lipschitzWith_log_two_mul_cosh.isBigO_one_add_abs (Cz 1)
    (fun n => (hpath n).isMonotonePath.comp_monotoneOn hzm hz0) (hq.comp_monotoneOn hzm hz0)
    (hcomp hCz)
  have hY : Tendsto (fun n => ∫ u in (0 : ℝ)..1, Cy (stepPath (r n + 1)
      cascadePartition[r n, ζ n] (fun i => p n (i - 1)) u)) atTop
        (𝓝 (∫ u in (0 : ℝ)..1, Cy (q u))) := by
    simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine tendsto_integral_of_dominated_convergence (fun _ => Cy 1) (fun n =>
      ((hpath n).isMonotonePath.comp_monotoneOn hym hy0.ge).aemeasurable.aestronglyMeasurable)
      (integrable_const _) (fun n => (ae_restrict_mem measurableSet_Ioo).mono fun u hu => ?_)
      (hcomp hCy)
    have h1 := ((hpath n).isMonotonePath.comp_monotoneOn hym hy0.ge).mem_Icc u hu
    rw [Real.norm_of_nonneg h1.1]
    exact h1.2
  have hYμ := hq.integral_comp_eq_integral (hCy.mono hsub) hμ
  rw [apply_eq_of_map_apply_zero_one_eq hΦ hF hΓ hΓμ'.symm, ← hYμ]
  refine tendsto_nhds_unique ((Φ.continuous.tendsto _).comp hΓ') ((hV.sub
    ((tendsto_const_nhds.sub hY).div_const 2)).congr fun n => ?_)
  exact ((hΦ (hζ0 n) (hζ1 n) (hmono n) (hp n).monotoneOn (hp0 n) (hp1 n) _ (hgg n)
    (hlaw n)).trans (parisiFunctional_eq_monotonePathRecursion_sub Cy hzm hz0 (hζ0 n) (hζ1 n)
      (hmono n) (hp n).monotoneOn (hp0 n) (hp1 n))).symm

/-- **The Parisi functional is convex in the order parameter.** Let `F` be the continuous extension
of the Parisi functional to all laws on `[0, 1]`. If `μ` is the convex combination of the laws `ν i`
with the coefficients `c i`, then `F(μ) ≤ ∑ i, c i * F(ν i)`. -/
theorem parisiFunctional_extension_le_sum
    (hCz : ContinuousOn Cz (Icc (-1) 1)) (hCy : ContinuousOn Cy (Icc (-1) 1))
    (hzm : MonotoneOn Cz (Icc 0 1)) (hym : MonotoneOn Cy (Icc 0 1)) (hz0 : 0 ≤ Cz 0)
    (hy0 : Cy 0 = 0) {F : C(ProbabilityMeasure (Icc (0 : ℝ) 1), ℝ)}
    (hF : ∀ {r : ℕ} {ζ q : ℕ → ℝ}, (∀ p < r, 0 < ζ p) → (∀ p < r, ζ p < 1) →
      StrictMonoOn ζ (Iio r) → MonotoneOn q (Iic r) → q 0 = 0 → q r = 1 →
      ∀ μ : ProbabilityMeasure (Icc (0 : ℝ) 1), ((μ : Measure (Icc (0 : ℝ) 1)).map (↑)) =
        Measure.sum (fun p : Fin (r + 1) => ENNReal.ofReal
          ((if p.val < r then ζ p.val else 1) - (if p.val = 0 then 0 else ζ (p.val - 1))) •
            Measure.dirac (q p)) → F μ = parisiFunctional Cz Cy r ζ q)
    {ι : Type*} {s : Finset ι} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    {μ : ProbabilityMeasure (Icc (0 : ℝ) 1)} {ν : ι → ProbabilityMeasure (Icc (0 : ℝ) 1)}
    (hμ : (μ : Measure (Icc (0 : ℝ) 1)) =
      ∑ i ∈ s, ENNReal.ofReal (c i) • (ν i : Measure (Icc (0 : ℝ) 1))) :
    F μ ≤ ∑ i ∈ s, c i * F (ν i) := by
  obtain ⟨q, hq, hqμ⟩ := exists_isMonotonePath_map_eq μ
  choose Q hQ hQν using fun i => exists_isMonotonePath_map_eq (ν i)
  have hE := fun {q μ} => parisiFunctional_extension_eq_monotonePathRecursion_sub hCz hCy hzm hym
    hz0 hy0 hF (q := q) (μ := μ)
  obtain ⟨g, hg, hCg⟩ := hzm.exists_monotone_extension
    ⟨Cz 0, forall_mem_image.2 fun x hx => hzm ⟨le_rfl, zero_le_one⟩ hx hx.1⟩
    ⟨Cz 1, forall_mem_image.2 fun x hx => hzm hx ⟨zero_le_one, le_rfl⟩ hx.2⟩
  have hmap {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) :
      (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u => Cz (p u)) =
        ((volume.restrict (Ioo (0 : ℝ) 1)).map p).map g := by
    rw [AEMeasurable.map_map_of_aemeasurable hg.measurable.aemeasurable hp.aemeasurable]
    exact Measure.map_congr ((ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
      hCg (hp.mem_Icc u hu))
  have hV := monotonePathRecursion_le_sum_of_map_eq Real.lipschitzWith_log_two_mul_cosh
    convexOn_log_two_mul_cosh (hq.comp_monotoneOn hzm hz0) hc
    (fun i _ => (hQ i).comp_monotoneOn hzm hz0) (by
      rw [hmap hq, hqμ, hμ, Measure.map_finset_sum measurable_subtypeVal.aemeasurable,
        Measure.map_finset_sum hg.measurable.aemeasurable]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Measure.map_smul _ measurable_subtypeVal.aemeasurable,
        Measure.map_smul _ hg.measurable.aemeasurable, hmap (hQ i), hQν i])
  have hsum : ∑ i ∈ s, c i = 1 := by
    have h := congrArg (fun m => m univ) hμ
    simp only [measure_univ, sum_apply, smul_apply, smul_eq_mul,
      mul_one] at h
    rwa [← ENNReal.ofReal_sum_of_nonneg hc, eq_comm, ENNReal.ofReal_eq_one] at h
  have hCy' : Continuous fun x : Icc (0 : ℝ) 1 => Cy x :=
    (hCy.mono (Icc_subset_Icc_left (by norm_num))).domRestrict
  have hYi (ν : ProbabilityMeasure (Icc (0 : ℝ) 1)) :
      Integrable (fun x : Icc (0 : ℝ) 1 => Cy x) (ν : Measure (Icc (0 : ℝ) 1)) :=
    .of_mem_Icc 0 (Cy 1) hCy'.measurable.aemeasurable (ae_of_all _ fun x =>
      ⟨hy0.ge.trans (hym ⟨le_rfl, zero_le_one⟩ x.property x.property.1),
        hym x.property ⟨zero_le_one, le_rfl⟩ x.property.2⟩)
  have hY : ∫ x, Cy x ∂(μ : Measure (Icc (0 : ℝ) 1)) =
      ∑ i ∈ s, c i * ∫ x, Cy x ∂(ν i : Measure (Icc (0 : ℝ) 1)) := by
    rw [hμ, integral_finsetSum_measure fun i _ => (hYi (ν i)).smul_measure ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun i hi => by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hc i hi), smul_eq_mul]
  rw [hE hq hqμ, hY]
  simp only [fun i => hE (hQ i) (hQν i), mul_sub, Finset.sum_sub_distrib, mul_div_assoc',
    ← Finset.sum_div, ← Finset.sum_mul, hsum, one_mul]
  exact sub_le_sub_right hV _

end SpinGlasses
