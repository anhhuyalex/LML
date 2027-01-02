/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.ShortestTour
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.SquaredTour
import LeanMachineLearning.ForMathlib.Probability.Concentration.OneSidedLipschitz
import LeanMachineLearning.ForMathlib.Probability.Independence.SectionBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.McDiarmid.Independent

/-!
# The travelling salesman problem for random points

Let `L` be the length of the shortest closed tour through `n` independent random points of the unit
square, which need not have the same law. Then `L` is sub-Gaussian about its mean with variance
proxy `16`, for every `n`. If the laws have bounded densities, then the mean of `L` is of order
`√n`. So `L` is concentrated in an interval of bounded length around a mean which tends to infinity.

The variance proxy comes from Talagrand's inequality for one-sided differences. The points have a
tour whose squared steps add up to at most `4`, and a change of some of the points changes the
length of the shortest tour by at most twice the steps to these points in that tour. The method of
bounded differences only gives the variance proxy `2 n`.

## Main results

* `exists_successor_sum_dist_sq_le`: the tour through the points of a rectangle, with its
  successor map.
* `minTourLength_le_sqrt`: the deterministic bound `L ≤ √(2 n) d` for a rectangle with diagonal `d`.
* `minTourLength_le_two_mul_sqrt_card`: the bound `L ≤ 2 √n` for the unit square.
* `ProbabilityTheory.iIndepFun.hasSubgaussianMGF_minTourLength_of_rectangle` and
  `ProbabilityTheory.iIndepFun.hasSubgaussianMGF_minTourLength`: the concentration in a rectangle
  and in the unit square.
* `ProbabilityTheory.iIndepFun.hasSubgaussianMGF_minTourLength_of_dist_le`: the bound from bounded
  differences, in every bounded metric space.
* `ProbabilityTheory.mul_le_lintegral_minTourLength`: a lower bound for the mean in every metric
  space, for pairwise independent points.
* `ProbabilityTheory.card_mul_div_two_le_lintegral_minTourLength`: the mean is at least of order
  `n ^ (1 - 1 / d)` for laws with bounded densities in dimension `d`.
* `ProbabilityTheory.sqrt_card_div_le_integral_minTourLength`,
  `ProbabilityTheory.integral_minTourLength_le`: the mean is of order `√n` in the unit square.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 4.8.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

public section

variable {ι : Type*} [Fintype ι]

section Rectangle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {o v w : E} {x : ι → E}

/-- The points of the rectangle with the corner `o` and the sides `v` and `w` have a tour whose
squared steps add up to at most twice the square of the diagonal. Here `π i` is the point after `i`
in the tour. -/
theorem exists_successor_sum_dist_sq_le (hv : v ≠ 0) (hw : w ≠ 0) (h : ⟪v, w⟫ = 0)
    (hx : ∀ i, ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1, x i = o + (a • v + b • w)) :
    ∃ π : ι → ι, (∀ i j, ∃ k : ℕ, π^[k] i = j) ∧
      minTourLength x ≤ ∑ i, dist (x i) (x (π i)) ∧
      ∑ i, dist (x i) (x (π i)) ^ 2 ≤ 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  classical
  obtain ⟨l, hp, hl⟩ := exists_perm_sum_dist_sq_le_of_rectangle hv hw h (univ : Finset ι).toList
    fun i _ => hx i
  have hnd : l.Nodup := hp.nodup_iff.2 (nodup_toList _)
  have hmem (i : ι) : i ∈ l := hp.mem_iff.2 (by simp)
  refine ⟨l.formPerm, fun i j => hnd.exists_iterate_formPerm_eq (hmem i) (hmem j), ?_, ?_⟩
  · refine (minTourLength_le x hnd hmem).trans_eq ?_
    rw [hnd.sum_formPerm_eq_sum_zipWith hmem fun i j => dist (x i) (x j), List.tourLength_def,
      ← List.map_rotate, List.zipWith_map]
  · rwa [hnd.sum_formPerm_eq_sum_zipWith hmem fun i j => dist (x i) (x j) ^ 2]

/-- **The shortest tour through `n` points of a rectangle** with diagonal `d` has length at most
`√(2 n) d`. -/
theorem minTourLength_le_sqrt (hv : v ≠ 0) (hw : w ≠ 0) (h : ⟪v, w⟫ = 0)
    (hx : ∀ i, ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1, x i = o + (a • v + b • w)) :
    minTourLength x ≤ √(Fintype.card ι * (2 * (‖v‖ ^ 2 + ‖w‖ ^ 2))) := by
  obtain ⟨π, -, h1, h2⟩ := exists_successor_sum_dist_sq_le hv hw h hx
  refine h1.trans (Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans ?_))
  rw [card_univ]
  gcongr

omit [Fintype ι] in
/-- The unit square is the rectangle with the corner `0` and the two unit vectors as sides. -/
private lemma exists_eq_add_smul_single {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
      x = 0 + (a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1) :=
  ⟨x 0, hx 0, x 1, hx 1, by ext k; fin_cases k <;> simp⟩

/-- **The shortest tour through `n` points of the unit square** has length at most `2 √n`. -/
theorem minTourLength_le_two_mul_sqrt_card {x : ι → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i k, x i k ∈ Set.Icc (0 : ℝ) 1) : minTourLength x ≤ 2 * √(Fintype.card ι) := by
  refine (minTourLength_le_sqrt (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left])
    fun i => exists_eq_add_smul_single (hx i)).trans_eq ?_
  rw [PiLp.norm_single, PiLp.norm_single, norm_one]
  rw [show (Fintype.card ι : ℝ) * (2 * (1 ^ 2 + 1 ^ 2)) = 2 ^ 2 * Fintype.card ι by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]

end Rectangle

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Concentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {X : ι → Ω → E} {o v w : E}

/-- **Concentration of the shortest tour** through independent random points of a rectangle. The
variance proxy is `8 d ^ 2`, where `d` is the diagonal. It does not depend on the number of
points. -/
theorem iIndepFun.hasSubgaussianMGF_minTourLength_of_rectangle (hX : iIndepFun X P)
    (hm : ∀ i, AEMeasurable (X i) P) (hv : v ≠ 0) (hw : w ≠ 0) (h : ⟪v, w⟫ = 0)
    (hrect : ∀ i, ∀ᵐ ω ∂P, ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
      X i ω = o + (a • v + b • w)) :
    HasSubgaussianMGF
      (fun ω => minTourLength (X · ω) - ∫ ω', minTourLength (X · ω') ∂P)
      (8 * (‖v‖₊ ^ 2 + ‖w‖₊ ^ 2)) P := by
  have := hX.isProbabilityMeasure
  have hprob (i : ι) : IsProbabilityMeasure (P.map (X i)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i)).2 inferInstance
  have hlaw := hX.hasLaw_pi fun i => hasLaw_map (hm i)
  have hmeas : Measurable (minTourLength : (ι → E) → ℝ) := measurable_minTourLength
  let R : Set (ι → E) := {x | ∀ i, ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
    x i = o + (a • v + b • w)}
  -- The weights are twice the steps of a tour with a small sum of squares.
  have hc (x : ι → E) : ∃ c : ι → ℝ, x ∈ R →
      (∀ y, minTourLength x - minTourLength y ≤ ∑ i, {i | x i ≠ y i}.indicator c i) ∧
        ∑ i, c i ^ 2 ≤ 8 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
    by_cases hx : x ∈ R
    · obtain ⟨π, h1, -, h2⟩ := exists_successor_sum_dist_sq_le hv hw h hx
      refine ⟨fun i => 2 * dist (x i) (x (π i)), fun _ =>
        ⟨minTourLength_sub_le_sum_indicator h1 x, ?_⟩⟩
      simp only [mul_pow, ← mul_sum]
      linarith only [h2]
    · exact ⟨0, fun h => absurd h hx⟩
  choose c hc using hc
  have hRm : MeasurableSet {p : E | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
      p = o + (a • v + b • w)} := by
    have : {p : E | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1, p = o + (a • v + b • w)} =
        (fun q : ℝ × ℝ => o + (q.1 • v + q.2 • w)) '' Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Prod.exists]
      exact ⟨fun ⟨a, ha, b, hb, hp⟩ => ⟨a, b, ⟨ha, hb⟩, hp.symm⟩,
        fun ⟨a, b, ⟨ha, hb⟩, hp⟩ => ⟨a, ha, b, hb, hp.symm⟩⟩
    rw [this]
    exact ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop)).measurableSet
  have hR : ∀ᵐ x ∂Measure.pi fun i => P.map (X i), x ∈ R := ae_all_iff.2 fun i =>
    (measurePreserving_eval (fun i => P.map (X i)) i).quasiMeasurePreserving.ae
      ((ae_map_iff (hm i) hRm).2 (hrect i))
  have hsub := hasSubgaussianMGF_sub_integral_pi (P := fun i => P.map (X i))
    (c := fun i x => c x i) (v := 8 * (‖v‖₊ ^ 2 + ‖w‖₊ ^ 2)) hmeas.aemeasurable
    (hR.mono fun x hx => (hc x hx).1) (hR.mono fun x hx => by simpa using (hc x hx).2)
  rw [← hlaw.integral_comp hmeas.aestronglyMeasurable, ← hlaw.map_eq] at hsub
  simpa only [Function.comp_def] using HasSubgaussianMGF.of_map hlaw.aemeasurable hsub

/-- **Concentration of the shortest tour** through independent random points of the unit square:
the variance proxy is `16` for every number of points. -/
theorem iIndepFun.hasSubgaussianMGF_minTourLength {X : ι → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (hsq : ∀ i, ∀ᵐ ω ∂P, ∀ k, X i ω k ∈ Set.Icc (0 : ℝ) 1) :
    HasSubgaussianMGF
      (fun ω => minTourLength (X · ω) - ∫ ω', minTourLength (X · ω') ∂P) 16 P := by
  have h := hX.hasSubgaussianMGF_minTourLength_of_rectangle hm (o := 0)
    (v := EuclideanSpace.single 0 1) (w := EuclideanSpace.single 1 1) (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left])
    fun i => (hsq i).mono fun _ => exists_eq_add_smul_single
  have h16 : (16 : ℝ≥0) = 8 * (‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖₊ ^ 2 +
      ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖₊ ^ 2) := by
    rw [PiLp.nnNorm_single, PiLp.nnNorm_single, nnNorm_one]
    norm_num
  rwa [h16]

end Concentration

section Metric

variable {V : Type*} [PseudoMetricSpace V] [SecondCountableTopology V] [MeasurableSpace V]
  [OpensMeasurableSpace V] {X : ι → Ω → V}

/-- **The bound from bounded differences** for the shortest tour through `n` independent points of
a space of diameter at most `D`: the variance proxy is `n D ^ 2`. -/
theorem iIndepFun.hasSubgaussianMGF_minTourLength_of_dist_le (hX : iIndepFun X P)
    (hm : ∀ i, AEMeasurable (X i) P) {D : ℝ≥0} (hD : ∀ p q : V, dist p q ≤ D) :
    HasSubgaussianMGF (fun ω => minTourLength (X · ω) - ∫ ω', minTourLength (X · ω') ∂P)
      (Fintype.card ι * D ^ 2) P := by
  have hle (i : ι) (x y : ι → V) (hxy : ∀ j ≠ i, x j = y j) :
      minTourLength x - minTourLength y ≤ 2 * D := by
    rcases subsingleton_or_nontrivial ι with _ | _
    · have hzero (x : ι → V) : minTourLength x = 0 := by
        simp [minTourLength_def, Subsingleton.elim (_ : ι) i]
      simp [hzero]
    · obtain ⟨j, hj⟩ := exists_ne i
      rw [sub_le_iff_le_add']
      refine (minTourLength_le_add_two_mul_dist hj hxy).trans ?_
      gcongr
      exact hD _ _
  convert hX.hasSubgaussianMGF_of_bounded_differences hm minTourLength measurable_minTourLength
    (fun _ => 2 * D) fun i x y hxy => abs_sub_le_iff.2
      ⟨by simpa using hle i x y hxy, by simpa using hle i y x fun j hj => (hxy j hj).symm⟩ using 1
  rw [sum_const, card_univ, nsmul_eq_mul, mul_pow]
  congr 1
  rw [show (2 : ℝ≥0) ^ 2 = 4 by norm_num, mul_div_cancel_left₀ _ four_ne_zero]

/-- **A lower bound for the mean length of the shortest tour** through `n ≥ 2` pairwise independent
points: if every ball of radius `r` contains each point with probability at most `q`, then the mean
is at least `n r (1 - (n - 1) q)`. -/
theorem mul_le_lintegral_minTourLength [Nontrivial ι] [IsProbabilityMeasure P]
    (hm : ∀ i, AEMeasurable (X i) P) (hX : Pairwise fun i j => IndepFun (X i) (X j) P) {r : ℝ≥0}
    {q : ℝ≥0∞} (hq : ∀ i p, P {ω | dist (X i ω) p ≤ r} ≤ q) :
    Fintype.card ι * (r * (1 - (Fintype.card ι - 1 : ℕ) * q)) ≤
      ∫⁻ ω, ENNReal.ofReal (minTourLength (X · ω)) ∂P := by
  classical
  -- The event that some other point is close to the point `i`.
  let A (i : ι) : Set Ω := ⋃ j ∈ univ.erase i, {ω | dist (X i ω) (X j ω) ≤ r}
  have hAm (i : ι) : NullMeasurableSet (A i) P := Finset.nullMeasurableSet_biUnion _ fun j _ =>
    nullMeasurableSet_le ((hm i).dist (hm j)) aemeasurable_const
  have hA (i : ι) : 1 - (Fintype.card ι - 1 : ℕ) * q ≤ P (A i)ᶜ := by
    rw [prob_compl_eq_one_sub₀ (hAm i)]
    refine tsub_le_tsub_left ((measure_biUnion_finset_le _ _).trans ?_) 1
    refine (sum_le_card_nsmul _ _ q fun j hj => ?_).trans_eq ?_
    · exact (hX (ne_of_mem_erase hj).symm).measure_prodMk_mem_le (hm i) (hm j)
        (S := {p | dist p.1 p.2 ≤ r}) (measurableSet_le measurable_dist measurable_const)
        (.of_forall fun ω => by simpa only [dist_comm, Set.mem_ofPred_eq] using hq j (X i ω))
    · rw [card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul]
  calc (Fintype.card ι : ℝ≥0∞) * (r * (1 - (Fintype.card ι - 1 : ℕ) * q))
      ≤ ∑ i, r * P (A i)ᶜ := by
        rw [← nsmul_eq_mul, ← card_univ]
        exact card_nsmul_le_sum _ _ _ fun i _ => by gcongr; exact hA i
    _ = ∫⁻ ω, ∑ i, (A i)ᶜ.indicator (fun _ => (r : ℝ≥0∞)) ω ∂P := by
        rw [lintegral_finsetSum' _ fun i _ => aemeasurable_const.indicator₀ (hAm i).compl]
        exact sum_congr rfl fun i _ => (lintegral_indicator_const₀ (hAm i).compl _).symm
    _ ≤ _ := by
        refine lintegral_mono fun ω => ?_
        refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (sum_le_minTourLength
          (x := (X · ω)) (f := fun i => (A i)ᶜ.indicator (fun _ => (r : ℝ)) ω) fun i j hj => ?_))
        · rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
            Set.indicator_nonneg (fun _ _ => r.coe_nonneg) ω]
          refine sum_congr rfl fun i _ => ?_
          by_cases hi : ω ∈ (A i)ᶜ <;> simp [hi]
        · by_cases hi : ω ∈ (A i)ᶜ
          · rw [Set.indicator_of_mem hi]
            by_contra! hlt
            exact hi (Set.mem_biUnion (mem_erase.2 ⟨hj, mem_univ j⟩) hlt.le)
          · rw [Set.indicator_of_notMem hi]
            exact dist_nonneg

end Metric

section Density

variable {X : ι → Ω → EuclideanSpace ℝ (Fin 2)}

/-- **A lower bound for the mean length of the shortest tour** through `n ≥ 2` pairwise independent
points of a `d`-dimensional space whose laws have densities at most `M`: the mean is at least
`n r / 2`, if a ball of radius `r` has volume at most `1 / (2 n M)`. For the largest such `r`
this bound is of order `n ^ (1 - 1 / d)`. -/
theorem card_mul_div_two_le_lintegral_minTourLength {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {X : ι → Ω → E}
    (μ : Measure E) [μ.IsAddHaarMeasure] [Nontrivial ι] [IsProbabilityMeasure P]
    (hm : ∀ i, AEMeasurable (X i) P) (hX : Pairwise fun i j => IndepFun (X i) (X j) P)
    {M : ℝ≥0∞} (hM : ∀ i, P.map (X i) ≤ M • μ) {r : ℝ≥0}
    (hr : Fintype.card ι * (M * μ (Metric.closedBall 0 r)) ≤ 2⁻¹) :
    Fintype.card ι * r / 2 ≤ ∫⁻ ω, ENNReal.ofReal (minTourLength (X · ω)) ∂P := by
  have := FiniteDimensional.proper_real E
  refine le_trans ?_ (mul_le_lintegral_minTourLength hm hX (r := r)
    (q := M * μ (Metric.closedBall 0 r)) fun i p => ?_)
  · rw [mul_div_assoc, div_eq_mul_inv]
    gcongr
    rw [← ENNReal.one_sub_inv_two]
    refine tsub_le_tsub_left (le_trans ?_ hr) 1
    gcongr
    exact Nat.sub_le _ _
  · calc P {ω | dist (X i ω) p ≤ r} = P.map (X i) (Metric.closedBall p r) :=
          (Measure.map_apply_of_aemeasurable (hm i) Metric.isClosed_closedBall.measurableSet).symm
      _ ≤ M * μ (Metric.closedBall p r) := hM i _
      _ = M * μ (Metric.closedBall 0 r) := by rw [Measure.addHaar_closedBall_center]

/-- **The mean length of the shortest tour is at least of order `√n`** for `n ≥ 2` pairwise
independent points of the unit square whose laws have densities at most `M`. -/
theorem sqrt_card_div_le_integral_minTourLength [Nontrivial ι] [IsProbabilityMeasure P]
    (hm : ∀ i, AEMeasurable (X i) P) (hX : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hsq : ∀ i, ∀ᵐ ω ∂P, ∀ k, X i ω k ∈ Set.Icc (0 : ℝ) 1) {M : ℝ≥0}
    (hM : ∀ i, P.map (X i) ≤ (M : ℝ≥0∞) • volume) :
    √(Fintype.card ι) / (2 * √(2 * Real.pi * M)) ≤ ∫ ω, minTourLength (X · ω) ∂P := by
  rcases eq_zero_or_pos M with rfl | hM0
  · simpa using integral_nonneg fun ω => minTourLength_nonneg (X · ω)
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hM' : (0 : ℝ) < M := hM0
  let r : ℝ≥0 := (√(2 * Real.pi * M * Fintype.card ι))⁻¹.toNNReal
  have hr0 : (r : ℝ) = (√(2 * Real.pi * M * Fintype.card ι))⁻¹ :=
    Real.coe_toNNReal _ (by positivity)
  have hr : (Fintype.card ι : ℝ≥0∞) * (M * volume (Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin 2)) r)) ≤ 2⁻¹ := by
    have hreal : (Fintype.card ι : ℝ) * (M * (r ^ 2 * Real.pi)) = 2⁻¹ := by
      rw [hr0, inv_pow, Real.sq_sqrt (by positivity)]
      field_simp
    rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_coe_nnreal]
    refine le_of_eq ((ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).1 ?_)
    simpa [ENNReal.toReal_ofReal Real.pi_nonneg] using hreal
  have hint : ∫ ω, minTourLength (X · ω) ∂P =
      (∫⁻ ω, ENNReal.ofReal (minTourLength (X · ω)) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => minTourLength_nonneg _)
      (measurable_minTourLength.comp_aemeasurable (AEMeasurable.of_eval hm)).aestronglyMeasurable
  have hfin : ∫⁻ ω, ENNReal.ofReal (minTourLength (X · ω)) ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * √(Fintype.card ι))) ?_
    refine (lintegral_mono_ae ((ae_all_iff.2 hsq).mono fun ω hω => ENNReal.ofReal_le_ofReal
      (minTourLength_le_two_mul_sqrt_card hω))).trans_eq (by simp)
  have h := ENNReal.toReal_mono hfin
    (card_mul_div_two_le_lintegral_minTourLength volume hm hX hM hr)
  rw [← hint] at h
  refine le_of_eq_of_le ?_ h
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal]
  rw [hr0, ENNReal.toReal_ofNat, Real.sqrt_mul (x := 2 * Real.pi * M) (by positivity)]
  have h0 : √(2 * Real.pi * M) ≠ 0 := by positivity
  have h1 : √(Fintype.card ι : ℝ) ≠ 0 := by positivity
  nth_rw 2 [← Real.mul_self_sqrt hn.le]
  generalize √(2 * Real.pi * M) = a at h0
  field_simp

/-- **The mean length of the shortest tour** through `n` random points of the unit square is at
most `2 √n`, whatever their joint law is. -/
theorem integral_minTourLength_le [IsProbabilityMeasure P]
    (hsq : ∀ i, ∀ᵐ ω ∂P, ∀ k, X i ω k ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, minTourLength (X · ω) ∂P ≤ 2 * √(Fintype.card ι) := by
  refine (integral_mono_of_nonneg (.of_forall fun _ => minTourLength_nonneg _)
    (integrable_const (2 * √(Fintype.card ι))) ((ae_all_iff.2 hsq).mono fun ω hω =>
      minTourLength_le_two_mul_sqrt_card hω)).trans_eq (by simp)

end Density
end ProbabilityTheory
