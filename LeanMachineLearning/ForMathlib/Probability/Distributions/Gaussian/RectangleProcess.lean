/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.Probability.Distributions.Gaussian.Width
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtENNRealLog
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StationaryEntropyIntegral
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.WidthConvexHull
import LeanMachineLearning.ForMathlib.Probability.Moments.EntropyChaining
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# The Gaussian width and the covering numbers of the corners of a rectangle

Let `b` be an orthonormal basis and `a i ≥ 0`. The corners of the rectangle with the half sides
`a i` are the points `x` with `|⟪b i, x⟫| = a i` for all `i`. Their Gaussian width is
`√(2 / π) ∑ i, a i`. The reflections of the coordinates act transitively on the corners, so
Fernique's theorem on stationary processes applies, and the entropy integral of the corners is
comparable with `∑ i, a i`.

Sudakov's inequality is weaker. If the `k`-th half side is at most `c / (k + 1)`, then
`ε √(log N(ε)) ≤ 3 c` for every `ε`, while the width grows like the harmonic sum.

## Main results

* `OrthonormalBasis.gaussianWidth_abs_inner_eq`: the width of the corners.
* `OrthonormalBasis.lintegral_sqrt_log_coveringNumber_abs_inner_eq_le` and
  `OrthonormalBasis.ofReal_mul_sum_le_lintegral_sqrt_log_coveringNumber_abs_inner_eq`: the entropy
  integral of the corners is comparable with their width.
* `OrthonormalBasis.coveringNumber_abs_inner_eq_le_two_pow`: covers by the corners which differ only
  in some of the coordinates.
* `OrthonormalBasis.mul_sqrt_log_coveringNumber_abs_inner_eq_le`: the bound `ε √(log N(ε)) ≤ 3 c`.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 6.5.
-/

open MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

public section

namespace OrthonormalBasis

/-- The square root of the logarithm of an extended nonnegative number. -/
local notation "sqrtLog(" x ")" => EReal.toENNReal (ENNReal.log x) ^ (2⁻¹ : ℝ)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : OrthonormalBasis ι ℝ E) {a : ι → ℝ}

private lemma inner_sum_smul (c : ι → ℝ) (i : ι) : ⟪b i, ∑ j, c j • b j⟫ = c i :=
  b.orthonormal.inner_right_fintype c i

private lemma dist_sq_eq_sum (x y : E) : dist x y ^ 2 = ∑ i, (⟪b i, x⟫ - ⟪b i, y⟫) ^ 2 := by
  simp only [dist_eq_norm, ← b.sum_sq_inner_right, inner_sub_right]

/-- The largest inner product of a vector with a corner of a rectangle. -/
theorem iSup_inner_abs_inner_eq (ha : ∀ i, 0 ≤ a i) (g : E) :
    ⨆ x : {x : E | ∀ i, |⟪b i, x⟫| = a i}, ⟪g, (x : E)⟫ = ∑ i, a i * |⟪g, b i⟫| := by
  have hle (x : {x : E | ∀ i, |⟪b i, x⟫| = a i}) : ⟪g, (x : E)⟫ ≤ ∑ i, a i * |⟪g, b i⟫| := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans_eq ?_
    rw [abs_mul, x.property i, mul_comm]
  let c (i : ι) : ℝ := if 0 ≤ ⟪g, b i⟫ then a i else -a i
  have hc (i : ι) : |⟪b i, ∑ j, c j • b j⟫| = a i := by
    rw [b.inner_sum_smul]
    simp only [c]
    split_ifs <;> simp [ha i]
  let x : {x : E | ∀ i, |⟪b i, x⟫| = a i} := ⟨∑ j, c j • b j, hc⟩
  have : Nonempty {x : E | ∀ i, |⟪b i, x⟫| = a i} := ⟨x⟩
  refine le_antisymm (ciSup_le hle) (le_ciSup_of_le ⟨_, forall_mem_range.2 hle⟩ x (le_of_eq ?_))
  rw [← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [x, b.inner_sum_smul, c]
  split_ifs with h
  · rw [abs_of_nonneg h, mul_comm]
  · rw [abs_of_neg (not_le.1 h), mul_comm, neg_mul_comm]

section Width

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The Gaussian width of the corners of a rectangle** (van Handel, Problem 6.5(a)) is
`√(2 / π)` times the sum of the half sides. -/
theorem gaussianWidth_abs_inner_eq (ha : ∀ i, 0 ≤ a i) :
    gaussianWidth {x : E | ∀ i, |⟪b i, x⟫| = a i} = √(2 / Real.pi) * ∑ i, a i := by
  have habs (i : ι) : ∫ g, |⟪g, b i⟫| ∂stdGaussian E = √(2 / Real.pi) := by
    simp only [real_inner_comm (b i), TauCeti.Probability.integral_abs_inner_stdGaussian,
      b.norm_eq_one, mul_one]
  have hint (i : ι) : Integrable (fun g => a i * |⟪g, b i⟫|) (stdGaussian E) :=
    ((IsGaussian.integrable_id (μ := stdGaussian E)).inner_const (b i)).abs.const_mul (a i)
  simp only [gaussianWidth_def, b.iSup_inner_abs_inner_eq ha]
  rw [integral_finsetSum _ fun i _ => hint i]
  simp only [integral_const_mul, habs, ← Finset.sum_mul]
  exact mul_comm _ _

end Width

/-- The reflections of the coordinates act transitively on the corners of a rectangle. -/
private lemma exists_isometry_abs_inner_eq (s t : {x : E | ∀ i, |⟪b i, x⟫| = a i}) :
    ∃ g : {x : E | ∀ i, |⟪b i, x⟫| = a i} → {x : E | ∀ i, |⟪b i, x⟫| = a i},
      Isometry g ∧ g s = t := by
  let u (i : ι) : ℝ := if ⟪b i, (s : E)⟫ = ⟪b i, (t : E)⟫ then 1 else -1
  have hu (i : ι) : u i = 1 ∨ u i = -1 := by
    simp only [u]
    split_ifs <;> simp
  have hg (x : {x : E | ∀ i, |⟪b i, x⟫| = a i}) (i : ι) :
      |⟪b i, ∑ j, (u j * ⟪b j, (x : E)⟫) • b j⟫| = a i := by
    rw [b.inner_sum_smul, abs_mul]
    rcases hu i with h | h <;> simpa [h] using x.property i
  refine ⟨fun x => ⟨∑ j, (u j * ⟪b j, (x : E)⟫) • b j, hg x⟩, Isometry.of_dist_eq fun x y => ?_,
    Subtype.ext (eq_of_dist_eq_zero ?_)⟩
  · rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Subtype.dist_eq, Subtype.dist_eq]
    simp only [b.dist_sq_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [b.inner_sum_smul]
    rcases hu i with h | h <;> rw [h] <;> ring
  · rw [← sq_eq_zero_iff, b.dist_sq_eq_sum]
    refine Finset.sum_eq_zero fun i _ => sq_eq_zero_iff.2 (sub_eq_zero.2 ?_)
    simp only [b.inner_sum_smul, u]
    split_ifs with h
    · rw [one_mul, h]
    · rcases abs_eq_abs.1 ((s.property i).trans (t.property i).symm) with h1 | h1
      · exact absurd h1 h
      · rw [h1]
        ring

/-- The covering number of a set by its own points is the covering number of the subtype. -/
private lemma externalCoveringNumber_univ_subtype {X : Type*} [PseudoMetricSpace X] (ε : ℝ≥0)
    (A : Set X) :
    externalCoveringNumber ε (univ : Set A) = coveringNumber ε A := by
  have h : coveringNumber ε (univ : Set A) = coveringNumber ε A := by
    rw [← (isometry_subtypeVal (s := A)).coveringNumber_image' Subtype.val_injective.injOn,
      image_univ, Subtype.range_coe]
  refine le_antisymm ((externalCoveringNumber_le_coveringNumber _ _).trans_eq h) ?_
  rw [← h]
  exact le_iInf₂ fun C hC => hC.coveringNumber_le_encard (subset_univ C)

private lemma isBounded_abs_inner_eq (a : ι → ℝ) :
    Bornology.IsBounded {x : E | ∀ i, |⟪b i, x⟫| = a i} := by
  refine isBounded_iff_forall_norm_le.2 ⟨√(∑ i, a i ^ 2), fun x hx => ?_⟩
  refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
  rw [← b.sum_sq_inner_right]
  exact Finset.sum_congr rfl fun i _ => by rw [← hx i, sq_abs]

/-- **The entropy integral of the corners of a rectangle** (van Handel, Problem 6.5(b)) is at most
a constant times the sum of the half sides. -/
theorem lintegral_sqrt_log_coveringNumber_abs_inner_eq_le (ha : ∀ i, 0 ≤ a i) :
    ∫⁻ ε in Ioi (0 : ℝ),
      sqrtLog((coveringNumber ε.toNNReal {x : E | ∀ i, |⟪b i, x⟫| = a i} : ℕ∞)) ≤
        256 * ENNReal.ofReal (√(2 / Real.pi) * ∑ i, a i) := by
  have : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  borelize E
  set A := {x : E | ∀ i, |⟪b i, x⟫| = a i} with hA
  have h := IsGaussianProcess.lintegral_sqrt_log_externalCoveringNumber_le_expectedSup
      (isGaussianProcess_inner_stdGaussian (Subtype.val : A → E))
      (fun t => integral_strongDual_stdGaussian (innerSL ℝ (t : E)))
      (fun s t => ((TauCeti.canonicalDist_comp _ _ (Subtype.val : A → E) s t).trans
        (canonicalDist_inner_stdGaussian (s : E) t)).symm)
      b.exists_isometry_abs_inner_eq
  simp only [externalCoveringNumber_univ_subtype] at h
  refine h.trans_eq ?_
  rw [← b.gaussianWidth_abs_inner_eq ha,
    ← expectedSup_inner_stdGaussian (b.isBounded_abs_inner_eq a)]
  refine congrArg (256 * ·) ((expectedSup_image Subtype.val univ).symm.trans ?_)
  rw [image_univ, Subtype.range_coe]

/-- **The entropy integral of the corners of a rectangle** (van Handel, Problem 6.5(b)) is at least
a constant times the sum of the half sides. This is Dudley's inequality. -/
theorem ofReal_mul_sum_le_lintegral_sqrt_log_coveringNumber_abs_inner_eq (ha : ∀ i, 0 ≤ a i) :
    ENNReal.ofReal (√(2 / Real.pi) * ∑ i, a i) ≤ 9 * ∫⁻ ε in Ioi (0 : ℝ),
      sqrtLog((coveringNumber ε.toNNReal {x : E | ∀ i, |⟪b i, x⟫| = a i} : ℕ∞)) := by
  have : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  borelize E
  rw [← b.gaussianWidth_abs_inner_eq ha,
    ← expectedSup_inner_stdGaussian (b.isBounded_abs_inner_eq a)]
  refine (expectedSup_le_lintegral_sqrt_log_externalCoveringNumber
    hasSubgaussianMGF_inner_sub_stdGaussian
    (fun t => integral_strongDual_stdGaussian (innerSL ℝ t)) _).trans (mul_le_mul_right
      (lintegral_mono fun ε => ENNReal.monotone_sqrt_log (ENat.toENNReal_mono
        (externalCoveringNumber_le_coveringNumber _ _))) _)

/-- **Covering the corners of a rectangle.** If the coordinates outside of `s` contribute at most
`ε` to the distance of two corners, then the corners which differ only in the coordinates in `s`
form an `ε`-net. -/
theorem coveringNumber_abs_inner_eq_le_two_pow (ha : ∀ i, 0 ≤ a i) {s t : Finset ι} {ε : ℝ≥0}
    (hst : ∀ i, i ∉ s → i ∈ t) (ht : ∑ i ∈ t, (2 * a i) ^ 2 ≤ (ε : ℝ) ^ 2) :
    coveringNumber ε {x : E | ∀ i, |⟪b i, x⟫| = a i} ≤ (2 ^ s.card : ℕ) := by
  classical
  let c (P : Finset ι) : E := ∑ i, (if i ∈ P then -a i else a i) • b i
  have hc (P : Finset ι) (i : ι) : ⟪b i, c P⟫ = if i ∈ P then -a i else a i := b.inner_sum_smul _ i
  have hcov : IsCover ε {x : E | ∀ i, |⟪b i, x⟫| = a i} (s.powerset.image c : Set E) := by
    intro x hx
    refine ⟨c (s.filter fun i => ⟪b i, x⟫ < 0), Finset.mem_coe.2 (Finset.mem_image_of_mem _
      (Finset.mem_powerset.2 (Finset.filter_subset _ _))), edist_le_coe.2 ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnDist, ← sq_le_sq₀ dist_nonneg ε.coe_nonneg, b.dist_sq_eq_sum]
    have h0 (i : ι) (hi : i ∉ t) :
        (⟪b i, x⟫ - ⟪b i, c (s.filter fun i => ⟪b i, x⟫ < 0)⟫) ^ 2 = 0 := by
      have h1 := hx i
      have his : i ∈ s := by_contra fun h => hi (hst i h)
      rw [hc, sq_eq_zero_iff, sub_eq_zero]
      simp only [Finset.mem_filter, his, true_and]
      split_ifs with h2
      · rw [← h1, abs_of_neg h2, neg_neg]
      · rw [← h1, abs_of_nonneg (not_lt.1 h2)]
    rw [← Finset.sum_subset (Finset.subset_univ t) fun i _ hi => h0 i hi]
    refine (Finset.sum_le_sum fun i _ => ?_).trans ht
    have h1 := abs_le.1 (hx i).le
    rw [hc]
    split_ifs <;> refine sq_le_sq' ?_ ?_ <;> linarith [ha i, h1.1, h1.2]
  refine (hcov.coveringNumber_le_encard fun y hy => ?_).trans ?_
  · obtain ⟨P, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    intro i
    rw [hc]
    split_ifs <;> simp [ha i]
  · rw [encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_image_le.trans (Finset.card_powerset s).le

/-- The contribution to the squared diameter of the half sides whose numbers are at least `m`. -/
private lemma sum_sq_two_mul_le {κ : Type*} {a : κ → ℝ} (ha : ∀ i, 0 ≤ a i) {e : κ → ℕ}
    (he : Function.Injective e) {c : ℝ} (hc : ∀ i, a i ≤ c / (e i + 1)) {m : ℕ} {t : Finset κ}
    (ht : ∀ i ∈ t, m ≤ e i) :
    ∑ i ∈ t, (2 * a i) ^ 2 ≤ 8 * c ^ 2 / (m + 1) := by
  obtain ⟨n, hn⟩ := (t.image e).exists_nat_subset_range
  have h1 : ∑ i ∈ t, (2 * a i) ^ 2 ≤ ∑ k ∈ Finset.Ioo m (n + 1), 4 * c ^ 2 * ((k : ℝ) ^ 2)⁻¹ := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_image
      (f := fun k : ℕ => 4 * c ^ 2 * ((k : ℝ) ^ 2)⁻¹) (g := fun i => e i + 1)
      fun i _ j _ hij => he (Nat.succ_injective hij)).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity))
    · calc (2 * a i) ^ 2 ≤ (2 * (c / (e i + 1))) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg two_pos.le (ha i)) (by linarith [hc i]) 2
        _ = _ := by push_cast; field_simp; ring
    · intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
      have h2 := ht i hi
      have h3 := Finset.mem_range.1 (hn (Finset.mem_image_of_mem e hi))
      exact Finset.mem_Ioo.2 ⟨by omega, by omega⟩
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le m (n + 1)) (by positivity)).trans_eq ?_
  ring

/-- **Sudakov's inequality is not sharp for rectangles** (van Handel, Problem 6.5(d)): if the half
sides are numbered by `e` such that the `k`-th one is at most `c / (k + 1)`, then
`ε √(log N(ε)) ≤ 3 c` for every `ε`. The width is `√(2 / π) ∑ i, a i`, which is not bounded for
the half sides `1, 1 / 2, …, 1 / n`. -/
theorem mul_sqrt_log_coveringNumber_abs_inner_eq_le (ha : ∀ i, 0 ≤ a i) {e : ι → ℕ}
    (he : Function.Injective e) {c : ℝ≥0} (hc : ∀ i, a i ≤ c / (e i + 1)) (ε : ℝ≥0) :
    ε * sqrtLog((coveringNumber ε {x : E | ∀ i, |⟪b i, x⟫| = a i} : ℕ∞)) ≤ 3 * c := by
  rcases eq_zero_or_pos ε with rfl | hε
  · simp
  have hε2 : (0 : ℝ) < (ε : ℝ) ^ 2 := by positivity
  set m := ⌊8 * (c : ℝ) ^ 2 / (ε : ℝ) ^ 2⌋₊ with hm
  set s : Finset ι := Finset.univ.filter fun i => e i < m
  set t : Finset ι := Finset.univ.filter fun i => m ≤ e i
  have hcard : (s.card : ℝ) ≤ 8 * (c : ℝ) ^ 2 / (ε : ℝ) ^ 2 := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    have h := Finset.card_le_card_of_injOn (s := s) (t := Finset.range m) e
      (fun i hi => Finset.mem_range.2 (Finset.mem_filter.1 hi).2) he.injOn
    exact_mod_cast h.trans_eq (Finset.card_range m)
  -- The coordinates outside of `s` contribute at most `ε`.
  have htail : ∑ i ∈ t, (2 * a i) ^ 2 ≤ (ε : ℝ) ^ 2 := by
    refine (sum_sq_two_mul_le ha he hc fun i hi => (Finset.mem_filter.1 hi).2).trans ?_
    have h2 := (div_lt_iff₀ hε2).1 (Nat.lt_floor_add_one (8 * (c : ℝ) ^ 2 / (ε : ℝ) ^ 2))
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hN : ((coveringNumber ε {x : E | ∀ i, |⟪b i, x⟫| = a i} : ℕ∞) : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp (s.card * Real.log 2)) := by
    refine (ENat.toENNReal_mono
      (b.coveringNumber_abs_inner_eq_le_two_pow ha (s := s) (fun i hi => ?_) htail)).trans_eq ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ i,
        not_lt.1 fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)⟩
    rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
    simp [ENNReal.ofReal_pow two_pos.le]
  refine (mul_le_mul_right (ENNReal.monotone_sqrt_log hN) _).trans ?_
  beta_reduce
  have h3 : (3 * c : ℝ≥0∞) = ENNReal.ofReal (3 * c) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
  rw [ENNReal.sqrt_log_ofReal (Real.one_le_exp (by positivity)), Real.log_exp, h3]
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul ε.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal (abs_le_of_sq_le_sq (b := 3 * (c : ℝ)) ?_ (by positivity) |>
    (le_abs_self _).trans)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h1 := (le_div_iff₀ hε2).1 hcard
  nlinarith [Real.log_two_lt_d9, Real.log_two_gt_d9, sq_nonneg (c : ℝ)]

end OrthonormalBasis

end
