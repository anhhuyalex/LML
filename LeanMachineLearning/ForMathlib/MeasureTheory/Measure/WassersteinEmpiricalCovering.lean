/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.GeometricRiemannSum
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.EmpiricalVariance
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WassersteinMultiscale
import TauCeti.Algebra.BigOperators.Finset.WeightedCauchySchwarz
import TauCeti.MeasureTheory.MeasurableSpace.Metric

/-!
# The Wasserstein law of large numbers and covering numbers

Let `μₙ` be the empirical measure of `n` pairwise independent random points with law `μ` on a
metric space, let `A` carry `μ`, and let `N(ε)` be the covering number of `A` at scale `ε`. If `A`
is covered by one ball of radius `D`, then for `0 < δ ≤ D`

`E W₁(μₙ, μ) ≤ 8 δ + 4 n ^ (-1/2) ∫ ε in δ..D, √(N(ε))`.

The bound has the form of Dudley's inequality for the Lipschitz functions, whose entropy at scale
`ε` is of order `N(ε)`, but the proof needs neither chaining for processes nor the entropy of the
Lipschitz functions: only the variance of the empirical mass of a set and the multi-scale bound of
`WassersteinMultiscale.lean`.

## Main results

* `MeasureTheory.lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_labels`: the bound for
  a tree of labels, for instance the dyadic cubes.
* `MeasureTheory.lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_sum_coveringNumber`: the
  bound by covering numbers at any sequence of scales.
* `MeasureTheory.lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_setLIntegral`: the
  integral form.

## References

* R. van Handel, *Probability in High Dimension*, Problems 5.8 and 5.11.
* E. Boissard, T. Le Gouic, *On the mean speed of convergence of empirical and occupation measures
  in Wasserstein distance*, Ann. Inst. H. Poincaré Probab. Statist. 50 (2014), Proposition 1.1
  (`p = 1`, with other constants).
-/

public section

open Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω κ Y : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ] [Nonempty κ] {P : Measure Ω}
  [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ] {X : κ → Ω → Y}

/-- **Mean deviation of the empirical masses of the cells of a partition.** For a label `p` with
values in a finite type `ι` and `n` pairwise independent random points with law `μ`,
`E ∑ i, |μₙ(p = i) - μ(p = i)| ≤ √(#ι / n)`. -/
theorem lintegral_sum_enorm_measureReal_empiricalFiniteMeasure_preimage_sub_le {ι : Type*}
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] (hX : ∀ k, HasLaw (X k) μ P)
    (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) {p : Y → ι} (hp : Measurable p) :
    ∫⁻ ω, ∑ i, ‖(empiricalFiniteMeasure fun k ↦ X k ω : Measure Y).real (p ⁻¹' {i}) -
      μ.real (p ⁻¹' {i})‖ₑ ∂P ≤ ENNReal.ofReal √(Fintype.card ι / Fintype.card κ) := by
  have hm (i : ι) : MeasurableSet (p ⁻¹' {i}) := hp (measurableSet_singleton i)
  rw [lintegral_finsetSum' _ fun i _ ↦
    ((aemeasurable_measureReal_empiricalFiniteMeasure hX (hm i)).sub_const _).eNorm]
  refine (Finset.sum_le_sum fun i _ ↦
    lintegral_enorm_measureReal_empiricalFiniteMeasure_sub_le hX hind (hm i)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.sqrt_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 (i : ι) : 0 ≤ μ.real (p ⁻¹' {i}) * (1 - μ.real (p ⁻¹' {i})) / Fintype.card κ := by
    have := sub_nonneg.2 (measureReal_le_one (μ := μ) (s := p ⁻¹' {i}))
    positivity
  refine (Finset.sum_sqrt_le_sqrt_card_mul_sqrt_sum _ fun i _ ↦ h1 i).trans ?_
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Finset.sum_div, ← mul_div_assoc]
  refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
  have hsum : ∑ i, μ.real (p ⁻¹' {i}) = 1 := by
    simpa using (integral_comp_eq_sum_measureReal_preimage_smul (μ := μ) hp fun _ ↦ (1 : ℝ)).symm
  refine le_of_le_of_eq ?_ hsum
  exact Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right measureReal_nonneg
    (sub_le_self _ measureReal_nonneg)

variable [PseudoMetricSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
  [StandardBorelSpace Y]

/-- **The Wasserstein law of large numbers for a tree of labels.** Let `p k x`, `k ≤ K`, be labels
of the points as in `wassersteinEDist_one_le_sum_mul_sum_abs_sub`. For `n` pairwise independent
random points with law `μ`,
`E W₁(μₙ, μ) ≤ 2 ε K + ∑ k < K, ε k √(#ι (k + 1) / n)`. -/
theorem lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_labels {ι : ℕ → Type*}
    [∀ k, Fintype (ι k)] [∀ k, MeasurableSpace (ι k)] [∀ k, MeasurableSingletonClass (ι k)]
    [Subsingleton (ι 0)] {p : ∀ k, Y → ι k} {c : ∀ k, ι k → Y} {T : ∀ k, ι (k + 1) → ι k}
    {ε : ℕ → ℝ≥0} {K : ℕ} (hX : ∀ k, HasLaw (X k) μ P)
    (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) (hp : ∀ k ≤ K, Measurable (p k))
    (hT : ∀ k < K, ∀ x, p k x = T k (p (k + 1) x))
    (hc : ∀ k < K, ∀ i, dist (c (k + 1) i) (c k (T k i)) ≤ ε k)
    (hμ : ∀ᵐ x ∂μ, dist x (c K (p K x)) ≤ ε K) :
    ∫⁻ ω, wassersteinEDist 1 (empiricalFiniteMeasure fun k ↦ X k ω : Measure Y) μ ∂P ≤
      2 * ε K + ∑ k ∈ Finset.range K,
        ε k * ENNReal.ofReal √(Fintype.card (ι (k + 1)) / Fintype.card κ) := by
  have := (hX (Classical.arbitrary κ)).isProbabilityMeasure
  have hcm : Measurable (c K) := measurable_of_finite _
  have hset : MeasurableSet {x | dist x (c K (p K x)) ≤ ε K} :=
    measurableSet_le (measurable_id.dist (hcm.comp (hp K le_rfl))) measurable_const
  have hemp : ∀ᵐ ω ∂P, ∀ᵐ x ∂(empiricalFiniteMeasure fun k ↦ X k ω : Measure Y),
      dist x (c K (p K x)) ≤ ε K := by
    filter_upwards [ae_all_iff.2 fun k ↦ ((hX k).ae_iff (measurableSet_setOfPred.1 hset)).2 hμ]
      with ω hω
    rw [empiricalFiniteMeasure_toMeasure, ae_finsetSum_measure_iff]
    exact fun k _ ↦ Measure.ae_smul_measure ((ae_dirac_iff hset).2 (hω k)) _
  refine (lintegral_mono_ae (hemp.mono fun ω hω ↦
    wassersteinEDist_one_le_sum_mul_sum_abs_sub hp hT hc hω hμ)).trans ?_
  have hm (k : ℕ) (hk : k < K) : AEMeasurable (fun ω ↦ (ε k : ℝ≥0∞) * ∑ i,
      ‖(empiricalFiniteMeasure fun k ↦ X k ω : Measure Y).real (p (k + 1) ⁻¹' {i}) -
        μ.real (p (k + 1) ⁻¹' {i})‖ₑ) P :=
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ ((aemeasurable_measureReal_empiricalFiniteMeasure hX
      (hp (k + 1) hk (measurableSet_singleton i))).sub_const _).eNorm).const_mul _
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ]
  rw [mul_one, lintegral_finsetSum' _ fun k hk ↦ hm k (Finset.mem_range.1 hk)]
  refine add_le_add_right (Finset.sum_le_sum fun k hk ↦ ?_) _
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  gcongr
  exact lintegral_sum_enorm_measureReal_empiricalFiniteMeasure_preimage_sub_le hX hind
    (hp (k + 1) (Finset.mem_range.1 hk))

omit [MeasurableSpace Y] [OpensMeasurableSpace Y] [SecondCountableTopology Y]
  [StandardBorelSpace Y] in
/-- Finite nets of all scales in the set `A`, with the minimal cardinality wherever it is finite. -/
private lemma exists_finset_net {A : Set Y} (hA : A.Nonempty) (ε : ℝ≥0) :
    ∃ N : Finset Y, N.Nonempty ∧ (coveringNumber ε A ≠ ⊤ →
      (N : Set Y) ⊆ A ∧ IsCover ε A N ∧ (N.card : ℕ∞) = coveringNumber ε A) := by
  by_cases h : coveringNumber ε A = ⊤
  · exact ⟨{hA.some}, Finset.singleton_nonempty _, fun h' ↦ absurd h h'⟩
  obtain ⟨C, hCA, hfin, hcov, hcard⟩ := exists_set_encard_eq_coveringNumber h
  refine ⟨hfin.toFinset, ?_, fun _ ↦ ⟨by simpa using hCA, by simpa using hcov, ?_⟩⟩
  · obtain ⟨y, hy, -⟩ := hcov hA.some_mem
    exact ⟨y, hfin.mem_toFinset.2 hy⟩
  · rw [← hcard, hfin.encard_eq_coe_toFinset_card]

/-- **The Wasserstein law of large numbers and covering numbers**, at any scales `ε 0, …, ε K`: if
`A` carries `μ` and is covered by one ball of radius `ε 0`, then for `n` pairwise independent random
points with law `μ`,
`E W₁(μₙ, μ) ≤ 2 ε K + ∑ k < K, ε k √(N(ε (k + 1)) / n)`,
with the covering numbers `N(ε)` of `A`. -/
theorem lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_sum_coveringNumber {A : Set Y}
    {ε : ℕ → ℝ≥0} {K : ℕ} (hX : ∀ k, HasLaw (X k) μ P)
    (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l) (hA : ∀ᵐ x ∂μ, x ∈ A)
    (hε : ∀ k < K, ε k ≠ 0) (h0 : coveringNumber (ε 0) A ≤ 1) :
    ∫⁻ ω, wassersteinEDist 1 (empiricalFiniteMeasure fun k ↦ X k ω : Measure Y) μ ∂P ≤
      2 * ε K + ∑ k ∈ Finset.range K,
        ε k * ((coveringNumber (ε (k + 1)) A : ℝ≥0∞) / Fintype.card κ) ^ (2⁻¹ : ℝ) := by
  have hκ : (Fintype.card κ : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  by_cases htop : ∃ k < K, coveringNumber (ε (k + 1)) A = ⊤
  · obtain ⟨k, hk, h⟩ := htop
    refine le_top.trans_eq (Eq.symm (ENNReal.add_eq_top.2 (.inr ?_)))
    refine ENNReal.sum_eq_top.2 ⟨k, Finset.mem_range.2 hk, ?_⟩
    rw [h, ENat.toENNReal_top, ENNReal.top_div_of_ne_top hκ]
    rw [ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (ENNReal.coe_ne_zero.2 (hε k hk))]
  push Not at htop
  have hfin (k : ℕ) (hk : k ≤ K) : coveringNumber (ε k) A ≠ ⊤ := by
    rcases k with _ | k
    · exact (h0.trans_lt ENat.one_lt_top).ne
    · exact htop k hk
  have hne : A.Nonempty := hA.exists
  choose N hN hNA using fun k ↦ exists_finset_net hne (ε k)
  choose S hSm hSN hSd using fun k ↦ exists_measurable_edist_eq_infEDist (hN k)
  have hclose (k : ℕ) (hk : k ≤ K) (x : Y) (hx : x ∈ A) : dist x (S k x) ≤ ε k := by
    obtain ⟨y, hy, hxy⟩ := (hNA k (hfin k hk)).2.1 hx
    have : edist x (S k x) ≤ ε k := (hSd k x).trans_le ((infEDist_le_edist_of_mem hy).trans hxy)
    rwa [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top] at this
  let q (k : ℕ) (x : Y) : N k := ⟨S k x, hSN k x⟩
  have hq (k : ℕ) : Measurable (q k) := (hSm k).subtype_mk
  obtain ⟨p, hpK, hpm, hpT⟩ := exists_measurable_labels (T := fun k (y : N (k + 1)) ↦ q k y)
    (fun k ↦ measurable_of_finite _) q (hq K)
  have : Subsingleton (N 0) := by
    refine Finset.card_le_one_iff_subsingleton_coe.1 ?_
    exact_mod_cast (hNA 0 (hfin 0 K.zero_le)).2.2.trans_le h0
  refine (lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_of_labels (ε := ε)
    (c := fun k (y : N k) ↦ (y : Y)) (T := fun k y ↦ q k y) hX hind hpm hpT
    (fun k hk i ↦ hclose k hk.le i ((hNA (k + 1) (hfin (k + 1) hk)).1 i.property))
    (hA.mono fun x hx ↦ by simpa [hpK] using hclose K le_rfl x hx)).trans_eq ?_
  refine congrArg _ (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [← (hNA (k + 1) (hfin (k + 1) (Finset.mem_range.1 hk))).2.2, Fintype.card_coe,
    Real.sqrt_eq_rpow]
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
  simp

/-- **The Wasserstein law of large numbers, integral form**: if `A` carries `μ` and is covered by
one ball of radius `D`, then for `n` pairwise independent random points with law `μ` and
`0 < δ ≤ D`,
`E W₁(μₙ, μ) ≤ 8 δ + 4 ∫ ε in δ..D, √(N(ε) / n)`, with the covering numbers `N(ε)` of `A`. -/
theorem lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_setLIntegral {A : Set Y}
    {δ D : ℝ≥0} (hX : ∀ k, HasLaw (X k) μ P) (hind : Pairwise fun k l ↦ X k ⟂ᵢ[P] X l)
    (hA : ∀ᵐ x ∂μ, x ∈ A) (hδ : 0 < δ) (hδD : δ ≤ D) (hD : coveringNumber D A ≤ 1) :
    ∫⁻ ω, wassersteinEDist 1 (empiricalFiniteMeasure fun k ↦ X k ω : Measure Y) μ ∂P ≤
      8 * δ + 4 * ∫⁻ ε in Ioc (δ : ℝ) D,
        ((coveringNumber ε.toNNReal A : ℝ≥0∞) / Fintype.card κ) ^ (2⁻¹ : ℝ) := by
  have hDpos : 0 < D := hδ.trans_le hδD
  set g : ℝ → ℝ≥0∞ := fun ε ↦
    ((coveringNumber ε.toNNReal A : ℝ≥0∞) / Fintype.card κ) ^ (2⁻¹ : ℝ) with hg
  have hanti : Antitone g := fun a b hab ↦ by
    have := coveringNumber_anti (A := A) (Real.toNNReal_le_toNNReal hab)
    simp only [hg]
    gcongr
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near_of_lt_one (div_pos hδ hDpos)
    ((div_le_one hDpos).2 hδD) (by norm_num : (0 : ℝ≥0) < 2⁻¹) (by norm_num)
  rw [lt_div_iff₀ hDpos, mul_comm] at hm1
  rw [div_le_iff₀ hDpos, mul_comm] at hm2
  have hK : (D * 2⁻¹ ^ (m - 1) : ℝ≥0) ≤ 4 * δ := by
    refine le_trans ?_ (mul_le_mul_right hm1.le 4)
    rcases m with _ | m
    · rw [← NNReal.coe_le_coe]
      push_cast
      linarith [D.coe_nonneg]
    · refine le_of_eq ?_
      rw [Nat.add_sub_cancel, pow_succ, pow_succ]
      ring_nf
  refine (lintegral_wassersteinEDist_one_empiricalFiniteMeasure_le_sum_coveringNumber (A := A)
    (ε := fun k ↦ D * 2⁻¹ ^ k) (K := m - 1) hX hind hA (fun k _ ↦ by positivity)
    (by simpa using hD)).trans (add_le_add ?_ ?_)
  · calc 2 * ((D * 2⁻¹ ^ (m - 1) : ℝ≥0) : ℝ≥0∞) ≤ 2 * ((4 * δ : ℝ≥0) : ℝ≥0∞) := by gcongr
      _ = 8 * δ := by
        rw [ENNReal.coe_mul, ← mul_assoc]
        norm_num
  rcases m with _ | m
  · simp
  have hr : (D * 2⁻¹ * 2⁻¹ ^ m : ℝ≥0) = D * 2⁻¹ ^ (m + 1) := by rw [pow_succ', mul_assoc]
  have hsum := mul_sum_range_geometric_mul_le_setLIntegral_Ioc (hanti.antitoneOn _)
    (by norm_num : (2⁻¹ : ℝ≥0) ≤ 1) (D * 2⁻¹) m
  rw [hr, Finset.mul_sum] at hsum
  refine le_trans ?_ (mul_le_mul_right (hsum.trans (lintegral_mono_set
    (Ioc_subset_Ioc (NNReal.coe_le_coe.2 hm2) (NNReal.coe_le_coe.2 (mul_le_of_le_one_right
      zero_le (by norm_num)))))) 4)
  rw [Finset.mul_sum, Nat.add_sub_cancel]
  refine Finset.sum_le_sum fun k _ ↦ le_of_eq ?_
  have h1 : (D * 2⁻¹ ^ (k + 1) : ℝ≥0) = D * 2⁻¹ * 2⁻¹ ^ k := by rw [pow_succ', mul_assoc]
  have h2 : (4 : ℝ≥0∞) * ((1 - (2⁻¹ : ℝ≥0)) * (D * 2⁻¹ * 2⁻¹ ^ k : ℝ≥0)) =
      (D * 2⁻¹ ^ k : ℝ≥0) := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_mul]
    rw [← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
    refine congrArg _ (NNReal.coe_injective ?_)
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub (by norm_num)]
    push_cast
    ring
  rw [h1, ← mul_assoc, ← mul_assoc]
  rw [mul_assoc 4, h2, hg]
  simp only [Real.toNNReal_coe]

end MeasureTheory
