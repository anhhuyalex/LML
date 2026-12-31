/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.FatShattering
import LeanMachineLearning.ForMathlib.Probability.GlivenkoCantelli
public import TauCeti.Combinatorics.SetFamily.VCDimSet

import LeanMachineLearning.ForMathlib.Analysis.Convex.Legendre
import LeanMachineLearning.ForMathlib.Analysis.Convex.SignAverage
import LeanMachineLearning.ForMathlib.Combinatorics.FatShatteringCovering
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.RandomField.MetricEntropy
public import TauCeti.Statistics.Learning.Risk.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.SignedSumEntropy

/-!
# Glivenko–Cantelli classes and shattered sets of sample points

Let `f t`, `t : T`, be a countable class of uniformly bounded measurable functions, and let
`z 1, z 2, …` be independent with law `μ`. The law of large numbers holds uniformly over the class
if and only if, at every scale `γ > 0`, the class shatters only a vanishing fraction of the sample:
the largest number of indices `i ≤ n` for which the points `z i` are shattered at scale `γ` is
`o(n)` in probability. For a class of sets this number is the VC dimension of the traces of the
class on the sample.

The dimension of the whole class may be infinite, so the criterion covers classes for which the
law of large numbers holds for some laws `μ` and not for others.

## Main results

* `ProbabilityTheory.mul_card_le_average_iSup_abs_sum_of_shatters`: averages with random signs are
  large if many sample points are shattered.
* `ProbabilityTheory.canonicalCoveringNumber_le_of_shatters_card_le`: the covering numbers in `L²`
  of the empirical measure are small if few sample points are shattered.
* `ProbabilityTheory.glivenkoCantelli_iff_shatters`: the criterion for classes of functions.
* `ProbabilityTheory.glivenkoCantelli_iff_vcDimSet`: the criterion for classes of sets.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.10(a), (b).
-/

public section

open Filter FunctionClass MeasureTheory TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι T : Type*} [Fintype ι] {C γ : ℝ}

/-- **Averages with random signs are large if many points are shattered**: if the vectors `a t`
shatter the set `I` of coordinates at scale `γ`, then `𝔼 ⨆ t, |∑ i, σ i * a t i| ≥ γ |I| / 2`. -/
theorem mul_card_le_average_iSup_abs_sum_of_shatters [DecidableEq ι] {a : T → ι → ℝ}
    (ha : ∀ t i, |a t i| ≤ C) {I : Finset ι} (hI : Shatters (Set.range a) γ I) :
    γ / 2 * I.card ≤
      ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool, ⨆ t, |∑ i, labelSign (σ i) * a t i| := by
  obtain ⟨h, G, hG, hle⟩ := hI.exists_finset_forall_sum_mul_add_le
  have : Nonempty T := by
    obtain ⟨f, hf, -⟩ := hle 0
    exact (hG hf).nonempty
  have hb (u : ι → ℝ) : BddAbove (Set.range fun t => |∑ i, u i * a t i|) :=
    ⟨∑ i, |u i| * C, Set.forall_mem_range.2 fun t =>
      Finset.univ.abs_sum_le_sum_of_abs_le fun i _ => (abs_mul _ _).trans_le <|
        mul_le_mul_of_nonneg_left (ha t i) (abs_nonneg _)⟩
  have hconv : ConvexOn ℝ Set.univ fun u : ι → ℝ => ⨆ t, |∑ i, u i * a t i| :=
    convexOn_ciSup (fun t => (convexOn_univ_norm (E := ℝ)).comp_linearMap
      (∑ i, (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight (a t i)) |>.congr
        fun u _ => by simp) fun u _ => hb u
  -- the signs outside `I` may be replaced by zero
  have h1 := hconv.sum_comp_labelSign_mul_le_of_abs_le
    (a := (I : Set ι).indicator 1) (b := 1) fun i => by
      by_cases hi : i ∈ I <;> simp [hi]
  -- a lower bound for each vector of signs
  have h2 (σ : ι → Bool) : ∑ x : I, labelSign (σ x) * h x + γ / 2 * I.card ≤
      ⨆ t, |∑ i, labelSign (σ i) * (I : Set ι).indicator 1 i * a t i| := by
    obtain ⟨_, hf, hle⟩ := hle fun x => labelSign (σ x)
    obtain ⟨t, rfl⟩ := hG hf
    simp only [abs_labelSign, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, mul_one] at hle
    refine hle.trans (((Finset.sum_coe_sort I fun i => labelSign (σ i) * a t i).trans
      ?_).trans_le ((le_abs_self _).trans (le_ciSup (hb _) t)))
    simp [Set.indicator_apply, Finset.sum_ite_mem]
  have h3 : ∑ σ : ι → Bool, ∑ x : I, labelSign (σ x) * h x = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, sum_labelSign_apply, zero_mul, Finset.sum_const_zero]
  have h4 := (Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => h2 σ).trans h1
  rw [Finset.sum_add_distrib, h3, zero_add] at h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Pi.one_apply, mul_one] at h4
  rwa [le_inv_mul_iff₀ (by positivity)]

variable {Z : Type*} [MeasurableSpace Z] {f : T → Z → ℝ}

/-- **The entropy is small if few sample points are shattered**: if the class, with values in
`[-C, C]`, shatters at scale `ε / 34` at most `d` points of the sample `z`, its covering number at
scale `ε ≤ 2 C` in `L²` of the empirical measure is at most `exp (60 d log (4 C / ε))`. -/
theorem canonicalCoveringNumber_le_of_shatters_card_le [Nonempty ι] (hf : ∀ t, Measurable (f t))
    (hC : ∀ t x, |f t x| ≤ C) (z : ι → Z) {ε : ℝ} (hε : 0 < ε) (hεC : ε ≤ 2 * C) {d : ℕ}
    (hd : ∀ I : Finset ι, Shatters (Set.range fun t i => f t (z i)) (ε / 34) I → I.card ≤ d) :
    canonicalCoveringNumber f (empiricalFiniteMeasure z : Measure Z) ε ≤
      ENNReal.ofReal (Real.exp (60 * d * Real.log (4 * C / ε))) := by
  classical
  have hC0 : 0 < C := by linarith only [hε, hεC]
  set F := Set.range fun t i => f t (z i)
  obtain ⟨G, hGF, hcard, hcov⟩ := exists_finset_cover_sample_of_shatters_card_le
    (F := (C⁻¹ • ·) '' F) (id : ι → ι) le_rfl (div_pos hε hC0) ((div_le_iff₀ hC0).2 hεC)
    (d := d) (by
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ i
      simpa [abs_mul, abs_of_pos hC0, inv_mul_le_iff₀ hC0] using hC t (z i))
    fun I hI => hd I <| by
      refine Shatters.of_image_smul (inv_pos.2 hC0) ?_
      rwa [show C⁻¹ * (ε / 34) = ε / C / 34 by ring]
  have hval (g) (hg : g ∈ G) : ∃ t, C⁻¹ • (fun i => f t (z i)) = g := by
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hGF hg
    exact ⟨t, ht⟩
  rcases isEmpty_or_nonempty T with hT | hT
  · simp
  choose! s hs using hval
  have hcover (t : T) : ∃ c ∈ G.image s,
      canonicalDist f (empiricalFiniteMeasure z : Measure Z) t c ≤ ε := by
    obtain ⟨g, hg, hlt⟩ := hcov _ ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨s g, Finset.mem_image_of_mem s hg, ?_⟩
    have hn : 0 < √(Fintype.card ι : ℝ) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    refine le_of_mul_le_mul_left ?_ hn
    rw [sqrt_card_mul_canonicalDist_empiricalFiniteMeasure hf, ← Real.sqrt_sq hε.le,
      ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [← hs g hg] at hlt
    simp only [id, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hC0),
      Real.rpow_two, mul_pow, sq_abs, ← Finset.mul_sum, div_pow] at hlt
    rw [inv_pow, inv_mul_lt_iff₀ (by positivity)] at hlt
    refine hlt.le.trans_eq ?_
    field_simp
  refine (ENat.toENNReal_le.2 (canonicalCoveringNumber_le_card hcover)).trans ?_
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((Nat.cast_le.2 Finset.card_image_le).trans ?_)
  refine (Real.le_exp_log _).trans (Real.exp_le_exp.2 (hcard.trans_eq ?_))
  rw [div_div_eq_mul_div]
  ring

variable [Countable T] (μ : Measure Z) [IsProbabilityMeasure μ]

/-- **Many shattered sample points are unlikely if the averages with random signs are small.** -/
theorem measureReal_exists_shatters_le [DecidableEq ι] (hf : ∀ t, Measurable (f t))
    (hC : ∀ t x, |f t x| ≤ C) (hγ : 0 ≤ γ) (k : ℝ) :
    γ / 2 * k * (Measure.pi fun _ : ι => μ).real {z | ∃ I : Finset ι,
        Shatters (Set.range fun t i => f t (z i)) γ I ∧ k < I.card} ≤
      ∫ z, ((2 : ℝ) ^ Fintype.card ι)⁻¹ * ∑ σ : ι → Bool,
        ⨆ t, |∑ i, labelSign (σ i) * f t (z i)| ∂(Measure.pi fun _ : ι => μ) := by
  rcases le_or_gt k 0 with hk | hk
  · refine (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hk)
      measureReal_nonneg).trans (integral_nonneg fun z => mul_nonneg (by positivity) <|
        Finset.sum_nonneg fun σ _ => Real.iSup_nonneg fun t => abs_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity))
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => mul_nonneg (by positivity) <|
      Finset.sum_nonneg fun σ _ => Real.iSup_nonneg fun t => abs_nonneg _)
        (integrable_average_iSup_abs_sum μ hf hC) _)
  rintro z ⟨I, hI, hkI⟩
  exact (mul_le_mul_of_nonneg_left hkI.le (by positivity)).trans
    (mul_card_le_average_iSup_abs_sum_of_shatters (fun t i => hC t (z i)) hI)

variable [Nonempty T]

/-- **Glivenko–Cantelli classes and shattered sample points**: for a countable class of uniformly
bounded functions, the averages over independent samples converge almost surely to the expectations,
uniformly over the class, if and only if at every scale `γ > 0` the largest number of shattered
sample points is `o(n)` in probability. -/
theorem glivenkoCantelli_iff_shatters (hf : ∀ t, Measurable (f t)) (hC : ∀ t x, |f t x| ≤ C) :
    (∀ᵐ x ∂Measure.infinitePi fun _ : ℕ => μ, Tendsto (fun n : ℕ =>
        (⨆ t, |∑ i : Fin n, (f t (x i) - ∫ y, f t y ∂μ)|) / n) atTop (𝓝 0)) ↔
      ∀ γ > 0, ∀ δ > (0 : ℝ), Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => μ).real
        {z | ∃ I : Finset (Fin n), Shatters (Set.range fun t i => f t (z i)) γ I ∧
          δ * n < I.card}) atTop (𝓝 0) := by
  have htfae := glivenkoCantelli_tfae μ hf hC
  constructor
  · intro h γ hγ δ hδ
    have h3 := (htfae.out 2 3).1 h
    replace h3 := h3.const_mul (γ / 2 * δ)⁻¹
    rw [mul_zero] at h3
    refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ h3
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have := measureReal_exists_shatters_le (ι := Fin n) μ hf hC hγ.le (δ * n)
    rw [Fintype.card_fin] at this
    rw [le_inv_mul_iff₀ (by positivity), le_div_iff₀ hn']
    refine le_trans (le_of_eq ?_) this
    ring
  intro h
  refine (htfae.out 2 5).2 fun ε hε δ hδ => ?_
  -- the scale is taken at most `2 C'`, for a positive bound `C'`
  set C' := max C 1
  have hC' : 0 < C' := lt_max_of_lt_right one_pos
  have hfC' (t : T) (x : Z) : |f t x| ≤ C' := (hC t x).trans (le_max_left _ _)
  set ε' := min ε (2 * C')
  have hε' : 0 < ε' := lt_min hε (by positivity)
  have hL : 0 < 60 * Real.log (4 * C' / ε') := by
    refine mul_pos (by norm_num) (Real.log_pos ((one_lt_div hε').2 ?_))
    linarith only [hC', min_le_right ε (2 * C')]
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_
    (h (ε' / 34) (by positivity) (δ / (60 * Real.log (4 * C' / ε'))) (by positivity))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine measureReal_mono fun z hz => ?_
  by_contra hno
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hno
  refine hz.not_ge ((ENat.toENNReal_le.2
    (canonicalCoveringNumber_antitone (min_le_left ε (2 * C')))).trans
      ((canonicalCoveringNumber_le_of_shatters_card_le hf hfC' z hε' (min_le_right _ _)
        fun I hI => Nat.le_floor (hno I hI)).trans ?_))
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) hL.le).trans_eq ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hL.ne']

/-- **Glivenko–Cantelli classes of sets** (van Handel, Problem 7.10(a), (b)): for a countable class
of measurable sets, the empirical frequencies converge almost surely to the probabilities, uniformly
over the class, if and only if the VC dimension of the traces of the class on the sample is `o(n)`
in probability. The VC dimension of the class itself may be infinite. -/
theorem glivenkoCantelli_iff_vcDimSet {A : T → Set Z} (hA : ∀ t, MeasurableSet (A t)) :
    (∀ᵐ x ∂Measure.infinitePi fun _ : ℕ => μ, Tendsto (fun n : ℕ =>
        (⨆ t, |∑ i : Fin n, ((A t).indicator 1 (x i) - μ.real (A t))|) / n) atTop (𝓝 0)) ↔
      ∀ δ > (0 : ℝ), Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => μ).real
        {z | ENNReal.ofReal (δ * n) < (Set.range fun t => z ⁻¹' A t).vcDimSet}) atTop (𝓝 0) := by
  have h := glivenkoCantelli_iff_shatters μ (f := fun t => (A t).indicator 1) (C := 1)
    (fun t => measurable_one.indicator (hA t)) fun t x => by
      by_cases hx : x ∈ A t <;> simp [hx]
  simp only [integral_indicator_one (hA _)] at h
  rw [h]
  have hrange {n : ℕ} (z : Fin n → Z) : (Set.range fun t i => (A t).indicator (1 : Z → ℝ) (z i)) =
      (fun s => s.indicator (1 : Fin n → ℝ)) '' Set.range fun t => z ⁻¹' A t := by
    rw [← Set.range_comp]
    rfl
  have hset {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
      {z : Fin n → Z | ∃ I : Finset (Fin n),
        Shatters (Set.range fun t i => (A t).indicator (1 : Z → ℝ) (z i)) γ I ∧ δ * n < I.card} =
      {z | ENNReal.ofReal (δ * n) < (Set.range fun t => z ⁻¹' A t).vcDimSet} := by
    ext z
    have hδn : 0 ≤ δ * n := by positivity
    simp only [Set.mem_ofPred_eq, hrange, shatters_image_indicator_iff hγ hγ1]
    refine ⟨fun ⟨I, hI, hlt⟩ => ?_, fun hlt => ?_⟩
    · refine lt_of_lt_of_le ?_ (ENat.toENNReal_le.2 (Set.card_le_vcDimSet hI))
      rwa [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδn]
    by_contra! hno
    refine hlt.not_ge ((ENat.toENNReal_le.2 (Set.vcDimSet_le_iff.2 fun I hI =>
      Nat.cast_le.2 (Nat.le_floor (hno I hI)))).trans ?_)
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le hδn)
  refine ⟨fun h δ hδ => ?_, fun h γ hγ δ hδ => ?_⟩
  · simpa only [hset one_pos le_rfl hδ] using h 1 one_pos δ hδ
  refine squeeze_zero (fun n => measureReal_nonneg) (fun n => measureReal_mono ?_) (h δ hδ)
  rw [← hset (lt_min hγ one_pos) (min_le_right γ 1) hδ]
  exact fun z ⟨I, hI, hlt⟩ => ⟨I, hI.anti (min_le_left _ _), hlt⟩

end ProbabilityTheory
