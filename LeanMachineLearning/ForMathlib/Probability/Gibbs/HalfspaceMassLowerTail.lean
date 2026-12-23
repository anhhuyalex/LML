/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronSteinThirdMoment
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiPiecewise
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdRealSection
public import LeanMachineLearning.ForMathlib.Probability.Concentration.ManyRareEvents
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.BoundedHalfspaceMassTail
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceMassNegativeMoment
public import LeanMachineLearning.ForMathlib.Probability.Moments.BoundedPartDecomposition

/-!
# The lower tail of the mass of a random half-space

Let `G` be a probability measure on a set of vectors `a t` of `ℝ^n`, and let `x` be a random vector
with independent coordinates of mean `0`, variance `1` and a bounded third absolute moment. If two
independent vectors of `G` are rarely close to each other, then the mass `Y = G {t | τ ≤ a t ⬝ᵥ x}`
of a half-space is rarely very small: `P (Y ≤ exp (-l)) ≤ K l ^ (-3 / 2)` for `K ≤ l ≤ n / K`.
For bounded coordinates the bound is `K exp (-l / K)`.

Two assumptions on `G` are used. A vector is longer than `√d` with an exponentially small
probability. The distance of two independent vectors, measured with truncated coordinates and
without a small part of the coordinates, is small with an exponentially small probability. Single
coordinates of a vector may be large. The theorem for unit vectors with coordinates of order
`1 / √n`, for example the points of the scaled discrete cube, is a special case.

The proof for bounded coordinates is in `BoundedHalfspaceMassTail.lean`. For a third moment, the
coordinates of `x` in `[-B, B]` are resampled with their conditional laws. The new row is the sum of
a vector `z` of mean `0`, which is fixed, and of a vector with bounded independent coordinates of
mean `0`. With high probability most coordinates of the second vector have a variance of at least
`1 / 2`. The form `a t ⬝ᵥ z` is less than `-b` for half of the vectors with a probability of order
`b ^ (-3)`. This gives the power `-3 / 2`, because `b` is of the order of `√l`.

For Gaussian coordinates a negative moment of `Y` is bounded, see
`HalfspaceMassNegativeMoment.lean`.

## Main results

* `ProbabilityTheory.exists_forall_measureReal_halfspace_le_exp_of_abs_le`: bounded coordinates.
* `ProbabilityTheory.exists_forall_measureReal_halfspace_le_rpow`: coordinates with a third moment.
* `ProbabilityTheory.exists_forall_measureReal_halfspace_le`: unit vectors with coordinates of order
  `1 / √n`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Sections 8.5 and 9.9. Proposition
  9.9.6 is a bound for random signs, with another proof.
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]

variable {T : Type*} [MeasurableSpace T] {G : Measure T} [IsProbabilityMeasure G] {a : T → ι → ℝ}
  {d m : ℝ}

/-- **A linear form with random coefficients is rarely large for many vectors.** If the coordinates
of `z` are independent with mean `0`, second moment at most `1` and third absolute moment at most
`m`, then `a t ⬝ᵥ z < -b` for half of the vectors with probability of order `b ^ (-3)`. -/
theorem measureReal_half_le_measureReal_dotProduct_lt_le (ha : Measurable a)
    (had : ∀ t, a t ⬝ᵥ a t ≤ d) (hm : 0 ≤ m) (hμ : ∀ i, MemLp (fun z => z) 3 (μ i))
    (hμ1 : ∀ i, ∫ z, z ∂μ i = 0) (hμ2 : ∀ i, ∫ z, z ^ 2 ∂μ i ≤ 1)
    (hμ3 : ∀ i, ∫ z, |z| ^ 3 ∂μ i ≤ m) {b : ℝ} (hb : 0 < b) :
    (Measure.pi μ).real {z | 1 / 2 ≤ G.real {t | a t ⬝ᵥ z < -b}} ≤
      2 * ((9 + 2 * m) * √d ^ 3) / b ^ 3 := by
  have hm' : Measurable fun p : (ι → ℝ) × T => a p.2 ⬝ᵥ p.1 :=
    (ha.comp measurable_snd).dotProduct measurable_fst
  have hf : Measurable fun p : (ι → ℝ) × T => |a p.2 ⬝ᵥ p.1| ^ 3 :=
    (continuous_abs.measurable.comp hm').pow_const 3
  have h3 (t : T) := integral_abs_dotProduct_pow_three_le (had t) hm hμ hμ1 hμ2 hμ3
  have hfi : Integrable (fun p : (ι → ℝ) × T => |a p.2 ⬝ᵥ p.1| ^ 3) ((Measure.pi μ).prod G) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).2 ⟨.of_forall fun t => ?_, ?_⟩
    · have h : MemLp (fun z : ι → ℝ => a t ⬝ᵥ z) 3 (Measure.pi μ) :=
        memLp_finsetSum _ fun i _ =>
          ((hμ i).comp_measurePreserving (measurePreserving_eval μ i)).const_mul (a t i)
      simpa using h.integrable_norm_pow (by norm_num)
    · refine .of_bound hf.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
        ((9 + 2 * m) * √d ^ 3) (.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
      simpa using h3 t
  set S : Set ((ι → ℝ) × T) := {p | a p.2 ⬝ᵥ p.1 < -b} with hS
  have hSm : MeasurableSet S := measurableSet_lt hm' measurable_const
  have h4 : b ^ 3 * ((Measure.pi μ).prod G).real S ≤ (9 + 2 * m) * √d ^ 3 := by
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun p hp => ?_) (by positivity))
      ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun p => by positivity) hfi (b ^ 3)).trans ?_)
    · have hp' : a p.2 ⬝ᵥ p.1 < -b := hp
      exact pow_le_pow_left₀ hb.le (by linarith [neg_le_abs (a p.2 ⬝ᵥ p.1)]) 3
    · rw [integral_prod_symm _ hfi]
      simpa using integral_mono hfi.integral_prod_right (integrable_const _) h3
  have h5 := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi μ)
    (f := fun z => G.real {t | a t ⬝ᵥ z < -b}) (.of_forall fun z => measureReal_nonneg)
    (Measure.integrable_measure_prodMk_left hSm (measure_ne_top ((Measure.pi μ).prod G) S)) (1 / 2)
  have h6 : ∫ z, G.real {t | a t ⬝ᵥ z < -b} ∂Measure.pi μ = ((Measure.pi μ).prod G).real S := by
    have hi : Integrable (S.indicator fun _ => (1 : ℝ)) ((Measure.pi μ).prod G) :=
      (integrable_const 1).indicator hSm
    have h := integral_prod _ hi
    rw [integral_indicator_const _ hSm, smul_eq_mul, mul_one] at h
    rw [h]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have hz : MeasurableSet (Prod.mk z ⁻¹' S) := measurable_prodMk_left hSm
    have e := integral_indicator_const (μ := G) (1 : ℝ) hz
    rw [smul_eq_mul, mul_one] at e
    exact e.symm
  rw [h6] at h5
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ b ^ 3)]

/-- An event of small probability has a small probability for a pair of independent points of a
set of probability at least `1 / 2`. -/
private theorem measureReal_cond_prod_cond_le {A : Set T} (hA : 1 / 2 ≤ G.real A)
    (S : Set (T × T)) :
    (G[|A].prod G[|A]).real S ≤ 4 * (G.prod G).real S := by
  have h2 : (G.real A)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have h0 : 0 ≤ (G.real A)⁻¹ := inv_nonneg.2 measureReal_nonneg
  have hr : ((G.restrict A).prod (G.restrict A)).real S ≤ (G.prod G).real S := by
    rw [Measure.prod_restrict]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_apply_le _ _)
  rw [ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right,
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
    ← mul_assoc]
  exact mul_le_mul (by nlinarith [show (G A).toReal⁻¹ = (G.real A)⁻¹ from rfl]) hr
    measureReal_nonneg (by norm_num)

/-- **Splitting off a part of a linear form.** Let `v` be at least `-b` on a set `A` of mass at
least `1 / 2`. If `{τ ≤ v + v'}` has mass at most `q`, then `{b + τ ≤ v'}` has mass at most `2 q`
given `A`. -/
private theorem measureReal_cond_le {v v' : T → ℝ} (hv : Measurable v) {b τ τ' q : ℝ}
    (hA : 1 / 2 ≤ G.real {t | -b ≤ v t}) (hτ : b + τ ≤ τ') (h : G.real {t | τ ≤ v t + v' t} ≤ q) :
    (G[|{t | -b ≤ v t}]).real {t | τ' ≤ v' t} ≤ 2 * q := by
  have hm : MeasurableSet {t | -b ≤ v t} := measurableSet_le measurable_const hv
  have h1 : G.real ({t | -b ≤ v t} ∩ {t | τ' ≤ v' t}) ≤ q :=
    (measureReal_mono fun t ht => show τ ≤ v t + v' t by
      have h1 : -b ≤ v t := ht.1
      have h2 : τ' ≤ v' t := ht.2
      linarith).trans h
  have h2 : (G.real {t | -b ≤ v t})⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  rw [measureReal_def, cond_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv]
  exact mul_le_mul h2 h1 measureReal_nonneg zero_le_two

/-- The centred law of one resampled coordinate, and the Dirac measure at `0` for a coordinate that
is not resampled: the bound, the mean and the variance. -/
private theorem map_ite_sub_bounds {ν : Measure ℝ} [IsProbabilityMeasure ν] {B c : ℝ} {r : Prop}
    [Decidable r] (hB : 1 ≤ B) (hνB : ∀ᵐ v ∂ν, |v| ≤ B) (hc : |c| ≤ 1 / 4) (hν1 : ∫ v, v ∂ν = c)
    (hν2 : 1 / 2 ≤ ∫ v, (v - c) ^ 2 ∂ν) : Measurable (fun v : ℝ => if r then v - c else 0) ∧
      (∀ᵐ x ∂ν.map fun v => if r then v - c else 0, |x| ≤ 2 * B) ∧
      ∫ x, x ∂ν.map (fun v => if r then v - c else 0) = 0 ∧
      (r → 1 / 2 ≤ ∫ x, x ^ 2 ∂ν.map fun v => if r then v - c else 0) := by
  have hηm : Measurable fun v : ℝ => if r then v - c else 0 := by
    by_cases h : r
    · simpa only [h, ite_true] using (measurable_id' (α := ℝ)).sub_const c
    · simpa only [h, ite_false] using measurable_const
  refine ⟨hηm, ?_, ?_, fun h => ?_⟩
  · refine (ae_map_iff hηm.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).2 ?_
    filter_upwards [hνB] with v hv
    by_cases h : r
    · simp only [h, ite_true]
      linarith [abs_sub v c]
    · simp only [h, ite_false, abs_zero]
      linarith
  · rw [integral_map (f := fun x : ℝ => x) hηm.aemeasurable aestronglyMeasurable_id]
    by_cases h : r
    · simp only [h, ite_true]
      have hi : Integrable (fun v : ℝ => v) ν := .of_bound aestronglyMeasurable_id B hνB
      rw [integral_sub hi (integrable_const _), hν1,
        integral_const, probReal_univ, one_smul, sub_self]
    · simp [h]
  · rw [integral_map hηm.aemeasurable (by fun_prop)]
    simpa only [h, ite_true] using hν2

/-- **The tail for fixed large coordinates.** The vector `w` decides which coordinates of the row
are resampled inside `[-B, B]`. For fixed `w` the row is the sum of a fixed vector `z`, with
coordinates `c i` or `w i`, and of a vector with bounded independent coordinates of mean `0`. The
bound `hP` for bounded rows is applied to the measure `G` conditioned on `-b ≤ a t ⬝ᵥ z`. -/
private theorem measureReal_section_le (ha : Measurable a) {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {B ρ θ b τ τ' β β' q p : ℝ} {c w : ι → ℝ} (hB : 1 ≤ B)
    (hνB : ∀ i, ∀ᵐ v ∂ν i, |v| ≤ B) (hc : ∀ i, |c i| ≤ 1 / 4) (hν1 : ∀ i, ∫ v, v ∂ν i = c i)
    (hν2 : ∀ i, 1 / 2 ≤ ∫ v, (v - c i) ^ 2 ∂ν i) {g : ι → ℝ → ℝ}
    (hG : ∀ I : Finset ι, (1 - ρ) * Fintype.card ι ≤ I.card →
      (G.prod G).real {q | ∑ i ∈ I, (g i (a q.1 i) - g i (a q.2 i)) ^ 2 ≤ θ} ≤ β)
    (hβ : 4 * β ≤ β')
    (hP : ∀ (G' : Measure T) [IsProbabilityMeasure G'] (κ : ι → Measure ℝ)
      [∀ i, IsProbabilityMeasure (κ i)] (I : Finset ι), (∀ i, ∀ᵐ x ∂κ i, |x| ≤ 2 * B) →
      (∀ i, ∫ x, x ∂κ i = 0) → (∀ i ∈ I, 1 / 2 ≤ ∫ x, x ^ 2 ∂κ i) →
      (G'.prod G').real {q | ∑ i ∈ I, (g i (a q.1 i) - g i (a q.2 i)) ^ 2 ≤ θ} ≤ β' →
      (Measure.pi κ).real {y | G'.real {t | τ' ≤ a t ⬝ᵥ y} ≤ 2 * q} ≤ p)
    (hw : ((Finset.univ.filter fun i => B < |w i|).card : ℝ) ≤ ρ * Fintype.card ι)
    (hwb : 1 / 2 ≤ G.real {t | -b ≤ a t ⬝ᵥ fun i => if |w i| ≤ B then c i else w i})
    (hτ : b + τ ≤ τ') :
    (Measure.pi ν).real {v | G.real {t | τ ≤ a t ⬝ᵥ fun i => if |w i| ≤ B then v i else w i} ≤
      q} ≤ p := by
  set z : ι → ℝ := fun i => if |w i| ≤ B then c i else w i with hz
  set I : Finset ι := Finset.univ.filter fun i => |w i| ≤ B with hI
  set η : ι → ℝ → ℝ := fun i v => if |w i| ≤ B then v - c i else 0 with hη
  have hη' (i : ι) := map_ite_sub_bounds (r := |w i| ≤ B) hB (hνB i) (hc i) (hν1 i) (hν2 i)
  have hηm (i : ι) : Measurable (η i) := (hη' i).1
  have hκ (i : ι) : IsProbabilityMeasure ((ν i).map (η i)) :=
    (Measure.isProbabilityMeasure_map_iff (hηm i).aemeasurable).2 inferInstance
  have hmp : MeasurePreserving (fun (v : ι → ℝ) i => η i (v i)) (Measure.pi ν)
      (Measure.pi fun i => (ν i).map (η i)) :=
    measurePreserving_pi _ _ fun i => ⟨hηm i, rfl⟩
  have hA : G {t | -b ≤ a t ⬝ᵥ z} ≠ 0 := fun h => by
    rw [measureReal_def, h] at hwb
    norm_num at hwb
  have hG' := cond_isProbabilityMeasure hA
  have hcard : (1 - ρ) * Fintype.card ι ≤ I.card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      fun i => |w i| ≤ B
    simp only [not_le, Finset.card_univ] at h
    have h' : (I.card : ℝ) + (Finset.univ.filter fun i => B < |w i|).card = Fintype.card ι := by
      exact_mod_cast h
    linarith
  have key := hP (G[|{t | -b ≤ a t ⬝ᵥ z}]) (fun i => (ν i).map (η i)) I (fun i => (hη' i).2.1)
    (fun i => (hη' i).2.2.1) (fun i hi => (hη' i).2.2.2 (Finset.mem_filter.1 hi).2)
    (((measureReal_cond_prod_cond_le hwb _).trans
      (mul_le_mul_of_nonneg_left (hG I hcard) (by norm_num))).trans hβ)
  -- the row is `z + y`
  refine le_trans ?_ key
  have hm : Measurable fun y : ι → ℝ => (G[|{t | -b ≤ a t ⬝ᵥ z}]).real {t | τ' ≤ a t ⬝ᵥ y} :=
    measurable_measureReal_setOf_le (u := fun t (y : ι → ℝ) => a t ⬝ᵥ y)
      ((ha.comp measurable_fst).dotProduct measurable_snd) τ'
  rw [← hmp.measureReal_preimage (measurableSet_le hm measurable_const).nullMeasurableSet]
  refine measureReal_mono fun v hv => measureReal_cond_le (ha.dotProduct measurable_const) hwb hτ
    (le_of_eq_of_le ?_ hv)
  congr 1
  ext t
  rw [mem_ofPred_eq, mem_ofPred_eq, ← dotProduct_add]
  have e : (z + fun i => η i (v i)) = fun i => if |w i| ≤ B then v i else w i := by
    ext i
    by_cases h : |w i| ≤ B <;> simp [hz, hη, h]
  rw [e]

/-- **Few coordinates are large.** By the third moment, a row has more than `ρ n` coordinates
outside `[-B, B]` with probability at most `exp (-n)`, if `m / B ^ 3 ≤ exp (-2 / ρ)`. -/
private theorem measureReal_mul_card_lt_card_filter_abs_le
    (hμ : ∀ i, Integrable (fun x => |x| ^ 3) (μ i)) (hμ3 : ∀ i, ∫ x, |x| ^ 3 ∂μ i ≤ m) {B ρ : ℝ}
    (hB : 0 < B) (hρ : 0 < ρ) (hBρ : m / B ^ 3 ≤ Real.exp (-(2 / ρ))) :
    (Measure.pi μ).real {w | ρ * Fintype.card ι <
      (Finset.univ.filter fun i => B < |w i|).card} ≤ Real.exp (-Fintype.card ι) := by
  refine measureReal_mul_card_lt_card_filter_le (μ := μ) (A := fun _ => {x : ℝ | B < |x|})
    (fun _ => measurableSet_lt measurable_const (by fun_prop)) hρ fun i => le_trans ?_ hBρ
  rw [le_div_iff₀' (pow_pos hB 3)]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun x hx => ?_) (by positivity))
    ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => by positivity) (hμ i) (B ^ 3)).trans
      (hμ3 i))
  exact pow_le_pow_left₀ hB.le (le_of_lt hx) 3

/-- **The tail for coordinates with a third moment, at one scale.** The row has more than `ρ n`
coordinates outside `[-B, B]` with probability at most `exp (-n)`. The part `z` of the row which is
fixed in `measureReal_section_le` has mean `0`, so `a t ⬝ᵥ z < -b` for half of the vectors with
probability of order `b ^ (-3)`. -/
private theorem measureReal_halfspace_le_add_add (ha : Measurable a)
    (had : ∀ t, a t ⬝ᵥ a t ≤ d) (hm : 0 ≤ m) (hμ : ∀ i, Integrable (fun x => |x| ^ 3) (μ i))
    (hμ1 : ∀ i, ∫ x, x ∂μ i = 0) (hμ2 : ∀ i, ∫ x, x ^ 2 ∂μ i = 1)
    (hμ3 : ∀ i, ∫ x, |x| ^ 3 ∂μ i ≤ m) {B ρ θ b τ τ' β β' q p : ℝ} (hB1 : 1 ≤ B)
    (hB : 8 * m ≤ B) (hρ : 0 < ρ) (hBρ : m / B ^ 3 ≤ Real.exp (-(2 / ρ))) (hb : 0 < b)
    (hp : 0 ≤ p) {g : ι → ℝ → ℝ}
    (hG : ∀ I : Finset ι, (1 - ρ) * Fintype.card ι ≤ I.card →
      (G.prod G).real {q | ∑ i ∈ I, (g i (a q.1 i) - g i (a q.2 i)) ^ 2 ≤ θ} ≤ β)
    (hβ : 4 * β ≤ β')
    (hP : ∀ (G' : Measure T) [IsProbabilityMeasure G'] (κ : ι → Measure ℝ)
      [∀ i, IsProbabilityMeasure (κ i)] (I : Finset ι), (∀ i, ∀ᵐ x ∂κ i, |x| ≤ 2 * B) →
      (∀ i, ∫ x, x ∂κ i = 0) → (∀ i ∈ I, 1 / 2 ≤ ∫ x, x ^ 2 ∂κ i) →
      (G'.prod G').real {q | ∑ i ∈ I, (g i (a q.1 i) - g i (a q.2 i)) ^ 2 ≤ θ} ≤ β' →
      (Measure.pi κ).real {y | G'.real {t | τ' ≤ a t ⬝ᵥ y} ≤ 2 * q} ≤ p) (hτ : b + τ ≤ τ') :
    (Measure.pi μ).real {x | G.real {t | τ ≤ a t ⬝ᵥ x} ≤ q} ≤
      Real.exp (-Fintype.card ι) + 2 * ((9 + 2 * (m + 1)) * √d ^ 3) / b ^ 3 + p := by
  choose ν c hν hmp hνB hc hν1 hν2 hz1 hz2 hz3 using fun i =>
    exists_boundedPart (hμ i) (hμ1 i) (hμ2 i) (hμ3 i) hB1 hB
  have hφm (i : ι) : Measurable fun w : ℝ => if |w| ≤ B then c i else w :=
    Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_id
  have h1 := measureReal_mul_card_lt_card_filter_abs_le hμ hμ3 (one_pos.trans_le hB1) hρ hBρ
  -- the fixed part of the row
  have hκ (i : ι) : IsProbabilityMeasure ((μ i).map fun w => if |w| ≤ B then c i else w) :=
    (Measure.isProbabilityMeasure_map_iff (hφm i).aemeasurable).2 inferInstance
  have hmz : MeasurePreserving (fun (w : ι → ℝ) i => if |w i| ≤ B then c i else w i)
      (Measure.pi μ) (Measure.pi fun i => (μ i).map fun w => if |w| ≤ B then c i else w) :=
    measurePreserving_pi _ _ fun i => ⟨hφm i, rfl⟩
  have h2 := measureReal_half_le_measureReal_dotProduct_lt_le (G := G)
    (μ := fun i => (μ i).map fun w => if |w| ≤ B then c i else w) ha had (m := m + 1)
    (by linarith) (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) hb
  · have hm2 : Measurable fun z : ι → ℝ => G.real {t | a t ⬝ᵥ z < -b} :=
      (measurable_measure_prodMk_right (measurableSet_lt ((ha.comp measurable_fst).dotProduct
        measurable_snd) measurable_const)).ennreal_toReal
    rw [← hmz.measureReal_preimage (measurableSet_le measurable_const hm2).nullMeasurableSet] at h2
    have hΦ := measurePreserving_prod_pi_map hmp
    have hm3 : Measurable fun x : ι → ℝ => G.real {t | τ ≤ a t ⬝ᵥ x} :=
      measurable_measureReal_setOf_le (u := fun t (y : ι → ℝ) => a t ⬝ᵥ y)
        ((ha.comp measurable_fst).dotProduct measurable_snd) τ
    have hS := measurableSet_le hm3 (measurable_const (a := q))
    rw [← hΦ.measureReal_preimage hS.nullMeasurableSet]
    refine (measureReal_prod_le_add (hΦ.measurable hS) _ hp fun w hw => ?_).trans
      (add_le_add_left ((measureReal_union_le _ _).trans (add_le_add h1 h2)) p)
    simp only [mem_union, mem_ofPred_eq, mem_preimage, not_or, not_lt, not_le] at hw
    refine measureReal_section_le ha hB1 hνB hc hν1 hν2 hG hβ hP hw.1 ?_ hτ
    have h3 := probReal_compl_eq_one_sub (μ := G) (measurableSet_lt
      (ha.dotProduct (measurable_const (a := fun i => if |w i| ≤ B then c i else w i)))
      (measurable_const (a := -b)))
    have h4 : {t | a t ⬝ᵥ (fun i => if |w i| ≤ B then c i else w i) < -b}ᶜ =
        {t | -b ≤ a t ⬝ᵥ fun i => if |w i| ≤ B then c i else w i} := by ext; simp
    rw [h4] at h3
    linarith [hw.2]
  · refine (memLp_map_measure_iff aestronglyMeasurable_id (hφm i).aemeasurable).2 ?_
    refine ((memLp_three_of_integrable_abs_pow_three (hμ i)).abs.add (memLp_const (1 : ℝ))).mono'
      (hφm i).aestronglyMeasurable (.of_forall fun x => ?_)
    by_cases h : |x| ≤ B
    · simp only [Function.comp_apply, h, ite_true, Real.norm_eq_abs]
      exact ((hc i).trans (by norm_num)).trans (le_add_of_nonneg_left (abs_nonneg x))
    · simp [h]
  · rw [integral_map (f := fun x : ℝ => x) (hφm i).aemeasurable aestronglyMeasurable_id]
    exact hz1 i
  · rw [integral_map (hφm i).aemeasurable (by fun_prop)]
    exact hz2 i
  · rw [integral_map (hφm i).aemeasurable (by fun_prop)]
    exact hz3 i

/-- **Long vectors do not matter.** If the vectors with `|a t| ^ 2 > d` are replaced by `0`, then
the half-spaces with a positive threshold lose mass, and the event that two independent vectors are
close gains at most twice the mass of the long vectors. -/
private theorem exists_dotProduct_self_le (ha : Measurable a) (hd : 0 ≤ d) (g : ι → ℝ → ℝ)
    (θ : ℝ) : ∃ a' : T → ι → ℝ, Measurable a' ∧ (∀ t, a' t ⬝ᵥ a' t ≤ d) ∧
      (∀ τ, 0 < τ → ∀ x, G.real {t | τ ≤ a' t ⬝ᵥ x} ≤ G.real {t | τ ≤ a t ⬝ᵥ x}) ∧
      ∀ I : Finset ι, (G.prod G).real {q | ∑ i ∈ I, (g i (a' q.1 i) - g i (a' q.2 i)) ^ 2 ≤ θ} ≤
        (G.prod G).real {q | ∑ i ∈ I, (g i (a q.1 i) - g i (a q.2 i)) ^ 2 ≤ θ} +
          2 * G.real {t | d < a t ⬝ᵥ a t} := by
  have hs : MeasurableSet {t | a t ⬝ᵥ a t ≤ d} := measurableSet_le (ha.dotProduct ha)
    measurable_const
  refine ⟨fun t => if a t ⬝ᵥ a t ≤ d then a t else 0, Measurable.ite hs ha measurable_const,
    fun t => ?_, fun τ hτ x => measureReal_mono fun t ht => ?_, fun I => ?_⟩
  · by_cases h : a t ⬝ᵥ a t ≤ d <;> simp [h, hd]
  · by_cases h : a t ⬝ᵥ a t ≤ d
    · simpa [h] using ht
    · simp only [mem_ofPred_eq, h, ite_false, zero_dotProduct] at ht
      exact absurd ht (not_le.2 hτ)
  · have h1 : (G.prod G).real ({t | d < a t ⬝ᵥ a t} ×ˢ univ) = G.real {t | d < a t ⬝ᵥ a t} := by
      rw [measureReal_prod_prod, probReal_univ, mul_one]
    have h2 : (G.prod G).real (univ ×ˢ {t | d < a t ⬝ᵥ a t}) = G.real {t | d < a t ⬝ᵥ a t} := by
      rw [measureReal_prod_prod, probReal_univ, one_mul]
    have h3 := (measureReal_union_le (μ := G.prod G) ({t | d < a t ⬝ᵥ a t} ×ˢ univ)
      (univ ×ˢ {t | d < a t ⬝ᵥ a t})).trans_eq (congrArg₂ (· + ·) h1 h2)
    rw [two_mul]
    refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add_right h3 _))
    refine measureReal_mono fun q hq => ?_
    by_cases h4 : a q.1 ⬝ᵥ a q.1 ≤ d
    · by_cases h5 : a q.2 ⬝ᵥ a q.2 ≤ d
      · exact Or.inl (by simpa [h4, h5] using hq)
      · exact Or.inr (Or.inr ⟨mem_univ _, not_le.1 h5⟩)
    · exact Or.inr (Or.inl ⟨not_le.1 h4, mem_univ _⟩)

/-- An exponential bound is smaller than the power `l ^ (-3 / 2)`. -/
private theorem exp_neg_div_le_mul_rpow {l K : ℝ} (hK : 0 < K) (hl : 1 ≤ l) :
    Real.exp (-(l / K)) ≤ 2 * K ^ 2 * l ^ (-(3 / 2) : ℝ) := by
  have hl0 : 0 < l := one_pos.trans_le hl
  have h1 := Real.pow_div_factorial_le_exp (l / K) (by positivity) 2
  have h2 : l ^ (-(2 : ℝ)) ≤ l ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [Real.rpow_neg hl0.le, Real.rpow_two, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _)
    (by positivity)]
  refine le_trans (le_of_eq ?_) h1
  norm_num
  field_simp

/-- The power `b ^ (-3)` for a threshold `b` of the order of `√l`. -/
private theorem one_div_pow_three_le_mul_rpow {l K : ℝ} (hK : 0 < K) (hl : 0 < l) :
    1 / (√(l / 2) / (2 * K)) ^ 3 ≤ 32 * K ^ 3 * l ^ (-(3 / 2) : ℝ) := by
  have h1 : 2 / 3 * √l ≤ √(l / 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hl.le]
    linarith
  have h2 : l ^ (-(3 / 2) : ℝ) = (√l ^ 3)⁻¹ := by
    rw [Real.rpow_neg hl.le, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hl.le]
    norm_num
  have h3 : 0 < √l := Real.sqrt_pos.2 hl
  calc 1 / (√(l / 2) / (2 * K)) ^ 3 ≤ 1 / (2 / 3 * √l / (2 * K)) ^ 3 := by gcongr
    _ = 27 * K ^ 3 * (√l ^ 3)⁻¹ := by field_simp; norm_num
    _ ≤ 32 * K ^ 3 * l ^ (-(3 / 2) : ℝ) := by rw [h2]; gcongr; norm_num

/-- The sum of the three error terms is of the order `l ^ (-3 / 2)`. -/
private theorem error_le_mul_rpow {K₁ K C l n : ℝ} (hK₁ : 0 < K₁) (hC : 0 ≤ C) (hl : 1 ≤ l)
    (hln : l ≤ n) (hK : 2 + 8 * K₁ ^ 3 + 32 * C * K₁ ^ 3 ≤ K) :
    Real.exp (-n) + C / (√(l / 2) / (2 * K₁)) ^ 3 + K₁ * Real.exp (-(l / 2 / K₁)) ≤
      K * l ^ (-(3 / 2) : ℝ) := by
  have hl0 : 0 < l := one_pos.trans_le hl
  have e1 : Real.exp (-n) ≤ 2 * 1 ^ 2 * l ^ (-(3 / 2) : ℝ) :=
    (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_div_le_mul_rpow one_pos hl)
  have e2 := mul_le_mul_of_nonneg_left (one_div_pow_three_le_mul_rpow hK₁ hl0) hC
  have e3 := mul_le_mul_of_nonneg_left
    (exp_neg_div_le_mul_rpow (by positivity : 0 < 2 * K₁) hl) hK₁.le
  rw [mul_one_div] at e2
  rw [div_div]
  calc _ ≤ 2 * 1 ^ 2 * l ^ (-(3 / 2) : ℝ) + C * (32 * K₁ ^ 3 * l ^ (-(3 / 2) : ℝ)) +
        K₁ * (2 * (2 * K₁) ^ 2 * l ^ (-(3 / 2) : ℝ)) := by gcongr
    _ = (2 + 8 * K₁ ^ 3 + 32 * C * K₁ ^ 3) * l ^ (-(3 / 2) : ℝ) := by ring
    _ ≤ K * l ^ (-(3 / 2) : ℝ) := by gcongr

/-- The factor `12` is absorbed by half of the exponent. -/
private theorem twelve_mul_exp_neg_le {δ n : ℝ} (hδ : 0 < δ) (hn : 6 / δ ≤ n) :
    12 * Real.exp (-(δ * n)) ≤ Real.exp (-(δ / 2 * n)) := by
  have h1 : 6 ≤ δ * n := (div_le_iff₀' hδ).1 hn
  have h2 : (12 : ℝ) ≤ Real.exp (δ / 2 * n) := by
    have h3 : Real.exp 3 ≤ Real.exp (δ / 2 * n) := Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    have h5 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
    norm_num at h5
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(δ * n))).le
  rw [← Real.exp_add] at h3
  exact h3.trans_eq (congrArg Real.exp (by ring))

/-- The consequences of `K ≤ l ≤ n / K`. -/
private theorem scale_bounds {K l n : ℝ} (hK : 1 ≤ K) (hl : l ∈ Icc K (n / K)) :
    0 < l ∧ K * l ≤ n ∧ K ≤ n ∧ l ≤ n := by
  have hK0 : 0 < K := one_pos.trans_le hK
  have h1 : l * K ≤ n := (le_div_iff₀ hK0).1 hl.2
  have h2 : 1 ≤ l := hK.trans hl.1
  exact ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

/-- **The lower tail of the mass of a random half-space for bounded coordinates.** Let `τ`, `d`,
`B`, `R`, `θ`, `δ` be given. There is a constant `K` with the following property. Let `G` be a
probability measure and `a t` vectors of `ℝ^n` such that `|a t| ^ 2 > d` with probability at most
`exp (-δ n)`. Let `g i` be `1`-Lipschitz functions of oscillation at most `2 R / √n`, for example
truncations, such that `∑ i, (g i (a t i) - g i (a t' i)) ^ 2 ≤ θ` with probability at most
`exp (-δ n)` for `G × G`. Let the row `x` have independent coordinates in `[-B, B]` of mean `0` and
second moment at least `1 / 2`. Then `P (G {t | τ ≤ a t ⬝ᵥ x} ≤ exp (-l)) ≤ K exp (-l / K)` for
`K ≤ l ≤ n / K`. -/
theorem exists_forall_measureReal_halfspace_le_exp_of_abs_le {d B θ δ : ℝ} (τ R : ℝ) (hd : 0 < d)
    (hB : 0 < B) (hθ : 0 < θ) (hδ : 0 < δ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ {T : Type*} [MeasurableSpace T]
      {G : Measure T} [IsProbabilityMeasure G] {ι : Type*} [Fintype ι] {a : T → ι → ℝ}
      {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {g : ι → ℝ → ℝ}, Measurable a →
      G.real {t | d < a t ⬝ᵥ a t} ≤ Real.exp (-(δ * Fintype.card ι)) →
      (∀ i, LipschitzWith 1 (g i)) → (∀ i x y, |g i x - g i y| ≤ 2 * (R / √(Fintype.card ι))) →
      (G.prod G).real {q | ∑ i, (g i (a q.1 i) - g i (a q.2 i)) ^ 2 ≤ θ} ≤
        Real.exp (-(δ * Fintype.card ι)) →
      (∀ i, ∀ᵐ x ∂μ i, |x| ≤ B) → (∀ i, ∫ x, x ∂μ i = 0) → (∀ i, 1 / 2 ≤ ∫ x, x ^ 2 ∂μ i) →
      ∀ l ∈ Icc K (Fintype.card ι / K),
        (Measure.pi μ).real {x | G.real {t | τ ≤ a t ⬝ᵥ x} ≤ Real.exp (-l)} ≤
          K * Real.exp (-(l / K)) := by
  obtain ⟨K₁, hK₁1, hK₁⟩ := exists_forall_measureReal_halfspace_le_exp R hd hB hθ (half_pos hδ)
  have hK₁0 : 0 < K₁ := one_pos.trans_le hK₁1
  have q1 : 0 ≤ K₁ ^ 2 * max τ 1 ^ 2 := by positivity
  have q2 : 0 ≤ 6 / δ := by positivity
  refine ⟨K₁ + K₁ ^ 2 * max τ 1 ^ 2 + 6 / δ, by linarith, ?_⟩
  intro T _ G _ ι _ a μ _ g ha hH1 hg hgr hH2 hμB hμ1 hμ2 l hl
  set K : ℝ := K₁ + K₁ ^ 2 * max τ 1 ^ 2 + 6 / δ with hK
  obtain ⟨hl0, hln, hKn, -⟩ := scale_bounds (by linarith) hl
  obtain ⟨a', ha', had, hY, hG⟩ := exists_dotProduct_self_le (G := G) ha hd.le g θ
  have h12 := twelve_mul_exp_neg_le hδ (by linarith : 6 / δ ≤ Fintype.card ι)
  have hτ : max τ 1 ≤ √l / K₁ := by
    rw [le_div_iff₀ hK₁0]
    refine Real.le_sqrt_of_sq_le ?_
    linarith [hl.1, mul_pow (max τ 1) K₁ 2]
  have key := hK₁ (I := Finset.univ) ha' had hg hgr hμB hμ1 (fun i _ => hμ2 i)
    (((hG _).trans (by linarith [Real.exp_pos (-(δ * Fintype.card ι))])).trans h12) l
    ⟨by linarith [hl.1], (le_div_iff₀' hK₁0).2 ((mul_le_mul_of_nonneg_right (by linarith)
      hl0.le).trans hln)⟩
  refine (measureReal_mono fun x hx => ?_).trans (key.trans ?_)
  · exact (((measureReal_mono fun t ht => hτ.trans ht).trans (hY _ (by positivity) x)).trans
      (measureReal_mono fun t ht => (le_max_left τ 1).trans ht)).trans hx
  · have h1 : K₁ ≤ K := by linarith
    gcongr

/-- **The lower tail of the mass of a random half-space.** Let `τ`, `d`, `R`, `m`, `θ`, `δ`, `ρ` be
given. There is a constant `K` with the following property. Let `G` be a probability measure and
`a t` vectors of `ℝ^n` such that `|a t| ^ 2 > d` with probability at most `exp (-δ n)`. Let `g i` be
`1`-Lipschitz functions of oscillation at most `2 R / √n`, for example truncations, such that for
every set `I` of at least `(1 - ρ) n` coordinates
`∑ i ∈ I, (g i (a t i) - g i (a t' i)) ^ 2 ≤ θ` with probability at most `exp (-δ n)` for `G × G`.
Let the row `x` have independent coordinates of mean `0`, variance `1` and third absolute moment at
most `m`. Then `P (G {t | τ ≤ a t ⬝ᵥ x} ≤ exp (-l)) ≤ K l ^ (-3 / 2)` for `K ≤ l ≤ n / K`.

A single coordinate of `a t` may be large. Only the truncated coordinates are used to measure the
distance of two vectors. -/
theorem exists_forall_measureReal_halfspace_le_rpow {d θ δ ρ : ℝ} (τ R m : ℝ) (hd : 0 < d)
    (hθ : 0 < θ) (hδ : 0 < δ) (hρ : 0 < ρ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ {T : Type*} [MeasurableSpace T]
      {G : Measure T} [IsProbabilityMeasure G] {ι : Type*} [Fintype ι] {a : T → ι → ℝ}
      {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {g : ι → ℝ → ℝ}, Measurable a →
      G.real {t | d < a t ⬝ᵥ a t} ≤ Real.exp (-(δ * Fintype.card ι)) →
      (∀ i, LipschitzWith 1 (g i)) → (∀ i x y, |g i x - g i y| ≤ 2 * (R / √(Fintype.card ι))) →
      (∀ I : Finset ι, (1 - ρ) * Fintype.card ι ≤ I.card →
        (G.prod G).real {q | ∑ i ∈ I, (g i (a q.1 i) - g i (a q.2 i)) ^ 2 ≤ θ} ≤
          Real.exp (-(δ * Fintype.card ι))) →
      (∀ i, Integrable (fun x => |x| ^ 3) (μ i)) → (∀ i, ∫ x, x ∂μ i = 0) →
      (∀ i, ∫ x, x ^ 2 ∂μ i = 1) → (∀ i, ∫ x, |x| ^ 3 ∂μ i ≤ m) →
      ∀ l ∈ Icc K (Fintype.card ι / K),
        (Measure.pi μ).real {x | G.real {t | τ ≤ a t ⬝ᵥ x} ≤ Real.exp (-l)} ≤
          K * l ^ (-(3 / 2) : ℝ) := by
  -- the bound for the bounded coordinates
  set B : ℝ := 1 + 8 * |m| + |m| * Real.exp (2 / ρ) with hBdef
  have hB1 : 1 ≤ B := by
    have : 0 ≤ 8 * |m| + |m| * Real.exp (2 / ρ) := by positivity
    linarith
  have hB0 : 0 < B := one_pos.trans_le hB1
  have hBρ : |m| / B ^ 3 ≤ Real.exp (-(2 / ρ)) := by
    rw [div_le_iff₀ (pow_pos hB0 3), Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
    exact le_trans (by linarith [abs_nonneg m]) (le_self_pow₀ hB1 (by norm_num : 3 ≠ 0))
  obtain ⟨K₁, hK₁1, hK₁⟩ := exists_forall_measureReal_halfspace_le_exp R hd
    (by positivity : 0 < 2 * B) hθ (half_pos hδ)
  have hK₁0 : 0 < K₁ := one_pos.trans_le hK₁1
  set C : ℝ := 2 * ((9 + 2 * (|m| + 1)) * √d ^ 3) with hC
  obtain ⟨q1, q2, q3, q4⟩ : 0 ≤ 8 * K₁ ^ 2 * max τ 1 ^ 2 ∧ 0 ≤ 6 / δ ∧ 0 ≤ 8 * K₁ ^ 3 ∧
    0 ≤ 32 * C * K₁ ^ 3 := ⟨by positivity, by positivity, by positivity, by positivity⟩
  refine ⟨2 + 2 * K₁ + 8 * K₁ ^ 2 * max τ 1 ^ 2 + 6 / δ + 8 * K₁ ^ 3 + 32 * C * K₁ ^ 3,
    by linarith, ?_⟩
  intro T _ G _ ι _ a μ _ g ha hH1 hg hgr hH2 hμ hμ1 hμ2 hμ3 l hl
  set K : ℝ := 2 + 2 * K₁ + 8 * K₁ ^ 2 * max τ 1 ^ 2 + 6 / δ + 8 * K₁ ^ 3 + 32 * C * K₁ ^ 3 with hK
  obtain ⟨hl0, hln, hKn, hln'⟩ := scale_bounds (by linarith) hl
  obtain ⟨a', ha', had, hY, hG⟩ := exists_dotProduct_self_le (G := G) ha hd.le g θ
  have h12 := twelve_mul_exp_neg_le hδ (by linarith : 6 / δ ≤ Fintype.card ι)
  set b : ℝ := √(l / 2) / (2 * K₁) with hb
  have hb0 : 0 < b := by positivity
  have hτ : max τ 1 ≤ b := by
    rw [hb, le_div_iff₀ (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    linarith [hl.1, mul_pow (max τ 1) (2 * K₁) 2]
  have key := measureReal_halfspace_le_add_add (G := G) (B := B) (ρ := ρ) (θ := θ) (b := b)
    (τ := max τ 1) (τ' := √(l / 2) / K₁) (β := 3 * Real.exp (-(δ * Fintype.card ι)))
    (β' := Real.exp (-(δ / 2 * Fintype.card ι))) (q := Real.exp (-l))
    (p := K₁ * Real.exp (-(l / 2 / K₁))) ha' had (abs_nonneg m) hμ hμ1 hμ2
    (fun i => (hμ3 i).trans (le_abs_self m)) hB1 ?_ hρ hBρ hb0 (by positivity) (g := g)
    (fun I hI => (hG I).trans (by linarith [hH2 I hI])) (by linarith)
    (fun G' _ κ _ I h1 h2 h3 h4 => ?_) ?_
  · refine (measureReal_mono fun x hx => ?_).trans (key.trans ?_)
    · exact ((hY _ (by positivity) x).trans
        (measureReal_mono fun t ht => (le_max_left τ 1).trans ht)).trans hx
    · exact error_le_mul_rpow hK₁0 (by positivity) (by linarith [hl.1]) hln' (by linarith)
  · linarith [mul_nonneg (abs_nonneg m) (Real.exp_pos (2 / ρ)).le, abs_nonneg m]
  · refine (measureReal_mono fun y hy => le_trans (b := 2 * Real.exp (-l)) hy ?_).trans
      (hK₁ (G := G') (I := I) ha' had hg hgr h1 h2 h3 h4 (l / 2)
        ⟨by linarith [hl.1], (le_div_iff₀' hK₁0).2 (by nlinarith [hl.1])⟩)
    have e4 : (2 : ℝ) ≤ Real.exp (l / 2) := by
      linarith [Real.add_one_le_exp (l / 2), hl.1]
    calc 2 * Real.exp (-l) ≤ Real.exp (l / 2) * Real.exp (-l) := by gcongr
      _ = Real.exp (-(l / 2)) := by rw [← Real.exp_add]; ring_nf
  · calc b + max τ 1 ≤ b + b := by gcongr
      _ = √(l / 2) / K₁ := by rw [hb]; field_simp; norm_num

/-- For unit vectors with coordinates of order `1 / √n`, two vectors that are close in most of the
coordinates have a large inner product. -/
private theorem lt_dotProduct_of_sum_sq_le {x y : ι → ℝ} {c r ρ : ℝ} {I : Finset ι}
    (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxr : ∀ i, |x i| ≤ r / √(Fintype.card ι))
    (hyr : ∀ i, |y i| ≤ r / √(Fintype.card ι)) (hI : (1 - ρ) * Fintype.card ι ≤ I.card)
    (hρ : 0 ≤ ρ) (hρc : 4 * r ^ 2 * ρ < 1 - c) (h : ∑ i ∈ I, (x i - y i) ^ 2 ≤ 1 - c) :
    c < x ⬝ᵥ y := by
  classical
  have h1 : ∑ i, (x i - y i) ^ 2 = 2 - 2 * (x ⬝ᵥ y) := by
    have e : ∑ i, (x i - y i) ^ 2 = x ⬝ᵥ x + y ⬝ᵥ y - 2 * (x ⬝ᵥ y) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hx, hy]
    ring
  have h2 (i : ι) : (x i - y i) ^ 2 ≤ 4 * r ^ 2 / Fintype.card ι := by
    have h3 : |x i - y i| ≤ 2 * (r / √(Fintype.card ι)) := by
      linarith [abs_sub (x i) (y i), hxr i, hyr i]
    refine (sq_le_sq' (neg_le_of_abs_le h3) (le_of_abs_le h3)).trans_eq ?_
    rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have h4 : ((Iᶜ).card : ℝ) ≤ ρ * Fintype.card ι := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ I)]
    linarith
  have h5 : ∑ i ∈ Iᶜ, (x i - y i) ^ 2 ≤ 4 * r ^ 2 * ρ := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h2 i).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
    calc ρ * Fintype.card ι * (4 * r ^ 2 / Fintype.card ι)
        = 4 * r ^ 2 * ρ * (Fintype.card ι / Fintype.card ι) := by ring
      _ ≤ 4 * r ^ 2 * ρ := mul_le_of_le_one_right (by positivity) (div_self_le_one _)
  linarith [Finset.sum_add_sum_compl I fun i => (x i - y i) ^ 2]

/-- **The lower tail of the mass of a random half-space, for unit vectors with small coordinates.**
Let `c < 1`, `ε > 0` and `τ`, `R`, `m` be given. There is a constant `K` with the following
property. Let `G` be a probability measure and `a t` unit vectors of `ℝ^n` with coordinates at most
`R / √n`, such that `c < a t ⬝ᵥ a t'` with probability at most `exp (-ε n)` for `G × G`. Let the row
`x` have independent coordinates of mean `0`, variance `1` and third absolute moment at most `m`.
Then `P (G {t | τ ≤ a t ⬝ᵥ x} ≤ exp (-l)) ≤ K l ^ (-3 / 2)` for `K ≤ l ≤ n / K`. -/
theorem exists_forall_measureReal_halfspace_le {c ε : ℝ} (τ R m : ℝ) (hc1 : c < 1)
    (hε : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ ∀ {T : Type*} [MeasurableSpace T] {G : Measure T}
      [IsProbabilityMeasure G] {ι : Type*} [Fintype ι] {a : T → ι → ℝ} {μ : ι → Measure ℝ}
      [∀ i, IsProbabilityMeasure (μ i)], Measurable a → (∀ t, a t ⬝ᵥ a t = 1) →
      (∀ t i, |a t i| ≤ R / √(Fintype.card ι)) →
      (∀ i, Integrable (fun x => |x| ^ 3) (μ i)) → (∀ i, ∫ x, x ∂μ i = 0) →
      (∀ i, ∫ x, x ^ 2 ∂μ i = 1) → (∀ i, ∫ x, |x| ^ 3 ∂μ i ≤ m) →
      (G.prod G).real {q | c < a q.1 ⬝ᵥ a q.2} ≤ Real.exp (-(ε * Fintype.card ι)) →
      ∀ l ∈ Icc K (Fintype.card ι / K),
        (Measure.pi μ).real {x | G.real {t | τ ≤ a t ⬝ᵥ x} ≤ Real.exp (-l)} ≤
          K * l ^ (-(3 / 2) : ℝ) := by
  have hc : 0 < 1 - c := sub_pos.2 hc1
  set ρ : ℝ := (1 - c) / (4 * (R ^ 2 + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρc : 4 * R ^ 2 * ρ < 1 - c := by
    have e : 4 * (R ^ 2 + 1) * ρ = 1 - c := by rw [hρ]; field_simp
    linarith
  obtain ⟨K, hK1, hK⟩ :=
    exists_forall_measureReal_halfspace_le_rpow τ |R| m one_pos hc hε hρ0
  refine ⟨K, hK1, ?_⟩
  intro T _ G _ ι _ a μ _ ha ha1 haR hμ hμ1 hμ2 hμ3 hG
  set r : ℝ := R / √(Fintype.card ι) with hr
  have hr' : |R| / √(Fintype.card ι) = |r| := by
    rw [hr, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine hK (g := fun _ x => max (-|r|) (min |r| x)) ha ?_
    (fun _ => (LipschitzWith.id.const_min |r|).const_max (-|r|)) (fun _ x y => ?_)
    (fun I hI => ?_) hμ hμ1 hμ2 hμ3
  · simp [ha1, (Real.exp_pos _).le]
  · rw [hr', abs_sub_le_iff]
    have h (z : ℝ) : -|r| ≤ max (-|r|) (min |r| z) ∧ max (-|r|) (min |r| z) ≤ |r| :=
      ⟨le_max_left _ _, max_le (by linarith [abs_nonneg r]) (min_le_left _ _)⟩
    constructor <;> linarith [(h x).1, (h x).2, (h y).1, (h y).2]
  · refine (measureReal_mono fun q hq => ?_).trans hG
    have e (t : T) (i : ι) : max (-|r|) (min |r| (a t i)) = a t i := by
      have h := abs_le.1 ((haR t i).trans (le_abs_self r))
      rw [min_eq_right h.2, max_eq_right h.1]
    simp only [e] at hq
    exact lt_dotProduct_of_sum_sq_le (ha1 _) (ha1 _) (haR _) (haR _) hI hρ0.le hρc hq

end ProbabilityTheory
