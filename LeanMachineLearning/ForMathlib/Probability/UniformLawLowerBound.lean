/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.FatShattering
public import LeanMachineLearning.ForMathlib.Probability.Moments.ExpectedSup
import LeanMachineLearning.ForMathlib.Probability.Moments.CombinatorialExpectedSup
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.SumFourthMoment
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Lower bounds for the uniform law of large numbers

Let `μₙ` be the empirical measure of `n` independent points with law `μ`. If a class `F` of
functions shatters a finite set `I`, and `μ` is carried by `I`, then `μₙ f - μ f` is a sum of the
values `f x`, `x ∈ I`, with the weights `μₙ {x} - μ {x}`. These weights have mean zero, so that
`𝔼 sup_{f ∈ F} (μₙ f - μ f)` is at least `γ / 2` times the sum of their mean absolute values, where
`γ` is the scale of the shattering. No symmetrization is needed. For the uniform law on `N` points
this gives the lower bounds `γ (1 - 1 / N) ^ n`, useful for `N` much larger than `n`, and
`γ √(N / (40 n))` for `2 ≤ N ≤ n`.

## Main results

* `ProbabilityTheory.two_mul_measureReal_mul_pow_le_integral_abs`,
  `ProbabilityTheory.div_sqrt_le_integral_abs_sum_indicator_sub`: lower bounds for the mean absolute
  deviation of the frequency of an event.
* `ProbabilityTheory.ofReal_sum_integral_abs_frequency_le_expectedSup`: the deviation over a class
  which shatters the space, for any law.
* `ProbabilityTheory.exists_isProbabilityMeasure_le_expectedSup`: the two lower bounds for a class
  of functions on any measurable space.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.9(c)-(f).
-/

public section

open Finset FunctionClass MeasureTheory Real
open scoped ENNReal

namespace ProbabilityTheory

variable {Z ι : Type*} [Fintype ι]

section Frequency

variable [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {A : Set Z}

private lemma integral_indicator_sub (hA : MeasurableSet A) (i : ι) :
    ∫ z : ι → Z, (A.indicator 1 (z i) - μ.real A) ∂Measure.pi (fun _ => μ) = 0 := by
  have h : Integrable (A.indicator (1 : Z → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  rw [integral_comp_eval (μ := fun _ : ι => μ) (i := i)
    (f := fun x => A.indicator (1 : Z → ℝ) x - μ.real A) (by fun_prop),
    integral_sub h (integrable_const _), integral_indicator_one hA]
  simp

/-- An indicator function differs from the probability of the set by at most `1`. -/
theorem abs_indicator_sub_le (A : Set Z) (x : Z) :
    |A.indicator (1 : Z → ℝ) x - μ.real A| ≤ 1 := by
  have h0 : 0 ≤ μ.real A := measureReal_nonneg
  have h1 : μ.real A ≤ 1 := measureReal_le_one
  by_cases hx : x ∈ A
  · rw [Set.indicator_of_mem hx, Pi.one_apply, abs_of_nonneg (sub_nonneg.2 h1)]
    exact sub_le_self _ h0
  · rwa [Set.indicator_of_notMem hx, zero_sub, abs_neg, abs_of_nonneg h0]

private lemma memLp_indicator_sub (hA : MeasurableSet A) (i : ι) (p : ℝ≥0∞) :
    MemLp (fun z : ι → Z => A.indicator (1 : Z → ℝ) (z i) - μ.real A) p
      (Measure.pi fun _ => μ) :=
  .of_bound (((measurable_one.indicator hA).sub_const _).comp
    (measurable_pi_apply i)).aestronglyMeasurable 1
      (.of_forall fun z => abs_indicator_sub_le A (z i))

omit [IsProbabilityMeasure μ] in
private lemma inv_mul_sum_indicator_sub [Nonempty ι] (A : Set Z) (z : ι → Z) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, A.indicator (1 : Z → ℝ) (z i) - μ.real A =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, (A.indicator 1 (z i) - μ.real A) := by
  have h : ∑ _i : ι, μ.real A = Fintype.card ι * μ.real A := by simp
  rw [sum_sub_distrib, mul_sub, h, inv_mul_cancel_left₀ (by simp)]

/-- The frequency of an event minus its probability is integrable with mean zero. -/
private lemma integrable_and_integral_frequency_sub [Nonempty ι] (hA : MeasurableSet A) :
    Integrable (fun z : ι → Z => (Fintype.card ι : ℝ)⁻¹ * ∑ i, A.indicator (1 : Z → ℝ) (z i) -
        μ.real A) (Measure.pi fun _ => μ) ∧
      ∫ z : ι → Z, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, A.indicator 1 (z i) - μ.real A)
        ∂Measure.pi (fun _ => μ) = 0 := by
  have hi (i : ι) := (memLp_indicator_sub (μ := μ) hA i 1).integrable le_rfl
  simp only [inv_mul_sum_indicator_sub]
  refine ⟨(integrable_finsetSum _ fun i _ => hi i).const_mul _, ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi i]
  simp [integral_indicator_sub hA]

/-- **The frequency of an event deviates from its probability**, first bound: the mean absolute
deviation is at least `2 μ(A) (1 - μ(A)) ^ n`, from the samples which miss `A`. -/
theorem two_mul_measureReal_mul_pow_le_integral_abs [Nonempty ι] (hA : MeasurableSet A) :
    2 * μ.real A * (1 - μ.real A) ^ Fintype.card ι ≤
      ∫ z : ι → Z, |(Fintype.card ι : ℝ)⁻¹ * ∑ i, A.indicator 1 (z i) - μ.real A|
        ∂Measure.pi fun _ => μ := by
  obtain ⟨hint, h0⟩ := integrable_and_integral_frequency_sub (ι := ι) (μ := μ) hA
  set E : Set (ι → Z) := Set.univ.pi fun _ => Aᶜ with hE
  have hEm : MeasurableSet E := .univ_pi fun _ => hA.compl
  have hEμ : (Measure.pi fun _ : ι => μ).real E = (1 - μ.real A) ^ Fintype.card ι := by
    simp only [measureReal_def, hE, Measure.pi_pi, prod_const, card_univ, ENNReal.toReal_pow]
    exact congrArg (· ^ _) (probReal_compl_eq_one_sub hA)
  calc 2 * μ.real A * (1 - μ.real A) ^ Fintype.card ι
      = ∫ z : ι → Z, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, A.indicator 1 (z i) - μ.real A +
          E.indicator (fun _ => 2 * μ.real A) z) ∂Measure.pi fun _ => μ := by
        rw [integral_add hint ((integrable_const _).indicator hEm), h0,
          integral_indicator_const _ hEm, hEμ]
        simp only [smul_eq_mul]
        ring
    _ ≤ _ := by
        refine integral_mono (hint.add ((integrable_const _).indicator hEm)) hint.abs fun z => ?_
        by_cases hz : z ∈ E
        · have h1 : ∑ i, A.indicator (1 : Z → ℝ) (z i) = 0 :=
            sum_eq_zero fun i _ => Set.indicator_of_notMem (hz i (Set.mem_univ i)) _
          simp only [h1, Set.indicator_of_mem hz, mul_zero, zero_sub, abs_neg]
          exact (by ring : -μ.real A + 2 * μ.real A = μ.real A).le.trans (le_abs_self _)
        · rw [Set.indicator_of_notMem hz, add_zero]
          exact le_abs_self _

/-- **The frequency of an event deviates from its probability**, second bound: with the variance
`v = n μ(A) (1 - μ(A))` of the number of sample points in `A`, the mean absolute deviation of this
number is at least `v / √(1 + 3 v)`. -/
theorem div_sqrt_le_integral_abs_sum_indicator_sub (hA : MeasurableSet A) {v : ℝ}
    (hv : v = Fintype.card ι * (μ.real A * (1 - μ.real A))) :
    v / √(1 + 3 * v) ≤
      ∫ z : ι → Z, |∑ i, (A.indicator 1 (z i) - μ.real A)| ∂Measure.pi fun _ => μ := by
  have hfm : Measurable fun x => A.indicator (1 : Z → ℝ) x - μ.real A :=
    (measurable_one.indicator hA).sub_const _
  have h2 (i : ι) : ∫ z : ι → Z, (A.indicator 1 (z i) - μ.real A) ^ 2 ∂Measure.pi (fun _ => μ) =
      μ.real A * (1 - μ.real A) := by
    rw [integral_comp_eval (μ := fun _ : ι => μ) (i := i)
      (f := fun x => (A.indicator (1 : Z → ℝ) x - μ.real A) ^ 2)
      (hfm.pow_const 2).aestronglyMeasurable]
    have h (x : Z) : (A.indicator (1 : Z → ℝ) x - μ.real A) ^ 2 =
        (1 - 2 * μ.real A) * A.indicator 1 x + μ.real A ^ 2 := by
      by_cases hx : x ∈ A
      · simp [hx]
        ring
      · simp [hx]
    simp only [h]
    have hi : Integrable (A.indicator (1 : Z → ℝ)) μ := (integrable_const (1 : ℝ)).indicator hA
    rw [integral_add (hi.const_mul _) (integrable_const _),
      integral_const_mul, integral_indicator_one hA]
    simp
    ring
  have hsum : ∑ i : ι, ∫ z : ι → Z, (A.indicator 1 (z i) - μ.real A) ^ 2
      ∂Measure.pi (fun _ => μ) = v := by
    simp [h2, hv]
  have h := (iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ x => A.indicator 1 x - μ.real A)
    fun _ => hfm.aemeasurable).div_sqrt_le_integral_abs_sum (s := univ)
      (fun i => memLp_indicator_sub hA i 4) (integral_indicator_sub hA) (κ := 1) (by
        rw [one_mul]
        refine sum_le_sum fun i _ => integral_mono_of_nonneg (.of_forall fun z => by positivity)
          (memLp_indicator_sub hA i 2).integrable_sq (.of_forall fun z => ?_)
        have h1 := (sq_le_one_iff_abs_le_one _).2 (abs_indicator_sub_le (μ := μ) A (z i))
        calc (A.indicator (1 : Z → ℝ) (z i) - μ.real A) ^ 4
            = (A.indicator 1 (z i) - μ.real A) ^ 2 * (A.indicator 1 (z i) - μ.real A) ^ 2 := by
              ring
          _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) h1)
  rwa [hsum] at h

end Frequency

section Finite

variable [Fintype Z] [MeasurableSpace Z] [DiscreteMeasurableSpace Z] {F : Set (Z → ℝ)} {γ : ℝ}

/-- **The uniform deviation on a shattered space**: if `F` shatters the finite space `Z` at scale
`γ`, then `𝔼 sup_{f ∈ F} (μₙ f - μ f)` is at least `γ / 2` times the sum over `x` of the mean
absolute deviations of the frequencies `μₙ {x}`. -/
theorem ofReal_sum_integral_abs_frequency_le_expectedSup [Nonempty ι] (hF : Shatters F γ univ)
    (μ : Measure Z) [IsProbabilityMeasure μ] :
    ENNReal.ofReal (γ / 2 * ∑ x, ∫ z : ι → Z,
        |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ({x} : Set Z).indicator 1 (z i) - μ.real {x}|
          ∂Measure.pi fun _ => μ) ≤
      expectedSup (fun (f : Z → ℝ) (z : ι → Z) =>
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (z i) - ∫ x, f x ∂μ) (Measure.pi fun _ => μ) F := by
  classical
  have hm (x : Z) := integrable_and_integral_frequency_sub (ι := ι) (μ := μ)
    (measurableSet_singleton x)
  have h := hF.ofReal_sum_integral_abs_le_expectedSup (μ := Measure.pi fun _ : ι => μ)
    (ξ := fun x z => (Fintype.card ι : ℝ)⁻¹ * ∑ i, ({(x : Z)} : Set Z).indicator 1 (z i) -
      μ.real {(x : Z)}) (fun x => (hm x).1) fun x => (hm x).2
  rw [Finset.sum_coe_sort univ fun x : Z => ∫ z : ι → Z, |(Fintype.card ι : ℝ)⁻¹ *
    ∑ i, ({x} : Set Z).indicator 1 (z i) - μ.real {x}| ∂Measure.pi fun _ => μ] at h
  refine h.trans_eq (congrArg (expectedSup · _ F) ?_)
  funext f z
  rw [Finset.sum_coe_sort univ fun x : Z => ((Fintype.card ι : ℝ)⁻¹ *
    ∑ i, ({x} : Set Z).indicator 1 (z i) - μ.real {x}) * f x, integral_fintype .of_finite]
  simp only [sub_mul, sum_sub_distrib, smul_eq_mul, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  simp [Set.indicator_apply]

/-- The uniform deviation for the uniform law on a shattered space of `N` points is at least
`γ (1 - 1 / N) ^ n`. -/
theorem ofReal_mul_pow_le_expectedSup_uniformOn [Nonempty Z] [Nonempty ι] (hγ : 0 ≤ γ)
    (hF : Shatters F γ univ) :
    ENNReal.ofReal (γ * (1 - (Fintype.card Z : ℝ)⁻¹) ^ Fintype.card ι) ≤
      expectedSup (fun (f : Z → ℝ) (z : ι → Z) =>
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (z i) - ∫ x, f x ∂uniformOn Set.univ)
          (Measure.pi fun _ => uniformOn Set.univ) F := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set Z)) := inferInstance
  refine (ENNReal.ofReal_le_ofReal ?_).trans (ofReal_sum_integral_abs_frequency_le_expectedSup hF _)
  have h (x : Z) := two_mul_measureReal_mul_pow_le_integral_abs (ι := ι)
    (μ := uniformOn (Set.univ : Set Z)) (measurableSet_singleton x)
  have h1 (x : Z) : (uniformOn (Set.univ : Set Z)).real {x} = (Fintype.card Z : ℝ)⁻¹ := by
    simp
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x)
    (by positivity))
  simp only [h1, sum_const, card_univ, nsmul_eq_mul]
  have hN : (Fintype.card Z : ℝ) ≠ 0 := by simp
  field_simp

/-- The uniform deviation for the uniform law on a shattered space of `N` points is at least of
order `√(N / n)` if `2 ≤ N ≤ n`. -/
theorem ofReal_mul_sqrt_le_expectedSup_uniformOn [Nontrivial Z] (hγ : 0 ≤ γ)
    (hF : Shatters F γ univ) (hn : Fintype.card Z ≤ Fintype.card ι) :
    ENNReal.ofReal (γ * √(Fintype.card Z / (40 * Fintype.card ι))) ≤
      expectedSup (fun (f : Z → ℝ) (z : ι → Z) =>
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (z i) - ∫ x, f x ∂uniformOn Set.univ)
          (Measure.pi fun _ => uniformOn Set.univ) F := by
  have hN2 : (2 : ℝ) ≤ Fintype.card Z := by exact_mod_cast Fintype.one_lt_card (α := Z)
  have hnN : (Fintype.card Z : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have : Nonempty ι := Fintype.card_pos_iff.1 (Fintype.card_pos.trans_le hn)
  refine (ENNReal.ofReal_le_ofReal ?_).trans (ofReal_sum_integral_abs_frequency_le_expectedSup hF _)
  have h1 (x : Z) : (uniformOn (Set.univ : Set Z)).real {x} = (Fintype.card Z : ℝ)⁻¹ := by
    simp
  set N : ℝ := (Fintype.card Z : ℝ) with hN
  set n : ℝ := (Fintype.card ι : ℝ) with hn'
  have hN0 : 0 < N := by linarith only [hN2]
  have hn0 : 0 < n := by linarith only [hN0, hnN]
  -- the variance of the number of sample points at `x` is at least `n / (2 N) ≥ 1 / 2`
  have hv : n / (2 * N) ≤ n * (N⁻¹ * (1 - N⁻¹)) := by
    have : N⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hN2
    calc n / (2 * N) = n * (N⁻¹ * (1 - 2⁻¹)) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have hv1 : 1 / 2 ≤ n * (N⁻¹ * (1 - N⁻¹)) := by
    refine le_trans ?_ hv
    rw [div_le_div_iff₀ two_pos (by positivity)]
    linarith only [hnN]
  have h (x : Z) : √(n / (10 * N)) / n ≤ ∫ z : ι → Z, |n⁻¹ * ∑ i, ({x} : Set Z).indicator 1 (z i) -
      (uniformOn (Set.univ : Set Z)).real {x}| ∂Measure.pi fun _ => uniformOn Set.univ := by
    have h2 := div_sqrt_le_integral_abs_sum_indicator_sub (ι := ι)
      (μ := uniformOn (Set.univ : Set Z)) (measurableSet_singleton x) (by rw [h1])
    simp only [inv_mul_sum_indicator_sub, abs_mul, abs_inv, integral_const_mul, hn']
    rw [abs_of_pos (by simpa [hn'] using hn0), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ h2) (by positivity)
    set v := n * (N⁻¹ * (1 - N⁻¹))
    have hv0 : 0 < v := by linarith only [hv1]
    rw [le_div_iff₀ (by positivity), ← sqrt_mul (by positivity)]
    refine sqrt_le_iff.2 ⟨hv0.le, ?_⟩
    have h3 : n / (10 * N) = n / (2 * N) / 5 := by field_simp; norm_num
    rw [h3]
    calc n / (2 * N) / 5 * (1 + 3 * v) ≤ v / 5 * (5 * v) := by
          gcongr
          linarith only [hv1]
      _ = v ^ 2 := by ring
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x)
    (by positivity))
  have h3 : √(n / (10 * N)) = 2 * n / N * √(N / (40 * n)) := by
    rw [show n / (10 * N) = (2 * n / N) ^ 2 * (N / (40 * n)) by field_simp; norm_num,
      sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← hN, h3]
  field_simp

end Finite

/-- **Distribution-free lower bounds for the uniform law of large numbers**: if a class `F` of
measurable functions shatters a set of `N` points at scale `γ`, then for the uniform law `μ` on this
set and samples of any size `n ≥ 1` the uniform deviation `𝔼 sup_{f ∈ F} (μₙ f - μ f)` is at least
`γ (1 - 1 / N) ^ n`, and at least `γ √(N / (40 n))` if `2 ≤ N ≤ n`. -/
theorem exists_isProbabilityMeasure_le_expectedSup [MeasurableSpace Z] {F : Set (Z → ℝ)} {γ : ℝ}
    (hFm : ∀ f ∈ F, Measurable f) (hγ : 0 ≤ γ) {I : Finset Z} (hI : I.Nonempty)
    (hF : Shatters F γ I) :
    ∃ μ : Measure Z, IsProbabilityMeasure μ ∧ ∀ n : ℕ, 0 < n →
      ENNReal.ofReal (γ * (1 - (#I : ℝ)⁻¹) ^ n) ≤
          expectedSup (fun (f : Z → ℝ) (z : Fin n → Z) =>
            (n : ℝ)⁻¹ * ∑ i, f (z i) - ∫ x, f x ∂μ) (Measure.pi fun _ => μ) F ∧
        (2 ≤ #I → #I ≤ n → ENNReal.ofReal (γ * √(#I / (40 * n))) ≤
          expectedSup (fun (f : Z → ℝ) (z : Fin n → Z) =>
            (n : ℝ)⁻¹ * ∑ i, f (z i) - ∫ x, f x ∂μ) (Measure.pi fun _ => μ) F) := by
  let e : Fin #I ↪ Z := I.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hne : Nonempty (Fin #I) := Fin.pos_iff_nonempty.1 hI.card_pos
  have he : Measurable e := measurable_of_finite _
  have hIe : univ.map e = I := by
    rw [← map_map, map_univ_equiv, univ_eq_attach, attach_map_val]
  set ν : Measure (Fin #I) := uniformOn Set.univ
  refine ⟨ν.map e, inferInstance, fun n hn => ?_⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have hFe : Shatters ((· ∘ e) '' F) γ univ := Shatters.image_comp e (hIe.symm ▸ hF)
  -- the deviation over `F` is the deviation over the restrictions to the shattered set
  have key : expectedSup (fun (f : Z → ℝ) (z : Fin n → Z) =>
        (n : ℝ)⁻¹ * ∑ i, f (z i) - ∫ x, f x ∂ν.map e) (Measure.pi fun _ => ν.map e) F =
      expectedSup (fun (f : Fin #I → ℝ) (z : Fin n → Fin #I) =>
        (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, f (z i) - ∫ x, f x ∂ν) (Measure.pi fun _ => ν)
          ((· ∘ e) '' F) := by
    rw [expectedSup_image, ← expectedSup_comp_measurePreserving
      (measurePreserving_pi (fun _ : Fin n => ν) (fun _ => ν.map e)
        fun _ => he.measurePreserving ν) fun f hf => ?_]
    · refine expectedSup_congr fun f hf => .of_forall fun z => ?_
      have := hFm f hf
      simp [integral_map he.aemeasurable this.aestronglyMeasurable]
    · have := hFm f hf
      exact Measurable.aestronglyMeasurable (by fun_prop)
  rw [key]
  refine ⟨?_, fun h2 h3 => ?_⟩
  · simpa using ofReal_mul_pow_le_expectedSup_uniformOn (ι := Fin n) hγ hFe
  · have : Nontrivial (Fin #I) := Fin.nontrivial_iff_two_le.2 h2
    simpa using ofReal_mul_sqrt_le_expectedSup_uniformOn (ι := Fin n) hγ hFe (by simpa using h3)

end ProbabilityTheory
