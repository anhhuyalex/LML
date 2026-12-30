/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.CharFun
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.ProcessLaw
import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.AlmostSurePoints
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# The Poisson operators of the assignment problem (Talagrand, (7.9)-(7.10))

Let `ξ` be a Poisson process of rate one on `[0, ∞)` and let `Y_i` be i.i.d. marks of law `η`,
independent of `ξ`. The book defines

* `A(η)`, the law of `1 / ∑ Y_i exp(-β ξ_i / (1 + α))` (7.9), here `poissonRowOperator α β η`;
* `B(η)`, the law of `1 / (1 + ∑ Y_i exp(-β ξ_i))` (7.10), here `poissonColumnOperator β η`.

Both are images of the law `markedPoissonSumLaw γ η` of `∑ Y_i exp(-γ ξ_i)`, with
`γ = β / (1 + α)` and `γ = β`. The book allows every law `η` on `[0, ∞)`, so the sum may be
infinite. It is therefore computed in `[0, ∞]`, where `1 / ∞ = 0`.

## Main results

* `hasLaw_markedPoissonSumLaw`: the law of the sum over the points of a Poisson process.
* `map_tsum_eq_markedPoissonSumLaw`: the law of the sum is the same for every realization of the
  marked process, on every probability space and for every decomposition into blocks.
* `map_tsum_enumeration_eq_markedPoissonSumLaw`: the law of the book's sum over an enumeration
  `ξ_1, ξ_2, …` of the points, with i.i.d. marks `Y_1, Y_2, …`.
* `ae_ne_top_markedPoissonSumLaw`: the sum is finite almost surely if `η` has a first moment.
* `ae_pos_markedPoissonSumLaw`: the sum is positive almost surely if `η` charges `(0, ∞)`.
* `charFun_map_toReal_markedPoissonSumLaw`: the characteristic function of the sum.
* `poissonRowOperator_eq_map_inv`, `poissonColumnOperator_eq_map_inv_one_add`: a law with this
  characteristic function is mapped to `A(η)` by `x ↦ 1 / x` and to `B(η)` by `x ↦ 1 / (1 + x)`.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], (7.9), (7.10), Section A.10.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace SpinGlasses

/-- The law on `[0, ∞]` of `∑ Y_i exp(-γ ξ_i)`, where `ξ` is a Poisson process of rate one on
`[0, ∞)` and the marks `Y_i` are i.i.d. of law `η`, independent of `ξ`. The marked points
`(ξ_i, Y_i)` are the Poisson process with intensity `dx ⊗ η`, so the sum is the integral of
`y exp(-γ x)` for this process. -/
noncomputable def markedPoissonSumLaw (γ : ℝ) (η : Measure ℝ) : Measure ℝ≥0∞ :=
  (poissonProcessLaw ((volume.restrict (Set.Ici (0 : ℝ))).prod η)).map
    fun M => ∫⁻ p, ENNReal.ofReal (p.2 * Real.exp (-γ * p.1)) ∂M

/-- **The operator `A` of Talagrand (7.9):** the law of `1 / ∑ Y_i exp(-β ξ_i / (1 + α))`, with `ξ`
a Poisson process of rate one on `[0, ∞)` and independent i.i.d. marks `Y_i` of law `η`. If `η` is
a point mass at `0` the sum is zero; the book leaves this case undefined, and here it gives the
point mass at `0`. -/
noncomputable def poissonRowOperator (α β : ℝ) (η : Measure ℝ) : Measure ℝ :=
  (markedPoissonSumLaw (β / (1 + α)) η).map fun s => (s⁻¹).toReal

/-- **The operator `B` of Talagrand (7.10):** the law of `1 / (1 + ∑ Y_i exp(-β ξ_i))`, with `ξ`
a Poisson process of rate one on `[0, ∞)` and independent i.i.d. marks `Y_i` of law `η`. If the sum
is infinite, the value is `0`. -/
noncomputable def poissonColumnOperator (β : ℝ) (η : Measure ℝ) : Measure ℝ :=
  (markedPoissonSumLaw β η).map fun s => ((1 + s)⁻¹).toReal

/-! ### The marked process and its sum -/

/-- The weight `y exp(-γ x)` of a point `x` with mark `y` is measurable. -/
private lemma measurable_mark_mul_exp (γ : ℝ) :
    Measurable fun p : ℝ × ℝ => p.2 * Real.exp (-γ * p.1) := by fun_prop

/-- **The sum over the points of a marked Poisson process.** If `M` is a Poisson process with
intensity `dx ⊗ η` on `[0, ∞) × ℝ`, then `∫ y exp(-γ x) dM(x, y)`, the sum of `y exp(-γ x)` over the
points of `M`, has the law `markedPoissonSumLaw γ η`. -/
theorem hasLaw_markedPoissonSumLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (γ : ℝ)
    {η : Measure ℝ} {M : Ω → Measure (ℝ × ℝ)}
    (hM : HasLaw M (poissonProcessLaw ((volume.restrict (Set.Ici (0 : ℝ))).prod η)) P) :
    HasLaw (fun ω => ∫⁻ p, ENNReal.ofReal (p.2 * Real.exp (-γ * p.1)) ∂M ω)
      (markedPoissonSumLaw γ η) P :=
  HasLaw.comp ⟨(Measure.measurable_lintegral
    (measurable_mark_mul_exp γ).ennreal_ofReal).aemeasurable, rfl⟩ hM

/-- **The law of the Poisson sum does not depend on the realization.** Let `B n` be independent
Poisson blocks on any probability space, with any sample laws `ν n` and rates `r n` such that the
total intensity is `dx ⊗ η` on `[0, ∞) × ℝ`. The points are then those of a Poisson process of rate
one on `[0, ∞)` with independent marks of law `η`, and the law of the sum of `y exp(-γ x)` over the
marked points `(x, y)` is `markedPoissonSumLaw γ η`. -/
theorem map_tsum_eq_markedPoissonSumLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (γ : ℝ) (η : Measure ℝ) [SFinite η] (ν : ℕ → Measure (ℝ × ℝ))
    [∀ n, IsProbabilityMeasure (ν n)] (r : ℕ → ℝ≥0) {B : ℕ → Ω → ℕ × (ℕ → ℝ × ℝ)}
    (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    (hν : (Measure.sum fun n => (r n : ℝ≥0∞) • ν n) =
      (volume.restrict (Set.Ici (0 : ℝ))).prod η) :
    P.map (fun ω => ∑' n, ∑ l ∈ Finset.range (B n ω).1,
      ENNReal.ofReal (((B n ω).2 l).2 * Real.exp (-γ * ((B n ω).2 l).1))) =
      markedPoissonSumLaw γ η := by
  simp_rw [← lintegral_poissonCountingMeasure_eq_tsum_sum _ _
    (measurable_mark_mul_exp γ).ennreal_ofReal]
  exact (hasLaw_markedPoissonSumLaw γ (hasLaw_poissonCountingMeasure hB hlaw hν.symm)).map_eq

/-- **The book's form of the sum in (7.9)-(7.10).** Let `ξ_i`, `i ∈ ℕ`, be the points of a Poisson
process of rate one on `[0, ∞)`, in any order, for example in increasing order: the number of `i`
with `ξ_i ∈ A` is Poisson with mean the Lebesgue measure of `A ∩ [0, ∞)`, and these numbers are
independent for disjoint sets `A`. Let the marks `Y_i` be i.i.d. of law `η` and independent of the
points. Then `∑ Y_i exp(-γ ξ_i)` has the law `markedPoissonSumLaw γ η`. -/
theorem map_tsum_enumeration_eq_markedPoissonSumLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (γ : ℝ) (η : Measure ℝ) [IsProbabilityMeasure η] {ξ Y : ℕ → Ω → ℝ}
    (hξ : ∀ i, Measurable (ξ i))
    (hcount : ∀ A, MeasurableSet A →
      HasLaw (fun ω => (Measure.sum fun i => Measure.dirac (ξ i ω)) A)
        (if volume.restrict (Set.Ici (0 : ℝ)) A = ∞ then Measure.dirac ∞ else
          Po((volume.restrict (Set.Ici (0 : ℝ)) A).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)) P)
    (hdisj : ∀ (n : ℕ) (A : Fin n → Set ℝ), (∀ i, MeasurableSet (A i)) →
      Pairwise (Function.onFun Disjoint A) →
        iIndepFun (fun k ω => (Measure.sum fun i => Measure.dirac (ξ i ω)) (A k)) P)
    (hY : iIndepFun Y P) (hYlaw : ∀ i, HasLaw (Y i) η P)
    (hξY : IndepFun (fun ω i => ξ i ω) (fun ω i => Y i ω) P) :
    P.map (fun ω => ∑' i, ENNReal.ofReal (Y i ω * Real.exp (-γ * ξ i ω))) =
      markedPoissonSumLaw γ η := by
  have hm : Measurable fun ω i => ξ i ω := measurable_pi_iff.2 hξ
  have hpts := hasLaw_poissonProcessLaw_of_counts
    ((TauCeti.MeasureTheory.measurable_sum_dirac (α := ℝ) (ι := ℕ)).comp hm) hcount hdisj
  have h := hasLaw_markedPoissonSumLaw γ (hasLaw_sum_dirac_marks hm.aemeasurable hpts
    (hY.hasLaw_infinitePi hYlaw (aemeasurable_pi_iff.2 fun i => (hYlaw i).aemeasurable)) hξY)
  simp only [lintegral_sum_measure,
    lintegral_dirac' _ (measurable_mark_mul_exp γ).ennreal_ofReal] at h
  exact h.map_eq

instance (γ : ℝ) (η : Measure ℝ) [SFinite η] : IsProbabilityMeasure (markedPoissonSumLaw γ η) :=
  (hasLaw_markedPoissonSumLaw γ HasLaw.id).isProbabilityMeasure_iff.1 inferInstance

/-! ### The laws `A(η)` and `B(η)` are carried by `[0, ∞)` and `[0, 1]` -/

instance (α β : ℝ) (η : Measure ℝ) [SFinite η] :
    IsProbabilityMeasure (poissonRowOperator α β η) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

instance (β : ℝ) (η : Measure ℝ) [SFinite η] :
    IsProbabilityMeasure (poissonColumnOperator β η) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- The law `A(η)` is carried by `[0, ∞)`. -/
theorem poissonRowOperator_Ici (α β : ℝ) (η : Measure ℝ) [SFinite η] :
    poissonRowOperator α β η (Set.Ici 0) = 1 := by
  rw [← mem_ae_iff_prob_eq_one measurableSet_Ici]
  exact (ae_map_iff (by fun_prop) measurableSet_Ici).2 (ae_of_all _ fun s => ENNReal.toReal_nonneg)

/-- The law `B(η)` is carried by `[0, 1]`. -/
theorem poissonColumnOperator_Icc (β : ℝ) (η : Measure ℝ) [SFinite η] :
    poissonColumnOperator β η (Set.Icc 0 1) = 1 := by
  rw [← mem_ae_iff_prob_eq_one measurableSet_Icc]
  refine (ae_map_iff (by fun_prop) measurableSet_Icc).2 (ae_of_all _ fun s => ⟨by positivity, ?_⟩)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)

/-! ### Finiteness and positivity of the sum -/

/-- The weight `y exp(-γ x)` is integrable for the intensity if `η` has a first moment. -/
private lemma integrable_mark_mul_exp {γ : ℝ} (hγ : 0 < γ) {η : Measure ℝ}
    (hη : Integrable (fun y => y) η) :
    Integrable (fun p : ℝ × ℝ => p.2 * Real.exp (-γ * p.1))
      ((volume.restrict (Set.Ici (0 : ℝ))).prod η) := by
  have h : Integrable (fun x : ℝ => Real.exp (-γ * x)) (volume.restrict (Set.Ici (0 : ℝ))) := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    exact exp_neg_integrableOn_Ioi 0 hγ
  exact (h.mul_prod hη).congr (ae_of_all _ fun p => mul_comm _ _)

/-- **The Poisson sum is finite almost surely** if the law `η` of the marks has a first moment. -/
theorem ae_ne_top_markedPoissonSumLaw {γ : ℝ} (hγ : 0 < γ) {η : Measure ℝ} [SFinite η]
    (hη : Integrable (fun y => y) η) : ∀ᵐ s ∂markedPoissonSumLaw γ η, s ≠ ∞ := by
  have hlaw := hasLaw_markedPoissonSumLaw γ (η := η) HasLaw.id
  rw [← hlaw.map_eq]
  refine (ae_map_iff hlaw.aemeasurable (measurableSet_singleton ∞).compl).2 ?_
  have hf := (HasLaw.id (μ := poissonProcessLaw
    ((volume.restrict (Set.Ici (0 : ℝ))).prod η))).lintegral_lintegral_poissonProcessLaw
    (measurable_mark_mul_exp γ).ennreal_ofReal
  exact (ae_lt_top' hlaw.aemeasurable
    (hf ▸ (integrable_mark_mul_exp hγ hη).lintegral_lt_top.ne)).mono fun _ h => h.ne

/-- **The Poisson sum is positive almost surely** if `η` charges `(0, ∞)`: infinitely many points
of the process have a positive mark. For a law `η` on `[0, ∞)` the hypothesis says that `η` is not
the point mass at `0`. -/
theorem ae_pos_markedPoissonSumLaw (γ : ℝ) {η : Measure ℝ} [SFinite η]
    (hη : η (Set.Ioi 0) ≠ 0) : ∀ᵐ s ∂markedPoissonSumLaw γ η, 0 < s := by
  have hlaw := hasLaw_markedPoissonSumLaw γ (η := η) HasLaw.id
  rw [← hlaw.map_eq, ae_map_iff hlaw.aemeasurable measurableSet_Ioi]
  have hA : MeasurableSet (Set.univ ×ˢ Set.Ioi (0 : ℝ) : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have htop : ((volume.restrict (Set.Ici (0 : ℝ))).prod η) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) = ∞ := by
    rw [Measure.prod_prod]
    simp [hη]
  filter_upwards [HasLaw.id.ae_poissonProcessLaw_apply_eq_top hA htop] with M hM
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h := (lintegral_eq_zero_iff (measurable_mark_mul_exp γ).ennreal_ofReal).1 h0
  refine ENNReal.top_ne_zero (hM.symm.trans (measure_mono_null (fun p hp => ?_) h))
  simpa using mul_pos hp.2 (Real.exp_pos _)

/-! ### The characteristic function of the sum -/

/-- The change of variables `x = c x'` in the exponent of the characteristic function, followed by
Fubini's theorem. -/
private lemma integral_cexp_sub_one_prod_eq {β c : ℝ} (hβ : 0 < β) (hc : 0 < c) {η : Measure ℝ}
    [SFinite η] (hη : Integrable (fun y => y) η) (s : ℝ) :
    ∫ p : ℝ × ℝ, (Complex.exp (((s * (p.2 * Real.exp (-(β / c) * p.1)) : ℝ) : ℂ) * Complex.I) - 1)
        ∂((volume.restrict (Set.Ici (0 : ℝ))).prod η) =
      (c : ℂ) * ∫ y, (∫ x in Set.Ioi (0 : ℝ),
        (Complex.exp (((s * (y * Real.exp (-β * x)) : ℝ) : ℂ) * Complex.I) - 1)) ∂η := by
  have hi : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (((s * (p.2 * Real.exp (-(β / c) * p.1)) : ℝ) : ℂ) * Complex.I) - 1)
      ((volume.restrict (Set.Ici (0 : ℝ))).prod η) := by
    refine ((integrable_mark_mul_exp (div_pos hβ hc) hη).norm.const_mul ‖s‖).mono' (by fun_prop)
      (ae_of_all _ fun p => ?_)
    rw [← norm_mul, mul_comm (Complex.ofReal _)]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [integral_prod_symm _ hi, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have h := integral_comp_mul_left_Ioi (fun x : ℝ =>
    Complex.exp (((s * (y * Real.exp (-β * x)) : ℝ) : ℂ) * Complex.I) - 1) 0 (inv_pos.2 hc)
  simp only [mul_zero, inv_inv, Complex.real_smul] at h
  simp only [← restrict_Ioi_eq_restrict_Ici]
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [div_eq_mul_inv, neg_mul, mul_assoc]

/-- **Characteristic function of the Poisson sum.** Let `η` be a law on `[0, ∞)` with a first
moment, `β > 0` and `c > 0`. The sum `S = ∑ Y_i exp(-β ξ_i / c)` of (7.9)-(7.10) has
`E exp(i s S) = exp(c ∫ ∫₀^∞ (exp(i s y exp(-β x)) - 1) dx dη(y))`. The factor `c` comes from the
change of variables `ξ = c x`; it is `1 + α` for the operator `A` and `1` for `B`. -/
theorem charFun_map_toReal_markedPoissonSumLaw {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    {η : Measure ℝ} [IsProbabilityMeasure η] (h0 : ∀ᵐ y ∂η, 0 ≤ y)
    (hη : Integrable (fun y => y) η) (s : ℝ) :
    charFun ((markedPoissonSumLaw (β / c) η).map ENNReal.toReal) s =
      Complex.exp ((c : ℂ) * ∫ y, (∫ x in Set.Ioi (0 : ℝ),
        (Complex.exp (((s * (y * Real.exp (-β * x)) : ℝ) : ℂ) * Complex.I) - 1)) ∂η) := by
  obtain ⟨ν, r, P, _, _, hμ, hB, hl, hM⟩ :=
    exists_poissonBlocks_hasLaw ((volume.restrict (Set.Ici (0 : ℝ))).prod η)
  have hlaw := hasLaw_markedPoissonSumLaw (β / c) hM
  set f : ℝ × ℝ → ℝ := fun p => p.2 * Real.exp (-(β / c) * p.1) with hf
  have hfm : Measurable f := measurable_mark_mul_exp _
  have hi : Integrable f ((volume.restrict (Set.Ici (0 : ℝ))).prod η) :=
    integrable_mark_mul_exp (div_pos hβ hc) hη
  have hpos : ∀ᵐ p ∂(volume.restrict (Set.Ici (0 : ℝ))).prod η, 0 ≤ f p :=
    (Measure.quasiMeasurePreserving_snd.ae h0).mono fun p hp => by positivity
  have hmin : Integrable (fun p => min ‖s * f p‖ 1) ((volume.restrict (Set.Ici (0 : ℝ))).prod η) :=
    (hi.const_mul s).norm.mono' (by fun_prop) (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
      exact min_le_left _ _)
  have hcf := integral_cexp_integral_poissonCountingMeasure hB hl
    (hfm.const_mul s).aestronglyMeasurable (hμ ▸ hmin)
  rw [← hμ, integral_cexp_sub_one_prod_eq hβ hc hη] at hcf
  rw [← hlaw.map_eq, AEMeasurable.map_map_of_aemeasurable
    ENNReal.measurable_toReal.aemeasurable hlaw.aemeasurable, charFun_apply_real, ← hcf]
  refine (integral_map (ENNReal.measurable_toReal.comp_aemeasurable hlaw.aemeasurable)
    (by fun_prop)).trans ?_
  refine integral_congr_ae ((hM.ae_ae_poissonProcessLaw hpos).mono fun q hq => ?_)
  simp only [Function.comp_apply, integral_const_mul, Complex.ofReal_mul]
  rw [integral_eq_lintegral_of_nonneg_ae hq hfm.aestronglyMeasurable]

/-- **`A(η)` from its characteristic function.** Let `η` be a law on `[0, ∞)` with a first moment.
If the characteristic function of `Q` is that of the sum in (7.9), then `A(η)` is the image of `Q`
by `x ↦ 1 / x`. -/
theorem poissonRowOperator_eq_map_inv {α β : ℝ} (hα : 0 < 1 + α) (hβ : 0 < β) {η : Measure ℝ}
    [IsProbabilityMeasure η] (h0 : ∀ᵐ y ∂η, 0 ≤ y) (hη : Integrable (fun y => y) η)
    {Q : Measure ℝ} [IsFiniteMeasure Q]
    (hQ : ∀ s : ℝ, charFun Q s =
      Complex.exp (((1 + α : ℝ) : ℂ) * ∫ y, (∫ x in Set.Ioi (0 : ℝ),
        (Complex.exp (((s * (y * Real.exp (-β * x)) : ℝ) : ℂ) * Complex.I) - 1)) ∂η)) :
    poissonRowOperator α β η = Q.map fun x => x⁻¹ := by
  have h : (markedPoissonSumLaw (β / (1 + α)) η).map ENNReal.toReal = Q :=
    Measure.ext_of_charFun (funext fun s =>
      (charFun_map_toReal_markedPoissonSumLaw hβ hα h0 hη s).trans (hQ s).symm)
  rw [← h, Measure.map_map (by fun_prop) (by fun_prop), poissonRowOperator]
  simp only [ENNReal.toReal_inv, Function.comp_def]

/-- **`B(η)` from its characteristic function.** Let `η` be a law on `[0, ∞)` with a first moment.
If the characteristic function of `Q` is that of the sum in (7.10), then `B(η)` is the image of
`Q` by `x ↦ 1 / (1 + x)`. -/
theorem poissonColumnOperator_eq_map_inv_one_add {β : ℝ} (hβ : 0 < β) {η : Measure ℝ}
    [IsProbabilityMeasure η] (h0 : ∀ᵐ y ∂η, 0 ≤ y) (hη : Integrable (fun y => y) η)
    {Q : Measure ℝ} [IsFiniteMeasure Q]
    (hQ : ∀ s : ℝ, charFun Q s =
      Complex.exp (((1 : ℝ) : ℂ) * ∫ y, (∫ x in Set.Ioi (0 : ℝ),
        (Complex.exp (((s * (y * Real.exp (-β * x)) : ℝ) : ℂ) * Complex.I) - 1)) ∂η)) :
    poissonColumnOperator β η = Q.map fun x => (1 + x)⁻¹ := by
  have h : (markedPoissonSumLaw β η).map ENNReal.toReal = Q :=
    Measure.ext_of_charFun (funext fun s => by
      rw [hQ s, ← charFun_map_toReal_markedPoissonSumLaw hβ one_pos h0 hη s, div_one])
  rw [← h, Measure.map_map (by fun_prop) (by fun_prop), poissonColumnOperator]
  refine Measure.map_congr ((ae_ne_top_markedPoissonSumLaw hβ hη).mono fun s hs => ?_)
  simp [ENNReal.toReal_inv, ENNReal.toReal_add ENNReal.one_ne_top hs]

end SpinGlasses
