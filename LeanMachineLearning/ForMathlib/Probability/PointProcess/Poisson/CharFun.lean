/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.PointProcess.Poisson.IntensityUniqueness
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.Independence.Integration

/-!
# The characteristic function of a Poisson sum

Let `M` be the counting measure of a Poisson process with intensity `Λ = ∑ₙ rₙ νₙ`, built from
independent blocks: block `n` consists of a Poisson number `Nₙ ~ Po(rₙ)` of i.i.d. points of law
`νₙ`. This file computes the characteristic function of the sum `∑ f(x) = ∫ f dM` over the points.
One block is `ProbabilityTheory.integral_prod_range_poisson_infinitePi`; the blocks are independent.

## Main results

* `ProbabilityTheory.ae_integrable_poissonCountingMeasure`: if `min(‖f‖, 1)` is `Λ`-integrable, then
  almost surely the sum of `f` over the points converges absolutely.
* `ProbabilityTheory.integral_cexp_dual_integral_poissonCountingMeasure`: the characteristic
  function `E exp(i L(∑ f(x))) = exp(∫ (exp(i L(f)) - 1) dΛ)` for `f` with values in a real Banach
  space and a continuous linear form `L`, under the same hypothesis.
* `ProbabilityTheory.integral_cexp_integral_poissonCountingMeasure`: the case of a real function.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section A.10.
* [J. F. C. Kingman, *Poisson Processes*, 1993], Section 3.2 (Campbell's theorem).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω}
  {ν : ℕ → Measure S} [∀ n, IsProbabilityMeasure (ν n)] {r : ℕ → ℝ≥0}
  {B : ℕ → Ω → ℕ × (ℕ → S)}

omit [∀ n, IsProbabilityMeasure (ν n)] in
/-- The counting measure of blocks with the prescribed laws is an almost everywhere measurable
random measure. -/
theorem aemeasurable_poissonCountingMeasure_of_hasLaw
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P) :
    AEMeasurable (fun ω => poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l))
      P :=
  measurable_poissonCountingMeasure.comp_aemeasurable
    (f := fun ω n => B n ω) (aemeasurable_pi_iff.2 fun n => (hlaw n).aemeasurable)

/-- Almost surely, a property that holds `Λ`-almost everywhere, where `Λ = ∑ₙ rₙ νₙ` is the
intensity, holds almost everywhere for the counting measure of the Poisson process. -/
theorem ae_ae_poissonCountingMeasure
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {p : S → Prop} (hp : ∀ᵐ s ∂Measure.sum fun n => (r n : ℝ≥0∞) • ν n, p s) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l), p s := by
  obtain ⟨t, hpt, ht, ht0⟩ := exists_measurable_superset_of_null hp
  have h := lintegral_poissonCountingMeasure ν r hlaw (measurable_one.indicator ht)
  simp only [lintegral_indicator_one ht, ht0] at h
  have hm : AEMeasurable (fun ω => poissonCountingMeasure (fun n => (B n ω).1)
      (fun n l => (B n ω).2 l) t) P :=
    (Measure.measurable_coe ht).comp_aemeasurable
      (aemeasurable_poissonCountingMeasure_of_hasLaw hlaw)
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h] with ω hω
  exact measure_mono_null hpt hω

/-- A measurable set of infinite intensity contains infinitely many points of the Poisson process,
counted with multiplicity, almost surely. -/
theorem ae_poissonCountingMeasure_apply_eq_top (hBm : ∀ n, Measurable (B n)) (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {A : Set S} (hA : MeasurableSet A) (htop : (Measure.sum fun n => (r n : ℝ≥0∞) • ν n) A = ∞) :
    ∀ᵐ ω ∂P, poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l) A = ∞ := by
  have := hB.isProbabilityMeasure
  have h := (iIndepFun_hasLaw_poissonCountingMeasure_apply ν r hBm hB hlaw rfl (fun _ => rfl)
    (κ := Unit) (fun _ => hA) (Subsingleton.pairwise)).1 ()
  simp only [htop, ↓reduceIte] at h
  exact h.ae_eq_of_dirac

/-- The integral of `f` against the counting measure is the sum over the blocks of the values of `f`
at their points. -/
theorem hasSum_integral_poissonCountingMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {N : ℕ → ℕ} {X : ℕ → ℕ → S} {f : S → E} (hf : StronglyMeasurable f)
    (hi : Integrable f (poissonCountingMeasure N X)) :
    HasSum (fun n => ∑ l ∈ Finset.range (N n), f (X n l))
      (∫ s, f s ∂poissonCountingMeasure N X) := by
  have h := hasSum_integral_measure hi
  refine h.congr_fun fun n => ?_
  rw [integral_finsetSum_measure fun l _ => integrable_dirac' hf (by finiteness)]
  exact Finset.sum_congr rfl fun l _ => (integral_dirac' _ _ hf).symm

/-- Deterministic step of the next theorem: if `min(‖f‖, 1)` has a finite integral for the counting
measure, then `f` is integrable. Indeed `‖f‖ < 1` at all but finitely many points. -/
theorem integrable_poissonCountingMeasure_of_lintegral_min {E : Type*} [NormedAddCommGroup E]
    {N : ℕ → ℕ} {X : ℕ → ℕ → S} {f : S → E} (hf : StronglyMeasurable f)
    (h : ∫⁻ s, ENNReal.ofReal (min ‖f s‖ 1) ∂poissonCountingMeasure N X ≠ ∞) :
    Integrable f (poissonCountingMeasure N X) := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [lintegral_poissonCountingMeasure_eq_tsum N X
    (hf.norm.measurable.min measurable_const).ennreal_ofReal] at h
  rw [hasFiniteIntegral_iff_norm,
    lintegral_poissonCountingMeasure_eq_tsum N X hf.norm.measurable.ennreal_ofReal]
  have hmin := ENNReal.summable_toReal h
  simp only [ENNReal.toReal_ofReal (le_min (norm_nonneg _) zero_le_one)] at hmin
  have hlt := hmin.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)
  have hs : Summable fun q : {q : ℕ × ℕ // q.2 < N q.1} => ‖f (X q.1.1 q.1.2)‖ :=
    hmin.congr_cofinite (hlt.mono fun q hq => min_eq_left ((min_lt_iff.1 hq).resolve_right
      (lt_irrefl _)).le)
  exact hs.tsum_ofReal_lt_top

/-- **Absolute convergence of a Poisson sum.** If `min(‖f‖, 1)` is integrable for the intensity
`Λ = ∑ₙ rₙ νₙ` (in particular if `f` is), then almost surely the sum of `f` over the points of the
Poisson process converges absolutely, that is, `f` is integrable for the counting measure. The
blocks need not be independent. -/
theorem ae_integrable_poissonCountingMeasure {E : Type*} [NormedAddCommGroup E]
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {f : S → E} (hf : AEStronglyMeasurable f (Measure.sum fun n => (r n : ℝ≥0∞) • ν n))
    (hi : Integrable (fun s => min ‖f s‖ 1) (Measure.sum fun n => (r n : ℝ≥0∞) • ν n)) :
    ∀ᵐ ω ∂P, Integrable f
      (poissonCountingMeasure (fun n => (B n ω).1) (fun n l => (B n ω).2 l)) := by
  set g := hf.mk f
  have hg : StronglyMeasurable g := hf.stronglyMeasurable_mk
  have hgm : Measurable fun s => ENNReal.ofReal (min ‖g s‖ 1) :=
    (hg.norm.measurable.min measurable_const).ennreal_ofReal
  have hig : ∫⁻ s, ENNReal.ofReal (min ‖g s‖ 1) ∂(Measure.sum fun n => (r n : ℝ≥0∞) • ν n) ≠ ∞ := by
    rw [← lintegral_congr_ae (f := fun s => ENNReal.ofReal (min ‖f s‖ 1))
      (hf.ae_eq_mk.mono fun s hs => by simp only [hs, g])]
    exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s =>
      le_min (norm_nonneg _) zero_le_one)).1 hi.2).ne
  rw [← lintegral_poissonCountingMeasure ν r hlaw hgm] at hig
  have hm := (Measure.measurable_lintegral hgm).comp_aemeasurable
    (aemeasurable_poissonCountingMeasure_of_hasLaw hlaw)
  filter_upwards [ae_lt_top' hm hig, ae_ae_poissonCountingMeasure hlaw hf.ae_eq_mk] with ω h1 h2
  exact (integrable_poissonCountingMeasure_of_lintegral_min hg h1.ne).congr
    (h2.mono fun _ h => h.symm)

/-- `|e^{ix} - 1| ≤ 2 min(|x|, 1)`. -/
private lemma norm_cexp_mul_I_sub_one_le (x : ℝ) :
    ‖Complex.exp (x * Complex.I) - 1‖ ≤ 2 * min ‖x‖ 1 := by
  rcases le_total ‖x‖ 1 with h | h
  · rw [min_eq_left h, mul_comm (x : ℂ)]
    linarith [Real.norm_exp_I_mul_ofReal_sub_one_le (x := x), norm_nonneg x]
  · rw [min_eq_right h]
    calc ‖Complex.exp (x * Complex.I) - 1‖ ≤ ‖Complex.exp (x * Complex.I)‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 2 * 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num

/-- The characteristic function of the sum of `f` over one block of points, written as the
exponential of an integral for the intensity `r ν` of the block. -/
private lemma integral_cexp_sum_block {Q : Measure S} [IsProbabilityMeasure Q] {a : ℝ≥0}
    {C : Ω → ℕ × (ℕ → S)} (hC : HasLaw C (Po(a).prod (Measure.infinitePi fun _ : ℕ => Q)) P)
    {f : S → ℝ} (hf : Measurable f) :
    ∫ ω, Complex.exp (((∑ l ∈ Finset.range (C ω).1, f ((C ω).2 l) : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.exp (∫ s, (Complex.exp (f s * Complex.I) - 1) ∂((a : ℝ≥0∞) • Q)) := by
  have hg : Measurable fun s => Complex.exp (f s * Complex.I) := by fun_prop
  have hi : Integrable (fun s => Complex.exp (f s * Complex.I)) Q :=
    (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
      (ae_of_all _ fun s => (Complex.norm_exp_ofReal_mul_I _).le)
  have hprod : ∀ q : ℕ × (ℕ → S),
      Complex.exp (((∑ l ∈ Finset.range q.1, f (q.2 l) : ℝ) : ℂ) * Complex.I) =
        ∏ l ∈ Finset.range q.1, Complex.exp (f (q.2 l) * Complex.I) := fun q => by
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [hprod]
  have hcomp := hC.integral_comp
    (f := fun q => ∏ l ∈ Finset.range q.1, Complex.exp (f (q.2 l) * Complex.I))
    (measurable_prod_range_block hg).aestronglyMeasurable
  simp only [Function.comp_def] at hcomp
  rw [hcomp, integral_prod_range_poisson_infinitePi Q a hg hi, integral_smul_measure,
    integral_sub hi (integrable_const _)]
  simp [Complex.real_smul]

/-- The characteristic function of the sum of a measurable real function over the points of the
Poisson process; `integral_cexp_integral_poissonCountingMeasure` removes the measurability. -/
private lemma integral_cexp_integral_of_measurable (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {f : S → ℝ} (hf : Measurable f)
    (hi : Integrable (fun s => min ‖f s‖ 1) (Measure.sum fun n => (r n : ℝ≥0∞) • ν n)) :
    ∫ ω, Complex.exp (((∫ s, f s ∂poissonCountingMeasure (fun n => (B n ω).1)
        (fun n l => (B n ω).2 l) : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.exp (∫ s, (Complex.exp (f s * Complex.I) - 1)
        ∂(Measure.sum fun n => (r n : ℝ≥0∞) • ν n)) := by
  have := hB.isProbabilityMeasure
  let T : ℕ × (ℕ → S) → ℝ := fun q => ∑ l ∈ Finset.range q.1, f (q.2 l)
  have hT : Measurable T := measurable_sum_range_block hf
  have hTB : ∀ n, AEMeasurable (fun ω => T (B n ω)) P := fun n =>
    hT.comp_aemeasurable (hlaw n).aemeasurable
  have hexp : Integrable (fun s => Complex.exp (f s * Complex.I) - 1)
      (Measure.sum fun n => (r n : ℝ≥0∞) • ν n) :=
    (hi.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun s => norm_cexp_mul_I_sub_one_le _)
  -- the partial sums over the first `K` blocks
  have hpart : ∀ K : ℕ, ∫ ω, Complex.exp (((∑ n ∈ Finset.range K, T (B n ω) : ℝ) : ℂ) *
      Complex.I) ∂P = Complex.exp (∑ n ∈ Finset.range K,
        ∫ s, (Complex.exp (f s * Complex.I) - 1) ∂((r n : ℝ≥0∞) • ν n)) := fun K => by
    have hind := (hB.comp (fun _ q => Complex.exp (T q * Complex.I))
      fun _ => by fun_prop).precomp (Fin.val_injective (n := K))
    have h := hind.integral_fun_prod_eq_prod_integral fun n =>
      (by have := hTB n; fun_prop : AEMeasurable (fun ω => Complex.exp (T (B n ω) * Complex.I)) P
        ).aestronglyMeasurable
    simp only [Function.comp_apply, T, integral_cexp_sum_block (hlaw _) hf] at h
    rw [Finset.sum_range, Complex.exp_sum, ← h]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [T]
    rw [← Complex.exp_sum, Finset.sum_range, Complex.ofReal_sum, Finset.sum_mul]
  have hL := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => (1 : ℝ))
    (F := fun K ω => Complex.exp (((∑ n ∈ Finset.range K, T (B n ω) : ℝ) : ℂ) * Complex.I))
    (fun K => (by fun_prop : AEMeasurable (fun ω => Complex.exp
      (((∑ n ∈ Finset.range K, T (B n ω) : ℝ) : ℂ) * Complex.I)) P).aestronglyMeasurable)
    (integrable_const _) (fun K => ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
    ((ae_integrable_poissonCountingMeasure hlaw hf.aestronglyMeasurable hi).mono fun ω hω =>
      ((by fun_prop : Continuous fun x : ℝ => Complex.exp (x * Complex.I)).tendsto _).comp
        (hasSum_integral_poissonCountingMeasure hf.stronglyMeasurable hω).tendsto_sum_nat)
  refine tendsto_nhds_unique hL ?_
  simp_rw [hpart]
  exact (Complex.continuous_exp.tendsto _).comp (hasSum_integral_measure hexp).tendsto_sum_nat

/-- **Characteristic function of a Poisson sum (Campbell's theorem).** Let `M` be the counting
measure of a Poisson process with intensity `Λ = ∑ₙ rₙ νₙ`, and let `f` be a real function such
that `min(|f|, 1)` is `Λ`-integrable. This holds in particular if `f` is `Λ`-integrable. Then
`E exp(i ∑ f(x)) = exp(∫ (exp(i f) - 1) dΛ)`, where the sum `∑ f(x) = ∫ f dM` is over the points
of the process; it converges absolutely almost surely (`ae_integrable_poissonCountingMeasure`). -/
theorem integral_cexp_integral_poissonCountingMeasure (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {f : S → ℝ} (hf : AEStronglyMeasurable f (Measure.sum fun n => (r n : ℝ≥0∞) • ν n))
    (hi : Integrable (fun s => min ‖f s‖ 1) (Measure.sum fun n => (r n : ℝ≥0∞) • ν n)) :
    ∫ ω, Complex.exp (((∫ s, f s ∂poissonCountingMeasure (fun n => (B n ω).1)
        (fun n l => (B n ω).2 l) : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.exp (∫ s, (Complex.exp (f s * Complex.I) - 1)
        ∂(Measure.sum fun n => (r n : ℝ≥0∞) • ν n)) := by
  have hae := hf.ae_eq_mk
  have h := integral_cexp_integral_of_measurable hB hlaw hf.stronglyMeasurable_mk.measurable
    (hi.congr (hae.mono fun s hs => by simp only [hs]))
  calc _ = _ := integral_congr_ae ((ae_ae_poissonCountingMeasure hlaw hae).mono fun ω hω => by
        simp only [integral_congr_ae hω])
    _ = _ := h
    _ = _ := congrArg Complex.exp (integral_congr_ae (hae.mono fun s hs => by simp only [hs]))

/-- **Characteristic function of a Poisson sum in a Banach space.** Let `f` take values in a real
Banach space `E`, let `min(‖f‖, 1)` be integrable for the intensity `Λ = ∑ₙ rₙ νₙ`, and let `L` be a
continuous linear form on `E`. Then `E exp(i L(∑ f(x))) = exp(∫ (exp(i L(f)) - 1) dΛ)`, where the
sum is over the points of the Poisson process. -/
theorem integral_cexp_dual_integral_poissonCountingMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hB : iIndepFun B P)
    (hlaw : ∀ n, HasLaw (B n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) P)
    {f : S → E} (hf : AEStronglyMeasurable f (Measure.sum fun n => (r n : ℝ≥0∞) • ν n))
    (hi : Integrable (fun s => min ‖f s‖ 1) (Measure.sum fun n => (r n : ℝ≥0∞) • ν n))
    (L : StrongDual ℝ E) :
    ∫ ω, Complex.exp (((L (∫ s, f s ∂poissonCountingMeasure (fun n => (B n ω).1)
        (fun n l => (B n ω).2 l)) : ℝ) : ℂ) * Complex.I) ∂P =
      Complex.exp (∫ s, (Complex.exp (L (f s) * Complex.I) - 1)
        ∂(Measure.sum fun n => (r n : ℝ≥0∞) • ν n)) := by
  have hLf : AEStronglyMeasurable (fun s => L (f s)) (Measure.sum fun n => (r n : ℝ≥0∞) • ν n) :=
    L.continuous.comp_aestronglyMeasurable hf
  have hLi : Integrable (fun s => min ‖L (f s)‖ 1) (Measure.sum fun n => (r n : ℝ≥0∞) • ν n) := by
    refine (hi.const_mul (max ‖L‖ 1)).mono' (by fun_prop) (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one),
      mul_min_of_nonneg _ _ (by positivity), mul_one]
    exact min_le_min ((L.le_opNorm _).trans (by gcongr; exact le_max_left _ _)) (le_max_right _ _)
  rw [← integral_cexp_integral_poissonCountingMeasure hB hlaw hLf hLi]
  refine integral_congr_ae ((ae_integrable_poissonCountingMeasure hlaw hf hi).mono fun ω hω => ?_)
  simp only [L.integral_comp_comm hω]

end ProbabilityTheory
