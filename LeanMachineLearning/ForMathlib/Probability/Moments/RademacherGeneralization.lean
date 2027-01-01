/-
Copyright (c) 2026 the LeanMachineLearning contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMachineLearning contributors
-/
module

import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableISup
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherComplexityOperations
import LeanMachineLearning.ForMathlib.Probability.Moments.Symmetrization
public import TauCeti.Probability.McDiarmid.Independent
public import TauCeti.Statistics.Learning.Rademacher.Basic
public import TauCeti.Statistics.Learning.Rademacher.Margin
import TauCeti.Statistics.Learning.Rademacher.Bounded
import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.RealSupBounds

/-!
# Symmetrization and the Rademacher generalization bound

Let `f t : Z → ℝ`, `t : T`, be a countable class of measurable functions with values in `[a, b]`,
and let `z = (z 0, …, z (n - 1))` be independent with laws `μ i` (not necessarily equal). The
*generalization gap* is `⨆ t, n⁻¹ ∑ i, (∫ f t ∂μ i - f t (z i))`, and `ℜ(z)` is the empirical
Rademacher complexity of the class on the sample `z`.

## Main results

* `ProbabilityTheory.integral_iSup_gap_le_two_mul_integral_empiricalRademacherComplexity`
  (symmetrization): the expected gap is at most `2 𝔼 ℜ(z)`. This is the case `Φ = id` of
  `ProbabilityTheory.integral_comp_iSup_sum_sub_integral_le`.
* `ProbabilityTheory.measureReal_not_forall_gap_le_le`: with probability at least `1 - δ`, for all
  `t`, `n⁻¹ ∑ i, (∫ f t ∂μ i - f t (z i)) ≤ 2 ℜ(z) + 3 (b - a) √(log (1 / δ) / (2 n))`.
* `ProbabilityTheory.measureReal_not_forall_gap_le_le_of_continuous`: the same bound for a class
  with a separable space of parameters, on which the functions depend continuously.
* `ProbabilityTheory.measureReal_not_forall_marginError_le_le`: the margin bound for classifiers.

## References

* P. L. Bartlett and S. Mendelson, *Rademacher and Gaussian complexities: risk bounds and
  structural results*, JMLR 3 (2002), Theorem 8.
* M. Mohri, A. Rostamizadeh and A. Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT
  Press (2018), Theorem 3.3. The proof here applies McDiarmid's inequality once, to the difference
  of the gap and `2 ℜ`.
-/

public section

open MeasureTheory TauCeti
open scoped NNReal

namespace ProbabilityTheory

variable {T Z : Type*} [MeasurableSpace Z] {n : ℕ} {f : T → Z → ℝ} {a b C : ℝ}

omit [MeasurableSpace Z] in
/-- For a nonempty uniformly bounded class the empirical Rademacher complexity is the finite
average of real suprema. -/
theorem toReal_empiricalRademacherComplexity [Nonempty T] (hf : ∀ t z, |f t z| ≤ C)
    (z : Fin n → Z) :
    (empiricalRademacherComplexity f z).toReal = ((2 : ℝ) ^ n)⁻¹ *
      ∑ σ : Fin n → Bool, ⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) := by
  have hbdd (σ : Fin n → Bool) :
      BddAbove (Set.range fun t => (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)) :=
    bddAbove_range_of_abs_le
      fun t => Finset.abs_inv_natCast_mul_sum_le (Finset.card_fin n).le (abs_nonneg C) fun i _ => by
      rw [abs_mul, abs_labelSign, one_mul]; exact (hf t (z i)).trans (le_abs_self C)
  have hcoe (σ : Fin n → Bool) :
      (⨆ t, (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal)) =
        ((⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal) := by
    exact (EReal.coe_strictMono.monotone.map_ciSup_of_continuousAt
      continuous_coe_real_ereal.continuousAt (hbdd σ)).symm
  rw [empiricalRademacherComplexity_def]
  simp only [hcoe]
  rw [← EReal.coe_finsetSum, ← EReal.coe_mul, EReal.toReal_coe]

variable [Countable T] [Nonempty T] (μ : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (μ i)]

omit [Countable T] [∀ (i : Fin n), IsProbabilityMeasure (μ i)] in
/-- **Bounded differences** of the gap minus twice the Rademacher complexity: changing one sample
changes it by at most `3 (b - a) / n`. -/
private lemma bounded_differences_gap_sub_two_mul_rademacher (hf : ∀ t z, f t z ∈ Set.Icc a b)
    (hn : 0 < n) (i : Fin n) (z z' : Fin n → Z) (h : ∀ l, l ≠ i → z l = z' l) :
    |((⨆ t, (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z i))) -
          2 * (empiricalRademacherComplexity f z).toReal) -
        ((⨆ t, (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z' i))) -
          2 * (empiricalRademacherComplexity f z').toReal)| ≤ 3 * (b - a) / n := by
  have hC (t : T) (z : Z) : |f t z| ≤ max |a| |b| := abs_le_max_abs_abs (hf t z).1 (hf t z).2
  have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  -- One changed coordinate moves an average by at most `(b - a) / n`.
  have havg (t : T) (u v : Fin n → ℝ) (huv : ∀ l, l ≠ i → u l = v l)
      (hi : |u i - v i| ≤ b - a) :
      |(n : ℝ)⁻¹ * ∑ l, u l - (n : ℝ)⁻¹ * ∑ l, v l| ≤ (b - a) / n := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Fintype.sum_eq_single i fun l hl => by
      rw [huv l hl, sub_self], abs_mul, abs_of_nonneg hn0, inv_mul_eq_div]
    gcongr
  have hfi (t : T) : |f t (z i) - f t (z' i)| ≤ b - a :=
    abs_sub_le_of_le_of_le (hf t _).1 (hf t _).2 (hf t _).1 (hf t _).2
  have hΦ : |(⨆ t, (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z i))) -
      ⨆ t, (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z' i))| ≤ (b - a) / n :=
    abs_iSup_sub_iSup_le fun t => havg t _ _ (fun l hl => by rw [h l hl]) (by
      rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact hfi t)
  have hS (σ : Fin n → Bool) : |(⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)) -
      ⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z' i)| ≤ (b - a) / n :=
    abs_iSup_sub_iSup_le fun t => havg t _ _ (fun l hl => by rw [h l hl]) (by
      rw [← mul_sub, abs_mul, abs_labelSign, one_mul]; exact hfi t)
  have hR : |(empiricalRademacherComplexity f z).toReal -
      (empiricalRademacherComplexity f z').toReal| ≤ (b - a) / n := by
    rw [toReal_empiricalRademacherComplexity hC, toReal_empiricalRademacherComplexity hC,
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, abs_pow, abs_two,
      inv_mul_le_iff₀ (by positivity)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun σ _ => hS σ).trans_eq ?_)
    simp
  rw [show 3 * (b - a) / n = (b - a) / n + 2 * ((b - a) / n) by ring]
  refine (abs_sub_le_iff.2 ⟨?_, ?_⟩) <;>
    linarith [(abs_sub_le_iff.1 hΦ).1, (abs_sub_le_iff.1 hΦ).2, (abs_sub_le_iff.1 hR).1,
      (abs_sub_le_iff.1 hR).2]

/-- **Symmetrization.** For a countable uniformly bounded class and independent samples, the
expected generalization gap is at most twice the expected empirical Rademacher complexity. -/
theorem integral_iSup_gap_le_two_mul_integral_empiricalRademacherComplexity
    (hfm : ∀ t, Measurable (f t)) (hf : ∀ t z, |f t z| ≤ C) :
    ∫ z, (⨆ t, (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z i))) ∂Measure.pi μ ≤
      2 * ∫ z, (empiricalRademacherComplexity f z).toReal ∂Measure.pi μ := by
  have hsign (σ : Fin n → Bool) : Integrable
      (fun z : Fin n → Z => ⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i))
      (Measure.pi μ) :=
    integrable_iSup_of_abs_le
      (fun t => Measurable.aemeasurable (by have := hfm t; fun_prop)) (integrable_const |C|) <|
      ae_of_all _ fun z t => Finset.abs_inv_natCast_mul_sum_le (Finset.card_fin n).le
        (abs_nonneg C) fun i _ => by
          rw [abs_mul, abs_labelSign, one_mul]; exact (hf t (z i)).trans (le_abs_self C)
  have hn1 : |(n : ℝ)⁻¹| ≤ 1 := by rw [abs_inv, Nat.abs_cast]; exact Nat.cast_inv_le_one n
  have hX (t : T) (z : Fin n → Z) :
      ∑ i, (-((n : ℝ)⁻¹ * f t (z i)) - ∫ x, -((n : ℝ)⁻¹ * f t x) ∂μ i) =
        (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_neg, integral_const_mul]
    ring
  have hY (σ : Fin n → Bool) (t : T) (z : Fin n → Z) :
      ∑ i, labelSign (σ i) * -((n : ℝ)⁻¹ * f t (z i)) =
        (n : ℝ)⁻¹ * ∑ i, labelSign (!σ i) * f t (z i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases σ i <;> simp [labelSign_true, labelSign_false]
  have hbound (t : T) (x : Z) : |-((n : ℝ)⁻¹ * f t x)| ≤ |C| := by
    rw [abs_neg, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hn1).trans ((hf t x).trans (le_abs_self C))
  have h := integral_comp_iSup_sum_sub_integral_le (f := fun t _ x => -((n : ℝ)⁻¹ * f t x))
    (F := fun _ _ => |C|) μ (fun t _ => ((hfm t).const_mul _).neg) (fun _ => integrable_const _)
    (fun _ => ae_of_all _ fun x t => hbound t x) (convexOn_id convex_univ) monotone_id
    fun σ => by
      simp only [id_eq, hY]
      exact (hsign fun i => !σ i).const_mul 2
  have hflip : ∑ σ : Fin n → Bool,
        ∫ z, 2 * (⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (!σ i) * f t (z i)) ∂Measure.pi μ =
      ∑ σ : Fin n → Bool,
        ∫ z, 2 * (⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)) ∂Measure.pi μ :=
    Equiv.sum_comp
      (Equiv.piCongrRight fun _ : Fin n => Function.Involutive.toPerm _ Bool.involutive_not)
      fun σ => ∫ z, 2 * (⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)) ∂Measure.pi μ
  simp only [id_eq, hX, hY, Fintype.card_fin] at h
  rw [hflip] at h
  refine h.trans_eq ?_
  simp only [toReal_empiricalRademacherComplexity hf]
  rw [integral_const_mul, integral_finsetSum _ fun σ _ => hsign σ, mul_left_comm,
    Finset.mul_sum (a := (2 : ℝ))]
  simp only [integral_const_mul]

/-- The Rademacher complexity of a countable bounded class is a measurable and integrable
function of the sample. -/
private lemma measurable_integrable_toReal_empiricalRademacherComplexity
    (hfm : ∀ t, Measurable (f t)) (hf : ∀ t z, |f t z| ≤ C) :
    Measurable (fun z : Fin n → Z => (empiricalRademacherComplexity f z).toReal) ∧
      Integrable (fun z : Fin n → Z => (empiricalRademacherComplexity f z).toReal)
        (Measure.pi μ) := by
  have hsign (σ : Fin n → Bool) (t : T) (z : Fin n → Z) :
      |(n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)| ≤ |C| :=
    Finset.abs_inv_natCast_mul_sum_le (Finset.card_fin n).le (abs_nonneg C) fun i _ => by
      rw [abs_mul, abs_labelSign, one_mul]; exact (hf t (z i)).trans (le_abs_self C)
  have hm (σ : Fin n → Bool) : Measurable fun z : Fin n → Z =>
      ⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) :=
    Measurable.iSup fun t => by have := hfm t; fun_prop
  simp_rw [toReal_empiricalRademacherComplexity hf]
  exact ⟨(Finset.measurable_sum _ fun σ _ => hm σ).const_mul _,
    (integrable_finsetSum _ fun σ _ =>
      integrable_iSup_of_abs_le
        (fun t => Measurable.aemeasurable (by have := hfm t; fun_prop)) (integrable_const _) <|
        ae_of_all _ fun z t => hsign σ t z).const_mul _⟩

/-- McDiarmid's exponent at the deviation `3 w √(log (1 / δ) / (2 n))` when every one of the `n`
differences is `3 w / n`. -/
private lemma exp_mcdiarmid_eq {w δ : ℝ} (hw : 0 < w) (hn : 0 < n) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.exp (-2 * (3 * w * √(Real.log (1 / δ) / (2 * n))) ^ 2 /
      ∑ _i : Fin n, ((Real.toNNReal (3 * w / n) : ℝ)) ^ 2) = δ := by
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).2 hδ1)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : -2 * (3 * w * √(Real.log (1 / δ) / (2 * n))) ^ 2 /
      ∑ _i : Fin n, ((Real.toNNReal (3 * w / n) : ℝ)) ^ 2 = Real.log δ := by
    rw [Real.coe_toNNReal _ (by positivity), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_pow, Real.sq_sqrt (by positivity), one_div,
      Real.log_inv]
    field_simp
  rw [this, Real.exp_log hδ]

/-- **Rademacher generalization bound** (Bartlett–Mendelson). For a countable class with values in
`[a, b]` and `n > 0` independent samples, with probability at least `1 - δ` every member satisfies
`n⁻¹ ∑ i, (𝔼 f t (z i) - f t (z i)) ≤ 2 ℜ(z) + 3 (b - a) √(log (1 / δ) / (2 n))`. -/
theorem measureReal_not_forall_gap_le_le (hfm : ∀ t, Measurable (f t))
    (hf : ∀ t z, f t z ∈ Set.Icc a b) (hab : a < b) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    (Measure.pi μ).real {z | ¬∀ t, (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z i)) ≤
      2 * (empiricalRademacherComplexity f z).toReal +
        3 * (b - a) * √(Real.log (1 / δ) / (2 * n))} ≤ δ := by
  set Φ : (Fin n → Z) → ℝ :=
    fun z => ⨆ t, (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z i)) with hΦ
  set R : (Fin n → Z) → ℝ := fun z => (empiricalRademacherComplexity f z).toReal with hR
  set ε := 3 * (b - a) * √(Real.log (1 / δ) / (2 * n)) with hε
  have hC (t : T) (z : Z) : |f t z| ≤ max |a| |b| := abs_le_max_abs_abs (hf t z).1 (hf t z).2
  have hC0 : (0 : ℝ) ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
  have hmean (t : T) (i : Fin n) : |∫ x, f t x ∂μ i| ≤ max |a| |b| := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ i) 
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hC t x))
  have hgap (t : T) (z : Fin n → Z) :
      |(n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z i))| ≤ max |a| |b| + max |a| |b| :=
    Finset.abs_inv_natCast_mul_sum_le (Finset.card_fin n).le (by positivity) fun i _ =>
      (abs_sub _ _).trans (add_le_add (hmean t i) (hC t _))
  have hΦm : Measurable Φ := Measurable.iSup fun t => by have := hfm t; fun_prop
  have hΦi : Integrable Φ (Measure.pi μ) :=
    integrable_iSup_of_abs_le
      (fun t => Measurable.aemeasurable (by have := hfm t; fun_prop)) (integrable_const _)
      (ae_of_all _ fun z t => hgap t z)
  obtain ⟨hRm, hRi⟩ : Measurable R ∧ Integrable R (Measure.pi μ) :=
    measurable_integrable_toReal_empiricalRademacherComplexity μ hfm hC
  have hbd := bounded_differences_gap_sub_two_mul_rademacher μ hf hn
  have hmc := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id)
    |>.measureReal_sub_integral_ge_le_of_bounded_differences
      (fun i => (measurable_pi_apply i).aemeasurable) (fun z => Φ z - 2 * R z)
      (hΦm.sub (hRm.const_mul 2)) (fun _ => Real.toNNReal (3 * (b - a) / n))
      (fun i z z' h => (hbd i z z' h).trans (Real.le_coe_toNNReal _))
      (t := ε) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hexp := exp_mcdiarmid_eq (sub_pos.2 hab) hn hδ hδ1
  rw [← hε] at hexp
  rw [hexp] at hmc
  have hmean0 : ∫ z, (Φ z - 2 * R z) ∂Measure.pi μ ≤ 0 := by
    rw [integral_sub hΦi (hRi.const_mul 2), integral_const_mul, sub_nonpos]
    exact integral_iSup_gap_le_two_mul_integral_empiricalRademacherComplexity μ hfm hC
  refine (measureReal_mono (fun z hz => ?_) (measure_ne_top _ _)).trans hmc
  simp only [Set.mem_ofPred_eq, not_forall, not_le] at hz ⊢
  obtain ⟨t, ht⟩ := hz
  have := le_ciSup (bddAbove_range_of_abs_le fun t => hgap t z) t
  change _ ≤ Φ z at this
  change 2 * R z + ε < _ at ht
  linarith

omit [Countable T] [Nonempty T] in
/-- **Rademacher generalization bound for a separable space of parameters.** Let `T` be separable
and first countable, and let `t ↦ f t x` be continuous for every `x`. Then the class does not have
to be countable in `measureReal_not_forall_gap_le_le`. -/
theorem measureReal_not_forall_gap_le_le_of_continuous [TopologicalSpace T]
    [TopologicalSpace.SeparableSpace T] [FirstCountableTopology T] (hfm : ∀ t, Measurable (f t))
    (hc : ∀ x, Continuous fun t ↦ f t x) (hf : ∀ t z, f t z ∈ Set.Icc a b) (hab : a < b)
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (Measure.pi μ).real {z | ¬∀ t, (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z i)) ≤
      2 * (empiricalRademacherComplexity f z).toReal +
        3 * (b - a) * √(Real.log (1 / δ) / (2 * n))} ≤ δ := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense T
  have : Countable D := hDc
  have hC (t : T) (z : Z) : |f t z| ≤ max |a| |b| := abs_le_max_abs_abs (hf t z).1 (hf t z).2
  rcases isEmpty_or_nonempty T with hT | hT
  · simpa using hδ.le
  have : Nonempty D := hD.nonempty.to_subtype
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_not_forall_gap_le_le μ
    (f := fun t : D ↦ f t) (fun t ↦ hfm t) (fun t ↦ hf t) hab hn hδ hδ1)
  intro z hz hgood
  refine hz ?_
  have hint (i : Fin n) : Continuous fun t ↦ ∫ x, f t x ∂μ i :=
    continuous_of_dominated (fun t ↦ (hfm t).aestronglyMeasurable)
      (fun t ↦ ae_of_all _ fun x ↦ hC t x) (integrable_const _) (ae_of_all _ hc)
  have hclosed := isClosed_le (f := fun t ↦ (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z i)))
    (g := fun _ ↦ 2 * (empiricalRademacherComplexity f z).toReal +
      3 * (b - a) * √(Real.log (1 / δ) / (2 * n)))
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (hint i).sub (hc (z i))))
    continuous_const
  refine fun t ↦ hclosed.closure_subset_iff.2 (fun s hs ↦ (hgood ⟨s, hs⟩).trans ?_) (hD t)
  gcongr
  refine EReal.toReal_le_toReal (empiricalRademacherComplexity_comp_left_le f ((↑) : D → T) z) ?_ ?_
  · rw [empiricalRademacherComplexity_eq_coe (fun t : D ↦ f t) z fun t i ↦ hC t (z i)]
    exact EReal.coe_ne_bot _
  · rw [empiricalRademacherComplexity_eq_coe f z fun t i ↦ hC t (z i)]
    exact EReal.coe_ne_top _

omit [Countable T] [Nonempty T] in
/-- **The margin bound.** Let `h t` be real scores of points with labels, which depend continuously
on a parameter `t` of a separable and first countable space, and let `γ > 0` be a margin. With
probability at least `1 - δ` over `n > 0` independent samples, every score has a probability of a
nonpositive margin of at most its average ramp loss on the sample, plus `2 / γ` times the
empirical Rademacher complexity of the scores, plus `3 √(log (1 / δ) / (2 n))`. The complexity can
be infinite. -/
theorem measureReal_not_forall_marginError_le_le {X : Type*} [MeasurableSpace X]
    [TopologicalSpace T] [TopologicalSpace.SeparableSpace T] [FirstCountableTopology T]
    (P : Measure (X × Bool)) [IsProbabilityMeasure P] {h : T → X → ℝ} (hm : ∀ t, Measurable (h t))
    (hc : ∀ x, Continuous fun t ↦ h t x) {γ : ℝ} (hγ : 0 < γ) (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    (Measure.pi fun _ : Fin n ↦ P).real {z | ¬∀ t, (marginError P (h t) : EReal) ≤
      (((n : ℝ)⁻¹ * ∑ i, rampLoss γ (labelSign (z i).2 * h t (z i).1) +
        3 * √(Real.log (1 / δ) / (2 * n)) : ℝ) : EReal) +
      ((2 / γ : ℝ) : EReal) * empiricalRademacherComplexity h fun i ↦ (z i).1} ≤ δ := by
  let f (t : T) (w : X × Bool) : ℝ := rampLoss γ (labelSign w.2 * h t w.1)
  have hf (t : T) (w : X × Bool) : f t w ∈ Set.Icc 0 1 := rampLoss_mem_Icc _ _
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (measureReal_not_forall_gap_le_le_of_continuous (fun _ ↦ P) (f := f)
      (fun t ↦ by have := hm t; fun_prop) (fun x ↦ by have := hc x.1; fun_prop) hf one_pos hn
      hδ hδ1)
  intro z hz hgood
  refine hz fun t ↦ ?_
  have : Nonempty T := ⟨t⟩
  have hR : empiricalRademacherComplexity f z = ((empiricalRademacherComplexity f z).toReal :
      EReal) := by
    rw [empiricalRademacherComplexity_eq_coe f z (M := 1) fun t i ↦
      abs_le.2 ⟨by linarith [(hf t (z i)).1], (hf t (z i)).2⟩, EReal.toReal_coe]
  have hle : ((2 * (empiricalRademacherComplexity f z).toReal : ℝ) : EReal) ≤
      ((2 / γ : ℝ) : EReal) * empiricalRademacherComplexity h fun i ↦ (z i).1 := by
    have hγ' : ((2 / γ : ℝ) : EReal) = ((2 : ℝ) : EReal) * ((γ⁻¹ : ℝ) : EReal) := by
      rw [div_eq_mul_inv, EReal.coe_mul]
    rw [EReal.coe_mul, ← hR, hγ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.2 zero_le_two)
    simpa only [abs_of_pos hγ] using empiricalRademacherComplexity_rampLoss_le h γ z
  refine le_trans ?_ (add_le_add_right hle _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have h₁ := hgood t
  have h₂ := marginError_le_integral_rampLoss P (hm t) hγ.le
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub,
    inv_mul_cancel_left₀ hn₀] at h₁
  linarith

end ProbabilityTheory
