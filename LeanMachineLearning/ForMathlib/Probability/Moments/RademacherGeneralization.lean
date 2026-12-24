/-
Copyright (c) 2026 the LeanMachineLearning contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanMachineLearning contributors
-/
module

public import TauCeti.Probability.McDiarmid.Independent
public import TauCeti.Statistics.Learning.Rademacher.Basic

/-!
# Symmetrization and the Rademacher generalization bound

Let `f t : Z → ℝ`, `t : T`, be a countable class of measurable functions with values in `[a, b]`,
and let `z = (z 0, …, z (n - 1))` be independent with laws `μ i` (not necessarily equal). The
*generalization gap* is `⨆ t, n⁻¹ ∑ i, (∫ f t ∂μ i - f t (z i))`, and `ℜ(z)` is the empirical
Rademacher complexity of the class on the sample `z`.

## Main results

* `ProbabilityTheory.integral_iSup_gap_le_two_mul_integral_empiricalRademacherComplexity`
  (symmetrization): the expected gap is at most `2 𝔼 ℜ(z)`.
* `ProbabilityTheory.measureReal_not_forall_gap_le_le`: with probability at least `1 - δ`, for all
  `t`, `n⁻¹ ∑ i, (∫ f t ∂μ i - f t (z i)) ≤ 2 ℜ(z) + 3 (b - a) √(log (1 / δ) / (2 n))`.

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

/-- An average of `n` numbers of absolute value at most `C` has absolute value at most `C`. -/
private lemma abs_inv_mul_sum_le {g : Fin n → ℝ} (hC : 0 ≤ C) (hg : ∀ i, |g i| ≤ C) :
    |(n : ℝ)⁻¹ * ∑ i, g i| ≤ C := by
  rw [abs_mul, abs_inv, Nat.abs_cast]
  have h : |∑ i, g i| ≤ n * C := (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => hg i).trans_eq (by simp))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hC
  · rw [inv_mul_le_iff₀ (by exact_mod_cast hn)]
    exact h

private lemma bddAbove_range_of_abs_le {u : T → ℝ} (h : ∀ t, |u t| ≤ C) :
    BddAbove (Set.range u) :=
  ⟨C, Set.forall_mem_range.2 fun t => (le_abs_self _).trans (h t)⟩

/-- Suprema of two uniformly close families are close. -/
private lemma abs_iSup_sub_iSup_le [Nonempty T] {u v : T → ℝ} (hu : BddAbove (Set.range u))
    (hv : BddAbove (Set.range v)) (h : ∀ t, |u t - v t| ≤ C) : |(⨆ t, u t) - ⨆ t, v t| ≤ C := by
  have key : ∀ {u v : T → ℝ}, BddAbove (Set.range v) → (∀ t, u t - v t ≤ C) →
      (⨆ t, u t) - (⨆ t, v t) ≤ C := by
    intro u v hv h
    rw [sub_le_iff_le_add]
    exact ciSup_le fun t => by linarith [h t, le_ciSup hv t]
  refine abs_sub_le_iff.2 ⟨key hv fun t => (le_abs_self _).trans (h t), key hu fun t => ?_⟩
  exact (neg_sub (u t) (v t)) ▸ (neg_le_abs _).trans (h t)

/-- The supremum over a countable family of uniformly bounded measurable functions is
integrable. -/
private lemma integrable_iSup_of_abs_le [Countable T] [Nonempty T] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {g : T → Ω → ℝ}
    (hg : ∀ t, Measurable (g t)) (hC : ∀ t ω, |g t ω| ≤ C) :
    Integrable (fun ω => ⨆ t, g t ω) P := by
  refine Integrable.of_bound (Measurable.iSup hg).aestronglyMeasurable C (ae_of_all _ fun ω => ?_)
  have hbdd := bddAbove_range_of_abs_le fun t => hC t ω
  obtain ⟨t₀⟩ := ‹Nonempty T›
  exact abs_le.2 ⟨(neg_le_of_abs_le (hC t₀ ω)).trans (le_ciSup hbdd t₀),
    ciSup_le fun t => (le_abs_self _).trans (hC t ω)⟩

omit [MeasurableSpace Z] in
/-- For a nonempty uniformly bounded class the empirical Rademacher complexity is the finite
average of real suprema. -/
theorem toReal_empiricalRademacherComplexity [Nonempty T] (hf : ∀ t z, |f t z| ≤ C)
    (z : Fin n → Z) :
    (empiricalRademacherComplexity f z).toReal = ((2 : ℝ) ^ n)⁻¹ *
      ∑ σ : Fin n → Bool, ⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) := by
  have hbdd (σ : Fin n → Bool) :
      BddAbove (Set.range fun t => (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)) :=
    bddAbove_range_of_abs_le fun t => abs_inv_mul_sum_le (abs_nonneg C) fun i => by
      rw [abs_mul, abs_labelSign, one_mul]; exact (hf t (z i)).trans (le_abs_self C)
  have hcoe (σ : Fin n → Bool) :
      (⨆ t, (((n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal)) =
        ((⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) : ℝ) : EReal) := by
    exact (EReal.coe_strictMono.monotone.map_ciSup_of_continuousAt
      continuous_coe_real_ereal.continuousAt (hbdd σ)).symm
  rw [empiricalRademacherComplexity_def]
  simp only [hcoe]
  rw [← EReal.coe_finsetSum, ← EReal.coe_mul, EReal.toReal_coe]

/-- **Exchanging the two samples** at the coordinates where `σ` is `false` preserves the law of a
pair of independent samples. -/
private lemma measurePreserving_swap_sample (μ : Fin n → Measure Z) [∀ i, SigmaFinite (μ i)]
    (σ : Fin n → Bool) :
    MeasurePreserving (fun p : (Fin n → Z) × (Fin n → Z) =>
        (fun i => if σ i then p.1 i else p.2 i, fun i => if σ i then p.2 i else p.1 i))
      ((Measure.pi μ).prod (Measure.pi μ)) ((Measure.pi μ).prod (Measure.pi μ)) := by
  have e := measurePreserving_arrowProdEquivProdArrow Z Z (Fin n) μ μ
  have h : MeasurePreserving (fun q : Fin n → Z × Z => fun i => if σ i then q i else (q i).swap)
      (Measure.pi fun i => (μ i).prod (μ i)) (Measure.pi fun i => (μ i).prod (μ i)) := by
    refine measurePreserving_pi (fun i => (μ i).prod (μ i)) (fun i => (μ i).prod (μ i))
      (f := fun i q => if σ i then q else q.swap) fun i => ?_
    cases σ i
    · exact Measure.measurePreserving_swap
    · exact MeasurePreserving.id _
  have := e.comp (h.comp (e.symm (MeasurableEquiv.arrowProdEquivProdArrow Z Z (Fin n))))
  refine (congrArg (fun F => MeasurePreserving F _ _) ?_).mp this
  funext p
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    cases hσ : σ i <;>
    simp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow, hσ]

variable [Countable T] [Nonempty T] (μ : Fin n → Measure Z) [∀ i, IsProbabilityMeasure (μ i)]

/-- **The ghost sample inequality after random signs.** For each choice of signs `σ`, the expected
supremum of the differences between two independent samples is at most the sum of the expected
suprema of the signed averages for `σ` and for `-σ`. -/
private lemma integral_iSup_ghost_le (hfm : ∀ t, Measurable (f t)) (hf : ∀ t z, |f t z| ≤ C)
    (hC : 0 ≤ C) (σ : Fin n → Bool) :
    ∫ p, (⨆ t, (n : ℝ)⁻¹ * ∑ i, (f t (p.1 i) - f t (p.2 i)))
        ∂(Measure.pi μ).prod (Measure.pi μ) ≤
      (∫ z, (⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)) ∂Measure.pi μ) +
        ∫ z, (⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (!σ i) * f t (z i)) ∂Measure.pi μ := by
  set S : (Fin n → Bool) → (Fin n → Z) → ℝ :=
    fun τ z => ⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (τ i) * f t (z i) with hS
  have hterm (τ : Fin n → Bool) (t : T) (z : Fin n → Z) :
      |(n : ℝ)⁻¹ * ∑ i, labelSign (τ i) * f t (z i)| ≤ C :=
    abs_inv_mul_sum_le hC fun i => by rw [abs_mul, abs_labelSign, one_mul]; exact hf t (z i)
  have hSint (τ : Fin n → Bool) : Integrable (S τ) (Measure.pi μ) :=
    integrable_iSup_of_abs_le (fun t => by have := hfm t; fun_prop) (hterm τ)
  set D : (Fin n → Z) × (Fin n → Z) → ℝ :=
    fun p => ⨆ t, (n : ℝ)⁻¹ * ∑ i, (f t (p.1 i) - f t (p.2 i)) with hD
  have hDm : Measurable D := Measurable.iSup fun t => by have := hfm t; fun_prop
  have hswap := measurePreserving_swap_sample μ σ
  have hpt (p : (Fin n → Z) × (Fin n → Z)) :
      D (fun i => if σ i then p.1 i else p.2 i, fun i => if σ i then p.2 i else p.1 i) ≤
        S σ p.1 + S (fun i => !σ i) p.2 := by
    refine ciSup_le fun t => ?_
    have h1 := le_ciSup (bddAbove_range_of_abs_le fun t => hterm σ t p.1) t
    have h2 := le_ciSup (bddAbove_range_of_abs_le fun t => hterm (fun i => !σ i) t p.2) t
    refine le_of_eq_of_le ?_ (add_le_add h1 h2)
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Bool.eq_false_or_eq_true (σ i) with h | h <;>
      simp [h, labelSign_true, labelSign_false] <;> ring
  have hprod : Integrable (fun p : (Fin n → Z) × (Fin n → Z) =>
      S σ p.1 + S (fun i => !σ i) p.2) ((Measure.pi μ).prod (Measure.pi μ)) :=
    ((hSint σ).comp_fst _).add ((hSint _).comp_snd _)
  have hDint : Integrable D ((Measure.pi μ).prod (Measure.pi μ)) :=
    integrable_iSup_of_abs_le (C := C + C) (fun t => by have := hfm t; fun_prop) fun t p =>
      abs_inv_mul_sum_le (by positivity) fun i =>
        (abs_sub _ _).trans (add_le_add (hf t _) (hf t _))
  calc ∫ p, D p ∂(Measure.pi μ).prod (Measure.pi μ)
      = ∫ p, D (fun i => if σ i then p.1 i else p.2 i, fun i => if σ i then p.2 i else p.1 i)
          ∂(Measure.pi μ).prod (Measure.pi μ) := by
        conv_lhs => rw [← hswap.map_eq]
        exact integral_map hswap.aemeasurable hDm.aestronglyMeasurable
    _ ≤ ∫ p, (S σ p.1 + S (fun i => !σ i) p.2) ∂(Measure.pi μ).prod (Measure.pi μ) :=
        integral_mono (hswap.integrable_comp_of_integrable hDint) hprod hpt
    _ = _ := by
        rw [integral_add ((hSint σ).comp_fst _) ((hSint _).comp_snd _), integral_fun_fst,
          integral_fun_snd]
        simp [hS]

/-- **The gap is bounded by the expectation over a ghost sample.** -/
private lemma iSup_gap_le_integral_ghost (hfm : ∀ t, Measurable (f t))
    (hf : ∀ t z, |f t z| ≤ C) (hC : 0 ≤ C) (z : Fin n → Z) :
    (⨆ t, (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z i))) ≤
      ∫ w, (⨆ t, (n : ℝ)⁻¹ * ∑ i, (f t (w i) - f t (z i))) ∂Measure.pi μ := by
  have hbd (t : T) (w : Fin n → Z) : |(n : ℝ)⁻¹ * ∑ i, (f t (w i) - f t (z i))| ≤ C + C :=
    abs_inv_mul_sum_le (by positivity) fun i =>
      (abs_sub _ _).trans (add_le_add (hf t _) (hf t _))
  refine ciSup_le fun t => ?_
  have hint (i : Fin n) : Integrable (fun w : Fin n → Z => f t (w i)) (Measure.pi μ) :=
    Integrable.of_bound ((hfm t).comp (measurable_pi_apply i)).aestronglyMeasurable C
      (ae_of_all _ fun w => hf t (w i))
  have heval (i : Fin n) : ∫ w, f t (w i) ∂Measure.pi μ = ∫ x, f t x ∂μ i :=
    integral_comp_eval (μ := μ) (hfm t).aestronglyMeasurable
  have heq : (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z i)) =
      ∫ w, (n : ℝ)⁻¹ * ∑ i, (f t (w i) - f t (z i)) ∂Measure.pi μ := by
    have hsub (i : Fin n) :
        Integrable (fun w : Fin n → Z => f t (w i) - f t (z i)) (Measure.pi μ) :=
      (hint i).sub (integrable_const _)
    rw [integral_const_mul, integral_finsetSum _ fun i _ => hsub i]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [integral_sub (hint i) (integrable_const _), heval]
    simp
  rw [heq]
  refine integral_mono (Integrable.of_bound ((Finset.measurable_sum _ fun i _ => ((hfm t).comp
    (measurable_pi_apply i)).sub measurable_const).const_mul _).aestronglyMeasurable
    (C + C) (ae_of_all _ (hbd t)))
    (integrable_iSup_of_abs_le (fun t => by have := hfm t; fun_prop) hbd) fun w => ?_
  exact le_ciSup (bddAbove_range_of_abs_le fun t => hbd t w) t

omit [Countable T] in
/-- **Bounded differences** of the gap minus twice the Rademacher complexity: changing one sample
changes it by at most `3 (b - a) / n`. -/
private lemma bounded_differences_gap_sub_two_mul_rademacher (hf : ∀ t z, f t z ∈ Set.Icc a b)
    (hn : 0 < n) (i : Fin n) (z z' : Fin n → Z) (h : ∀ l, l ≠ i → z l = z' l) :
    |((⨆ t, (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z i))) -
          2 * (empiricalRademacherComplexity f z).toReal) -
        ((⨆ t, (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z' i))) -
          2 * (empiricalRademacherComplexity f z').toReal)| ≤ 3 * (b - a) / n := by
  have hC (t : T) (z : Z) : |f t z| ≤ max |a| |b| := abs_le_max_abs_abs (hf t z).1 (hf t z).2
  have hC0 : (0 : ℝ) ≤ max |a| |b| := (abs_nonneg a).trans (le_max_left _ _)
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
  have hmean (t : T) (i : Fin n) : |∫ x, f t x ∂μ i| ≤ max |a| |b| := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ i) 
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hC t x))
  have hgapbdd (z : Fin n → Z) : BddAbove (Set.range fun t =>
      (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z i))) :=
    bddAbove_range_of_abs_le (C := max |a| |b| + max |a| |b|) fun t =>
      abs_inv_mul_sum_le (by positivity) fun i =>
        (abs_sub _ _).trans (add_le_add (hmean t i) (hC t _))
  have hsignbdd (σ : Fin n → Bool) (z : Fin n → Z) : BddAbove (Set.range fun t =>
      (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)) :=
    bddAbove_range_of_abs_le fun t => abs_inv_mul_sum_le hC0 fun i => by
      rw [abs_mul, abs_labelSign, one_mul]; exact hC t (z i)
  have hΦ := abs_iSup_sub_iSup_le (C := (b - a) / n) (hgapbdd z) (hgapbdd z') fun t =>
    havg t _ _ (fun l hl => by rw [h l hl]) (by
      rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact hfi t)
  have hS (σ : Fin n → Bool) := abs_iSup_sub_iSup_le (C := (b - a) / n) (hsignbdd σ z)
    (hsignbdd σ z') fun t => havg t _ _ (fun l hl => by rw [h l hl]) (by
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
  wlog hC : 0 ≤ C generalizing C
  · exact this (C := |C|) (fun t z => (hf t z).trans (le_abs_self C)) (abs_nonneg C)
  set S : (Fin n → Bool) → (Fin n → Z) → ℝ :=
    fun σ z => ⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) with hS
  have hSint (σ : Fin n → Bool) : Integrable (S σ) (Measure.pi μ) :=
    integrable_iSup_of_abs_le (C := C) (fun t => by have := hfm t; fun_prop) fun t z =>
      abs_inv_mul_sum_le hC fun i => by rw [abs_mul, abs_labelSign, one_mul]; exact hf t (z i)
  have hdiff (t : T) (p : (Fin n → Z) × (Fin n → Z)) :
      |(n : ℝ)⁻¹ * ∑ i, (f t (p.1 i) - f t (p.2 i))| ≤ C + C :=
    abs_inv_mul_sum_le (by positivity) fun i =>
      (abs_sub _ _).trans (add_le_add (hf t _) (hf t _))
  have hDint : Integrable (fun p : (Fin n → Z) × (Fin n → Z) =>
      ⨆ t, (n : ℝ)⁻¹ * ∑ i, (f t (p.1 i) - f t (p.2 i)))
      ((Measure.pi μ).prod (Measure.pi μ)) :=
    integrable_iSup_of_abs_le (fun t => by have := hfm t; fun_prop) hdiff
  have h1 : ∫ z, (⨆ t, (n : ℝ)⁻¹ * ∑ i, ((∫ x, f t x ∂μ i) - f t (z i))) ∂Measure.pi μ ≤
      ∫ p, (⨆ t, (n : ℝ)⁻¹ * ∑ i, (f t (p.1 i) - f t (p.2 i)))
        ∂(Measure.pi μ).prod (Measure.pi μ) := by
    rw [integral_prod_symm _ hDint]
    refine integral_mono (integrable_iSup_of_abs_le (C := C + C)
      (fun t => by have := hfm t; fun_prop)
      fun t z => abs_inv_mul_sum_le (by positivity) fun i => ?_) hDint.integral_prod_right
      fun z => iSup_gap_le_integral_ghost μ hfm hf hC z
    refine (abs_sub _ _).trans (add_le_add ?_ (hf t _))
    simpa using norm_integral_le_of_norm_le_const (μ := μ i) 
      (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (hf t x))
  have h2 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) =>
    integral_iSup_ghost_le μ hfm hf hC σ
  have hflip : ∑ σ : Fin n → Bool, ∫ z, S (fun i => !σ i) z ∂Measure.pi μ =
      ∑ σ, ∫ z, S σ z ∂Measure.pi μ :=
    Equiv.sum_comp
      (Equiv.piCongrRight fun _ : Fin n => Function.Involutive.toPerm _ Bool.involutive_not)
      fun σ => ∫ z, S σ z ∂Measure.pi μ
  have hR : ∫ z, (empiricalRademacherComplexity f z).toReal ∂Measure.pi μ =
      ((2 : ℝ) ^ n)⁻¹ * ∑ σ, ∫ z, S σ z ∂Measure.pi μ := by
    simp_rw [toReal_empiricalRademacherComplexity hf]
    rw [integral_const_mul, integral_finsetSum _ fun σ _ => hSint σ]
  rw [Finset.sum_const, Finset.sum_add_distrib, hflip, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  refine h1.trans ?_
  rw [hR, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity),
    mul_comm, two_mul]
  exact h2

/-- The Rademacher complexity of a countable bounded class is a measurable and integrable
function of the sample. -/
private lemma measurable_integrable_toReal_empiricalRademacherComplexity
    (hfm : ∀ t, Measurable (f t)) (hf : ∀ t z, |f t z| ≤ C) :
    Measurable (fun z : Fin n → Z => (empiricalRademacherComplexity f z).toReal) ∧
      Integrable (fun z : Fin n → Z => (empiricalRademacherComplexity f z).toReal)
        (Measure.pi μ) := by
  have hsign (σ : Fin n → Bool) (t : T) (z : Fin n → Z) :
      |(n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i)| ≤ |C| :=
    abs_inv_mul_sum_le (abs_nonneg C) fun i => by
      rw [abs_mul, abs_labelSign, one_mul]; exact (hf t (z i)).trans (le_abs_self C)
  have hm (σ : Fin n → Bool) : Measurable fun z : Fin n → Z =>
      ⨆ t, (n : ℝ)⁻¹ * ∑ i, labelSign (σ i) * f t (z i) :=
    Measurable.iSup fun t => by have := hfm t; fun_prop
  simp_rw [toReal_empiricalRademacherComplexity hf]
  exact ⟨(Finset.measurable_sum _ fun σ _ => hm σ).const_mul _,
    (integrable_finsetSum _ fun σ _ =>
      integrable_iSup_of_abs_le (fun t => by have := hfm t; fun_prop) (hsign σ)).const_mul _⟩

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
    abs_inv_mul_sum_le (by positivity) fun i =>
      (abs_sub _ _).trans (add_le_add (hmean t i) (hC t _))
  have hΦm : Measurable Φ := Measurable.iSup fun t => by have := hfm t; fun_prop
  have hΦi : Integrable Φ (Measure.pi μ) :=
    integrable_iSup_of_abs_le (fun t => by have := hfm t; fun_prop) hgap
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

end ProbabilityTheory
