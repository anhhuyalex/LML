/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Basic
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Update
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MulExpMoment
import LeanMachineLearning.ForMathlib.Probability.Moments.SupremumOfBoundedSums
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Entropy.Exp
import TauCeti.Probability.Concentration.EntropyMethod.ModifiedLogSobolev

/-!
# The log-Laplace transform of a function with small total increments

Let `f` be a function of independent variables, and let `g i` be a function of the variables other
than the `i`-th. If `∑ i, (f - g i) ≤ f`, then the log-Laplace transforms `L` of `f` and `L i` of
`g i` satisfy the same inequality, `∑ i, (L - L i) ≤ L`. To see this, add a constant to each `g i`
so that `exp (t f)` and `exp (t g i)` have the same mean. The modified logarithmic Sobolev
inequality then bounds the entropy of `exp (t f)` by `t 𝔼 f exp (t f) - 𝔼 exp (t f) ∑ i, (L - L i)`,
and the entropy is `t 𝔼 f exp (t f) - L 𝔼 exp (t f)`.

The supremum `f` of sums of independent terms satisfies the assumption, where `g i` is the supremum
of the sums without the term `i`.

## Main results

* `ProbabilityTheory.entropy_exp_mul_le_sum_mgf_sub_mgf_add`: the bound for the entropy.
* `ProbabilityTheory.sum_cgf_sub_cgf_le_cgf`, `ProbabilityTheory.sum_mgf_sub_mgf_le_mgf_mul_log`:
  the inequality for the log-Laplace transforms and for the exponential moments.
* `ProbabilityTheory.sum_cgf_iSup_sum_sub_le_cgf`, `ProbabilityTheory.mul_cgf_iSup_sum_succ_le`:
  suprema of sums of independent terms.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 12.6 and 12.7.
-/

public section

open MeasureTheory Set Filter Real TauCeti
open scoped ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section General

variable {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {P : ∀ i, Measure (α i)}
  [∀ i, IsProbabilityMeasure (P i)] {f : (∀ i, α i) → ℝ} {g : ι → (∀ i, α i) → ℝ} {t : ℝ}

/-- **The entropy of an exponential and a bound for the sum of the increments.** Let `g i` be
independent of the coordinate `i`, and let `∑ i, (f - g i) ≤ V`. Then for `t ≥ 0` the entropy of
`exp (t f)` is at most `∑ i, (𝔼 exp (t g i) - 𝔼 exp (t f)) + t 𝔼 V exp (t f)`. -/
theorem entropy_exp_mul_le_sum_mgf_sub_mgf_add {V : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hg : ∀ i, Measurable (g i)) (hgi : ∀ i x y, g i (Function.update x i y) = g i x)
    (hfg : ∀ᵐ x ∂Measure.pi P, ∑ i, (f x - g i x) ≤ V x) (ht : 0 ≤ t)
    (hfe : Integrable (fun x ↦ f x * exp (t * f x)) (Measure.pi P))
    (hVe : Integrable (fun x ↦ V x * exp (t * f x)) (Measure.pi P))
    (hge : ∀ i, Integrable (fun x ↦ exp (t * g i x)) (Measure.pi P)) :
    (Measure.pi P).entropy (fun x ↦ exp (t * f x)) ≤
      ∑ i, (mgf (g i) (Measure.pi P) t - mgf f (Measure.pi P) t) +
        t * ∫ x, V x * exp (t * f x) ∂Measure.pi P := by
  have hF := integrable_exp_mul_of_integrable_mul_exp hf.aemeasurable t hfe
  have hs : Integrable (fun x ↦ ∑ i, (exp (t * g i x) - exp (t * f x))) (Measure.pi P) :=
    integrable_finsetSum _ fun i _ ↦ (hge i).sub hF
  have hI : Integrable (fun x ↦ ∑ i, (exp (t * g i x) - exp (t * f x)) +
      t * (V x * exp (t * f x))) (Measure.pi P) := hs.add (hVe.const_mul t)
  have hval : ∫ x, (∑ i, (exp (t * g i x) - exp (t * f x)) + t * (V x * exp (t * f x)))
      ∂Measure.pi P = ∑ i, (mgf (g i) (Measure.pi P) t - mgf f (Measure.pi P) t) +
        t * ∫ x, V x * exp (t * f x) ∂Measure.pi P := by
    have h1 (i : ι) : Integrable (fun x ↦ exp (t * g i x) - exp (t * f x)) (Measure.pi P) :=
      (hge i).sub hF
    rw [integral_add hs (hVe.const_mul t), integral_finsetSum _ fun i _ ↦ h1 i,
      integral_const_mul]
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ integral_sub (hge i) hF)
  have hnn (i : ι) (x : ∀ i, α i) :
      0 ≤ exp (t * f x) * (exp (-(t * (f x - g i x))) + t * (f x - g i x) - 1) :=
    mul_nonneg (exp_pos _).le (by linarith [add_one_le_exp (-(t * (f x - g i x)))])
  have hle : ∀ᵐ x ∂Measure.pi P, ∑ i, exp (t * f x) *
      (exp (-(t * (f x - g i x))) + t * (f x - g i x) - 1) ≤
      ∑ i, (exp (t * g i x) - exp (t * f x)) + t * (V x * exp (t * f x)) := by
    filter_upwards [hfg] with x hx
    have h1 (i : ι) : exp (t * f x) * (exp (-(t * (f x - g i x))) + t * (f x - g i x) - 1) =
        exp (t * g i x) - exp (t * f x) + (f x - g i x) * (t * exp (t * f x)) := by
      have h2 : exp (t * g i x) = exp (t * f x) * exp (-(t * (f x - g i x))) := by
        rw [← exp_add]
        ring_nf
      rw [h2]
      ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_right hx (mul_nonneg ht (exp_pos (t * f x)).le)
    linarith
  have h0 := hle.mono fun x hx ↦ (Finset.sum_nonneg fun i _ ↦ hnn i x).trans hx
  have h := entropy_exp_le_sum_lintegral (P := P) hf hg hgi hfe
  rw [← lintegral_finsetSum _ fun i _ ↦ by have := hg i; fun_prop] at h
  simp only [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hnn i _] at h
  rw [← hval]
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae h0)).1 (h.trans
    ((lintegral_mono_ae (hle.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)).trans_eq
      (ofReal_integral_eq_lintegral_ofReal hI h0).symm))

/-- **The log-Laplace transform inherits the self-bounding property** (Boucheron, Lugosi and
Massart, Exercise 12.7, for a general function `f`). Let `g i` be independent of the coordinate
`i`, and let `∑ i, (f - g i) ≤ f`. Then for `t ≥ 0` the functions `L = log 𝔼 exp (t f)` and
`L i = log 𝔼 exp (t g i)` satisfy `∑ i, (L - L i) ≤ L`. Neither `f ≥ g i` nor an upper bound for
`f - g i` is assumed. -/
theorem sum_cgf_sub_cgf_le_cgf (hf : Measurable f) (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i x y, g i (Function.update x i y) = g i x)
    (hfg : ∀ᵐ x ∂Measure.pi P, ∑ i, (f x - g i x) ≤ f x) (ht : 0 ≤ t)
    (hfe : Integrable (fun x ↦ f x * exp (t * f x)) (Measure.pi P))
    (hge : ∀ i, Integrable (fun x ↦ exp (t * g i x)) (Measure.pi P)) :
    ∑ i, (cgf f (Measure.pi P) t - cgf (g i) (Measure.pi P) t) ≤ cgf f (Measure.pi P) t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hF := integrable_exp_mul_of_integrable_mul_exp hf.aemeasurable t hfe
  have hM := mgf_pos hF
  -- Shift `g i` by a constant, so that it has the same exponential moment as `f`.
  set c : ι → ℝ := fun i ↦ cgf f (Measure.pi P) t - cgf (g i) (Measure.pi P) t with hc
  have hexp (i : ι) (x : ∀ i, α i) :
      exp (t * (g i x + c i / t)) = exp (t * g i x) * exp (c i) := by
    rw [← exp_add, mul_add, mul_div_cancel₀ _ ht.ne']
  have hgM (i : ι) : mgf (fun x ↦ g i x + c i / t) (Measure.pi P) t = mgf f (Measure.pi P) t := by
    simp only [mgf, hexp, integral_mul_const]
    change mgf (g i) (Measure.pi P) t * _ = _
    rw [hc, exp_sub, exp_cgf hF, exp_cgf (hge i)]
    rw [mul_div_cancel₀ _ (mgf_pos (hge i)).ne']
    rfl
  have hmul (x : ∀ i, α i) : (f x - (∑ i, c i) / t) * exp (t * f x) =
      f x * exp (t * f x) - (∑ i, c i) / t * exp (t * f x) := sub_mul _ _ _
  have h := entropy_exp_mul_le_sum_mgf_sub_mgf_add (P := P) hf (g := fun i x ↦ g i x + c i / t)
    (V := fun x ↦ f x - (∑ i, c i) / t) (fun i ↦ (hg i).add_const _)
    (fun i x y ↦ by rw [hgi]) (hfg.mono fun x hx ↦ ?_) ht.le hfe
    ((hfe.sub (hF.const_mul _)).congr (.of_forall fun x ↦ (hmul x).symm))
    (fun i ↦ by simpa only [hexp] using (hge i).mul_const _)
  · simp only [hgM, sub_self, Finset.sum_const_zero, zero_add, hmul, entropy_exp_mul_eq] at h
    rw [integral_sub hfe (hF.const_mul _), integral_const_mul] at h
    change _ ≤ t * (_ - _ * mgf f (Measure.pi P) t) at h
    rw [mul_sub, ← mul_assoc t, mul_div_cancel₀ _ ht.ne'] at h
    refine le_of_mul_le_mul_right ?_ hM
    rw [cgf]
    linarith
  · simp only [← sub_sub, Finset.sum_sub_distrib, ← Finset.sum_div] at hx ⊢
    linarith

/-- The same property for the exponential moments (Boucheron, Lugosi and Massart, Exercise 12.6):
`∑ i, (𝔼 exp (t f) - 𝔼 exp (t g i)) ≤ 𝔼 exp (t f) log 𝔼 exp (t f)`. -/
theorem sum_mgf_sub_mgf_le_mgf_mul_log (hf : Measurable f) (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i x y, g i (Function.update x i y) = g i x)
    (hfg : ∀ᵐ x ∂Measure.pi P, ∑ i, (f x - g i x) ≤ f x) (ht : 0 ≤ t)
    (hfe : Integrable (fun x ↦ f x * exp (t * f x)) (Measure.pi P))
    (hge : ∀ i, Integrable (fun x ↦ exp (t * g i x)) (Measure.pi P)) :
    ∑ i, (mgf f (Measure.pi P) t - mgf (g i) (Measure.pi P) t) ≤
      mgf f (Measure.pi P) t * log (mgf f (Measure.pi P) t) := by
  have h := mul_le_mul_of_nonneg_left (sum_cgf_sub_cgf_le_cgf hf hg hgi hfg ht hfe hge)
    (mgf_nonneg (X := f) (μ := Measure.pi P) (t := t))
  refine le_trans ?_ h
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases mgf_nonneg (X := f) (μ := Measure.pi P) (t := t).eq_or_lt with h0 | h0
  · simp [← h0, mgf_nonneg]
  have h1 := mgf_pos (hge i)
  have h2 := log_le_sub_one_of_pos (div_pos h1 h0)
  rw [log_div h1.ne' h0.ne', le_sub_iff_add_le, le_div_iff₀ h0] at h2
  simp only [cgf]
  linarith

end General

section Supremum

variable {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {T : Type*} [Nonempty T]

omit [∀ i, MeasurableSpace (β i)] [Nonempty T] in
/-- The supremum of the sums without the term `i` does not depend on the coordinate `i`. -/
theorem iSup_sum_erase_update (f : T → ∀ i, β i → ℝ) (i : ι) (x : ∀ i, β i) (y : β i) :
    ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (Function.update x i y j) =
      ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j) :=
  iSup_congr fun t ↦ Finset.univ.sum_erase_apply_update (f t) x y

omit [∀ i, MeasurableSpace (β i)] in
/-- The supremum of sums is self-bounding: the decreases of `⨆ t, ∑ j, a t j` when one of the terms
is left out add up to at most the supremum. The terms can have any sign. -/
theorem sum_iSup_sum_sub_iSup_sum_erase_le {a : T → ι → ℝ} {b : ι → ℝ}
    (ha : ∀ t i, a t i ≤ b i) :
    ∑ i, ((⨆ t, ∑ j, a t j) - ⨆ t, ∑ j ∈ Finset.univ.erase i, a t j) ≤ ⨆ t, ∑ j, a t j := by
  have hb (s : Finset ι) : BddAbove (range fun t ↦ ∑ j ∈ s, a t j) :=
    ⟨_, forall_mem_range.2 fun t ↦ Finset.sum_le_sum fun j _ ↦ ha t j⟩
  -- The sums without one term are at least as large as at the parameter `t`.
  have h (t : T) : ((Fintype.card ι : ℝ) - 1) * ∑ j, a t j ≤
      ∑ i, ⨆ t, ∑ j ∈ Finset.univ.erase i, a t j := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ ↦ le_ciSup (hb (.erase .univ i)) t)
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases isEmpty_or_nonempty ι with h0 | h0
  · simp
  · have h1 : (0 : ℝ) ≤ Fintype.card ι - 1 := sub_nonneg.2 (Nat.one_le_cast.2 Fintype.card_pos)
    have h2 := (Real.mul_iSup_of_nonneg h1 _).trans_le (ciSup_le h)
    linarith

/-- For independent `x i`, the log-Laplace transform of the supremum `Z = ⨆ t, ∑ j, f t j (x j)` and
those of the suprema `Z i` without the term `i` satisfy `∑ i, (L - L i) ≤ L`. The functions are
bounded above, and nothing is assumed about their means. -/
theorem sum_cgf_iSup_sum_sub_le_cgf [Countable T] {P : ∀ i, Measure (β i)}
    [∀ i, IsProbabilityMeasure (P i)] {f : T → ∀ i, β i → ℝ} (hfm : ∀ t i, Measurable (f t i))
    {b : ι → ℝ} (hle : ∀ i, ∀ᵐ x ∂P i, ∀ t, f t i x ≤ b i) {s : ℝ} (hs : 0 ≤ s) :
    ∑ i, (cgf (fun x ↦ ⨆ t, ∑ j, f t j (x j)) (Measure.pi P) s -
        cgf (fun x ↦ ⨆ t, ∑ j ∈ Finset.univ.erase i, f t j (x j)) (Measure.pi P) s) ≤
      cgf (fun x ↦ ⨆ t, ∑ j, f t j (x j)) (Measure.pi P) s := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have hm (u : Finset ι) : Measurable fun x : ∀ i, β i ↦ ⨆ t, ∑ j ∈ u, f t j (x j) :=
    .iSup fun t ↦ by have := hfm t; fun_prop
  have hae := Measure.ae_pi_of_ae hle
  have he (u : Finset ι) {r : ℝ} (hr : 0 ≤ r) :=
    integrable_exp_mul_iSup_sum (P := P) hfm hle u hr
  exact sum_cgf_sub_cgf_le_cgf (hm _) (fun i ↦ hm _) (iSup_sum_erase_update f)
    (hae.mono fun x hx ↦ sum_iSup_sum_sub_iSup_sum_erase_le fun t i ↦ hx i t) hs.le
    (integrable_iSup_sum_mul_exp hfm hle hs) fun i ↦ he _ hs.le

end Supremum

/-- **The log-Laplace transform of a supremum per summand is nonincreasing** (Boucheron, Lugosi and
Massart, Exercise 12.7): if `L n` is the log-Laplace transform of the supremum of the sums of `n`
independent terms with the same law, then `n L (n + 1) ≤ (n + 1) L n`. -/
theorem mul_cgf_iSup_sum_succ_le {β T : Type*} [MeasurableSpace β] [Nonempty T] [Countable T]
    {P : Measure β} [IsProbabilityMeasure P] {f : T → β → ℝ} (hfm : ∀ t, Measurable (f t)) {b : ℝ}
    (hle : ∀ᵐ x ∂P, ∀ t, f t x ≤ b) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    n * cgf (fun x : Fin (n + 1) → β ↦ ⨆ t, ∑ j, f t (x j)) (Measure.pi fun _ ↦ P) s ≤
      (n + 1) * cgf (fun x : Fin n → β ↦ ⨆ t, ∑ j, f t (x j)) (Measure.pi fun _ ↦ P) s := by
  have h := sum_cgf_iSup_sum_sub_le_cgf (P := fun _ : Fin (n + 1) ↦ P) (f := fun t _ ↦ f t)
    (fun t _ ↦ hfm t) (fun _ ↦ hle) hs
  have h1 (i : Fin (n + 1)) : cgf (fun x : Fin (n + 1) → β ↦
      ⨆ t, ∑ j ∈ Finset.univ.erase i, f t (x j)) (Measure.pi fun _ ↦ P) s =
      cgf (fun x : Fin n → β ↦ ⨆ t, ∑ j, f t (x j)) (Measure.pi fun _ ↦ P) s := by
    have hp : MeasurePreserving (fun x : Fin (n + 1) → β ↦ i.removeNth x)
        (Measure.pi fun _ ↦ P) (Measure.pi fun _ ↦ P) :=
      measurePreserving_snd.comp (measurePreserving_piFinSuccAbove (fun _ ↦ P) i)
    have hm : Measurable fun x : Fin n → β ↦ ⨆ t, ∑ j, f t (x j) := by fun_prop
    rw [cgf, cgf, ← hp.map_eq, mgf_map hp.measurable.aemeasurable
      (hm.const_mul s).exp.aestronglyMeasurable]
    congr 3 with x
    refine iSup_congr fun t ↦ ?_
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_succAbove _ i,
      add_sub_cancel_left]
    rfl
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  linarith

end ProbabilityTheory
