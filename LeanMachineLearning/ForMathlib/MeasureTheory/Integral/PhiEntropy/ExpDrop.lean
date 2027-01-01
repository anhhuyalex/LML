/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.OneSidedCopy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Entropy.Convergence
import TauCeti.MeasureTheory.Integral.Entropy.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# The entropy of an exponential and the drops to an independent copy

Let `X'` be an independent copy of `X`, and let `d = (X - X')₊` be the drop. Then
`Ent (exp X) ≤ E[exp X (exp (-d) + d - 1)]`.
Since `exp (-d) + d - 1 ≤ d² / 2`, the entropy is at most `E[d² exp X] / 2`. The symmetrized
modified logarithmic Sobolev inequality `TauCeti.entropy_exp_le_sum_lintegral_tau` has
`d (1 - exp (-d))` in place of `exp (-d) + d - 1`, and gives the bound `E[d² exp X]`. The factor two
is lost there because the two differences `X - X'` and `X' - X` are estimated together.

For a function of independent coordinates, the entropy is at most the sum over the coordinates of
the bounds with one coordinate resampled. By exchanging the coordinate with its copy, the drops of
`f` can be replaced by the rises `r = (f (update x i y) - f x)₊`, with the function
`exp r (r - 1) + 1` instead.

## Main results

* `MeasureTheory.ofReal_entropy_exp_le_lintegral_drop`: the inequality for one random variable.
* `MeasureTheory.ofReal_entropy_exp_pi_le_sum_lintegral_drop`: for independent coordinates.
* `MeasureTheory.ofReal_entropy_exp_pi_le_sum_lintegral_rise`: the same with the rises.

The inequality sharpens Theorem 6.15 of S. Boucheron, G. Lugosi and P. Massart, *Concentration
Inequalities*, Oxford University Press (2013).
-/

public section

open Set Filter Real Function
open scoped Topology ENNReal

namespace MeasureTheory

/-- The function of the drop is nonnegative, and it vanishes unless `y < x`. -/
private theorem exp_mul_drop_nonneg (x y : ℝ) :
    0 ≤ exp x * (exp (-max (x - y) 0) + max (x - y) 0 - 1) :=
  mul_nonneg (exp_pos x).le (by linarith [add_one_le_exp (-max (x - y) 0)])

/-- The bound decreases if the larger point decreases and the smaller point increases. -/
private theorem exp_mul_drop_le {x y x' y' : ℝ} (hx : y' < x' → x' ≤ x) (hy : y' < x' → y ≤ y') :
    exp x' * (exp (-max (x' - y') 0) + max (x' - y') 0 - 1) ≤
      exp x * (exp (-max (x - y) 0) + max (x - y) 0 - 1) := by
  rcases le_or_gt x' y' with h | h
  · rw [max_eq_right (sub_nonpos.2 h)]
    simpa using exp_mul_drop_nonneg x y
  have hy := hy h
  have hx := hx h
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  have h1 (a b : ℝ) : exp a * (exp (-(a - b)) + (a - b) - 1) = exp a * (a - b - 1) + exp b := by
    have : exp a * exp (-(a - b)) = exp b := by rw [← exp_add]; ring_nf
    linear_combination this
  rw [h1, h1]
  -- Move the larger point, then the smaller one.
  have h2 : exp x' * (x' - y' - 1) ≤ exp x * (x - y' - 1) := by
    have h3 : exp x = exp x' * exp (x - x') := by rw [← exp_add]; ring_nf
    have h4 : 1 ≤ exp (x - x') * (1 + (x - x')) ∧ 1 ≤ exp (x - x') :=
      ⟨by nlinarith [one_le_exp (sub_nonneg.2 hx)], one_le_exp (sub_nonneg.2 hx)⟩
    have h5 : exp (x - x') * (1 - (x - x')) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (add_one_le_exp (-(x - x'))) (exp_pos (x - x')).le
      rw [← exp_add] at this
      simpa [add_comm, sub_eq_add_neg] using this
    rw [h3, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos x').le
    nlinarith [mul_nonneg (sub_nonneg.2 h4.2) (sub_nonneg.2 h.le)]
  have h6 : exp y' - exp y ≤ exp x * (y' - y) := by
    have h7 : exp y' * (1 - (y' - y)) ≤ exp y := by
      have := mul_le_mul_of_nonneg_left (add_one_le_exp (y - y')) (exp_pos y').le
      rw [← exp_add, add_sub_cancel] at this
      linarith
    have h8 := mul_le_mul_of_nonneg_right (exp_le_exp.2 (h.le.trans hx)) (sub_nonneg.2 hy)
    linarith
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}

/-- The inequality for a bounded random variable. -/
private theorem ofReal_entropy_exp_le_lintegral_drop_of_mem_Icc (hX : AEMeasurable X μ) {a b : ℝ}
    (hab : ∀ ω, X ω ∈ Icc a b) :
    ENNReal.ofReal (μ.entropy fun ω ↦ exp (X ω)) ≤ ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal
      (exp (X ω) * (exp (-max (X ω - X ω') 0) + max (X ω - X ω') 0 - 1)) ∂μ ∂μ := by
  have hpos {x : ℝ} (hx : x ∈ Icc (exp a) (exp b)) : 0 < x := (exp_pos a).trans_le hx.1
  have h := phiEntropy_le_integral_sub_max (Φ := fun x ↦ x * log x) (ψ := fun x ↦ log x + 1)
    (a := exp a) (T := exp b) hX.exp
    (.of_forall fun ω ↦ ⟨exp_le_exp.2 (hab ω).1, exp_le_exp.2 (hab ω).2⟩)
    (fun x hx ↦ (hasDerivAt_mul_log (hpos hx).ne').hasDerivWithinAt)
    ((continuousOn_log.mono fun x hx ↦ (hpos hx).ne').add continuousOn_const)
    ((strictConcaveOn_log_Ioi.concaveOn.subset (fun x hx ↦ hpos hx) (convex_Icc _ _)).add_const 1)
  have hD (x y : ℝ) : max (exp x) (exp y) * log (max (exp x) (exp y)) - exp y * log (exp y) -
      (log (exp y) + 1) * (max (exp x) (exp y) - exp y) =
      exp x * (exp (-max (x - y) 0) + max (x - y) 0 - 1) := by
    rcases le_total x y with hxy | hxy
    · rw [max_eq_right (exp_le_exp.2 hxy), max_eq_right (sub_nonpos.2 hxy)]
      simp
    · rw [max_eq_left (exp_le_exp.2 hxy), max_eq_left (sub_nonneg.2 hxy), log_exp, log_exp]
      have : exp x * exp (-(x - y)) = exp y := by rw [← exp_add]; ring_nf
      linear_combination -this
  simp only [phiEntropy_mul_log, hD] at h
  have h1 : AEMeasurable (fun p : Ω × Ω ↦ X p.1) (μ.prod μ) := hX.comp_fst
  have h2 : AEMeasurable (fun p : Ω × Ω ↦ X p.2) (μ.prod μ) := hX.comp_snd
  have hm : AEMeasurable (fun p : Ω × Ω ↦ exp (X p.1) *
      (exp (-max (X p.1 - X p.2) 0) + max (X p.1 - X p.2) 0 - 1)) (μ.prod μ) := by
    fun_prop
  rw [← lintegral_prod _ hm.ennreal_ofReal]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  by_cases hint : Integrable (fun p : Ω × Ω ↦ exp (X p.1) *
      (exp (-max (X p.1 - X p.2) 0) + max (X p.1 - X p.2) 0 - 1)) (μ.prod μ)
  · rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun p ↦ exp_mul_drop_nonneg _ _)]
  · simp [integral_undef hint]

/-- The truncation to `[-c, c]` decreases the function of the drop. -/
private theorem exp_mul_drop_clamp_le {c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    exp (max (-c) (min x c)) * (exp (-max (max (-c) (min x c) - max (-c) (min y c)) 0) +
      max (max (-c) (min x c) - max (-c) (min y c)) 0 - 1) ≤
    exp x * (exp (-max (x - y) 0) + max (x - y) 0 - 1) :=
  exp_mul_drop_le (fun _ ↦ by grind) fun _ ↦ by grind

/-- **The entropy of an exponential and the drops to an independent copy.** If `exp X` is
integrable, then `Ent (exp X) ≤ E[exp X (exp (-d) + d - 1)]` for the drop `d = (X - X')₊` to an
independent copy `X'`. The right side may be infinite. -/
theorem ofReal_entropy_exp_le_lintegral_drop (hX : AEMeasurable X μ)
    (hi : Integrable (fun ω ↦ exp (X ω)) μ) :
    ENNReal.ofReal (μ.entropy fun ω ↦ exp (X ω)) ≤ ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal
      (exp (X ω) * (exp (-max (X ω - X ω') 0) + max (X ω - X ω') 0 - 1)) ∂μ ∂μ := by
  set R := ∫⁻ ω, ∫⁻ ω', ENNReal.ofReal
      (exp (X ω) * (exp (-max (X ω - X ω') 0) + max (X ω - X ω') 0 - 1)) ∂μ ∂μ
  rcases eq_or_ne R ∞ with hR | hR
  · rw [hR]
    exact le_top
  -- Truncate `X` to `[-n, n]`. This decreases the right side.
  set Y : ℕ → Ω → ℝ := fun n ω ↦ max (-n) (min (X ω) n)
  have hY (n : ℕ) : AEMeasurable (Y n) μ := aemeasurable_const.max (hX.min aemeasurable_const)
  have hYmem (n : ℕ) (ω : Ω) : Y n ω ∈ Icc (-n : ℝ) n :=
    ⟨le_max_left _ _, max_le (by linarith [n.cast_nonneg (α := ℝ)]) (min_le_right _ _)⟩
  have hYlim (ω : Ω) : ∀ᶠ n : ℕ in atTop, Y n ω = X ω := by
    filter_upwards [eventually_ge_atTop ⌈|X ω|⌉₊] with n hn
    have h := abs_le.1 (Nat.ceil_le.1 hn)
    simp only [Y, min_eq_left h.2, max_eq_right h.1]
  have hYR (n : ℕ) : μ.entropy (fun ω ↦ exp (Y n ω)) ≤ R.toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal hR).1 ?_
    refine (ofReal_entropy_exp_le_lintegral_drop_of_mem_Icc (hY n) (hYmem n)).trans ?_
    refine lintegral_mono fun ω ↦ lintegral_mono fun ω' ↦ ENNReal.ofReal_le_ofReal ?_
    exact exp_mul_drop_clamp_le n.cast_nonneg _ _
  -- Pass to the limit with Fatou's lemma.
  have hYi (n : ℕ) : Integrable (fun ω ↦ exp (Y n ω) * log (exp (Y n ω))) μ := by
    have hc : Continuous fun x : ℝ ↦ exp x * log (exp x) := by
      simp only [log_exp]
      fun_prop
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.continuousOn (s := Icc (-n : ℝ) n))
    exact .of_bound (C := C) (hc.measurable.comp_aemeasurable (hY n)).aestronglyMeasurable
      (.of_forall fun ω ↦ hC _ (hYmem n ω))
  refine ENNReal.ofReal_le_of_le_toReal
    (Measure.integrable_mul_log_and_entropy_le_of_tendsto_ae μ (l := atTop)
      (F := fun n ω ↦ exp (Y n ω)) (B := fun _ ↦ R.toReal) (.of_forall hYi)
      (.of_forall fun n ↦ .of_forall fun ω ↦ (exp_pos _).le)
      (.of_forall fun ω ↦
        tendsto_const_nhds.congr' ((hYlim ω).mono fun n hn ↦ by simp only [hn])) ?_
      (Frequently.of_forall hYR) tendsto_const_nhds).2
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ exp (X ω) + 1)
    (fun n ↦ (hY n).exp.aestronglyMeasurable) (hi.add (integrable_const 1)) (fun n ↦ ?_)
    (.of_forall fun ω ↦ tendsto_const_nhds.congr' ((hYlim ω).mono fun n hn ↦ by simp only [hn]))
  refine .of_forall fun ω ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  rcases le_total (min (X ω) n) (-n) with h | h
  · rw [show Y n ω = -n from max_eq_left h]
    linarith [exp_pos (X ω), exp_le_one_iff.2 (neg_nonpos.2 (n.cast_nonneg (α := ℝ)))]
  · rw [show Y n ω = min (X ω) n from max_eq_right h]
    linarith [exp_le_exp.2 (min_le_left (X ω) (n : ℝ))]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {f : (∀ i, α i) → ℝ}

/-- **The entropy of an exponential and the drops under resampling.** Let `f` be a function of
independent coordinates with `f exp f` integrable. The entropy of `exp f` is at most the sum over
the coordinates of `E[exp f (exp (-d) + d - 1)]`, where `d = (f x - f (update x i y))₊` is the drop
when the coordinate `i` is replaced by an independent copy `y`. -/
theorem ofReal_entropy_exp_pi_le_sum_lintegral_drop (hf : Measurable f)
    (hi : Integrable (fun x ↦ f x * exp (f x)) (Measure.pi P)) :
    ENNReal.ofReal ((Measure.pi P).entropy fun x ↦ exp (f x)) ≤
      ∑ i, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (f x) * (exp (-max (f x - f (update x i y)) 0) +
        max (f x - f (update x i y)) 0 - 1)) ∂P i ∂Measure.pi P := by
  have hlog : Integrable (fun x ↦ exp (f x) * log (exp (f x))) (Measure.pi P) :=
    hi.congr (.of_forall fun x ↦ by simp only [log_exp, mul_comm (f x)])
  have hm : AEStronglyMeasurable (fun x ↦ exp (f x)) (Measure.pi P) := hf.exp.aestronglyMeasurable
  have hexp := hm.integrable_of_integrable_mul_log hlog
  refine (TauCeti.entropy_pi_le P (.of_forall fun x ↦ (exp_pos _).le) hm hlog).trans
    (Finset.sum_le_sum fun i _ ↦ ?_)
  have hu : Measurable fun q : (∀ j, α j) × α i ↦ f (update q.1 i q.2) := hf.comp measurable_update'
  rw [← TauCeti.lintegral_pi_update P (g := fun x ↦ ∫⁻ y, ENNReal.ofReal (exp (f x) *
    (exp (-max (f x - f (update x i y)) 0) + max (f x - f (update x i y)) 0 - 1)) ∂P i)
    (Measurable.lintegral_prod_right (by fun_prop)) i]
  refine lintegral_mono_ae ?_
  filter_upwards [TauCeti.ae_memLp_pi_update P i (memLp_one_iff_integrable.2 hexp)] with x hx
  rw [TauCeti.entropyAlong_def]
  simp only [update_idem]
  exact ofReal_entropy_exp_le_lintegral_drop (hf.comp (measurable_update x)).aemeasurable
    (memLp_one_iff_integrable.1 hx)

/-- **The entropy of an exponential and the rises under resampling.** Let `f` be a function of
independent coordinates with `f exp f` integrable. The entropy of `exp f` is at most the sum over
the coordinates of `E[exp f (exp r (r - 1) + 1)]`, where `r = (f (update x i y) - f x)₊` is the rise
when the coordinate `i` is replaced by an independent copy `y`. -/
theorem ofReal_entropy_exp_pi_le_sum_lintegral_rise (hf : Measurable f)
    (hi : Integrable (fun x ↦ f x * exp (f x)) (Measure.pi P)) :
    ENNReal.ofReal ((Measure.pi P).entropy fun x ↦ exp (f x)) ≤
      ∑ i, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (exp (f x) * (exp (max (f (update x i y) - f x) 0) *
        (max (f (update x i y) - f x) 0 - 1) + 1)) ∂P i ∂Measure.pi P := by
  refine (ofReal_entropy_exp_pi_le_sum_lintegral_drop hf hi).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hu : Measurable fun q : (∀ j, α j) × α i ↦ f (update q.1 i q.2) := hf.comp measurable_update'
  rw [← TauCeti.lintegral_lintegral_update_eval_swap P i (by
    simp only [uncurry_def]
    fun_prop)]
  refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
  simp only [update_idem, update_eq_self]
  congr 1
  rcases le_total (f (update x i y)) (f x) with h | h
  · rw [max_eq_right (sub_nonpos.2 h)]
    simp
  · rw [max_eq_left (sub_nonneg.2 h)]
    have h1 : exp (f (update x i y)) = exp (f x) * exp (f (update x i y) - f x) := by
      rw [← exp_add, add_sub_cancel]
    have h2 : exp (f (update x i y) - f x) * exp (-(f (update x i y) - f x)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    rw [h1]
    linear_combination exp (f x) * h2

end MeasureTheory
