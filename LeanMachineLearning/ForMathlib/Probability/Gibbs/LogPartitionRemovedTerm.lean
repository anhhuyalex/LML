/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.CGFConvex
public import Mathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted

/-!
# Removing a non positive energy term from a Gibbs measure

If `e ≤ 0` is an energy term, the log-partition functions with and without it differ by at most
the Gibbs average of `|e|` (`abs_log_integral_exp_add_sub_log_integral_exp_le`). Applied with
`μ` the reference measure, `g` the remaining energy and `e` the energy of one clause, it bounds how
much the free energy of the diluted model changes when a clause is removed (Talagrand's
(6.189)-(6.190), the Efron-Stein step of Lemma 6.7.7); `abs_cgf_tilted_add_sub_cgf_tilted_le` is
the same bound for the cumulant-generating function of a bounded observable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ]

/-- **Removing a non positive energy term moves the log-partition function by at most its Gibbs
average.** If `ν = μ.tilted g` and `e ≤ 0` is integrable for `ν`, then
`|log ∫ exp (g + e) dμ - log ∫ exp g dμ| ≤ ∫ |e| dν` (Jensen, since
`log ∫ exp (g + e) dμ - log ∫ exp g dμ = log ∫ exp e dν ∈ [∫ e dν, 0]`). -/
theorem abs_log_integral_exp_add_sub_log_integral_exp_le {g e : α → ℝ}
    (hg : Integrable (fun a => exp (g a)) μ) (hgm : AEMeasurable g μ) (he0 : ∀ a, e a ≤ 0)
    (hem : AEMeasurable e μ) (hei : Integrable e (μ.tilted g)) :
    |Real.log (∫ a, exp (g a + e a) ∂μ) - Real.log (∫ a, exp (g a) ∂μ)| ≤
      ∫ a, |e a| ∂(μ.tilted g) := by
  have hZ : 0 < ∫ a, exp (g a) ∂μ := integral_exp_pos hg
  have hν : IsProbabilityMeasure (μ.tilted g) := isProbabilityMeasure_tilted hg
  have hge : Integrable (fun a => exp (g a + e a)) μ :=
    hg.mono' (hgm.add hem).exp.aestronglyMeasurable (ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.2 (by linarith [he0 a]))
  have hgep : 0 < ∫ a, exp (g a + e a) ∂μ := integral_exp_pos hge
  have hE : ∫ a, exp (e a) ∂(μ.tilted g) = (∫ a, exp (g a + e a) ∂μ) / ∫ a, exp (g a) ∂μ := by
    rw [integral_tilted]
    simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [exp_add]
  have hL : Real.log (∫ a, exp (g a + e a) ∂μ) - Real.log (∫ a, exp (g a) ∂μ) =
      Real.log (∫ a, exp (e a) ∂(μ.tilted g)) := by
    rw [hE, Real.log_div hgep.ne' hZ.ne']
  have hem' : AEMeasurable e (μ.tilted g) := hem.mono_ac (tilted_absolutelyContinuous _ _)
  have hint : Integrable (fun a => exp (1 * e a)) (μ.tilted g) :=
    Integrable.of_bound (hem'.const_mul 1).exp.aestronglyMeasurable 1 (ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      simpa using exp_le_one_iff.2 (he0 a))
  have hlow := mul_integral_le_cgf (μ := μ.tilted g) (X := e) hei hint
  simp only [one_mul] at hlow
  have hup : ∫ a, exp (e a) ∂(μ.tilted g) ≤ 1 := by
    have := integral_mono_of_nonneg (μ := μ.tilted g) (f := fun a => exp (e a))
      (g := fun _ => (1 : ℝ)) (ae_of_all _ fun a => (exp_pos (e a)).le)
      (integrable_const (1 : ℝ)) (ae_of_all _ fun a => by simpa using exp_le_one_iff.2 (he0 a))
    simpa using this
  have hpos : 0 < ∫ a, exp (e a) ∂(μ.tilted g) := integral_exp_pos (by simpa using hint)
  have hlog : Real.log (∫ a, exp (e a) ∂(μ.tilted g)) ≤ 0 := Real.log_nonpos hpos.le hup
  rw [hL, abs_of_nonpos hlog]
  have hc : cgf e (μ.tilted g) 1 = Real.log (∫ a, exp (e a) ∂(μ.tilted g)) := by
    simp [cgf, mgf]
  rw [hc] at hlow
  have : ∫ a, |e a| ∂(μ.tilted g) = -∫ a, e a ∂(μ.tilted g) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    exact abs_of_nonpos (he0 a)
  linarith


section Cgf

/-- The cumulant-generating function of `X` under a Gibbs measure is a difference of log-partition
functions: `cgf X (μ.tilted g) x = log ∫ exp (g + x X) dμ - log ∫ exp g dμ`. -/
theorem cgf_tilted_eq_log_integral_exp_sub {g X : α → ℝ} (hg : Integrable (fun a => exp (g a)) μ)
    {x : ℝ} (hgx : Integrable (fun a => exp (g a + x * X a)) μ) :
    cgf X (μ.tilted g) x =
      Real.log (∫ a, exp (g a + x * X a) ∂μ) - Real.log (∫ a, exp (g a) ∂μ) := by
  have hZ : 0 < ∫ a, exp (g a) ∂μ := integral_exp_pos hg
  have hE : ∫ a, exp (x * X a) ∂(μ.tilted g) = (∫ a, exp (g a + x * X a) ∂μ) /
      ∫ a, exp (g a) ∂μ := by
    rw [integral_tilted]
    simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [exp_add]
  have hnum : 0 < ∫ a, exp (g a + x * X a) ∂μ := integral_exp_pos hgx
  rw [cgf, mgf]
  rw [hE, Real.log_div hnum.ne' hZ.ne']

omit [NeZero μ] in
/-- A bounded observable keeps `exp (g + x X)` integrable when `exp g` is. -/
theorem integrable_exp_add_mul_of_abs_le {g X : α → ℝ} {C : ℝ}
    (hg : Integrable (fun a => exp (g a)) μ) (hgm : AEMeasurable g μ) (hXm : Measurable X)
    (hC : ∀ a, |X a| ≤ C) (x : ℝ) : Integrable (fun a => exp (g a + x * X a)) μ :=
  (hg.const_mul (exp (|x| * C))).mono'
    (hgm.add (hXm.aemeasurable.const_mul x)).exp.aestronglyMeasurable
    (ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (exp_pos _).le, exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.2 ((le_abs_self (x * X a)).trans
        (show |x * X a| ≤ |x| * C by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC a) (abs_nonneg x)))) (exp_pos _).le)

/-- **Removing a non positive energy term changes the free energy of `X` by at most the Gibbs
averages of `|e|`.** For `e ≤ 0` and a bounded `X`,
`|cgf X (μ.tilted (g + e)) x - cgf X (μ.tilted g) x| ≤
  ∫ |e| d(μ.tilted (g + x X)) + ∫ |e| d(μ.tilted g)`. -/
theorem abs_cgf_tilted_add_sub_cgf_tilted_le {g e X : α → ℝ} {C : ℝ}
    (hg : Integrable (fun a => exp (g a)) μ) (hgm : AEMeasurable g μ) (hXm : Measurable X)
    (hC : ∀ a, |X a| ≤ C) (he0 : ∀ a, e a ≤ 0) (hem : AEMeasurable e μ) {x : ℝ}
    (hei : Integrable e (μ.tilted g)) (heix : Integrable e (μ.tilted fun a => g a + x * X a)) :
    |cgf X (μ.tilted fun a => g a + e a) x - cgf X (μ.tilted g) x| ≤
      ∫ a, |e a| ∂(μ.tilted fun a => g a + x * X a) + ∫ a, |e a| ∂(μ.tilted g) := by
  have hgx := integrable_exp_add_mul_of_abs_le hg hgm hXm hC x
  have hge : Integrable (fun a => exp (g a + e a)) μ :=
    hg.mono' (hgm.add hem).exp.aestronglyMeasurable (ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.2 (by linarith [he0 a]))
  have hgex : Integrable (fun a => exp (g a + e a + x * X a)) μ :=
    hgx.mono' ((hgm.add hem).add (hXm.aemeasurable.const_mul x)).exp.aestronglyMeasurable
      (ae_of_all _ fun a => by
        rw [Real.norm_of_nonneg (exp_pos _).le]
        exact exp_le_exp.2 (by linarith [he0 a]))
  have h1 := cgf_tilted_eq_log_integral_exp_sub (X := X) hge (x := x) hgex
  have h2 := cgf_tilted_eq_log_integral_exp_sub (X := X) hg (x := x) hgx
  have A1 := abs_log_integral_exp_add_sub_log_integral_exp_le (μ := μ)
    (g := fun a => g a + x * X a) (e := e) hgx (hgm.add (hXm.aemeasurable.const_mul x)) he0 hem heix
  have A2 := abs_log_integral_exp_add_sub_log_integral_exp_le (μ := μ) hg hgm he0 hem hei
  have e1 : (fun a => exp (g a + e a + x * X a)) = fun a => exp (g a + x * X a + e a) := by
    funext a; ring_nf
  rw [e1] at h1
  rw [h1, h2]
  have : Real.log (∫ a, exp (g a + x * X a + e a) ∂μ) - Real.log (∫ a, exp (g a + e a) ∂μ) -
      (Real.log (∫ a, exp (g a + x * X a) ∂μ) - Real.log (∫ a, exp (g a) ∂μ)) =
      (Real.log (∫ a, exp (g a + x * X a + e a) ∂μ) - Real.log (∫ a, exp (g a + x * X a) ∂μ)) -
      (Real.log (∫ a, exp (g a + e a) ∂μ) - Real.log (∫ a, exp (g a) ∂μ)) := by ring
  rw [this]
  exact (abs_sub _ _).trans (add_le_add A1 A2)


/-- **Cauchy-Schwarz for a probability measure:** `(∫ |e|)² ≤ ∫ e²` when `e ∈ L²`. -/
theorem sq_integral_abs_le_integral_sq {ρ : Measure α} [IsProbabilityMeasure ρ] {e : α → ℝ}
    (he : MemLp e 2 ρ) : (∫ a, |e a| ∂ρ) ^ 2 ≤ ∫ a, e a ^ 2 ∂ρ := by
  have h := variance_nonneg |e| ρ
  rw [variance_eq_sub he.abs] at h
  simpa [sq_abs] using sub_nonneg.1 h

/-- **Squared version of the removal bound.** For `e ≤ 0` square integrable for the two Gibbs
measures,
`(cgf X (μ.tilted (g + e)) x - cgf X (μ.tilted g) x)² ≤
  2 (∫ e² d(μ.tilted (g + x X)) + ∫ e² d(μ.tilted g))`. -/
theorem sq_cgf_tilted_add_sub_cgf_tilted_le {g e X : α → ℝ} {C : ℝ}
    (hg : Integrable (fun a => exp (g a)) μ) (hgm : AEMeasurable g μ) (hXm : Measurable X)
    (hC : ∀ a, |X a| ≤ C) (he0 : ∀ a, e a ≤ 0) (hem : AEMeasurable e μ) {x : ℝ}
    (hei : MemLp e 2 (μ.tilted g)) (heix : MemLp e 2 (μ.tilted fun a => g a + x * X a)) :
    (cgf X (μ.tilted fun a => g a + e a) x - cgf X (μ.tilted g) x) ^ 2 ≤
      2 * ((∫ a, e a ^ 2 ∂(μ.tilted fun a => g a + x * X a)) + ∫ a, e a ^ 2 ∂(μ.tilted g)) := by
  have hgx := integrable_exp_add_mul_of_abs_le hg hgm hXm hC x
  have hp : IsProbabilityMeasure (μ.tilted g) := isProbabilityMeasure_tilted hg
  have hpx : IsProbabilityMeasure (μ.tilted fun a => g a + x * X a) :=
    isProbabilityMeasure_tilted hgx
  have h := abs_cgf_tilted_add_sub_cgf_tilted_le hg hgm hXm hC he0 hem
    (hei.integrable (by norm_num)) (heix.integrable (by norm_num))
  have ha := sq_integral_abs_le_integral_sq heix
  have hb := sq_integral_abs_le_integral_sq hei
  have hsq : (cgf X (μ.tilted fun a => g a + e a) x - cgf X (μ.tilted g) x) ^ 2 ≤
      (∫ a, |e a| ∂(μ.tilted fun a => g a + x * X a) + ∫ a, |e a| ∂(μ.tilted g)) ^ 2 :=
    sq_le_sq.2 (by
      have hs : 0 ≤ (∫ a, |e a| ∂(μ.tilted fun a => g a + x * X a)) + ∫ a, |e a| ∂(μ.tilted g) :=
        add_nonneg (integral_nonneg fun a => abs_nonneg _) (integral_nonneg fun a => abs_nonneg _)
      rw [abs_of_nonneg hs]
      exact h)
  nlinarith [sq_nonneg (∫ a, |e a| ∂(μ.tilted fun a => g a + x * X a) - ∫ a, |e a| ∂(μ.tilted g))]

end Cgf

section Bounded

/-- **The cumulant generating function of a bounded variable is bounded.** If `|X| ≤ C` and `μ` is
a probability measure, then `|cgf X μ t| ≤ |t| C`. -/
theorem abs_cgf_le_mul_of_abs_le {μ : Measure α} [IsProbabilityMeasure μ] {X : α → ℝ} {C : ℝ}
    (hX : AEMeasurable X μ) (hC : ∀ a, |X a| ≤ C) (t : ℝ) : |cgf X μ t| ≤ |t| * C := by
  have hbd : ∀ a, |t * X a| ≤ |t| * C := fun a => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC a) (abs_nonneg _)
  have hm : AEMeasurable (fun a => exp (t * X a)) μ := (hX.const_mul t).exp
  have hint : Integrable (fun a => exp (t * X a)) μ :=
    Integrable.of_bound hm.aestronglyMeasurable (exp (|t| * C)) (ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.2 ((le_abs_self _).trans (hbd a)))
  have hpos : 0 < mgf X μ t := mgf_pos' (NeZero.ne μ) hint
  have hup : mgf X μ t ≤ exp (|t| * C) := by
    have := integral_mono hint (integrable_const (exp (|t| * C))) fun a =>
      exp_le_exp.2 ((le_abs_self _).trans (hbd a))
    simpa [mgf] using this
  have hlo : exp (-(|t| * C)) ≤ mgf X μ t := by
    have := integral_mono (integrable_const (exp (-(|t| * C)))) hint fun a =>
      exp_le_exp.2 (by linarith [neg_abs_le (t * X a), hbd a])
    simpa [mgf] using this
  rw [cgf, abs_le]
  constructor
  · calc -(|t| * C) = Real.log (exp (-(|t| * C))) := (Real.log_exp _).symm
      _ ≤ _ := Real.log_le_log (exp_pos _) hlo
  · calc Real.log (mgf X μ t) ≤ Real.log (exp (|t| * C)) := Real.log_le_log hpos hup
      _ = _ := Real.log_exp _

end Bounded

end MeasureTheory
