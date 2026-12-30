/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.Basic
public import TauCeti.Analysis.SpecialFunctions.Log.Bennett
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.HerbstComparison
import LeanMachineLearning.ForMathlib.Probability.Moments.HerbstIteration
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Concentration.EntropyMethod.ModifiedLogSobolev
import TauCeti.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Moments.Poisson.Chernoff

/-!
# Upper tails under a bound for the possible increments

Let `f` be a function of independent coordinates, and let `g i ≥ f` be functions that do not depend
on the coordinate `i`, for example the supremum of `f` over this coordinate. So `g i - f` bounds the
increase of `f` if only the coordinate `i` changes. If these increments are at most `b` and the sum
of their squares is at most `v`, then `f` has the upper tail of Bennett's inequality with the
variance `v`. The assumption does not control the possible decrease of `f`.

If instead `g i ≤ f`, then the upper tail is sub-Gaussian without a bound for the increments. This
is `TauCeti.hasSubgammaMGF_of_sum_sq_le`.

## Main results

* `ProbabilityTheory.entropy_exp_pi_le_of_sum_sq_sub_le_of_le_add`: the bound for the entropy.
* `ProbabilityTheory.integrable_and_mgf_sub_integral_pi_le_of_sum_sq_sub_le`: the exponential
  moments.
* `ProbabilityTheory.measureReal_integral_add_le_bennett_of_sum_sq_sub_le` and
  `ProbabilityTheory.measureReal_integral_add_le_bernstein_of_sum_sq_sub_le`: the tail bounds.

## References

* A. Maurer, *Concentration inequalities for functions of independent variables*, Random Structures
  Algorithms 29 (2006), 121–138.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 6.9.
-/

public section

open MeasureTheory Real Set Filter Function
open scoped Topology

namespace ProbabilityTheory

/-- For `0 ≤ u ≤ b` and `t ≥ 0`, the function `φ x = exp x - x - 1` satisfies
`φ (t u) ≤ (u / b)² φ (b t)`. -/
private theorem exp_mul_sub_sub_one_le {b u t : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (hub : u ≤ b)
    (ht : 0 ≤ t) : exp (t * u) - t * u - 1 ≤ u ^ 2 * ((exp (b * t) - b * t - 1) / b ^ 2) := by
  rcases hu.eq_or_lt with rfl | hu
  · simp
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have h := monotoneOn_exp_sub_sub_one_div_sq (a := t * u) (b := b * t)
    (by simp [ht.ne', hu.ne']) (by simp [ht.ne', hb.ne'])
    ((mul_le_mul_of_nonneg_left hub ht.le).trans_eq (mul_comm _ _))
  rw [div_le_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  field_simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {P : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (P i)] {f V : (∀ i, α i) → ℝ}
  {g : ι → (∀ i, α i) → ℝ} {b v t : ℝ}

/-- **The entropy under a bound for the possible increments.** Let `f ≤ g i ≤ f + b`, where `g i`
does not depend on the coordinate `i`, and let `∑ i, (g i - f)² ≤ V`. Then
`Ent (exp (t f)) ≤ (exp (b t) - b t - 1) / b² E[V exp (t f)]` for `t ≥ 0`. -/
theorem entropy_exp_pi_le_of_sum_sq_sub_le_of_le_add (hf : Measurable f)
    (hg : ∀ i, Measurable (g i)) (hgi : ∀ i x y, g i (update x i y) = g i x) (hb : 0 < b)
    (h : ∀ᵐ x ∂Measure.pi P, ∀ i, g i x ∈ Icc (f x) (f x + b))
    (hV : ∀ᵐ x ∂Measure.pi P, ∑ i, (g i x - f x) ^ 2 ≤ V x) (ht : 0 ≤ t)
    (hfe : Integrable (fun x ↦ f x * exp (t * f x)) (Measure.pi P))
    (hVe : Integrable (fun x ↦ V x * exp (t * f x)) (Measure.pi P)) :
    (Measure.pi P).entropy (fun x ↦ exp (t * f x)) ≤
      (exp (b * t) - b * t - 1) / b ^ 2 * ∫ x, V x * exp (t * f x) ∂Measure.pi P := by
  set c := (exp (b * t) - b * t - 1) / b ^ 2
  have hc : 0 ≤ c := div_nonneg (by linarith [add_one_le_exp (b * t)]) (sq_nonneg b)
  have hV0 : 0 ≤ᵐ[Measure.pi P] fun x ↦ c * (V x * exp (t * f x)) := hV.mono fun x hx ↦
    mul_nonneg hc (mul_nonneg ((Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans hx) (exp_pos _).le)
  rw [← integral_const_mul, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hV0),
    ofReal_integral_eq_lintegral_ofReal (hVe.const_mul _) hV0]
  refine (TauCeti.entropy_exp_le_sum_lintegral hf hg hgi hfe).trans ?_
  rw [← lintegral_finsetSum _ fun i _ ↦ by fun_prop]
  refine lintegral_mono_ae ?_
  filter_upwards [h, hV] with x hx hVx
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg (exp_pos _).le (by linarith [add_one_le_exp (-(t * (f x - g i x)))])]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ i, exp (t * f x) * (exp (-(t * (f x - g i x))) + t * (f x - g i x) - 1)
      ≤ ∑ i, exp (t * f x) * ((g i x - f x) ^ 2 * c) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        have h1 := exp_mul_sub_sub_one_le hb (sub_nonneg.2 (hx i).1)
          (sub_le_iff_le_add'.2 (hx i).2) ht
        rw [← mul_neg, neg_sub]
        linarith
    _ = exp (t * f x) * ((∑ i, (g i x - f x) ^ 2) * c) := by rw [Finset.sum_mul, Finset.mul_sum]
    _ ≤ exp (t * f x) * (V x * c) := by gcongr
    _ = c * (V x * exp (t * f x)) := by ring

/-- The bound for the cumulant generating function of a function that is bounded above. -/
private theorem cgf_pi_le_of_sum_sq_sub_le_of_le (hf : Measurable f) (hg : ∀ i, Measurable (g i))
    (hgi : ∀ i x y, g i (update x i y) = g i x) (hb : 0 < b)
    (h : ∀ᵐ x ∂Measure.pi P, ∀ i, g i x ∈ Icc (f x) (f x + b))
    (hv : ∀ᵐ x ∂Measure.pi P, ∑ i, (g i x - f x) ^ 2 ≤ v) (hfi : Integrable f (Measure.pi P))
    {M : ℝ} (hM : ∀ x, f x ≤ M) (ht : 0 ≤ t) :
    cgf f (Measure.pi P) t ≤
      t * ∫ x, f x ∂Measure.pi P + v / b ^ 2 * (exp (b * t) - b * t - 1) := by
  obtain ⟨x, hx⟩ := hv.exists
  have hv0 : 0 ≤ v := (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans hx
  have hi (s : ℝ) (hs : 0 ≤ s) : Integrable (fun x ↦ exp (s * f x)) (Measure.pi P) :=
    integrable_exp_mul_of_le s M hs hf.aemeasurable (ae_of_all _ hM)
  refine cgf_le_of_entropy_le_mul_exp_sub hfi ht (hi t ht) (by positivity) hb.le fun s hs ↦ ?_
  have hs' : s ∈ interior (integrableExpSet f (Measure.pi P)) :=
    interior_mono (s := Ioi 0) (fun r hr ↦ hi r (mem_Ioi.1 hr).le)
      (by rw [isOpen_Ioi.interior_eq]; exact hs.1)
  refine (entropy_exp_pi_le_of_sum_sq_sub_le_of_le_add (V := fun _ ↦ v) hf hg hgi hb h hv hs.1.le
    (by simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hs' 1)
    ((hi s hs.1.le).const_mul v)).trans_eq ?_
  rw [integral_const_mul, mgf]
  ring

/-- **The exponential moments under a bound for the possible increments** (Boucheron, Lugosi and
Massart, Theorem 6.9, for `b = 1`). Let `f ≤ g i ≤ f + b`, where `g i` does not depend on the
coordinate `i`, and let `∑ i, (g i - f)² ≤ v`. Then, for `t ≥ 0`,
`E exp (t (f - E f)) ≤ exp (v / b² (exp (b t) - b t - 1))`. -/
theorem integrable_and_mgf_sub_integral_pi_le_of_sum_sq_sub_le (hf : Measurable f)
    (hg : ∀ i, Measurable (g i)) (hgi : ∀ i x y, g i (update x i y) = g i x) (hb : 0 < b)
    (h : ∀ᵐ x ∂Measure.pi P, ∀ i, g i x ∈ Icc (f x) (f x + b))
    (hv : ∀ᵐ x ∂Measure.pi P, ∑ i, (g i x - f x) ^ 2 ≤ v) (ht : 0 ≤ t) :
    Integrable (fun x ↦ exp (t * (f x - ∫ y, f y ∂Measure.pi P))) (Measure.pi P) ∧
      mgf (fun x ↦ f x - ∫ y, f y ∂Measure.pi P) (Measure.pi P) t ≤
        exp (v / b ^ 2 * (exp (b * t) - b * t - 1)) := by
  have hfi : Integrable f (Measure.pi P) := by
    refine integrable_neg_iff.1 ((memLp_and_variance_pi_le_integral_of_sum_sq_sub_le (f := -f)
      (a := fun i x ↦ -g i x) (V := fun _ ↦ v) hf.neg (integrable_const _)
      (fun i x y ↦ by simp only [hgi]) (h.mono fun x hx i ↦ neg_le_neg (hx i).1)
      (hv.mono fun x hx ↦ ?_)).1.integrable one_le_two)
    simpa only [Pi.neg_apply, sub_neg_eq_add, neg_add_eq_sub] using hx
  -- The truncations `min f n` satisfy the same assumptions.
  have hfn (n : ℕ) : Integrable (fun x ↦ min (f x) n) (Measure.pi P) :=
    hfi.inf (integrable_const _)
  have hexp (n : ℕ) (a : ℝ) :
      Integrable (fun x ↦ exp (t * (min (f x) n - a))) (Measure.pi P) :=
    (integrable_exp_mul_of_le t (n - a) ht
      ((hf.min measurable_const).sub_const a).aemeasurable
      (ae_of_all _ fun x ↦ sub_le_sub_right (min_le_right _ _) a))
  refine integrable_and_integral_exp_le_of_ae_tendsto (l := atTop)
    (Y := fun (n : ℕ) x ↦ t * (min (f x) n - ∫ y, f y ∂Measure.pi P)) (fun n ↦ hexp n _)
    (ae_of_all _ fun x ↦ ?_) fun n ↦ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈f x⌉₊] with n hn
    rw [min_eq_left ((Nat.le_ceil _).trans (Nat.cast_le.2 hn))]
  have hcgf := cgf_pi_le_of_sum_sq_sub_le_of_le (f := fun x ↦ min (f x) n)
    (g := fun i x ↦ min (g i x) n) (v := v) (hf.min measurable_const)
    (fun i ↦ (hg i).min measurable_const) (fun i x y ↦ by simp only [hgi]) hb
    (h.mono fun x hx i ↦ ⟨min_le_min_right _ (hx i).1, ?_⟩) (hv.mono fun x hx ↦ ?_) (hfn n)
    (fun x ↦ min_le_right _ _) ht
  · have hm : ∫ x, min (f x) n ∂Measure.pi P ≤ ∫ x, f x ∂Measure.pi P :=
      integral_mono (hfn n) hfi fun x ↦ min_le_left _ _
    have h1 : ∫ x, exp (t * (min (f x) n - ∫ y, f y ∂Measure.pi P)) ∂Measure.pi P =
        mgf (fun x ↦ min (f x) n) (Measure.pi P) t * exp (-(t * ∫ y, f y ∂Measure.pi P)) := by
      simp only [mgf, ← integral_mul_const, ← exp_add, sub_eq_add_neg, mul_add, mul_neg]
    rw [h1, ← exp_cgf (by simpa using hexp n 0), ← exp_add]
    refine exp_le_exp.2 ?_
    linarith [mul_le_mul_of_nonneg_left hm ht]
  · rw [← min_add_add_right]
    exact min_le_min (hx i).2 (le_add_of_nonneg_right hb.le)
  · refine (Finset.sum_le_sum fun i _ ↦ sq_le_sq.2 ?_).trans hx
    exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

/-- **The upper tail under a bound for the possible increments, Bennett's form** (Boucheron, Lugosi
and Massart, Theorem 6.9, for `b = 1`). -/
theorem measureReal_integral_add_le_bennett_of_sum_sq_sub_le (hf : Measurable f)
    (hg : ∀ i, Measurable (g i)) (hgi : ∀ i x y, g i (update x i y) = g i x) (hb : 0 < b)
    (h : ∀ᵐ x ∂Measure.pi P, ∀ i, g i x ∈ Icc (f x) (f x + b))
    (hv : ∀ᵐ x ∂Measure.pi P, ∑ i, (g i x - f x) ^ 2 ≤ v) (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∫ y, f y ∂Measure.pi P + t ≤ f x} ≤
      exp (-(v / b ^ 2 * bennettH (b * t / v))) := by
  have hm (s : ℝ) (hs : 0 ≤ s) := integrable_and_mgf_sub_integral_pi_le_of_sum_sq_sub_le hf hg hgi
    hb h hv (div_nonneg hs hb.le)
  have hs (s x : ℝ) : s * (x / b) = s / b * x := by ring
  have key := TauCeti.Probability.measureReal_ge_le_exp_neg_mul_bennettH_of_mgf_le
    (X := fun x ↦ (f x - ∫ y, f y ∂Measure.pi P) / b) (m := v / b ^ 2) (div_nonneg ht hb.le)
    (fun s hs0 ↦ by simpa only [hs] using (hm s hs0).1) fun s hs0 ↦ by
      have h1 := (hm s hs0).2
      rw [mul_div_cancel₀ _ hb.ne'] at h1
      simpa only [mgf, hs] using h1
  have ht' : t / b / (v / b ^ 2) = b * t / v := by field_simp
  rw [ht'] at key
  simpa only [div_le_div_iff_of_pos_right hb, le_sub_iff_add_le'] using key

/-- **The upper tail under a bound for the possible increments, Bernstein's form** (Boucheron,
Lugosi and Massart, Theorem 6.9, for `b = 1`). -/
theorem measureReal_integral_add_le_bernstein_of_sum_sq_sub_le (hf : Measurable f)
    (hg : ∀ i, Measurable (g i)) (hgi : ∀ i x y, g i (update x i y) = g i x) (hb : 0 < b)
    (h : ∀ᵐ x ∂Measure.pi P, ∀ i, g i x ∈ Icc (f x) (f x + b))
    (hv : ∀ᵐ x ∂Measure.pi P, ∑ i, (g i x - f x) ^ 2 ≤ v) (ht : 0 ≤ t) :
    (Measure.pi P).real {x | ∫ y, f y ∂Measure.pi P + t ≤ f x} ≤
      exp (-(t ^ 2 / (2 * (v + b * t / 3)))) := by
  obtain ⟨x, hx⟩ := hv.exists
  have hv0 : 0 ≤ v := (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans hx
  rcases ht.eq_or_lt with rfl | ht0
  · simp
  -- The bound holds for every `w > v` in place of `v`.
  have hlim : ContinuousAt (fun w ↦ exp (-(t ^ 2 / (2 * (w + b * t / 3))))) v := by
    have : 2 * (v + b * t / 3) ≠ 0 := by positivity
    fun_prop (disch := assumption)
  refine ge_of_tendsto (hlim.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi v))) ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : v < w)
  have hw0 := hv0.trans_lt hw
  refine (measureReal_integral_add_le_bennett_of_sum_sq_sub_le hf hg hgi hb h
    (hv.mono fun x hx ↦ hx.trans hw.le) ht).trans (exp_le_exp.2 (neg_le_neg ?_))
  have hu : 0 ≤ b * t / w := by positivity
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_left (sq_div_le_bennettH (by linarith))
    (by positivity : 0 ≤ w / b ^ 2))
  field_simp

end ProbabilityTheory
