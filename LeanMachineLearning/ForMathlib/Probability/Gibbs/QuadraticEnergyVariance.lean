/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import LeanMachineLearning.ForMathlib.Algebra.Order.Clamp
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionVariance
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.MatrixNormMoment
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The variance of the free energy of a quadratic energy

Let `x` be a random matrix with independent bounded entries, and let `v a` be a vector for every
configuration `a`. The energy of `a` is `w a + ‖x v(a)‖² / 2`. The energies of the Hopfield model
and of a restricted Boltzmann machine with Gaussian hidden units have this form. The energy is
quadratic in the entries, and one row of `x` can change the free energy by an amount of the order of
the number of columns. But one entry changes it only a little: if the entry `(k, i)` is replaced,
then the energy decreases by at most `2 R |(x v)_k| |v_i|`. The sum of the squares of these numbers
is at most `4 R² ‖v‖² ‖x v‖² ≤ 4 R² ‖v‖⁴ ‖x‖²`.

## Main results

* `ProbabilityTheory.memLp_and_variance_log_integral_exp_quadratic_le`: if `|x k i| ≤ R` and
  `‖v a‖² ≤ W`, then the variance of the free energy is at most `4 R² W² 𝔼 ‖x‖²`.
* `ProbabilityTheory.eLpNorm_log_integral_exp_quadratic_sub_integral_sq_le`: the bound for all
  moments of order `q ≥ 2`.
-/

public section

open MeasureTheory Function
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {α κ ι : Type*} [MeasurableSpace α] [Fintype κ] [Fintype ι] [DecidableEq ι]
  {η : Measure α} [IsFiniteMeasure η] [NeZero η] {P : κ × ι → Measure ℝ}
  [∀ p, IsProbabilityMeasure (P p)] {w : α → ℝ} {v : α → ι → ℝ} {A R W : ℝ}

/-- `‖x v‖² ≤ ‖x‖² W` for the rows of a matrix `x` and a vector with `‖v‖² ≤ W`. -/
private theorem sum_sq_sum_mul_le (x : κ × ι → ℝ) {u : ι → ℝ} (hu : ∑ i, u i ^ 2 ≤ W) :
    ∑ k, (∑ i, x (k, i) * u i) ^ 2 ≤ ‖Matrix.of fun k i => x (k, i)‖ ^ 2 * W := by
  have h := Matrix.sum_norm_sq_mulVec_le (Matrix.of fun k i => x (k, i)) u
  simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct, Matrix.of_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg _))

/-- The decrease of the quadratic energy if one entry is replaced. -/
private theorem half_sum_sq_sub_update_le [DecidableEq κ] (x : κ × ι → ℝ) (p : κ × ι) {t : ℝ}
    (u : ι → ℝ) (hx : |x p| ≤ R) (ht : |t| ≤ R) :
    (∑ k, (∑ i, x (k, i) * u i) ^ 2) / 2 - (∑ k, (∑ i, update x p t (k, i) * u i) ^ 2) / 2 ≤
      2 * R * (|∑ i, x (p.1, i) * u i| * |u p.2|) := by
  have hr (k : κ) : ∑ i, update x p t (k, i) * u i =
      ∑ i, x (k, i) * u i + if k = p.1 then (t - x p) * u p.2 else 0 := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    split_ifs with h
    · subst h
      rw [Finset.sum_eq_single p.2 (fun i _ hi => ?_) (by simp)]
      · simp [sub_mul]
      · rw [update_of_ne (fun h => hi (congrArg Prod.snd h)), sub_self]
    · exact Finset.sum_eq_zero fun i _ => by
        rw [update_of_ne (fun h' => h (congrArg Prod.fst h')), sub_self]
  have h0 (k : κ) (hk : k ≠ p.1) :
      (∑ i, x (k, i) * u i) ^ 2 - (∑ i, update x p t (k, i) * u i) ^ 2 = 0 := by
    rw [hr, ite_eq_right hk, add_zero, sub_self]
  rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_eq_single p.1 (fun k _ => h0 k) (by simp)]
  rw [hr, ite_eq_left rfl]
  set y := ∑ i, x (p.1, i) * u i
  have hd : |(t - x p) * u p.2| ≤ 2 * R * |u p.2| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
  calc (y ^ 2 - (y + (t - x p) * u p.2) ^ 2) / 2 ≤ -(y * ((t - x p) * u p.2)) := by
        linarith [sq_nonneg ((t - x p) * u p.2)]
    _ ≤ |y| * |(t - x p) * u p.2| := (neg_le_abs _).trans_eq (abs_mul _ _)
    _ ≤ |y| * (2 * R * |u p.2|) := mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    _ = 2 * R * (|y| * |u p.2|) := by ring

omit [MeasurableSpace α] [DecidableEq ι] in
/-- The quadratic energy with a bounded base energy is a bounded function of the configuration. -/
private theorem exists_abs_quadratic_le (hA : ∀ a, |w a| ≤ A) (hW : ∀ a, ∑ i, v a i ^ 2 ≤ W)
    (x : κ × ι → ℝ) : ∃ C, ∀ a, |w a + (∑ k, (∑ i, x (k, i) * v a i) ^ 2) / 2| ≤ C := by
  classical
  refine ⟨A + ‖Matrix.of fun k i => x (k, i)‖ ^ 2 * W / 2, fun a => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add (hA a) ?_)
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (sum_sq_sum_mul_le x (hW a)) zero_le_two

/-- The sum of the squares of the bounds in `half_sum_sq_sub_update_le`. -/
private theorem sum_sq_drop_le (x : κ × ι → ℝ) {u : ι → ℝ} (hu : ∑ i, u i ^ 2 ≤ W) :
    ∑ p : κ × ι, (2 * R * (|∑ i, x (p.1, i) * u i| * |u p.2|)) ^ 2 ≤
      4 * R ^ 2 * W ^ 2 * ‖Matrix.of fun k i => x (k, i)‖ ^ 2 := by
  have hW0 : 0 ≤ W := (Finset.sum_nonneg fun i _ => sq_nonneg (u i)).trans hu
  simp only [mul_pow, sq_abs, ← Finset.mul_sum, Fintype.sum_prod_type, ← Finset.sum_mul]
  calc 2 ^ 2 * R ^ 2 * ((∑ k, (∑ i, x (k, i) * u i) ^ 2) * ∑ i, u i ^ 2)
      ≤ 2 ^ 2 * R ^ 2 * (‖Matrix.of fun k i => x (k, i)‖ ^ 2 * W * W) := by
        gcongr
        exact sum_sq_sum_mul_le x hu
    _ = 4 * R ^ 2 * W ^ 2 * ‖Matrix.of fun k i => x (k, i)‖ ^ 2 := by ring

omit [Fintype κ] [Fintype ι] [DecidableEq ι] in
private theorem ae_forall_abs_le [Finite κ] [Finite ι] [Fintype (κ × ι)]
    (hR : ∀ p, ∀ᵐ y ∂P p, |y| ≤ R) : ∀ᵐ x ∂Measure.pi P, ∀ p, |x p| ≤ R :=
  ae_all_iff.2 fun p => (measurePreserving_eval P p).quasiMeasurePreserving.ae (hR p)

/-- **The variance of the free energy of a quadratic energy.** Let `x` be a random matrix with
independent entries in `[-R, R]`, and let `v a` be vectors with `∑ i, v a i ^ 2 ≤ W`. Let the base
energy `w` be bounded. Then the free energy `log ∫ exp (w a + ‖x v(a)‖² / 2) dη(a)` is square
integrable, and its variance is at most `4 R² W² 𝔼 ‖x‖²`, where `‖x‖` is the operator norm. -/
theorem memLp_and_variance_log_integral_exp_quadratic_le (hw : Measurable w) (hA : ∀ a, |w a| ≤ A)
    (hv : ∀ i, Measurable fun a => v a i) (hW : ∀ a, ∑ i, v a i ^ 2 ≤ W)
    (hR : ∀ p, ∀ᵐ y ∂P p, |y| ≤ R)
    (hi : Integrable (fun x : κ × ι → ℝ => ‖Matrix.of fun k i => x (k, i)‖ ^ 2) (Measure.pi P)) :
    MemLp (fun x : κ × ι → ℝ => Real.log (∫ a, Real.exp (w a +
        (∑ k, (∑ i, x (k, i) * v a i) ^ 2) / 2) ∂η)) 2 (Measure.pi P) ∧
      Var[fun x : κ × ι → ℝ => Real.log (∫ a, Real.exp (w a +
        (∑ k, (∑ i, x (k, i) * v a i) ^ 2) / 2) ∂η); Measure.pi P] ≤
        4 * R ^ 2 * W ^ 2 *
          ∫ x : κ × ι → ℝ, ‖Matrix.of fun k i => x (k, i)‖ ^ 2 ∂Measure.pi P := by
  classical
  have hae := ae_forall_abs_le hR
  have h := memLp_and_variance_log_integral_exp_le_of_drop_le (η := η) (P := P)
    (E := fun x a => w a + (∑ k, (∑ i, x (k, i) * v a i) ^ 2) / 2)
    (c := fun p x a => 2 * R * (|∑ i, x (p.1, i) * v a i| * |v a p.2|))
    (V := fun x => 4 * R ^ 2 * W ^ 2 * ‖Matrix.of fun k i => x (k, i)‖ ^ 2)
    (by fun_prop) (exists_abs_quadratic_le hA hW)
    (fun p x => by fun_prop) (hi.const_mul _) ?_ fun x a => sum_sq_drop_le x (hW a)
  · rwa [integral_const_mul] at h
  filter_upwards [hae] with x hx
  filter_upwards [hae] with y hy p a
  simpa only [add_sub_add_left_eq_sub] using half_sum_sq_sub_update_le x p (v a) (hx p) (hy p)

/-- **The moments of the free energy of a quadratic energy.** Under the conditions of
`memLp_and_variance_log_integral_exp_quadratic_le`, the free energy `F` satisfies
`‖F - 𝔼 F‖_q ^ 2 ≤ 11 q² ‖4 R² W² ‖x‖²‖_{q / 2}` for all real `q ≥ 2`. -/
theorem eLpNorm_log_integral_exp_quadratic_sub_integral_sq_le (hw : Measurable w)
    (hA : ∀ a, |w a| ≤ A) (hv : ∀ i, Measurable fun a => v a i) (hW : ∀ a, ∑ i, v a i ^ 2 ≤ W)
    (hR : ∀ p, ∀ᵐ y ∂P p, |y| ≤ R) {q : ℝ} (hq : 2 ≤ q) :
    eLpNorm (fun x : κ × ι → ℝ => Real.log (∫ a, Real.exp (w a +
        (∑ k, (∑ i, x (k, i) * v a i) ^ 2) / 2) ∂η) - ∫ y, Real.log (∫ a, Real.exp (w a +
        (∑ k, (∑ i, y (k, i) * v a i) ^ 2) / 2) ∂η) ∂Measure.pi P) (ENNReal.ofReal q)
        (Measure.pi P) ^ 2 ≤
      ENNReal.ofReal (11 * q ^ 2) * eLpNorm (fun x : κ × ι → ℝ =>
        4 * R ^ 2 * W ^ 2 * ‖Matrix.of fun k i => x (k, i)‖ ^ 2) (ENNReal.ofReal (q / 2))
        (Measure.pi P) := by
  classical
  -- The projection of the entries to `[-R, R]` changes them only on a null set.
  let T (x : κ × ι → ℝ) (p : κ × ι) : ℝ := max (-R) (min R (x p))
  have hT : T =ᵐ[Measure.pi P] id := (ae_forall_abs_le hR).mono fun x hx =>
    funext fun p => TauCeti.max_neg_min_eq_self_of_abs_le (hx p)
  have hTR (p : κ × ι) (x : κ × ι → ℝ) : |T x p| ≤ R :=
    have ⟨y, hy⟩ := (hR p).exists
    abs_max_neg_min_left_le ((abs_nonneg y).trans hy) _
  have hTu (x : κ × ι → ℝ) (p : κ × ι) (t : ℝ) :
      T (update x p t) = update (T x) p (max (-R) (min R t)) := by
    funext l
    rcases eq_or_ne l p with rfl | h <;> simp [T, *]
  let F (x : κ × ι → ℝ) : ℝ := Real.log (∫ a, Real.exp (w a +
    (∑ k, (∑ i, x (k, i) * v a i) ^ 2) / 2) ∂η)
  let U (x : κ × ι → ℝ) : ℝ := 4 * R ^ 2 * W ^ 2 * ‖Matrix.of fun k i => x (k, i)‖ ^ 2
  have hF : (fun x => F (T x)) =ᵐ[Measure.pi P] F := hT.mono fun x hx => congrArg F hx
  have hU : (fun x => U (T x)) =ᵐ[Measure.pi P] U := hT.mono fun x hx => congrArg U hx
  have h : eLpNorm (fun x => F (T x) - ∫ y, F (T y) ∂Measure.pi P) (ENNReal.ofReal q)
      (Measure.pi P) ^ 2 ≤ ENNReal.ofReal (11 * q ^ 2) *
        eLpNorm (fun x => U (T x)) (ENNReal.ofReal (q / 2)) (Measure.pi P) := by
    refine eLpNorm_log_integral_exp_sub_integral_sq_le_of_drop_le (η := η) (P := P)
      (E := fun x a => w a + (∑ k, (∑ i, T x (k, i) * v a i) ^ 2) / 2)
      (c := fun p x a => 2 * R * (|∑ i, T x (p.1, i) * v a i| * |v a p.2|))
      (by fun_prop) (fun x => exists_abs_quadratic_le hA hW (T x)) (fun p x => by fun_prop)
      (((aestronglyMeasurable_l2_opNorm fun k i => by fun_prop).aemeasurable.pow_const
        2).const_mul _) (fun x y p a => ?_) (fun x a => sum_sq_drop_le (T x) (hW a)) hq
    have hy : |max (-R) (min R (y p))| ≤ R := hTR p y
    simpa only [add_sub_add_left_eq_sub, hTu] using
      half_sum_sq_sub_update_le (T x) p (v a) (hTR p x) hy
  rwa [integral_congr_ae hF, eLpNorm_congr_ae hU, eLpNorm_congr_ae
    (g := fun x => F x - ∫ y, F y ∂Measure.pi P) (hF.mono fun x hx =>
      congrArg (· - ∫ y, F y ∂Measure.pi P) hx)] at h

end ProbabilityTheory
