/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ConvexCombination
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.MixtureReplacement
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiMixture
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiReplacement
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionExpansion
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.LindebergReplacement
import LeanMachineLearning.ForMathlib.Probability.Moments.SmallDenominator
import Mathlib.Probability.Moments.Variance

/-!
# Universality of the free energy for energies that are linear in the disorder

The energy of a configuration `a` is `w a + ∑ k, x k * φ k a` with independent entries `x k`. The
coefficients `φ k a` are at most `c`, and `∑ k, |φ k a| ^ 3 ≤ T` for every configuration. If two
families of laws of the entries have the same first two moments, then the means of the free energy
`log ∫ exp (w a + ∑ k, x k * φ k a) dη(a)` differ by at most a constant times `T`.

The classical replacement of the entries one at a time gives a bound with
`∑ k, sup_a |φ k a| ^ 3`, which can be much larger: the coefficients may be large at different `k`
for different configurations. Here all entries are replaced at the same time, along mixtures of the
two laws. The error of the entry `k` is a Gibbs average of `|φ k| ^ 3`, and all these averages are
for the same Gibbs measure, so their sum is at most `T`.

## Main results

* `ProbabilityTheory.exists_forall_abs_log_integral_exp_add_mul_sub_quadratic_le`: the second-order
  expansion of the free energy in one entry; the error is a Gibbs average of `|φ| ^ 3`.
* `ProbabilityTheory.abs_integral_log_integral_exp_add_sum_mul_sub_le`: the universality of the mean
  free energy.

## References

* [S. Chatterjee, *A generalization of the Lindeberg principle*, Ann. Probab. 34, 2006], for the
  replacement of the entries one at a time.
-/

public section

open MeasureTheory Function Finset

namespace ProbabilityTheory

variable {α : Type*} [MeasurableSpace α] {η : Measure α} [IsFiniteMeasure η] [NeZero η]

omit [NeZero η] in
/-- The exponential of a bounded energy is integrable. -/
private theorem integrable_exp_of_forall_abs_le {w : α → ℝ} (hw : Measurable w) {A : ℝ}
    (hA : ∀ a, |w a| ≤ A) : Integrable (fun a => Real.exp (w a)) η :=
  integrable_exp_of_ae_le hw.aemeasurable (ae_of_all _ fun a => (le_abs_self _).trans (hA a))

omit [IsFiniteMeasure η] [NeZero η] in
/-- A power of a bounded observable is integrable. -/
private theorem integrable_abs_pow_three {φ : α → ℝ} (hφ : Measurable φ) {c : ℝ}
    (hc : ∀ a, |φ a| ≤ c) (κ : Measure α) [IsFiniteMeasure κ] :
    Integrable (fun a => |φ a| ^ 3) κ :=
  .of_bound (by fun_prop) (c ^ 3) (ae_of_all _ fun a =>
    (Real.norm_of_nonneg (by positivity)).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hc a) 3))

/-- The three derivatives of `t ↦ log ∫ exp (w + t φ) dη`. The third one is at most `6 ⟨|φ| ^ 3⟩`,
with the Gibbs average for the energy `w + t φ`. -/
private theorem exists_hasDerivAt_log_integral_exp_add_mul {w φ : α → ℝ}
    (hw : Measurable w) {A : ℝ} (hA : ∀ a, |w a| ≤ A) (hφ : Measurable φ) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : ∀ a, |φ a| ≤ c) :
    ∃ f₁ f₂ f₃ : ℝ → ℝ, ∀ t,
      HasDerivAt (fun r => Real.log (∫ a, Real.exp (w a + r * φ a) ∂η)) (f₁ t) t ∧
        HasDerivAt f₁ (f₂ t) t ∧ HasDerivAt f₂ (f₃ t) t ∧
          |f₃ t| ≤ 6 * ∫ a, |φ a| ^ 3 ∂η.tilted fun a => w a + t * φ a := by
  have hbound (t : ℝ) (a : α) : |t * φ a| ≤ c * |t| := by
    rw [abs_mul, mul_comm c]
    exact mul_le_mul_of_nonneg_left (hc a) (abs_nonneg t)
  have hD (t : ℝ) := hasDerivAt_log_integral_exp_and_cumulants (η := η)
    (g := fun t a => w a + t * φ a) (g₁ := fun _ a => φ a) (g₂ := fun _ _ => 0)
    (g₃ := fun _ _ => 0) (G := fun a => |φ a|) (fun t => by fun_prop)
    (fun a t => by simpa using ((hasDerivAt_id t).mul_const (φ a)).const_add (w a))
    (fun a t => hasDerivAt_const t _) (fun a t => hasDerivAt_const t _) (fun _ _ => le_rfl)
    (fun _ a => by simpa using sq_nonneg (φ a)) (fun _ a => by simp)
    (fun t => ⟨fun _ => (1 + c ^ 3) * Real.exp (A + c * (|t| + 1)), integrable_const _,
      fun r hr a => by
        have h := abs_sub_abs_le_abs_sub r t
        rw [Metric.mem_ball, Real.dist_eq] at hr
        have h1 := (le_abs_self _).trans (hbound r a)
        have h2 := (le_abs_self _).trans (hA a)
        have h3 : c * |r| ≤ c * (|t| + 1) := mul_le_mul_of_nonneg_left (by linarith) hc0
        have h4 := pow_le_pow_left₀ (abs_nonneg _) (hc a) 3
        exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
          (by positivity)⟩) t
  refine ⟨_, _, _, fun t => ⟨(hD t).1, (hD t).2.1, (hD t).2.2, ?_⟩⟩
  have := isProbabilityMeasure_tilted (integrable_exp_of_forall_abs_le (η := η)
    (w := fun a => w a + t * φ a) (by fun_prop) fun a =>
      (abs_add_le _ _).trans (add_le_add (hA a) (hbound t a)))
  have h0 : 0 ≤ ∫ a, |φ a| ^ 3 ∂η.tilted fun a => w a + t * φ a :=
    integral_nonneg fun a => by positivity
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧
      R ^ 3 = ∫ a, |φ a| ^ 3 ∂η.tilted fun a => w a + t * φ a :=
    ⟨_, Real.rpow_nonneg h0 _, Real.rpow_inv_natCast_pow h0 three_ne_zero⟩
  have hκ {k : ℕ} (hk : k ≤ 3) {ψ : α → ℝ} (hψ : ∀ a, |ψ a| ≤ |φ a| ^ k) :
      |∫ a, ψ a ∂η.tilted fun a => w a + t * φ a| ≤ R ^ k := by
    simpa only [one_mul] using abs_integral_le_of_integral_pow_le (fun a => abs_nonneg (φ a))
      three_ne_zero hk (integrable_abs_pow_three hφ hc _) hR0 zero_le_one hR.ge fun a => by
        simpa only [one_mul] using hψ a
  refine (abs_third_cumulant_le (hκ (k := 1) (by norm_num) (by simp))
    (hκ (k := 2) (by norm_num) (by simp)) (hκ (k := 3) le_rfl (by simp))).trans_eq ?_
  rw [← hR]
  ring

/-- **Second-order expansion of the free energy in the size of a bounded observable.** If `w` is
bounded and `|φ| ≤ c`, then `y ↦ log ∫ exp (w + y φ) dη` is a quadratic polynomial up to the error
`⟨|φ| ^ 3⟩ |y| ^ 3 exp (2 c |y|)`, where `⟨·⟩` is the Gibbs average for the energy `w`. -/
theorem exists_forall_abs_log_integral_exp_add_mul_sub_quadratic_le {w φ : α → ℝ}
    (hw : Measurable w) {A : ℝ} (hA : ∀ a, |w a| ≤ A) (hφ : Measurable φ) {c : ℝ}
    (hc : ∀ a, |φ a| ≤ c) :
    ∃ b d, ∀ y, |Real.log (∫ a, Real.exp (w a + y * φ a) ∂η) -
      (Real.log (∫ a, Real.exp (w a) ∂η) + y * b + y ^ 2 * d)| ≤
        (∫ a, |φ a| ^ 3 ∂η.tilted w) * (|y| ^ 3 * Real.exp (2 * c * |y|)) := by
  obtain ⟨a₀⟩ : Nonempty α := η.nonempty_of_neZero
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc a₀)
  have hexp : Integrable (fun a => Real.exp (w a)) η := integrable_exp_of_forall_abs_le hw hA
  have := isProbabilityMeasure_tilted hexp
  obtain ⟨f₁, f₂, f₃, hD⟩ :=
    exists_hasDerivAt_log_integral_exp_add_mul (η := η) hw hA hφ hc0 hc
  have hr (z a b c y : ℝ) : z - (a + y * b + y ^ 2 * (c / 2)) =
      z - a - (y - 0) • b - ((y - 0) ^ 2 / 2) • c := by simp only [sub_zero, smul_eq_mul]; ring
  have hstart : Real.log (∫ a, Real.exp (w a) ∂η) =
      Real.log (∫ a, Real.exp (w a + 0 * φ a) ∂η) := by simp only [zero_mul, add_zero]
  rw [hstart]
  refine ⟨f₁ 0, f₂ 0 / 2, fun y => ((congrArg abs (hr _ _ _ _ y)).trans_le
    (norm_sub_sub_smul_sub_smul_le_of_norm_deriv_le (x₀ := 0) (x := y)
      (L := 6 * (Real.exp (2 * c * |y|) * ∫ a, |φ a| ^ 3 ∂η.tilted w))
      (fun t _ => (hD t).1.hasDerivWithinAt) (fun t _ => (hD t).2.1.hasDerivWithinAt)
      (fun t _ => (hD t).2.2.1.hasDerivWithinAt) fun t ht => ?_)).trans_eq
        (by rw [sub_zero]; ring)⟩
  have hty : |t| ≤ |y| := by simpa using Set.abs_sub_left_of_mem_uIcc ht
  refine (hD t).2.2.2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [mul_assoc 2]
  refine integral_tilted_add_le_exp_mul_integral_tilted hexp (by fun_prop) (ae_of_all _ fun a => ?_)
    (fun a => by positivity) (integrable_abs_pow_three hφ hc _)
  rw [abs_mul, mul_comm c]
  exact mul_le_mul hty (hc a) (abs_nonneg _) (abs_nonneg _)

section Replacement

variable {K : Type*} [Fintype K] {w : α → ℝ} {φ : K → α → ℝ} {A c T : ℝ}

omit [IsFiniteMeasure η] [NeZero η] in
/-- If `|y| ^ 3 exp (2 c |y|)` is integrable, then the first three absolute moments are finite. -/
private theorem integrable_abs_pow_of_integrable_mul_exp (hc0 : 0 ≤ c) {κ : Measure ℝ}
    [IsProbabilityMeasure κ] (h : Integrable (fun y => |y| ^ 3 * Real.exp (2 * c * |y|)) κ) {n : ℕ}
    (hn : n ≤ 3) : Integrable (fun y => |y| ^ n) κ := by
  refine integrable_norm_pow_of_le (f := fun y : ℝ => y) aestronglyMeasurable_id hn
    (h.mono' (by fun_prop) (ae_of_all _ fun y => ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

/-- **Growth of the free energy of a linear energy.** If `|w a| ≤ A` and `|φ k a| ≤ c`, then the
free energy `log ∫ exp (w a + ∑ k, x k * φ k a) dη(a)` is at most
`|log η(univ)| + A + ∑ k, |x k| c` in absolute value. -/
theorem abs_log_integral_exp_add_sum_mul_le (hw : Measurable w) (hA : ∀ a, |w a| ≤ A)
    (hφ : ∀ k, Measurable (φ k)) (hc : ∀ k a, |φ k a| ≤ c) (x : K → ℝ) :
    |Real.log (∫ a, Real.exp (w a + ∑ k, x k * φ k a) ∂η)| ≤
      |Real.log (η.real Set.univ)| + (A + ∑ k, |x k| * c) := by
  refine sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub _ _).trans
    (abs_log_integral_exp_sub_log_measureReal_le (by fun_prop) (ae_of_all _ fun a => ?_)))
  refine (abs_add_le _ _).trans (add_le_add (hA a) ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun k _ => ?_)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hc k a) (abs_nonneg _)

omit [IsFiniteMeasure η] [NeZero η] in
/-- The free energy `log ∫ exp (w a + ∑ k, x k * φ k a) dη(a)` of a linear energy with measurable
`w` and `φ k` is a measurable function of the entries `x`. -/
@[fun_prop]
theorem measurable_log_integral_exp_add_sum_mul [SFinite η] (hw : Measurable w)
    (hφ : ∀ k, Measurable (φ k)) :
    Measurable fun x : K → ℝ => Real.log (∫ a, Real.exp (w a + ∑ k, x k * φ k a) ∂η) := by
  have hE : Measurable fun z : (K → ℝ) × α => w z.2 + ∑ k, z.1 k * φ k z.2 := by fun_prop
  exact hE.exp.stronglyMeasurable.integral_prod_right'.measurable.log

/-- The free energy of a linear energy with bounded coefficients `w` and `φ k` is integrable for
independent entries whose laws `κ k` have a finite first absolute moment. -/
theorem integrable_log_integral_exp_add_sum_mul {κ : K → Measure ℝ}
    [∀ k, IsProbabilityMeasure (κ k)] (hκ : ∀ k, Integrable (fun y => |y|) (κ k))
    (hw : Measurable w) (hA : ∀ a, |w a| ≤ A) (hφ : ∀ k, Measurable (φ k))
    (hc : ∀ k a, |φ k a| ≤ c) :
    Integrable (fun x : K → ℝ => Real.log (∫ a, Real.exp (w a + ∑ k, x k * φ k a) ∂η))
      (Measure.pi κ) :=
  Integrable.mono' (g := fun x => |Real.log (η.real Set.univ)| + (A + ∑ k, |x k| * c))
    ((integrable_const _).add ((integrable_const _).add (integrable_finsetSum _ fun k _ =>
      (integrable_comp_eval (E := ℝ) (μ := κ) (f := fun y : ℝ => |y|) (hκ k)).mul_const c)))
    (measurable_log_integral_exp_add_sum_mul hw hφ).aestronglyMeasurable
    (ae_of_all _ (abs_log_integral_exp_add_sum_mul_le hw hA hφ hc))

variable [DecidableEq K]

omit [MeasurableSpace α] in
/-- The energy as an affine function of one entry. -/
private theorem add_sum_update_mul (x : K → ℝ) (k : K) (y : ℝ) (a : α) :
    w a + ∑ j, update x k y j * φ j a = w a + ∑ j, update x k 0 j * φ j a + y * φ k a := by
  rw [Fintype.sum_eq_add_sum_compl k, Fintype.sum_eq_add_sum_compl k]
  simp only [update_self, zero_mul, zero_add]
  rw [add_comm (y * φ k a), ← add_assoc]
  refine congrArg (w a + · + _) (Finset.sum_congr rfl fun j hj => ?_)
  have hjk : j ≠ k := by simpa using hj
  rw [update_of_ne hjk, update_of_ne hjk]

omit [MeasurableSpace α] [DecidableEq K] in
/-- A bound for the energy when the entries are fixed. -/
private theorem abs_add_sum_mul_le (hA : ∀ a, |w a| ≤ A) (hc : ∀ k a, |φ k a| ≤ c) (x : K → ℝ)
    (a : α) : |w a + ∑ k, x k * φ k a| ≤ A + ∑ k, |x k| * c := by
  refine (abs_add_le _ _).trans (add_le_add (hA a) ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun k _ => ?_)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hc k a) (abs_nonneg _)

/-- **One entry gets a new law.** The change of the mean free energy is at most the Gibbs average
of `|φ k| ^ 3` at the value `0` of the entry, times the third moments with an exponential weight. -/
private theorem abs_integral_update_sub_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h1 : ∫ y, y ∂μ = ∫ y, y ∂ν) (h2 : ∫ y, y ^ 2 ∂μ = ∫ y, y ^ 2 ∂ν)
    (hμ : Integrable (fun y => |y| ^ 3 * Real.exp (2 * c * |y|)) μ)
    (hν : Integrable (fun y => |y| ^ 3 * Real.exp (2 * c * |y|)) ν) (hc0 : 0 ≤ c)
    (hw : Measurable w) (hA : ∀ a, |w a| ≤ A) (hφ : ∀ k, Measurable (φ k))
    (hc : ∀ k a, |φ k a| ≤ c) (x : K → ℝ) (k : K)
    (hiμ : Integrable (fun y => Real.log (∫ a, Real.exp (w a +
      ∑ j, update x k y j * φ j a) ∂η)) μ)
    (hiν : Integrable (fun y => Real.log (∫ a, Real.exp (w a +
      ∑ j, update x k y j * φ j a) ∂η)) ν) :
    ‖(∫ y, Real.log (∫ a, Real.exp (w a + ∑ j, update x k y j * φ j a) ∂η) ∂ν) -
      ∫ y, Real.log (∫ a, Real.exp (w a + ∑ j, update x k y j * φ j a) ∂η) ∂μ‖ ≤
      (∫ a, |φ k a| ^ 3 ∂η.tilted fun a => w a + ∑ j, update x k 0 j * φ j a) *
        ((∫ y, |y| ^ 3 * Real.exp (2 * c * |y|) ∂μ) +
          ∫ y, |y| ^ 3 * Real.exp (2 * c * |y|) ∂ν) := by
  obtain ⟨g, hg⟩ : ∃ g : α → ℝ, g = fun a => w a + ∑ j, update x k 0 j * φ j a := ⟨_, rfl⟩
  have hgm : Measurable g := hg ▸ (by fun_prop)
  have he (y : ℝ) (a : α) : w a + ∑ j, update x k y j * φ j a = g a + y * φ k a := by
    rw [hg]
    exact add_sum_update_mul x k y a
  rw [← hg]
  simp only [he] at hiμ hiν ⊢
  obtain ⟨b, d, h⟩ := exists_forall_abs_log_integral_exp_add_mul_sub_quadratic_le (η := η) hgm
    (fun a => by rw [hg]; exact abs_add_sum_mul_le hA hc _ a) (hφ k) (hc k)
  set l := Real.log (∫ a, Real.exp (g a) ∂η)
  have hm (κ : Measure ℝ) [IsProbabilityMeasure κ]
      (hκ : Integrable (fun y => |y| ^ 3 * Real.exp (2 * c * |y|)) κ) :
      Integrable (fun y : ℝ => y) κ ∧ Integrable (fun y : ℝ => y ^ 2) κ :=
    ⟨(integrable_norm_iff aestronglyMeasurable_id).1
      (by simpa using integrable_abs_pow_of_integrable_mul_exp hc0 hκ (n := 1) (by norm_num)),
      by simpa using integrable_abs_pow_of_integrable_mul_exp hc0 hκ (n := 2) (by norm_num)⟩
  have hP (κ : Measure ℝ) [IsProbabilityMeasure κ]
      (hκ : Integrable (fun y => |y| ^ 3 * Real.exp (2 * c * |y|)) κ) :
      Integrable (fun y => l + y * b + y ^ 2 * d) κ ∧
        ∫ y, l + y * b + y ^ 2 * d ∂κ = l + (∫ y, y ∂κ) * b + (∫ y, y ^ 2 ∂κ) * d := by
    obtain ⟨m1, m2⟩ := hm κ hκ
    have i1 : Integrable (fun y => l + y * b) κ := (integrable_const l).add (m1.mul_const b)
    refine ⟨i1.add (m2.mul_const d), ?_⟩
    rw [integral_add i1 (m2.mul_const d), integral_add (integrable_const _) (m1.mul_const b),
      integral_mul_const, integral_mul_const]
    simp
  refine (norm_integral_sub_integral_le_add_of_norm_sub_le (hν.const_mul _) (hμ.const_mul _)
    (hP ν hν).1 (hP μ hμ).1 hiν hiμ h).trans_eq ?_
  rw [(hP ν hν).2, (hP μ hμ).2, h1, h2]
  simp only [sub_self, norm_zero, zero_add, integral_const_mul]
  ring

/-- The Gibbs average of `|φ k| ^ 3` at the value `0` of the entry `k` and at the value `y`. -/
private theorem integral_tilted_update_zero_mul_exp_le (hw : Measurable w) (hA : ∀ a, |w a| ≤ A)
    (hφ : ∀ k, Measurable (φ k)) (hc : ∀ k a, |φ k a| ≤ c) (x : K → ℝ) (k : K) (y : ℝ) :
    (∫ a, |φ k a| ^ 3 ∂η.tilted fun a => w a + ∑ j, update x k 0 j * φ j a) *
        Real.exp (-(2 * c * |y|)) ≤
      ∫ a, |φ k a| ^ 3 ∂η.tilted fun a => w a + ∑ j, update x k y j * φ j a := by
  have hi := integrable_exp_of_forall_abs_le (η := η)
    (w := fun a => w a + ∑ j, update x k y j * φ j a) (by fun_prop) (abs_add_sum_mul_le hA hc _)
  have := isProbabilityMeasure_tilted hi
  have h := integral_tilted_add_le_exp_mul_integral_tilted (u := fun a => -y * φ k a)
    (Y := fun a => |φ k a| ^ 3) (C := c * |y|) hi (by fun_prop) (ae_of_all _ fun a => by
      rw [abs_mul, abs_neg, mul_comm c]
      exact mul_le_mul_of_nonneg_left (hc k a) (abs_nonneg y))
    (fun a => by positivity) (integrable_abs_pow_three (hφ k) (hc k) _)
  have he (a : α) : w a + ∑ j, update x k y j * φ j a + -y * φ k a =
      w a + ∑ j, update x k 0 j * φ j a := by
    rw [add_sum_update_mul x k y a]
    ring
  rw [funext he, ← mul_assoc] at h
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀' (Real.exp_pos _)]

/-- **From the value `0` of an entry to its random value.** The mean of the Gibbs average of
`|φ k| ^ 3` at the value `0` of the entry `k` is at most `exp (2 c m)` times the mean of the Gibbs
average with all entries, if the entry has a mean absolute value of at most `m`. -/
private theorem integral_tilted_update_zero_le {ρ : K → Measure ℝ}
    [∀ k, IsProbabilityMeasure (ρ k)] {m : ℝ} (hc0 : 0 ≤ c) (k : K)
    (hi : Integrable (fun y => |y|) (ρ k)) (hm : ∫ y, |y| ∂ρ k ≤ m) (hw : Measurable w)
    (hA : ∀ a, |w a| ≤ A) (hφ : ∀ k, Measurable (φ k)) (hc : ∀ k a, |φ k a| ≤ c) :
    Integrable (fun x : K → ℝ => ∫ a, |φ k a| ^ 3 ∂η.tilted fun a =>
        w a + ∑ j, update x k 0 j * φ j a) (Measure.pi ρ) ∧
      Integrable (fun x : K → ℝ => ∫ a, |φ k a| ^ 3 ∂η.tilted fun a =>
        w a + ∑ j, x j * φ j a) (Measure.pi ρ) ∧
      ∫ x : K → ℝ, ∫ a, |φ k a| ^ 3 ∂η.tilted (fun a => w a + ∑ j, update x k 0 j * φ j a)
          ∂Measure.pi ρ ≤
        Real.exp (2 * c * m) * ∫ x : K → ℝ, ∫ a, |φ k a| ^ 3 ∂η.tilted (fun a =>
          w a + ∑ j, x j * φ j a) ∂Measure.pi ρ := by
  set t : (K → ℝ) → ℝ := fun x => ∫ a, |φ k a| ^ 3 ∂η.tilted fun a => w a + ∑ j, x j * φ j a
    with ht
  have hprob (x : K → ℝ) : IsProbabilityMeasure (η.tilted fun a => w a + ∑ j, x j * φ j a) :=
    isProbabilityMeasure_tilted (integrable_exp_of_ae_le (by fun_prop) (ae_of_all _ fun a =>
      (le_abs_self _).trans (abs_add_sum_mul_le hA hc x a)))
  have hφ3 (a : α) : |φ k a| ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hc k a) 3
  have ht0 (x) : 0 ≤ t x := integral_nonneg fun a => by positivity
  have htc (x) : ‖t x‖ ≤ c ^ 3 := by
    simpa using norm_integral_le_of_norm_le_const (μ := η.tilted fun a => w a + ∑ j, x j * φ j a)
      (ae_of_all _ fun a => (Real.norm_of_nonneg (by positivity)).trans_le (hφ3 a))
  have htm : Measurable t := measurable_integral_tilted_dep (by fun_prop) (by fun_prop)
  have hti : Integrable t (Measure.pi ρ) := .of_bound htm.aestronglyMeasurable _ (ae_of_all _ htc)
  have hu0 : Measurable fun x : K → ℝ => update x k 0 :=
    measurable_update'.comp (measurable_id.prodMk measurable_const)
  have ht0i : Integrable (fun x => t (update x k 0)) (Measure.pi ρ) :=
    .of_bound (htm.comp hu0).aestronglyMeasurable _ (ae_of_all _ fun x => htc _)
  refine ⟨ht0i, hti, ?_⟩
  have hexp : Real.exp (-(2 * c * m)) ≤ ∫ y, Real.exp (-(2 * c * |y|)) ∂ρ k := by
    refine (Real.exp_le_exp.2 ?_).trans (exp_neg_integral_le_integral_exp
      (B := fun y => 2 * c * |y|) (hi.const_mul _) ?_ fun y => le_rfl)
    · rw [integral_const_mul]
      gcongr
    · exact .of_bound (by fun_prop) 1 (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
        positivity)
  have hmain : (∫ x, t (update x k 0) ∂Measure.pi ρ) * Real.exp (-(2 * c * m)) ≤
      ∫ x, t x ∂Measure.pi ρ := by
    rw [integral_pi_eq_integral_update ρ k hti, ← integral_mul_const]
    refine integral_mono (ht0i.mul_const _)
      (integrable_update_pi ρ k hti).integral_prod_left fun x => ?_
    calc t (update x k 0) * Real.exp (-(2 * c * m)) ≤
          ∫ y, t (update x k 0) * Real.exp (-(2 * c * |y|)) ∂ρ k := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hexp (ht0 _)
      _ ≤ _ := integral_mono (.of_bound (by fun_prop) (c ^ 3 * 1) (ae_of_all _ fun y => by
            rw [norm_mul]
            refine mul_le_mul (htc _) ?_ (norm_nonneg _) (by positivity)
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_nonpos]
            positivity))
          (.of_bound (htm.comp (measurable_update x)).aestronglyMeasurable (c ^ 3)
            (ae_of_all _ fun y => htc _)) fun y =>
            integral_tilted_update_zero_mul_exp_le hw hA hφ hc x k y
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀' (Real.exp_pos _)] at hmain

omit [DecidableEq K] in
/-- The sum over `k` of the averages of `|φ k| ^ 3` for the same Gibbs measure is at most `T`. -/
private theorem sum_integral_tilted_abs_pow_three_le (hw : Measurable w) (hA : ∀ a, |w a| ≤ A)
    (hφ : ∀ k, Measurable (φ k)) (hc : ∀ k a, |φ k a| ≤ c) (hT : ∀ a, ∑ k, |φ k a| ^ 3 ≤ T)
    (x : K → ℝ) :
    ∑ k, ∫ a, |φ k a| ^ 3 ∂η.tilted (fun a => w a + ∑ j, x j * φ j a) ≤ T := by
  have := isProbabilityMeasure_tilted (integrable_exp_of_forall_abs_le (η := η)
    (w := fun a => w a + ∑ j, x j * φ j a) (by fun_prop) (abs_add_sum_mul_le hA hc x))
  have hi (k : K) := integrable_abs_pow_three (hφ k) (hc k)
    (η.tilted fun a => w a + ∑ j, x j * φ j a)
  rw [← integral_finsetSum _ fun k _ => hi k]
  simpa using integral_mono (integrable_finsetSum _ fun k _ => hi k) (integrable_const T) hT

/-- The mixtures of two probability measures with mean absolute values of at most `m`. -/
private theorem isProbabilityMeasure_and_integral_abs_mixture_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable (fun y => |y|) μ)
    (hν : Integrable (fun y => |y|) ν) {m : ℝ} (hmμ : ∫ y, |y| ∂μ ≤ m) (hmν : ∫ y, |y| ∂ν ≤ m)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : 0 ≤ 1 - θ) :
    IsProbabilityMeasure (θ.toNNReal • ν + (1 - θ).toNNReal • μ) ∧
      Integrable (fun y => |y|) (θ.toNNReal • ν + (1 - θ).toNNReal • μ) ∧
      ∫ y, |y| ∂(θ.toNNReal • ν + (1 - θ).toNNReal • μ) ≤ m := by
  refine ⟨isProbabilityMeasure_ofReal_smul_add hθ hθ1 (by ring),
    hν.smul_measure_nnreal.add_measure hμ.smul_measure_nnreal,
    (integral_ofReal_smul_add_ofReal_smul hθ hθ1 hν hμ).trans_le ?_⟩
  rw [smul_eq_mul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hmν hθ, mul_le_mul_of_nonneg_left hmμ hθ1]

omit [DecidableEq K] in
/-- **Universality of the free energy for an energy that is linear in the disorder.** The energy of
the configuration `a` is `w a + ∑ k, x k * φ k a`, where `w` is bounded, `|φ k a| ≤ c`, and
`∑ k, |φ k a| ^ 3 ≤ T` for every `a`. The entries `x k` are independent. For every `k` let the laws
`μ k` and `ν k` have the same mean and the same second moment, a mean absolute value of at most `m`,
and let the sum of the means of `|y| ^ 3 exp (2 c |y|)` under both laws be at most `B`. Then the
mean free energies for the two families of laws differ by at most `exp (2 c m) B T`. -/
theorem abs_integral_log_integral_exp_add_sum_mul_sub_le [Nonempty K] {μ ν : K → Measure ℝ}
    [∀ k, IsProbabilityMeasure (μ k)] [∀ k, IsProbabilityMeasure (ν k)]
    (h1 : ∀ k, ∫ y, y ∂μ k = ∫ y, y ∂ν k) (h2 : ∀ k, ∫ y, y ^ 2 ∂μ k = ∫ y, y ^ 2 ∂ν k)
    (hμ : ∀ k, Integrable (fun y => |y| ^ 3 * Real.exp (2 * c * |y|)) (μ k))
    (hν : ∀ k, Integrable (fun y => |y| ^ 3 * Real.exp (2 * c * |y|)) (ν k)) {B : ℝ}
    (hB : ∀ k, (∫ y, |y| ^ 3 * Real.exp (2 * c * |y|) ∂μ k) +
      ∫ y, |y| ^ 3 * Real.exp (2 * c * |y|) ∂ν k ≤ B) {m : ℝ} (hmμ : ∀ k, ∫ y, |y| ∂μ k ≤ m)
    (hmν : ∀ k, ∫ y, |y| ∂ν k ≤ m) (hw : Measurable w) (hA : ∀ a, |w a| ≤ A)
    (hφ : ∀ k, Measurable (φ k)) (hc : ∀ k a, |φ k a| ≤ c) (hT : ∀ a, ∑ k, |φ k a| ^ 3 ≤ T) :
    |(∫ x, Real.log (∫ a, Real.exp (w a + ∑ k, x k * φ k a) ∂η) ∂Measure.pi ν) -
      ∫ x, Real.log (∫ a, Real.exp (w a + ∑ k, x k * φ k a) ∂η) ∂Measure.pi μ| ≤
      Real.exp (2 * c * m) * B * T := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty K›
  obtain ⟨a₀⟩ : Nonempty α := η.nonempty_of_neZero
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc k₀ a₀)
  have hB0 : 0 ≤ B := (add_nonneg (integral_nonneg fun y => by positivity)
    (integral_nonneg fun y => by positivity)).trans (hB k₀)
  have iμ k := integrable_abs_pow_of_integrable_mul_exp hc0 (hμ k) (n := 1) (by norm_num)
  have iν k := integrable_abs_pow_of_integrable_mul_exp hc0 (hν k) (n := 1) (by norm_num)
  simp only [pow_one] at iμ iν
  refine norm_integral_pi_sub_integral_pi_le_of_mixture (E := ℝ) (μ := μ) (ν := ν)
    (fun q => ?_) fun θ hθ ρ hρ => ?_
  · have (k : K) : IsProbabilityMeasure (if q k then ν k else μ k) := by
      split_ifs <;> infer_instance
    exact integrable_log_integral_exp_add_sum_mul (fun k => by split_ifs <;> simp [iμ, iν]) hw hA
      hφ hc
  have hmix (k : K) := hρ k ▸ isProbabilityMeasure_and_integral_abs_mixture_le (iμ k) (iν k)
    (hmμ k) (hmν k) hθ.1 (sub_nonneg.2 hθ.2.le)
  have hρP (k : K) := (hmix k).1
  have hstep (k : K) := integral_tilted_update_zero_le (η := η) (ρ := ρ) hc0 k (hmix k).2.1
    (hmix k).2.2 hw hA hφ hc
  have hup (k : K) {κ : Measure ℝ} [IsProbabilityMeasure κ] (hκ : Integrable (fun y => |y|) κ) :
      Integrable (fun x : K → ℝ => Real.log (∫ a, Real.exp (w a + ∑ k, x k * φ k a) ∂η))
        (Measure.pi (update ρ k κ)) := by
    have (j : K) : IsProbabilityMeasure (update ρ k κ j) := by
      rcases eq_or_ne j k with rfl | hj
      · rwa [update_self]
      · rw [update_of_ne hj]; infer_instance
    refine integrable_log_integral_exp_add_sum_mul (fun j => ?_) hw hA hφ hc
    rcases eq_or_ne j k with rfl | hj
    · rwa [update_self]
    · rw [update_of_ne hj]; exact (hmix j).2.1
  have hterm (k : K) := (norm_integral_pi_update_sub_le_integral ρ k
    ((hstep k).1.mul_const _) (hup k (iν k)) (hup k (iμ k)) fun x hxν hxμ =>
      abs_integral_update_sub_le (h1 k) (h2 k) (hμ k) (hν k) hc0 hw hA hφ hc x k hxμ hxν)
  have hsum := integral_mono (integrable_finsetSum univ fun k _ => (hstep k).2.1)
    (integrable_const T)
    (sum_integral_tilted_abs_pow_three_le hw hA hφ hc hT)
  rw [integral_finsetSum _ fun k _ => (hstep k).2.1, integral_const, probReal_univ,
    one_smul] at hsum
  refine le_trans (sum_le_sum fun k _ => (hterm k).trans ?_) ((mul_sum _ _ _).ge.trans
    (mul_le_mul_of_nonneg_left hsum (by positivity)))
  rw [integral_mul_const]
  refine (mul_le_mul (hstep k).2.2 (hB k) (add_nonneg (integral_nonneg fun y => by positivity)
    (integral_nonneg fun y => by positivity)) (mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun x => integral_nonneg fun a => by positivity))).trans_eq (by ring)

end Replacement

end ProbabilityTheory
