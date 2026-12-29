/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.FreeEnergyComparison
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogSumExpConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure

/-!
# Weakly correlated Gaussian families have many large values

Let `X` be a centered Gaussian family on a finite set with `n` points. Suppose that all variances
are in `[b, d]` and that all covariances of two distinct points are at most `c`, with `0 ≤ c < b`.
Then with large probability at least a fixed proportion of the values `X a` is larger than a given
level.

The proof has two parts. Interpolation between `X` and `0` gives the lower bound
`log n + ((b - c) / 2) (1 - exp (8 d) / n)` for the mean of `log ∑ a, exp (X a)`. Gaussian
concentration of this function and a second moment argument for the finite sum then bound the number
of large values from below.

## Main declarations

* `ProbabilityTheory.log_card_add_le_integral_log_sum_exp`: the lower bound for the mean. For an
  independent family (`b = d`, `c = 0`) this is a version of Talagrand's Lemma 8.2.3.
* `ProbabilityTheory.measureReal_card_filter_mul_lt_le_le_exp`: Talagrand's Theorem 8.2.4.
* `ProbabilityTheory.measureReal_card_filter_le_le_rpow`: Talagrand's Corollary 8.2.5.

The comparison of two free energies with a constant error (Talagrand's Proposition 8.2.2) is
`ProbabilityTheory.integral_log_sum_exp_sub_le_half_of_covariance` in `FreeEnergyComparison.lean`.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Section 8.2. The book compares `X`
  with a sum of independent families; here the Gibbs average of the overlap term is bounded
  directly. The constants are therefore different from those of the book.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {α Ω : Type*} [Fintype α] [Nonempty α] [MeasurableSpace Ω] {P : Measure Ω}

omit [MeasurableSpace Ω] in
/-- The sum of the squared Gibbs weights is at most `n⁻³ ∑ a, ∑ b, exp (2 (y a - y b))`. -/
theorem sum_sq_exp_div_sum_exp_le (y : α → ℝ) :
    ∑ a, (Real.exp (y a) / ∑ b, Real.exp (y b)) ^ 2 ≤
      (∑ a, ∑ b, Real.exp (2 * (y a - y b))) / (Fintype.card α : ℝ) ^ 3 := by
  set Z := ∑ b, Real.exp (y b)
  have hn : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have key : (Fintype.card α : ℝ) ^ 3 ≤ Z ^ 2 * ∑ b, Real.exp (-(2 * y b)) := by
    have h := (convexOn_zpow (𝕜 := ℝ) (-2)).map_sum_le (t := Finset.univ)
      (w := fun _ : α => (Fintype.card α : ℝ)⁻¹) (p := fun b => Real.exp (y b))
      (fun _ _ => by positivity) (by simp) (fun b _ => Real.exp_pos _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at h
    have h2 (b : α) : Real.exp (y b) ^ (-2 : ℤ) = Real.exp (-(2 * y b)) := by
      rw [zpow_neg, zpow_ofNat, ← Real.exp_natCast_mul, ← Real.exp_neg]
      norm_num
    simp only [h2] at h
    rw [zpow_neg, zpow_ofNat, mul_pow, mul_inv, inv_pow, inv_inv] at h
    have h3 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Fintype.card α : ℝ) * Z ^ 2)
    field_simp at h3
    linarith
  simp only [div_pow, ← Finset.sum_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : ∑ a, ∑ b, Real.exp (2 * (y a - y b)) =
      (∑ a, Real.exp (y a) ^ 2) * ∑ b, Real.exp (-(2 * y b)) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf
  rw [h4, mul_assoc, mul_comm (∑ b, Real.exp (-(2 * y b)))]
  exact mul_le_mul_of_nonneg_left key (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The mean over two independent samples of a Gibbs measure on a finite set of the function that is
`0` if the samples agree and `K` otherwise. -/
theorem integral_ite_eq_count_tilted [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (y : α → ℝ) (K : ℝ) :
    ∫ σ : Fin 2 → α, (if σ 0 = σ 1 then 0 else K)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted y) =
      K * (1 - ∑ a, (Real.exp (y a) / ∑ b, Real.exp (y b)) ^ 2) := by
  rw [integral_pi_fin_two_count_tilted y fun a a' => if a = a' then 0 else K]
  have h1 := sum_exp_div_sum_exp y
  set w := fun a => Real.exp (y a) / ∑ b, Real.exp (y b)
  have h2 (a : α) : ∑ a', w a * (w a' * if a = a' then 0 else K) = K * (w a - w a ^ 2) := by
    have h3 (a' : α) : w a * (w a' * if a = a' then 0 else K) =
        K * w a * w a' - if a = a' then K * w a * w a' else 0 := by
      split_ifs <;> ring
    simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [show ∑ i, w i = 1 from h1]
    ring
  have hw (a : α) : Real.exp (y a) / ∑ b, Real.exp (y b) = w a := rfl
  simp only [hw, mul_assoc, h2]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, show ∑ i, w i = 1 from h1]

/-- If the centered Gaussian field `X` on `n` points has variances at most `d`, then the mean sum of
the squared Gibbs weights of `r X`, `|r| ≤ 1`, is at most `exp (8 d) / n`. -/
theorem integral_sum_sq_exp_div_sum_exp_le {X : α → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω a => X a ω) P) (hX0 : ∀ a, ∫ ω, X a ω ∂P = 0) {d : ℝ}
    (hd : ∀ a, ∫ ω, X a ω ^ 2 ∂P ≤ d) {r : ℝ} (hr : r ^ 2 ≤ 1) :
    ∫ ω, ∑ a, (Real.exp (r * X a ω) / ∑ b, Real.exp (r * X b ω)) ^ 2 ∂P ≤
      Real.exp (8 * d) / Fintype.card α := by
  have := hX.isProbabilityMeasure
  have hn : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hm (a : α) : MemLp (X a) 2 P := (hX.eval a).memLp_two
  have hG (a b : α) : HasGaussianLaw (fun ω => X a ω - X b ω) P := (hX.prodMk a b).fun_sub
  have he (a b : α) (ω : Ω) : Real.exp (2 * (r * X a ω - r * X b ω)) =
      Real.exp (2 * r * (X a ω - X b ω)) := by ring_nf
  have hi (a b : α) : Integrable (fun ω => Real.exp (2 * (r * X a ω - r * X b ω))) P := by
    simpa only [he] using (hG a b).integrable_exp_mul_gaussianReal (2 * r)
  have hab (a b : α) : ∫ ω, Real.exp (2 * (r * X a ω - r * X b ω)) ∂P ≤ Real.exp (8 * d) := by
    simp only [he]
    rw [integral_exp_mul_of_hasGaussianLaw (hG a b), integral_sub ((hm a).integrable one_le_two)
      ((hm b).integrable one_le_two), hX0, hX0]
    have h1 : Var[fun ω => X a ω - X b ω; P] ≤ 4 * d := by
      refine (variance_le_expectation_sq ((hm a).sub (hm b)).aestronglyMeasurable).trans ?_
      have hpt (ω : Ω) : (X a ω - X b ω) ^ 2 ≤ 2 * X a ω ^ 2 + 2 * X b ω ^ 2 := by
        linarith [sq_nonneg (X a ω + X b ω)]
      have h2 : ∫ ω, (X a ω - X b ω) ^ 2 ∂P ≤ ∫ ω, (2 * X a ω ^ 2 + 2 * X b ω ^ 2) ∂P :=
        integral_mono ((hm a).sub (hm b)).integrable_sq
          (((hm a).integrable_sq.const_mul 2).add ((hm b).integrable_sq.const_mul 2)) hpt
      rw [integral_add ((hm a).integrable_sq.const_mul 2) ((hm b).integrable_sq.const_mul 2),
        integral_const_mul, integral_const_mul] at h2
      exact h2.trans (by linarith [hd a, hd b])
    refine Real.exp_le_exp.2 ?_
    have h3 := variance_nonneg (fun ω => X a ω - X b ω) P
    nlinarith [mul_le_mul_of_nonneg_left hr h3]
  have hint : Integrable (fun ω => (∑ a, ∑ b, Real.exp (2 * (r * X a ω - r * X b ω))) /
      (Fintype.card α : ℝ) ^ 3) P :=
    (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b).div_const _
  refine (integral_mono_of_nonneg (.of_forall fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hint (.of_forall fun ω => sum_sq_exp_div_sum_exp_le fun a => r * X a ω)).trans ?_
  rw [integral_div, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  simp only [integral_finsetSum _ fun b _ => hi _ b]
  rw [div_le_div_iff₀ (by positivity) hn]
  have h5 : ∑ a, ∑ b, ∫ ω, Real.exp (2 * (r * X a ω - r * X b ω)) ∂P ≤
      (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) * Real.exp (8 * d)) := by
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hab a b).trans_eq ?_
    simp
  calc _ ≤ _ := mul_le_mul_of_nonneg_right h5 hn.le
    _ = _ := by ring

/-- **A lower bound for the mean log-sum-exp of a weakly correlated Gaussian family.** If `X` is a
centered Gaussian family on `n` points with variances in `[b, d]` and covariances at most `c ≤ b`,
then `𝔼 log ∑ a, exp (X a) ≥ log n + ((b - c) / 2) (1 - exp (8 d) / n)`. -/
theorem log_card_add_le_integral_log_sum_exp {X : α → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω a => X a ω) P) (hX0 : ∀ a, ∫ ω, X a ω ∂P = 0) {b c d : ℝ}
    (hcb : c ≤ b) (hb : ∀ a, b ≤ ∫ ω, X a ω ^ 2 ∂P) (hd : ∀ a, ∫ ω, X a ω ^ 2 ∂P ≤ d)
    (hc : ∀ a a', a ≠ a' → ∫ ω, X a ω * X a' ω ∂P ≤ c) :
    Real.log (Fintype.card α) + (b - c) / 2 * (1 - Real.exp (8 * d) / Fintype.card α) ≤
      ∫ ω, Real.log (∑ a, Real.exp (X a ω)) ∂P := by
  classical
  let _ : MeasurableSpace α := ⊤
  have := hX.isProbabilityMeasure
  have hY : HasGaussianLaw (fun (_ : Unit) (_ : α) => (0 : ℝ)) (Measure.dirac ()) := by
    refine ⟨aemeasurable_const, ?_⟩
    rw [Measure.map_const, measure_univ, one_smul]
    infer_instance
  let S : Ω → ℝ → ℝ := fun ω r => ∑ a, (Real.exp (r * X a ω) / ∑ b, Real.exp (r * X b ω)) ^ 2
  have hS (r : ℝ) : Integrable (fun ω => S ω r) P := by
    have hXm (a : α) : AEMeasurable (X a) P := (hX.eval a).aemeasurable
    refine Integrable.of_bound (C := Fintype.card α) (by fun_prop) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun a _ => ?_).trans (by simp)
    refine pow_le_one₀ (by positivity) (div_le_one_of_le₀ ?_ (by positivity))
    exact Finset.single_le_sum (f := fun b => Real.exp (r * X b ω)) (fun _ _ => (Real.exp_pos _).le)
      (Finset.mem_univ a)
  have key := integral_log_sum_exp_sub_le_of_forall_integral_le (P₀ := Measure.dirac ())
    (δ := -(b - c) * (1 - Real.exp (8 * d) / Fintype.card α))
    hX hY hX0 (by simp) (B := fun _ _ => 0) (fun _ => integrable_const _)
    (e := fun a a' => if a = a' then 0 else -(b - c)) (fun a a' => ?_) fun s _ => ?_
  · rw [integral_fun_snd (ν := P) fun ω => Real.log (∑ a, Real.exp (X a ω + 0))] at key
    simp only [add_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      integral_const, probReal_univ, one_smul] at key
    linarith
  · split_ifs with h
    · subst h; simp
    · have h1 := hb a
      have h2 := hc a a' h
      simp only [pow_two] at h1
      simp only [mul_zero, integral_zero]
      linarith
  · have hrep (x : Unit × Ω × Unit) : ∫ σ : Fin 2 → α, (if σ 0 = σ 1 then 0 else -(b - c))
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
          Real.cos s * X a x.2.1 + Real.sin s * 0 + 0) = -(b - c) * (1 - S x.2.1 (Real.cos s)) := by
      simp only [mul_zero, add_zero]
      exact integral_ite_eq_count_tilted _ _
    have h0 := integral_const_sub_of_isProbabilityMeasure P 1 _ (hS (Real.cos s))
    simp only [hrep]
    rw [integral_const_mul, integral_fun_snd (ν := P.prod (Measure.dirac ()))
      fun z : Ω × Unit => 1 - S z.1 (Real.cos s), integral_fun_fst fun ω => 1 - S ω (Real.cos s)]
    simp only [probReal_univ, one_smul, h0]
    have h1 := integral_sum_sq_exp_div_sum_exp_le hX hX0 hd (Real.cos_sq_le_one s)
    exact mul_le_mul_of_nonpos_left (sub_le_sub_left h1 1) (by linarith)

/-- **Paley-Zygmund for a finite family.** For nonnegative numbers `x a`,
`(∑ a, x a)² ≤ 4 #{a | (∑ x) / (2 n) < x a} ∑ a, x a²`. -/
theorem _root_.Finset.sq_sum_le_four_mul_card_filter_mul_sum_sq {x : α → ℝ} (hx : ∀ a, 0 ≤ x a) :
    (∑ a, x a) ^ 2 ≤
      4 * (Finset.univ.filter fun a => (∑ a, x a) / (2 * Fintype.card α) < x a).card *
        ∑ a, x a ^ 2 := by
  have hn : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  set T := ∑ a, x a
  set A := Finset.univ.filter fun a => T / (2 * Fintype.card α) < x a
  have h1 : ∑ a ∈ Finset.univ.filter (fun a => ¬T / (2 * Fintype.card α) < x a), x a ≤ T / 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (T / (2 * Fintype.card α)) fun a ha =>
      not_lt.1 (Finset.mem_filter.1 ha).2).trans ?_
    rw [nsmul_eq_mul]
    have hT : 0 ≤ T := Finset.sum_nonneg fun a _ => hx a
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _))
      (by positivity)).trans_eq ?_
    field_simp
  have h2 : T / 2 ≤ ∑ a ∈ A, x a := by
    have := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun a => T / (2 * Fintype.card α) < x a) x
    linarith
  have h3 : (T / 2) ^ 2 ≤ A.card * ∑ a, x a ^ 2 := by
    refine (pow_le_pow_left₀ (by have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => hx a
                                 positivity) h2 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  linarith

/-- The deterministic step: if `∑ a, exp (y a) ≥ n exp (D / 8)` and
`∑ a, exp (2 y a) ≤ n exp (3 V)` with `D ≥ 12`, then more than `n exp (-3 V)` of the numbers
`y a` are larger than `D / 16`. -/
theorem lt_card_filter_of_sum_exp {y : α → ℝ} {D V : ℝ} (hD : 12 ≤ D)
    (h1 : Fintype.card α * Real.exp (D / 8) ≤ ∑ a, Real.exp (y a))
    (h2 : ∑ a, Real.exp (2 * y a) ≤ Fintype.card α * Real.exp (3 * V)) :
    Fintype.card α * Real.exp (-(3 * V)) < (Finset.univ.filter fun a => D / 16 < y a).card := by
  have hn : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hlog2 : 2 < Real.exp (D / 16) := by
    refine (Real.log_lt_iff_lt_exp two_pos).1 ?_
    linarith [Real.log_two_lt_d9]
  have hsub : (Finset.univ.filter fun a => (∑ a, Real.exp (y a)) / (2 * Fintype.card α) <
      Real.exp (y a)) ⊆ Finset.univ.filter fun a => D / 16 < y a := by
    refine Finset.monotone_filter_right _ fun a _ ha => Real.exp_lt_exp.1 (lt_of_le_of_lt ?_ ha)
    rw [le_div_iff₀ (by positivity)]
    have h9 : Real.exp (D / 8) = Real.exp (D / 16) * Real.exp (D / 16) := by
      rw [← Real.exp_add]; ring_nf
    rw [h9] at h1
    have h10 := mul_lt_mul_of_pos_left hlog2 (mul_pos hn (Real.exp_pos (D / 16)))
    linarith
  have hPZ := Finset.sq_sum_le_four_mul_card_filter_mul_sum_sq (x := fun a => Real.exp (y a))
    fun a => (Real.exp_pos _).le
  have hsq (a : α) : Real.exp (y a) ^ 2 = Real.exp (2 * y a) := by
    rw [← Real.exp_natCast_mul]; norm_num
  simp only [hsq] at hPZ
  have hc : ((Finset.univ.filter fun a => (∑ a, Real.exp (y a)) / (2 * Fintype.card α) <
      Real.exp (y a)).card : ℝ) ≤ (Finset.univ.filter fun a => D / 16 < y a).card :=
    Nat.cast_le.2 (Finset.card_le_card hsub)
  set m : ℝ := ((Finset.univ.filter fun a => D / 16 < y a).card : ℝ)
  have h11 : (Fintype.card α * Real.exp (D / 8)) ^ 2 ≤
      4 * m * (Fintype.card α * Real.exp (3 * V)) :=
    (pow_le_pow_left₀ (by positivity) h1 2).trans (hPZ.trans (by gcongr))
  have h12 : 4 < Real.exp (D / 8) ^ 2 := by
    have h13 : Real.exp (D / 8) = Real.exp (D / 16) ^ 2 := by
      rw [← Real.exp_natCast_mul]; ring_nf
    have h16 : 4 < Real.exp (D / 8) := by rw [h13]; nlinarith
    nlinarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  have h14 : (Fintype.card α : ℝ) * (Fintype.card α * Real.exp (D / 8) ^ 2) ≤
      Fintype.card α * (4 * (m * Real.exp (3 * V))) := by linarith
  have h15 := le_of_mul_le_mul_left h14 hn
  nlinarith

/-- For a centered Gaussian field on `n` points with variances at most `d`, the sum
`∑ a, exp (2 X a)` is at least `n exp (3 d)` with probability at most `exp (-d)`. -/
theorem measureReal_le_sum_exp_two_mul_le {X : α → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω a => X a ω) P) (hX0 : ∀ a, ∫ ω, X a ω ∂P = 0) {d : ℝ}
    (hd : ∀ a, ∫ ω, X a ω ^ 2 ∂P ≤ d) :
    P.real {ω | Fintype.card α * Real.exp (3 * d) ≤ ∑ a, Real.exp (2 * X a ω)} ≤
      Real.exp (-d) := by
  have := hX.isProbabilityMeasure
  have hn : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hi (a : α) := (hX.eval a).integrable_exp_mul_gaussianReal 2
  have h1 : ∫ ω, ∑ a, Real.exp (2 * X a ω) ∂P ≤ Fintype.card α * Real.exp (2 * d) := by
    rw [integral_finsetSum _ fun a _ => hi a]
    refine (Finset.sum_le_card_nsmul _ _ (Real.exp (2 * d)) fun a _ => ?_).trans_eq (by simp)
    rw [integral_exp_mul_of_hasGaussianLaw (hX.eval a), hX0]
    refine Real.exp_le_exp.2 ?_
    have h2 := (variance_le_expectation_sq
      (hX.eval a).memLp_two.aestronglyMeasurable).trans (hd a)
    linarith
  have h2 := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => Finset.sum_nonneg
    fun a _ => (Real.exp_pos (2 * X a ω)).le) (integrable_finsetSum _ fun a _ => hi a)
    (Fintype.card α * Real.exp (3 * d))).trans h1
  have h3 : (Fintype.card α : ℝ) * Real.exp (2 * d) =
      Fintype.card α * Real.exp (3 * d) * Real.exp (-d) := by
    rw [mul_assoc, ← Real.exp_add]; ring_nf
  rw [h3] at h2
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- The log-partition function of a weakly correlated centered Gaussian field on `n` points is
larger than `log n + (b - c) / 8` outside an event of small probability. -/
theorem measureReal_log_sum_exp_le_le_exp {X : α → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω a => X a ω) P) (hX0 : ∀ a, ∫ ω, X a ω ∂P = 0) {b c d : ℝ}
    (hcb : c ≤ b) (hb : ∀ a, b ≤ ∫ ω, X a ω ^ 2 ∂P) (hd : ∀ a, ∫ ω, X a ω ^ 2 ∂P ≤ d)
    (hc : ∀ a a', a ≠ a' → ∫ ω, X a ω * X a' ω ∂P ≤ c) (hd1 : 1 ≤ d)
    (hn : 16 * d ≤ Real.log (Fintype.card α)) :
    P.real {ω | Real.log (∑ a, Real.exp (X a ω)) ≤
        Real.log (Fintype.card α) + (b - c) / 8} ≤
      Real.exp (-((b - c) ^ 2 / (256 * d))) := by
  have hn0 : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hcard : Real.exp (8 * d) / Fintype.card α ≤ 1 / 2 := by
    have h1 : Real.exp (16 * d) ≤ Fintype.card α := (Real.le_log_iff_exp_le hn0).1 hn
    have h2 : Real.exp (16 * d) = Real.exp (8 * d) * Real.exp (8 * d) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : 2 ≤ Real.exp (8 * d) := by linarith [Real.add_one_le_exp (8 * d)]
    rw [div_le_div_iff₀ hn0 two_pos]
    rw [h2] at h1
    linarith [mul_le_mul_of_nonneg_left h3 (Real.exp_pos (8 * d)).le]
  have hmean := log_card_add_le_integral_log_sum_exp hX hX0 hcb hb hd hc
  have hm : (b - c) / 2 * (1 / 2) ≤ (b - c) / 2 * (1 - Real.exp (8 * d) / Fintype.card α) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have := hX.isProbabilityMeasure
  have h1 := (hasSubgaussianMGF_log_sum_exp hX hd fun _ => 0).neg.measure_ge_le
    (by linarith : 0 ≤ (b - c) / 8)
  simp only [add_zero] at h1
  refine (measureReal_mono fun ω hω => ?_).trans (h1.trans_eq (congrArg _ ?_))
  · simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hω ⊢
    linarith
  · rw [NNReal.coe_mul, Real.coe_toNNReal _ (by linarith)]
    push_cast
    field_simp
    ring

/-- **Many values of a weakly correlated Gaussian family are large.** Let `X` be a centered Gaussian
family on `n` points with variances in `[b, d]` and covariances at most `c`, where `0 ≤ c`,
`b - c ≥ 12` and `log n ≥ 16 d`. Then at most `n exp (-3 d)` of the values are larger than
`(b - c) / 16` only with probability at most `2 exp (-(b - c)² / (256 d))`. -/
theorem measureReal_card_filter_lt_le_le_exp {X : α → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω a => X a ω) P) (hX0 : ∀ a, ∫ ω, X a ω ∂P = 0) {b c d : ℝ}
    (hc0 : 0 ≤ c) (hbc : 12 ≤ b - c) (hb : ∀ a, b ≤ ∫ ω, X a ω ^ 2 ∂P)
    (hd : ∀ a, ∫ ω, X a ω ^ 2 ∂P ≤ d) (hc : ∀ a a', a ≠ a' → ∫ ω, X a ω * X a' ω ∂P ≤ c)
    (hn : 16 * d ≤ Real.log (Fintype.card α)) :
    P.real {ω | ((Finset.univ.filter fun a => (b - c) / 16 < X a ω).card : ℝ) ≤
        Fintype.card α * Real.exp (-(3 * d))} ≤
      2 * Real.exp (-((b - c) ^ 2 / (256 * d))) := by
  have := hX.isProbabilityMeasure
  have hn0 : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hbd : b ≤ d := (hb (Classical.arbitrary α)).trans (hd _)
  have hsub : {ω | ((Finset.univ.filter fun a => (b - c) / 16 < X a ω).card : ℝ) ≤
        Fintype.card α * Real.exp (-(3 * d))} ⊆
      {ω | Real.log (∑ a, Real.exp (X a ω)) ≤ Real.log (Fintype.card α) + (b - c) / 8} ∪
        {ω | Fintype.card α * Real.exp (3 * d) ≤ ∑ a, Real.exp (2 * X a ω)} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon hω
    have h1 : Fintype.card α * Real.exp ((b - c) / 8) ≤ ∑ a, Real.exp (X a ω) := by
      have hpos : 0 < ∑ a, Real.exp (X a ω) :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      rw [← Real.log_le_log_iff (by positivity) hpos, Real.log_mul hn0.ne' (Real.exp_pos _).ne',
        Real.log_exp]
      exact hcon.1.le
    exact absurd (lt_card_filter_of_sum_exp hbc h1 hcon.2.le) (not_lt.2 hω)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  have h1 := measureReal_log_sum_exp_le_le_exp hX hX0 (by linarith) hb hd hc (by linarith) hn
  have h2 := measureReal_le_sum_exp_two_mul_le hX hX0 hd
  have h3 : Real.exp (-d) ≤ Real.exp (-((b - c) ^ 2 / (256 * d))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ (by linarith)]
    have h4 : (b - c) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [sq_nonneg d]
  linarith

/-- **Talagrand's Theorem 8.2.4 with explicit constants.** Let `u` be a centered Gaussian family on
`n` points with variances in `[b, d]` and covariances at most `c`, where `0 ≤ c`. If `s > 0`,
`(b - c) s² ≥ 12` and `16 d s² ≤ log n`, then at most `n exp (-3 d s²)` of the values are larger
than `(b - c) s / 16` with probability at most `2 exp (-(b - c)² s² / (256 d))`. -/
theorem measureReal_card_filter_mul_lt_le_le_exp {u : α → Ω → ℝ}
    (hu : HasGaussianLaw (fun ω a => u a ω) P) (hu0 : ∀ a, ∫ ω, u a ω ∂P = 0) {b c d s : ℝ}
    (hc0 : 0 ≤ c) (hb : ∀ a, b ≤ ∫ ω, u a ω ^ 2 ∂P) (hd : ∀ a, ∫ ω, u a ω ^ 2 ∂P ≤ d)
    (hc : ∀ a a', a ≠ a' → ∫ ω, u a ω * u a' ω ∂P ≤ c) (hs : 0 < s) (hs1 : 12 ≤ (b - c) * s ^ 2)
    (hs2 : 16 * d * s ^ 2 ≤ Real.log (Fintype.card α)) :
    P.real {ω | ((Finset.univ.filter fun a => (b - c) * s / 16 < u a ω).card : ℝ) ≤
        Fintype.card α * Real.exp (-(3 * d * s ^ 2))} ≤
      2 * Real.exp (-((b - c) ^ 2 * s ^ 2 / (256 * d))) := by
  have h2 (a a' : α) : ∫ ω, s * u a ω * (s * u a' ω) ∂P = s ^ 2 * ∫ ω, u a ω * u a' ω ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω => by ring)
  have hsq (a : α) : ∫ ω, (s * u a ω) ^ 2 ∂P = s ^ 2 * ∫ ω, u a ω ^ 2 ∂P := by
    simp only [mul_pow, integral_const_mul]
  have key := measureReal_card_filter_lt_le_le_exp (hu.fun_smul s)
    (fun a => by simp [integral_const_mul, hu0]) (b := s ^ 2 * b) (c := s ^ 2 * c) (d := s ^ 2 * d)
    (by positivity) (by linarith)
    (fun a => (mul_le_mul_of_nonneg_left (hb a) (sq_nonneg s)).trans_eq (hsq a).symm)
    (fun a => (hsq a).trans_le (mul_le_mul_of_nonneg_left (hd a) (sq_nonneg s)))
    (fun a a' h => (h2 a a').trans_le (mul_le_mul_of_nonneg_left (hc a a' h) (sq_nonneg s)))
    (by linarith)
  have h3 (ω : Ω) (a : α) : (s ^ 2 * b - s ^ 2 * c) / 16 < s * u a ω ↔
      (b - c) * s / 16 < u a ω := by
    rw [show (s ^ 2 * b - s ^ 2 * c) / 16 = s * ((b - c) * s / 16) by ring,
      mul_lt_mul_iff_right₀ hs]
  simp only [Pi.smul_apply, smul_eq_mul, h3] at key
  convert key using 4
  · ring_nf
  · field_simp

/-- **Talagrand's Corollary 8.2.5 with explicit constants.** Let `u` be a centered Gaussian family
on `n` points with variances in `[b, d]` and covariances at most `c`, where `0 ≤ c < b`. If `ε > 0`
satisfies `n^{-3/16} ≤ ε`, `36 d ≤ (b - c) log (1/ε)` and `768 d τ² ≤ (b - c)² log (1/ε)`, then at
most `ε n` of the values are at least `τ` with probability at most
`2 ε ^ ((b - c)² / (768 d²))`. -/
theorem measureReal_card_filter_le_le_rpow {u : α → Ω → ℝ}
    (hu : HasGaussianLaw (fun ω a => u a ω) P) (hu0 : ∀ a, ∫ ω, u a ω ∂P = 0) {b c d ε τ : ℝ}
    (hc0 : 0 ≤ c) (hcb : c < b) (hb : ∀ a, b ≤ ∫ ω, u a ω ^ 2 ∂P)
    (hd : ∀ a, ∫ ω, u a ω ^ 2 ∂P ≤ d) (hc : ∀ a a', a ≠ a' → ∫ ω, u a ω * u a' ω ∂P ≤ c)
    (hε : 0 < ε) (hε1 : 36 * d ≤ (b - c) * Real.log ε⁻¹)
    (hε2 : 16 * Real.log ε⁻¹ ≤ 3 * Real.log (Fintype.card α))
    (hτ : 768 * d * τ ^ 2 ≤ (b - c) ^ 2 * Real.log ε⁻¹) :
    P.real {ω | ((Finset.univ.filter fun a => τ ≤ u a ω).card : ℝ) ≤ ε * Fintype.card α} ≤
      2 * ε ^ ((b - c) ^ 2 / (768 * d ^ 2)) := by
  have := hu.isProbabilityMeasure
  have hd0 : 0 < d := by linarith [(hb (Classical.arbitrary α)).trans (hd _)]
  set l := Real.log ε⁻¹ with hl
  have hl0 : 0 < l := pos_of_mul_pos_right (by linarith) (by linarith : (0 : ℝ) ≤ b - c)
  set s := √(l / (3 * d))
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = l / (3 * d) := Real.sq_sqrt (by positivity)
  have hds : 3 * d * s ^ 2 = l := by rw [hs2]; field_simp
  have hτs : τ ≤ (b - c) * s / 16 := by
    have h1 : τ ^ 2 ≤ ((b - c) * s / 16) ^ 2 := by
      have h2 : ((b - c) * s / 16) ^ 2 = (b - c) ^ 2 * l / (768 * d) := by
        rw [div_pow, mul_pow, hs2]; field_simp; ring
      rw [h2, le_div_iff₀ (by positivity)]
      linarith
    have h3 : 0 ≤ (b - c) * s / 16 := by have := sub_pos.2 hcb; positivity
    exact (abs_le_of_sq_le_sq' h1 h3).2
  have hε' : Real.exp (-l) = ε := by rw [hl, Real.log_inv, neg_neg, Real.exp_log hε]
  have key := measureReal_card_filter_mul_lt_le_le_exp hu hu0 hc0 hb hd hc hs
    (by rw [hs2, mul_div_assoc', le_div_iff₀ (by positivity)]; linarith) (by linarith)
  rw [hds, hε'] at key
  refine (measureReal_mono fun ω hω => ?_).trans (key.trans_eq ?_)
  · refine le_trans ?_ (hω.trans_eq (mul_comm _ _))
    exact Nat.cast_le.2 (Finset.card_le_card (Finset.monotone_filter_right _
      fun a _ ha => hτs.trans (le_of_lt ha)))
  · rw [Real.rpow_def_of_pos hε, show Real.log ε = -l by rw [hl, Real.log_inv, neg_neg], hs2]
    congr 2
    field_simp
    ring

end ProbabilityTheory
