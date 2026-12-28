/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.SignPatternCount
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Moments.Variance

/-!
# The probability that random symmetric half-spaces have a common point

Let `x 0, …, x n` be random vectors in a Euclidean space of dimension `N`. Suppose that their joint
law does not change when some of them change sign, and that almost surely they are in general
position. Wendel's theorem says that the half-spaces `{y | 0 < ⟪x i, y⟫}` have a common point with
probability `2 ^ (-n) ∑ k < N, n.choose k`, whatever the law is.

Independent vectors with symmetric laws satisfy the hypotheses if no law charges a proper subspace.
At `n + 1 = 2 N` the probability is `1 / 2`. Below and above this number of vectors it tends to
one and to zero, with an exponential rate.

## Main results

* `MeasureTheory.measureReal_exists_forall_inner_pos_eq`: Wendel's theorem.
* `MeasureTheory.ae_pi_linearIndepOn`: independent vectors are in general position.
* `MeasureTheory.measureReal_pi_exists_forall_inner_pos_eq`: Wendel's theorem for independent
  vectors.
* `Nat.sum_range_choose_div_two_pow_le`, `Nat.one_sub_sum_range_choose_div_two_pow_le`: the two
  tails of the formula.

## References

* J. G. Wendel, *A problem in geometric probability*, Math. Scand. 11 (1962), 109-111.
* T. M. Cover, *Geometrical and statistical properties of systems of linear inequalities with
  applications in pattern recognition*, IEEE Trans. Electronic Computers 14 (1965), 326-334.
-/

public section

open Module Function Set
open scoped RealInnerProductSpace

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Count

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Independent vectors give independent functionals. -/
private theorem linearIndepOn_innerₗ {ι : Type*} {x : ι → E} {s : Set ι}
    (h : LinearIndepOn ℝ x s) : LinearIndepOn ℝ (fun i => innerₗ E (x i)) s := by
  refine h.map_injOn (innerₗ E) fun a _ b _ hab => ?_
  refine ext_inner_right ℝ fun y => ?_
  simpa using LinearMap.congr_fun hab y

/-- **Cover's function counting theorem** for vectors in a Euclidean space. -/
theorem ncard_exists_forall_inner_pos {n : ℕ} {x : Fin (n + 1) → E}
    (hx : ∀ s : Finset (Fin (n + 1)), s.card ≤ finrank ℝ E → LinearIndepOn ℝ x s) :
    {ε : Fin (n + 1) → ℤˣ | ∃ y : E, ∀ i, 0 < ⟪ε i • x i, y⟫}.ncard =
      2 * ∑ k ∈ Finset.range (finrank ℝ E), n.choose k := by
  rw [← Dual.ncard_signPatterns (fun i => innerₗ E (x i))
    fun s hs => linearIndepOn_innerₗ (hx s hs)]
  congr 1
  ext ε
  refine exists_congr fun y => forall_congr' fun i => ?_
  rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]

/-- In general position, half-spaces whose closures have a common point other than the origin have a
common point. -/
theorem exists_forall_inner_pos_of_forall_inner_nonneg {ι : Type*} [Finite ι] {x : ι → E}
    (hx : ∀ s : Finset ι, s.card ≤ finrank ℝ E → LinearIndepOn ℝ x s) {y : E} (hy : y ≠ 0)
    (h : ∀ i, 0 ≤ ⟪x i, y⟫) : ∃ z, ∀ i, 0 < ⟪x i, z⟫ :=
  Dual.exists_forall_pos_of_forall_nonneg (f := fun i => innerₗ E (x i))
    (fun s hs => linearIndepOn_innerₗ (hx s hs)) hy h

end Count

/-- The set of the families of half-spaces with a common point is open. -/
theorem isOpen_setOf_exists_forall_inner_pos (ι : Type*) [Finite ι] :
    IsOpen {x : ι → E | ∃ y, ∀ i, 0 < ⟪x i, y⟫} := by
  simp only [ofPred_exists, ofPred_forall]
  exact isOpen_iUnion fun y => isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (by fun_prop)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- **Wendel's theorem.** If the joint law of `n + 1` random vectors in a space of dimension `N` is
invariant under changes of sign of the vectors, and the vectors are almost surely in general
position, then the half-spaces `{y | 0 < ⟪x i, y⟫}` have a common point with probability
`2 ^ (-n) ∑ k < N, n.choose k`. -/
theorem measureReal_exists_forall_inner_pos_eq {n : ℕ} {μ : Measure (Fin (n + 1) → E)}
    [IsProbabilityMeasure μ]
    (hsymm : ∀ ε : Fin (n + 1) → ℤˣ, MeasurePreserving (fun x i => ε i • x i) μ μ)
    (hgen : ∀ᵐ x ∂μ, ∀ s : Finset (Fin (n + 1)), s.card ≤ finrank ℝ E → LinearIndepOn ℝ x s) :
    μ.real {x | ∃ y, ∀ i, 0 < ⟪x i, y⟫} =
      (∑ k ∈ Finset.range (finrank ℝ E), n.choose k : ℕ) / 2 ^ n := by
  set S : Set (Fin (n + 1) → E) := {x | ∃ y, ∀ i, 0 < ⟪x i, y⟫} with hS
  have hSm : MeasurableSet S := (isOpen_setOf_exists_forall_inner_pos _).measurableSet
  let F : (Fin (n + 1) → E) → ℝ := S.indicator fun _ => 1
  have hflip (ε : Fin (n + 1) → ℤˣ) : ∫ x, F (fun i => ε i • x i) ∂μ = μ.real S := by
    rw [← integral_indicator_one hSm]
    exact (hsymm ε).integral_comp_of_aestronglyMeasurable
      (aestronglyMeasurable_const.indicator hSm)
  have hcount : ∀ᵐ x ∂μ, ∑ ε : Fin (n + 1) → ℤˣ, F (fun i => ε i • x i) =
      (2 * ∑ k ∈ Finset.range (finrank ℝ E), n.choose k : ℕ) := by
    classical
    filter_upwards [hgen] with x hx
    rw [← ncard_exists_forall_inner_pos hx, ncard_eq_toFinset_card']
    simp only [F, indicator_apply]
    rw [Finset.sum_boole]
    congr 2
    ext ε
    simp [S]
  have hint (ε : Fin (n + 1) → ℤˣ) : Integrable (fun x => F (fun i => ε i • x i)) μ :=
    (hsymm ε).integrable_comp_of_integrable ((integrable_const (1 : ℝ)).indicator hSm)
  have h1 := integral_congr_ae hcount
  rw [integral_finsetSum _ fun ε _ => hint ε, integral_const, probReal_univ, one_smul] at h1
  simp only [hflip, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_units_int,
    Fintype.card_fin, nsmul_eq_mul] at h1
  rw [eq_div_iff (by positivity)]
  push_cast at h1 ⊢
  rw [pow_succ] at h1
  linarith

section Independent

variable {ι : Type*} [Fintype ι]

/-- A vector whose law does not charge the proper subspaces is almost surely independent of a given
small family. -/
private theorem ae_pi_linearIndepOn_finset (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i (W : Submodule ℝ E), W ≠ ⊤ → μ i W = 0) (s : Finset ι)
    (hs : s.card ≤ finrank ℝ E) : ∀ᵐ x ∂Measure.pi μ, LinearIndepOn ℝ x s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hs
    have hm : MeasurableSet {x : ι → E | LinearIndepOn ℝ x (insert a s : Finset ι)} := by
      have h1 : Continuous fun (x : ι → E) (i : ((insert a s : Finset ι) : Set ι)) => x i := by
        fun_prop
      exact ((isOpen_setOfPred_linearIndependent (𝕜 := ℝ)).preimage h1).measurableSet
    have h2 := TauCeti.measurePreserving_update_prod_pi μ a
    rw [← h2.map_eq, ae_map_iff h2.measurable.aemeasurable hm]
    refine (Measure.ae_prod_iff_ae_ae (h2.measurable hm)).2 ?_
    filter_upwards [ih (by omega)] with x hx
    have hW : Submodule.span ℝ (x '' s) ≠ ⊤ := fun h => by
      have h3 := finrank_span_le_card (R := ℝ) (x '' (s : Set ι))
      rw [h, finrank_top] at h3
      have h4 := h3.trans ((toFinset_card (x '' (s : Set ι))).le.trans
        (by simpa using Finset.card_image_le (s := s) (f := x)))
      omega
    refine (measure_eq_zero_iff_ae_notMem.1 (hμ a _ hW)).mono fun t ht => ?_
    have h5 : EqOn (update x a t) x s := fun i hi => update_of_ne (ne_of_mem_of_not_mem hi ha) _ _
    rw [Finset.coe_insert]
    refine LinearIndepOn.insert (hx.congr h5.symm) ?_
    rwa [h5.image_eq, update_self]

/-- **Independent vectors are in general position**, if no law charges a proper subspace. -/
theorem ae_pi_linearIndepOn (μ : ι → Measure E) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i (W : Submodule ℝ E), W ≠ ⊤ → μ i W = 0) :
    ∀ᵐ x ∂Measure.pi μ, ∀ s : Finset ι, s.card ≤ finrank ℝ E → LinearIndepOn ℝ x s :=
  ae_all_iff.2 fun s => Filter.eventually_imp_distrib_left.2 (ae_pi_linearIndepOn_finset μ hμ s)

end Independent

/-- **Wendel's theorem for independent vectors.** The laws have to be symmetric and must not charge
proper subspaces, but they may differ. -/
theorem measureReal_pi_exists_forall_inner_pos_eq {n : ℕ} (μ : Fin (n + 1) → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (hneg : ∀ i, (μ i).map (fun x => -x) = μ i)
    (hμ : ∀ i (W : Submodule ℝ E), W ≠ ⊤ → μ i W = 0) :
    (Measure.pi μ).real {x | ∃ y, ∀ i, 0 < ⟪x i, y⟫} =
      (∑ k ∈ Finset.range (finrank ℝ E), n.choose k : ℕ) / 2 ^ n := by
  refine measureReal_exists_forall_inner_pos_eq (fun ε => measurePreserving_pi _ _
    (f := fun i x => ε i • x) fun i => ?_) (ae_pi_linearIndepOn μ hμ)
  rcases Int.units_eq_one_or (ε i) with h | h
  · simp only [h, one_smul]
    exact MeasurePreserving.id (μ i)
  · simpa [h] using (⟨by fun_prop, hneg i⟩ : MeasurePreserving (fun x => -x) (μ i) (μ i))

end MeasureTheory

namespace Nat

/-- **Lower tail of the binomial coefficients.** -/
theorem sum_range_choose_div_two_pow_le {n N : ℕ} (h : 2 * N ≤ n) :
    ((∑ k ∈ Finset.range N, n.choose k : ℕ) : ℝ) / 2 ^ n ≤
      Real.exp (-((n - 2 * N) ^ 2 / (2 * n))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : N = 0 := by omega
    simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : (0 : ℝ) ≤ n - 2 * N := sub_nonneg.2 (by exact_mod_cast h)
  set l : ℝ := 2 * (n - 2 * N) / n with hl
  have hl0 : 0 ≤ l := by positivity
  have h1 : ((∑ k ∈ Finset.range N, n.choose k : ℕ) : ℝ) ≤
      Real.exp (l * N) * (Real.exp (-l) + 1) ^ n := by
    rw [add_pow, Finset.mul_sum]
    push_cast
    refine (Finset.sum_le_sum fun k hk => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (by omega : N ≤ n + 1)) fun k _ _ => by positivity)
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hk).le
    simp only [one_pow, mul_one, ← Real.exp_natCast_mul, ← mul_assoc, ← Real.exp_add]
    refine le_mul_of_one_le_left (Nat.cast_nonneg _) (Real.one_le_exp ?_)
    linarith [mul_le_mul_of_nonneg_left hk' hl0]
  have h2 : Real.exp (-l) + 1 ≤ 2 * Real.exp (-(l / 2) + l ^ 2 / 8) := by
    have h3 := Real.cosh_le_exp_half_sq (l / 2)
    have h4 : Real.exp (-l) + 1 = 2 * (Real.exp (-(l / 2)) * Real.cosh (l / 2)) := by
      have h5 : Real.exp (-(l / 2)) * Real.exp (l / 2) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h6 : Real.exp (-l) = Real.exp (-(l / 2)) * Real.exp (-(l / 2)) := by
        rw [← Real.exp_add, ← neg_add, add_halves]
      rw [Real.cosh_eq, h6]
      linear_combination -h5
    rw [h4, Real.exp_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h3.trans_eq ?_)
      (Real.exp_pos _).le) zero_le_two
    ring_nf
  rw [div_le_iff₀ (by positivity)]
  refine h1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 n)
    (Real.exp_pos _).le).trans_eq ?_)
  have h3 (x y : ℝ) : Real.exp x * (2 * Real.exp y) ^ n = Real.exp (x + n * y) * 2 ^ n := by
    rw [mul_pow, Real.exp_add, Real.exp_natCast_mul, mul_assoc, mul_comm (_ ^ n)]
  rw [h3]
  congr 2
  rw [hl]
  field_simp
  ring

/-- **Upper tail of the binomial coefficients.** -/
theorem one_sub_sum_range_choose_div_two_pow_le {n N : ℕ} (h : n + 2 ≤ 2 * N) (hN : N ≤ n + 1) :
    1 - ((∑ k ∈ Finset.range N, n.choose k : ℕ) : ℝ) / 2 ^ n ≤
      Real.exp (-((2 * N - 2 - n) ^ 2 / (2 * n))) := by
  have h1 : ∑ k ∈ Finset.range N, n.choose k + ∑ k ∈ Finset.range (n + 1 - N), n.choose k =
      2 ^ n := by
    rw [← Nat.sum_range_choose, ← Finset.sum_range_add_sum_Ico _ hN]
    congr 1
    refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Finset.mem_range, Finset.mem_Ico]
    · omega
    · omega
    · omega
    · omega
    · exact fun k hk => (Nat.choose_symm (by omega)).symm
  have h2 := sum_range_choose_div_two_pow_le (n := n) (N := n + 1 - N) (by omega)
  have h3 : ((∑ k ∈ Finset.range N, n.choose k : ℕ) : ℝ) =
      2 ^ n - (∑ k ∈ Finset.range (n + 1 - N), n.choose k : ℕ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast h1
  rw [h3, sub_div, div_self (by positivity), sub_sub_cancel]
  refine h2.trans_eq ?_
  rw [Nat.cast_sub hN]
  push_cast
  ring_nf

end Nat
