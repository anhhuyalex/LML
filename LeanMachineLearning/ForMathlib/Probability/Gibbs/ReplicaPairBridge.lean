/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.OffDiag
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas

/-!
# The two-replica combination: covariance form and the average of its second derivative

Model-free algebra for `replicaPairCombination` (Talagrand (2.24)--(2.25) and Lemma 1.6.3):

* `replica_covariance_combination_cancel_diagonal`, `replica_covariance_combination_eq_two_sum_lt`,
  `neg_half_replica_covariance_offDiag`: the four-term covariance combination of a kernel with
  constant diagonal is `2 ∑_{ℓ<ℓ'} - 2n ∑_ℓ + n(n+1)`, i.e. twice `replicaPairCombination`;
* `replicaPairCombination_eq_half_replica_covariance_combination`: the same statement for
  `replicaPairCombination` itself;
* `two_mul_replicaPairAverage_eq_sum_sum`: twice the pair average of a symmetric kernel, with the
  terms of the two fresh replicas kept apart;
* `replicaDiffWith_replicaDiff_eq_two_mul_replicaPairAverage`: for a bounded observable `X` with
  `X² = C`, the replica difference of replica differences against `c X` is `2 c` times the
  `replicaPairAverage` of the kernel `X ⊗ X`.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped BigOperators

namespace MeasureTheory

/-- The diagonal terms of the replica covariance combination cancel whenever the
covariance has a constant diagonal. This is the algebraic step from the general
Gaussian replica derivative to its cavity form; it does not assume symmetry of `U`, and the
kernel may take values in any commutative ring. -/
theorem replica_covariance_combination_cancel_diagonal
    {K R α : Type*} [CommRing K] [Fintype R] [DecidableEq R] (U : α → α → K) (C : K)
    (hdiag : ∀ a, U a a = C) (τ : Option (Option R) → α) :
    (∑ r : R, ∑ r' : R, U (τ (some (some r))) (τ (some (some r')))) -
        2 * (Fintype.card R : K) *
          (∑ r : R, U (τ (some (some r))) (τ (some none))) -
        (Fintype.card R : K) * U (τ (some none)) (τ (some none)) +
        (Fintype.card R : K) * ((Fintype.card R : K) + 1) *
          U (τ (some none)) (τ none) =
      (∑ r : R, ∑ r' : R, if r = r' then 0 else
          U (τ (some (some r))) (τ (some (some r')))) -
        2 * (Fintype.card R : K) *
          (∑ r : R, U (τ (some (some r))) (τ (some none))) +
        (Fintype.card R : K) * ((Fintype.card R : K) + 1) *
          U (τ (some none)) (τ none) := by
  have hs (r : R) :
      (∑ r' : R, U (τ (some (some r))) (τ (some (some r')))) =
        C + ∑ r' : R, if r = r' then 0 else
          U (τ (some (some r))) (τ (some (some r'))) := by
    have hh (r' : R) : U (τ (some (some r))) (τ (some (some r'))) =
        (if r = r' then C else 0) +
          (if r = r' then 0 else U (τ (some (some r))) (τ (some (some r')))) := by
      split_ifs with hr
      · subst r'; simp [hdiag]
      · simp
    rw [Finset.sum_congr rfl fun r' _ => hh r', Finset.sum_add_distrib]
    simp
  simp_rw [hs, Finset.sum_add_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [hdiag (τ (some none))]
  ring

/-- For a symmetric covariance kernel, the surviving ordered off-diagonal
terms are twice the strictly ordered replica pairs. This combines diagonal
cancellation with the generic finite-sum reindexing, while remaining
independent of the cavity model. -/
theorem replica_covariance_combination_eq_two_sum_lt
    {R α : Type*} [Fintype R] [LinearOrder R] (U : α → α → ℝ) (C : ℝ)
    (hdiag : ∀ a, U a a = C) (hsym : ∀ a b, U a b = U b a)
    (τ : Option (Option R) → α) :
    (∑ r : R, ∑ r' : R, U (τ (some (some r))) (τ (some (some r')))) -
        2 * (Fintype.card R : ℝ) *
          (∑ r : R, U (τ (some (some r))) (τ (some none))) -
        (Fintype.card R : ℝ) * U (τ (some none)) (τ (some none)) +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
          U (τ (some none)) (τ none) =
      2 * ∑ p : R × R with p.1 < p.2,
          U (τ (some (some p.1))) (τ (some (some p.2))) -
        2 * (Fintype.card R : ℝ) *
          (∑ r : R, U (τ (some (some r))) (τ (some none))) +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
          U (τ (some none)) (τ none) := by
  rw [replica_covariance_combination_cancel_diagonal U C hdiag τ,
    sum_sum_offDiag_eq_two_sum_lt
      (fun r r' => U (τ (some (some r))) (τ (some (some r'))))
      (fun r r' => hsym _ _)]

/-- The square-parameter chain rule multiplies the clean angle bracket by
`-1 / 2`. This algebraic form reverses the covariance kernel and gives the
three coefficients used by Talagrand's cavity derivative. The kernel may take values in any
field of characteristic zero. -/
theorem neg_half_replica_covariance_offDiag
    {K R α : Type*} [Field K] [CharZero K] [Fintype R] [LinearOrder R] (U : α → α → K)
    (τ : Option (Option R) → α) :
    -(2 * ∑ p : R × R with p.1 < p.2,
        U (τ (some (some p.1))) (τ (some (some p.2))) -
      2 * (Fintype.card R : K) * ∑ r : R,
        U (τ (some (some r))) (τ (some none)) +
      (Fintype.card R : K) * ((Fintype.card R : K) + 1) *
        U (τ (some none)) (τ none)) / 2 =
    (∑ p : R × R with p.1 < p.2,
        -U (τ (some (some p.1))) (τ (some (some p.2)))) -
      (Fintype.card R : K) * ∑ r : R,
        -U (τ (some (some r))) (τ (some none)) +
      (Fintype.card R : K) * ((Fintype.card R : K) + 1) / 2 *
        (-U (τ (some none)) (τ none)) := by
  simp only [Finset.sum_neg_distrib]
  ring

/-- Connection with the 4-term replica covariance combination :
for any kernel with constant diagonal, `replicaPairCombination` is exactly half of the 4-term
combination. -/
theorem replicaPairCombination_eq_half_replica_covariance_combination
    {R α : Type*} [Fintype R] [LinearOrder R] (U : α → α → ℝ) (C : ℝ)
    (hdiag : ∀ a, U a a = C) (hsym : ∀ a b, U a b = U b a)
    (τ : Option (Option R) → α) :
    replicaPairCombination U τ =
      ((∑ r : R, ∑ r' : R, U (τ (some (some r))) (τ (some (some r')))) -
          2 * (Fintype.card R : ℝ) *
            (∑ r : R, U (τ (some (some r))) (τ (some none))) -
          (Fintype.card R : ℝ) * U (τ (some none)) (τ (some none)) +
          (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
            U (τ (some none)) (τ none)) / 2 := by
  rw [replica_covariance_combination_eq_two_sum_lt U C hdiag hsym τ]
  dsimp only [replicaPairCombination]
  ring

/-- **The pair average with one or the other fresh replica.** For a symmetric kernel `U` and
`T i j = ⟨F U(τ i, τ j)⟩`, twice the pair average of `U` is
`∑_{r ≠ r'} T r r' + (1 - n) ∑_r T r (n+1) - (n + 1) ∑_r T r (n+2) + n (n + 1) T (n+1) (n+2)`.
This is the form in which second derivatives of Gibbs averages appear; the two fresh replicas are
exchanged by `integral_replica_swap_fresh`. -/
theorem two_mul_replicaPairAverage_eq_sum_sum {α R : Type*} [MeasurableSpace α] [Fintype R]
    [LinearOrder R] (ν : Measure α) [IsZeroOrProbabilityMeasure ν] {F : (R → α) → ℝ}
    (hF : Measurable F) {U : α → α → ℝ} (hU : Measurable (uncurry U))
    (hsymm : ∀ a b, U a b = U b a)
    (hI : ∀ i j : Option (Option R), i ≠ j → Integrable (fun τ : Option (Option R) → α =>
      F (fun r => τ (some (some r))) * U (τ i) (τ j)) (Measure.pi fun _ => ν)) :
    2 * replicaPairAverage ν F U =
      (∑ r, ∑ r', if r = r' then 0 else ∫ τ : Option (Option R) → α,
          F (fun r => τ (some (some r))) * U (τ (some (some r))) (τ (some (some r')))
            ∂(Measure.pi fun _ => ν)) +
        (1 - Fintype.card R) * (∑ r, ∫ τ : Option (Option R) → α,
          F (fun r => τ (some (some r))) * U (τ (some (some r))) (τ (some none))
            ∂(Measure.pi fun _ => ν)) -
        (Fintype.card R + 1) * (∑ r, ∫ τ : Option (Option R) → α,
          F (fun r => τ (some (some r))) * U (τ (some (some r))) (τ none)
            ∂(Measure.pi fun _ => ν)) +
        Fintype.card R * (Fintype.card R + 1) * ∫ τ : Option (Option R) → α,
          F (fun r => τ (some (some r))) * U (τ (some none)) (τ none)
            ∂(Measure.pi fun _ => ν) := by
  simp only [replicaPairAverage_eq_combination ν F U hI, replicaPairCombination_eq, id]
  rw [sum_sum_offDiag_eq_two_sum_lt
    (fun r r' : R => ∫ τ : Option (Option R) → α, F (fun r => τ (some (some r))) *
      U (τ (some (some r))) (τ (some (some r'))) ∂(Measure.pi fun _ => ν)) fun a b =>
      integral_congr_ae (ae_of_all _ fun τ => congrArg (_ * ·) (hsymm _ _)),
    sum_congr rfl fun r _ => integral_replica_swap_fresh ν F hF hU r]
  ring

/-- **Second derivative of a replica average in a linear coupling** (the model-free core of the
`E'_Y` term of Proposition 2.2.3, and of the diagonal bookkeeping of the `E'_a` term).
If the products `F X_i X_j` of `F` with `X` at two distinct replicas are integrable, the replica
difference of the replica differences against `c X` is `2 c` times the two-fresh-replica average of
the kernel `X ⊗ X` plus `c` times the replica difference of the diagonal `X²`:
`∑_i cov(F X_i, ∑ c X) - n cov(F X_*, ∑ c X) = 2 c ⟨F · replicaPairCombination (X ⊗ X)⟩ +
c ⟨F (∑_i X_i² - n X_*²)⟩`. No symmetry or constant-diagonal hypothesis is needed: the diagonal
`X²` is kept as an explicit term (it vanishes for `X² = C`, and equals the `u''`-free part
`(u')²` of the potential kernel when `X = ε u'(S)`). -/
theorem replicaDiffWith_replicaDiff_eq_of_integrable
    {α R : Type*} [MeasurableSpace α] [Fintype R] [LinearOrder R] (ν : Measure α)
    [IsProbabilityMeasure ν] (F : (R → α) → ℝ) (hF : Measurable F) (X : α → ℝ) (hX : Measurable X)
    (hI : ∀ i j : Option (Option R), i ≠ j → Integrable (fun τ : Option (Option R) → α =>
      F (fun r => τ (some (some r))) * (X (τ i) * X (τ j))) (Measure.pi fun _ => ν)) (c : ℝ) :
    replicaDiffWith (fun G => replicaDiff ν G (fun a => c * X a)) F X =
      2 * c * replicaPairAverage ν F (fun a b => X a * X b) +
        c * replicaDiff ν F (fun a => X a * X a) := by
  let T (i j : Option (Option R)) : ℝ := ∫ τ : Option (Option R) → α,
    F (fun r => τ (some (some r))) * (X (τ i) * X (τ j)) ∂(Measure.pi fun _ => ν)
  have hsymm (i j) : T i j = T j i :=
    integral_congr_ae (ae_of_all _ fun τ => congrArg (_ * ·) (mul_comm _ _))
  have hpair : 2 * replicaPairAverage ν F (fun a b => X a * X b) = _ :=
    two_mul_replicaPairAverage_eq_sum_sum ν hF
      ((hX.comp measurable_fst).mul (hX.comp measurable_snd)) (fun a b => mul_comm _ _) hI
  have hT (i : Option R) (j : Option (Option R)) : ∫ τ : Option (Option R) → α,
      F (fun r => τ (some (some r))) * X (τ (some i)) * (c * X (τ j)) ∂(Measure.pi fun _ => ν) =
        c * T (some i) j := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun τ => by ring)
  have hdiag (i : Option R) : ∫ σ : Option R → α, F (fun r => σ (some r)) * (X (σ i) * X (σ i))
      ∂(Measure.pi fun _ => ν) = T (some i) (some i) :=
    (integral_pi_comp_injective ν (Option.some_injective (Option R)) (fun σ : Option R → α =>
      F (fun r => σ (some r)) * (X (σ i) * X (σ i))) ((hF.comp (by fun_prop)).mul
        ((hX.comp (measurable_pi_apply i)).mul
          (hX.comp (measurable_pi_apply i)))).aestronglyMeasurable).symm
  have hoff (r : R) : ∑ r', T (some (some r)) (some (some r')) = T (some (some r)) (some (some r)) +
      ∑ r', if r = r' then 0 else T (some (some r)) (some (some r')) := by
    rw [← sum_erase_add _ _ (mem_univ r), add_comm, ← sum_erase_add _ _ (mem_univ r)]
    simp only [ite_true, add_zero]
    exact congrArg _ (sum_congr rfl fun r' hr' => by simp [(ne_of_mem_erase hr').symm])
  have hleft : replicaDiffWith (fun G => replicaDiff ν G (fun a => c * X a)) F X =
      (∑ r, (∑ o : Option R, c * T (some (some r)) (some o) -
        (Fintype.card R + 1) * (c * T (some (some r)) none))) -
      Fintype.card R * (∑ o : Option R, c * T (some none) (some o) -
        (Fintype.card R + 1) * (c * T (some none) none)) := by
    simp only [replicaDiffWith, replicaDiff_eq, Fintype.card_option, Nat.cast_succ, ← hT]
  rw [mul_right_comm, hpair, hleft, replicaDiff_eq]
  simp only [hdiag, Fintype.sum_option, ← mul_sum, sum_add_distrib, sum_sub_distrib, hoff,
    hsymm (some none) (some (some _))]
  ring

/-- The same identity for bounded observables. -/
theorem replicaDiffWith_replicaDiff_eq
    {α R : Type*} [MeasurableSpace α] [Fintype R] [LinearOrder R] (ν : Measure α)
    [IsProbabilityMeasure ν] (F : (R → α) → ℝ) (hF : Measurable F) {M : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M) (X : α → ℝ) (hX : Measurable X) {B : ℝ} (hXb : ∀ a, |X a| ≤ B)
    (c : ℝ) :
    replicaDiffWith (fun G => replicaDiff ν G (fun a => c * X a)) F X =
      2 * c * replicaPairAverage ν F (fun a b => X a * X b) +
        c * replicaDiff ν F (fun a => X a * X a) :=
  replicaDiffWith_replicaDiff_eq_of_integrable ν F hF X hX (fun i j _ =>
    integrable_of_measurable_bound ((hF.comp (by fun_prop)).mul
      ((hX.comp (measurable_pi_apply i)).mul (hX.comp (measurable_pi_apply j)))) fun _ =>
        abs_mul_le_mul_of_abs_le (hFb _) (abs_mul_le_mul_of_abs_le (hXb _) (hXb _))) c

/-- **The same, for a kernel with constant diagonal** (`X² = C`): the correction vanishes. -/
theorem replicaDiffWith_replicaDiff_eq_two_mul_replicaPairAverage
    {α R : Type*} [MeasurableSpace α] [Fintype R] [LinearOrder R] (ν : Measure α)
    [IsProbabilityMeasure ν] (F : (R → α) → ℝ) (hF : Measurable F) {M : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M) (X : α → ℝ) (hX : Measurable X) {B : ℝ} (hXb : ∀ a, |X a| ≤ B)
    (C c : ℝ) (hC : ∀ a, X a * X a = C) :
    replicaDiffWith (fun G => replicaDiff ν G (fun a => c * X a)) F X =
      2 * c * replicaPairAverage ν F (fun a b => X a * X b) := by
  rw [replicaDiffWith_replicaDiff_eq ν F hF hFb X hX hXb c]
  have : replicaDiff ν F (fun a => X a * X a) = 0 := by
    simp only [hC, replicaDiff_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sub_self]
  rw [this, mul_zero, add_zero]

end MeasureTheory
