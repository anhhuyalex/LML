/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.HasLaw
import Mathlib.Probability.UniformOn
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Rademacher.Int
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# A sum of independent matrices with a norm of large variance

Let `X i` be independent centered random Hermitian matrices with `X i² ≤ A i²`, and let
`σ² = ‖∑ i, A i²‖`. The variance of `‖∑ i, X i‖` is at most `2 σ²`, see
`ProbabilityTheory.matrix_hoeffding`. It is not always at most `σ²`, as Exercise 13.31 of the book
of Boucheron, Lugosi and Massart claims. This file has an example with `σ² = 16 / 5` and the
variance `207 / 64 = 3.23…`.

The matrices are diagonal, and an entry has an index `(j, τ)` with `j : Fin 4` and
`τ : Fin 720 → Fin 3`. Four fair signs `ε i` give the entries `∑_{i ≠ j} ε i`. The maximum over `j`
has the variance `207 / 64`, but only three of the signs occur in each entry, so they add only `3`
to `σ²`. The norm is the maximum of the absolute values, so the entries have to be made positive
without a change of the variance. For this, let `y l` be independent and uniform on `Fin 3`, and add
`∑ l, c (τ l) (y l)` with `c a b = 1 / 60` for `a = b` and `c a b = -1 / 120` for `a ≠ b`. These
summands are centered, they add only `720 / 60² = 1 / 5` to `σ²`, and the maximum over `τ` of their
sum is always `12`. So the norm is `12 + max_j ∑_{i ≠ j} ε i`.

## Main results

* `ProbabilityTheory.exists_norm_sum_mul_self_lt_variance_norm_sum`: the example.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 13.31.
-/

public section

open MeasureTheory TauCeti.Probability
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The largest sum of three of four signs. -/
private def maxThree (ε : Fin 4 → ℤˣ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∑ i, if j = i then 0 else (ε i : ℤ)

/-- The first two moments of `maxThree`, multiplied by `16`. -/
private lemma sum_maxThree : ∑ ε, maxThree ε = 14 ∧ ∑ ε, maxThree ε ^ 2 = 64 := by decide +kernel

/-- Every sum of three signs is at most `maxThree`. -/
private lemma sum_le_maxThree (ε : Fin 4 → ℤˣ) (j : Fin 4) :
    (∑ i, if j = i then 0 else ((ε i : ℤ) : ℝ)) ≤ maxThree ε := by
  have h := Finset.le_sup' (fun j ↦ ∑ i, if j = i then 0 else (ε i : ℤ)) (Finset.mem_univ j)
  exact_mod_cast h

/-- The maximum is attained. -/
private lemma exists_sum_eq_maxThree (ε : Fin 4 → ℤˣ) :
    ∃ j, (∑ i, if j = i then 0 else ((ε i : ℤ) : ℝ)) = maxThree ε := by
  obtain ⟨j, -, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun j ↦ ∑ i, if j = i then 0 else (ε i : ℤ)
  exact ⟨j, by exact_mod_cast h.symm⟩

/-- A sum of three signs is at least `-3`. -/
private lemma neg_three_le_sum (ε : Fin 4 → ℤˣ) (j : Fin 4) :
    (-3 : ℝ) ≤ ∑ i, if j = i then 0 else ((ε i : ℤ) : ℝ) := by
  have h : ∀ (ε : Fin 4 → ℤˣ) j, (-3 : ℤ) ≤ ∑ i, if j = i then 0 else (ε i : ℤ) := by
    decide +kernel
  exact_mod_cast h ε j

/-- The diagonal entries of the matrices. -/
private noncomputable def entry : Fin 4 ⊕ κ → Fin 4 × (κ → Fin 3) → ℝ × Fin 3 → ℝ
  | .inl i, p, z => if p.1 = i then 0 else z.1
  | .inr l, p, z => if p.2 l = z.2 then 1 / 60 else -1 / 120

/-- The bounds for the diagonal entries. -/
private noncomputable def bound : Fin 4 ⊕ κ → Fin 4 × (κ → Fin 3) → ℝ
  | .inl i, p => if p.1 = i then 0 else 1
  | .inr _, _ => 1 / 60

/-- The norm of a real diagonal matrix. -/
private lemma norm_diagonal_ofReal {n : Type*} [Fintype n] [DecidableEq n] {v : n → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hv : ∀ p, |v p| ≤ r) (h : ∃ p, v p = r) :
    ‖(Matrix.diagonal fun p ↦ (v p : ℂ) : Matrix n n ℂ)‖ = r := by
  rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hr).2 fun p ↦ ?_) ?_
  · rw [Complex.norm_real]
    exact hv p
  · obtain ⟨p, hp⟩ := h
    have := norm_le_pi_norm (fun p ↦ (v p : ℂ)) p
    rwa [Complex.norm_real, hp, Real.norm_of_nonneg hr] at this

/-- The norm of the sum of the matrices is `12 + maxThree ε`. -/
private lemma norm_sum_entry (hκ : Fintype.card κ = 720) (ε : Fin 4 → ℤˣ)
    {ω : Fin 4 ⊕ κ → ℝ × Fin 3} (hω : ∀ i, (ω (.inl i)).1 = ((ε i : ℤ) : ℝ)) :
    ‖∑ i, (Matrix.diagonal fun p ↦ (entry i p (ω i) : ℂ))‖ = 12 + maxThree ε := by
  have hsum : ∑ i, (Matrix.diagonal fun p ↦ (entry i p (ω i) : ℂ)) =
      Matrix.diagonal fun p ↦ ((∑ i, entry i p (ω i) : ℝ) : ℂ) := by
    ext p q
    by_cases h : p = q <;> simp [Matrix.sum_apply, h]
  have hsplit (p : Fin 4 × (κ → Fin 3)) : ∑ i, entry i p (ω i) =
      (∑ i, if p.1 = i then 0 else ((ε i : ℤ) : ℝ)) +
        ∑ l, if p.2 l = (ω (.inr l)).2 then (1 / 60 : ℝ) else -1 / 120 := by
    simp only [Fintype.sum_sum_type, entry, hω]
  have hcard (c : ℝ) : ∑ _l : κ, c = 720 * c := by simp [hκ]
  have hlow (p : Fin 4 × (κ → Fin 3)) :
      -6 ≤ ∑ l, if p.2 l = (ω (.inr l)).2 then (1 / 60 : ℝ) else -1 / 120 := by
    refine le_trans (by rw [hcard]; norm_num) (Finset.sum_le_sum (f := fun _ ↦ (-1 / 120 : ℝ))
      fun l _ ↦ ?_)
    split_ifs <;> norm_num
  have hup (p : Fin 4 × (κ → Fin 3)) :
      ∑ l, (if p.2 l = (ω (.inr l)).2 then (1 / 60 : ℝ) else -1 / 120) ≤ 12 := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 / 60 : ℝ)) fun l _ ↦ ?_).trans
      (by rw [hcard]; norm_num)
    split_ifs <;> norm_num
  have h3 := (neg_three_le_sum ε 0).trans (sum_le_maxThree ε 0)
  rw [hsum]
  refine norm_diagonal_ofReal (by linarith only [h3]) (fun p ↦ ?_) ?_
  · rw [hsplit, abs_le]
    constructor <;>
      linarith only [h3, hlow p, hup p, sum_le_maxThree ε p.1, neg_three_le_sum ε p.1]
  · obtain ⟨j, hj⟩ := exists_sum_eq_maxThree ε
    refine ⟨(j, fun l ↦ (ω (.inr l)).2), ?_⟩
    rw [hsplit]
    simp only [hj, ite_true, hcard]
    ring

/-- The law of one coordinate: a fair sign and an independent uniform element of `Fin 3`. -/
private noncomputable def coordLaw : Measure (ℝ × Fin 3) :=
  rademacherMeasure.prod (uniformOn Set.univ)

private instance : IsProbabilityMeasure coordLaw := by
  rw [coordLaw]
  infer_instance

omit [DecidableEq κ] in
/-- The first components are signs almost surely. -/
private lemma ae_exists_sign : ∀ᵐ ω ∂Measure.pi fun _ : Fin 4 ⊕ κ ↦ coordLaw,
    ∃ ε : Fin 4 ⊕ κ → ℤˣ, ∀ i, (ω i).1 = ((ε i : ℤ) : ℝ) := by
  have h : ∀ᵐ z ∂coordLaw, ∃ ε : ℤˣ, z.1 = ((ε : ℤ) : ℝ) := by
    refine (Measure.quasiMeasurePreserving_fst (μ := rademacherMeasure)
      (ν := uniformOn (Set.univ : Set (Fin 3)))).ae (p := fun x ↦ ∃ ε : ℤˣ, x = ((ε : ℤ) : ℝ))
      (ae_eq_one_or_eq_neg_one_rademacherMeasure.mono fun x hx ↦ ?_)
    rcases hx with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  filter_upwards [Measure.ae_pi_of_ae fun _ ↦ h] with ω hω
  exact ⟨fun i ↦ (hω i).choose, fun i ↦ (hω i).choose_spec⟩

/-- The variance of the norm of the sum of the matrices. -/
private lemma variance_norm_sum_entry (hκ : Fintype.card κ = 720) :
    Var[fun ω ↦ ‖∑ i, (Matrix.diagonal fun p ↦ (entry i p (ω i) : ℂ))‖;
      Measure.pi fun _ : Fin 4 ⊕ κ ↦ coordLaw] = 207 / 64 := by
  set P := Measure.pi fun _ : Fin 4 ⊕ κ ↦ coordLaw
  let F : (Fin 4 → ℝ) → ℝ := fun x ↦ ⨆ j, ∑ i, if j = i then 0 else x i
  have hF (ε : Fin 4 → ℤˣ) : F (fun i ↦ ((ε i : ℤ) : ℝ)) = maxThree ε := by
    refine le_antisymm (ciSup_le fun j ↦ sum_le_maxThree ε j) ?_
    obtain ⟨j, hj⟩ := exists_sum_eq_maxThree ε
    exact hj.symm.trans_le (le_ciSup (f := fun j ↦ ∑ i, if j = i then 0 else ((ε i : ℤ) : ℝ))
      (Set.finite_range _).bddAbove j)
  have hFm : Measurable F := .iSup fun j ↦ by
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    split_ifs <;> fun_prop
  have hind : iIndepFun (fun (i : Fin 4) (ω : Fin 4 ⊕ κ → ℝ × Fin 3) ↦ (ω (.inl i)).1) P :=
    (iIndepFun_pi (μ := fun _ : Fin 4 ⊕ κ ↦ coordLaw) (X := fun _ (z : ℝ × Fin 3) ↦ z.1)
      fun _ ↦ measurable_fst.aemeasurable).precomp Sum.inl_injective
  have hlaw := hind.hasLaw_pi (μ := fun _ ↦ rademacherMeasure) fun i ↦
    ((measurePreserving_fst (μ := rademacherMeasure) (ν := uniformOn (Set.univ : Set (Fin 3)))).comp
      (measurePreserving_eval (fun _ : Fin 4 ⊕ κ ↦ coordLaw) (.inl i))).hasLaw
  have hae : (fun ω ↦ ‖∑ i, (Matrix.diagonal fun p ↦ (entry i p (ω i) : ℂ))‖) =ᵐ[P]
      fun ω ↦ 12 + F fun i ↦ (ω (.inl i)).1 := by
    filter_upwards [ae_exists_sign (κ := κ)] with ω ⟨ε, hε⟩
    rw [norm_sum_entry hκ (fun i ↦ ε (.inl i)) fun i ↦ hε (.inl i), ← hF]
    simp only [hε]
  have hmean : ∫ x, F x ∂Measure.pi (fun _ ↦ rademacherMeasure) = 7 / 8 := by
    have h : ∑ ε, (maxThree ε : ℝ) = 14 := by exact_mod_cast sum_maxThree.1
    rw [integral_pi_rademacherMeasure]
    simp only [hF, h]
    norm_num
  have hvar : Var[F; Measure.pi fun _ ↦ rademacherMeasure] = 207 / 64 := by
    have h1 : ∑ ε, (maxThree ε : ℝ) = 14 := by exact_mod_cast sum_maxThree.1
    have h2 : ∑ ε, (maxThree ε : ℝ) ^ 2 = 64 := by exact_mod_cast sum_maxThree.2
    have h3 (ε : Fin 4 → ℤˣ) : ((maxThree ε : ℝ) - 7 / 8) ^ 2 =
        (maxThree ε : ℝ) ^ 2 - 7 / 4 * maxThree ε + 49 / 64 := by ring
    rw [variance_eq_integral hFm.aemeasurable, hmean, integral_pi_rademacherMeasure]
    simp only [hF, h3, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
    norm_num
  have hFX : AEStronglyMeasurable (fun ω : Fin 4 ⊕ κ → ℝ × Fin 3 ↦ F fun i ↦ (ω (.inl i)).1) P :=
    (hFm.comp (by fun_prop)).aestronglyMeasurable
  rw [variance_congr hae, variance_const_add hFX, ← hvar, ← hlaw.map_eq,
    variance_map hFm.aemeasurable hlaw.aemeasurable]
  rfl

omit [Fintype κ] [DecidableEq κ] in
/-- The first four matrices, as functions of the random variable. -/
private lemma entry_inl (i : Fin 4) (p : Fin 4 × (κ → Fin 3)) :
    entry (.inl i) p = if p.1 = i then fun _ ↦ 0 else Prod.fst := by
  ext z
  by_cases h : p.1 = i <;> simp [entry, h]

omit [Fintype κ] [DecidableEq κ] in
/-- The entries are measurable functions of the random variables. -/
private lemma measurable_entry (i : Fin 4 ⊕ κ) (p : Fin 4 × (κ → Fin 3)) :
    Measurable (entry i p) := by
  rcases i with i | l
  · rw [entry_inl]
    split_ifs
    exacts [measurable_const, measurable_fst]
  · exact (measurable_of_finite fun y : Fin 3 ↦ if p.2 l = y then (1 / 60 : ℝ) else -1 / 120).comp
      measurable_snd

omit [Fintype κ] [DecidableEq κ] in
/-- The entries are integrable and have mean `0`. -/
private lemma integral_entry (i : Fin 4 ⊕ κ) (p : Fin 4 × (κ → Fin 3)) :
    Integrable (entry i p) coordLaw ∧ ∫ z, entry i p z ∂coordLaw = 0 := by
  have hid : Integrable (fun x : ℝ ↦ x) rademacherMeasure :=
    hasSubgaussianMGF_id_rademacherMeasure.integrable
  rcases i with i | l
  · rw [entry_inl]
    split_ifs
    · simp
    · exact ⟨hid.comp_fst _, (integral_fun_fst (fun x : ℝ ↦ x)).trans (by simp)⟩
  · let f : Fin 3 → ℝ := fun y ↦ if p.2 l = y then 1 / 60 else -1 / 120
    have hf : ∫ y, f y ∂uniformOn (Set.univ : Set (Fin 3)) = 0 := by
      rw [integral_uniformOn_univ]
      have h : ∀ j : Fin 3, ∑ y, (if j = y then (1 / 60 : ℝ) else -1 / 120) = 0 := by
        intro j
        fin_cases j <;> norm_num [Fin.sum_univ_three]
      simp only [f, h, smul_zero]
    refine ⟨(Integrable.of_finite (f := f)).comp_snd rademacherMeasure, ?_⟩
    exact (integral_fun_snd f).trans (by simp [hf])

/-- The matrices have mean `0`. -/
private lemma integral_diagonal_entry (i : Fin 4 ⊕ κ) :
    ∫ ω, (Matrix.diagonal fun p ↦ (entry i p (ω i) : ℂ))
      ∂Measure.pi (fun _ : Fin 4 ⊕ κ ↦ coordLaw) = 0 := by
  have hi (p : Fin 4 × (κ → Fin 3)) : Integrable
      (fun ω : Fin 4 ⊕ κ → ℝ × Fin 3 ↦ (entry i p (ω i) : ℂ)) (Measure.pi fun _ ↦ coordLaw) :=
    ((measurePreserving_eval (fun _ : Fin 4 ⊕ κ ↦ coordLaw) i).integrable_comp_of_integrable
      (integral_entry i p).1).ofReal
  have h0 (p : Fin 4 × (κ → Fin 3)) : ∫ ω, (entry i p (ω i) : ℂ)
      ∂Measure.pi (fun _ : Fin 4 ⊕ κ ↦ coordLaw) = 0 := by
    rw [integral_complex_ofReal, integral_comp_eval (μ := fun _ : Fin 4 ⊕ κ ↦ coordLaw)
      (integral_entry i p).1.aestronglyMeasurable, (integral_entry i p).2, Complex.ofReal_zero]
  let L := (Matrix.diagonalLinearMap (Fin 4 × (κ → Fin 3)) ℂ ℂ).toContinuousLinearMap
  have h := L.integral_comp_comm (integrable_pi_iff.2 hi)
  rw [show ∫ ω, (fun p ↦ (entry i p (ω i) : ℂ)) ∂Measure.pi (fun _ : Fin 4 ⊕ κ ↦ coordLaw) = 0 from
    funext fun p ↦ (eval_integral hi p).trans (h0 p), map_zero] at h
  exact h

/-- The squares of real diagonal matrices are ordered as the absolute values of the
entries. -/
private lemma diagonal_mul_self_le {n : Type*} [Fintype n] [DecidableEq n] {v w : n → ℝ}
    (h : ∀ p, |v p| ≤ w p) :
    (Matrix.diagonal fun p ↦ (v p : ℂ)) * (Matrix.diagonal fun p ↦ (v p : ℂ)) ≤
      (Matrix.diagonal fun p ↦ (w p : ℂ)) * (Matrix.diagonal fun p ↦ (w p : ℂ)) := by
  rw [Matrix.le_iff, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  intro p
  have := mul_self_le_mul_self (abs_nonneg _) (h p)
  rw [abs_mul_abs_self] at this
  exact_mod_cast sub_nonneg.2 this

/-- The norm of the sum of the bounds is `σ² = 3 + 720 / 60²`. -/
private lemma norm_sum_bound (hκ : Fintype.card κ = 720) :
    ‖∑ i : Fin 4 ⊕ κ, (Matrix.diagonal fun p ↦ (bound i p : ℂ)) *
      (Matrix.diagonal fun p ↦ (bound i p : ℂ))‖ = 16 / 5 := by
  have hsum : ∑ i : Fin 4 ⊕ κ, (Matrix.diagonal fun p ↦ (bound i p : ℂ)) *
      (Matrix.diagonal fun p ↦ (bound i p : ℂ)) =
      Matrix.diagonal fun p ↦ ((∑ i : Fin 4 ⊕ κ, bound i p * bound i p : ℝ) : ℂ) := by
    ext p q
    by_cases h : p = q <;> simp [Matrix.sum_apply, h]
  have hp (p : Fin 4 × (κ → Fin 3)) : ∑ i : Fin 4 ⊕ κ, bound i p * bound i p = 16 / 5 := by
    have h4 : ∀ j : Fin 4, (∑ i, if j = i then (0 : ℝ) else 1) = 3 := by
      intro j
      fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num
    simp only [Fintype.sum_sum_type, bound, mul_ite, mul_zero, mul_one,
      Finset.sum_const, Finset.card_univ, hκ, nsmul_eq_mul]
    have h5 : ∀ x : Fin 4, (if p.1 = x then (0 : ℝ) else if p.1 = x then 0 else 1) =
        if p.1 = x then 0 else 1 := fun x ↦ by split_ifs <;> rfl
    simp only [h5, h4]
    norm_num
  rw [hsum]
  exact norm_diagonal_ofReal (by norm_num) (fun p ↦ by rw [hp, abs_of_nonneg (by norm_num)])
    ⟨(0, fun _ ↦ 0), hp _⟩

/-- **The variance bound in the matrix Hoeffding inequality needs a constant larger than `1`**
(Boucheron, Lugosi and Massart, Exercise 13.31, where the constant is `1`). There are independent
centered random Hermitian matrices `X i` and fixed Hermitian matrices `A i` with `X i² ≤ A i²`
almost surely and `‖∑ i, A i²‖ < Var ‖∑ i, X i‖`. -/
theorem exists_norm_sum_mul_self_lt_variance_norm_sum :
    ∃ (P : Measure (Fin 4 ⊕ Fin 720 → ℝ × Fin 3))
      (X : Fin 4 ⊕ Fin 720 → (Fin 4 ⊕ Fin 720 → ℝ × Fin 3) →
        Matrix (Fin 4 × (Fin 720 → Fin 3)) (Fin 4 × (Fin 720 → Fin 3)) ℂ)
      (A : Fin 4 ⊕ Fin 720 → Matrix (Fin 4 × (Fin 720 → Fin 3)) (Fin 4 × (Fin 720 → Fin 3)) ℂ),
      IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∀ i, ∫ ω, X i ω ∂P = 0) ∧
        (∀ i, (A i).IsHermitian) ∧ (∀ i ω, (X i ω).IsHermitian) ∧
        (∀ i, ∀ᵐ ω ∂P, X i ω * X i ω ≤ A i * A i) ∧
        ‖∑ i, A i * A i‖ < Var[fun ω ↦ ‖∑ i, X i ω‖; P] := by
  have hherm {n : Type} [Fintype n] [DecidableEq n] (v : n → ℝ) :
      (Matrix.diagonal fun p ↦ (v p : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext; simp)
  refine ⟨Measure.pi fun _ ↦ coordLaw, fun i ω ↦ Matrix.diagonal fun p ↦ (entry i p (ω i) : ℂ),
    fun i ↦ Matrix.diagonal fun p ↦ (bound i p : ℂ), inferInstance, ?_, integral_diagonal_entry,
    fun i ↦ hherm _, fun i ω ↦ hherm _, fun i ↦ ?_, ?_⟩
  · refine iIndepFun_pi (μ := fun _ : Fin 4 ⊕ Fin 720 ↦ coordLaw)
      (X := fun i z ↦ Matrix.diagonal fun p ↦ (entry i p z : ℂ)) fun i ↦ ?_
    refine Measurable.aemeasurable (measurable_pi_iff.2 fun p ↦ measurable_pi_iff.2 fun q ↦ ?_)
    simp only [Matrix.diagonal_apply]
    split_ifs
    · exact Complex.measurable_ofReal.comp (measurable_entry i p)
    · exact measurable_const
  · filter_upwards [ae_exists_sign (κ := Fin 720)] with ω ⟨ε, hε⟩
    refine diagonal_mul_self_le fun p ↦ ?_
    rcases i with i | l
    · simp only [entry, bound, hε]
      split_ifs
      · simp
      · rcases Int.units_eq_one_or (ε (.inl i)) with h | h <;> simp [h]
    · simp only [entry, bound]
      split_ifs <;> norm_num [abs_le]
  · rw [norm_sum_bound (Fintype.card_fin 720), variance_norm_sum_entry (Fintype.card_fin 720)]
    norm_num

end ProbabilityTheory
