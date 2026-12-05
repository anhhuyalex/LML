/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteValued
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.ForMathlib.Probability.UniformOn
public import LeanMachineLearning.ForMathlib.Probability.Moments.BoundedCoordinateRows
public import LeanMachineLearning.ForMathlib.Probability.Moments.RowGramConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.FirstPatternLaw

/-!
# Concentration of the Gram operators of independent sign rows

Talagrand, Appendix A.9, (A.55)--(A.56) and (A.60), for the Hopfield patterns. Let
`η : ι × κ → Ω → ℤˣ` be independent uniform signs and let the row `i` be the vector
`(η (i, k))ₖ` of `EuclideanSpace ℝ κ`. Then every `⟪row i, x⟫` with `‖x‖ ≤ 1` is sub-Gaussian with
parameter `1` and has second moment `‖x‖ ^ 2`, so the general row concentration applies with
`C i = id`.

* `SpinGlasses.measureReal_opNorm_sum_rankOne_sub_id_gt_le`: for a finite set `J` of rows and any
  real `s`, `ℙ(8 s < ‖∑ i ∈ J, (row i ⊗ row i - id)‖)` is at most
  `4 * 25 ^ |κ| * exp (-min (s ^ 2 / (1600 |J|)) (s / 16))`.
* `SpinGlasses.measureReal_exists_card_opNorm_sum_rankOne_sub_id_gt_le`: the union over all
  `j`-subsets of a finite set of rows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace NNReal

namespace SpinGlasses

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The mean of a uniform sign is zero. -/
theorem integral_cast_units_uniform :
    ∫ u : ℤˣ, ((u : ℤ) : ℝ) ∂(uniformOn (Set.univ : Set ℤˣ)) = 0 := by
  simp [integral_units_uniformOn_eq]

/-- A row of signs has squared norm the number of columns. -/
theorem norm_sq_sign_row {κ : Type*} [Fintype κ] (u : κ → ℤˣ) :
    ‖(WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) : EuclideanSpace ℝ κ)‖ ^ 2 = Fintype.card κ := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have h1 : ∀ k, ((u k : ℤ) : ℝ) ^ 2 = 1 := fun k => by
    rcases Int.units_eq_one_or (u k) with h | h <;> simp [h]
  simp [h1]

/-- **Rows of constant squared norm `dim E`** satisfy the two row-norm conditions of the partition
lower bound (4.71): `N d ≤ ∑ ‖η i‖²` and `∑ ‖η i‖⁴ ≤ N d²`. For sign rows (`norm_sq_sign_row`)
the constant is the number of columns. -/
theorem row_norm_conditions_of_norm_sq_eq_finrank {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (η : ι → E) (h : ∀ i, ‖η i‖ ^ 2 = Module.finrank ℝ E) :
    Fintype.card ι * (Module.finrank ℝ E : ℝ) ≤ ∑ i, ‖η i‖ ^ 2 ∧
      ∑ i, ‖η i‖ ^ 4 ≤ Fintype.card ι * (Module.finrank ℝ E : ℝ) ^ 2 := by
  have h4 : ∀ i, ‖η i‖ ^ 4 = (Module.finrank ℝ E : ℝ) ^ 2 := fun i => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h i]
  simp only [h, h4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- **The row conditions of (4.71) for sign rows with a pivot column.** Let `u : ι → κ → ℤˣ` have
the pivot column `k₀` identically one and `rows i = (u i k)ₖ` in `EuclideanSpace ℝ κ`. Then every
row has squared norm `dim = |κ|`, the two row-norm conditions `N d ≤ ∑ ‖rows i‖²` and
`∑ ‖rows i‖⁴ ≤ N d²` hold, and `⟪rows i, e_{k₀}⟫ = 1`. -/
theorem sign_rows_conditions {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {k₀ : κ}
    (u : ι → κ → ℤˣ) (hpiv : ∀ i, u i k₀ = 1) (rows : ι → EuclideanSpace ℝ κ)
    (hrows : ∀ i, rows i = WithLp.toLp 2 fun k => ((u i k : ℤ) : ℝ)) :
    (∀ i, ‖rows i‖ ^ 2 = (finrank ℝ (EuclideanSpace ℝ κ) : ℝ)) ∧
      Fintype.card ι * (finrank ℝ (EuclideanSpace ℝ κ) : ℝ) ≤ ∑ i, ‖rows i‖ ^ 2 ∧
      ∑ i, ‖rows i‖ ^ 4 ≤ Fintype.card ι * (finrank ℝ (EuclideanSpace ℝ κ) : ℝ) ^ 2 ∧
      ∀ i, ⟪rows i, EuclideanSpace.single k₀ (1 : ℝ)⟫ = 1 := by
  have hnorm : ∀ i, ‖rows i‖ ^ 2 = (finrank ℝ (EuclideanSpace ℝ κ) : ℝ) := fun i => by
    rw [hrows i, finrank_euclideanSpace]; exact norm_sq_sign_row _
  obtain ⟨h2, h4⟩ := row_norm_conditions_of_norm_sq_eq_finrank rows hnorm
  exact ⟨hnorm, h2, h4, fun i => by
    simp [hrows i, EuclideanSpace.inner_single_right, hpiv]⟩

/-- **The hypotheses of the row estimate hold for independent uniform signs.** Each sign
`ε p = (η p : ℝ)` is measurable, in `[-1, 1]`, centered, with second moment one. -/
private theorem sign_row_hypotheses [IsProbabilityMeasure P] {η : ι × κ → Ω → ℤˣ}
    (hm : ∀ p, Measurable (η p)) (hlaw : ∀ p, HasLaw (η p) (uniformOn (Set.univ : Set ℤˣ)) P)
    (p : ι × κ) :
    Measurable (fun ω => ((η p ω : ℤ) : ℝ)) ∧
      (∀ ω, ((η p ω : ℤ) : ℝ) ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∫ ω, ((η p ω : ℤ) : ℝ) ∂P = 0 ∧ ∫ ω, ((η p ω : ℤ) : ℝ) ^ 2 ∂P = 1 := by
  refine ⟨(measurable_of_countable fun u : ℤˣ => ((u : ℤ) : ℝ)).comp (hm p), fun ω => ?_, ?_, ?_⟩
  · rcases Int.units_eq_one_or (η p ω) with h | h <;> simp [h]
  · rw [show (fun ω => ((η p ω : ℤ) : ℝ)) = (fun u : ℤˣ => ((u : ℤ) : ℝ)) ∘ η p from rfl,
      (hlaw p).integral_comp (measurable_of_countable _).aestronglyMeasurable]
    exact integral_cast_units_uniform
  · have : ∀ ω, ((η p ω : ℤ) : ℝ) ^ 2 = 1 := fun ω => by
      rcases Int.units_eq_one_or (η p ω) with h | h <;> simp [h]
    simp [this]

/-- Every projection of a sign row onto the unit ball is sub-Gaussian with parameter one and the
Gram operator of a row has expectation the identity: the hypotheses of the general row
concentration with `C i = id`. -/
theorem sign_row_subgaussian_and_second_moment [Fintype κ] [IsProbabilityMeasure P]
    {η : ι × κ → Ω → ℤˣ} (hm : ∀ p, Measurable (η p)) (hη : iIndepFun η P)
    (hlaw : ∀ p, HasLaw (η p) (uniformOn (Set.univ : Set ℤˣ)) P) (i : ι) (x : EuclideanSpace ℝ κ) :
    (‖x‖ ≤ 1 → HasSubgaussianMGF
      (fun ω => ⟪(WithLp.toLp 2 fun k => ((η (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), x⟫) 1 P) ∧
    ∫ ω, ⟪(WithLp.toLp 2 fun k => ((η (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ), x⟫ ^ 2 ∂P =
      ⟪x, x⟫ := by
  have hind : iIndepFun (fun k ω => ((η (i, k) ω : ℤ) : ℝ)) P :=
    (hη.precomp (g := fun k : κ => (i, k)) fun a b h => (Prod.mk.inj h).2).comp
      (fun _ u => ((u : ℤ) : ℝ)) fun _ => measurable_of_countable _
  have h := fun k => sign_row_hypotheses hm hlaw (i, k)
  have hmeas : ∀ k, AEMeasurable (fun ω => ((η (i, k) ω : ℤ) : ℝ)) P := fun k =>
    (h k).1.aemeasurable
  have hb : ∀ k, ∀ᵐ ω ∂P, ((η (i, k) ω : ℤ) : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := fun k =>
    Filter.Eventually.of_forall (h k).2.1
  refine ⟨fun hx => hasSubgaussianMGF_inner_row_one hind hmeas hb (fun k => (h k).2.2.1) x hx, ?_⟩
  rw [integral_inner_row_sq hind hmeas hb (fun k => (h k).2.2.1) (fun k => (h k).2.2.2) x,
    real_inner_self_eq_norm_sq]

/-- The sign rows `i ↦ (η (i, k))ₖ` are independent. -/
theorem sign_rows_indep [Finite κ] {η : ι × κ → Ω → ℤˣ} (hm : ∀ p, Measurable (η p))
    (hη : iIndepFun η P) :
    iIndepFun (fun i ω =>
      (WithLp.toLp 2 fun k => ((η (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) P :=
  (iIndepFun.curry' (X := fun i k => η (i, k)) (fun i k => hm (i, k)) hη).comp
    (fun _ (u : κ → ℤˣ) => (WithLp.toLp 2 fun k => ((u k : ℤ) : ℝ) : EuclideanSpace ℝ κ))
    fun _ => measurable_of_countable _

/-- **Norm of a sum of centered Gram operators of sign rows, fixed index set.** For independent
uniform signs `η : ι × κ → Ω → ℤˣ`, a finite set `J` of rows and any real `s`,
`ℙ(8 s < ‖∑ i ∈ J, (row i ⊗ row i - id)‖)`
is at most `4 * 25 ^ |κ| * exp (-min (s ^ 2 / (1600 |J|)) (s / 16))`. This is (A.55)--(A.56) of
Talagrand's Appendix A.9 with `J` the set of all rows. -/
theorem measureReal_opNorm_sum_rankOne_sub_id_gt_le [Fintype κ] [IsProbabilityMeasure P]
    {η : ι × κ → Ω → ℤˣ} (hm : ∀ p, Measurable (η p)) (hη : iIndepFun η P)
    (hlaw : ∀ p, HasLaw (η p) (uniformOn (Set.univ : Set ℤˣ)) P) (J : Finset ι) (s : ℝ) :
    P.real {ω | 8 * s < ‖∑ i ∈ J,
        ((innerSL ℝ (WithLp.toLp 2 fun k => ((η (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)).smulRight
          (WithLp.toLp 2 fun k => ((η (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))‖} ≤
      4 * 25 ^ Fintype.card κ * Real.exp (-min (s ^ 2 / (1600 * J.card)) (s / 16)) := by
  have hrows := sign_rows_indep hm hη
  have key := measureReal_opNorm_sum_rankOne_sub_gt_le (c := 1) hrows
    (fun i x hx => (sign_row_subgaussian_and_second_moment hm hη hlaw i x).1 hx)
    (fun _ => ContinuousLinearMap.id ℝ _) (fun _ _ _ => rfl)
    (fun i x => by
      rw [(sign_row_subgaussian_and_second_moment hm hη hlaw i x).2]; simp) J s
  refine key.trans_eq ?_
  rw [finrank_euclideanSpace]
  have h1 : 2 * ((J.card : ℝ) * (800 * (((1 : ℝ≥0) : ℝ)) ^ 2)) = 1600 * J.card := by
    rw [NNReal.coe_one]; ring
  have h2 : 2 * (8 * (((1 : ℝ≥0) : ℝ))) = 16 := by rw [NNReal.coe_one]; norm_num
  rw [h1, h2]

/-- **Union over all `j`-subsets of sign rows** (A.60). For a finite set `I` of rows, the
probability that some `j`-subset `J ⊆ I` has `8 s < ‖∑ i ∈ J, (row i ⊗ row i - id)‖` is at most
`(|I| choose j) * 4 * 25 ^ |κ| * exp (-min (s ^ 2 / (1600 j)) (s / 16))`. -/
theorem measureReal_exists_card_opNorm_sum_rankOne_sub_id_gt_le [Fintype κ]
    [IsProbabilityMeasure P] {η : ι × κ → Ω → ℤˣ} (hm : ∀ p, Measurable (η p))
    (hη : iIndepFun η P) (hlaw : ∀ p, HasLaw (η p) (uniformOn (Set.univ : Set ℤˣ)) P)
    (I : Finset ι) (j : ℕ) (s : ℝ) :
    P.real {ω | ∃ J ⊆ I, J.card = j ∧ 8 * s < ‖∑ i ∈ J,
        ((innerSL ℝ (WithLp.toLp 2 fun k => ((η (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)).smulRight
          (WithLp.toLp 2 fun k => ((η (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))‖} ≤
      I.card.choose j *
        (4 * 25 ^ Fintype.card κ * Real.exp (-min (s ^ 2 / (1600 * j)) (s / 16))) := by
  have key := measureReal_exists_card_opNorm_sum_rankOne_sub_gt_le (c := 1) (sign_rows_indep hm hη)
    (fun i x hx => (sign_row_subgaussian_and_second_moment hm hη hlaw i x).1 hx)
    (fun _ => ContinuousLinearMap.id ℝ _) (fun _ _ _ => rfl)
    (fun i x => by
      rw [(sign_row_subgaussian_and_second_moment hm hη hlaw i x).2]; simp) I j s
  refine key.trans_eq ?_
  rw [finrank_euclideanSpace]
  have h1 : 2 * ((j : ℝ) * (800 * (((1 : ℝ≥0) : ℝ)) ^ 2)) = 1600 * j := by
    rw [NNReal.coe_one]; ring
  have h2 : 2 * (8 * (((1 : ℝ≥0) : ℝ))) = 16 := by rw [NNReal.coe_one]; norm_num
  rw [h1, h2]

/-- Multiplying a row by a sign does not change its rank-one operator. -/
private theorem rankOne_units_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℤˣ) (r : E) :
    (innerSL ℝ (((u : ℤ) : ℝ) • r)).smulRight (((u : ℤ) : ℝ) • r) =
      (innerSL ℝ r).smulRight r := by
  have hu : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  ext x
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_left,
    smul_smul]
  have h2 : ∀ t : ℝ, (starRingEnd ℝ) ((u : ℤ) : ℝ) * t * ((u : ℤ) : ℝ) = t := fun t => by
    rw [conj_trivial]; linear_combination t * hu
  rw [h2]

/-- Multiplying every row by the sign of its entry in column `k₀` does not change the rank-one
operators of the rows. -/
theorem sign_row_flip_eq_smul (k₀ : κ) (a : ι × κ → ℤˣ) (i : ι) :
    (WithLp.toLp 2 fun k => (((a (i, k₀) * a (i, k) : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ) =
      ((a (i, k₀) : ℤ) : ℝ) •
        (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ) := by
  apply WithLp.ofLp_injective
  funext k
  simp

/-- Multiplying every row by the sign of its entry in column `k₀` does not change the squared
projections of the rows. -/
theorem inner_sq_sign_row_flip [Fintype κ] (k₀ : κ) (a : ι × κ → ℤˣ) (i : ι)
    (w : EuclideanSpace ℝ κ) :
    ⟪(WithLp.toLp 2 fun k => (((a (i, k₀) * a (i, k) : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ), w⟫ ^ 2 =
      ⟪(WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ), w⟫ ^ 2 := by
  have hu : ((a (i, k₀) : ℤ) : ℝ) * ((a (i, k₀) : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (a (i, k₀)) with h | h <;> simp [h]
  rw [sign_row_flip_eq_smul, inner_smul_left, conj_trivial, mul_pow]
  linear_combination (⟪(WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ), w⟫ ^ 2) *
    (hu)

/-- Multiplying every row by the sign of its entry in column `k₀` does not change the rank-one
operators of the rows. -/
private theorem rankOne_row_flip [Fintype κ] (k₀ : κ) (a : ι × κ → ℤˣ) (i : ι) :
    (innerSL ℝ (WithLp.toLp 2 fun k => (((a (i, k₀) * a (i, k) : ℤˣ) : ℤ) : ℝ) :
        EuclideanSpace ℝ κ)).smulRight
      (WithLp.toLp 2 fun k => (((a (i, k₀) * a (i, k) : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ) =
    (innerSL ℝ (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ)).smulRight
      (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ) := by
  rw [sign_row_flip_eq_smul]
  exact rankOne_units_smul _ _

/-- **Law of an array with first pattern equal to one.** Let `ζ : ι × κ → Ω → ℤˣ` have the column
`k₀` identically `1` and the other entries independent uniform signs (Talagrand, Section 4.1,
(4.20)). For every set `E` of arrays, `ℙ(ζ ∈ E)` is the probability, for a fully independent
uniform array `a`, that `a` with each row multiplied by its entry in column `k₀` lies in `E`. -/
theorem measureReal_array_mem_eq_of_pivot [Fintype ι] [Fintype κ]
    (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (E : Set (ι × κ → ℤˣ)) :
    P.real {ω | (fun p => ζ p ω) ∈ E} =
      (Measure.pi fun _ : ι × κ => uniformOn (Set.univ : Set ℤˣ)).real
        {a | (fun p => a (p.1, k₀) * a p) ∈ E} := by
  classical
  set P₀ : Measure (ι × κ → ℤˣ) := Measure.pi fun _ => uniformOn (Set.univ : Set ℤˣ) with hP₀
  obtain ⟨hη, hηlaw⟩ := iIndepFun_hasLaw_eval_pi
    (fun _ : ι × κ => uniformOn (Set.univ : Set ℤˣ))
  -- extend an off-pivot array by the constant column
  let Φ : ({p : ι × κ // p.2 ≠ k₀} → ℤˣ) → (ι × κ → ℤˣ) :=
    fun a p => if h : p.2 = k₀ then 1 else a ⟨p, h⟩
  have hΦv : ∀ (a : ι × κ → ℤˣ), Φ (fun q => a (q.1.1, k₀) * a q.1) =
      fun p => a (p.1, k₀) * a p := fun a => by
    funext ⟨i, k⟩
    by_cases h : k = k₀
    · subst h; simp [Φ, Int.units_mul_self]
    · simp [Φ, h]
  have hflip := iIndepFun_hasLaw_uniform_mul_column_of_ne
    (fun p (a : ι × κ → ℤˣ) => a p) k₀ hη hηlaw
  have hL₀ := hflip.1.hasLaw_pi hflip.2
  have hL := hind.hasLaw_pi hlaw
  have hζ : ∀ ω, (fun p => ζ p ω) = Φ (fun q => ζ q.1 ω) := fun ω => by
    funext ⟨i, k⟩
    by_cases h : k = k₀
    · subst h; simp [Φ, hpiv]
    · simp [Φ, h]
  have e1 := hL.measureReal_eq (p := fun b => Φ b ∈ E) .of_discrete
  have e2 := hL₀.measureReal_eq (p := fun b => Φ b ∈ E) .of_discrete
  have h1 : P.real {ω | (fun p => ζ p ω) ∈ E} = P.real {ω | Φ (fun q => ζ q.1 ω) ∈ E} := by
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, ← hζ ω]
  have h2 : P₀.real {a | Φ (fun q => a (q.1.1, k₀) * a q.1) ∈ E} =
      P₀.real {a | (fun p => a (p.1, k₀) * a p) ∈ E} := by
    congr 1; ext a; simp only [Set.mem_ofPred_eq, hΦv]
  rw [h1, e1, ← e2, h2]

/-- **The pivot array is a.e.-measurable.** If the column `k₀` of `ζ : ι × κ → Ω → γ` is
constant and the other entries are a.e.-measurable (e.g. uniform signs, by `HasLaw.aemeasurable`),
then so is the array `ω ↦ (ζ p ω)ₚ`. -/
theorem aemeasurable_pivot_array {γ : Type*} [MeasurableSpace γ] [Countable ι] [Countable κ]
    (k₀ : κ) {c : γ} {ζ : ι × κ → Ω → γ} (hpiv : ∀ i ω, ζ (i, k₀) ω = c)
    (hm : ∀ q : {p : ι × κ // p.2 ≠ k₀}, AEMeasurable (ζ q.1) P) :
    AEMeasurable (fun ω p => ζ p ω) P := by
  refine aemeasurable_pi_iff.2 fun p => ?_
  by_cases hp : p.2 = k₀
  · have : (fun ω => ζ p ω) = fun _ => c := funext fun ω => by
      obtain ⟨i, j⟩ := p
      simp only at hp
      subst hp
      exact hpiv i ω
    rw [this]
    exact aemeasurable_const
  · exact hm ⟨p, hp⟩

/-- **Every function of the pivot array is integrable.** Let `ζ : ι × κ → Ω → γ` take values in a
finite type, with the column `k₀` constant and the other entries a.e.-measurable (e.g. uniform
signs). The array `ω ↦ (ζ p ω)ₚ` takes finitely many values, so every function of it is integrable
under a finite measure (`integrable_comp_of_finite`); this is how disorder averages of Gibbs
quantities are shown integrable. -/
theorem integrable_comp_pivot_array {γ : Type*} [MeasurableSpace γ] [Finite γ]
    [MeasurableSingletonClass γ] [Finite ι] [Finite κ] [IsFiniteMeasure P] {F : Type*}
    [NormedAddCommGroup F] (k₀ : κ) {c : γ} {ζ : ι × κ → Ω → γ} (hpiv : ∀ i ω, ζ (i, k₀) ω = c)
    (hm : ∀ q : {p : ι × κ // p.2 ≠ k₀}, AEMeasurable (ζ q.1) P) (Φ : (ι × κ → γ) → F) :
    Integrable (fun ω => Φ fun p => ζ p ω) P :=
  integrable_comp_of_finite (aemeasurable_pivot_array k₀ hpiv hm) Φ

/-- **(A.60) for the array with first pattern equal to one** (Talagrand, Section 4.1 (4.20) and
Appendix A.9). Let `ζ : ι × κ → Ω → ℤˣ` have the column `k₀` identically `1` and the other entries
independent uniform signs. Then the bound of
`measureReal_exists_card_opNorm_sum_rankOne_sub_id_gt_le` holds for the rows of `ζ`, although
the projections of such a row are not centered. -/
theorem measureReal_exists_card_opNorm_sum_rankOne_sub_id_gt_le_of_pivot [Finite ι] [Fintype κ]
    (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (I : Finset ι) (j : ℕ) (s : ℝ) :
    P.real {ω | ∃ J ⊆ I, J.card = j ∧ 8 * s < ‖∑ i ∈ J,
        ((innerSL ℝ (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)).smulRight
          (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))‖} ≤
      I.card.choose j *
        (4 * 25 ^ Fintype.card κ * Real.exp (-min (s ^ 2 / (1600 * j)) (s / 16))) := by
  have := Fintype.ofFinite ι
  set E : Set (ι × κ → ℤˣ) := {a | ∃ J ⊆ I, J.card = j ∧ 8 * s < ‖∑ i ∈ J,
        ((innerSL ℝ (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ)).smulRight
          (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))‖} with hEdef
  have hE : ∀ a : ι × κ → ℤˣ, (fun p => a (p.1, k₀) * a p) ∈ E ↔ a ∈ E := fun a => by
    simp only [hEdef, Set.mem_ofPred_eq]
    refine exists_congr fun J => and_congr_right fun _ => and_congr_right fun _ => ?_
    have hs : ∑ i ∈ J, ((innerSL ℝ (WithLp.toLp 2 fun k => (((a (i, k₀) * a (i, k) : ℤˣ) : ℤ) : ℝ) :
          EuclideanSpace ℝ κ)).smulRight
        (WithLp.toLp 2 fun k => (((a (i, k₀) * a (i, k) : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) =
      ∑ i ∈ J, ((innerSL ℝ (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) :
          EuclideanSpace ℝ κ)).smulRight
        (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ) -
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ)) :=
      Finset.sum_congr rfl fun i _ => by rw [rankOne_row_flip k₀ a i]
    rw [hs]
  have hflip : {a : ι × κ → ℤˣ | (fun p => a (p.1, k₀) * a p) ∈ E} = E := Set.ext hE
  refine ((measureReal_array_mem_eq_of_pivot k₀ hpiv hind hlaw E).trans (by rw [hflip])).trans_le ?_
  exact measureReal_exists_card_opNorm_sum_rankOne_sub_id_gt_le (fun p => measurable_pi_apply p)
    (iIndepFun_hasLaw_eval_pi (fun _ : ι × κ => uniformOn (Set.univ : Set ℤˣ))).1
    (iIndepFun_hasLaw_eval_pi (fun _ : ι × κ => uniformOn (Set.univ : Set ℤˣ))).2 I j s

/-- **(A.55)--(A.56) for the array with first pattern equal to one.** The fixed-set version of
`measureReal_exists_card_opNorm_sum_rankOne_sub_id_gt_le_of_pivot`, for one finite set `J` of
rows. -/
theorem measureReal_opNorm_sum_rankOne_sub_id_gt_le_of_pivot [Finite ι] [Fintype κ]
    [IsProbabilityMeasure P] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (J : Finset ι) (s : ℝ) :
    P.real {ω | 8 * s < ‖∑ i ∈ J,
        ((innerSL ℝ (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)).smulRight
          (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ) -
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ κ))‖} ≤
      4 * 25 ^ Fintype.card κ * Real.exp (-min (s ^ 2 / (1600 * J.card)) (s / 16)) := by
  have h := measureReal_exists_card_opNorm_sum_rankOne_sub_id_gt_le_of_pivot k₀ hpiv hind hlaw
    J J.card s
  rw [Nat.choose_self, Nat.cast_one, one_mul] at h
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h
  intro ω hω
  exact ⟨J, subset_rfl, rfl, hω⟩

end SpinGlasses
