/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.PredictableFrame
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Adaptive queries to a symmetric Gaussian matrix

For a matrix `G` with i.i.d. standard Gaussian entries, `goeMul G q` is `(G + Gᵀ) q / √2`, the
product of a GOE matrix (off-diagonal variance one) with `q`. Ask for the products with vectors
`q 0, q 1, …`, each chosen from the previous answers, pairwise orthogonal and of norm one or zero.
The answers have the same law as an explicit recursion driven by independent standard Gaussian
vectors.

## Main results

* `Function.isFixedPt_iterate_of_predictable`: a triangular recursion has a solution.
* `ProbabilityTheory.map_goeMul_adaptive`.

## References

* E. Bolthausen, *An iterative construction of solutions of the TAP equations for the
  Sherrington-Kirkpatrick model*, Comm. Math. Phys. 325 (2014).
* Y. M. Lu, *Householder dice: a matrix-free algorithm for simulating dynamics on Gaussian and
  random orthogonal ensembles*, IEEE Trans. Inform. Theory 67 (2021).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped RealInnerProductSpace

/-! ### Triangular recursions -/

namespace Function

variable {β : Type*} {K : ℕ} {Φ : (Fin K → β) → Fin K → β}

/-- Two solutions of a recursion in which the `k`-th value only depends on the earlier ones are
equal. -/
theorem eq_of_predictable (hΦ : ∀ k x x', (∀ j < k, x j = x' j) → Φ x k = Φ x' k)
    {x x' : Fin K → β} (hx : IsFixedPt Φ x) (hx' : IsFixedPt Φ x') : x = x' := by
  funext k
  induction k using WellFoundedLT.induction with
  | ind k ih => rw [← congrFun hx k, ← congrFun hx' k]; exact hΦ k _ _ ih

/-- A recursion in which the `k`-th value only depends on the earlier ones is solved by iterating
it `K` times. -/
theorem isFixedPt_iterate_of_predictable
    (hΦ : ∀ k x x', (∀ j < k, x j = x' j) → Φ x k = Φ x' k) (x₀ : Fin K → β) :
    IsFixedPt Φ (Φ^[K] x₀) := by
  have h (t : ℕ) : ∀ k : Fin K, (k : ℕ) < t → Φ^[t + 1] x₀ k = Φ^[t] x₀ k := by
    induction t with
    | zero => simp
    | succ t ih =>
      intro k hk
      rw [iterate_succ_apply', iterate_succ_apply' Φ t]
      exact hΦ k _ _ fun j hj => ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hk))
  funext k
  rw [← iterate_succ_apply' Φ K]
  exact h K k k.isLt

/-- The solution of a triangular recursion by iteration is measurable in the parameters. -/
theorem measurable_iterate_param {A β : Type*} [MeasurableSpace A] [MeasurableSpace β]
    {Φ : A → β → β} (hΦ : Measurable fun p : A × β => Φ p.1 p.2) (x₀ : β) (t : ℕ) :
    Measurable fun a => (Φ a)^[t] x₀ := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [iterate_succ_apply']
    exact hΦ.comp (measurable_id.prodMk ih)

end Function

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

local notation "V" => EuclideanSpace ℝ ι
local notation "M" => EuclideanSpace ℝ (ι × ι)

/-! ### The symmetrized matrix and its adjoint -/

/-- `goeMul G q` is the product `(G + Gᵀ) q / √2` of the symmetrized matrix with a vector. -/
scoped macro:max "goeMul " G:term:max ppSpace q:term:max : term =>
  `(WithLp.toLp 2 fun i => (∑ j, ($G (i, j) + $G (j, i)) * ($q : EuclideanSpace ℝ _) j) / √2)

theorem goeMul_zero (G : M) : goeMul G 0 = 0 := by
  ext i
  simp

theorem goeMul_sum_smul {κ : Type*} (G : M) (s : Finset κ) (c : κ → ℝ) (q : κ → V) :
    goeMul G (∑ j ∈ s, c j • q j) = ∑ j ∈ s, c j • goeMul G (q j) := by
  ext i
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact congrArg (· / √2) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem measurable_goeMul {A : Type*} [MeasurableSpace A] {G : A → M} {q : A → V}
    (hG : Measurable G) (hq : Measurable q) : Measurable fun a => goeMul (G a) (q a) := by
  have h : Continuous fun p : M × V => goeMul p.1 p.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h1 (p : ι × ι) : Continuous fun x : M × V => x.1 p :=
      (PiLp.continuous_apply 2 _ p).comp continuous_fst
    have h2 (j : ι) : Continuous fun x : M × V => x.2 j :=
      (PiLp.continuous_apply 2 _ j).comp continuous_snd
    have h3 (j : ι) : Continuous fun x : M × V => (x.1 (i, j) + x.1 (j, i)) * x.2 j :=
      ((h1 _).add (h1 _)).mul (h2 j)
    exact (continuous_finsetSum _ fun j _ => h3 j).div_const _
  -- elaborated before it is unified with the goal, which is much cheaper
  have h' := h.measurable.comp (hG.prodMk hq)
  exact h'

/-- The symmetric matrix `(u qᵀ + q uᵀ) / √2`. -/
private def symTensor (q u : V) : M :=
  WithLp.toLp 2 fun p => (u p.1 * q p.2 + q p.1 * u p.2) / √2

private theorem inner_eq_sum (a b : V) : ⟪a, b⟫ = ∑ i, a i * b i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem inner_symTensor_left (q u : V) (G : M) :
    ⟪symTensor q u, G⟫ = ⟪u, goeMul G q⟫ := by
  have hswap : ∑ i, ∑ j, q i * u j * G (i, j) = ∑ i, ∑ j, u i * q j * G (j, i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 : ⟪symTensor q u, G⟫ =
      (∑ i, ∑ j, u i * q j * G (i, j) + ∑ i, ∑ j, q i * u j * G (i, j)) / √2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, symTensor,
      Fintype.sum_prod_type, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ⟪u, goeMul G q⟫ =
      (∑ i, ∑ j, u i * q j * G (i, j) + ∑ i, ∑ j, u i * q j * G (j, i)) / √2 := by
    simp only [inner_eq_sum, ← Finset.sum_add_distrib, Finset.sum_div,
      mul_div_assoc', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, hswap]

private theorem goeMul_symTensor (q u q' : V) :
    goeMul (symTensor q u) q' = ⟪q, q'⟫ • u + ⟪u, q'⟫ • q := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  ext i
  simp only [PiLp.toLp_apply, symTensor, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    inner_eq_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  rw [sq, h2]
  ring

/-- The symmetrized matrix is self-adjoint. -/
theorem inner_goeMul_left (G : M) (a b : V) : ⟪goeMul G a, b⟫ = ⟪a, goeMul G b⟫ := by
  simp only [inner_eq_sum, div_mul_eq_mul_div, mul_div_assoc', ← Finset.sum_div,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg (· / √2) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  ring

/-! ### The observation operators of an orthogonal family of queries -/

variable {K : ℕ}

/-- The vectors are pairwise orthogonal, and each has norm one or is zero. -/
def IsOrthonormalOrZero (q : Fin K → V) : Prop :=
  (∀ j k, j ≠ k → ⟪q j, q k⟫ = 0) ∧ ∀ k, q k = 0 ∨ ‖q k‖ = 1

/-- Unfolding lemma for `IsOrthonormalOrZero`. -/
theorem isOrthonormalOrZero_def (q : Fin K → V) : IsOrthonormalOrZero q ↔
    (∀ j k, j ≠ k → ⟪q j, q k⟫ = 0) ∧ ∀ k, q k = 0 ∨ ‖q k‖ = 1 := Iff.rfl

/-- The projection of `v` onto the complement of the queries before `k`. -/
private def residual (q : Fin K → V) (k : Fin K) (v : V) : V :=
  v - ∑ j ∈ Finset.Iio k, ⟪q j, v⟫ • q j

private theorem residual_def (q : Fin K → V) (k : Fin K) (v : V) :
    residual q k v = v - ∑ j ∈ Finset.Iio k, ⟪q j, v⟫ • q j := (rfl)

/-- The self-adjoint weighting `P + (1/√2 - 1) q_k q_kᵀ` of the answer to the `k`-th query. -/
private def weight (q : Fin K → V) (k : Fin K) : V →ₗ[ℝ] V where
  toFun v := residual q k v + ((√2)⁻¹ - 1) • ⟪q k, v⟫ • q k
  map_add' a b := by
    simp only [residual_def, inner_add_right, add_smul, Finset.sum_add_distrib, smul_add]
    abel
  map_smul' c a := by
    simp only [residual_def, real_inner_smul_right, mul_smul, ← Finset.smul_sum, smul_sub, smul_add,
      RingHom.id_apply, smul_comm c ((√2)⁻¹ - 1)]

/-- The `k`-th observation operator. -/
private def obsOp (q : Fin K → V) (k : Fin K) : V →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => symTensor (q k) (weight q k v)
      map_add' := fun a b => by
        ext p
        simp only [map_add, symTensor, PiLp.add_apply]
        ring
      map_smul' := fun c a => by
        ext p
        simp only [map_smul, symTensor, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

private theorem obsOp_apply (q : Fin K → V) (k : Fin K) (v : V) :
    obsOp q k v = symTensor (q k) (weight q k v) := rfl

private theorem weight_apply (q : Fin K → V) (k : Fin K) (v : V) :
    weight q k v = residual q k v + ((√2)⁻¹ - 1) • ⟪q k, v⟫ • q k := rfl

private theorem inner_weight_left (q : Fin K → V) (k : Fin K) (a b : V) :
    ⟪weight q k a, b⟫ = ⟪a, weight q k b⟫ := by
  simp only [weight_apply, residual_def, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm a]
  congr 1
  · exact congrArg _ (Finset.sum_congr rfl fun j _ => by ring)
  · ring

private theorem adjoint_obsOp (q : Fin K → V) (k : Fin K) (G : M) :
    (obsOp q k).adjoint G = weight q k (goeMul G (q k)) := by
  refine ext_inner_left ℝ fun v => ?_
  rw [adjoint_inner_right, obsOp_apply, inner_symTensor_left, inner_weight_left]

variable {q : Fin K → EuclideanSpace ℝ ι} (hq : IsOrthonormalOrZero q)
include hq

private theorem inner_residual_eq_zero {j k : Fin K} (hj : j < k) (v : V) :
    ⟪q j, residual q k v⟫ = 0 := by
  rw [residual_def, inner_sub_right, inner_sum, Finset.sum_eq_single j]
  · rcases hq.2 j with h | h
    · simp [h]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, h]
      ring
  · intro i _ hi
    rw [real_inner_smul_right, hq.1 j i hi.symm, mul_zero]
  · exact fun h => absurd (Finset.mem_Iio.2 hj) h

omit hq in
private theorem residual_eq_self {k : Fin K} {v : V} (hv : ∀ j < k, ⟪q j, v⟫ = 0) :
    residual q k v = v := by
  rw [residual_def, Finset.sum_eq_zero fun j hj => by rw [hv j (Finset.mem_Iio.1 hj), zero_smul],
    sub_zero]

private theorem inner_weight_eq_zero {j k : Fin K} (hj : j < k) (v : V) :
    ⟪q j, weight q k v⟫ = 0 := by
  rw [weight_apply, inner_add_right, inner_residual_eq_zero hq hj, real_inner_smul_right,
    real_inner_smul_right, hq.1 j k hj.ne]
  ring

private theorem residual_residual (k : Fin K) (v : V) :
    residual q k (residual q k v) = residual q k v :=
  residual_eq_self fun _ hj => inner_residual_eq_zero hq hj v

private theorem residual_query (k : Fin K) : residual q k (q k) = q k :=
  residual_eq_self fun j hj => hq.1 j k hj.ne

private theorem inner_query_residual (k : Fin K) (v : V) :
    ⟪q k, residual q k v⟫ = ⟪q k, v⟫ := by
  rw [residual_def, inner_sub_right, inner_sum, Finset.sum_eq_zero, sub_zero]
  intro j hj
  rw [real_inner_smul_right, hq.1 k j (Finset.mem_Iio.1 hj).ne', mul_zero]

private theorem inner_query_weight {k : Fin K} (hk : ‖q k‖ = 1) (v : V) :
    ⟪q k, weight q k v⟫ = (√2)⁻¹ * ⟪q k, v⟫ := by
  rw [weight_apply, inner_add_right, inner_query_residual hq, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hk]
  ring

private theorem adjoint_obsOp_obsOp (k : Fin K) (v : V) :
    (obsOp q k).adjoint (obsOp q k v) = if q k = 0 then 0 else residual q k v := by
  split_ifs with h0
  · have h : obsOp q k = 0 := by
      ext v p
      simp [obsOp_apply, symTensor, h0]
    simp [h]
  have hk : ‖q k‖ = 1 := (hq.2 k).resolve_left h0
  have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  have hs0 : √2 ≠ (0 : ℝ) := by positivity
  have h1 : goeMul (obsOp q k v) (q k) = residual q k v + ((√2 - 1) * ⟪q k, v⟫) • q k := by
    rw [obsOp_apply, goeMul_symTensor, real_inner_self_eq_norm_sq, hk, real_inner_comm (q k),
      inner_query_weight hq hk, weight_apply, one_pow, one_smul, add_assoc, smul_smul,
      ← add_smul]
    refine congrArg (residual q k v + · • q k) ?_
    field_simp
    linear_combination -⟪q k, v⟫ * hs
  have h2 : residual q k (residual q k v + ((√2 - 1) * ⟪q k, v⟫) • q k) =
      residual q k v + ((√2 - 1) * ⟪q k, v⟫) • q k := by
    refine residual_eq_self fun j hj => ?_
    rw [inner_add_right, inner_residual_eq_zero hq hj, real_inner_smul_right, hq.1 j k hj.ne]
    ring
  rw [adjoint_obsOp, h1, weight_apply, h2, inner_add_right, inner_query_residual hq,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hk, add_assoc, smul_smul, ← add_smul]
  refine (congrArg (residual q k v + · • q k) ?_).trans (by rw [zero_smul, add_zero])
  field_simp
  ring

private theorem adjoint_obsOp_obsOp_adjoint (k : Fin K) (G : M) :
    (obsOp q k).adjoint (obsOp q k ((obsOp q k).adjoint G)) = (obsOp q k).adjoint G := by
  rw [adjoint_obsOp_obsOp hq]
  split_ifs with h0
  · simp [adjoint_obsOp, h0, weight_apply, residual_def, ← Pi.zero_def]
  rw [adjoint_obsOp]
  exact residual_eq_self fun j hj => inner_weight_eq_zero hq hj _

private theorem adjoint_obsOp_obsOp_of_ne {j k : Fin K} (hjk : j ≠ k) (v : V) :
    (obsOp q j).adjoint (obsOp q k v) = 0 := by
  refine ext_inner_left ℝ fun x => ?_
  rw [inner_zero_right, adjoint_inner_right, obsOp_apply, obsOp_apply, inner_symTensor_left,
    goeMul_symTensor, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hq.1 k j hjk.symm, zero_mul, zero_add]
  rcases lt_or_gt_of_ne hjk with h | h
  · rw [real_inner_comm (q j) (weight q k v), inner_weight_eq_zero hq h, zero_mul]
  · rw [real_inner_comm (q k) (weight q j x), inner_weight_eq_zero hq h, mul_zero]

/-- The answer to the `k`-th query is recovered from the observation and the earlier answers. -/
private theorem goeMul_eq_adjoint_add (G : M) (k : Fin K) :
    goeMul G (q k) = (obsOp q k).adjoint G +
      (√2 - 1) • ⟪q k, (obsOp q k).adjoint G⟫ • q k +
      ∑ j ∈ Finset.Iio k, ⟪goeMul G (q j), q k⟫ • q j := by
  have hsum : ∑ j ∈ Finset.Iio k, ⟪goeMul G (q j), q k⟫ • q j =
      goeMul G (q k) - residual q k (goeMul G (q k)) := by
    simp only [residual_def, sub_sub_cancel, inner_goeMul_left]
  rcases hq.2 k with h0 | hk
  · simp [adjoint_obsOp, h0, ← Pi.zero_def]
  have hs : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  have hs0 : √2 ≠ (0 : ℝ) := by positivity
  set w := goeMul G (q k) with hw
  have h1 : weight q k w + (√2 - 1) • ⟪q k, weight q k w⟫ • q k = residual q k w := by
    rw [inner_query_weight hq hk, weight_apply, add_assoc]
    simp only [smul_smul, ← add_smul]
    refine (congrArg (residual q k w + · • q k) ?_).trans (by rw [zero_smul, add_zero])
    field_simp
    ring
  rw [adjoint_obsOp, ← hw, hsum, h1, add_sub_cancel]

/-! ### Adaptive queries -/

omit hq

private theorem continuous_obsOp (k : Fin K) :
    Continuous fun q : Fin K → EuclideanSpace ℝ ι => obsOp q k := by
  refine continuous_clm_apply.2 fun v => ?_
  have h1 : Continuous fun q : Fin K → EuclideanSpace ℝ ι => weight q k v := by
    simp only [weight_apply, residual_def]
    fun_prop
  simp only [obsOp_apply, symTensor]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  have h2 (i : ι) : Continuous fun q : Fin K → EuclideanSpace ℝ ι => weight q k v i :=
    (PiLp.continuous_apply 2 _ i).comp h1
  have h3 (i : ι) : Continuous fun q : Fin K → EuclideanSpace ℝ ι => q k i :=
    (PiLp.continuous_apply 2 _ i).comp (continuous_apply k)
  exact (((h2 _).mul (h3 _)).add ((h3 _).mul (h2 _))).div_const _

/-- Applying the adjoint of a measurably varying operator is measurable. -/
private theorem measurable_adjoint_apply {A : Type*} [MeasurableSpace A]
    {T : A → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (ι × ι)}
    (hT : Measurable T) {x : A → EuclideanSpace ℝ (ι × ι)} (hx : Measurable x) :
    Measurable fun a => (T a).adjoint (x a) := by
  have h : Measurable fun q : (EuclideanSpace ℝ (ι × ι) →L[ℝ] EuclideanSpace ℝ ι) ×
      EuclideanSpace ℝ (ι × ι) => q.1 q.2 :=
    (continuous_fst.clm_apply continuous_snd).measurable
  exact h.comp (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ ι)
    (F := EuclideanSpace ℝ (ι × ι))).continuous.measurable.comp hT).prodMk hx)

private theorem obsOp_congr {q q' : Fin K → EuclideanSpace ℝ ι} {k : Fin K} (hk : q k = q' k)
    (h : ∀ j < k, q j = q' j) : obsOp q k = obsOp q' k := by
  have hr (v : EuclideanSpace ℝ ι) : residual q k v = residual q' k v := by
    rw [residual_def, residual_def]
    exact congrArg _ (Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_Iio.1 hj)])
  ext1 v
  rw [obsOp_apply, obsOp_apply, weight_apply, weight_apply, hr, hk]

variable {Q : (Fin K → EuclideanSpace ℝ ι) → Fin K → EuclideanSpace ℝ ι}

/-- One step of the recursion recovering the answers from the observations. -/
private def answerStep (Q : (Fin K → EuclideanSpace ℝ ι) → Fin K → EuclideanSpace ℝ ι)
    (y w : Fin K → EuclideanSpace ℝ ι) (k : Fin K) : EuclideanSpace ℝ ι :=
  y k + (√2 - 1) • ⟪Q w k, y k⟫ • Q w k + ∑ j ∈ Finset.Iio k, ⟪w j, Q w k⟫ • Q w j

private theorem answerStep_def (y w : Fin K → EuclideanSpace ℝ ι) (k : Fin K) :
    answerStep Q y w k = y k + (√2 - 1) • ⟪Q w k, y k⟫ • Q w k +
      ∑ j ∈ Finset.Iio k, ⟪w j, Q w k⟫ • Q w j := (rfl)

private theorem answerStep_congr (hQpred : ∀ k w w', (∀ j < k, w j = w' j) → Q w k = Q w' k)
    {y y' w w' : Fin K → EuclideanSpace ℝ ι} {k : Fin K} (hy : y k = y' k)
    (h : ∀ j < k, w j = w' j) : answerStep Q y w k = answerStep Q y' w' k := by
  have hq : Q w k = Q w' k := hQpred k _ _ h
  have hs : ∑ j ∈ Finset.Iio k, ⟪w j, Q w k⟫ • Q w j =
      ∑ j ∈ Finset.Iio k, ⟪w' j, Q w' k⟫ • Q w' j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Iio.1 hj
    rw [h j hj', hq, hQpred j w w' fun i hi => h i (hi.trans hj')]
  rw [answerStep_def, answerStep_def, hs, hy, hq]

private theorem simStep_congr (hQpred : ∀ k w w', (∀ j < k, w j = w' j) → Q w k = Q w' k)
    {w w' : Fin K → EuclideanSpace ℝ ι} {k : Fin K} (x : EuclideanSpace ℝ ι)
    (h : ∀ j < k, w j = w' j) :
    (if Q w k = 0 then (0 : EuclideanSpace ℝ ι) else
      x - ∑ j ∈ Finset.Iio k, ⟪Q w j, x⟫ • Q w j + (√2 - 1) • ⟪Q w k, x⟫ • Q w k +
        ∑ j ∈ Finset.Iio k, ⟪w j, Q w k⟫ • Q w j) =
    if Q w' k = 0 then 0 else
      x - ∑ j ∈ Finset.Iio k, ⟪Q w' j, x⟫ • Q w' j + (√2 - 1) • ⟪Q w' k, x⟫ • Q w' k +
        ∑ j ∈ Finset.Iio k, ⟪w' j, Q w' k⟫ • Q w' j := by
  have hq : Q w k = Q w' k := hQpred k _ _ h
  have hj (j : Fin K) (hj : j ∈ Finset.Iio k) : Q w j = Q w' j :=
    hQpred j _ _ fun i hi => h i (hi.trans (Finset.mem_Iio.1 hj))
  have h1 : ∑ j ∈ Finset.Iio k, ⟪Q w j, x⟫ • Q w j =
      ∑ j ∈ Finset.Iio k, ⟪Q w' j, x⟫ • Q w' j :=
    Finset.sum_congr rfl fun j hj' => by rw [hj j hj']
  have h2 : ∑ j ∈ Finset.Iio k, ⟪w j, Q w k⟫ • Q w j =
      ∑ j ∈ Finset.Iio k, ⟪w' j, Q w' k⟫ • Q w' j :=
    Finset.sum_congr rfl fun j hj' => by rw [h j (Finset.mem_Iio.1 hj'), hq, hj j hj']
  rw [h1, h2, hq]

private theorem exists_answers_of_observations (hQ : Measurable Q)
    (hQpred : ∀ k w w', (∀ j < k, w j = w' j) → Q w k = Q w' k) :
    ∃ W : (Fin K → EuclideanSpace ℝ ι) → Fin K → EuclideanSpace ℝ ι, Measurable W ∧
      (∀ y k, W y k = answerStep Q y (W y) k) ∧
      ∀ y y' k, (∀ j ≤ k, y j = y' j) → W y k = W y' k := by
  set W := fun y => (answerStep Q y)^[K] 0 with hW
  have hfix (y : Fin K → EuclideanSpace ℝ ι) (k : Fin K) : W y k = answerStep Q y (W y) k :=
    (congrFun (Function.isFixedPt_iterate_of_predictable (Φ := answerStep Q y)
      (fun _ _ _ h => answerStep_congr hQpred rfl h) 0) k).symm
  refine ⟨W, Function.measurable_iterate_param ?_ 0 K, hfix, fun y y' k => ?_⟩
  · refine Measurable.of_eval fun k => ?_
    have hq (j : Fin K) : Measurable fun p : (Fin K → EuclideanSpace ℝ ι) ×
        (Fin K → EuclideanSpace ℝ ι) => Q p.2 j :=
      (measurable_pi_apply j).comp (hQ.comp measurable_snd)
    simp only [answerStep_def]
    fun_prop
  · induction k using WellFoundedLT.induction with
    | ind k ih =>
      intro h
      rw [hfix y, hfix y']
      exact answerStep_congr hQpred (h k le_rfl) fun j hj =>
        ih j hj fun i hi => h i (hi.trans hj.le)

/-- The observations driven by independent noises solve a triangular recursion. -/
private theorem exists_observations_of_noise
    {T : Fin K → (Fin K → EuclideanSpace ℝ ι) →
      EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (ι × ι)} (hTm : ∀ k, Measurable (T k))
    (hTpred : ∀ k y y', (∀ j < k, y j = y' j) → T k y = T k y') :
    ∃ Y : (Fin K → EuclideanSpace ℝ ι) → Fin K → EuclideanSpace ℝ ι, Measurable Y ∧
      ∀ g k, Y g k = (T k (Y g)).adjoint (T k (Y g) (g k)) := by
  set Φ := fun (g y : Fin K → EuclideanSpace ℝ ι) (k : Fin K) =>
    (T k y).adjoint (T k y (g k)) with hΦ
  refine ⟨fun g => (Φ g)^[K] 0, ?_, fun g k => (congrFun
    (Function.isFixedPt_iterate_of_predictable (Φ := Φ g) (fun k y y' h => by
      simp only [hΦ, hTpred k y y' h]) 0) k).symm⟩
  refine Function.measurable_iterate_param (Measurable.of_eval fun k => ?_) 0 K
  have happ : Measurable fun q : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (ι × ι)) ×
      EuclideanSpace ℝ ι => q.1 q.2 :=
    (continuous_fst.clm_apply continuous_snd).measurable
  have hA : Measurable fun p : (Fin K → EuclideanSpace ℝ ι) × (Fin K → EuclideanSpace ℝ ι) =>
      T k p.2 := (hTm k).comp measurable_snd
  exact measurable_adjoint_apply hA
    (happ.comp (hA.prodMk ((measurable_pi_apply k).comp measurable_fst)))

/-- **A symmetric Gaussian matrix queried adaptively.** Let the `k`-th query `Q w k` depend only
on the earlier answers `w j`, `j < k`, the queries being pairwise orthogonal with norm one or
zero. Let `R G` be the answers for the matrix `G` and `Z g` the answers of the recursion driven by
the independent standard Gaussian vectors `g k`. Then `R` under the matrix law and `Z` under the
law of `g` have the same distribution. -/
theorem map_goeMul_adaptive
    {Q : (Fin K → EuclideanSpace ℝ ι) → Fin K → EuclideanSpace ℝ ι} (hQ : Measurable Q)
    (hQpred : ∀ k w w', (∀ j < k, w j = w' j) → Q w k = Q w' k)
    (hQon : ∀ w, IsOrthonormalOrZero (Q w))
    {R : EuclideanSpace ℝ (ι × ι) → Fin K → EuclideanSpace ℝ ι} (hR : Measurable R)
    (hRG : ∀ G k, R G k = goeMul G (Q (R G) k))
    {Z : (Fin K → EuclideanSpace ℝ ι) → Fin K → EuclideanSpace ℝ ι}
    (hZg : ∀ g k, Z g k = if Q (Z g) k = 0 then 0 else
      g k - ∑ j ∈ Finset.Iio k, ⟪Q (Z g) j, g k⟫ • Q (Z g) j +
        (√2 - 1) • ⟪Q (Z g) k, g k⟫ • Q (Z g) k +
        ∑ j ∈ Finset.Iio k, ⟪Z g j, Q (Z g) k⟫ • Q (Z g) j) :
    (stdGaussian (EuclideanSpace ℝ (ι × ι))).map R =
      (Measure.pi fun _ : Fin K => stdGaussian (EuclideanSpace ℝ ι)).map Z := by
  obtain ⟨W, hW, hWy, hWpred⟩ := exists_answers_of_observations hQ hQpred
  set T := fun (k : Fin K) (y : Fin K → EuclideanSpace ℝ ι) => obsOp (Q (W y)) k with hT
  have hTpred (k : Fin K) (y y' : Fin K → EuclideanSpace ℝ ι) (h : ∀ j < k, y j = y' j) :
      T k y = T k y' := by
    have hq : Q (W y) k = Q (W y') k :=
      hQpred k _ _ fun j hj => hWpred y y' j fun i hi => h i (hi.trans_lt hj)
    have hql : ∀ j < k, Q (W y) j = Q (W y') j := fun j hj =>
      hQpred j _ _ fun i hi => hWpred y y' i fun l hl => h l (hl.trans_lt (hi.trans hj))
    exact obsOp_congr hq hql
  set Y := fun (G : EuclideanSpace ℝ (ι × ι)) (k : Fin K) =>
    (obsOp (Q (R G)) k).adjoint G with hY
  have hWY (G : EuclideanSpace ℝ (ι × ι)) : W (Y G) = R G := by
    refine Function.eq_of_predictable (Φ := fun w k => Y G k +
      (√2 - 1) • ⟪Q w k, Y G k⟫ • Q w k + ∑ j ∈ Finset.Iio k, ⟪w j, Q w k⟫ • Q w j)
      (fun k w w' h => answerStep_congr hQpred rfl h) (funext fun k => (hWy (Y G) k).symm)
      (funext fun k => ?_)
    have h := goeMul_eq_adjoint_add (hQon (R G)) G k
    simp only [← hRG] at h
    exact h.symm
  have hTm (k : Fin K) : Measurable (T k) := (continuous_obsOp k).measurable.comp (hQ.comp hW)
  obtain ⟨Y', hY'm, hY'g⟩ := exists_observations_of_noise hTm hTpred
  have hYm : Measurable Y := Measurable.of_eval fun k =>
    measurable_adjoint_apply (T := fun G => obsOp (Q (R G)) k) (x := fun G => G)
      ((continuous_obsOp k).measurable.comp (hQ.comp hR)) measurable_id
  have hobs := map_adaptive_observation_stdGaussian (T := T) hTm
    (fun k y v => adjoint_obsOp_obsOp_adjoint (hQon (W y)) k _)
    (fun y j k hjk v => adjoint_obsOp_obsOp_of_ne (hQon (W y)) hjk v) hTpred hYm
    (fun G k => by simp only [hT, hWY]; rfl) hY'm hY'g
  have hWZ (g : Fin K → EuclideanSpace ℝ ι) : W (Y' g) = Z g := by
    refine Function.eq_of_predictable (Φ := fun w k => if Q w k = 0 then 0 else
        g k - ∑ j ∈ Finset.Iio k, ⟪Q w j, g k⟫ • Q w j + (√2 - 1) • ⟪Q w k, g k⟫ • Q w k +
          ∑ j ∈ Finset.Iio k, ⟪w j, Q w k⟫ • Q w j)
      (fun k w w' h => simStep_congr hQpred (g k) h) (funext fun k => ?_)
      (funext fun k => (hZg g k).symm)
    have hk : Y' g k = if Q (W (Y' g)) k = 0 then 0 else residual (Q (W (Y' g))) k (g k) := by
      rw [hY'g g k]
      exact adjoint_obsOp_obsOp (hQon _) k (g k)
    have h := hWy (Y' g) k
    rw [answerStep_def, hk] at h
    by_cases h0 : Q (W (Y' g)) k = 0
    · simp only [h0, ↓reduceIte] at h ⊢
      simp [h]
    · simp only [h0, ↓reduceIte] at h ⊢
      conv_rhs => rw [h, inner_query_residual (hQon _), residual_def]
  have hRW : R = W ∘ Y := funext fun G => (hWY G).symm
  have hZW : Z = W ∘ Y' := funext fun g => (hWZ g).symm
  rw [hRW, hZW, ← Measure.map_map hW hYm, ← Measure.map_map hW hY'm, hobs]

end ProbabilityTheory
