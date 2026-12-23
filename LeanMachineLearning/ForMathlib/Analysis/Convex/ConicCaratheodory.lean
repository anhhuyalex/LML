/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Convex.Cone.Caratheodory

/-!
# Conic Carathéodory theorem and nonnegative solutions of linear systems

For a finite family `a : κ → E` of vectors in a real vector space, `InCone a y` says that `y` is a
nonnegative combination of the `a i`.

* `Lasso.conic_caratheodory`: if `y` is in the cone of `a`, then it is in the cone of a linearly
  independent subfamily, of cardinality at most `finrank ℝ E`.
* `Lasso.nonnegative_solution_norm_bound`: in a real normed space there is a constant `C`, depending
  only on `a`, such that every `y` in the cone of `a` has nonnegative coefficients of Euclidean norm
  at most `C ‖y‖`.
* `Lasso.nonnegative_minNorm_solution_norm_bound`: the same bound for the unique nonnegative
  coefficient vector of minimal Euclidean norm.

These results are used for Lemma 4.7 of `docs/Lasso.md` (arXiv:2509.18766), with `E` the Euclidean
space and `a` the columns of a matrix; nothing here depends on the lasso model. The names keep the
`Lasso` namespace they had when they lived in `Optimization/Lasso/LCP.lean`.
-/

@[expose] public section

namespace Lasso

variable {E : Type*}

/-- A conic combination of a finite family of vectors. -/
def InCone {κ : Type*} [Fintype κ] [AddCommMonoid E] [Module ℝ E]
    (a : κ → E) (y : E) : Prop :=
  ∃ coeff : κ → ℝ, (∀ i, 0 ≤ coeff i) ∧ (∑ i, coeff i • a i) = y

section Combinatorial

variable [AddCommGroup E] [Module ℝ E]

/--
Theorem 4.6 from `docs/Lasso.md` (conic Caratheodory theorem), in any finite-dimensional real
vector space `E`: the subfamily has at most `finrank ℝ E` members (for `E = EuclideanSpace ℝ ι`
this is `Fintype.card ι`, by `finrank_euclideanSpace`).

Informal proof reference: `docs/Lasso.md`, Section 4.3, Theorem 4.6.
This is `TauCeti.exists_nonneg_sum_smul_eq_and_linearIndepOn`, with the support of the new
coefficients as subfamily.
-/
theorem conic_caratheodory [Module.Finite ℝ E]
    {κ : Type*} [Fintype κ] (a : κ → E)
    (y : E) (hy : InCone a y) :
    ∃ s : Finset κ,
      s.card ≤ Module.finrank ℝ E ∧
      LinearIndependent ℝ (fun i : {i // i ∈ s} => a i) ∧
      InCone (fun i : {i // i ∈ s} => a i) y := by
  classical
  obtain ⟨c, hc, rfl⟩ := hy
  obtain ⟨c', hc', -, hsum, hli⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_and_linearIndepOn a (c := c) hc
  have hli' : LinearIndependent ℝ
      (fun i : {i // i ∈ Finset.univ.filter fun i => c' i ≠ 0} => a i) := by
    have h : ((Finset.univ.filter fun i => c' i ≠ 0 : Finset κ) : Set κ) =
        Function.support c' := by ext; simp
    rw [← h] at hli
    exact hli
  refine ⟨_, ?_, hli', fun i => c' i, fun i => hc' i, ?_⟩
  · rw [← Fintype.card_coe]
    exact hli'.fintype_card_le_finrank
  · rw [← hsum, Finset.sum_coe_sort _ (fun i => c' i • a i)]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      rw [hi, zero_smul]

-- The feasible set of nonnegative solutions to ∑ z_i a_i = y is convex.
private lemma feasible_set_convex {κ : Type*} [Fintype κ]
    (a : κ → E) (y : E) :
    Convex ℝ {z : κ → ℝ | (∀ i, 0 ≤ z i) ∧ (∑ i, z i • a i) = y} := by
  intro z₁ hz₁ z₂ hz₂ s t hs ht hst
  rcases hz₁ with ⟨hz₁_nonneg, hz₁_sum⟩
  rcases hz₂ with ⟨hz₂_nonneg, hz₂_sum⟩
  constructor
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hs, ht, hz₁_nonneg i, hz₂_nonneg i]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      (∑ i, (s * z₁ i + t * z₂ i) • a i) = (∑ i, ((s * z₁ i) • a i + (t * z₂ i) • a i)) := by
        simp [add_smul]
      _ = (∑ i, (s * z₁ i) • a i) + (∑ i, (t * z₂ i) • a i) := Finset.sum_add_distrib
      _ = s • (∑ i, z₁ i • a i) + t • (∑ i, z₂ i • a i) := by
        simp [Finset.smul_sum, smul_smul]
      _ = s • y + t • y := by rw [hz₁_sum, hz₂_sum]
      _ = (s + t) • y := by rw [add_smul]
      _ = y := by rw [hst, one_smul]

end Combinatorial

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/--
Lemma 4.7 from `docs/Lasso.md`: a feasible nonnegative linear system has a
nonnegative solution with norm controlled by the right-hand side. This holds in any real normed
space `E`; no finite dimension of `E` is needed (only the coefficient space `κ → ℝ` is finite).

Informal proof reference: `docs/Lasso.md`, Section 4.3, Lemma 4.7.
`TauCeti.exists_forall_exists_nonneg_sum_smul_eq_and_le` bounds each coefficient by `M ‖y‖`, hence
the Euclidean norm by `√(card κ) M ‖y‖`.
-/
theorem nonnegative_solution_norm_bound
    {κ : Type*} [Fintype κ] (a : κ → E) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : E, InCone a y →
        ∃ x : κ → ℝ,
          (∀ i, 0 ≤ x i) ∧ (∑ i, x i • a i) = y ∧
            ‖WithLp.toLp 2 x‖ ≤ C * ‖y‖ := by
  obtain ⟨M, hM0, hM⟩ := TauCeti.exists_forall_exists_nonneg_sum_smul_eq_and_le a
  refine ⟨√(Fintype.card κ) * M, by positivity, ?_⟩
  rintro y ⟨c, hc, rfl⟩
  obtain ⟨x, hx, hsum, hle⟩ := hM c hc
  refine ⟨x, hx, hsum, ?_⟩
  rw [EuclideanSpace.norm_eq, mul_assoc,
    ← Real.sqrt_sq (mul_nonneg hM0 (norm_nonneg (∑ i, c i • a i))),
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq
    (nsmul_eq_mul _ _))
  rw [Real.norm_eq_abs, sq_abs]
  exact pow_le_pow_left₀ (hx i) (hle i) 2

/-- A nonempty closed convex set in a strictly convex proper real normed space has a unique point
of minimal norm. -/
theorem _root_.Convex.existsUnique_isMinOn_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [StrictConvexSpace ℝ V] [ProperSpace V] {S : Set V} (hS : Convex ℝ S) (hc : IsClosed S)
    (hne : S.Nonempty) : ∃! x, x ∈ S ∧ IsMinOn (fun z => ‖z‖) S x := by
  obtain ⟨x, hxS, hx⟩ := hc.exists_infDist_eq_dist hne 0
  have hxm : IsMinOn (fun z => ‖z‖) S x := fun z hz => by
    simpa [hx] using Metric.infDist_le_dist_of_mem (x := (0 : V)) hz
  refine ⟨x, ⟨hxS, hxm⟩, fun x' hx' => ?_⟩
  by_contra hxx
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x' ∈ S :=
    hS hxS hx'.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt := (norm_midpoint_lt_iff (le_antisymm (hxm hx'.1) (hx'.2 hxS))).2 (Ne.symm hxx)
  rw [smul_add] at hlt
  exact absurd (hxm hmid) (not_le.2 hlt)

/-- A minimum-Euclidean-norm solution of the nonnegative linear fiber.

The membership conjunct is part of the predicate: `IsMinOn` by itself does not
assert that its proposed minimizer belongs to the set.
-/
def IsNonnegativeMinNormSolution {κ : Type*} [Fintype κ]
    (a : κ → E) (y : E) (x : κ → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i • a i) = y ∧
    IsMinOn (fun z : κ → ℝ => ‖WithLp.toLp 2 z‖)
      {z | (∀ i, 0 ≤ z i) ∧ (∑ i, z i • a i) = y} x

-- The feasible set of nonnegative solutions to ∑ z_i a_i = y is closed.
private lemma feasible_set_closed {κ : Type*} [Fintype κ]
    (a : κ → E) (y : E) :
    IsClosed {z : κ → ℝ | (∀ i, 0 ≤ z i) ∧ (∑ i, z i • a i) = y} := by
  have h_closed_nonneg : IsClosed {z : κ → ℝ | ∀ i, 0 ≤ z i} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)
  have h_closed_sum : IsClosed {z : κ → ℝ | (∑ i, z i • a i) = y} :=
    (isClosed_singleton).preimage
      (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const)
  exact IsClosed.inter h_closed_nonneg h_closed_sum

/-- Faithful argmin form of Lemma 4.7, in any real normed space `E`.

For each feasible `y`, the closed convex nonnegative fiber has a unique
minimum-norm point.  A minimal-support representation gives a linearly independent active
subfamily and therefore one feasible point bounded by `C ‖y‖`; minimality
transfers this bound to the argmin.  Uniqueness follows by minimizing the
strictly convex Euclidean norm of the coefficients on a convex set.  This is the proof in
Lemma 4.7 of <https://arxiv.org/abs/2509.18766>, cross-checked against the
conic Carathéodory argument in Bertsekas' MIT convex-analysis slides
<https://web.mit.edu/dimitrib/OldFiles/www/Convex_Slides.pdf>.
-/
theorem nonnegative_minNorm_solution_norm_bound
    {κ : Type*} [Fintype κ] (a : κ → E) :
    ∃ C : ℝ, 0 < C ∧
      ∀ y : E, InCone a y →
        ∃ x : κ → ℝ,
          IsNonnegativeMinNormSolution a y x ∧
          (∀ x', IsNonnegativeMinNormSolution a y x' → x' = x) ∧
          ‖WithLp.toLp 2 x‖ ≤ C * ‖y‖ := by
  obtain ⟨C, hC0, hC⟩ := nonnegative_solution_norm_bound a
  refine ⟨C + 1, by linarith, fun y hy => ?_⟩
  obtain ⟨x₀, hx₀, hsum₀, hle₀⟩ := hC y hy
  -- the feasible set, in Euclidean coordinates
  obtain ⟨x, ⟨hxS, hxm⟩, hxu⟩ := ((feasible_set_convex a y).linear_preimage
      (WithLp.linearEquiv 2 ℝ (κ → ℝ)).toLinearMap).existsUnique_isMinOn_norm
    ((feasible_set_closed a y).preimage (PiLp.continuous_ofLp 2 fun _ : κ => ℝ))
    ⟨WithLp.toLp 2 x₀, hx₀, hsum₀⟩
  refine ⟨x.ofLp, ⟨hxS.1, hxS.2, fun z hz => hxm (a := WithLp.toLp 2 z) hz⟩, fun x' hx' => ?_, ?_⟩
  · exact congrArg WithLp.ofLp (hxu (WithLp.toLp 2 x') ⟨⟨hx'.1, hx'.2.1⟩, fun z hz => hx'.2.2 hz⟩)
  · exact (hxm (a := WithLp.toLp 2 x₀) ⟨hx₀, hsum₀⟩).trans (hle₀.trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)))

end Normed

end Lasso
