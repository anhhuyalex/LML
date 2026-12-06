/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension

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
If `y` is in the cone of a linearly dependent family, it is in the cone of a strict subfamily.
Informal proof: Suppose `y = ∑_{i ∈ s} t_i a_i` with `t_i ≥ 0` and there exists
a nontrivial relation
`∑_{i ∈ s} c_i a_i = 0`. Without loss of generality, some `c_i > 0`.
Let `θ = \min_{c_i > 0} t_i / c_i`. Then `t_i' = t_i - θ c_i ≥ 0` for all `i`, and for the index
`k` where the minimum is achieved, `t_k' = 0`. Then `y = ∑_{i ∈ s \ {k}} t_i' a_i`, meaning
`y` is in the cone of a strict subfamily.
Source: docs/Lasso.md Section 4.3, Theorem 4.6.
-/
lemma mem_cone_erase {κ : Type*} [DecidableEq κ] (a : κ → E)
    (s : Finset κ) (h_dep : ¬LinearIndependent ℝ (fun i : {i // i ∈ s} => a i))
    (y : E) (hy : InCone (fun i : {i // i ∈ s} => a i) y) :
    ∃ k : s, InCone (fun i : {i // i ∈ s.erase k} => a i) y := by
  have h_dep2 := Fintype.not_linearIndependent_iff.mp h_dep
  rcases h_dep2 with ⟨c, hc_sum, ⟨i0, hc_i0_ne_zero⟩⟩
  have h_exists_pos : ∃ c' : {i // i ∈ s} → ℝ, (∑ i, c' i • a i) = 0 ∧ ∃ i0, c' i0 > 0 := by
    rcases lt_trichotomy (c i0) 0 with h | h | h
    · use fun i => - c i
      constructor
      · have : (∑ i, (-c i) • a i) = ∑ i, -(c i • a i) := by
          apply Finset.sum_congr rfl
          intro x _
          exact neg_smul (c x) (a ↑x)
        rw [this, Finset.sum_neg_distrib, hc_sum, neg_zero]
      · use i0
        linarith
    · contradiction
    · use c
      exact ⟨hc_sum, ⟨i0, h⟩⟩
  rcases h_exists_pos with ⟨c', hc'_sum, ⟨i0, hc'_i0_pos⟩⟩
  rcases hy with ⟨t, ht_nonneg, ht_sum⟩
  let S_pos := Finset.univ.filter (fun i : {i // i ∈ s} => c' i > 0)
  have hS_pos_nonempty : S_pos.Nonempty := ⟨i0, by simp [S_pos, hc'_i0_pos]⟩
  let θ_fn := fun i : {i // i ∈ s} => t i / c' i
  obtain ⟨k, hk_in, hk_min⟩ := Finset.exists_min_image S_pos θ_fn hS_pos_nonempty
  use k
  let t' := fun i : {i // i ∈ s} => t i - θ_fn k * c' i
  have ht'_nonneg : ∀ i, 0 ≤ t' i := by
    intro i
    dsimp [t']
    rcases lt_trichotomy (c' i) 0 with hc'_lt | hc'_eq | hc'_gt
    · have : θ_fn k ≥ 0 := by
        dsimp [θ_fn]
        apply div_nonneg (ht_nonneg k)
        rw [Finset.mem_filter] at hk_in
        exact le_of_lt hk_in.2
      have : θ_fn k * c' i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos this (le_of_lt hc'_lt)
      have ht_i_nonneg := ht_nonneg i
      linarith
    · rw [hc'_eq, mul_zero, sub_zero]
      exact ht_nonneg i
    · have hi_in : i ∈ S_pos := by
        simp [S_pos, hc'_gt]
      have h4 : θ_fn k ≤ t i / c' i := hk_min i hi_in
      have h5 : θ_fn k * c' i ≤ t i := (le_div_iff₀ hc'_gt).mp h4
      exact sub_nonneg.mpr h5
  have ht'_k_zero : t' k = 0 := by
    dsimp [t', θ_fn]
    have hk_gt : c' k > 0 := by
      rw [Finset.mem_filter] at hk_in
      exact hk_in.2
    have h_div : (t k / c' k) * c' k = t k := div_mul_cancel₀ (t k) (ne_of_gt hk_gt)
    exact sub_eq_zero.mpr h_div.symm
  let t'' := fun i : {i // i ∈ s.erase (k : κ)} => t' ⟨i.val, Finset.mem_of_mem_erase i.property⟩
  use t''
  constructor
  · intro i
    exact ht'_nonneg _
  · have h_sum_t' : (∑ i : {i // i ∈ s}, t' i • a i.val) = y := by
      have : ∀ i, t' i • a i.val = t i • a i.val - (θ_fn k) • (c' i • a i.val) := by
        intro i
        dsimp [t']
        rw [sub_smul, mul_smul]
      have h1 : (∑ i : {i // i ∈ s}, t' i • a i.val) =
          ∑ i : {i // i ∈ s}, (t i • a i.val - (θ_fn k) • (c' i • a i.val)) := by
        apply Finset.sum_congr rfl
        intro x _
        exact this x
      rw [h1, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [hc'_sum, smul_zero, sub_zero]
      exact ht_sum
    have h_split : (∑ i : {i // i ∈ s}, t' i • a i.val) =
        t' k • a k.val + ∑ i ∈ Finset.univ.erase k, t' i • a i.val := by
      have := Finset.sum_erase_add (Finset.univ : Finset {i // i ∈ s})
        (fun i => t' i • a i.val) (Finset.mem_univ k)
      rw [←this]
      exact add_comm _ _
    have h_split2 : (∑ i : {i // i ∈ s}, t' i • a i.val) =
        ∑ i ∈ Finset.univ.erase k, t' i • a i.val := by
      rw [h_split, ht'_k_zero, zero_smul, zero_add]
    let e : {i // i ∈ s.erase (k : κ)} ≃ ((Finset.univ : Finset {i // i ∈ s}).erase k) := {
      toFun := fun i => ⟨⟨i.val, Finset.mem_of_mem_erase i.property⟩, by
        rw [Finset.mem_erase]
        have h1 := Finset.mem_erase.mp i.property
        refine ⟨?_, Finset.mem_univ _⟩
        intro h_eq
        apply h1.1
        exact Subtype.ext_iff.mp h_eq ⟩
      invFun := fun i => ⟨i.val.val, by
        rw [Finset.mem_erase]
        have h1 := Finset.mem_erase.mp i.property
        have hk_ne : i.val.val ≠ k.val := fun h_eq => h1.1 (Subtype.ext h_eq)
        exact ⟨hk_ne, i.val.property⟩ ⟩
      left_inv := fun i => by rfl
      right_inv := fun i => by rfl
    }
    have h_eq_sum : (∑ i : {i // i ∈ s.erase (k : κ)}, t'' i • a i.val) =
        ∑ i ∈ Finset.univ.erase k, t' i • a i.val := by
      have : (∑ i ∈ Finset.univ.erase k, t' i • a i.val) =
          ∑ i : ((Finset.univ : Finset {i // i ∈ s}).erase k), t' i.val • a i.val.val := by
        exact (Finset.sum_attach ((Finset.univ : Finset {i // i ∈ s}).erase k)
          (fun i => t' i • a i.val)).symm
      rw [this]
      exact Equiv.sum_comp e (fun i => t' i.val • a i.val.val)
    rw [h_eq_sum, ← h_split2]
    exact h_sum_t'

/--
Conic Caratheodory theorem API helper.
Given a point `y` in the cone of `a`, there exists a subset `s` of minimal cardinality such that
`y` is in the cone of `a` restricted to `s`.
Informal proof: The set of subsets `s` such that `y` is in the cone of `a|_s` is finite
and non-empty. Thus it has an element of minimal cardinality.
Source: Standard consequence of finite sets having a minimum size element.
See docs/Lasso.md Section 4.3.
-/
lemma minCardFinsetOfMemCone {κ : Type*} [Fintype κ] (a : κ → E)
    (y : E) (hy : InCone a y) :
    ∃ s : Finset κ, InCone (fun i : {i // i ∈ s} => a i) y ∧
      ∀ s' : Finset κ, InCone (fun i : {i // i ∈ s'} => a i) y → s.card ≤ s'.card := by
  let P := fun s : Finset κ => InCone (fun i : {i // i ∈ s} => a i) y
  have : DecidablePred P := fun s => Classical.propDecidable (P s)
  let S := Finset.filter P Finset.univ
  have hS_nonempty : S.Nonempty := by
    use Finset.univ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with ⟨coeff, hcoeff_nonneg, hcoeff_sum⟩
    use fun i => coeff i.val
    constructor
    · intro i
      exact hcoeff_nonneg i.val
    · let e : {i // i ∈ (Finset.univ : Finset κ)} ≃ κ :=
        Equiv.subtypeUnivEquiv fun i => Finset.mem_univ i
      have h_eq : (∑ i : {i // i ∈ (Finset.univ : Finset κ)}, coeff i.val • a i.val) =
          ∑ i : κ, coeff (e.symm i).val • a (e.symm i).val := by
        exact (Equiv.sum_comp e.symm (fun i => coeff i • a i)).symm
      have h_eq2 : (∑ i : κ, coeff (e.symm i).val • a (e.symm i).val) =
          ∑ i : κ, coeff i • a i := by congr
      rw [h_eq, h_eq2]
      exact hcoeff_sum
  obtain ⟨s, hs_in, hs_min⟩ := Finset.exists_min_image S Finset.card hS_nonempty
  use s
  rw [Finset.mem_filter] at hs_in
  refine ⟨hs_in.2, ?_⟩
  intro s' hs'_in
  have hs'_in_S : s' ∈ S := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ s', hs'_in⟩
  exact hs_min s' hs'_in_S

/--
The support of minimal cardinality for a point in a cone must be linearly independent.
Informal proof: If it were linearly dependent, by `mem_cone_erase`, we could find a
strictly smaller support `s \ {k}` whose cone still contains `y`. This contradicts the
minimality of the support's cardinality.
Source: docs/Lasso.md Section 4.3.
-/
lemma linearIndependent_of_minCardFinsetOfMemCone {κ : Type*}
    (a : κ → E) (y : E) {s : Finset κ}
    (h_in : InCone (fun i : {i // i ∈ s} => a i) y)
    (h_min : ∀ s' : Finset κ, InCone (fun i : {i // i ∈ s'} => a i) y → s.card ≤ s'.card) :
    LinearIndependent ℝ (fun i : {i // i ∈ s} => a i) := by
  have : DecidableEq κ := Classical.decEq κ
  by_contra h_dep
  have h_exists := mem_cone_erase a s h_dep y h_in
  rcases h_exists with ⟨k, hk_in⟩
  have h_le := h_min (s.erase k.val) hk_in
  have h_lt : (s.erase k.val).card < s.card := by
    apply Finset.card_erase_lt_of_mem
    exact k.property
  linarith

/--
Theorem 4.6 from `docs/Lasso.md` (conic Caratheodory theorem), in any finite-dimensional real
vector space `E`: the subfamily has at most `finrank ℝ E` members (for `E = EuclideanSpace ℝ ι`
this is `Fintype.card ι`, by `finrank_euclideanSpace`).

Informal proof reference: `docs/Lasso.md`, Section 4.3, Theorem 4.6.
Choose a representation of `y` using a support of minimal cardinality. If the
chosen family is linearly dependent, move along a nontrivial dependence until
one coefficient reaches zero while all coefficients remain nonnegative. This
removes one generator, contradicting minimality. Hence the support is linearly
independent and has cardinality at most the ambient dimension.
-/
theorem conic_caratheodory [Module.Finite ℝ E]
    {κ : Type*} [Fintype κ] (a : κ → E)
    (y : E) (hy : InCone a y) :
    ∃ s : Finset κ,
      s.card ≤ Module.finrank ℝ E ∧
      LinearIndependent ℝ (fun i : {i // i ∈ s} => a i) ∧
      InCone (fun i : {i // i ∈ s} => a i) y := by
  obtain ⟨s, hs_in, hs_min⟩ := minCardFinsetOfMemCone a y hy
  have h_ind := linearIndependent_of_minCardFinsetOfMemCone a y hs_in hs_min
  refine ⟨s, ?_, h_ind, hs_in⟩
  rw [← Fintype.card_coe s]
  exact h_ind.fintype_card_le_finrank

/-- A sum over `s` equals the sum over all of `κ` of the coefficients extended by zero. -/
lemma sum_extend_by_zero {κ : Type*} [Fintype κ] [DecidableEq κ] (s : Finset κ)
    (x_s : {i // i ∈ s} → ℝ) (a : κ → E) :
    (∑ i, (if h : i ∈ s then x_s ⟨i, h⟩ else 0) • a i) = ∑ i : {i // i ∈ s}, x_s i • a i.val := by
  have h_split : (∑ i, (if h : i ∈ s then x_s ⟨i, h⟩ else 0) • a i) =
      (∑ i ∈ s, (if h : i ∈ s then x_s ⟨i, h⟩ else 0) • a i) +
      (∑ i ∈ sᶜ, (if h : i ∈ s then x_s ⟨i, h⟩ else 0) • a i) :=
    (Finset.sum_add_sum_compl s _).symm
  rw [h_split]
  have h_s : (∑ i ∈ s, (if h : i ∈ s then x_s ⟨i, h⟩ else 0) • a i) =
      ∑ i : {x // x ∈ s}, x_s i • a i.val := by
    have h_eq : (∑ i ∈ s, (if h : i ∈ s then x_s ⟨i, h⟩ else 0) • a i) =
        ∑ i : {x // x ∈ s}, (if h : i.val ∈ s then x_s ⟨i.val, h⟩ else 0) • a i.val :=
          (Finset.sum_attach s _).symm
    rw [h_eq]
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.val ∈ s := i.property
    rw [dite_eq_left hi]
  have h_sc : (∑ i ∈ sᶜ, (if h : i ∈ s then x_s ⟨i, h⟩ else 0) • a i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_compl] at hi
    rw [dite_eq_right hi]
    exact zero_smul ℝ (a i)
  rw [h_s, h_sc, add_zero]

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

/-- Extending a coefficient vector on `s` by zero does not change its Euclidean norm. -/
lemma euclideanOf_norm_extend_by_zero {κ : Type*} [Fintype κ] [DecidableEq κ] (s : Finset κ)
    (x_s : {i // i ∈ s} → ℝ) :
    ‖WithLp.toLp 2 (fun i => if h : i ∈ s then x_s ⟨i, h⟩ else 0)‖ = ‖WithLp.toLp 2 x_s‖ := by
  have h1 : ‖WithLp.toLp 2 (fun i => if h : i ∈ s then x_s ⟨i, h⟩ else 0)‖^2 =
      ∑ i, (if h : i ∈ s then x_s ⟨i, h⟩ else 0)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have h2 : (∑ i, (if h : i ∈ s then x_s ⟨i, h⟩ else 0)^2) =
      ∑ i : {x // x ∈ s}, (x_s i)^2 := by
    have h_split : (∑ i, (if h : i ∈ s then x_s ⟨i, h⟩ else 0)^2) =
        (∑ i ∈ s, (if h : i ∈ s then x_s ⟨i, h⟩ else 0)^2) +
        (∑ i ∈ sᶜ, (if h : i ∈ s then x_s ⟨i, h⟩ else 0)^2) :=
      (Finset.sum_add_sum_compl s _).symm
    rw [h_split]
    have h_s : (∑ i ∈ s, (if h : i ∈ s then x_s ⟨i, h⟩ else 0)^2) =
        ∑ i : {x // x ∈ s}, (x_s i)^2 := by
      have h_eq : (∑ i ∈ s, (if h : i ∈ s then x_s ⟨i, h⟩ else 0)^2) =
          ∑ i : {x // x ∈ s}, (if h : i.val ∈ s then x_s ⟨i.val, h⟩ else 0)^2 :=
            (Finset.sum_attach s _).symm
      rw [h_eq]
      apply Finset.sum_congr rfl
      intro i _
      have hi : i.val ∈ s := i.property
      rw [dite_eq_left hi]
    have h_sc : (∑ i ∈ sᶜ, (if h : i ∈ s then x_s ⟨i, h⟩ else 0)^2) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_compl] at hi
      rw [dite_eq_right hi]
      ring
    rw [h_s, h_sc, add_zero]
  have h3 : ‖WithLp.toLp 2 x_s‖^2 = ∑ i : {x // x ∈ s}, (x_s i)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have h_sq_eq : ‖WithLp.toLp 2 (fun i => if h : i ∈ s then x_s ⟨i, h⟩ else 0)‖^2 =
      ‖WithLp.toLp 2 x_s‖^2 := by
    rw [h1, h2, ←h3]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h_sq_eq


section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/--
For any linearly independent subfamily, there is a constant $C$ bounding the Euclidean norm of the
coefficients by the norm of the combination.
Informal proof: A linearly independent family of vectors defines an injective linear map from a
finite-dimensional space, so it is antilipschitz. Its antilipschitz constant serves as $C$.
Source: docs/Lasso.md Section 4.3.
-/
lemma linearIndependent_coefficient_bound {κ : Type*} (a : κ → E)
    (s : Finset κ) (h_ind : LinearIndependent ℝ (fun i : {i // i ∈ s} => a i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : {i // i ∈ s} → ℝ,
      ‖WithLp.toLp 2 x‖ ≤ C * ‖∑ i : {i // i ∈ s}, x i • a i‖ := by
  let f : EuclideanSpace ℝ {i // i ∈ s} →ₗ[ℝ] E :=
    { toFun := fun x => ∑ i : {i // i ∈ s}, x i • a i
      map_add' := by
        intro x y
        simp [Finset.sum_add_distrib, add_smul, PiLp.add_apply]
      map_smul' := by
        intro c x
        simp [Finset.smul_sum, smul_smul, PiLp.smul_apply] }
  have h_ker : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro x y h
    ext i; exact ((Fintype.linearIndependent_iffₛ.mp h_ind) x y (by simpa [f] using h)) i
  have ⟨K, K_pos, hK⟩ := LinearMap.exists_antilipschitzWith f h_ker
  use K
  refine ⟨NNReal.coe_nonneg K, fun x => ?_⟩
  simpa [f] using ZeroHomClass.bound_of_antilipschitz f hK (WithLp.toLp 2 x)

/--
The maximum of the constants from `linearIndependent_coefficient_bound` over all linearly
independent subfamilies.
Informal proof: Since `Finset κ` is finite, we can take the maximum over the finite set of
linearly independent subfamilies.
Source: docs/Lasso.md Section 4.3.
-/
lemma max_linearIndependent_coefficient_bound {κ : Type*} [Finite κ] (a : κ → E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Finset κ, LinearIndependent ℝ (fun i : {i // i ∈ s} => a i) →
      ∀ x : {i // i ∈ s} → ℝ, (∀ i, 0 ≤ x i) →
        ‖WithLp.toLp 2 x‖ ≤ C * ‖∑ i : {i // i ∈ s}, x i • a i‖ := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  -- Collect a constant for each subset s (or 0 if not linearly independent)
  let C_for_s (s : Finset κ) : ℝ :=
    if h : LinearIndependent ℝ (fun i : {i // i ∈ s} => a i) then
      Classical.choose (linearIndependent_coefficient_bound a s h)
    else 0
  have hC_bound (s : Finset κ) (h_ind : LinearIndependent ℝ (fun i : {i // i ∈ s} => a i))
      (x : {i // i ∈ s} → ℝ) :
      ‖WithLp.toLp 2 x‖ ≤ C_for_s s * ‖∑ i : {i // i ∈ s}, x i • a i‖ := by
    dsimp [C_for_s]
    rw [dite_eq_left h_ind]
    exact (Classical.choose_spec (linearIndependent_coefficient_bound a s h_ind)).2 x
  -- Take the maximum of all C_for_s over all subsets (or 0 if empty, but univ is nonempty)
  let C := (Finset.univ : Finset (Finset κ)).fold max 0 C_for_s
  have hC_nonneg' : 0 ≤ C := by
    rw [Finset.le_fold_max]
    left; rfl
  have hC_s_le (s : Finset κ) : C_for_s s ≤ C := by
    rw [Finset.le_fold_max]
    right
    refine ⟨s, Finset.mem_univ _, ?_⟩
    rfl
  refine ⟨C, hC_nonneg', fun s h_ind x _ => ?_⟩
  exact (hC_bound s h_ind x).trans (mul_le_mul_of_nonneg_right (hC_s_le s) (norm_nonneg _))

/--
Lemma 4.7 from `docs/Lasso.md`: a feasible nonnegative linear system has a
nonnegative solution with norm controlled by the right-hand side. This holds in any real normed
space `E`; no finite dimension of `E` is needed (only the coefficient space `κ → ℝ` is finite).

Informal proof reference: `docs/Lasso.md`, Section 4.3, Lemma 4.7.
Express `y` using a support of minimal cardinality, which is linearly independent
(`linearIndependent_of_minCardFinsetOfMemCone`). On that subfamily the coefficient
vector is controlled by an antilipschitz constant. Taking the
maximum over finitely many subfamilies gives the constant.
-/
theorem nonnegative_solution_norm_bound
    {κ : Type*} [Fintype κ] (a : κ → E) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : E, InCone a y →
        ∃ x : κ → ℝ,
          (∀ i, 0 ≤ x i) ∧ (∑ i, x i • a i) = y ∧
            ‖WithLp.toLp 2 x‖ ≤ C * ‖y‖ := by
  classical
  obtain ⟨C, hC0, hC_bound⟩ := max_linearIndependent_coefficient_bound a
  refine ⟨C, hC0, fun y hy => ?_⟩
  obtain ⟨s, h_incone, hs_min⟩ := minCardFinsetOfMemCone a y hy
  have h_linindep := linearIndependent_of_minCardFinsetOfMemCone a y h_incone hs_min
  rcases h_incone with ⟨x_s, hx_s_nonneg, hx_s_sum⟩
  let x : κ → ℝ := fun i => if h : i ∈ s then x_s ⟨i, h⟩ else 0
  have h_nonneg : ∀ i, 0 ≤ x i := by
    intro i
    dsimp [x]
    split_ifs
    · exact hx_s_nonneg _
    · rfl
  have h_sum : (∑ i, x i • a i) = y := by
    rw [sum_extend_by_zero s x_s a]
    exact hx_s_sum
  have h_norm : ‖WithLp.toLp 2 x‖ ≤ C * ‖y‖ := by
    rw [euclideanOf_norm_extend_by_zero s x_s]
    have h_bound := hC_bound s h_linindep x_s hx_s_nonneg
    rwa [hx_s_sum] at h_bound
  exact ⟨x, h_nonneg, h_sum, h_norm⟩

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
  rcases nonnegative_solution_norm_bound a with ⟨C₀, _, hC₀⟩
  set C := max C₀ 1 with hC_def
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro y hy
  set S : Set (κ → ℝ) := {z | (∀ i, 0 ≤ z i) ∧ (∑ i, z i • a i) = y} with hS_def
  have hS_nonempty : S.Nonempty := by
    rcases hy with ⟨coeff, hcoeff_nonneg, hcoeff_sum⟩
    exact ⟨coeff, by rw [hS_def]; exact ⟨hcoeff_nonneg, hcoeff_sum⟩⟩
  have hS_closed : IsClosed S := hS_def ▸ feasible_set_closed a y
  have hS_convex : Convex ℝ S := hS_def ▸ feasible_set_convex a y
  set f : (κ → ℝ) → ℝ := fun z => ‖WithLp.toLp 2 z‖
  have hf_cont : Continuous f :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : κ => ℝ)).norm
  -- Existence of a minimizer: use compactness of the sublevel set
  have h_exists : ∃ x ∈ S, IsMinOn f S x := by
    obtain ⟨x₀, hx₀S⟩ := hS_nonempty
    set M : ℝ := f x₀
    let K : Set (κ → ℝ) := {z | z ∈ S ∧ f z ≤ M}
    have hK_closed : IsClosed K :=
      IsClosed.inter hS_closed ((isClosed_Iic (a := M)).preimage hf_cont)
    have hK_compact : IsCompact K := by
      let φ := EuclideanSpace.equiv κ ℝ
      have h_image_compact : IsCompact (φ '' Metric.closedBall (0 : EuclideanSpace ℝ κ) M) :=
        (isCompact_closedBall (0 : EuclideanSpace ℝ κ) M).image φ.continuous
      have hK_sub : K ⊆ φ '' Metric.closedBall (0 : EuclideanSpace ℝ κ) M := by
        rintro z ⟨_, hzf⟩
        refine ⟨WithLp.toLp 2 z, ?_, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
        exact hzf
      exact h_image_compact.of_isClosed_subset hK_closed hK_sub
    have hK_nonempty : K.Nonempty := ⟨x₀, hx₀S, le_refl _⟩
    obtain ⟨x, hxK, hx_min⟩ := hK_compact.exists_isMinOn hK_nonempty hf_cont.continuousOn
    refine ⟨x, hxK.1, ?_⟩
    intro z hzS
    by_cases hzM : f z ≤ f x₀
    · apply hx_min ⟨hzS, hzM⟩
    · exact le_trans hxK.2 (le_of_lt (not_le.mp hzM))
  rcases h_exists with ⟨x, hxS, hx_min⟩
  -- Uniqueness of the minimizer
  have h_unique : ∀ x', IsNonnegativeMinNormSolution a y x' → x' = x := by
    intro x' hx'_sol
    rcases hx'_sol with ⟨hx'_nonneg, hx'_sum, hx'_min⟩
    by_contra h_ne
    have hx'S_set : x' ∈ S := by
      rw [hS_def]
      exact ⟨hx'_nonneg, hx'_sum⟩
    set mid := (1/2 : ℝ) • x + (1/2 : ℝ) • x'
    have h_mid_mem : mid ∈ S :=
      hS_convex hxS hx'S_set (by norm_num) (by norm_num) (by norm_num)
    have h_norm_mid : f mid < f x := by
      dsimp [f, mid]
      have h_norm_eq : ‖WithLp.toLp 2 x‖ = ‖WithLp.toLp 2 x'‖ :=
        le_antisymm (by simpa [f] using hx_min hx'S_set) (by simpa [f] using hx'_min hxS)
      have h_uv_ne : WithLp.toLp 2 x ≠ WithLp.toLp 2 x' :=
        fun h => h_ne ((WithLp.toLp_injective 2 h).symm)
      rw [← smul_add]
      exact (norm_midpoint_lt_iff h_norm_eq).mpr h_uv_ne
    have h_min_mid : f x ≤ f mid := hx_min h_mid_mem
    linarith
  have h_norm_bound : ‖WithLp.toLp 2 x‖ ≤ C * ‖y‖ := by
    rcases hC₀ y hy with ⟨x₀, hx₀_nonneg, hx₀_sum, hx₀_norm⟩
    have hfx_le : ‖WithLp.toLp 2 x‖ ≤ ‖WithLp.toLp 2 x₀‖ :=
      by simpa [f] using hx_min (by rw [hS_def]; exact ⟨hx₀_nonneg, hx₀_sum⟩)
    have hC_le : C₀ ≤ C := hC_def ▸ le_max_left _ _
    have hy_nonneg : 0 ≤ ‖y‖ := norm_nonneg y
    nlinarith [hfx_le, hx₀_norm, mul_le_mul_of_nonneg_right hC_le hy_nonneg]
  rcases hxS with ⟨hx_nonneg, hx_sum⟩
  exact ⟨x, ⟨hx_nonneg, hx_sum, hx_min⟩, h_unique, h_norm_bound⟩

end Normed

end Lasso
