/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Finite nets of the unit ball and operator norms

The unit ball of a `d`-dimensional real normed space has a `1 / 2`-net of cardinality at most
`5 ^ d`, and the norm of a linear map into an inner product space is at most four times the largest
value of `|⟪b, T a⟫|` over two such nets (Talagrand, *Spin Glasses*, Vol. I, Appendix A.8).

## Main declarations

* `exists_finset_unitBall_net`: the `1 / 2`-net of the unit ball (`5 ^ d` points). The packing bound
  and the nets of balls of any radius are Tau Ceti's `card_le_of_le_dist_of_subset_closedBall` and
  `exists_finset_isCover_of_subset_closedBall`.
* `ContinuousLinearMap.opNorm_le_four_mul_of_net`: the operator norm bound.
* `ContinuousLinearMap.opNorm_le_eight_mul_of_symmetric_of_net`: for a symmetric operator, the
  bound needs only the quadratic form at the midpoints `(a ± b) / 2` of net pairs;
* `ContinuousLinearMap.exists_finset_opNorm_le_four_mul_abs_inner` and
  `ContinuousLinearMap.exists_finset_opNorm_le_eight_mul_abs_inner_of_symmetric`: one finite set of
  test vectors, of size at most `5 ^ (dim V + dim W)` and `2 * 25 ^ dim E`, that bounds the norm
  of every operator. This is the form needed for union bounds over random operators.
* `IsCompact.exists_finset_norm_sq_le_inner_sq_add`: on a compact set, the square of the norm is the
  largest of finitely many squares `⟪y, x⟫ ^ 2` with `‖y‖ ≤ 1`, up to a small error.
-/

@[expose] public section

open Module Finset MeasureTheory
open scoped ENNReal
open scoped RealInnerProductSpace

/-- **A `1 / 2`-net of the closed unit ball** of a `d`-dimensional real normed space with at most
`5 ^ d` points, from the packing bound `(1 + 2 r / ε) ^ d` at `r = 1`, `ε = 1 / 2`. -/
theorem exists_finset_unitBall_net (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ A : Finset V, (∀ a ∈ A, ‖a‖ ≤ 1) ∧ A.card ≤ 5 ^ finrank ℝ V ∧
      ∀ x : V, ‖x‖ ≤ 1 → ∃ a ∈ A, ‖x - a‖ ≤ 1 / 2 := by
  obtain ⟨A, hA1, hAn, hAc⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall (E := V) (x := 0)
    (r := 1) (ε := 2⁻¹) (by norm_num) Set.Subset.rfl
  refine ⟨A, fun a ha => by simpa using hA1 ha, ?_, fun x hx => ?_⟩
  · have : (A.card : ℝ) ≤ 5 ^ finrank ℝ V := hAc.trans_eq (by norm_num)
    exact_mod_cast this
  · obtain ⟨a, ha, hxa⟩ := hAn (show x ∈ Metric.closedBall (0 : V) (1 : NNReal) by simpa using hx)
    refine ⟨a, ha, ?_⟩
    have h : edist x a ≤ (2⁻¹ : NNReal) := hxa
    rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, dist_eq_norm] at h
    simpa using h

/-- **Operator norm from two nets:** if every point of each unit ball is within `1 / 2` of the
set `A`, respectively `B`, and `|⟪b, T a⟫| ≤ S` for all `a ∈ A`, `b ∈ B`, then `‖T‖ ≤ 4 S`.
`S ≥ 0` is not assumed: both nets are nonempty, so `S` bounds an absolute value. -/
theorem ContinuousLinearMap.opNorm_le_four_mul_of_net {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] (T : V →L[ℝ] W)
    {A : Set V} {B : Set W} (hA : ∀ x : V, ‖x‖ ≤ 1 → ∃ a ∈ A, ‖x - a‖ ≤ 1 / 2)
    (hB : ∀ y : W, ‖y‖ ≤ 1 → ∃ b ∈ B, ‖y - b‖ ≤ 1 / 2) {S : ℝ}
    (h : ∀ a ∈ A, ∀ b ∈ B, |⟪b, T a⟫| ≤ S) : ‖T‖ ≤ 4 * S := by
  obtain ⟨a₀, ha₀, -⟩ := hA 0 (by simp)
  obtain ⟨b₀, hb₀, -⟩ := hB 0 (by simp)
  have hS : 0 ≤ S := (abs_nonneg _).trans (h a₀ ha₀ b₀ hb₀)
  have h1 : ∀ a ∈ A, ‖T a‖ ≤ 2 * S := fun a ha => by
    rcases eq_or_ne (T a) 0 with h0 | h0
    · rw [h0, norm_zero]; linarith
    have hn : 0 < ‖T a‖ := norm_pos_iff.2 h0
    set u : W := ‖T a‖⁻¹ • T a with hu
    have hun : ‖u‖ ≤ 1 := by
      rw [hu, norm_smul_of_nonneg (inv_pos.2 hn).le, inv_mul_cancel₀ hn.ne']
    obtain ⟨b, hb, hub⟩ := hB u hun
    have hval : ⟪u, T a⟫ = ‖T a‖ := by
      rw [hu, real_inner_smul_left, real_inner_self_eq_norm_mul_norm,
        inv_mul_cancel_left₀ hn.ne']
    have hsplit : ⟪u, T a⟫ = ⟪b, T a⟫ + ⟪u - b, T a⟫ := by
      rw [inner_sub_left]; ring
    have hrest : ⟪u - b, T a⟫ ≤ 1 / 2 * ‖T a‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hub (norm_nonneg _))
    have := (le_abs_self _).trans (h a ha b hb)
    linarith
  have h2 : ‖T‖ ≤ 2 * S + ‖T‖ / 2 := by
    have hC : 0 ≤ 2 * S + ‖T‖ / 2 := by positivity
    refine T.opNorm_le_of_unit_norm hC fun x hx => ?_
    obtain ⟨a, ha, hxa⟩ := hA x hx.le
    calc ‖T x‖ = ‖T a + T (x - a)‖ := by rw [← map_add, add_sub_cancel]
      _ ≤ ‖T a‖ + ‖T (x - a)‖ := norm_add_le _ _
      _ ≤ 2 * S + ‖T‖ * (1 / 2) :=
          add_le_add (h1 a ha) ((T.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hxa (norm_nonneg _)))
      _ = 2 * S + ‖T‖ / 2 := by ring
  linarith

/-- **Operator norm of a symmetric operator from midpoints of net pairs.** If `T` is symmetric,
every point of the unit ball is within `1 / 2` of the set `A`, and the quadratic form
`x ↦ ⟪x, T x⟫` is at most `S` in absolute value at every midpoint `(a + b) / 2` and
`(a - b) / 2` with `a, b ∈ A`, then `‖T‖ ≤ 8 S` (so `S ≥ 0` is not assumed). By polarization
`⟪b, T a⟫ = Q ((a + b) / 2) - Q ((a - b) / 2)`. -/
theorem ContinuousLinearMap.opNorm_le_eight_mul_of_symmetric_of_net {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : E →L[ℝ] E)
    (hT : ∀ x y : E, ⟪x, T y⟫ = ⟪T x, y⟫) {A : Set E}
    (hA : ∀ x : E, ‖x‖ ≤ 1 → ∃ a ∈ A, ‖x - a‖ ≤ 1 / 2) {S : ℝ}
    (h : ∀ a ∈ A, ∀ b ∈ A,
      |⟪(1 / 2 : ℝ) • (a + b), T ((1 / 2 : ℝ) • (a + b))⟫| ≤ S ∧
      |⟪(1 / 2 : ℝ) • (a - b), T ((1 / 2 : ℝ) • (a - b))⟫| ≤ S) : ‖T‖ ≤ 8 * S := by
  have hpol : ∀ a b : E, ⟪b, T a⟫ =
      ⟪(1 / 2 : ℝ) • (a + b), T ((1 / 2 : ℝ) • (a + b))⟫ -
        ⟪(1 / 2 : ℝ) • (a - b), T ((1 / 2 : ℝ) • (a - b))⟫ := fun a b => by
    simp only [map_smul, inner_smul_left, inner_smul_right, map_add, map_sub, inner_add_left,
      inner_add_right, inner_sub_left, inner_sub_right]
    rw [hT b a, real_inner_comm a (T b)]
    simp only [RCLike.conj_to_real]
    ring
  refine (ContinuousLinearMap.opNorm_le_four_mul_of_net T (A := A) (B := A) hA hA
    (S := 2 * S) fun a ha b hb => ?_).trans (by linarith)
  rw [hpol]
  obtain ⟨h1, h2⟩ := h a ha b hb
  calc _ ≤ |⟪(1 / 2 : ℝ) • (a + b), T ((1 / 2 : ℝ) • (a + b))⟫| +
        |⟪(1 / 2 : ℝ) • (a - b), T ((1 / 2 : ℝ) • (a - b))⟫| := abs_sub _ _
    _ ≤ 2 * S := by linarith

/-- **Finitely many bilinear forms control the operator norm.** There are at most
`5 ^ (dim V + dim W)` pairs of points of the unit balls such that every `T : V →L[ℝ] W` has
`‖T‖ ≤ 4 |⟪y, T x⟫|` for one of these pairs `(x, y)`. The pairs do not depend on `T`. -/
theorem ContinuousLinearMap.exists_finset_opNorm_le_four_mul_abs_inner (V W : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :
    ∃ S : Finset (V × W), S.card ≤ 5 ^ (finrank ℝ V + finrank ℝ W) ∧
      (∀ p ∈ S, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1) ∧
      ∀ T : V →L[ℝ] W, ∃ p ∈ S, ‖T‖ ≤ 4 * |⟪p.2, T p.1⟫| := by
  obtain ⟨A, hA1, hAc, hAn⟩ := exists_finset_unitBall_net V
  obtain ⟨B, hB1, hBc, hBn⟩ := exists_finset_unitBall_net W
  obtain ⟨a₀, ha₀, -⟩ := hAn 0 (by simp)
  obtain ⟨b₀, hb₀, -⟩ := hBn 0 (by simp)
  refine ⟨A ×ˢ B, ?_, fun p hp => ⟨hA1 _ (mem_product.1 hp).1, hB1 _ (mem_product.1 hp).2⟩,
    fun T => ?_⟩
  · rw [card_product, pow_add]
    exact Nat.mul_le_mul hAc hBc
  · obtain ⟨p, hp, hpm⟩ := (A ×ˢ B).exists_max_image (fun p => |⟪p.2, T p.1⟫|)
      ⟨(a₀, b₀), mk_mem_product ha₀ hb₀⟩
    exact ⟨p, hp, T.opNorm_le_four_mul_of_net hAn hBn fun a ha b hb =>
      hpm (a, b) (mk_mem_product ha hb)⟩

/-- **Finitely many values of the quadratic form control the norm of a symmetric operator.** There
are at most `2 * 25 ^ dim E` points of the unit ball such that every symmetric `T : E →L[ℝ] E` has
`‖T‖ ≤ 8 |⟪x, T x⟫|` for one of these points `x`. The points do not depend on `T`. -/
theorem ContinuousLinearMap.exists_finset_opNorm_le_eight_mul_abs_inner_of_symmetric (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ S : Finset E, S.card ≤ 2 * 25 ^ finrank ℝ E ∧ (∀ x ∈ S, ‖x‖ ≤ 1) ∧
      ∀ T : E →L[ℝ] E, (∀ x y : E, ⟪x, T y⟫ = ⟪T x, y⟫) → ∃ x ∈ S, ‖T‖ ≤ 8 * |⟪x, T x⟫| := by
  classical
  obtain ⟨A, hA1, hAc, hAn⟩ := exists_finset_unitBall_net E
  obtain ⟨a₀, ha₀, -⟩ := hAn 0 (by simp)
  set S := (A ×ˢ A).image (fun p => (1 / 2 : ℝ) • (p.1 + p.2)) ∪
    (A ×ˢ A).image fun p => (1 / 2 : ℝ) • (p.1 - p.2)
  have hadd {a b : E} (ha : a ∈ A) (hb : b ∈ A) : (1 / 2 : ℝ) • (a + b) ∈ S :=
    mem_union_left _ (mem_image_of_mem _ (mk_mem_product ha hb))
  have hsub {a b : E} (ha : a ∈ A) (hb : b ∈ A) : (1 / 2 : ℝ) • (a - b) ∈ S := by
    have h := mem_image_of_mem (fun p : E × E => (1 / 2 : ℝ) • (p.1 - p.2)) (mk_mem_product ha hb)
    exact mem_union_right _ h
  refine ⟨S, ?_, fun x hx => ?_, fun T hT => ?_⟩
  · have h1 : (A ×ˢ A).card ≤ 25 ^ finrank ℝ E := by
      rw [card_product, show 25 = 5 * 5 from rfl, mul_pow]
      exact Nat.mul_le_mul hAc hAc
    exact (card_union_le _ _).trans (by
      linarith [(card_image_le (s := A ×ˢ A) (f := fun p => (1 / 2 : ℝ) • (p.1 + p.2))).trans h1,
        (card_image_le (s := A ×ˢ A) (f := fun p => (1 / 2 : ℝ) • (p.1 - p.2))).trans h1])
  · have hhalf {y : E} (hy : ‖y‖ ≤ 1 + 1) : ‖(1 / 2 : ℝ) • y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    rcases mem_union.1 hx with h | h <;> obtain ⟨p, hp, rfl⟩ := mem_image.1 h <;>
      obtain ⟨ha, hb⟩ := mem_product.1 hp
    exacts [hhalf (norm_add_le_of_le (hA1 _ ha) (hA1 _ hb)),
      hhalf (norm_sub_le_of_le (hA1 _ ha) (hA1 _ hb))]
  · obtain ⟨x, hx, hxm⟩ := S.exists_max_image (fun x => |⟪x, T x⟫|) ⟨_, hadd ha₀ ha₀⟩
    exact ⟨x, hx, T.opNorm_le_eight_mul_of_symmetric_of_net hT hAn fun a ha b hb =>
      ⟨hxm _ (hadd ha hb), hxm _ (hsub ha hb)⟩⟩

open Matrix in
open scoped Matrix.Norms.L2Operator in
/-- **The norm of a positive semidefinite matrix from a net:** if the quadratic form of `M` is at
most `t` at the midpoints `(a + b) / 2` and `(a - b) / 2` of a `1 / 2`-net of the unit ball, then
`‖M‖ ≤ 8 t`. -/
theorem Matrix.PosSemidef.l2_opNorm_le_eight_mul_of_net {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {A : Set (EuclideanSpace ℝ ι)}
    (hA : ∀ x : EuclideanSpace ℝ ι, ‖x‖ ≤ 1 → ∃ a ∈ A, ‖x - a‖ ≤ 1 / 2) {t : ℝ}
    (h : ∀ a ∈ A, ∀ b ∈ A,
      ((1 / 2 : ℝ) • (a + b)).ofLp ⬝ᵥ (M *ᵥ ((1 / 2 : ℝ) • (a + b)).ofLp) ≤ t ∧
      ((1 / 2 : ℝ) • (a - b)).ofLp ⬝ᵥ (M *ᵥ ((1 / 2 : ℝ) • (a - b)).ofLp) ≤ t) :
    ‖M‖ ≤ 8 * t := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) M with hT
  have hq (w : EuclideanSpace ℝ ι) : ⟪w, T w⟫ = w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hT, Matrix.ofLp_toEuclideanCLM]
  have habs (w : EuclideanSpace ℝ ι) (hw : w.ofLp ⬝ᵥ (M *ᵥ w.ofLp) ≤ t) : |⟪w, T w⟫| ≤ t := by
    have h0 := hM.dotProduct_mulVec_nonneg w.ofLp
    rw [star_trivial] at h0
    rwa [hq, abs_of_nonneg h0]
  have hsymm : IsSelfAdjoint T := by
    have hs : IsSelfAdjoint M := hM.isHermitian
    exact hs.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι))
  exact T.opNorm_le_eight_mul_of_symmetric_of_net
    (fun x y => (hsymm.isSymmetric x y).symm) hA
    fun a ha b hb => ⟨habs _ (h a ha b hb).1, habs _ (h a ha b hb).2⟩


/-- **The square of the norm as a finite maximum of squares of linear forms.** For a compact set `K`
of an inner product space and `δ > 0` there are finitely many vectors `y` of norm at most `1` such
that every `x ∈ K` satisfies `‖x‖ ^ 2 ≤ ⟪y, x⟫ ^ 2 + δ` for one of them. The space may have infinite
dimension. -/
theorem IsCompact.exists_finset_norm_sq_le_inner_sq_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Finset E, (∀ y ∈ T, ‖y‖ ≤ 1) ∧ ∀ x ∈ K, ∃ y ∈ T, ‖x‖ ^ 2 ≤ ⟪y, x⟫ ^ 2 + δ := by
  classical
  have hnhds (x : E) : {z | ‖z‖ ^ 2 < ⟪‖x‖⁻¹ • x, z⟫ ^ 2 + δ} ∈ nhds x := by
    refine (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds ?_
    have : ⟪‖x‖⁻¹ • x, x⟫ = ‖x‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc]
      exact inv_mul_mul_self _
    simpa only [Set.mem_ofPred_eq, this] using lt_add_of_pos_right _ hδ
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover _ fun x _ => hnhds x
  refine ⟨T.image fun x => ‖x‖⁻¹ • x, fun y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  · obtain ⟨z, h0, h1⟩ := Set.mem_iUnion₂.1 (hT hx)
    exact ⟨_, mem_image_of_mem _ h0, le_of_lt h1⟩
