/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Finite nets of the unit ball and operator norms

The unit ball of a `d`-dimensional real normed space has a `1 / 2`-net of cardinality at most
`5 ^ d`, and the norm of a linear map into an inner product space is at most four times the largest
value of `|⟪b, T a⟫|` over two such nets (Talagrand, *Spin Glasses*, Vol. I, Appendix A.8).

## Main declarations

* `card_le_of_pairwise_two_mul_le_norm_sub`: packing bound `(1 + ρ / ε) ^ d`;
* `exists_finset_closedBall_net`: a `2 ε`-net of `closedBall 0 ρ` of that size;
* `exists_finset_unitBall_net`: the `1 / 2`-net of the unit ball (`5 ^ d` points).
* `ContinuousLinearMap.opNorm_le_four_mul_of_net`: the operator norm bound.
* `ContinuousLinearMap.opNorm_le_eight_mul_of_symmetric_of_net`: for a symmetric operator, the
  bound needs only the quadratic form at the midpoints `(a ± b) / 2` of net pairs;
* `ContinuousLinearMap.exists_finset_opNorm_le_four_mul_abs_inner` and
  `ContinuousLinearMap.exists_finset_opNorm_le_eight_mul_abs_inner_of_symmetric`: one finite set of
  test vectors, of size at most `5 ^ (dim V + dim W)` and `2 * 25 ^ dim E`, that bounds the norm
  of every operator. This is the form needed for union bounds over random operators.
-/

@[expose] public section

open Module Finset MeasureTheory
open scoped ENNReal
open scoped RealInnerProductSpace

/-- **Packing bound in a finite-dimensional normed space.** Finitely many points of
`closedBall 0 ρ` with pairwise distances at least `2 ε > 0` number at most `(1 + ρ / ε) ^ d`,
`d = finrank ℝ V`: the open balls of radius `ε` around them are disjoint and lie in
`closedBall 0 (ρ + ε)`; compare Haar measures. -/
theorem card_le_of_pairwise_two_mul_le_norm_sub (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) (A : Finset V)
    (hA : ∀ a ∈ A, ‖a‖ ≤ ρ) (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 * ε ≤ ‖a - b‖) :
    (A.card : ℝ) ≤ (1 + ρ / ε) ^ finrank ℝ V := by
  classical
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let μ : Measure V := Measure.addHaar
  have hpos : 0 < μ (Metric.ball (0 : V) 1) := Metric.measure_ball_pos μ 0 one_pos
  have hfin : μ (Metric.ball (0 : V) 1) < ⊤ := measure_ball_lt_top
  have hdisj : (A : Set V).PairwiseDisjoint fun a => Metric.ball a ε := fun a ha b hb hab =>
    Metric.ball_disjoint_ball (by
      rw [dist_eq_norm]
      exact hsep a ha b hb hab |>.trans_eq' (by ring))
  have hsub : (⋃ a ∈ A, Metric.ball a ε) ⊆ Metric.closedBall (0 : V) (ρ + ε) := fun y hy => by
    obtain ⟨a, ha, hya⟩ := Set.mem_iUnion₂.1 hy
    rw [mem_closedBall_zero_iff]
    have := Metric.mem_ball.1 hya
    rw [dist_eq_norm] at this
    calc ‖y‖ = ‖a + (y - a)‖ := by rw [add_sub_cancel]
      _ ≤ ‖a‖ + ‖y - a‖ := norm_add_le _ _
      _ ≤ ρ + ε := add_le_add (hA a ha) this.le
  have h1 : μ (⋃ a ∈ A, Metric.ball a ε) = ∑ a ∈ A, μ (Metric.ball a ε) :=
    measure_biUnion_finset hdisj fun a _ => Metric.isOpen_ball.measurableSet
  have h2 := measure_mono (μ := μ) hsub
  rw [h1, Measure.addHaar_closedBall μ _ (by positivity)] at h2
  simp only [Measure.addHaar_ball_of_pos μ _ hε, Finset.sum_const, nsmul_eq_mul] at h2
  have hμ0 : 0 < (μ (Metric.ball (0 : V) 1)).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have h4 : (A.card : ℝ) * ε ^ finrank ℝ V ≤ (ρ + ε) ^ finrank ℝ V := by
    have h5 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul] at h5
    rw [ENNReal.toReal_ofReal       (by positivity), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_natCast] at h5
    nlinarith [h5]
  rw [show 1 + ρ / ε = (ρ + ε) / ε by field_simp; ring, div_pow, le_div_iff₀ (by positivity)]
  exact h4

/-- **A `2 ε`-net of the closed ball `closedBall 0 ρ`** of a `d`-dimensional real normed space
with at most `(1 + ρ / ε) ^ d` points: a separated set of maximal cardinality. -/
theorem exists_finset_closedBall_net (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 < ε) :
    ∃ A : Finset V, (∀ a ∈ A, ‖a‖ ≤ ρ) ∧ (A.card : ℝ) ≤ (1 + ρ / ε) ^ finrank ℝ V ∧
      ∀ x : V, ‖x‖ ≤ ρ → ∃ a ∈ A, ‖x - a‖ ≤ 2 * ε := by
  classical
  let sep : Finset V → Prop := fun A =>
    (∀ a ∈ A, ‖a‖ ≤ ρ) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 * ε ≤ ‖a - b‖
  have hcard : ∀ A, sep A → A.card ≤ ⌊(1 + ρ / ε) ^ finrank ℝ V⌋₊ := fun A hA =>
    Nat.le_floor (card_le_of_pairwise_two_mul_le_norm_sub V hρ hε A hA.1 hA.2)
  set S : Finset ℕ := (range (⌊(1 + ρ / ε) ^ finrank ℝ V⌋₊ + 1)).filter fun n =>
    ∃ A, sep A ∧ A.card = n with hS
  have hmem : ∀ A, sep A → A.card ∈ S := fun A hA =>
    mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (hcard A hA)), A, hA, rfl⟩
  have hne : S.Nonempty := ⟨_, hmem ∅ ⟨by simp, by simp⟩⟩
  obtain ⟨-, A, hA, hAc⟩ := mem_filter.1 (S.max'_mem hne)
  refine ⟨A, hA.1, card_le_of_pairwise_two_mul_le_norm_sub V hρ hε A hA.1 hA.2, fun x hx => ?_⟩
  by_contra h
  push Not at h
  replace h : ∀ a ∈ A, 2 * ε < ‖x - a‖ := h
  have hxA : x ∉ A := fun hxA => by
    have := h x hxA
    rw [sub_self, norm_zero] at this
    linarith
  have hins : sep (insert x A) := by
    refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · rcases mem_insert.1 ha with rfl | ha
      exacts [hx, hA.1 a ha]
    · rcases mem_insert.1 ha with h1 | h1 <;> rcases mem_insert.1 hb with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · rw [h1]; exact (h b h2).le
      · rw [h2, norm_sub_rev]; exact (h a h1).le
      · exact hA.2 a h1 b h2 hab
  have hle : (insert x A).card ≤ A.card := (S.le_max' _ (hmem _ hins)).trans_eq hAc.symm
  rw [card_insert_of_notMem hxA] at hle
  exact Nat.not_succ_le_self _ hle

/-- **A `1 / 2`-net of the closed unit ball** of a `d`-dimensional real normed space with at most
`5 ^ d` points: `exists_finset_closedBall_net` at `ρ = 1`, `ε = 1 / 4`. -/
theorem exists_finset_unitBall_net (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ∃ A : Finset V, (∀ a ∈ A, ‖a‖ ≤ 1) ∧ A.card ≤ 5 ^ finrank ℝ V ∧
      ∀ x : V, ‖x‖ ≤ 1 → ∃ a ∈ A, ‖x - a‖ ≤ 1 / 2 := by
  obtain ⟨A, hA1, hAc, hAn⟩ := exists_finset_closedBall_net V (ρ := 1) (ε := 1 / 4) zero_le_one
    (by norm_num)
  refine ⟨A, hA1, ?_, fun x hx => ?_⟩
  · have : (A.card : ℝ) ≤ 5 ^ finrank ℝ V := by
      refine hAc.trans_eq ?_
      norm_num
    exact_mod_cast this
  · obtain ⟨a, ha, hxa⟩ := hAn x hx
    exact ⟨a, ha, by linarith⟩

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
      rw [hu, norm_smul, norm_inv]
      rw [norm_norm, inv_mul_cancel₀ hn.ne']
    obtain ⟨b, hb, hub⟩ := hB u hun
    have hval : ⟪u, T a⟫ = ‖T a‖ := by
      rw [hu, real_inner_smul_left, real_inner_self_eq_norm_sq, sq]
      rw [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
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
