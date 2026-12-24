/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Lasso.Bounds.PathVariation
public import LeanMachineLearning.Optimization.Lasso.PositivePathRegularity
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Reduction of the signed lasso to the positive lasso

Section 5 of `docs/Lasso.md`: a signed vector `x` is split into its positive and negative parts
`(x₊, x₋)`. The lasso for `(M, r)` becomes a positive lasso for the augmented data
`(augmentedMatrix M, augmentedVector r)`, and the `u ∘ v` dynamics becomes the `u ∘ u` dynamics.

## Main results

* `lasso_objective_reduction`, `lasso_split_objective_le`,
  `lasso_minimizer_to_augmented_positive_minimizer`, `lasso_min_eq_augmented_pos_lasso_min`:
  objectives, minimizers and minima (Lemma 5.1).
* `dln_dynamics_reduction`: the dynamics (Section 5.1.2).
* `signedCanonicalSplit_scaled_monotonicity`: monotone or antitone signed coordinates give
  nondecreasing coordinates of the split path.
* `positiveZDownward_signedCanonicalSplit_eq`: the deviation from monotonicity of the split path.
-/

@[expose] public section

namespace Lasso

open Filter Topology MeasureTheory
open scoped ENNReal
variable {ι : Type*} [Fintype ι]

/-- Positive part of a coordinate vector. -/
noncomputable def coordinatePositivePart (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  euclideanOf (fun i => max (x i) 0)

/-- Negative part of a coordinate vector, as a nonnegative vector. -/
noncomputable def coordinateNegativePart (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  euclideanOf (fun i => max (-(x i)) 0)

/-- Canonical signed-to-positive split `x ↦ (x_+, x_-)`. -/
noncomputable def signedCanonicalSplit (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  (WithLp.equiv 2 _).symm
    (Sum.elim (coordinatePositivePart x) (coordinateNegativePart x))

/-- `signedCanonicalSplit` is `2`-Lipschitz (a coarse constant; `√2` is tight): each of the
two block coordinates is `1`-Lipschitz in the ambient coordinate (`abs_max_sub_max_le_abs`), so
`dist (signedCanonicalSplit x) (signedCanonicalSplit y) ^ 2 ≤ 2 * dist x y ^ 2 ≤ (2 * dist x y)^2`
by `EuclideanSpace.dist_sq_eq` on both sides. -/
lemma lipschitzWith_signedCanonicalSplit :
    LipschitzWith 2 (signedCanonicalSplit : EuclideanSpace ℝ ι → EuclideanSpace ℝ (ι ⊕ ι)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hsq : dist (signedCanonicalSplit x) (signedCanonicalSplit y) ^ 2 ≤
      ((2 : NNReal) * dist x y) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    have hsplit : (∑ j : ι ⊕ ι, dist (signedCanonicalSplit x j) (signedCanonicalSplit y j) ^ 2) =
        (∑ i : ι, dist (signedCanonicalSplit x (Sum.inl i))
          (signedCanonicalSplit y (Sum.inl i)) ^ 2) +
          ∑ i : ι, dist (signedCanonicalSplit x (Sum.inr i))
            (signedCanonicalSplit y (Sum.inr i)) ^ 2 :=
      Fintype.sum_sum_type _
    rw [hsplit]
    have hterm_inl : ∀ i : ι,
        dist (signedCanonicalSplit x (Sum.inl i)) (signedCanonicalSplit y (Sum.inl i)) ^ 2 ≤
          dist (x i) (y i) ^ 2 := by
      intro i
      change dist (max (x i) 0) (max (y i) 0) ^ 2 ≤ dist (x i) (y i) ^ 2
      simp only [Real.dist_eq]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_max_sub_max_le_abs (x i) (y i) 0) 2
    have hterm_inr : ∀ i : ι,
        dist (signedCanonicalSplit x (Sum.inr i)) (signedCanonicalSplit y (Sum.inr i)) ^ 2 ≤
          dist (x i) (y i) ^ 2 := by
      intro i
      change dist (max (-(x i)) 0) (max (-(y i)) 0) ^ 2 ≤ dist (x i) (y i) ^ 2
      simp only [Real.dist_eq]
      have h := abs_max_sub_max_le_abs (-(x i)) (-(y i)) 0
      rw [neg_sub_neg, abs_sub_comm (y i) (x i)] at h
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hdxy : (∑ i : ι, dist (x i) (y i) ^ 2) = dist x y ^ 2 :=
      (EuclideanSpace.dist_sq_eq x y).symm
    have hstep :
        (∑ i : ι, dist (signedCanonicalSplit x (Sum.inl i))
            (signedCanonicalSplit y (Sum.inl i)) ^ 2) +
          ∑ i : ι, dist (signedCanonicalSplit x (Sum.inr i))
            (signedCanonicalSplit y (Sum.inr i)) ^ 2
        ≤ (∑ i : ι, dist (x i) (y i) ^ 2) + ∑ i : ι, dist (x i) (y i) ^ 2 :=
      add_le_add (Finset.sum_le_sum fun i _ => hterm_inl i)
        (Finset.sum_le_sum fun i _ => hterm_inr i)
    rw [hdxy] at hstep
    have hK : ((2 : NNReal) * dist x y : ℝ) ^ 2 = 4 * dist x y ^ 2 := by push_cast; ring
    rw [hK]
    nlinarith [sq_nonneg (dist x y)]
  have h2 : (0 : ℝ) ≤ (2 : NNReal) * dist x y := by positivity
  nlinarith [dist_nonneg (x := signedCanonicalSplit x) (y := signedCanonicalSplit y), hsq, h2]

/-- Local absolute continuity is preserved by the canonical positive/negative
split used in Section 5.

Coordinatewise `max` is Lipschitz, hence composition with an absolutely
continuous scalar path is absolutely continuous; finite products preserve the
property. This is the regularity step in Section 5.2.2 of
<https://arxiv.org/abs/2509.18766>, cross-checked with Mathlib's absolute
continuity API
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/MeasureTheory/Function/AbsolutelyContinuous.html>.
-/
theorem signedCanonicalSplit_path_regular
    (x : ℝ → EuclideanSpace ℝ ι)
    (hx : LocallyAbsolutelyContinuousOnPositiveCompacts x) :
    LocallyAbsolutelyContinuousOnPositiveCompacts
      (fun μ => signedCanonicalSplit (x μ)) := by
  refine ⟨fun a b ha hab => ?_⟩
  -- Note: applying this via dot notation (`lipschitzWith_signedCanonicalSplit.comp_...`)
  -- causes a `whnf` timeout during unification; explicit named arguments avoid it.
  exact LipschitzWith.comp_absolutelyContinuousOnInterval
    (f := signedCanonicalSplit) (g := x) lipschitzWith_signedCanonicalSplit
    (hx.absolutelyContinuousOn_Icc a b ha hab)

/-- Difference map `(y_pos, y_neg) ↦ y_pos - y_neg`. -/
noncomputable def splitDifference (y : EuclideanSpace ℝ (ι ⊕ ι)) :
    EuclideanSpace ℝ ι :=
  euclideanOf (fun i => y (Sum.inl i) - y (Sum.inr i))

/-- Coordinatewise complementarity of an arbitrary signed split. -/
def SplitComplementary (y : EuclideanSpace ℝ (ι ⊕ ι)) : Prop :=
  ∀ i : ι, y (Sum.inl i) * y (Sum.inr i) = 0

/--
The quadratic part of the objective is invariant under the signed/augmented-positive
reduction, for *any* split `y = (y_pos, y_neg)` (not just a complementary one): expanding the
block matrix `[M,-M;-M,M]` and vector `[r;-r]` against `y = (a,b)` and `splitDifference y = a-b`
reduces both sides to the same bilinear expression by `augmentedMatrix_matVec`,
`inner_sumElim`, `inner_augmentedVector_sumElim`. This is the general form of the computation
in Lemma 5.1 of <https://arxiv.org/abs/2509.18766>; `lasso_objective_reduction`'s `h_quad` is
the special case `y = signedCanonicalSplit x`.
-/
lemma quadraticLoss_splitDifference_eq
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ (ι ⊕ ι)) :
    quadraticLoss M r (splitDifference y) =
      quadraticLoss (augmentedMatrix M) (augmentedVector r) y := by
  set a : EuclideanSpace ℝ ι := euclideanOf (fun i => y (Sum.inl i)) with ha
  set b : EuclideanSpace ℝ ι := euclideanOf (fun i => y (Sum.inr i)) with hb
  have hy_eq : y = euclideanOf (Sum.elim a b) := by
    ext j
    cases j with
    | inl i => simp [euclideanOf, ha]
    | inr i => simp [euclideanOf, hb]
  have hsplit_eq : splitDifference y = a - b := by
    ext i
    change y (Sum.inl i) - y (Sum.inr i) = _
    simp [euclideanOf, ha, hb]
  rw [hsplit_eq, hy_eq, quadraticLoss, quadraticLoss, augmentedMatrix_matVec, inner_sumElim,
    inner_augmentedVector_sumElim, matVec_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_sub_right, inner_add_right, inner_neg_right]
  ring

/-- The signed-to-positive augmentation preserves the standing problem-data
assumptions.

For `y=(y⁺,y⁻)`, the augmented quadratic form is
`⟨y, M̃y⟩ = ⟨y⁺-y⁻, M(y⁺-y⁻)⟩`, hence is nonnegative. If `r=Mq`, then
`(r,-r)=M̃(q,0)`, and the penalty parameter is unchanged. This is the block
calculation in Section 5.1.1 of <https://arxiv.org/abs/2509.18766>, consistent
with the standard PSD characterization by quadratic forms in
Boyd--Vandenberghe <https://web.stanford.edu/~boyd/cvxbook/>.
-/
theorem augmented_problem_data
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (hdata : ProblemData M r lambda) :
    ProblemData (augmentedMatrix M) (augmentedVector r) lambda := by
  have hM_symm : M.IsSymm := hdata.psd.symm
  refine ⟨⟨augmentedMatrix_isSymm M hM_symm, fun y => ?_⟩, ?_, hdata.lambda_nonneg⟩
  · -- PSD: specializing `quadraticLoss_splitDifference_eq` at `r = 0` isolates the
    -- quadratic-form identity `⟨y, M̃y⟩ = ⟨splitDifference y, M (splitDifference y)⟩`.
    have hquad : inner ℝ y (matVec (augmentedMatrix M) y) =
        inner ℝ (splitDifference y) (matVec M (splitDifference y)) := by
      have h := quadraticLoss_splitDifference_eq M (0 : EuclideanSpace ℝ ι) y
      have haug0 : augmentedVector (0 : EuclideanSpace ℝ ι) = 0 := by
        ext j
        cases j with
        | inl i => simp [augmentedVector]
        | inr i => simp [augmentedVector]
      rw [quadraticLoss, quadraticLoss, haug0, inner_zero_left, inner_zero_left, sub_zero,
        sub_zero] at h
      linarith [h]
    rw [hquad]
    exact hdata.psd.nonneg (splitDifference y)
  · -- `r = Mq` lifts to `augmentedVector r = augmentedMatrix M · (q, 0)`.
    obtain ⟨q, hq⟩ := hdata.r_mem_span
    refine ⟨euclideanOf (Sum.elim q 0), ?_⟩
    rw [augmentedMatrix_matVec]
    have h0 : matVec M (0 : EuclideanSpace ℝ ι) = 0 := by ext i; simp [matVec, euclideanOf]
    simp only [show (WithLp.toLp 2 (0 : ι → ℝ) : EuclideanSpace ℝ ι) = 0 from rfl, h0, sub_zero,
      add_zero, hq]
    rfl

/-- Coordinatewise bound behind Lemma 5.1(1): for a nonnegative pair `(y_pos, y_neg)`,
`|y_pos - y_neg| ≤ y_pos + y_neg`, with equality iff one of the two vanishes. Extracted since
both `lasso_split_objective_le` and `lasso_split_objective_eq_iff_complementary` need it. -/
lemma abs_sub_le_add_of_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |p - q| ≤ p + q :=
  calc |p - q| ≤ |p| + |q| := abs_sub _ _
    _ = p + q := by rw [abs_of_nonneg hp, abs_of_nonneg hq]

/--
Lemma 5.1(1), inequality part: any nonnegative split gives an augmented positive
objective no smaller than the signed lasso objective of its difference.

Informal proof reference: `docs/Lasso.md`, Section 5.1.1, Lemma 5.1(1).
-/
lemma lasso_split_objective_le
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (y : EuclideanSpace ℝ (ι ⊕ ι)) (hy : Nonnegative y)
    (hpenalty : 0 ≤ lambda + 1 / μ) :
    lassoObjective M r lambda μ (splitDifference y) ≤
      positiveLassoObjective (augmentedMatrix M) (augmentedVector r) lambda μ y := by
  -- Proof sketch (Section 5.1.1, Lemma 5.1(1)):
  -- The signed lasso objective evaluates the L1 norm |x|. The augmented positive objective
  -- evaluates the sum of the positive and negative components (y_pos + y_neg).
  -- By the triangle inequality, |y_pos - y_neg| <= y_pos + y_neg for any nonnegative components.
  -- This makes the signed objective always less than or equal to the augmented positive objective.
  dsimp only [positiveLassoObjective]
  rw [lassoObjective, lassoObjective, quadraticLoss_splitDifference_eq]
  gcongr
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  change (∑ i, ‖(splitDifference y) i‖) ≤ ∑ j, ‖y j‖
  have h_sum_rhs :
      (∑ j : ι ⊕ ι, ‖y j‖) = (∑ i : ι, ‖y (Sum.inl i)‖) + ∑ i : ι, ‖y (Sum.inr i)‖ :=
    Fintype.sum_sum_type _
  rw [h_sum_rhs, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change |y (Sum.inl i) - y (Sum.inr i)| ≤ ‖y (Sum.inl i)‖ + ‖y (Sum.inr i)‖
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (hy (Sum.inl i)), abs_of_nonneg (hy (Sum.inr i))]
  exact abs_sub_le_add_of_nonneg (hy (Sum.inl i)) (hy (Sum.inr i))

/--
Lemma 5.1(1), equality criterion: equality holds exactly for complementary
positive and negative parts.

Informal proof reference: `docs/Lasso.md`, Section 5.1.1, Lemma 5.1(1).
-/
lemma lasso_split_objective_eq_iff_complementary
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (y : EuclideanSpace ℝ (ι ⊕ ι)) (hy : Nonnegative y)
    (hpenalty : 0 < lambda + 1 / μ) :
    lassoObjective M r lambda μ (splitDifference y) =
        positiveLassoObjective (augmentedMatrix M) (augmentedVector r) lambda μ y ↔
      SplitComplementary y := by
  -- Proof sketch (Section 5.1.1, Lemma 5.1(1)):
  -- Equality in the triangle inequality |y_pos - y_neg| <= y_pos + y_neg holds if and only if
  -- y_pos and y_neg have disjoint support. Since they are nonnegative, this is equivalent
  -- to the complementarity condition y_pos * y_neg = 0 for all coordinates.
  dsimp only [positiveLassoObjective]
  rw [lassoObjective, lassoObjective, quadraticLoss_splitDifference_eq,
    add_right_inj, mul_right_inj' (ne_of_gt hpenalty)]
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
  change (∑ i, ‖(splitDifference y) i‖) = (∑ j, ‖y j‖) ↔ _
  have h_sum_rhs :
      (∑ j : ι ⊕ ι, ‖y j‖) = (∑ i : ι, ‖y (Sum.inl i)‖) + ∑ i : ι, ‖y (Sum.inr i)‖ :=
    Fintype.sum_sum_type _
  rw [h_sum_rhs, ← Finset.sum_add_distrib]
  have hterm_le : ∀ i ∈ (Finset.univ : Finset ι),
      ‖(splitDifference y) i‖ ≤ ‖y (Sum.inl i)‖ + ‖y (Sum.inr i)‖ := by
    intro i _
    change |y (Sum.inl i) - y (Sum.inr i)| ≤ ‖y (Sum.inl i)‖ + ‖y (Sum.inr i)‖
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (hy (Sum.inl i)), abs_of_nonneg (hy (Sum.inr i))]
    exact abs_sub_le_add_of_nonneg (hy (Sum.inl i)) (hy (Sum.inr i))
  rw [Finset.sum_eq_sum_iff_of_le hterm_le]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    change |y (Sum.inl i) - y (Sum.inr i)| = ‖y (Sum.inl i)‖ + ‖y (Sum.inr i)‖ at hi
    have hai : 0 ≤ y (Sum.inl i) := hy (Sum.inl i)
    have hbi : 0 ≤ y (Sum.inr i) := hy (Sum.inr i)
    simp only [Real.norm_eq_abs, abs_of_nonneg hai, abs_of_nonneg hbi] at hi
    rcases abs_cases (y (Sum.inl i) - y (Sum.inr i)) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq] at hi; nlinarith
    · rw [heq] at hi; nlinarith
  · intro hcomp i _
    have hcompi := hcomp i
    change |y (Sum.inl i) - y (Sum.inr i)| = ‖y (Sum.inl i)‖ + ‖y (Sum.inr i)‖
    have hai : 0 ≤ y (Sum.inl i) := hy (Sum.inl i)
    have hbi : 0 ≤ y (Sum.inr i) := hy (Sum.inr i)
    simp only [Real.norm_eq_abs, abs_of_nonneg hai, abs_of_nonneg hbi]
    rcases mul_eq_zero.mp hcompi with h0 | h0
    · rw [h0, abs_of_nonpos (by linarith)]; ring
    · rw [h0, abs_of_nonneg (by linarith)]; ring

/--
Canonical objective equality for the split `x = x_+ - x_-`.

Informal proof reference: `docs/Lasso.md`, Section 5.1.1.
-/
lemma lasso_objective_reduction
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    Nonnegative (signedCanonicalSplit x) ∧
      lassoObjective M r lambda μ x =
        positiveLassoObjective (augmentedMatrix M) (augmentedVector r) lambda μ
          (signedCanonicalSplit x) := by
  constructor
  · -- Nonnegative (signedCanonicalSplit x)
    intro j
    cases j <;>
      simp [signedCanonicalSplit, coordinatePositivePart, coordinateNegativePart, euclideanOf]
  · -- lassoObjective equality
    have h_split : splitDifference (signedCanonicalSplit x) = x := by
      ext i
      change max (x i) 0 - max (-x i) 0 = x i
      rcases le_total 0 (x i) with hpos | hneg
      · rw [max_eq_left hpos, max_eq_right (by linarith)]
        linarith
      · rw [max_eq_right hneg, max_eq_left (by linarith)]
        linarith
    have h_norm :
        ‖(WithLp.equiv 1 (ι → ℝ)).symm x‖ =
          ‖(WithLp.equiv 1 (ι ⊕ ι → ℝ)).symm (signedCanonicalSplit x)‖ := by
      rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
      change (∑ i, ‖x i‖) = ∑ j, ‖signedCanonicalSplit x j‖
      have h_sum_rhs :
          (∑ j : ι ⊕ ι, ‖signedCanonicalSplit x j‖) =
            (∑ i : ι, ‖signedCanonicalSplit x (Sum.inl i)‖) +
              ∑ i : ι, ‖signedCanonicalSplit x (Sum.inr i)‖ := by
        exact Fintype.sum_sum_type _
      rw [h_sum_rhs, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      change ‖x i‖ = ‖max (x i) 0‖ + ‖max (-x i) 0‖
      simp only [Real.norm_eq_abs]
      rcases le_total 0 (x i) with hpos | hneg
      · have hm1 : max (x i) 0 = x i := max_eq_left hpos
        have hm2 : max (-x i) 0 = 0 := max_eq_right (by linarith)
        rw [hm1, hm2, abs_zero, add_zero]
      · have hm1 : max (x i) 0 = 0 := max_eq_right hneg
        have hm2 : max (-x i) 0 = -x i := max_eq_left (by linarith)
        rw [hm1, hm2, abs_zero, zero_add, abs_neg]
    have h_quad : quadraticLoss M r x =
        quadraticLoss (augmentedMatrix M) (augmentedVector r) (signedCanonicalSplit x) := by
      /-
      Expand the block matrix `[M,-M;-M,M]` and vector `[r;-r]`.
      Both expressions reduce to the quadratic loss at `x₊-x₋=x`.
      This is Lemma 5.1 of <https://arxiv.org/abs/2509.18766>.
      -/
      have h := quadraticLoss_splitDifference_eq M r (signedCanonicalSplit x)
      rwa [h_split] at h
    rw [positiveLassoObjective, lassoObjective, lassoObjective, h_norm, h_quad]

/--
Lemma 5.1(2): a signed lasso minimizer gives an augmented positive-lasso
minimizer via the canonical split.

Informal proof reference: `docs/Lasso.md`, Section 5.1.1, Lemma 5.1(2).
-/
lemma lasso_minimizer_to_augmented_positive_minimizer
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (x : EuclideanSpace ℝ ι)
    (hpenalty : 0 ≤ lambda + 1 / μ)
    (hx : IsLassoMinimizer M r lambda μ x) :
    IsPositiveLassoMinimizer (augmentedMatrix M) (augmentedVector r) lambda μ
      (signedCanonicalSplit x) := by
  -- Proof sketch (Section 5.1.1, Lemma 5.1(2)):
  -- If x minimizes the signed lasso objective, its canonical split minimizes the augmented
  -- positive objective. Any other positive split y can be mapped to a signed vector y_pos - y_neg,
  -- whose signed objective is ≤ the positive objective of y. Since x is the global minimum,
  -- the canonical split of x must achieve the absolute minimum of the augmented problem.
  obtain ⟨hnonneg, hobj_eq⟩ := lasso_objective_reduction M r lambda μ x
  refine ⟨hnonneg, isMinOn_iff.mpr (fun y hy => ?_)⟩
  rw [← hobj_eq]
  calc lassoObjective M r lambda μ x
      ≤ lassoObjective M r lambda μ (splitDifference y) :=
        isMinOn_iff.mp hx (splitDifference y) (Set.mem_univ _)
    _ ≤ positiveLassoObjective (augmentedMatrix M) (augmentedVector r) lambda μ y :=
        lasso_split_objective_le M r lambda μ y hy hpenalty

omit [Fintype ι] in
/-- `μ x₊ = max (μ x) 0` for `μ ≥ 0`, coordinatewise. -/
private lemma mul_signedCanonicalSplit_inl {μ : ℝ} (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ ι) (i : ι) :
    μ * signedCanonicalSplit x (Sum.inl i) = max (μ * x i) 0 := by
  simp [signedCanonicalSplit, coordinatePositivePart, euclideanOf, mul_max_of_nonneg _ _ hμ]

omit [Fintype ι] in
/-- `μ x₋ = max (-(μ x)) 0` for `μ ≥ 0`, coordinatewise. -/
private lemma mul_signedCanonicalSplit_inr {μ : ℝ} (hμ : 0 ≤ μ) (x : EuclideanSpace ℝ ι) (i : ι) :
    μ * signedCanonicalSplit x (Sum.inr i) = max (-(μ * x i)) 0 := by
  simp [signedCanonicalSplit, coordinateNegativePart, euclideanOf, mul_max_of_nonneg _ _ hμ]

/-- The positive part of a function on `(0, ∞)` that vanishes on `(0, c]` and is monotone in
either direction is nondecreasing: an antitone such function is nonpositive. -/
private lemma monotoneOn_max_zero_of_eq_zero {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h0 : ∀ μ, 0 < μ → μ ≤ c → f μ = 0)
    (hf : MonotoneOn f (Set.Ioi 0) ∨ AntitoneOn f (Set.Ioi 0)) :
    MonotoneOn (fun μ => max (f μ) 0) (Set.Ioi 0) := by
  rcases hf with hf | hf
  · exact hf.max monotoneOn_const
  · have hle : ∀ μ ∈ Set.Ioi (0 : ℝ), f μ ≤ 0 := fun μ hμ =>
      (le_total μ c).elim (fun h => (h0 μ hμ h).le) fun h =>
        (hf hc hμ h).trans_eq (h0 c hc le_rfl)
    intro a ha b hb _
    simp only [max_eq_right (hle a ha), max_eq_right (hle b hb), le_refl]

/-- A signed coordinate that is monotone in either direction becomes two
nondecreasing coordinates after the positive/negative split.

Lemma 4.10 makes `z(μ)=μx(μ)` zero near the origin. Thus a nondecreasing
coordinate stays nonnegative, so `zᵢ⁺=zᵢ` and `zᵢ⁻=0`; a nonincreasing
coordinate stays nonpositive, so `zᵢ⁺=0` and `zᵢ⁻=-zᵢ`. In either case both
coordinates of the canonical nonnegative representation are nondecreasing.
This is exactly the reduction in Section 5.2.1 of
<https://arxiv.org/abs/2509.18766>.
-/
theorem signedCanonicalSplit_scaled_monotonicity
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (x : ℝ → EuclideanSpace ℝ ι)
    (hdata : ProblemData M r lambda)
    (hmin : ∀ μ > 0, IsLassoMinimizer M r lambda μ (x μ))
    (hx : ∀ i,
      MonotoneOn (fun μ => μ * x μ i) (Set.Ioi 0) ∨
        AntitoneOn (fun μ => μ * x μ i) (Set.Ioi 0)) :
    ∀ j : ι ⊕ ι,
      MonotoneOn (fun μ => μ * signedCanonicalSplit (x μ) j) (Set.Ioi 0) := by
  -- Lemma 4.10 for the augmented positive system: `μ • signedCanonicalSplit (x μ)` vanishes for
  -- small `μ`, hence so does `μ * x μ i`.
  obtain ⟨c, hc, hzero⟩ :=
    scaled_path_zero_near_zero (augmentedMatrix M) (augmentedVector r) lambda
      (fun μ => signedCanonicalSplit (x μ)) (augmented_problem_data M r lambda hdata)
      fun μ hμ => lasso_minimizer_to_augmented_positive_minimizer M r lambda μ (x μ)
        (add_nonneg hdata.lambda_nonneg (one_div_pos.2 hμ).le) (hmin μ hμ)
  have h0 : ∀ i μ, 0 < μ → μ ≤ c → μ * x μ i = 0 := by
    intro i μ hμ hμc
    have hz : ∀ j, μ * signedCanonicalSplit (x μ) j = 0 := fun j => by
      simpa [scaledPrimalPath] using congrArg (fun y => y.ofLp j) (hzero μ ⟨hμ.le, hμc⟩)
    have h1 := (mul_signedCanonicalSplit_inl hμ.le (x μ) i).symm.trans (hz _)
    have h2 := (mul_signedCanonicalSplit_inr hμ.le (x μ) i).symm.trans (hz _)
    exact le_antisymm (max_eq_right_iff.1 h1) (neg_nonpos.1 (max_eq_right_iff.1 h2))
  rintro (i | i)
  · exact (monotoneOn_max_zero_of_eq_zero hc (h0 i) (hx i)).congr fun μ hμ =>
      (mul_signedCanonicalSplit_inl (Set.mem_Ioi.1 hμ).le (x μ) i).symm
  · exact (monotoneOn_max_zero_of_eq_zero hc (fun μ hμ hμc => neg_eq_zero.2 (h0 i μ hμ hμc))
      ((hx i).symm.imp AntitoneOn.neg MonotoneOn.neg)).congr fun μ hμ =>
        (mul_signedCanonicalSplit_inr (Set.mem_Ioi.1 hμ).le (x μ) i).symm

/--
Lemma 5.1(3): equality of the signed lasso minimum and the augmented positive
lasso minimum.

Informal proof reference: `docs/Lasso.md`, Section 5.1.1, Lemma 5.1(3).

Informal proof: given a selected minimizer `x` of the signed lasso at `μ`,
`lassoMin = lassoObjective x` (`lassoMin_eq_of_isLassoMinimizer`). By Lemma 5.1(2)
(`lasso_minimizer_to_augmented_positive_minimizer`), `signedCanonicalSplit x` minimizes the
augmented positive lasso, so `posLassoMin_aug = positiveLassoObjective_aug (signedCanonicalSplit
x)` (`posLassoMin_eq_of_isPositiveLassoMinimizer`), which equals `lassoObjective x` by Lemma
5.1's objective identity (`lasso_objective_reduction`).
-/
lemma lasso_min_eq_augmented_pos_lasso_min
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda μ : ℝ)
    (hpenalty : 0 ≤ lambda + 1 / μ)
    (x : EuclideanSpace ℝ ι) (hx : IsLassoMinimizer M r lambda μ x) :
    lassoMin M r lambda μ =
      posLassoMin (augmentedMatrix M) (augmentedVector r) lambda μ := by
  -- Proof sketch (Section 5.1.1, Lemma 5.1(3)):
  -- Follows directly from `lasso_minimizer_to_augmented_positive_minimizer` and
  -- `lasso_objective_reduction`. The minimum values of both problems coincide.
  rw [lassoMin_eq_of_isLassoMinimizer M r lambda μ x hx]
  have hy := lasso_minimizer_to_augmented_positive_minimizer M r lambda μ x hpenalty hx
  rw [posLassoMin_eq_of_isPositiveLassoMinimizer (augmentedMatrix M) (augmentedVector r) lambda μ
      (signedCanonicalSplit x) hy]
  exact (lasso_objective_reduction M r lambda μ x).2

/-- Initial positive weights associated to signed initialization vectors. -/
noncomputable def signedToPositiveInitialization
    (β γ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι ⊕ ι) :=
  (WithLp.equiv 2 _).symm
    (Sum.elim ((1 / 2 : ℝ) • (β + γ)) ((1 / 2 : ℝ) • (β - γ)))

/--
The pointwise change of variables
`p_pos=(u+v)/2`, `p_neg=(u-v)/2`.
-/
noncomputable def signedToPositiveWeights
    (state : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  let uv := WithLp.equiv 2 _ state
  (WithLp.equiv 2 _).symm
    (Sum.elim ((1 / 2 : ℝ) • (uv.1 + uv.2)) ((1 / 2 : ℝ) • (uv.1 - uv.2)))

/-- `signedToPositiveWeights` bundled as a linear map, so that its derivative along a curve
follows from the chain rule for continuous linear maps
(`ContinuousLinearMap.hasFDerivAt.comp_hasDerivAt`), reused in `dln_dynamics_reduction`. -/
noncomputable def signedToPositiveWeightsLM :
    WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun := signedToPositiveWeights
  map_add' := by
    intro s1 s2
    dsimp [signedToPositiveWeights]
    ext j
    cases j with
    | inl i => simp; ring
    | inr i => simp; ring
  map_smul' := by
    intro c s
    dsimp [signedToPositiveWeights]
    ext j
    cases j with
    | inl i => simp [smul_eq_mul]; ring
    | inr i => simp [smul_eq_mul]; ring

/--
Section 5.1.2 of `docs/Lasso.md`: the `u ∘ v` DLN vector field maps, under
`signedToPositiveWeights` and the time-doubling `t ↦ 2t` from the chain rule, to the positive
`u ∘ u` DLN vector field for the augmented system `(augmentedMatrix M, augmentedVector r)`.

Informal proof: write `p_pos = (u+v)/2`, `p_neg = (u-v)/2` for the two `signedToPositiveWeights`
components. By `gradient_posDlnObjective`, `augmentedMatrix_matVec`,
`coordinateSquare_half_add_sub_eq_hadamard`, and the block-vector components
`augmentedVector_apply_inl/inr`, the positive vector field at `signedToPositiveWeights state`
evaluates, coordinatewise in `j = inl i` and `j = inr i`, to
`-(u_i+v_i)(D_i+lambda)` and `(u_i-v_i)(D_i-lambda)` respectively, where
`D = matVec M (hadamard u v) - r`. Comparing with `dlnVectorField_eq`'s explicit formula for
`-(∇_u, ∇_v) dlnObjective` shows these are exactly `2 p_pos`/`2 p_neg` applied to that same pair,
i.e. the two sides agree after scaling by 2 (the chain-rule factor from `t ↦ 2t`).
-/
lemma posDlnVectorField_signedToPositiveWeights_eq
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ) (hM : M.IsSymm)
    (t t' : ℝ) (state : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    (2 : ℝ) • signedToPositiveWeights (dlnVectorField M r lambda t state) =
      posDlnVectorField (augmentedMatrix M) (augmentedVector r) lambda t'
        (signedToPositiveWeights state) := by
  set u := (WithLp.equiv 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) state).1
  set v := (WithLp.equiv 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) state).2
  set ppos := (1 / 2 : ℝ) • (u + v) with hppos
  set pneg := (1 / 2 : ℝ) • (u - v) with hpneg
  have hstw : signedToPositiveWeights state = euclideanOf (Sum.elim ppos pneg) := rfl
  rw [hstw]
  dsimp only [posDlnVectorField]
  rw [(hasGradientAt_posDlnObjective (augmentedMatrix M) (augmentedVector r) lambda
    (augmentedMatrix_isSymm M hM) (euclideanOf (Sum.elim ppos pneg))).gradient]
  rw [coordinateSquare_sumElim, augmentedMatrix_matVec]
  have hd : ∀ i, (matVec M (coordinateSquare ppos)).ofLp i -
      (matVec M (coordinateSquare pneg)).ofLp i = (matVec M (hadamard u v)).ofLp i := fun i => by
    rw [← PiLp.sub_apply, ← matVec_sub, coordinateSquare_half_add_sub_eq_hadamard]
  have hbridge : (WithLp.toLp 2 fun i : ι => u.ofLp i * v.ofLp i) = hadamard u v := rfl
  dsimp only [dlnVectorField]
  rw [(hasGradientAt_dlnObjective_left M r lambda hM u v).gradient,
      (hasGradientAt_dlnObjective_right M r lambda hM u v).gradient]
  ext j
  cases j with
  | inl i =>
    simp only [signedToPositiveWeights, one_div, hadamard, euclideanOf, WithLp.equiv_symm_apply,
      PiLp.sub_apply, neg_add_rev, WithLp.equiv_apply, WithLp.ofLp_add, WithLp.ofLp_neg,
      WithLp.ofLp_smul, smul_add, smul_neg, PiLp.smul_apply, Sum.elim_inl, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub, PiLp.neg_apply, Pi.sub_apply,
      augmentedVector_apply_inl]
    rw [hbridge]
    have hppos_val : ppos.ofLp i = 2⁻¹ * u.ofLp i + 2⁻¹ * v.ofLp i := by
      simp [hppos, smul_eq_mul]
    rw [hppos_val]
    linear_combination (u.ofLp i + v.ofLp i) * hd i
  | inr i =>
    simp only [signedToPositiveWeights, one_div, hadamard, euclideanOf, WithLp.equiv_symm_apply,
      PiLp.sub_apply, neg_add_rev, WithLp.equiv_apply, WithLp.ofLp_add, WithLp.ofLp_neg,
      WithLp.ofLp_smul, smul_add, smul_neg, PiLp.smul_apply, Sum.elim_inr, Pi.smul_apply,
      Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_inv_cancel_left₀, WithLp.ofLp_sub, PiLp.neg_apply,
      augmentedVector_apply_inr, sub_neg_eq_add]
    rw [hbridge]
    have hpneg_val : pneg.ofLp i = 2⁻¹ * u.ofLp i - 2⁻¹ * v.ofLp i := by
      simp [hpneg, smul_eq_mul]; ring
    rw [hpneg_val]
    linear_combination (v.ofLp i - u.ofLp i) * hd i

omit [Fintype ι] in
/-- Coordinatewise components of the signed-to-positive initialization. -/
lemma signedToPositiveInitialization_apply_inl (β γ : EuclideanSpace ℝ ι) (i : ι) :
    signedToPositiveInitialization β γ (Sum.inl i) = (1 / 2 : ℝ) * (β i + γ i) := by
  simp [signedToPositiveInitialization]; ring

omit [Fintype ι] in
lemma signedToPositiveInitialization_apply_inr (β γ : EuclideanSpace ℝ ι) (i : ι) :
    signedToPositiveInitialization β γ (Sum.inr i) = (1 / 2 : ℝ) * (β i - γ i) := by
  simp [signedToPositiveInitialization]

omit [Fintype ι] in
/--
Algebraic identity behind Section 5.1.2:
`u ∘ v = p_pos^2 - p_neg^2`.

Informal proof reference: `docs/Lasso.md`, Section 5.1.2.
-/
lemma signed_effective_eq_split_positive_effective
    (state : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    effectiveParameter (fun _ => state) 0 =
      splitDifference (coordinateSquare (signedToPositiveWeights state)) := by
  -- Proof sketch (Section 5.1.2):
  -- Algebraic identity: p_pos = (u+v)/2 and p_neg = (u-v)/2.
  -- Therefore, p_pos^2 - p_neg^2 = ((u+v)^2 - (u-v)^2) / 4 = 4uv / 4 = uv.
  -- This exactly matches the effective parameter `u ∘ v`.
  set uv := WithLp.equiv 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) state with huv
  have hstw : signedToPositiveWeights state =
      euclideanOf (Sum.elim ((1 / 2 : ℝ) • (uv.1 + uv.2)) ((1 / 2 : ℝ) • (uv.1 - uv.2))) := rfl
  rw [hstw, coordinateSquare_sumElim]
  have heff : effectiveParameter (fun _ => state) 0 = hadamard uv.1 uv.2 := rfl
  rw [heff]
  dsimp [hadamard, splitDifference, euclideanOf]
  ext i
  simp [coordinateSquare, euclideanOf, smul_eq_mul]
  ring

omit [Fintype ι] in
/-- `signedToPositiveWeights` is continuous. -/
lemma continuous_signedToPositiveWeights :
    Continuous (signedToPositiveWeights :
      WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) → EuclideanSpace ℝ (ι ⊕ ι)) :=
  (PiLp.continuous_toLp 2 (fun _ : ι ⊕ ι => ℝ)).comp <| continuous_pi fun
    | .inl i => ((continuous_euclidean_apply i).comp
        ((WithLp.continuous_fst ..).add (WithLp.continuous_snd ..))).const_smul (1 / 2 : ℝ)
    | .inr i => ((continuous_euclidean_apply i).comp
        ((WithLp.continuous_fst ..).sub (WithLp.continuous_snd ..))).const_smul (1 / 2 : ℝ)

omit [Fintype ι] in
/--
Time-averaged version of the signed-to-positive effective-parameter identity.

Informal proof reference: `docs/Lasso.md`, Section 5.2.

Informal proof: pointwise (Section 5.1.2's identity, `signed_effective_eq_split_positive_effective`,
applied at each time `u`) `effectiveParameter w u = A(u) - B(u)` where `A(u) = coordinateSquare
(signedToPositiveWeights (w u)) (inl i)` and `B(u)` is its `inr` counterpart. Since `w` is
continuous (`hw_cont`), so are `A` and `B`, hence both are interval integrable on `[0,t]` and
`∫₀ᵗ (A - B) = ∫₀ᵗ A - ∫₀ᵗ B` (`intervalIntegral.integral_sub`). The substitution `u = 2v`
(`intervalIntegral.smul_integral_comp_mul_left`) turns `∫₀ᵗ A` into `2 * ∫₀^{t/2} A(2·)`, and
likewise for `B`; matching this against the definition of `posAverageTrajectory` at `t/2` (whose
two `inl`/`inr` coordinates are literally `(1/(t/2)) * ∫₀^{t/2} A(2·)` and the `B` analogue)
gives the claimed identity after the algebraic simplification `1/(t/2) = 2/t`.
-/
lemma signed_average_eq_split_positive_average
    (w : ℝ → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) (t : ℝ)
    (hw_cont : Continuous w) :
    averageTrajectory w t =
      splitDifference
        (posAverageTrajectory
          (fun τ => signedToPositiveWeights (w (2 * τ))) ((1 / 2 : ℝ) * t)) := by
  ext i
  set A' : ℝ → ℝ := fun u => coordinateSquare (signedToPositiveWeights (w u)) (Sum.inl i)
    with hA'
  set B' : ℝ → ℝ := fun u => coordinateSquare (signedToPositiveWeights (w u)) (Sum.inr i)
    with hB'
  have hA'_cont : Continuous A' :=
    (continuous_euclidean_apply (Sum.inl i)).comp
      (continuous_coordinateSquare.comp (continuous_signedToPositiveWeights.comp hw_cont))
  have hB'_cont : Continuous B' :=
    (continuous_euclidean_apply (Sum.inr i)).comp
      (continuous_coordinateSquare.comp (continuous_signedToPositiveWeights.comp hw_cont))
  have hpt : ∀ u, effectiveParameter w u i = A' u - B' u := by
    intro u
    have h := signed_effective_eq_split_positive_effective (w u)
    have heff : effectiveParameter (fun _ => w u) 0 = effectiveParameter w u := rfl
    rw [heff] at h
    rw [h]; rfl
  have hLHS : averageTrajectory w t i = (1 / t) * ∫ u in (0 : ℝ)..t, (A' u - B' u) := by
    dsimp [averageTrajectory, euclideanOf]
    congr 1
    exact intervalIntegral.integral_congr (fun u _ => hpt u)
  have hint : (∫ u in (0 : ℝ)..t, (A' u - B' u)) =
      (∫ u in (0 : ℝ)..t, A' u) - ∫ u in (0 : ℝ)..t, B' u :=
    intervalIntegral.integral_sub (hA'_cont.intervalIntegrable 0 t)
      (hB'_cont.intervalIntegrable 0 t)
  have hchgA : (∫ u in (0 : ℝ)..t, A' u) = 2 * ∫ v in (0 : ℝ)..((1 / 2 : ℝ) * t), A' (2 * v) := by
    have h2 := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := (1 / 2 : ℝ) * t)
      A' 2
    simp only [smul_eq_mul, mul_zero] at h2
    rw [show (2 : ℝ) * ((1 / 2 : ℝ) * t) = t by ring] at h2
    linarith [h2]
  have hchgB : (∫ u in (0 : ℝ)..t, B' u) = 2 * ∫ v in (0 : ℝ)..((1 / 2 : ℝ) * t), B' (2 * v) := by
    have h2 := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := (1 / 2 : ℝ) * t)
      B' 2
    simp only [smul_eq_mul, mul_zero] at h2
    rw [show (2 : ℝ) * ((1 / 2 : ℝ) * t) = t by ring] at h2
    linarith [h2]
  have hRHS : splitDifference
      (posAverageTrajectory (fun τ => signedToPositiveWeights (w (2 * τ))) ((1 / 2 : ℝ) * t)) i =
      (1 / ((1 / 2 : ℝ) * t)) * (∫ v in (0 : ℝ)..((1 / 2 : ℝ) * t), A' (2 * v)) -
        (1 / ((1 / 2 : ℝ) * t)) * ∫ v in (0 : ℝ)..((1 / 2 : ℝ) * t), B' (2 * v) := by
    dsimp [splitDifference, euclideanOf, posAverageTrajectory, posEffectiveParameter]
  rw [hLHS, hint, hchgA, hchgB, hRHS]
  have ht2 : (1 : ℝ) / ((1 / 2 : ℝ) * t) = 2 / t := by
    rcases eq_or_ne t 0 with ht0 | ht0
    · simp [ht0]
    · field_simp
  rw [ht2]
  ring

/--
Section 5.1.2: reduction of dynamics in the `u ∘ v` case to the `u ∘ u` case. Only the symmetry of
`M` is used (no positive semidefiniteness, span condition or sign of `λ`), and the reduction holds
for every `ε`, not only `ε > 0`.

Informal proof reference: `docs/Lasso.md`, Section 5.1.2.  The positive
trajectory is explicitly `τ ↦ signedToPositiveWeights (wᵋ(2τ))`.

Informal proof: `dlnGradientFlow` gives `HasDerivAt (w ε) (dlnVectorField M r lambda t ((w ε) t)) t`
for every `t`. Composing `t ↦ 2τ` (chain rule, `HasDerivAt.scomp`) with the linear map
`signedToPositiveWeightsLM` (`ContinuousLinearMap.hasFDerivAt.comp_hasDerivAt`) shows
`τ ↦ signedToPositiveWeights ((w ε)(2τ))` has derivative
`signedToPositiveWeights (2 • dlnVectorField M r lambda (2τ) ((w ε)(2τ)))` at `τ`, and this
equals `posDlnVectorField (augmentedMatrix M) (augmentedVector r) lambda τ
(signedToPositiveWeights ((w ε)(2τ)))` by `posDlnVectorField_signedToPositiveWeights_eq`. The
initial condition and `C¹` regularity transfer along the same chain-rule composition; the
initialization identity is the pointwise algebraic computation `signedToPositiveWeights
((WithLp.equiv 2 _).symm (√ε•β, √ε•γ)) = √ε • signedToPositiveInitialization β γ`.
-/
lemma dln_dynamics_reduction
    (M : Matrix ι ι ℝ) (r : EuclideanSpace ℝ ι) (lambda : ℝ)
    (hM : M.IsSymm)
    (β γ : EuclideanSpace ℝ ι)
    (w : ℝ → ℝ → WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    ∀ ε, dlnGradientFlow M r lambda ε β γ (w ε) →
      posDlnGradientFlow (augmentedMatrix M) (augmentedVector r) lambda ε
        (signedToPositiveInitialization β γ)
        (fun τ => signedToPositiveWeights ((w ε) (2 * τ))) := by
  intro ε hw
  refine ⟨?_, ?_, ?_⟩
  · -- init
    have h0 := hw.init
    simp only [mul_zero]
    rw [h0]
    dsimp [signedToPositiveWeights, signedToPositiveInitialization]
    ext j
    cases j with
    | inl i => simp [smul_eq_mul]; ring
    | inr i => simp [smul_eq_mul]; ring
  · -- cont_diff
    have h1 : ContDiff ℝ 1 (fun τ : ℝ => (w ε) (2 * τ)) :=
      hw.cont_diff.comp (contDiff_const.mul contDiff_id)
    exact signedToPositiveWeightsLM.toContinuousLinearMap.contDiff.comp h1
  · -- ode
    intro τ
    have hg : HasDerivAt (fun τ' : ℝ => 2 * τ') 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
    have hscaled := (hw.ode (2 * τ)).scomp τ hg
    have hderiv :=
      signedToPositiveWeightsLM.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ hscaled
    have hderiv' : HasDerivAt (fun τ' => signedToPositiveWeights ((w ε) (2 * τ')))
        (signedToPositiveWeights ((2 : ℝ) • dlnVectorField M r lambda (2 * τ) ((w ε) (2 * τ))))
        τ :=
      hderiv
    have heq := posDlnVectorField_signedToPositiveWeights_eq M r lambda hM (2 * τ) τ ((w ε) (2 * τ))
    have hsmul : signedToPositiveWeights
        ((2 : ℝ) • dlnVectorField M r lambda (2 * τ) ((w ε) (2 * τ))) =
        (2 : ℝ) • signedToPositiveWeights (dlnVectorField M r lambda (2 * τ) ((w ε) (2 * τ))) :=
      signedToPositiveWeightsLM.map_smul (2 : ℝ) _
    rw [hsmul, heq] at hderiv'
    exact hderiv'

omit [Fintype ι] in
/--
The nondegeneracy condition on signed initialization is exactly nonzero
coordinates for the augmented positive initialization.

Informal proof reference: `docs/Lasso.md`, Section 5.2.
-/
lemma signed_initialization_nondegenerate_iff
    (β γ : EuclideanSpace ℝ ι) :
    NonzeroCoordinates (signedToPositiveInitialization β γ) ↔
      ∀ i, β i ≠ γ i ∧ β i ≠ -γ i := by
  -- Proof sketch (Section 5.2):
  -- The augmented initialization is (u+v)/2 and (u-v)/2.
  -- These components are non-zero if and only if (u+v) ≠ 0 and (u-v) ≠ 0.
  -- This is equivalent to u ≠ -v and u ≠ v.
  constructor
  · intro h i
    have h1 := h (Sum.inl i)
    have h2 := h (Sum.inr i)
    rw [signedToPositiveInitialization_apply_inl] at h1
    rw [signedToPositiveInitialization_apply_inr] at h2
    constructor
    · intro heq; exact h2 (by rw [heq]; ring)
    · intro heq; exact h1 (by rw [heq]; ring)
  · intro h j
    cases j with
    | inl i =>
      rw [signedToPositiveInitialization_apply_inl]
      intro heq
      exact (h i).2 (by linarith)
    | inr i =>
      rw [signedToPositiveInitialization_apply_inr]
      intro heq
      exact (h i).1 (by linarith)

/--
The signed-lasso deviation from monotonicity used in Theorem 2.2.
This matches Eq. (2.3): it applies the negative-variation penalty separately to
the positive and negative parts of `z_i(μ) = μ x_i(μ)`.
-/
noncomputable def signedZDownward (x_lasso : ℝ → EuclideanSpace ℝ ι) (μ : ℝ) :
    ℝ :=
  ∑ i,
    ∫ u in (0 : ℝ)..μ,
      (1 + u) *
        (max 0 (-deriv (fun u' => max (u' * x_lasso u' i) 0) u) +
          max 0 (-deriv (fun u' => max (-(u' * x_lasso u' i)) 0) u))

/-- The defining formula of `signedZDownward`, for rewriting. -/
theorem signedZDownward_def (x_lasso : ℝ → EuclideanSpace ℝ ι) (μ : ℝ) :
    signedZDownward x_lasso μ =
      ∑ i,
      ∫ u in (0 : ℝ)..μ,
        (1 + u) *
          (max 0 (-deriv (fun u' => max (u' * x_lasso u' i) 0) u) +
            max 0 (-deriv (fun u' => max (-(u' * x_lasso u' i)) 0) u)) := rfl

/--
The Eq. (2.3) deviation from monotonicity of the signed path equals the Eq. (3.6)
deviation from monotonicity of its canonical positive/negative split, matching the
identification of `z↓(μ)` used in Section 5.2.2's proof of Theorem 2.2.

Informal proof: write `f(u') = u' x_lasso(u')ᵢ`. For `j = inl i`,
`signedCanonicalSplit (x_lasso u') (inl i) = max(x_lasso(u')ᵢ, 0)`, so
`u' ↦ u' * (signedCanonicalSplit (x_lasso u')) (inl i) = u' ↦ u' * max(x_lasso(u')ᵢ, 0)`.
For `u' ≥ 0`, scalar multiplication by `u'` distributes over `max(·,0)` (`mul_max_of_nonneg`),
so this function equals `u' ↦ max(u' x_lasso(u')ᵢ, 0) = u' ↦ max(f(u'), 0)` on all of
`[0,∞)`; in particular the two functions agree on the open neighbourhood `(0,∞)` of every
`u ∈ (0,μ)`, so they have the same derivative there (`Filter.EventuallyEq.deriv_eq`). The
symmetric computation for `j = inr i` matches `u' ↦ u' * max(-x_lasso(u')ᵢ,0)` with
`u' ↦ max(-f(u'),0)` on `(0,μ)`. Since the two integrands agree pointwise on the open interval
`(0,μ)`, `intervalIntegral.integral_congr_Ioo_of_le` identifies the two `inl`/`inr` integrals
appearing in `positiveZDownward` (after splitting the `ι ⊕ ι` sum via `Fintype.sum_sum_type`)
with the matching `u' ↦ u' * max(±f(u'),0)`-integrals; combining those two integrals for fixed
`i` into the single integral of their sum (matching `signedZDownward`'s shape) uses
`intervalIntegral.integral_add`, which needs interval-integrability of each summand. That
integrability is obtained exactly as in the "positive-path regularity" argument used for
`positiveZDownward_summand_hasDerivAt` in `Bounds/PathVariation.lean` (Lemma 4.9): `h_regular`
gives absolute continuity of the *scaled* split path `scaledPrimalPath (signedCanonicalSplit ∘
x_lasso)` on `[0,μ]` (not just of `x_lasso` on positive compacts — the scaling by `u'` is what
controls behaviour down to `u'=0`, matching how the un-split `positiveZDownward` bounds are
proved from `LocallyAbsolutelyContinuousOnNonnegativeCompacts (scaledPrimalPath x_lasso)`
rather than from regularity of `x_lasso` itself); projecting onto coordinates `inl i`/`inr i`
(`absolutelyContinuousOnInterval_apply`) and applying
`intervalIntegrable_max_zero_neg_deriv_of_ac` gives the needed
integrability of `u ↦ max 0 (-deriv (fun u' => u' * max(±x_lasso u' i, 0)) u)`.
See Sec. 5.2.2 ("Note that the quantity `z↓(μ)` ... corresponds to ...") of
<https://arxiv.org/abs/2509.18766>.
-/
lemma positiveZDownward_signedCanonicalSplit_eq
    (x_lasso : ℝ → EuclideanSpace ℝ ι)
    (h_regular : LocallyAbsolutelyContinuousOnNonnegativeCompacts
      (scaledPrimalPath (fun ν => signedCanonicalSplit (x_lasso ν))))
    (μ : ℝ) (hμ : 0 ≤ μ) :
    positiveZDownward (fun ν => signedCanonicalSplit (x_lasso ν)) μ =
      signedZDownward x_lasso μ := by
  have hint : ∀ j, IntervalIntegrable (fun u => (1 + u) *
      max 0 (-deriv (fun u' => u' * signedCanonicalSplit (x_lasso u') j) u)) volume 0 μ := fun j =>
    (intervalIntegrable_max_zero_neg_deriv_of_ac (absolutelyContinuousOnInterval_apply
      (h_regular.absolutelyContinuousOn_Icc 0 μ le_rfl hμ) j)).continuousOn_mul (by fun_prop)
  rw [positiveZDownward_def, signedZDownward_def, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← intervalIntegral.integral_add (hint _) (hint _)]
  refine intervalIntegral.integral_congr_Ioo_of_le hμ fun u hu => ?_
  have hinl : deriv (fun u' => u' * signedCanonicalSplit (x_lasso u') (Sum.inl i)) u =
      deriv (fun u' => max (u' * x_lasso u' i) 0) u := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hu.1] with t ht
    exact mul_signedCanonicalSplit_inl (Set.mem_Ioi.1 ht).le _ i
  have hinr : deriv (fun u' => u' * signedCanonicalSplit (x_lasso u') (Sum.inr i)) u =
      deriv (fun u' => max (-(u' * x_lasso u' i)) 0) u := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hu.1] with t ht
    exact mul_signedCanonicalSplit_inr (Set.mem_Ioi.1 ht).le _ i
  simp only [hinl, hinr]
  ring

end Lasso
