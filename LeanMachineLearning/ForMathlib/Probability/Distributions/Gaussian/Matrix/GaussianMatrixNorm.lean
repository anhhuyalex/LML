/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.CStarAlgebra.Matrix
import LeanMachineLearning.ForMathlib.Analysis.InnerProductSpace.EuclideanDotProduct
import LeanMachineLearning.ForMathlib.Analysis.Normed.UnitBallNet
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.UnionBound
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GaussianMatrix
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Tail of the operator norm of a Gaussian matrix

For a matrix `g : κ → ι → ℝ` with i.i.d. standard Gaussian entries, the `ℓ²` operator norm
`‖Matrix.of g‖` is at most of order `√|ι|` outside an event of probability `exp (-|ι|)`, as long as
`|κ| ≤ A |ι|` (Talagrand, *Spin Glasses*, Vol. I, Lemma A.9.1, here for rectangular matrices).

## Main declarations

* `ProbabilityTheory.measureReal_opNorm_gt_le_of_hasSubgaussianMGF`: the operator norm of a
  random operator between finite-dimensional inner product spaces with sub-Gaussian bilinear forms.
* `ProbabilityTheory.hasSubgaussianMGF_inner_toEuclideanLin_gaussian`: the bilinear forms of a
  Gaussian matrix are sub-Gaussian.
* `ProbabilityTheory.measureReal_abs_bilinear_gaussian_ge_le`: tail of one bilinear form.
* `ProbabilityTheory.measureReal_l2_opNorm_gaussian_gt_le`: union bound over two nets.
* `ProbabilityTheory.exists_measureReal_l2_opNorm_gaussian_gt_le_exp`: Lemma A.9.1.
-/

@[expose] public section

open MeasureTheory Matrix Module
open scoped Matrix.Norms.L2Operator RealInnerProductSpace NNReal

namespace ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A vector of the Euclidean unit ball has `v ⬝ᵥ v ≤ 1`. -/
private theorem dotProduct_ofLp_self_le_one {n : Type*} [Fintype n] (v : EuclideanSpace ℝ n)
    (hv : ‖v‖ ≤ 1) : v.ofLp ⬝ᵥ v.ofLp ≤ 1 := by
  have h : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [h]
  exact pow_le_one₀ (norm_nonneg _) hv

section Operator

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Operator norm of a random operator with sub-Gaussian bilinear forms** (union bound over two
nets): if `ω ↦ ⟪y, G ω x⟫` is sub-Gaussian with parameter `c` for all `x, y` in the unit balls,
then `‖G‖` exceeds `t` with measure at most `2 · 5 ^ (dim E + dim F) · exp (-t² / (32 c))`. -/
theorem measureReal_opNorm_gt_le_of_hasSubgaussianMGF (G : Ω → E →L[ℝ] F) {c : ℝ≥0}
    (hG : ∀ (x : E) (y : F), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      HasSubgaussianMGF (fun ω => ⟪y, G ω x⟫) c P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < ‖G ω‖} ≤
      2 * 5 ^ (finrank ℝ E + finrank ℝ F) * Real.exp (-t ^ 2 / (32 * c)) := by
  obtain ⟨S, hSc, hS1, hS⟩ := ContinuousLinearMap.exists_finset_opNorm_le_four_mul_abs_inner E F
  refine (measureReal_le_card_mul_of_forall_exists S
    (t := fun p => {ω | t / 4 ≤ |⟪p.2, G ω p.1⟫|}) (c := 2 * Real.exp (-t ^ 2 / (32 * c)))
    (fun ω (hω : t < ‖G ω‖) => ?_) fun p hp => ?_).trans ?_
  · obtain ⟨p, hp, h⟩ := hS (G ω)
    exact ⟨p, hp, show t / 4 ≤ _ by linarith only [h, hω]⟩
  · have h := (hG p.1 p.2 (hS1 p hp).1 (hS1 p hp).2).measureReal_abs_ge_le
      (by positivity : 0 ≤ t / 4)
    rwa [show -(t / 4) ^ 2 / (2 * (c : ℝ)) = -t ^ 2 / (32 * c) by ring] at h
  · rw [mul_comm 2 ((5 : ℝ) ^ _), mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSc) (by positivity)

end Operator

/-- A bilinear form `y ⬝ᵥ (G x)` of a standard Gaussian matrix with `y ⬝ᵥ y ≤ 1` and
`x ⬝ᵥ x ≤ 1` is sub-Gaussian with parameter `1`. -/
theorem hasSubgaussianMGF_bilinear_gaussian {y : κ → ℝ} {x : ι → ℝ} (hy : y ⬝ᵥ y ≤ 1)
    (hx : x ⬝ᵥ x ≤ 1) :
    HasSubgaussianMGF (fun g : κ → ι → ℝ => y ⬝ᵥ (Matrix.of g *ᵥ x)) 1
      (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) := by
  set P := Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1 with hP
  have hZG : HasGaussianLaw (fun g : κ → ι → ℝ => y ⬝ᵥ (Matrix.of g *ᵥ x)) P :=
    HasGaussianLaw.eval (X := fun (_ : Unit) (g : κ → ι → ℝ) => y ⬝ᵥ (Matrix.of g *ᵥ x))
      (hasGaussianLaw_bilinear_family (A := Unit) (fun _ => y) fun _ => x) ()
  have h0 : ∫ g, y ⬝ᵥ (Matrix.of g *ᵥ x) ∂P = 0 := integral_linearForm_gaussianInit y x
  have h2 : ∫ g, (y ⬝ᵥ (Matrix.of g *ᵥ x)) ^ 2 ∂P ≤ 1 := by
    have := integral_gaussianMatrix_bilinear_mul_bilinear y y x x
    simp only [← sq] at this
    refine this.trans_le ?_
    have hx0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact (mul_le_mul hy hx hx0 zero_le_one).trans_eq (one_mul 1)
  simpa only [Real.toNNReal_one] using hZG.hasSubgaussianMGF_of_integral_sq_le h0 h2

/-- A bilinear form `y ⬝ᵥ (G x)` of a standard Gaussian matrix with `y ⬝ᵥ y ≤ 1` and
`x ⬝ᵥ x ≤ 1` exceeds `t` in absolute value with probability at most `2 exp (-t² / 2)`. -/
theorem measureReal_abs_bilinear_gaussian_ge_le {y : κ → ℝ} {x : ι → ℝ} (hy : y ⬝ᵥ y ≤ 1)
    (hx : x ⬝ᵥ x ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1).real
        {g | t ≤ |y ⬝ᵥ (Matrix.of g *ᵥ x)|} ≤ 2 * Real.exp (-t ^ 2 / 2) := by
  simpa using (hasSubgaussianMGF_bilinear_gaussian hy hx).measureReal_abs_ge_le ht

variable [DecidableEq ι]

/-- The bilinear forms of a standard Gaussian matrix, as an operator between Euclidean spaces, are
sub-Gaussian with parameter `1` on the unit balls. -/
theorem hasSubgaussianMGF_inner_toEuclideanLin_gaussian {x : EuclideanSpace ℝ ι}
    {y : EuclideanSpace ℝ κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    HasSubgaussianMGF (fun g : κ → ι → ℝ =>
        ⟪y, (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (Matrix.of g) x⟫) 1
      (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1) := by
  refine (hasSubgaussianMGF_bilinear_gaussian (dotProduct_ofLp_self_le_one y hy)
    (dotProduct_ofLp_self_le_one x hx)).congr (.of_forall fun g => ?_)
  beta_reduce
  rw [EuclideanSpace.real_inner_eq_dotProduct]
  rfl

/-- **Union bound over two nets:** the operator norm of a standard Gaussian matrix exceeds `t`
with probability at most `2 · 5 ^ (|ι| + |κ|) · exp (-t² / 32)`. -/
theorem measureReal_l2_opNorm_gaussian_gt_le {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1).real
        {g | t < ‖Matrix.of g‖} ≤
      2 * 5 ^ (Fintype.card ι + Fintype.card κ) * Real.exp (-t ^ 2 / 32) := by
  have h := measureReal_opNorm_gt_le_of_hasSubgaussianMGF
    (P := Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1)
    (fun g => (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (Matrix.of g))
    (c := 1) (fun a b ha hb => by
      have := hasSubgaussianMGF_inner_toEuclideanLin_gaussian (κ := κ) (x := a) (y := b) ha hb
      exact this) ht
  simpa only [finrank_euclideanSpace, ← Matrix.l2_opNorm_def, NNReal.coe_one, mul_one]
    using h

/-- **Lemma A.9.1 of Talagrand (Eq. (A.51)), rectangular form.** For every `a ≥ 0` there is
`L > 0`, depending only on `a`, such that a standard Gaussian matrix with `|κ| ≤ a |ι|` satisfies
`ℙ (L √|ι| < ‖G‖) ≤ L exp (-|ι|)`. -/
theorem exists_measureReal_l2_opNorm_gaussian_gt_le_exp (a : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ],
      (Fintype.card κ : ℝ) ≤ a * Fintype.card ι →
      (Measure.pi fun _ : κ => Measure.pi fun _ : ι => gaussianReal 0 1).real
          {g | L * Real.sqrt (Fintype.card ι) < ‖Matrix.of g‖} ≤
        L * Real.exp (-(Fintype.card ι : ℝ)) := by
  set c : ℝ := 32 * (1 + (1 + |a|) * Real.log 5) with hc
  have hlog : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨max 2 (Real.sqrt c), lt_of_lt_of_le two_pos (le_max_left _ _),
    fun ι κ _ _ _ hκ => ?_⟩
  set L := max 2 (Real.sqrt c) with hL
  have hL0 : 0 ≤ L := le_trans zero_le_two (le_max_left _ _)
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hLc : c ≤ L ^ 2 :=
    (Real.sq_sqrt hc0).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
  refine (measureReal_l2_opNorm_gaussian_gt_le (mul_nonneg hL0 (Real.sqrt_nonneg _))).trans ?_
  have h5 : (5 : ℝ) ^ (Fintype.card ι + Fintype.card κ) ≤
      Real.exp ((1 + |a|) * n * Real.log 5) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 5)]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hlog)
    push_cast
    have := mul_le_mul_of_nonneg_right (le_abs_self a) hn0
    rw [← hn]
    linarith
  have hexp : Real.exp (-(L * Real.sqrt n) ^ 2 / 32) ≤
      Real.exp (-n - (1 + |a|) * n * Real.log 5) := by
    rw [Real.exp_le_exp, mul_pow, Real.sq_sqrt hn0]
    have := mul_le_mul_of_nonneg_right hLc hn0
    rw [hc] at this
    linarith
  calc 2 * 5 ^ (Fintype.card ι + Fintype.card κ) * Real.exp (-(L * Real.sqrt n) ^ 2 / 32)
      ≤ 2 * Real.exp ((1 + |a|) * n * Real.log 5) *
          Real.exp (-n - (1 + |a|) * n * Real.log 5) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h5 zero_le_two) hexp (Real.exp_pos _).le
          (by positivity)
    _ = 2 * Real.exp (-n) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ L * Real.exp (-n) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- `exists_measureReal_l2_opNorm_gaussian_gt_le_exp` for a matrix whose entries are the
coordinates of a standard Gaussian vector of `EuclideanSpace ℝ (ι × κ)`. -/
theorem exists_stdGaussian_real_l2_opNorm_gt_le_exp (a : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq κ],
      (Fintype.card κ : ℝ) ≤ a * Fintype.card ι →
      (stdGaussian (EuclideanSpace ℝ (ι × κ))).real
          {ξ | L * Real.sqrt (Fintype.card ι) < ‖Matrix.of fun i j => ξ (i, j)‖} ≤
        L * Real.exp (-(Fintype.card ι : ℝ)) := by
  obtain ⟨L, hL, h⟩ := exists_measureReal_l2_opNorm_gaussian_gt_le_exp a
  refine ⟨L, hL, fun ι κ _ _ _ hκ => ?_⟩
  classical
  have h1 := (measurePreserving_piCongrLeft (fun _ : ι × κ => gaussianReal 0 1)
    (Equiv.prodComm κ ι)).symm
  have h2 := (TauCeti.measurePreserving_curry fun (_ : κ) (_ : ι) => gaussianReal 0 1).comp h1
  have hm : MeasurableSet {g : κ → ι → ℝ | L * Real.sqrt (Fintype.card ι) < ‖Matrix.of g‖} :=
    measurableSet_lt measurable_const
      (show Continuous fun g : κ → ι → ℝ => ‖Matrix.of g‖ from
        continuous_norm.comp (by exact continuous_id)).measurable
  have hm' : MeasurableSet {ξ : EuclideanSpace ℝ (ι × κ) |
      L * Real.sqrt (Fintype.card ι) < ‖Matrix.of fun i j => ξ (i, j)‖} :=
    measurableSet_lt measurable_const
      (show Continuous fun ξ : EuclideanSpace ℝ (ι × κ) => ‖Matrix.of fun i j => ξ (i, j)‖ from
        continuous_norm.comp (continuous_pi fun i => continuous_pi fun j =>
          (PiLp.continuous_apply 2 (fun _ : ι × κ => ℝ) (i, j)))).measurable
  refine le_trans (le_of_eq ?_) (h ι κ hκ)
  rw [← map_pi_eq_stdGaussian, map_measureReal_apply (by fun_prop) hm',
    ← h2.measureReal_preimage hm.nullMeasurableSet]
  congr 1
  ext g
  have hT : (Matrix.of fun i j => g (i, j))ᴴ =
      Matrix.of (fun j i => g (i, j)) := by
    ext j i
    simp
  change L * _ < ‖Matrix.of fun i j => g (i, j)‖ ↔ L * _ < ‖Matrix.of fun j i => g (i, j)‖
  rw [← hT, Matrix.l2_opNorm_conjTranspose]

end ProbabilityTheory
