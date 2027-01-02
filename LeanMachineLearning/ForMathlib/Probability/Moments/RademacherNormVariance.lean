/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CStarCauchySchwarz
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Fourier.BooleanCube.Influence
import TauCeti.Analysis.Fourier.BooleanCube.Laplacian
import TauCeti.Probability.Distributions.Rademacher.Int
import TauCeti.Probability.Moments.Basic

/-!
# The variance of the norm of a Rademacher sum

Let `ξ i` be independent fair signs and let `v i` be fixed vectors of a real normed space. The
variance of `‖∑ i, ξ i v i‖` is at most the weak variance, the supremum of `∑ i, g (v i) ^ 2` over
the linear functionals `g` of norm at most `1`.

The Efron–Stein inequality gives this with an additional factor `2`, and for the supremum of a
Rademacher process that is not symmetric this factor is needed. The norm is an even function of
the signs. So its Walsh expansion has no terms of degree one, and the Poincaré inequality on the
cube holds with half of the usual constant.

## Main results

* `ProbabilityTheory.variance_norm_sum_smul_le_of_rademacherMeasure`: the bound in a normed space.
* `ProbabilityTheory.variance_norm_sum_smul_le_norm_of_rademacherMeasure`: the bound
  `‖∑ i, a i⋆ a i‖` in a unital C⋆-algebra.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Example 3.6 and Exercise 13.30.
* R. Latała and K. Oleszkiewicz, *On the best constant in the Khinchin–Kahane inequality*,
  Studia Mathematica 109 (1994), 101–104, for the inequality for even functions.
-/

public section

open Finset MeasureTheory TauCeti
open scoped BigOperators

namespace ProbabilityTheory

variable {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [NormedSpace ℝ E] {v : ι → E} {s : ℝ}

section Cube

variable [DecidableEq ι]

/-- The mean square of the half differences in terms of their positive parts. -/
private lemma influence_eq_two_mul_expect (i : ι) (f : (ι → ZMod 2) → ℝ) :
    influence i f = 2 * 𝔼 x, max ((f x - f (x + Pi.single i 1)) / 2) 0 ^ 2 := by
  have h : 𝔼 x, max ((f (x + Pi.single i 1) - f x) / 2) 0 ^ 2 =
      𝔼 x, max ((f x - f (x + Pi.single i 1)) / 2) 0 ^ 2 := by
    refine Fintype.expect_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun x => ?_
    have hx : x + Pi.single i 1 + Pi.single i 1 = x := by
      ext j
      simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    simp only [Equiv.coe_addRight, hx]
  rw [two_mul]
  nth_rewrite 2 [← h]
  rw [← expect_add_distrib, influence_def]
  refine expect_congr rfl fun x _ => ?_
  rcases le_total (f x) (f (x + Pi.single i 1)) with h | h
  · rw [max_eq_right (by linarith only [h]), max_eq_left (by linarith only [h])]
    ring
  · rw [max_eq_left (by linarith only [h]), max_eq_right (by linarith only [h])]
    ring

private lemma sum_max_sq_le (hs : ∀ g : StrongDual ℝ E, ‖g‖ ≤ 1 → ∑ i, g (v i) ^ 2 ≤ s)
    (x : ι → ZMod 2) :
    ∑ i, max ((‖∑ j, walsh {j} x • v j‖ - ‖∑ j, walsh {j} (x + Pi.single i 1) • v j‖) / 2) 0 ^ 2 ≤
      s := by
  obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' ℝ (∑ j, walsh {j} x • v j)
  refine (sum_le_sum fun i _ => ?_).trans (hs g hg)
  have hle : (‖∑ j, walsh {j} x • v j‖ - ‖∑ j, walsh {j} (x + Pi.single i 1) • v j‖) / 2 ≤
      walsh {i} x * g (v i) := by
    have hb := (Real.le_norm_self _).trans
      (g.le_of_opNorm_le hg (∑ j, walsh {j} (x + Pi.single i 1) • v j))
    have hg2 : g (∑ j, walsh {j} (x + Pi.single i 1) • v j) =
        ‖∑ j, walsh {j} x • v j‖ - 2 * (walsh {i} x * g (v i)) := by
      rw [sum_walsh_singleton_add_single_smul, map_sub, hgv]
      simp
    rw [one_mul] at hb
    linarith only [hb, hg2]
  have hw : |walsh {i} x| = 1 := by simp [walsh_singleton]
  calc _ ≤ |walsh {i} x * g (v i)| ^ 2 :=
        pow_le_pow_left₀ (le_max_right _ _) (max_le (hle.trans (le_abs_self _)) (abs_nonneg _)) 2
    _ = g (v i) ^ 2 := by rw [abs_mul, hw, one_mul, sq_abs]

/-- The bound for the average over the cube. -/
private lemma variance_norm_sum_walsh_le
    (hs : ∀ g : StrongDual ℝ E, ‖g‖ ≤ 1 → ∑ i, g (v i) ^ 2 ≤ s) :
    TauCeti.variance (fun x : ι → ZMod 2 => ‖∑ i, walsh {i} x • v i‖) ≤ s := by
  have h1 := two_mul_variance_le_totalInfluence_of_add_one_eq
    (f := fun x : ι → ZMod 2 => ‖∑ i, walsh {i} x • v i‖) (norm_sum_walsh_singleton_add_one_smul v)
  have h2 : 𝔼 x : ι → ZMod 2, ∑ i, max ((‖∑ j, walsh {j} x • v j‖ -
      ‖∑ j, walsh {j} (x + Pi.single i 1) • v j‖) / 2) 0 ^ 2 ≤ s :=
    expect_le univ_nonempty fun x _ => sum_max_sq_le hs x
  simp only [totalInfluence_def, influence_eq_two_mul_expect, ← mul_sum] at h1
  rw [expect_sum_comm] at h2
  linarith only [h1, h2]

end Cube

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ξ : ι → Ω → ℝ}

/-- **The variance of the norm of a Rademacher sum** (Boucheron, Lugosi and Massart,
Exercise 13.30, there for matrices). Let `ξ i` be independent fair signs and let `v i` be fixed
vectors of a normed space with `∑ i, g (v i) ^ 2 ≤ s` for all linear functionals `g` of norm at most
`1`. Then `Var ‖∑ i, ξ i v i‖ ≤ s`. -/
theorem variance_norm_sum_smul_le_of_rademacherMeasure (hind : iIndepFun ξ μ)
    (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure μ)
    (hs : ∀ g : StrongDual ℝ E, ‖g‖ ≤ 1 → ∑ i, g (v i) ^ 2 ≤ s) :
    Var[fun ω => ‖∑ i, ξ i ω • v i‖; μ] ≤ s := by
  classical
  have hcube (F : (ι → ℝ) → ℝ) :
      ∫ x, F x ∂Measure.pi (fun _ : ι => TauCeti.Probability.rademacherMeasure) =
        𝔼 x : ι → ZMod 2, F fun i => walsh {i} x := by
    rw [TauCeti.Probability.integral_pi_rademacherMeasure, ← Fintype.expect_equiv (signCubeEquiv ι)
      (fun ε => F fun i => ((ε i : ℤ) : ℝ)) _ fun ε => by simp only [walsh_singleton_signCubeEquiv],
      Fintype.expect_eq_sum_div_card]
    simp [div_eq_inv_mul]
  have hlaw : HasLaw (fun ω i => ξ i ω)
      (Measure.pi fun _ : ι => TauCeti.Probability.rademacherMeasure) μ :=
    hind.hasLaw_pi hξ
  have hF : Continuous fun x : ι → ℝ => ‖∑ i, x i • v i‖ := by fun_prop
  have h := variance_norm_sum_walsh_le hs
  rw [TauCeti.variance_def] at h
  have h1 : Var[fun ω => ‖∑ i, ξ i ω • v i‖; μ] = Var[fun x : ι → ℝ => ‖∑ i, x i • v i‖;
      Measure.pi fun _ : ι => TauCeti.Probability.rademacherMeasure] :=
    hlaw.variance_fun_comp (f := fun x : ι → ℝ => ‖∑ i, x i • v i‖) hF.aemeasurable
  rwa [h1, variance_eq_integral hF.aemeasurable, hcube, hcube]

/-- **The variance of the norm of a Rademacher series in a C⋆-algebra** (Boucheron, Lugosi and
Massart, Exercise 13.30, there for symmetric matrices). For independent fair signs `ξ i` and fixed
elements `a i` of a unital C⋆-algebra, `Var ‖∑ i, ξ i a i‖ ≤ ‖∑ i, a i⋆ a i‖`. -/
theorem variance_norm_sum_smul_le_norm_of_rademacherMeasure {A : Type*} [CStarAlgebra A]
    (hind : iIndepFun ξ μ) (hξ : ∀ i, HasLaw (ξ i) TauCeti.Probability.rademacherMeasure μ)
    (a : ι → A) : Var[fun ω => ‖∑ i, ξ i ω • a i‖; μ] ≤ ‖∑ i, star (a i) * a i‖ :=
  variance_norm_sum_smul_le_of_rademacherMeasure hind hξ fun _ hg =>
    CStarAlgebra.sum_sq_apply_le hg a

end ProbabilityTheory
