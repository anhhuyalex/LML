/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.Convex.Subgradient.Image
import TauCeti.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Deriv
import LeanMachineLearning.ForMathlib.Probability.Concentration.OneSidedLipschitz

/-!
# Convex functions of independent bounded variables are sub-Gaussian

Let the coordinates be independent, with values in intervals `[a i, b i]`. A convex function of the
coordinates is sub-Gaussian about its mean, and the variance proxy is the essential supremum of
`∑ i, ((b i - a i) * g x i) ^ 2` for subgradients `g x`. For unit intervals this is the supremum of
the squared norm of the gradient. The number of variables does not enter.

`ProbabilityTheory.measureReal_le_abs_sub_integral_le_of_quasiconvexOn` is the corresponding tail
bound for quasiconvex functions, with a larger constant in the exponent.

## Main results

* `ProbabilityTheory.hasSubgaussianMGF_sub_integral_pi_of_sub_le_sum_mul`: for a function with
  subgradients on the box.
* `ConvexOn.hasSubgaussianMGF_sub_integral_pi`: for a differentiable convex function.
* `ConvexOn.hasSubgaussianMGF_sub_integral_pi_of_lipschitzWith`: for a convex function which is
  Lipschitz for the Euclidean norm.

## References

* R. van Handel, *Probability in High Dimension*, Corollary 4.23.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

public section

variable {ι : Type*} [Fintype ι] {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]
  {a b : ι → ℝ}

/-- **Concentration for functions with subgradients on a box** (van Handel, Corollary 4.23): if
`f x - f y ≤ ∑ i, g x i * (x i - y i)` for `y` in the box `[a, b]` which carries the product
measure, then `f` is sub-Gaussian with variance proxy any bound for
`∑ i, ((b i - a i) * g x i) ^ 2`. -/
theorem ProbabilityTheory.hasSubgaussianMGF_sub_integral_pi_of_sub_le_sum_mul
    (hP : ∀ i, ∀ᵐ t ∂P i, t ∈ Icc (a i) (b i)) {f : (ι → ℝ) → ℝ}
    (hf : AEMeasurable f (Measure.pi P)) {g : (ι → ℝ) → ι → ℝ}
    (hg : ∀ᵐ x ∂Measure.pi P, ∀ y ∈ Icc a b, f x - f y ≤ ∑ i, g x i * (x i - y i)) {v : ℝ≥0}
    (hv : ∀ᵐ x ∂Measure.pi P, ∑ i, ((b i - a i) * g x i) ^ 2 ≤ v) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂Measure.pi P) v (Measure.pi P) := by
  have hbox : ∀ᵐ x ∂Measure.pi P, x ∈ Icc a b := by
    filter_upwards [Measure.ae_pi_of_ae hP] with x hx
    exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩
  let π : (ι → ℝ) → ι → ℝ := fun y => a ⊔ (b ⊓ y)
  have hπ {x : ι → ℝ} (hx : x ∈ Icc a b) : π x = x := by
    simp only [π, inf_eq_right.2 hx.2, sup_eq_right.2 hx.1]
  have hae : f ∘ π =ᵐ[Measure.pi P] f := hbox.mono fun x hx => congrArg f (hπ hx)
  have key := hasSubgaussianMGF_sub_integral_pi (f := f ∘ π)
    (c := fun i x => |(b i - a i) * g x i|) (hf.congr hae.symm) ?_ (by simpa only [sq_abs] using hv)
  · rw [integral_congr_ae hae] at key
    exact key.congr (hae.mono fun x hx => by simp only [hx])
  filter_upwards [hbox, hg] with x hx hgx y
  have hab : a ≤ b := hx.1.trans hx.2
  have hy : π y ∈ Icc a b := ⟨le_sup_left, sup_le hab inf_le_left⟩
  rw [Function.comp_apply, Function.comp_apply, hπ hx]
  refine (hgx _ hy).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases h : x i = y i
  · have : π y i = x i := by
      rw [← congrFun (hπ hx) i]
      simp only [π, Pi.sup_apply, Pi.inf_apply, h]
    simp [this, h]
  rw [indicator_of_mem h, mul_comm, abs_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact (abs_sub_le_of_le_of_le (hx.1 i) (hx.2 i) (hy.1 i) (hy.2 i)).trans (le_abs_self _)

/-- **Concentration for differentiable convex functions** (van Handel, Corollary 4.23): under a
product probability measure on the box `[a, b]`, a convex function is sub-Gaussian with variance
proxy the essential supremum of `∑ i, ((b i - a i) * ∂ᵢ f x) ^ 2`. -/
theorem ConvexOn.hasSubgaussianMGF_sub_integral_pi
    (hP : ∀ i, ∀ᵐ t ∂P i, t ∈ Icc (a i) (b i)) {f : (ι → ℝ) → ℝ} (hconv : ConvexOn ℝ (Icc a b) f)
    (hf : AEMeasurable f (Measure.pi P)) {f' : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ}
    (hf' : ∀ᵐ x ∂Measure.pi P, HasFDerivWithinAt f (f' x) (Icc a b) x) {v : ℝ≥0}
    (hv : ∀ᵐ x ∂Measure.pi P, ∑ i, ((b i - a i) * f' x (Pi.basisFun ℝ ι i)) ^ 2 ≤ v) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂Measure.pi P) v (Measure.pi P) := by
  refine hasSubgaussianMGF_sub_integral_pi_of_sub_le_sum_mul hP hf ?_ hv
  filter_upwards [hf', Measure.ae_pi_of_ae hP] with x hx hbox y hy
  have h := hasSubgradientWithinAt_iff_le.1
    (hx.hasSubgradientWithinAt hconv ⟨fun i => (hbox i).1, fun i => (hbox i).2⟩) y hy
  have hsum : f' x (y - x) = ∑ i, (y - x) i * f' x (Pi.basisFun ℝ ι i) := by
    conv_lhs => rw [← (Pi.basisFun ℝ ι).sum_repr (y - x), map_sum]
    simp
  rw [hsum] at h
  have hneg : ∑ i, f' x (Pi.basisFun ℝ ι i) * (x i - y i) =
      -∑ i, (y - x) i * f' x (Pi.basisFun ℝ ι i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
  linarith

/-- **Concentration for convex Lipschitz functions**: under a product probability measure on
intervals of length at most `w`, a convex function which is `L`-Lipschitz for the Euclidean norm is
sub-Gaussian with variance proxy `(w * L) ^ 2`. -/
theorem ConvexOn.hasSubgaussianMGF_sub_integral_pi_of_lipschitzWith
    (hP : ∀ i, ∀ᵐ t ∂P i, t ∈ Icc (a i) (b i)) {w : ℝ≥0} (hw : ∀ i, b i - a i ≤ w)
    {f : EuclideanSpace ℝ ι → ℝ} (hconv : ConvexOn ℝ univ f) {L : ℝ≥0} (hL : LipschitzWith L f) :
    HasSubgaussianMGF (fun x => f (WithLp.toLp 2 x) - ∫ y, f (WithLp.toLp 2 y) ∂Measure.pi P)
      ((w * L) ^ 2) (Measure.pi P) := by
  choose u hu using fun x => hconv.exists_forall_add_inner_le isOpen_univ (mem_univ x)
  have hnorm (x : EuclideanSpace ℝ ι) : ‖u x‖ ≤ L := by
    have h1 := hu x (x + u x) (mem_univ _)
    have h2 := (le_abs_self _).trans (hL.norm_sub_le (x + u x) x)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
    rw [add_sub_cancel_left] at h2
    by_contra! h
    nlinarith [norm_nonneg (u x), L.coe_nonneg]
  refine hasSubgaussianMGF_sub_integral_pi_of_sub_le_sum_mul (g := fun x => u (WithLp.toLp 2 x)) hP
    (hL.continuous.measurable.comp (WithLp.measurable_toLp 2 _)).aemeasurable
    (.of_forall fun x y _ => ?_) ?_
  · have h := hu (WithLp.toLp 2 x) (WithLp.toLp 2 y) (mem_univ _)
    rw [PiLp.inner_apply] at h
    have hneg : ∑ i, u (WithLp.toLp 2 x) i * (x i - y i) =
        -∑ i, inner ℝ ((WithLp.toLp 2 y - WithLp.toLp 2 x) i) (u (WithLp.toLp 2 x) i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring
    rw [Function.comp_apply, Function.comp_apply]
    linarith
  filter_upwards [Measure.ae_pi_of_ae hP] with x hx
  calc ∑ i, ((b i - a i) * u (WithLp.toLp 2 x) i) ^ 2
      ≤ ∑ i, (w : ℝ) ^ 2 * u (WithLp.toLp 2 x) i ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (sub_nonneg.2 ((hx i).1.trans (hx i).2)) (hw i) 2) (sq_nonneg _)
    _ = (w : ℝ) ^ 2 * ‖u (WithLp.toLp 2 x)‖ ^ 2 := by
        rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
    _ ≤ ((w * L) ^ 2 : ℝ≥0) := by
        push_cast
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm _) 2)
          (sq_nonneg _)

end
