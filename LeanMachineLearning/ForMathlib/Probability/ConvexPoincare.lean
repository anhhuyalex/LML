/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.Deriv
import LeanMachineLearning.ForMathlib.Probability.OneSidedEfronStein
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Poincaré inequalities for convex functions of independent variables

Let the independent coordinates have values in convex sets `K i` of bounded diameter, in arbitrary
normed spaces. If a convex function `f` drops when the coordinate `x i` is replaced by a point of
`K i`, the drop is at most the diameter of `K i` times the norm of the partial derivative at `x`.
The one-sided Efron-Stein inequality turns this into a bound for the variance by the gradient. No
smoothness of the laws is needed. This fails without convexity, as the laws may have atoms.

For a Lipschitz function no derivative is used. Move all the coordinates at once, each by an amount
proportional to the drop which it causes. Convexity bounds the total drop from below by the sum of
the squares, and the Lipschitz condition bounds it from above.

## Main results

* `ConvexOn.sum_mul_sub_update_le`: the drop of a convex function if all coordinates are moved.
* `ConvexOn.sum_sq_max_sub_update_le`: the squared drops of a convex Lipschitz function add up to at
  most `(D L)²`.
* `ConvexOn.memLp_and_variance_pi_le`: `Var f ≤ (D L)²` for a convex `L`-Lipschitz function.
* `ConvexOn.memLp_and_variance_pi_le_sum_integral`: the convex Poincaré inequality
  `Var f ≤ ∑ i, (D i)² E ‖∂ᵢ f‖²`.
* `ConvexOn.entropy_exp_pi_le`: the modified logarithmic Sobolev inequality
  `Ent(exp (s f)) ≤ s² E[(∑ i, (D i ‖∂ᵢ f‖)²) exp (s f)]`.

For real coordinates, `ConvexOn.hasSubgaussianMGF_sub_integral_pi_of_lipschitzWith` gives a
sub-Gaussian bound with the same constant `(D L)²`.

## References

* R. van Handel, *Probability in High Dimension*, Problems 2.5 and 3.15.
-/

open MeasureTheory ProbabilityTheory Function Set

public section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] {K : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}

/-- **Moving all coordinates at once.** Let `f` be convex on a product of sets `K i` and let `c` be
nonnegative weights with sum at most `1`. Move each coordinate `x i` by the fraction `c i` towards
`y i`. The new point is in the product, and `f` drops at least by the weighted sum of its drops when
only one coordinate is replaced. -/
theorem ConvexOn.sum_mul_sub_update_le (hf : ConvexOn ℝ (univ.pi K) f) {x y : ∀ i, E i}
    (hx : x ∈ univ.pi K) (hy : y ∈ univ.pi K) {c : ι → ℝ} (hc0 : ∀ i, 0 ≤ c i)
    (hc1 : ∑ i, c i ≤ 1) :
    (fun i ↦ x i + c i • (y i - x i)) ∈ univ.pi K ∧
      ∑ i, c i * (f x - f (update x i (y i))) ≤ f x - f fun i ↦ x i + c i • (y i - x i) := by
  set z : ∀ i, E i := fun i ↦ x i + c i • (y i - x i) with hz
  have hup (i : ι) : update x i (y i) ∈ univ.pi K := fun j _ ↦ by
    by_cases h : j = i
    · subst h
      simpa using hy j (mem_univ j)
    · simpa [h] using hx j (mem_univ j)
  have hzc : z = (1 - ∑ i, c i) • x + ∑ i, c i • update x i (y i) := by
    funext j
    have h1 : ∑ i, c i • update x i (y i) j = (∑ i, c i) • x j + c j • (y j - x j) := by
      rw [Finset.sum_smul, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
        Fintype.sum_eq_single j fun i hij ↦ by simp [update_of_ne hij.symm]]
      simp [smul_sub]
    simp only [hz, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, h1]
    module
  have hsum : 1 - ∑ i, c i + ∑ i, c i = 1 := by ring
  constructor
  · rw [hzc]
    have h := hf.1.sum_mem (t := (Finset.univ : Finset (Option ι)))
      (w := fun o ↦ o.elim (1 - ∑ i, c i) c) (z := fun o ↦ o.elim x fun i ↦ update x i (y i))
      ?_ ?_ ?_
    · simpa [Fintype.sum_option] using h
    · rintro (_ | i) _
      exacts [sub_nonneg.2 hc1, hc0 i]
    · simp [Fintype.sum_option]
    · rintro (_ | i) _
      exacts [hx, hup i]
  · have hJ : f z ≤ (1 - ∑ i, c i) * f x + ∑ i, c i * f (update x i (y i)) := by
      rw [hzc]
      exact hf.map_add_sum_le (fun i _ ↦ hc0 i) hsum (fun i _ ↦ hup i) (sub_nonneg.2 hc1) hx
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linarith

/-- **The squared drops of a convex Lipschitz function.** Let `f` be convex on a product of sets
`K i` and `L`-Lipschitz there for the Euclidean combination of the norms. Replace the coordinate
`x i` by a point `y i` at distance at most `D`, for one coordinate at a time. The sum of the squares
of the drops of `f` is at most `(D L)²`, for any number of coordinates. -/
theorem ConvexOn.sum_sq_max_sub_update_le (hf : ConvexOn ℝ (univ.pi K) f) {L D : ℝ} (hL0 : 0 ≤ L)
    (hD0 : 0 ≤ D) {x y : ∀ i, E i} (hx : x ∈ univ.pi K) (hy : y ∈ univ.pi K)
    (hL : ∀ z ∈ univ.pi K, f x - f z ≤ L * √(∑ i, ‖x i - z i‖ ^ 2))
    (hD : ∀ i, ‖x i - y i‖ ≤ D) :
    ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ (D * L) ^ 2 := by
  set d : ι → ℝ := fun i ↦ max (f x - f (update x i (y i))) 0 with hd
  set S := ∑ i, d i ^ 2 with hS
  have hd0 (i : ι) : 0 ≤ d i := le_max_right _ _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hT0 : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ ↦ hd0 i
  set t := (1 + ∑ i, d i)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have htd (i : ι) : 0 ≤ t * d i := mul_nonneg ht0.le (hd0 i)
  -- Move from `x` in all coordinates at once, by the fractions `t * d i`.
  obtain ⟨hzK, hdrop⟩ := hf.sum_mul_sub_update_le hx hy htd (by
    rw [← Finset.mul_sum, ht, inv_mul_le_iff₀ (by positivity)]
    linarith)
  have h1 : ∑ i, t * d i * (f x - f (update x i (y i))) = t * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (f x - f (update x i (y i))) 0 with h | h
    · simp [hd, max_eq_right h]
    · simp only [hd, max_eq_left h]
      ring
  have hnorm : √(∑ i, ‖x i - (x i + (t * d i) • (y i - x i))‖ ^ 2) ≤ t * D * √S := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hS0, hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show x i - (x i + (t * d i) • (y i - x i)) = (t * d i) • (x i - y i) by module, norm_smul,
      Real.norm_of_nonneg (htd i)]
    rw [← mul_pow, show t * D * d i = t * d i * D by ring]
    exact pow_le_pow_left₀ (mul_nonneg (htd i) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hD i) (htd i)) 2
  have h2 : S ≤ D * L * √S := by
    have h3 := hdrop.trans ((hL _ hzK).trans (mul_le_mul_of_nonneg_left hnorm hL0))
    refine le_of_mul_le_mul_left ?_ ht0
    linarith
  refine (Real.sqrt_le_left (by positivity)).1 ?_
  rcases hS0.eq_or_lt with h | h
  · rw [← h, Real.sqrt_zero]
    positivity
  · refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 h)
    rwa [Real.mul_self_sqrt hS0]

variable [∀ i, MeasurableSpace (E i)] {P : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (P i)]

omit [DecidableEq ι] in
/-- **The variance of a convex Lipschitz function.** Let the independent coordinates have values in
convex sets `K i` of diameter at most `D`, in arbitrary normed spaces. If `f` is convex on the
product of these sets and `L`-Lipschitz there for the Euclidean combination of the norms, then
`Var f ≤ (D L)²`. The number of coordinates does not enter. -/
theorem ConvexOn.memLp_and_variance_pi_le (hf : ConvexOn ℝ (univ.pi K) f) (hfm : Measurable f)
    (hP : ∀ i, ∀ᵐ t ∂P i, t ∈ K i) {L D : ℝ} (hL0 : 0 ≤ L) (hD0 : 0 ≤ D)
    (hL : ∀ x ∈ univ.pi K, ∀ z ∈ univ.pi K, f x - f z ≤ L * √(∑ i, ‖x i - z i‖ ^ 2))
    (hD : ∀ i, ∀ s ∈ K i, ∀ t ∈ K i, ‖s - t‖ ≤ D) :
    MemLp f 2 (Measure.pi P) ∧ Var[f; Measure.pi P] ≤ (D * L) ^ 2 := by
  classical
  have hbox : ∀ᵐ x ∂Measure.pi P, x ∈ univ.pi K :=
    (Measure.ae_pi_of_ae hP).mono fun x hx i _ ↦ hx i
  have h := memLp_and_variance_pi_le_integral_of_sum_sq_max_le (V := fun _ ↦ (D * L) ^ 2) hfm
    (integrable_const _) (hbox.mono fun x hx ↦ hbox.mono fun y hy ↦
      hf.sum_sq_max_sub_update_le hL0 hD0 hx hy (hL x hx) fun i ↦
        hD i _ (hx i (mem_univ i)) _ (hy i (mem_univ i)))
  simpa using h

omit [∀ i, MeasurableSpace (E i)] in
/-- The squared drops of a differentiable convex function in terms of its partial derivatives. -/
private theorem ConvexOn.sum_sq_max_sub_update_le_of_hasFDerivWithinAt
    (hf : ConvexOn ℝ (univ.pi K) f) {D : ι → ℝ} {x y : ∀ i, E i} (hx : x ∈ univ.pi K)
    (hy : y ∈ univ.pi K) {f' : (∀ i, E i) →L[ℝ] ℝ} (hf' : HasFDerivWithinAt f f' (univ.pi K) x)
    (hD : ∀ i, ‖x i - y i‖ ≤ D i) :
    ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤
      ∑ i, (D i * ‖f'.comp (ContinuousLinearMap.single ℝ E i)‖) ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2
  · have hup : update x i (y i) ∈ univ.pi K := fun j _ ↦ by
      by_cases h : j = i
      · subst h
        simpa using hy j (mem_univ j)
      · simpa [h] using hx j (mem_univ j)
    have h := hasSubgradientWithinAt_iff_le.1 (hf'.hasSubgradientWithinAt hf hx) _ hup
    have h1 : update x i (y i) - x = -ContinuousLinearMap.single ℝ E i (x i - y i) := by
      funext j
      by_cases h : j = i
      · subst h
        simp
      · simp [h]
    rw [h1, map_neg] at h
    have h2 := (f'.comp (ContinuousLinearMap.single ℝ E i)).le_opNorm_of_le (hD i)
    rw [ContinuousLinearMap.comp_apply, Real.norm_eq_abs] at h2
    linarith [le_abs_self (f' (ContinuousLinearMap.single ℝ E i (x i - y i)))]
  · exact mul_nonneg ((norm_nonneg _).trans (hD i)) (norm_nonneg _)

/-- **The convex Poincaré inequality.** Let the independent coordinates have values in sets `K i` of
diameter at most `D i`, in arbitrary normed spaces, and let `f` be convex on the product and almost
everywhere differentiable within it. If the partial derivatives are square integrable, then `f` is
square integrable and `Var f ≤ ∑ i, D i ^ 2 * E ‖∂ᵢ f‖²`. -/
theorem ConvexOn.memLp_and_variance_pi_le_sum_integral (hf : ConvexOn ℝ (univ.pi K) f)
    (hfm : Measurable f) (hP : ∀ i, ∀ᵐ t ∂P i, t ∈ K i) {D : ι → ℝ}
    (hD : ∀ i, ∀ s ∈ K i, ∀ t ∈ K i, ‖s - t‖ ≤ D i) {f' : (∀ i, E i) → (∀ i, E i) →L[ℝ] ℝ}
    (hf' : ∀ᵐ x ∂Measure.pi P, HasFDerivWithinAt f (f' x) (univ.pi K) x)
    (hi : ∀ i, Integrable (fun x ↦ ‖(f' x).comp (ContinuousLinearMap.single ℝ E i)‖ ^ 2)
      (Measure.pi P)) :
    MemLp f 2 (Measure.pi P) ∧ Var[f; Measure.pi P] ≤
      ∑ i, D i ^ 2 * ∫ x, ‖(f' x).comp (ContinuousLinearMap.single ℝ E i)‖ ^ 2 ∂Measure.pi P := by
  have hbox : ∀ᵐ x ∂Measure.pi P, x ∈ univ.pi K :=
    (Measure.ae_pi_of_ae hP).mono fun x hx i _ ↦ hx i
  have hi' (i : ι) : Integrable
      (fun x ↦ (D i * ‖(f' x).comp (ContinuousLinearMap.single ℝ E i)‖) ^ 2) (Measure.pi P) := by
    simpa only [mul_pow] using (hi i).const_mul (D i ^ 2)
  have h := memLp_and_variance_pi_le_integral_of_sum_sq_max_le hfm
    (integrable_finsetSum Finset.univ fun i _ ↦ hi' i) ?_
  · refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ hi' i]
    simp only [mul_pow, integral_const_mul]
  · filter_upwards [hbox, hf'] with x hx hx'
    filter_upwards [hbox] with y hy
    exact hf.sum_sq_max_sub_update_le_of_hasFDerivWithinAt hx hy hx' fun i ↦
      hD i _ (hx i (mem_univ i)) _ (hy i (mem_univ i))

/-- **The modified logarithmic Sobolev inequality for convex functions.** In the setting of
`ConvexOn.memLp_and_variance_pi_le_sum_integral`,
`Ent(exp (s f)) ≤ s² E[(∑ i, (D i ‖∂ᵢ f‖)²) exp (s f)]` for `s ≥ 0`. -/
theorem ConvexOn.entropy_exp_pi_le (hf : ConvexOn ℝ (univ.pi K) f) (hfm : Measurable f)
    (hP : ∀ i, ∀ᵐ t ∂P i, t ∈ K i) {D : ι → ℝ}
    (hD : ∀ i, ∀ s ∈ K i, ∀ t ∈ K i, ‖s - t‖ ≤ D i) {f' : (∀ i, E i) → (∀ i, E i) →L[ℝ] ℝ}
    (hf' : ∀ᵐ x ∂Measure.pi P, HasFDerivWithinAt f (f' x) (univ.pi K) x) {s : ℝ} (hs : 0 ≤ s)
    (hfe : Integrable (fun x ↦ f x * Real.exp (s * f x)) (Measure.pi P))
    (hfe' : Integrable (fun x ↦
      (∑ i, (D i * ‖(f' x).comp (ContinuousLinearMap.single ℝ E i)‖) ^ 2) * Real.exp (s * f x))
      (Measure.pi P)) :
    (Measure.pi P).entropy (fun x ↦ Real.exp (s * f x)) ≤
      s ^ 2 * ∫ x, (∑ i, (D i * ‖(f' x).comp (ContinuousLinearMap.single ℝ E i)‖) ^ 2) *
        Real.exp (s * f x) ∂Measure.pi P := by
  have hbox : ∀ᵐ x ∂Measure.pi P, x ∈ univ.pi K :=
    (Measure.ae_pi_of_ae hP).mono fun x hx i _ ↦ hx i
  refine entropy_exp_pi_le_of_sum_sq_max_le hfm hs hfe hfe' ?_
  filter_upwards [hbox, hf'] with x hx hx'
  filter_upwards [hbox] with y hy
  exact hf.sum_sq_max_sub_update_le_of_hasFDerivWithinAt hx hy hx' fun i ↦
    hD i _ (hx i (mem_univ i)) _ (hy i (mem_univ i))
