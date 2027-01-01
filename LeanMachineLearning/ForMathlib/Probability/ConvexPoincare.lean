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
# Poincaré inequalities for separately convex functions of independent variables

Let the independent coordinates have values in convex sets `K i` of bounded diameter, in arbitrary
normed spaces. If a function `f` which is convex in each variable drops when the coordinate `x i` is
replaced by a point of `K i`, the drop is at most the diameter of `K i` times the norm of the
partial derivative at `x`.
The one-sided Efron-Stein inequality turns this into a bound for the variance by the gradient. No
smoothness of the laws is needed. This fails without convexity, as the laws may have atoms.

For a Lipschitz function no derivative is used. Move all the coordinates, one after the other, each
by a small amount proportional to the drop which it causes. Convexity in the coordinate bounds the
total drop from below by the sum of the squares, up to an error of second order, and the Lipschitz
condition bounds it from above. Joint convexity is not needed.

## Main results

* `sum_mul_sub_update_le_of_convexOn_update`: weighted sums of the drops of a Lipschitz function
  that is convex in each variable.
* `sum_sq_max_sub_update_le_of_convexOn_update`: the squared drops add up to at most `(D L)²`.
* `ProbabilityTheory.memLp_and_variance_pi_le_of_convexOn_update`: `Var f ≤ (D L)²` for an
  `L`-Lipschitz function that is convex in each variable.
* `ProbabilityTheory.memLp_and_variance_pi_le_sum_integral_of_convexOn_update`: the convex Poincaré
  inequality `Var f ≤ ∑ i, (D i)² E ‖∂ᵢ f‖²`.
* `ProbabilityTheory.entropy_exp_pi_le_of_convexOn_update`: the modified logarithmic Sobolev
  inequality `Ent(exp (s f)) ≤ s² / 2 E[(∑ i, (D i ‖∂ᵢ f‖)²) exp (s f)]`.

The exponential moments with the same constant `(D L)²` are in the files
`Concentration/SeparatelyConvex.lean` (upper tail) and, for jointly convex functions of real
variables, `Concentration/ConvexLipschitz.lean` (both tails).

## References

* R. van Handel, *Probability in High Dimension*, Problems 2.5 and 3.15.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 3.17.
-/

open MeasureTheory ProbabilityTheory Function Set

public section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] {K : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ}

omit [DecidableEq ι] in
private theorem mul_sqrt_sum_sq {t : ℝ} (ht : 0 ≤ t) (a : ι → ℝ) :
    t * √(∑ i, a i ^ 2) = √(∑ i, (t * a i) ^ 2) := by
  simp only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

/-- **Moving the coordinates one after the other.** Move the coordinates in `s` by the fractions
`t * c i` towards `y i`. For small `t`, the function drops at least by the weighted sum of its drops
when only one coordinate is replaced, up to an error of the order `t ^ 2`. -/
private theorem apply_piecewise_le_of_convexOn_update
    (hf : ∀ x ∈ univ.pi K, ∀ i, ConvexOn ℝ (K i) fun u ↦ f (update x i u)) {L M t : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ x ∈ univ.pi K, ∀ z ∈ univ.pi K, f x - f z ≤ L * √(∑ i, ‖x i - z i‖ ^ 2))
    {x y : ∀ i, E i} (hx : x ∈ univ.pi K) (hy : y ∈ univ.pi K) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hM : √(∑ i, (c i * ‖x i - y i‖) ^ 2) ≤ M) (ht : 0 ≤ t) (htc : ∀ i, t * c i ≤ 1)
    (s : Finset ι) :
    s.piecewise (fun i ↦ x i + (t * c i) • (y i - x i)) x ∈ univ.pi K ∧
      f (s.piecewise (fun i ↦ x i + (t * c i) • (y i - x i)) x) ≤
        f x - t * ∑ i ∈ s, c i * (f x - f (update x i (y i))) +
          2 * L * M * t ^ 2 * ∑ i ∈ s, c i := by
  have hup {z w : ∀ i, E i} (hz : z ∈ univ.pi K) (hw : w ∈ univ.pi K) (i : ι) :
      update z i (w i) ∈ univ.pi K := (update_mem_pi_iff_of_mem hz).2 fun _ ↦ hw i (mem_univ i)
  set w : ∀ i, E i := fun i ↦ x i + (t * c i) • (y i - x i) with hw
  have hwK : w ∈ univ.pi K := fun i _ ↦ (hf x hx i).1.add_smul_sub_mem (hx i (mem_univ i))
    (hy i (mem_univ i)) ⟨mul_nonneg ht (hc i), htc i⟩
  -- points that differ by at most the moves are close
  have hclose {z z' : ∀ i, E i} (hz : z ∈ univ.pi K) (hz' : z' ∈ univ.pi K)
      (h : ∀ i, ‖z i - z' i‖ ≤ ‖x i - w i‖) : f z - f z' ≤ L * (t * M) := by
    refine (hL z hz z' hz').trans (mul_le_mul_of_nonneg_left ?_ hL0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hM ht)
    rw [mul_sqrt_sum_sq ht]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    refine pow_le_pow_left₀ (norm_nonneg _) ((h i).trans_eq ?_) 2
    simp only [hw, sub_add_cancel_left, norm_neg, norm_smul, norm_sub_rev (y i), mul_assoc,
      Real.norm_of_nonneg ht, Real.norm_of_nonneg (hc i), norm_mul]
  have hpw (s : Finset ι) (i : ι) : ‖x i - s.piecewise w x i‖ ≤ ‖x i - w i‖ := by
    by_cases h : i ∈ s <;> simp [h]
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert j s hj ih =>
    set z := s.piecewise w x with hz
    have hzj : z j = x j := by simp [hz, hj]
    rw [Finset.piecewise_insert]
    refine ⟨hup ih.1 hwK j, ?_⟩
    have hconv := (hf z ih.1 j).2 (hx j (mem_univ j)) (hy j (mem_univ j))
      (sub_nonneg.2 (htc j)) (mul_nonneg ht (hc j)) (sub_add_cancel 1 (t * c j))
    have hwj : (1 - t * c j) • z j + (t * c j) • y j = w j := by
      simp only [hw, hzj]
      module
    simp only [hwj, ← hzj, update_eq_self, smul_eq_mul] at hconv
    have h0 := hclose hx ih.1 (hpw s)
    have h1 := hclose (hup ih.1 hy j) (hup hx hy j) fun i ↦ by
      by_cases h : i = j
      · subst h
        simp
      · simpa [h, norm_sub_rev] using hpw s i
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h0 h1) (mul_nonneg ht (hc j)), ih.2, hconv]

/-- **The drops of a Lipschitz function that is convex in each variable.** Let `f` be convex in each
variable on a product of sets `K i` and `L`-Lipschitz there for the Euclidean combination of the
norms. The drops of `f`, if one coordinate `x i` at a time is replaced by `y i`, satisfy
`∑ i, c i * (f x - f (update x i (y i))) ≤ L * (∑ i, (c i * ‖x i - y i‖) ^ 2) ^ (1 / 2)` for
nonnegative weights `c`. -/
theorem sum_mul_sub_update_le_of_convexOn_update
    (hf : ∀ x ∈ univ.pi K, ∀ i, ConvexOn ℝ (K i) fun u ↦ f (update x i u)) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ univ.pi K, ∀ z ∈ univ.pi K, f x - f z ≤ L * √(∑ i, ‖x i - z i‖ ^ 2))
    {x y : ∀ i, E i} (hx : x ∈ univ.pi K) (hy : y ∈ univ.pi K) {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) :
    ∑ i, c i * (f x - f (update x i (y i))) ≤ L * √(∑ i, (c i * ‖x i - y i‖) ^ 2) := by
  set M := √(∑ i, (c i * ‖x i - y i‖) ^ 2) with hM
  set S := ∑ i, c i * (f x - f (update x i (y i))) with hS
  have hsmall : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), S ≤ L * M + 2 * L * M * t * ∑ i, c i := by
    have h1 : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0), ∀ i, t * c i ≤ 1 := by
      refine Filter.eventually_all.2 fun i ↦ Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      have h : Filter.Tendsto (fun t : ℝ ↦ t * c i) (nhds 0) (nhds (0 * c i)) :=
        (Continuous.tendsto (by fun_prop) 0)
      exact h.eventually_le_const (by simp)
    filter_upwards [h1, self_mem_nhdsWithin] with t htc ht
    have ht0 : 0 < t := ht
    obtain ⟨hzK, hz⟩ := apply_piecewise_le_of_convexOn_update hf hL0 hL hx hy hc hM.ge ht0.le htc
      Finset.univ
    rw [Finset.piecewise_univ] at hzK hz
    have h2 := hL x hx _ hzK
    have h3 : √(∑ i, ‖x i - (x i + (t * c i) • (y i - x i))‖ ^ 2) = t * M := by
      rw [hM, mul_sqrt_sum_sq ht0.le]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [sub_add_cancel_left, norm_neg, norm_smul, norm_sub_rev (y i),
        Real.norm_of_nonneg (mul_nonneg ht0.le (hc i))]
      ring
    rw [h3] at h2
    refine le_of_mul_le_mul_left ?_ ht0
    linarith
  have hlim : Filter.Tendsto (fun t : ℝ ↦ L * M + 2 * L * M * t * ∑ i, c i)
      (nhdsWithin 0 (Ioi 0)) (nhds (L * M + 2 * L * M * 0 * ∑ i, c i)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  simpa using ge_of_tendsto hlim hsmall

/-- **The squared drops of a Lipschitz function that is convex in each variable.** Under the
assumptions of `sum_mul_sub_update_le_of_convexOn_update`, let `‖x i - y i‖ ≤ D` for all `i`. The
sum of the squares of the drops of `f` is at most `(D L)²`, for any number of coordinates. -/
theorem sum_sq_max_sub_update_le_of_convexOn_update
    (hf : ∀ x ∈ univ.pi K, ∀ i, ConvexOn ℝ (K i) fun u ↦ f (update x i u)) {L D : ℝ} (hL0 : 0 ≤ L)
    (hD0 : 0 ≤ D)
    (hL : ∀ x ∈ univ.pi K, ∀ z ∈ univ.pi K, f x - f z ≤ L * √(∑ i, ‖x i - z i‖ ^ 2))
    {x y : ∀ i, E i} (hx : x ∈ univ.pi K) (hy : y ∈ univ.pi K) (hD : ∀ i, ‖x i - y i‖ ≤ D) :
    ∑ i, max (f x - f (update x i (y i))) 0 ^ 2 ≤ (D * L) ^ 2 := by
  set d : ι → ℝ := fun i ↦ max (f x - f (update x i (y i))) 0 with hd
  have hd0 (i : ι) : 0 ≤ d i := le_max_right _ _
  have h1 : ∑ i, d i * (f x - f (update x i (y i))) = ∑ i, d i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total (f x - f (update x i (y i))) 0 with h | h
    · simp [hd, max_eq_right h]
    · simp only [hd, max_eq_left h, sq]
  have h2 : √(∑ i, (d i * ‖x i - y i‖) ^ 2) ≤ D * √(∑ i, d i ^ 2) := by
    rw [mul_sqrt_sum_sq hD0]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [mul_comm]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hD i) (hd0 i)) 2
  have h3 := (h1.ge.trans (sum_mul_sub_update_le_of_convexOn_update hf hL0 hL hx hy hd0)).trans
    (mul_le_mul_of_nonneg_left h2 hL0)
  have hS0 : 0 ≤ ∑ i, d i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  refine (Real.sqrt_le_left (by positivity)).1 ?_
  rcases hS0.eq_or_lt with h | h
  · rw [← h, Real.sqrt_zero]
    positivity
  · refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.2 h)
    rw [Real.mul_self_sqrt hS0]
    linarith

variable [∀ i, MeasurableSpace (E i)] {P : ∀ i, Measure (E i)} [∀ i, IsProbabilityMeasure (P i)]

/-- **The variance of a Lipschitz function that is convex in each variable.** Let the independent
coordinates have values in sets `K i` of diameter at most `D`, in arbitrary normed spaces. If `f` is
convex in each variable on the product of these sets and `L`-Lipschitz there for the Euclidean
combination of the norms, then `Var f ≤ (D L)²`. The number of coordinates does not enter. -/
theorem ProbabilityTheory.memLp_and_variance_pi_le_of_convexOn_update
    (hf : ∀ x ∈ univ.pi K, ∀ i, ConvexOn ℝ (K i) fun u ↦ f (update x i u)) (hfm : Measurable f)
    (hP : ∀ i, ∀ᵐ t ∂P i, t ∈ K i) {L D : ℝ} (hL0 : 0 ≤ L) (hD0 : 0 ≤ D)
    (hL : ∀ x ∈ univ.pi K, ∀ z ∈ univ.pi K, f x - f z ≤ L * √(∑ i, ‖x i - z i‖ ^ 2))
    (hD : ∀ i, ∀ s ∈ K i, ∀ t ∈ K i, ‖s - t‖ ≤ D) :
    MemLp f 2 (Measure.pi P) ∧ Var[f; Measure.pi P] ≤ (D * L) ^ 2 := by
  have hbox : ∀ᵐ x ∂Measure.pi P, x ∈ univ.pi K :=
    (Measure.ae_pi_of_ae hP).mono fun x hx i _ ↦ hx i
  have h := memLp_and_variance_pi_le_integral_of_sum_sq_max_le (V := fun _ ↦ (D * L) ^ 2) hfm
    (integrable_const _) (hbox.mono fun x hx ↦ hbox.mono fun y hy ↦
      sum_sq_max_sub_update_le_of_convexOn_update hf hL0 hD0 hL hx hy fun i ↦
        hD i _ (hx i (mem_univ i)) _ (hy i (mem_univ i)))
  simpa using h

omit [Fintype ι] [∀ i, MeasurableSpace (E i)] in
/-- The drop of a function which is convex in one variable, in terms of its partial derivative. -/
private theorem max_sub_update_le_of_hasFDerivWithinAt {i : ι} {x : ∀ i, E i} {y : E i} {D : ℝ}
    (hf : ConvexOn ℝ (K i) fun t ↦ f (update x i t)) (hx : x i ∈ K i) (hy : y ∈ K i)
    {f' : E i →L[ℝ] ℝ} (hf' : HasFDerivWithinAt (fun t ↦ f (update x i t)) f' (K i) (x i))
    (hD : ‖x i - y‖ ≤ D) : max (f x - f (update x i y)) 0 ≤ D * ‖f'‖ := by
  refine max_le ?_ (mul_nonneg ((norm_nonneg _).trans hD) (norm_nonneg _))
  have h := hasSubgradientWithinAt_iff_le.1 (hf'.hasSubgradientWithinAt hf hx) _ hy
  rw [← neg_sub (x i) y, map_neg, update_eq_self] at h
  have h2 := f'.le_opNorm_of_le hD
  rw [Real.norm_eq_abs] at h2
  linarith [le_abs_self (f' (x i - y))]

/-- **The convex Poincaré inequality.** Let the independent coordinates have values in sets `K i` of
diameter at most `D i`, in arbitrary normed spaces. Let `f` be convex in each variable separately
and have partial derivatives almost everywhere. If these are square integrable, then `f` is square
integrable and `Var f ≤ ∑ i, D i ^ 2 * E ‖∂ᵢ f‖²`. -/
theorem ProbabilityTheory.memLp_and_variance_pi_le_sum_integral_of_convexOn_update
    (hf : ∀ᵐ x ∂Measure.pi P, ∀ i, ConvexOn ℝ (K i) fun t ↦ f (update x i t))
    (hfm : Measurable f) (hP : ∀ i, ∀ᵐ t ∂P i, t ∈ K i) {D : ι → ℝ}
    (hD : ∀ i, ∀ s ∈ K i, ∀ t ∈ K i, ‖s - t‖ ≤ D i) {f' : ∀ i, (∀ i, E i) → E i →L[ℝ] ℝ}
    (hf' : ∀ᵐ x ∂Measure.pi P, ∀ i,
      HasFDerivWithinAt (fun t ↦ f (update x i t)) (f' i x) (K i) (x i))
    (hi : ∀ i, Integrable (fun x ↦ ‖f' i x‖ ^ 2) (Measure.pi P)) :
    MemLp f 2 (Measure.pi P) ∧
      Var[f; Measure.pi P] ≤ ∑ i, D i ^ 2 * ∫ x, ‖f' i x‖ ^ 2 ∂Measure.pi P := by
  have hbox : ∀ᵐ x ∂Measure.pi P, ∀ i, x i ∈ K i := Measure.ae_pi_of_ae hP
  have hi' (i : ι) : Integrable (fun x ↦ (D i * ‖f' i x‖) ^ 2) (Measure.pi P) := by
    simpa only [mul_pow] using (hi i).const_mul (D i ^ 2)
  have h := memLp_and_variance_pi_le_integral_of_sum_sq_max_le hfm
    (integrable_finsetSum Finset.univ fun i _ ↦ hi' i) ?_
  · refine ⟨h.1, h.2.trans_eq ?_⟩
    rw [integral_finsetSum _ fun i _ ↦ hi' i]
    simp only [mul_pow, integral_const_mul]
  · filter_upwards [hbox, hf, hf'] with x hx hxc hx'
    filter_upwards [hbox] with y hy
    exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (le_max_right _ _)
      (max_sub_update_le_of_hasFDerivWithinAt (hxc i) (hx i) (hy i) (hx' i)
        (hD i _ (hx i) _ (hy i))) 2

/-- **The modified logarithmic Sobolev inequality for convex functions.** In the setting of
`ProbabilityTheory.memLp_and_variance_pi_le_sum_integral_of_convexOn_update`,
`Ent(exp (s f)) ≤ s² / 2 E[(∑ i, (D i ‖∂ᵢ f‖)²) exp (s f)]` for `s ≥ 0`. -/
theorem ProbabilityTheory.entropy_exp_pi_le_of_convexOn_update
    (hf : ∀ᵐ x ∂Measure.pi P, ∀ i, ConvexOn ℝ (K i) fun t ↦ f (update x i t))
    (hfm : Measurable f) (hP : ∀ i, ∀ᵐ t ∂P i, t ∈ K i) {D : ι → ℝ}
    (hD : ∀ i, ∀ s ∈ K i, ∀ t ∈ K i, ‖s - t‖ ≤ D i) {f' : ∀ i, (∀ i, E i) → E i →L[ℝ] ℝ}
    (hf' : ∀ᵐ x ∂Measure.pi P, ∀ i,
      HasFDerivWithinAt (fun t ↦ f (update x i t)) (f' i x) (K i) (x i)) {s : ℝ} (hs : 0 ≤ s)
    (hfe : Integrable (fun x ↦ f x * Real.exp (s * f x)) (Measure.pi P))
    (hfe' : Integrable (fun x ↦ (∑ i, (D i * ‖f' i x‖) ^ 2) * Real.exp (s * f x))
      (Measure.pi P)) :
    (Measure.pi P).entropy (fun x ↦ Real.exp (s * f x)) ≤
      s ^ 2 / 2 * ∫ x, (∑ i, (D i * ‖f' i x‖) ^ 2) * Real.exp (s * f x) ∂Measure.pi P := by
  have hbox : ∀ᵐ x ∂Measure.pi P, ∀ i, x i ∈ K i := Measure.ae_pi_of_ae hP
  refine entropy_exp_pi_le_of_sum_sq_max_le hfm hs hfe hfe' ?_
  filter_upwards [hbox, hf, hf'] with x hx hxc hx'
  filter_upwards [hbox] with y hy
  exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (le_max_right _ _)
    (max_sub_update_le_of_hasFDerivWithinAt (hxc i) (hx i) (hy i) (hx' i)
      (hD i _ (hx i) _ (hy i))) 2
