/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegralExp
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.SplitDifference
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
public import LeanMachineLearning.ForMathlib.Probability.Moments.CGFConvex
public import LeanMachineLearning.ForMathlib.Probability.Moments.EVarianceLowerSemicontinuity
public import LeanMachineLearning.ForMathlib.Probability.Moments.TiltedMeanVariance

/-!
# Growth of the logarithm of the exponential integral of a random linear form

Let `G` be a probability measure on a set `T`, let `a : T → ℝ^ι` be bounded, and let `y` be a random
vector with independent bounded coordinates of mean `0`. The mean of
`F s = log ∫ exp (s (a t ⬝ᵥ y)) dG` is at least of order `s ^ 2`, if two independent vectors `a t`,
`a t'` are rarely close. The distance of two vectors is measured after a truncation of the
coordinates at a level of order `1 / s`. No bound for the size of a single coordinate of `a t` is
needed.

The derivative of the mean of `F` is the sum over `i` of the means of `y i ⟨a i⟩`, where `⟨·⟩` is
the mean for the tilted measure. If one coordinate `y i` changes, the tilted measure gets a density
proportional to `exp (c (a t i))`. By `ProbabilityTheory.sq_div_three_mul_variance_comp_le` the
mean `⟨a i⟩` moves by at least the variance of the truncated coordinate.

## Main results

* `ProbabilityTheory.mul_integral_le_integral_mul_of_mul_sq_sub_le`: a lower bound for
  `𝔼 [x φ x]` for a function `φ` that grows;
* `ProbabilityTheory.sum_integral_variance_le_integral_tilted_dotProduct`: the lower bound for the
  mean of `⟨a ⬝ᵥ y⟩` by the variances of the truncated coordinates;
* `ProbabilityTheory.mul_sq_le_integral_log_integral_exp_dotProduct`: the lower bound for the mean
  of `F s`.
-/

public section

open MeasureTheory Set Function
open scoped Matrix

/-- The Cauchy-Schwarz inequality for the dot product of real vectors. -/
theorem Real.abs_dotProduct_le_sqrt_mul_sqrt {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    |x ⬝ᵥ y| ≤ √(x ⬝ᵥ x) * √(y ⬝ᵥ y) := by
  have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [← Real.sqrt_mul hx]
  refine Real.abs_le_sqrt ?_
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

/-- A linear form is bounded on a bounded set of vectors. -/
theorem Real.abs_dotProduct_le_sqrt_mul_of_dotProduct_self_le {ι : Type*} [Fintype ι]
    {x : ι → ℝ} {d : ℝ} (hx : x ⬝ᵥ x ≤ d) (y : ι → ℝ) : |x ⬝ᵥ y| ≤ √d * √(y ⬝ᵥ y) :=
  (Real.abs_dotProduct_le_sqrt_mul_sqrt x y).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg _))

/-- A coordinate of a vector is bounded by the length of the vector. -/
theorem Real.abs_apply_le_sqrt_of_dotProduct_self_le {ι : Type*} [Fintype ι] {x : ι → ℝ} {d : ℝ}
    (hx : x ⬝ᵥ x ≤ d) (i : ι) : |x i| ≤ √d :=
  Real.abs_le_sqrt ((sq (x i)).trans_le ((Finset.single_le_sum (f := fun j => x j * x j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans hx))

namespace ProbabilityTheory

/-! ### One coordinate -/

/-- **A growing function has a positive correlation with a centered variable.** Let `x` have mean
`0`, and let `(x - y) (φ x - φ y) ≥ C (x - y) ^ 2 V x`, where `V ≥ 0`. Then
`𝔼 [x φ x] ≥ (C / 2) 𝔼 [x ^ 2] 𝔼 [V x]`.

For an independent copy `y` of `x`, the left side is half of the mean of `(x - y) (φ x - φ y)`. For
fixed `x` the mean of `(x - y) ^ 2` over `y` is `x ^ 2 + 𝔼 [y ^ 2] ≥ 𝔼 [y ^ 2]`. The order matters,
because `V x` depends on `x`: the two factors `(x - y) ^ 2` and `V x` are not independent. -/
theorem mul_integral_le_integral_mul_of_mul_sq_sub_le {κ : Measure ℝ} [IsProbabilityMeasure κ]
    {φ V : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hκ : MemLp id 2 κ) (h0 : ∫ x, x ∂κ = 0)
    (hφ : Integrable φ κ) (hφ' : Integrable (fun x => x * φ x) κ) (hV : Integrable V κ)
    (hV0 : ∀ x, 0 ≤ V x)
    (h : ∀ᵐ x ∂κ, ∀ᵐ y ∂κ, C * (x - y) ^ 2 * V x ≤ (x - y) * (φ x - φ y)) :
    C / 2 * (∫ x, x ^ 2 ∂κ) * ∫ x, V x ∂κ ≤ ∫ x, x * φ x ∂κ := by
  have h1 : Integrable (fun x => x) κ := hκ.integrable one_le_two
  have h2 : Integrable (fun x => x ^ 2) κ := hκ.integrable_sq
  have hx : ∀ᵐ x ∂κ, C * (∫ y, y ^ 2 ∂κ) * V x ≤
      x * φ x - x * (∫ y, φ y ∂κ) + ∫ y, y * φ y ∂κ := by
    filter_upwards [h] with x hx
    have j1 : Integrable (fun y => x ^ 2 - 2 * x * y) κ :=
      (integrable_const _).sub (h1.const_mul _)
    have j2 : Integrable (fun y => x * φ x - x * φ y) κ :=
      (integrable_const _).sub (hφ.const_mul _)
    have j3 : Integrable (fun y => x * φ x - x * φ y - φ x * y) κ := j2.sub (h1.const_mul _)
    have h3 := integral_mono_ae ((j1.add h2).const_mul (C * V x)) (j3.add hφ') (hx.mono fun y hy =>
      by
        simp only [Pi.add_apply]
        linear_combination hy)
    rw [integral_const_mul, integral_add' j1 h2, integral_sub (integrable_const _)
      (h1.const_mul _), integral_add' j3 hφ', integral_sub j2 (h1.const_mul _),
      integral_sub (integrable_const _) (hφ.const_mul _)] at h3
    have e1 (c : ℝ) : ∫ y, c * y ∂κ = 0 := by rw [integral_const_mul, h0, mul_zero]
    simp only [e1, integral_const_mul x φ, integral_const, probReal_univ, one_smul,
      sub_zero] at h3
    have h4 := mul_nonneg (mul_nonneg hC (hV0 x)) (sq_nonneg x)
    linear_combination h3 + h4
  have j4 : Integrable (fun x => x * φ x - x * ∫ y, φ y ∂κ) κ := hφ'.sub (h1.mul_const _)
  have h5 := integral_mono_ae (hV.const_mul _) (j4.add (integrable_const _)) hx
  rw [integral_const_mul, integral_add' j4 (integrable_const _), integral_sub hφ' (h1.mul_const _),
    integral_mul_const, h0, integral_const, probReal_univ, one_smul, zero_mul, sub_zero] at h5
  linear_combination h5 / 2

/-! ### The tilted measure of a linear form -/

variable {T : Type*} [MeasurableSpace T] {G : Measure T} [IsProbabilityMeasure G] {ι : Type*}
  [Fintype ι] {a : T → ι → ℝ} {d r u : ℝ} {g : ι → ℝ → ℝ}

/-- The exponential of a linear form is integrable, if the vectors are bounded. -/
theorem integrable_exp_mul_dotProduct (ha : Measurable a) (had : ∀ t, a t ⬝ᵥ a t ≤ d) (u : ℝ)
    (y : ι → ℝ) : Integrable (fun t => Real.exp (u * a t ⬝ᵥ y)) G :=
  integrable_exp_of_ae_le (C := |u| * (√d * √(y ⬝ᵥ y)))
    ((ha.dotProduct measurable_const).const_mul u).aemeasurable (.of_forall fun t =>
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
        (Real.abs_dotProduct_le_sqrt_mul_of_dotProduct_self_le (had t) y) (abs_nonneg u))))

private theorem measurable_mul_dotProduct (ha : Measurable a) (u : ℝ) :
    Measurable fun p : (ι → ℝ) × T => u * a p.2 ⬝ᵥ p.1 :=
  ((ha.comp measurable_snd).dotProduct measurable_fst).const_mul u

/-- **A change of one coordinate moves the tilted mean.** The two tilted measures differ by a
density proportional to `exp (u (s - y i) (a t i))`. -/
private theorem mul_sq_mul_variance_le [DecidableEq ι] (ha : Measurable a)
    (had : ∀ t, a t ⬝ᵥ a t ≤ d) (hu : 0 < u) {i : ι} (hg : LipschitzWith 1 (g i))
    (hgr : ∀ x y, |g i x - g i y| ≤ 2 * r) (y : ι → ℝ) {s : ℝ} (hs : u * |y i - s| * r ≤ 1) :
    u / 3 * (y i - s) ^ 2 * Var[fun t => g i (a t i); G.tilted fun t => u * a t ⬝ᵥ y] ≤
      (y i - s) * (∫ t, a t i ∂G.tilted (fun t => u * a t ⬝ᵥ y) -
        ∫ t, a t i ∂G.tilted (fun t => u * a t ⬝ᵥ update y i s)) := by
  have hI := integrable_exp_mul_dotProduct (G := G) ha had u y
  have := isProbabilityMeasure_tilted hI
  have hai : Measurable fun t => a t i := (measurable_pi_apply i).comp ha
  have e : G.tilted (fun t => u * a t ⬝ᵥ update y i s) =
      (G.tilted fun t => u * a t ⬝ᵥ y).tilted fun t => u * (s - y i) * a t i := by
    rw [tilted_tilted hI]
    congr 1
    ext t
    have h : a t ⬝ᵥ (update y i s - y) = a t i * (s - y i) := by
      rw [dotProduct, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [Pi.add_apply]
    rw [dotProduct_sub] at h
    linear_combination u * h
  have hb (t : T) := Real.abs_apply_le_sqrt_of_dotProduct_self_le (had t) i
  have key := sq_div_three_mul_variance_comp_le (c := u * (s - y i)) (r := r)
    (P := G.tilted fun t => u * a t ⬝ᵥ y) (Y := fun t => a t i)
    (.of_bound hai.aestronglyMeasurable (√d) (.of_forall hb))
    (.of_bound (hai.mul (hai.const_mul _).exp).aestronglyMeasurable
      (√d * Real.exp (|u * (s - y i)| * √d)) (.of_forall fun t => ?_)) hg hgr ?_
  · rw [← e] at key
    refine le_of_mul_le_mul_left ?_ hu
    linear_combination key
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul (hb t) (Real.exp_le_exp.2 ((le_abs_self _).trans ?_)) (Real.exp_pos _).le
      (Real.sqrt_nonneg _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb t) (abs_nonneg _)
  · rwa [abs_mul, abs_of_pos hu, abs_sub_comm]

/-- The variance of a function of oscillation at most `2 r` is at most `(2 r) ^ 2`. -/
private theorem variance_le_sq_two_mul {P : Measure T} [IsProbabilityMeasure P] {f : T → ℝ}
    (hf : Measurable f) (hr : ∀ s t, |f s - f t| ≤ 2 * r) : Var[f; P] ≤ (2 * r) ^ 2 := by
  obtain ⟨t₀⟩ := P.nonempty_of_neZero
  rw [← variance_sub_const hf.aestronglyMeasurable (f t₀)]
  refine (variance_le_expectation_sq (hf.sub_const _).aestronglyMeasurable).trans ?_
  have hsq (t : T) : (f t - f t₀) ^ 2 ≤ (2 * r) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hr _ _) 2
  have hi : Integrable (fun t => (f t - f t₀) ^ 2) P :=
    .of_bound ((hf.sub_const _).pow_const 2).aestronglyMeasurable ((2 * r) ^ 2)
      (.of_forall fun t => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hsq t)
  simpa using integral_mono hi (integrable_const ((2 * r) ^ 2)) hsq

omit [IsProbabilityMeasure G] in
/-- The variance of a function for the tilted measure is measurable in the row. -/
private theorem measurable_variance_tilted (ha : Measurable a) {f : T → ℝ} (hf : Measurable f)
    (u : ℝ) : Measurable fun y : ι → ℝ => Var[f; G.tilted fun t => u * a t ⬝ᵥ y] := by
  have hE := measurable_mul_dotProduct ha u
  have hm : Measurable fun y : ι → ℝ => ∫ t, f t ∂G.tilted fun t => u * a t ⬝ᵥ y :=
    measurable_integral_tilted (e := fun (y : ι → ℝ) t => u * a t ⬝ᵥ y) hE hf
  have h := measurable_integral_tilted_dep (μ := G) (e := fun (y : ι → ℝ) t => u * a t ⬝ᵥ y)
    (Y := fun y t => (f t - ∫ t', f t' ∂G.tilted fun t => u * a t ⬝ᵥ y) ^ 2) hE
    (((hf.comp measurable_snd).sub (hm.comp measurable_fst)).pow_const 2)
  exact (funext fun y => variance_eq_integral hf.aemeasurable) ▸ h

/-! ### Independent coordinates -/

variable {κ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (κ i)] {B : ℝ}

/-- Almost every row has all coordinates in the common bounded set. -/
theorem ae_forall_abs_le_of_pi (hκB : ∀ i, ∀ᵐ x ∂κ i, |x| ≤ B) :
    ∀ᵐ y ∂Measure.pi κ, ∀ i, |y i| ≤ B :=
  ae_all_iff.2 fun i => (measurePreserving_eval κ i).quasiMeasurePreserving.ae (hκB i)

/-- **A function that grows in one coordinate,** for independent bounded coordinates. This is
`mul_integral_le_integral_mul_of_mul_sq_sub_le` for the coordinate `i`, with the other coordinates
fixed. -/
private theorem mul_integral_pi_le_integral_pi_mul [DecidableEq ι]
    (hκB : ∀ i, ∀ᵐ x ∂κ i, |x| ≤ B) {i : ι} (hκ0 : ∫ x, x ∂κ i = 0) {Φ V : (ι → ℝ) → ℝ}
    (hΦ : Measurable Φ) (hV : Measurable V) {A A' C : ℝ} (hC : 0 ≤ C) (hΦA : ∀ y, |Φ y| ≤ A)
    (hVA : ∀ y, |V y| ≤ A') (hV0 : ∀ y, 0 ≤ V y)
    (h : ∀ y x x', |x| ≤ B → |x'| ≤ B → C * (x - x') ^ 2 * V (update y i x) ≤
      (x - x') * (Φ (update y i x) - Φ (update y i x'))) :
    C / 2 * (∫ x, x ^ 2 ∂κ i) * ∫ y, V y ∂Measure.pi κ ≤ ∫ y, y i * Φ y ∂Measure.pi κ := by
  have hi1 : Integrable (fun y : ι → ℝ => y i * Φ y) (Measure.pi κ) :=
    .of_bound ((measurable_pi_apply i).mul hΦ).aestronglyMeasurable (B * A)
      ((ae_forall_abs_le_of_pi hκB).mono fun y hy => by
        rw [norm_mul]
        exact mul_le_mul (hy i) (hΦA y) (abs_nonneg _) ((abs_nonneg _).trans (hy i)))
  have hi2 : Integrable V (Measure.pi κ) := .of_bound hV.aestronglyMeasurable A' (.of_forall hVA)
  rw [integral_pi_eq_integral_update κ i hi1, integral_pi_eq_integral_update κ i hi2,
    ← integral_const_mul]
  refine integral_mono ((integrable_update_pi κ i hi2).integral_prod_left.const_mul _)
    (integrable_update_pi κ i hi1).integral_prod_left fun y => ?_
  have hup : Measurable fun x : ℝ => update y i x := measurable_update y
  simp only [update_self]
  refine mul_integral_le_integral_mul_of_mul_sq_sub_le hC
    (.of_bound aestronglyMeasurable_id B (hκB i)) hκ0
    (.of_bound (hΦ.comp hup).aestronglyMeasurable A (.of_forall fun x => hΦA _))
    (.of_bound (measurable_id.mul (hΦ.comp hup)).aestronglyMeasurable (B * A)
      ((hκB i).mono fun x hx => ?_))
    (.of_bound (hV.comp hup).aestronglyMeasurable A' (.of_forall fun x => hVA _))
    (fun x => hV0 _) ?_
  · rw [norm_mul]
    exact mul_le_mul hx (hΦA _) (abs_nonneg _) ((abs_nonneg x).trans hx)
  · filter_upwards [hκB i] with x hx
    filter_upwards [hκB i] with x' hx'
    exact h y x x' hx hx'

/-- **One coordinate of the row.** The mean of `y i ⟨a i⟩` is at least a multiple of the mean
variance of the truncated coordinate. -/
private theorem mul_integral_variance_le_integral_mul_integral_tilted (ha : Measurable a)
    (had : ∀ t, a t ⬝ᵥ a t ≤ d) (hu : 0 < u) {i : ι} (hg : LipschitzWith 1 (g i))
    (hgr : ∀ x y, |g i x - g i y| ≤ 2 * r) (hκB : ∀ i, ∀ᵐ x ∂κ i, |x| ≤ B)
    (hκ0 : ∫ x, x ∂κ i = 0) (huB : 2 * u * B * r ≤ 1) :
    u / 6 * (∫ x, x ^ 2 ∂κ i) *
        ∫ y, Var[fun t => g i (a t i); G.tilted fun t => u * a t ⬝ᵥ y] ∂Measure.pi κ ≤
      ∫ y, y i * ∫ t, a t i ∂G.tilted (fun t => u * a t ⬝ᵥ y) ∂Measure.pi κ := by
  classical
  have hr : 0 ≤ r := by linarith [(abs_nonneg _).trans (hgr 0 0)]
  have hP (y : ι → ℝ) := isProbabilityMeasure_tilted
    (integrable_exp_mul_dotProduct (G := G) ha had u y)
  have hai : Measurable fun t => a t i := (measurable_pi_apply i).comp ha
  have hgi : Measurable fun t => g i (a t i) := hg.continuous.measurable.comp hai
  have key := mul_integral_pi_le_integral_pi_mul (κ := κ) hκB hκ0 (C := u / 3)
    (Φ := fun y => ∫ t, a t i ∂G.tilted fun t => u * a t ⬝ᵥ y)
    (V := fun y => Var[fun t => g i (a t i); G.tilted fun t => u * a t ⬝ᵥ y])
    (measurable_integral_tilted (e := fun (y : ι → ℝ) t => u * a t ⬝ᵥ y)
      (measurable_mul_dotProduct ha u) hai) (measurable_variance_tilted ha hgi u) (by positivity)
    (fun y => abs_integral_tilted_le (integrable_exp_mul_dotProduct ha had u y) fun t =>
      Real.abs_apply_le_sqrt_of_dotProduct_self_le (had t) i)
    (fun y => (abs_of_nonneg (variance_nonneg _ _)).trans_le
      (variance_le_sq_two_mul hgi fun _ _ => hgr _ _))
    (fun y => variance_nonneg _ _) fun y x x' hx hx' => ?_
  · exact (le_of_eq (by ring)).trans key
  have h := mul_sq_mul_variance_le (G := G) ha had hu hg hgr (update y i x) (s := x') ?_
  · simpa only [update_self, update_idem] using h
  · rw [update_self]
    refine le_trans ?_ huB
    have h1 : |x - x'| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
    calc u * |x - x'| * r ≤ u * (2 * B) * r := by gcongr
      _ = 2 * u * B * r := by ring

/-- The variance of a truncated coordinate for the tilted measure is integrable in the row. -/
private theorem integrable_variance_tilted (ha : Measurable a) (had : ∀ t, a t ⬝ᵥ a t ≤ d)
    {i : ι} (hg : LipschitzWith 1 (g i)) (hgr : ∀ x y, |g i x - g i y| ≤ 2 * r) (u : ℝ) :
    Integrable (fun y : ι → ℝ => Var[fun t => g i (a t i); G.tilted fun t => u * a t ⬝ᵥ y])
      (Measure.pi κ) := by
  have hP (y : ι → ℝ) := isProbabilityMeasure_tilted
    (integrable_exp_mul_dotProduct (G := G) ha had u y)
  have hgi : Measurable fun t => g i (a t i) :=
    hg.continuous.measurable.comp ((measurable_pi_apply i).comp ha)
  exact .of_bound (measurable_variance_tilted ha hgi u).aestronglyMeasurable ((2 * r) ^ 2)
    (.of_forall fun y => (abs_of_nonneg (variance_nonneg _ _)).trans_le
      (variance_le_sq_two_mul hgi fun _ _ => hgr _ _))

/-- **The mean of the tilted linear form.** Let the coordinates of `y` be independent, bounded by
`B`, with mean `0`, and with second moment at least `v` for `i ∈ I`. Let `g i` be `1`-Lipschitz of
oscillation at most `2 r`, where `2 u B r ≤ 1`. Then the mean of the linear form `a t ⬝ᵥ y` for the
measure with density proportional to `exp (u (a t ⬝ᵥ y))` is on average at least `u v / 6` times
the sum over `I` of the variances of the truncated coordinates `g i (a t i)`. -/
theorem sum_integral_variance_le_integral_tilted_dotProduct (ha : Measurable a)
    (had : ∀ t, a t ⬝ᵥ a t ≤ d) (hu : 0 < u) (hg : ∀ i, LipschitzWith 1 (g i))
    (hgr : ∀ i x y, |g i x - g i y| ≤ 2 * r) (hκB : ∀ i, ∀ᵐ x ∂κ i, |x| ≤ B)
    (hκ0 : ∀ i, ∫ x, x ∂κ i = 0) {I : Finset ι} {v : ℝ} (hκ2 : ∀ i ∈ I, v ≤ ∫ x, x ^ 2 ∂κ i)
    (huB : 2 * u * B * r ≤ 1) :
    u * v / 6 * ∫ y, ∑ i ∈ I, Var[fun t => g i (a t i); G.tilted fun t => u * a t ⬝ᵥ y]
        ∂Measure.pi κ ≤
      ∫ y, ∫ t, a t ⬝ᵥ y ∂G.tilted (fun t => u * a t ⬝ᵥ y) ∂Measure.pi κ := by
  have hai (i : ι) : Measurable fun t => a t i := (measurable_pi_apply i).comp ha
  have hb (t : T) (i : ι) := Real.abs_apply_le_sqrt_of_dotProduct_self_le (had t) i
  have h1 (y : ι → ℝ) : ∫ t, a t ⬝ᵥ y ∂G.tilted (fun t => u * a t ⬝ᵥ y) =
      ∑ i, y i * ∫ t, a t i ∂G.tilted (fun t => u * a t ⬝ᵥ y) := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => (Integrable.of_bound (hai i).aestronglyMeasurable (√d)
      (.of_forall fun t => hb t i)).mul_const (y i)]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_mul_const, mul_comm]
  have hi (i : ι) : Integrable (fun y : ι → ℝ => y i * ∫ t, a t i ∂G.tilted fun t =>
      u * a t ⬝ᵥ y) (Measure.pi κ) :=
    .of_bound ((measurable_pi_apply i).mul (measurable_integral_tilted
      (e := fun (y : ι → ℝ) t => u * a t ⬝ᵥ y) (measurable_mul_dotProduct ha u)
        (hai i))).aestronglyMeasurable (B * √d) ((ae_forall_abs_le_of_pi hκB).mono fun y hy => by
      rw [norm_mul]
      exact mul_le_mul (hy i) (abs_integral_tilted_le (integrable_exp_mul_dotProduct ha had u y)
        fun t => hb t i) (abs_nonneg _) ((abs_nonneg _).trans (hy i)))
  have hc (i : ι) := mul_integral_variance_le_integral_mul_integral_tilted (G := G) ha had hu
    (hg i) (hgr i) hκB (hκ0 i) huB
  have hn (i : ι) : 0 ≤ ∫ y, Var[fun t => g i (a t i); G.tilted fun t => u * a t ⬝ᵥ y]
      ∂Measure.pi κ := integral_nonneg fun y => variance_nonneg _ _
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => hi i, integral_finsetSum _ fun i _ =>
    integrable_variance_tilted ha had (hg i) (hgr i) u, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i hi => (le_trans ?_ (hc i))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg I.subset_univ fun i _ _ => le_trans ?_ (hc i))
  · exact mul_le_mul_of_nonneg_right (by linear_combination u / 6 * hκ2 i hi) (hn i)
  · exact mul_nonneg (mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg x)) (hn i)

omit [Fintype ι] in
/-- **Two vectors which are rarely close for `G` are rarely close for the tilted measure.** If the
squared distance of the truncated coordinates in `I` is at most `θ` with probability at most `β` for
`G × G`, and the energy is bounded by `M` with `exp (4 M) β ≤ 1 / 2`, then the sum of the variances
of the truncated coordinates is at least `θ / 4` for the tilted measure. -/
theorem div_four_le_sum_variance_tilted {e : T → ℝ} (he : Measurable e) {M : ℝ}
    (heM : ∀ t, |e t| ≤ M) {f : ι → T → ℝ} (hf : ∀ i, Measurable (f i)) {A : ι → ℝ}
    (hfA : ∀ i t, |f i t| ≤ A i) {I : Finset ι} {θ β : ℝ} (hθ : 0 ≤ θ)
    (hG : (G.prod G).real {q | ∑ i ∈ I, (f i q.1 - f i q.2) ^ 2 ≤ θ} ≤ β)
    (hβ : Real.exp (4 * M) * β ≤ 1 / 2) : θ / 4 ≤ ∑ i ∈ I, Var[f i; G.tilted e] := by
  have hP := isProbabilityMeasure_tilted (integrable_exp_of_ae_le (μ := G) he.aemeasurable
    (.of_forall fun t => (le_abs_self _).trans (heM t)))
  set P := G.tilted e with hPdef
  set S : T × T → ℝ := fun q => ∑ i ∈ I, (f i q.1 - f i q.2) ^ 2 with hS
  have hSm : Measurable S := Finset.measurable_sum _ fun i _ =>
    (((hf i).comp measurable_fst).sub ((hf i).comp measurable_snd)).pow_const 2
  have hL (i : ι) : MemLp (f i) 2 P :=
    .of_bound (hf i).aestronglyMeasurable (A i) (.of_forall (hfA i))
  have hSi (i : ι) : Integrable (fun q : T × T => (f i q.1 - f i q.2) ^ 2) (P.prod P) :=
    (((hL i).comp_fst P).sub ((hL i).comp_snd P)).integrable_sq
  have h1 : ∫ q, S q ∂P.prod P = 2 * ∑ i ∈ I, Var[f i; P] := by
    rw [hS, integral_finsetSum _ fun i _ => hSi i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => integral_prod_sq_sub_eq_two_mul_variance (hL i)
  have hm : MeasurableSet {q | S q ≤ θ} := measurableSet_le hSm measurable_const
  have h2 : (P.prod P).real {q | S q ≤ θ} ≤ 1 / 2 := by
    have h := abs_integral_tilted_le_exp_mul_integral_abs (μ := G.prod G)
      (e := fun q => e q.1 + e q.2) (Y := {q | S q ≤ θ}.indicator 1) (C := 2 * M)
      ((he.comp measurable_fst).add (he.comp measurable_snd)).aemeasurable
      (.of_forall fun q => (abs_add_le _ _).trans (by linarith [heM q.1, heM q.2]))
      ((integrable_const 1).indicator hm)
    rw [← Measure.tilted_prod_tilted, ← hPdef, integral_indicator_one hm, probReal_univ,
      div_one, abs_of_nonneg measureReal_nonneg] at h
    simp only [abs_of_nonneg (indicator_nonneg (fun _ _ => zero_le_one (α := ℝ)) _),
      Pi.one_def, integral_indicator_const (1 : ℝ) hm, smul_eq_mul, mul_one] at h
    refine (h.trans (mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le)).trans ?_
    rwa [show 2 * (2 * M) = 4 * M by ring]
  have h3 := mul_meas_ge_le_integral_of_nonneg (μ := P.prod P) (f := S)
    (.of_forall fun q => Finset.sum_nonneg fun i _ => sq_nonneg _)
    (integrable_finsetSum _ fun i _ => hSi i) θ
  have h4 : 1 / 2 ≤ (P.prod P).real {q | θ ≤ S q} := by
    have h5 := probReal_compl_eq_one_sub (μ := P.prod P) hm
    have h6 : (P.prod P).real {q | S q ≤ θ}ᶜ ≤ (P.prod P).real {q | θ ≤ S q} :=
      measureReal_mono fun q (hq : ¬S q ≤ θ) => show θ ≤ S q from (not_le.1 hq).le
    linarith
  linarith [mul_le_mul_of_nonneg_left h4 hθ]

/-! ### The logarithm of the exponential integral -/

omit [IsProbabilityMeasure G] in
/-- The logarithm of the exponential integral of a linear form is measurable in the row. -/
theorem measurable_log_integral_exp_mul_dotProduct (ha : Measurable a) (s : ℝ) [SFinite G] :
    Measurable fun y : ι → ℝ => Real.log (∫ t, Real.exp (s * a t ⬝ᵥ y) ∂G) :=
  (measurable_mul_dotProduct ha s).exp.stronglyMeasurable.integral_prod_right'.measurable.log

/-- A linear form is at most `|x| B √n` on the vectors with coordinates in `[-B, B]`. -/
theorem abs_dotProduct_le_of_forall_abs_le {x y : ι → ℝ} (hx : x ⬝ᵥ x ≤ d)
    (hy : ∀ i, |y i| ≤ B) : |x ⬝ᵥ y| ≤ √d * (B * √(Fintype.card ι)) := by
  refine (Real.abs_dotProduct_le_sqrt_mul_of_dotProduct_self_le hx y).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · simp
  have hB : 0 ≤ B := (abs_nonneg _).trans (hy i)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
  refine (Finset.sum_le_card_nsmul _ _ (B ^ 2) fun i _ => ?_).trans_eq (by simp)
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hy i) 2

/-- The logarithm of the exponential integral of a linear form is integrable for independent bounded
coordinates. -/
theorem integrable_log_integral_exp_mul_dotProduct (ha : Measurable a)
    (had : ∀ t, a t ⬝ᵥ a t ≤ d) (hκB : ∀ i, ∀ᵐ x ∂κ i, |x| ≤ B) (s : ℝ) :
    Integrable (fun y : ι → ℝ => Real.log (∫ t, Real.exp (s * a t ⬝ᵥ y) ∂G)) (Measure.pi κ) :=
  .of_bound (measurable_log_integral_exp_mul_dotProduct ha s).aestronglyMeasurable
    (|s| * (√d * (B * √(Fintype.card ι)))) ((ae_forall_abs_le_of_pi hκB).mono fun _ hy =>
      abs_log_integral_exp_le_of_ae_abs_le
        ((ha.dotProduct measurable_const).const_mul s).aemeasurable (.of_forall fun t =>
          (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left
            (abs_dotProduct_le_of_forall_abs_le (had t) hy) (abs_nonneg s))))

/-- The tilted mean of the linear form is integrable for independent bounded coordinates. -/
private theorem integrable_integral_tilted_dotProduct (ha : Measurable a)
    (had : ∀ t, a t ⬝ᵥ a t ≤ d) (hκB : ∀ i, ∀ᵐ x ∂κ i, |x| ≤ B) (u : ℝ) :
    Integrable (fun y : ι → ℝ => ∫ t, a t ⬝ᵥ y ∂G.tilted fun t => u * a t ⬝ᵥ y)
      (Measure.pi κ) :=
  .of_bound (measurable_integral_tilted_dep (e := fun (y : ι → ℝ) t => u * a t ⬝ᵥ y)
    (Y := fun y t => a t ⬝ᵥ y) (measurable_mul_dotProduct ha u)
      ((ha.comp measurable_snd).dotProduct measurable_fst)).aestronglyMeasurable
    (√d * (B * √(Fintype.card ι))) ((ae_forall_abs_le_of_pi hκB).mono fun y hy =>
      abs_integral_tilted_le (integrable_exp_mul_dotProduct ha had u y) fun t =>
        abs_dotProduct_le_of_forall_abs_le (had t) hy)

/-- The mean of a linear form with centered coefficients is `0`. -/
private theorem integral_integral_dotProduct_eq_zero (ha : Measurable a)
    (had : ∀ t, a t ⬝ᵥ a t ≤ d) (hκB : ∀ i, ∀ᵐ x ∂κ i, |x| ≤ B) (hκ0 : ∀ i, ∫ x, x ∂κ i = 0) :
    ∫ y, ∫ t, a t ⬝ᵥ y ∂G ∂Measure.pi κ = 0 := by
  have hai (i : ι) : Integrable (fun t => a t i) G :=
    .of_bound ((measurable_pi_apply i).comp ha).aestronglyMeasurable (√d)
      (.of_forall fun t => Real.abs_apply_le_sqrt_of_dotProduct_self_le (had t) i)
  have h1 (y : ι → ℝ) : ∫ t, a t ⬝ᵥ y ∂G = ∑ i, (∫ t, a t i ∂G) * y i := by
    simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => (hai i).mul_const (y i)]
    exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
  have hi (i : ι) : Integrable (fun y : ι → ℝ => y i) (Measure.pi κ) :=
    (measurePreserving_eval κ i).integrable_comp_of_integrable
      (.of_bound aestronglyMeasurable_id B (hκB i))
  simp only [h1]
  rw [integral_finsetSum _ fun i _ => (hi i).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 := integral_comp_eval (μ := κ) (i := i) (f := fun x : ℝ => x) aestronglyMeasurable_id
  rw [integral_const_mul, h2, hκ0, mul_zero]

/-- **Growth of the mean of the logarithm of the exponential integral.** Let the coordinates of `y`
be independent, bounded by `B`, with mean `0`, and with second moment at least `v` for `i ∈ I`.
Let `g i` be `1`-Lipschitz of oscillation at most `2 r`, where `s B r ≤ 1`. Suppose that
`∑ i ∈ I, (g i (a t i) - g i (a t' i)) ^ 2 ≤ θ` with probability at most `β` for `G × G`, where `β`
is small compared with `exp (-2 s |a| |y|)`. Then the mean of `log ∫ exp (s (a t ⬝ᵥ y)) dG` is at
least `v θ s ^ 2 / 96`.

The function `s ↦ log ∫ exp (s (a t ⬝ᵥ y)) dG` is convex, so its value at `s` is at least its value
at `s / 2` plus `s / 2` times its derivative at `s / 2`. -/
theorem mul_sq_le_integral_log_integral_exp_dotProduct (ha : Measurable a)
    (had : ∀ t, a t ⬝ᵥ a t ≤ d) {s : ℝ} (hs : 0 < s) (hg : ∀ i, LipschitzWith 1 (g i))
    (hgr : ∀ i x y, |g i x - g i y| ≤ 2 * r) (hκB : ∀ i, ∀ᵐ x ∂κ i, |x| ≤ B)
    (hκ0 : ∀ i, ∫ x, x ∂κ i = 0) {I : Finset ι} {v : ℝ} (hv : 0 ≤ v)
    (hκ2 : ∀ i ∈ I, v ≤ ∫ x, x ^ 2 ∂κ i) (hsr : s * B * r ≤ 1) {θ β : ℝ} (hθ : 0 ≤ θ)
    (hG : (G.prod G).real {q | ∑ i ∈ I, (g i (a q.1 i) - g i (a q.2 i)) ^ 2 ≤ θ} ≤ β)
    (hβ : Real.exp (2 * s * (√d * (B * √(Fintype.card ι)))) * β ≤ 1 / 2) :
    v * θ * s ^ 2 / 96 ≤
      ∫ y, Real.log (∫ t, Real.exp (s * a t ⬝ᵥ y) ∂G) ∂Measure.pi κ := by
  set u : ℝ := s / 2 with hu
  have hu0 : 0 < u := half_pos hs
  have hgi (i : ι) : Measurable fun t => g i (a t i) :=
    (hg i).continuous.measurable.comp ((measurable_pi_apply i).comp ha)
  have hE (c : ℝ) (y : ι → ℝ) := integrable_exp_mul_dotProduct (G := G) ha had c y
  have hP (y : ι → ℝ) := isProbabilityMeasure_tilted (hE u y)
  have hd {P : Measure T} [IsProbabilityMeasure P] (y : ι → ℝ) :
      Integrable (fun t => a t ⬝ᵥ y) P :=
    .of_bound (ha.dotProduct measurable_const).aestronglyMeasurable (√d * √(y ⬝ᵥ y))
      (.of_forall fun t => Real.abs_dotProduct_le_sqrt_mul_of_dotProduct_self_le (had t) y)
  -- convexity in `s`, between the points `0`, `s / 2` and `s`
  have h1 (y : ι → ℝ) : u * (∫ t, a t ⬝ᵥ y ∂G.tilted fun t => u * a t ⬝ᵥ y) +
      u * ∫ t, a t ⬝ᵥ y ∂G ≤ Real.log (∫ t, Real.exp (s * a t ⬝ᵥ y) ∂G) := by
    have e1 (t : T) : u * a t ⬝ᵥ y + u * a t ⬝ᵥ y = s * a t ⬝ᵥ y := by rw [hu]; ring
    have h2 := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp (hE u y)
      (a := fun t => u * a t ⬝ᵥ y) (by simpa only [e1] using hE s y) ((hd y).const_mul u)
    have h3 := MeasureTheory.integral_le_log_integral_exp ((hd (P := G) y).const_mul u) (hE u y)
    simp only [e1, integral_const_mul] at h2 h3
    linarith
  -- the sum of the variances
  have h2 : θ / 4 ≤ ∫ y, ∑ i ∈ I, Var[fun t => g i (a t i); G.tilted fun t => u * a t ⬝ᵥ y]
      ∂Measure.pi κ := by
    have h := integral_mono_ae (integrable_const (θ / 4)) (integrable_finsetSum I fun i _ =>
      integrable_variance_tilted (κ := κ) (G := G) ha had (hg i) (hgr i) u)
      ((ae_forall_abs_le_of_pi hκB).mono fun y hy => div_four_le_sum_variance_tilted
        (M := u * (√d * (B * √(Fintype.card ι)))) (A := fun i => 2 * r + |g i 0|)
        ((ha.dotProduct measurable_const).const_mul u) (fun t => ?_) hgi (fun i t => ?_) hθ hG
        ((congrArg (Real.exp · * β) (by rw [hu]; ring)).trans_le hβ))
    · simpa using h
    · rw [abs_mul, abs_of_pos hu0]
      exact mul_le_mul_of_nonneg_left (abs_dotProduct_le_of_forall_abs_le (had t) hy) hu0.le
    · linarith [abs_sub_abs_le_abs_sub (g i (a t i)) (g i 0), hgr i (a t i) 0]
  have h3 := sum_integral_variance_le_integral_tilted_dotProduct (G := G) ha had hu0 hg hgr hκB hκ0
    hκ2 (by rw [hu]; linarith)
  have i1 := integrable_integral_tilted_dotProduct (G := G) ha had hκB u
  have i2 := integrable_integral_tilted_dotProduct (G := G) ha had hκB 0
  simp only [zero_mul, tilted_const] at i2
  have h4 := integral_mono ((i1.const_mul u).add (i2.const_mul u))
    (integrable_log_integral_exp_mul_dotProduct ha had hκB s) h1
  rw [integral_add' (i1.const_mul u) (i2.const_mul u), integral_const_mul, integral_const_mul,
    integral_integral_dotProduct_eq_zero ha had hκB hκ0, mul_zero, add_zero] at h4
  refine le_trans ?_ h4
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ u * v / 6)
  have h6 := mul_le_mul_of_nonneg_left (h5.trans h3) hu0.le
  refine le_trans (le_of_eq ?_) h6
  rw [hu]
  ring

end ProbabilityTheory
