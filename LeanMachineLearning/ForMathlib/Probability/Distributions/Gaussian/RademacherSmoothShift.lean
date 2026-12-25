/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianClassRecurrence
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Moments.Lindeberg

/-!
# Smooth functions of shifted Rademacher sums

## Main results

* `ProbabilityTheory.abs_integral_comp_sum_rademacher_sub_integral_gaussianReal_le`: for
  `|g⁽⁴⁾| ≤ M`, `|E g(c Sₙ / √n + d) - E g(c Z + d)| ≤ M c⁴ / (6n)`, where `Sₙ` is a sum of `n`
  independent signs. The rate `1 / n` comes from the vanishing third moments.
* `ProbabilityTheory.tendsto_mul_integral_comp_add_gaussianReal_sub`: if `c → 1`, `d → 0`,
  `k d → b` and `k (c - 1) → 0`, then `k (E g(c Z + d) - E g(Z)) → b E g'(Z)`.
* `ProbabilityTheory.tendsto_mul_integral_comp_sum_rademacher_sub`: the same for the Rademacher
  sum, when also `k / n → 0`.

## References

* The replacement method is due to Lindeberg (1922); the bound with matching moments up to order
  three is `TauCeti.Probability.abs_integral_pi_sub_integral_pi_le`.
-/

public section

open Filter MeasureTheory Real TauCeti.Probability
open scoped Topology Nat NNReal

namespace ProbabilityTheory

local notation "γ" => gaussianReal 0 1

/-- The normalised sum of independent standard Gaussians is standard Gaussian. -/
theorem map_sum_div_sqrt_pi_gaussianReal {n : ℕ} (hn : n ≠ 0) :
    (Measure.pi fun _ : Fin n => γ).map (fun z => (∑ i, z i) / √n) = γ := by
  set u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ => (√n)⁻¹ with hu
  have h : (fun z : Fin n → ℝ => (∑ i, z i) / √n) = innerSL ℝ u ∘ WithLp.toLp 2 := by
    funext z
    simp [hu, PiLp.inner_apply, Finset.sum_mul, div_eq_mul_inv]
  have hnorm : ‖u‖ ^ 2 = 1 := by
    have : (0 : ℝ) < n := by positivity
    simp [hu, EuclideanSpace.norm_sq_eq, abs_of_nonneg, inv_pow, sq_sqrt (Nat.cast_nonneg n),
      this.ne']
  have hvar : Var[innerSL ℝ u; stdGaussian (EuclideanSpace ℝ (Fin n))] = 1 := by
    simp only [variance_dual_stdGaussian, innerSL_apply_norm, hnorm]
  calc (Measure.pi fun _ : Fin n => γ).map (fun z => (∑ i, z i) / √n)
      = (stdGaussian (EuclideanSpace ℝ (Fin n))).map (innerSL ℝ u) := by
        rw [h, ← Measure.map_map (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian]
    _ = γ := by
        simp only [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, hvar,
          Real.toNNReal_one]

private lemma integrable_of_abs_le_mul_one_add_abs_pow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {g : ℝ → ℝ} (hg : Continuous g) {A : ℝ} {p : ℕ}
    (hA : ∀ x, |g x| ≤ A * (1 + |x|) ^ (p + 1)) {X : Ω → ℝ} (hX : MemLp X (p + 1 : ℕ) P) :
    Integrable (fun ω => g (X ω)) P := by
  have h1 : MemLp (fun ω => 1 + |X ω|) (p + 1 : ℕ) P := (memLp_const 1).add hX.norm
  refine ((h1.integrable_norm_pow p.succ_ne_zero).const_mul A).mono'
    (hg.comp_aestronglyMeasurable hX.aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + |X ω|)]
  exact hA _

/-- The Rademacher and standard Gaussian laws have the same moments up to order three. -/
theorem integral_pow_rademacherMeasure_eq_gaussianReal {k : ℕ} (hk : k ≤ 3) :
    ∫ x : ℝ, x ^ k ∂rademacherMeasure = ∫ x : ℝ, x ^ k ∂γ := by
  have hodd (m : ℕ) (hm : Odd m) : ∫ x : ℝ, x ^ m ∂γ = 0 := by
    simpa using integral_pow_scaled_gaussianReal_of_odd 1 hm
  rw [integral_pow_rademacherMeasure]
  interval_cases k
  · simp
  · rw [ite_eq_right (by decide), hodd 1 (by decide)]
  · rw [ite_eq_left (by decide), integral_pow_add_two_gaussianReal 0]
    simp
  · rw [ite_eq_right (by decide), hodd 3 (by decide)]

/-- A function of polynomial growth of an affine function of a sum of independent variables, each
Rademacher or standard Gaussian, is integrable. -/
private lemma integrable_comp_sum_pi_ite {g : ℝ → ℝ} (hg : Continuous g) {A : ℝ} {p n : ℕ}
    (hA : ∀ x, |g x| ≤ A * (1 + |x|) ^ (p + 1)) (c d : ℝ) (s : Finset (Fin n)) :
    Integrable (fun z => g (c * ((∑ i, z i) / √n) + d))
      (Measure.pi fun i => if i ∈ s then γ else rademacherMeasure) := by
  have hrad : MemLp (id : ℝ → ℝ) (p + 1 : ℕ) rademacherMeasure := by
    refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id]
      with x hx
    rcases hx with h | h <;> simp only [id_eq] at h <;> simp [h]
  set μ : Fin n → Measure ℝ := fun i => if i ∈ s then γ else rademacherMeasure with hμ
  have : ∀ i, IsProbabilityMeasure (μ i) := fun i => by
    rw [hμ]
    dsimp only
    split_ifs <;> infer_instance
  have hcoord (i : Fin n) : MemLp (fun z : Fin n → ℝ => z i) (p + 1 : ℕ) (Measure.pi μ) := by
    refine MemLp.comp_measurePreserving (g := id) ?_ (measurePreserving_eval μ i)
    rw [hμ]
    dsimp only
    split_ifs
    exacts [memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top _), hrad]
  have hsum := memLp_finsetSum Finset.univ fun i _ => hcoord i
  have hX : MemLp (fun z : Fin n → ℝ => c * ((∑ i, z i) / √n) + d) (p + 1 : ℕ) (Measure.pi μ) := by
    simp only [div_eq_mul_inv]
    exact ((hsum.mul_const _).const_mul c).add (memLp_const d)
  exact integrable_of_abs_le_mul_one_add_abs_pow hg hA hX

/-- **Lindeberg bound for a shifted Rademacher sum**: if `|g⁽⁴⁾| ≤ M` and `g` grows at most
polynomially, then `|E g(c Sₙ / √n + d) - E g(c Z + d)| ≤ M c⁴ / (6n)`. -/
theorem abs_integral_comp_sum_rademacher_sub_integral_gaussianReal_le {g : ℝ → ℝ}
    (hg : ContDiff ℝ 4 g) {A M : ℝ} {p : ℕ} (hA : ∀ x, |g x| ≤ A * (1 + |x|) ^ (p + 1))
    (hM : ∀ x, |iteratedDeriv 4 g x| ≤ M) {n : ℕ} (hn : n ≠ 0) (c d : ℝ) :
    |∫ ω, g (c * ((∑ i, ω i) / √n) + d) ∂(Measure.pi fun _ : Fin n => rademacherMeasure) -
      ∫ x, g (c * x + d) ∂γ| ≤ M * c ^ 4 / (6 * n) := by
  set f : (Fin n → ℝ) → ℝ := fun z => g (c * ((∑ i, z i) / √n) + d) with hf
  have hγ : ∫ x, g (c * x + d) ∂γ = ∫ z, f z ∂(Measure.pi fun _ : Fin n => γ) := by
    conv_lhs => rw [← map_sum_div_sqrt_pi_gaussianReal hn]
    have := hg.continuous
    exact integral_map (by fun_prop) (by fun_prop)
  have hrad4 (k : ℕ) : Integrable (fun t : ℝ => |t| ^ k) rademacherMeasure :=
    integrable_rademacherMeasure _
  have hgau4 : Integrable (fun t : ℝ => |t| ^ (3 + 1)) γ := by
    simpa using (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)).integrable_norm_pow
      (by norm_num)
  have hline (z : Fin n → ℝ) (i : Fin n) : (fun t => f (Function.update z i t)) =
      fun t => g (c / √n * t + (c * ((∑ j ∈ Finset.univ \ {i}, z j) / √n) + d)) := by
    funext t
    rw [hf]
    dsimp only
    rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
    ring_nf
  have key := abs_integral_pi_sub_integral_pi_le (r := 3) (fun _ : Fin n => rademacherMeasure)
    (fun _ => γ) (fun _ => hrad4 _) (fun _ => hgau4)
    (fun _ _ => integral_pow_rademacherMeasure_eq_gaussianReal) (f := f)
    (integrable_comp_sum_pi_ite hg.continuous hA c d)
    (M := fun _ => M * (c / √n) ^ 4) (fun z i => ?_) (fun z i t => ?_)
  · rw [hγ]
    refine key.trans_eq ?_
    have h4 : ∫ t, |t| ^ (3 + 1) ∂γ = 3 := by
      simp only [Nat.reduceAdd, Even.pow_abs (show Even 4 by decide)]
      exact integral_pow_four_gaussianReal_zero_one
    have h4' : ∫ t, |t| ^ (3 + 1) ∂rademacherMeasure = 1 := by
      simp only [Nat.reduceAdd, Even.pow_abs (show Even 4 by decide)]
      rw [integral_pow_rademacherMeasure, ite_eq_left (by decide)]
    have hs : (√n) ^ 4 = (n : ℝ) ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt (Nat.cast_nonneg n)]
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [h4, h4', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      div_pow, hs]
    norm_num [Nat.factorial]
    field_simp
    ring
  · rw [hline]
    exact hg.comp (by fun_prop)
  · rw [hline, iteratedDeriv_comp_const_mul (n := 3 + 1)
      (f := fun x => g (x + (c * ((∑ j ∈ Finset.univ \ {i}, z j) / √n) + d)))
      (hg.comp (by fun_prop))]
    dsimp only
    simp only [iteratedDeriv_comp_add_const, abs_mul, abs_pow,
      Even.pow_abs (show Even (3 + 1) by decide)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (Even.pow_nonneg (by decide) _)

private lemma abs_le_mul_one_add_abs_pow_succ {g : ℝ → ℝ} (hg : Differentiable ℝ g) {A : ℝ}
    {p : ℕ} (hA : ∀ x, |deriv g x| ≤ A * (1 + |x|) ^ p) (x : ℝ) :
    |g x| ≤ (|g 0| + A) * (1 + |x|) ^ (p + 1) := by
  have hA0 : 0 ≤ A := by simpa using (abs_nonneg _).trans (hA 0)
  have h := (convex_uIcc (0 : ℝ) x).norm_image_sub_le_of_norm_deriv_le
    (C := A * (1 + |x|) ^ p) (fun y _ => hg y) (fun y hy => (hA y).trans ?_)
    Set.left_mem_uIcc Set.right_mem_uIcc
  · rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    have h1 : (1 : ℝ) ≤ (1 + |x|) ^ (p + 1) := one_le_pow₀ (by simp)
    have h2 : A * (1 + |x|) ^ p * |x| ≤ A * (1 + |x|) ^ (p + 1) := by
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simp) (by positivity)
    have h3 := abs_sub_abs_le_abs_sub (g x) (g 0)
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (g 0))]
  · have : |y| ≤ |x| := by simpa using Set.abs_sub_left_of_mem_uIcc hy
    gcongr

private lemma abs_mul_comp_add_sub_le {g : ℝ → ℝ} (hg : Differentiable ℝ g) {A : ℝ} {p : ℕ}
    (hA : ∀ x, |deriv g x| ≤ A * (1 + |x|) ^ p) {k c d B x : ℝ} (hc : |c - 1| ≤ 1)
    (hd : |d| ≤ 1) (hkd : |k * d| ≤ B) (hkc : |k * (c - 1)| ≤ B) :
    |k * (g (c * x + d) - g x)| ≤ A * 2 ^ p * B * (1 + |x|) ^ (p + 1) := by
  have hA0 : 0 ≤ A := by simpa using (abs_nonneg _).trans (hA 0)
  have hΔ : c * x + d - x = (c - 1) * x + d := by ring
  have hsmall : |c * x + d - x| ≤ |x| + 1 := by
    rw [hΔ]
    refine (abs_add_le _ _).trans (add_le_add ?_ hd)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hc
  have hmvt := (convex_uIcc x (c * x + d)).norm_image_sub_le_of_norm_deriv_le
    (C := A * 2 ^ p * (1 + |x|) ^ p) (fun y _ => hg y) (fun y hy => (hA y).trans ?_)
    Set.left_mem_uIcc Set.right_mem_uIcc
  · rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hkΔ : |k| * |c * x + d - x| ≤ B * (1 + |x|) := by
      rw [← abs_mul, hΔ, mul_add, ← mul_assoc]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      nlinarith [mul_le_mul_of_nonneg_right hkc (abs_nonneg x)]
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hmvt (abs_nonneg _)).trans ?_
    rw [mul_left_comm, pow_succ]
    exact (mul_le_mul_of_nonneg_left hkΔ (by positivity)).trans_eq (by ring)
  · have h5 : |y - x| ≤ |x| + 1 := (Set.abs_sub_left_of_mem_uIcc hy).trans hsmall
    have h6 : 1 + |y| ≤ 2 * (1 + |x|) := by
      have := abs_sub_abs_le_abs_sub y x
      linarith
    rw [mul_assoc, ← mul_pow]
    gcongr

/-- **First-order increment along a vanishing shift**: if `c → 1`, `d → 0`, `k d → b` and
`k (c - 1) → 0`, then `k (g (c x + d) - g x) → b g'(x)` at a point of differentiability. -/
theorem tendsto_mul_comp_add_sub {ι : Type*} {l : Filter ι} {g : ℝ → ℝ} {g' x : ℝ}
    (hg : HasDerivAt g g' x) {k c d : ι → ℝ} {b : ℝ} (hc : Tendsto c l (𝓝 1))
    (hd : Tendsto d l (𝓝 0)) (hkd : Tendsto (fun i => k i * d i) l (𝓝 b))
    (hkc : Tendsto (fun i => k i * (c i - 1)) l (𝓝 0)) :
    Tendsto (fun i => k i * (g (c i * x + d i) - g x)) l (𝓝 (b * g')) := by
  have hΔ : Tendsto (fun i => c i * x + d i - x) l (𝓝 0) := by
    simpa using ((hc.mul_const x).add hd).sub_const x
  have hkΔ : Tendsto (fun i => k i * (c i * x + d i - x)) l (𝓝 b) := by
    have := (hkc.mul_const x).add hkd
    rw [zero_mul, zero_add] at this
    exact this.congr fun i => by ring
  have ho := (hasDerivAt_iff_isLittleO_nhds_zero.1 hg).comp_tendsto hΔ
  have ho' := (Asymptotics.isBigO_refl k l).mul_isLittleO ho
  have h0 := (Asymptotics.isLittleO_one_iff ℝ).1 (ho'.trans_isBigO (hkΔ.isBigO_one ℝ))
  have := h0.add (hkΔ.mul_const g')
  rw [zero_add] at this
  refine this.congr fun i => ?_
  simp only [Function.comp_apply, smul_eq_mul, add_sub_cancel]
  ring

/-- **First-order expansion under a Gaussian**: for `g ∈ C¹` with `g'` of polynomial growth, if
`c → 1`, `d → 0`, `k d → b` and `k (c - 1) → 0`, then `k (E g(c Z + d) - E g(Z)) → b E g'(Z)`. -/
theorem tendsto_mul_integral_comp_add_gaussianReal_sub {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {A : ℝ} {p : ℕ}
    (hA : ∀ x, |deriv g x| ≤ A * (1 + |x|) ^ p) {k c d : ι → ℝ} {b : ℝ}
    (hc : Tendsto c l (𝓝 1)) (hd : Tendsto d l (𝓝 0)) (hkd : Tendsto (fun i => k i * d i) l (𝓝 b))
    (hkc : Tendsto (fun i => k i * (c i - 1)) l (𝓝 0)) :
    Tendsto (fun i => k i * ((∫ x, g (c i * x + d i) ∂γ) - ∫ x, g x ∂γ)) l
      (𝓝 (b * ∫ x, deriv g x ∂γ)) := by
  have hA0 : 0 ≤ A := by simpa using (abs_nonneg _).trans (hA 0)
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hgrow := abs_le_mul_one_add_abs_pow_succ hdiff hA
  have hint (a e : ℝ) : Integrable (fun x => g (a * x + e)) γ :=
    integrable_of_abs_le_mul_one_add_abs_pow hg.continuous hgrow
      (((memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top _)).const_mul a).add (memLp_const e))
  have hint0 : Integrable g γ := by simpa using hint 1 0
  simp_rw [← integral_sub (hint _ _) hint0, ← integral_const_mul]
  set B := |b| + 1 with hB
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => A * 2 ^ p * B * (1 + |x|) ^ (p + 1))
    (Eventually.of_forall fun i => (((hint _ _).sub hint0).const_mul _).1) ?_ ?_ (ae_of_all _ ?_)
  · have h1 : ∀ᶠ i in l, |c i - 1| < 1 := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.1 hc 1 one_pos
    have h2 : ∀ᶠ i in l, |d i| < 1 := by
      simpa using Metric.tendsto_nhds.1 hd 1 one_pos
    have h3 : ∀ᶠ i in l, |k i * d i| < B := hkd.abs.eventually_lt_const (lt_add_one _)
    have h4 : ∀ᶠ i in l, |k i * (c i - 1)| < B :=
      hkc.abs.eventually_lt_const (by rw [abs_zero, hB]; positivity)
    filter_upwards [h1, h2, h3, h4] with i h1 h2 h3 h4
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    exact abs_mul_comp_add_sub_le hdiff hA h1.le h2.le h3.le h4.le
  · refine Integrable.const_mul ?_ _
    have h : MemLp (fun x : ℝ => 1 + |x|) (p + 1 : ℕ) γ :=
      (memLp_const 1).add (memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top _)).norm
    refine (h.integrable_norm_pow p.succ_ne_zero).congr (ae_of_all _ fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |x|)]
  · exact fun x => tendsto_mul_comp_add_sub (hdiff x).hasDerivAt hc hd hkd hkc

/-- **First-order expansion of a shifted Rademacher sum**: if `c → 1`, `d → 0`, `k d → b`,
`k (c - 1) → 0` and `k / n → 0`, then `k (E g(c Sₙ / √n + d) - E g(Z)) → b E g'(Z)`. -/
theorem tendsto_mul_integral_comp_sum_rademacher_sub {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) {A M : ℝ} {p : ℕ}
    (hA : ∀ x, |deriv g x| ≤ A * (1 + |x|) ^ p) (hM : ∀ x, |iteratedDeriv 4 g x| ≤ M)
    {n : ι → ℕ} {k c d : ι → ℝ} {b : ℝ} (hn : ∀ᶠ i in l, n i ≠ 0)
    (hc : Tendsto c l (𝓝 1)) (hd : Tendsto d l (𝓝 0)) (hkd : Tendsto (fun i => k i * d i) l (𝓝 b))
    (hkc : Tendsto (fun i => k i * (c i - 1)) l (𝓝 0))
    (hkn : Tendsto (fun i => k i / n i) l (𝓝 0)) :
    Tendsto (fun i => k i *
      ((∫ ω, g (c i * ((∑ j, ω j) / √(n i)) + d i)
          ∂(Measure.pi fun _ : Fin (n i) => rademacherMeasure)) - ∫ x, g x ∂γ)) l
      (𝓝 (b * ∫ x, deriv g x ∂γ)) := by
  have hgrow := abs_le_mul_one_add_abs_pow_succ (hg.differentiable (by norm_num)) hA
  have hrep : Tendsto (fun i => k i *
      ((∫ ω, g (c i * ((∑ j, ω j) / √(n i)) + d i)
          ∂(Measure.pi fun _ : Fin (n i) => rademacherMeasure)) -
        ∫ x, g (c i * x + d i) ∂γ)) l (𝓝 0) := by
    have hbound : Tendsto (fun i => |k i / n i| * (M * c i ^ 4 / 6)) l (𝓝 0) := by
      simpa using hkn.abs.mul (((hc.pow 4).const_mul M).div_const 6)
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hn] with i hi
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left
      (abs_integral_comp_sum_rademacher_sub_integral_gaussianReal_le hg hgrow hM hi (c i) (d i))
      (abs_nonneg _)).trans_eq ?_
    rw [abs_div, Nat.abs_cast]
    ring
  have := hrep.add (tendsto_mul_integral_comp_add_gaussianReal_sub (hg.of_le (by norm_num)) hA hc
    hd hkd hkc)
  rw [zero_add] at this
  exact this.congr fun i => by ring

end ProbabilityTheory
