/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.LinearFormLogPartitionGrowth
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian
import LeanMachineLearning.ForMathlib.Probability.Concentration.QuasiconvexLipschitz
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.SubGaussian.LinearForms
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.LinearAlgebra.DotProductBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct

/-!
# The lower tail of the mass of a half-space for a bounded random direction

Let `G` be a probability measure on a set `T`, let the vectors `a t` of `ℝ^ι` be bounded, and let
`y` be a random vector with independent bounded coordinates of mean `0`. If two independent vectors
of law `G` are rarely close, then the mass `Y = G {t | τ ≤ a t ⬝ᵥ y}` of a half-space satisfies
`P (Y ≤ exp (-l)) ≤ K exp (-l / K)` for `K ≤ l ≤ n / K`, where `n` is the number of coordinates.
The threshold `τ` may be as large as `√l / K`.

Let `s` be of order `√l`, and `F = log ∫ exp (s (a t ⬝ᵥ y)) dG`. The mean of `F` is at least of
order `s ^ 2`. As a function of `y`, `F` is convex and Lipschitz with a constant of order `s`, so
its fluctuations are of order `s` by Talagrand's inequality. If `Y ≤ exp (-l)`, then `F` is at most
`s τ + log 2`, except on an event of small probability.

## Main results

* `ProbabilityTheory.measureReal_le_abs_log_integral_exp_dotProduct_sub_integral_le`: concentration
  of `log ∫ exp (s (a t ⬝ᵥ y)) dG`;
* `ProbabilityTheory.exists_forall_measureReal_halfspace_le_exp`: the lower tail of the mass.
-/

public section

open MeasureTheory Set
open scoped Matrix NNReal

namespace ProbabilityTheory

variable {T : Type*} [MeasurableSpace T] {G : Measure T} [IsProbabilityMeasure G] {ι : Type*}
  [Fintype ι] {a : T → ι → ℝ} {d B s : ℝ} {κ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (κ i)]

/-- **Concentration of the logarithm of the exponential integral of a linear form.** It is a convex
function of the row and Lipschitz with constant `s |a|`, so Talagrand's inequality applies. No
bound for the single coordinates of `a t` is needed. -/
theorem measureReal_le_abs_log_integral_exp_dotProduct_sub_integral_le (ha : Measurable a)
    (had : ∀ t, a t ⬝ᵥ a t ≤ d) (hB : 0 < B) (hs : 0 ≤ s) (hκB : ∀ i, ∀ᵐ x ∂κ i, |x| ≤ B) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi κ).real {y | t ≤ |Real.log (∫ t, Real.exp (s * a t ⬝ᵥ y) ∂G) -
      ∫ y, Real.log (∫ t, Real.exp (s * a t ⬝ᵥ y) ∂G) ∂Measure.pi κ|} ≤
      4 * Real.exp (-(t / (2 * B * (s * √d))) ^ 2 / 256) := by
  have hE (y : ι → ℝ) := integrable_exp_mul_dotProduct (G := G) ha had s y
  have hconv : ConvexOn ℝ univ fun y : EuclideanSpace ℝ ι =>
      Real.log (∫ t, Real.exp (s * a t ⬝ᵥ y.ofLp) ∂G) := by
    refine convexOn_log_integral_exp convex_univ (fun t => ⟨convex_univ, fun y _ z _ p q _ _ _ =>
      le_of_eq ?_⟩) fun y _ => hE _
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  have hL : LipschitzWith (Real.toNNReal (s * √d)) fun y : EuclideanSpace ℝ ι =>
      Real.log (∫ t, Real.exp (s * a t ⬝ᵥ y.ofLp) ∂G) := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    refine abs_log_integral_exp_sub_le (hE _) (hE _) (.of_forall fun t => ?_)
    have h : |s * a t ⬝ᵥ y.ofLp - s * a t ⬝ᵥ z.ofLp| = s * |a t ⬝ᵥ (y.ofLp - z.ofLp)| := by
      rw [← mul_sub, ← dotProduct_sub, abs_mul, abs_of_nonneg hs]
    rw [h, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Real.abs_dotProduct_le_sqrt_mul_of_dotProduct_self_le
      (had t) _).trans_eq ?_) hs
    rw [EuclideanSpace.dist_eq]
    simp [dotProduct, Real.dist_eq, sq]
  have key := measureReal_le_abs_sub_integral_le_of_quasiconvexOn
    (iIndepFun_pi (μ := κ) (X := fun _ x => x) fun _ => aemeasurable_id)
    (fun i => (measurable_pi_apply i).aemeasurable) (a := fun _ => -B) (b := fun _ => B)
    (w := 2 * B) (by positivity) (fun _ => by linarith)
    (fun i => (measurePreserving_eval κ i).quasiMeasurePreserving.ae
      ((hκB i).mono fun x hx => abs_le.1 hx)) hconv.quasiconvexOn hL ht
  rwa [Real.coe_toNNReal _ (by positivity)] at key

/-- A linear form of independent centered coordinates in `[-B, B]` is sub-Gaussian. -/
theorem integral_exp_mul_dotProduct_pi_le {x : ι → ℝ} (hx : x ⬝ᵥ x ≤ d)
    (hκB : ∀ i, ∀ᵐ x ∂κ i, |x| ≤ B) (hκ0 : ∀ i, ∫ x, x ∂κ i = 0) (s : ℝ) :
    ∫ y, Real.exp (s * x ⬝ᵥ y) ∂Measure.pi κ ≤ Real.exp (d * B ^ 2 * s ^ 2 / 2) := by
  have h1 (i : ι) : HasSubgaussianMGF (fun y : ι → ℝ => y i) ((‖B - -B‖₊ / 2) ^ 2)
      (Measure.pi κ) :=
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval κ i).quasiMeasurePreserving.ae
        ((hκB i).mono fun x hx => abs_le.1 hx))
      ((integral_comp_eval (μ := κ) (i := i) (f := fun x : ℝ => x) aestronglyMeasurable_id).trans
        (hκ0 i))
  have h2 := ((iIndepFun_pi (μ := κ) (X := fun _ x => x)
    fun _ => aemeasurable_id).integral_exp_mul_dotProduct_le h1 x s).2
  have h3 : (‖B - -B‖ / 2) ^ 2 = B ^ 2 := by
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    ring
  have h4 : ∑ i, x i ^ 2 ≤ d := le_of_eq_of_le (by simp only [dotProduct, sq]) hx
  simp only [dotProduct_comm x]
  refine h2.trans (Real.exp_le_exp.2 ?_)
  push_cast
  rw [h3]
  linarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ B ^ 2 * s ^ 2 / 2)]

/-- **The exponential integral is rarely large.** Its mean is at most `exp (d B ^ 2 s ^ 2 / 2)`. -/
private theorem mul_measureReal_le_integral_exp_le (ha : Measurable a)
    (had : ∀ t, a t ⬝ᵥ a t ≤ d) (hκB : ∀ i, ∀ᵐ x ∂κ i, |x| ≤ B) (hκ0 : ∀ i, ∫ x, x ∂κ i = 0)
    (s z : ℝ) :
    z * (Measure.pi κ).real {y | z ≤ ∫ t, Real.exp (s * a t ⬝ᵥ y) ∂G} ≤
      Real.exp (d * B ^ 2 * s ^ 2 / 2) := by
  have hm : Measurable fun p : (ι → ℝ) × T => Real.exp (s * a p.2 ⬝ᵥ p.1) :=
    (((ha.comp measurable_snd).dotProduct measurable_fst).const_mul s).exp
  have hi : Integrable (fun p : (ι → ℝ) × T => Real.exp (s * a p.2 ⬝ᵥ p.1))
      ((Measure.pi κ).prod G) := by
    refine .of_bound hm.aestronglyMeasurable (Real.exp (|s| * (√d * (B * √(Fintype.card ι)))))
      ((Measure.quasiMeasurePreserving_fst.ae (Measure.ae_pi_of_ae hκB)).mono fun p hp => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ((abs_mul _ _).trans_le ?_))
    exact mul_le_mul_of_nonneg_left (abs_dotProduct_le_of_forall_abs_le (had _) hp) (abs_nonneg s)
  refine (mul_meas_ge_le_integral_of_nonneg (.of_forall fun y => integral_nonneg fun t =>
    (Real.exp_pos _).le) hi.integral_prod_left z).trans ?_
  rw [integral_integral_swap hi]
  simpa using integral_mono hi.swap.integral_prod_left (integrable_const _) fun t =>
    integral_exp_mul_dotProduct_pi_le (had t) hκB hκ0 s

/-- **A half-space of small mass gives a small exponential integral.** If `{τ ≤ v}` has mass at most
`exp (-l)` and `∫ exp (2 s v) < exp (l / 2)`, then `log ∫ exp (s v) ≤ s τ + log 2`. -/
theorem log_integral_exp_le_of_measureReal_le {v : T → ℝ} (hv : Measurable v) {l τ : ℝ}
    (hs : 0 ≤ s) (hτ : 0 ≤ τ) (hl : 0 ≤ l) (h1 : Integrable (fun t => Real.exp (s * v t)) G)
    (h2 : Integrable (fun t => Real.exp (2 * s * v t)) G)
    (hY : G.real {t | τ ≤ v t} ≤ Real.exp (-l))
    (hZ : ∫ t, Real.exp (2 * s * v t) ∂G ≤ Real.exp (l / 2)) :
    Real.log (∫ t, Real.exp (s * v t) ∂G) ≤ s * τ + Real.log 2 := by
  have hm : MeasurableSet {t | τ ≤ v t} := measurableSet_le measurable_const hv
  have hj := (integrable_const (Real.exp (l / 2) / 2)).indicator (μ := G) hm
  -- on the half-space use `2 x ≤ exp (l / 2) + exp (-l / 2) x ^ 2`
  have hpt (t : T) : Real.exp (s * v t) ≤ Real.exp (s * τ) +
      ({t | τ ≤ v t}.indicator (fun _ => Real.exp (l / 2) / 2) t +
        Real.exp (-(l / 2)) / 2 * Real.exp (2 * s * v t)) := by
    by_cases ht : τ ≤ v t
    · rw [indicator_of_mem (show t ∈ {t | τ ≤ v t} from ht)]
      have e1 : Real.exp (2 * s * v t) = Real.exp (s * v t) ^ 2 := by
        rw [← Real.exp_natCast_mul]; ring_nf
      have e2 : Real.exp (l / 2) * Real.exp (-(l / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h3 := mul_nonneg (Real.exp_pos (l / 2)).le
        (sq_nonneg (1 - Real.exp (-(l / 2)) * Real.exp (s * v t)))
      have h4 : Real.exp (l / 2) * (1 - Real.exp (-(l / 2)) * Real.exp (s * v t)) ^ 2 =
          Real.exp (l / 2) - 2 * Real.exp (s * v t) +
            Real.exp (-(l / 2)) * Real.exp (s * v t) ^ 2 := by
        linear_combination (-2 * Real.exp (s * v t) + Real.exp (-(l / 2)) *
          Real.exp (s * v t) ^ 2) * e2
      rw [e1]
      linarith [Real.exp_pos (s * τ)]
    · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (not_le.1 ht).le hs)) (add_nonneg (indicator_nonneg
          (fun _ _ => by positivity) _) (by positivity))
  have h3 := integral_mono h1 ((integrable_const _).add (hj.add (h2.const_mul _))) hpt
  have e0 : ∫ t, ({t | τ ≤ v t}.indicator (fun _ => Real.exp (l / 2) / 2) t +
      Real.exp (-(l / 2)) / 2 * Real.exp (2 * s * v t)) ∂G =
      G.real {t | τ ≤ v t} * (Real.exp (l / 2) / 2) +
        Real.exp (-(l / 2)) / 2 * ∫ t, Real.exp (2 * s * v t) ∂G := by
    rw [integral_add hj (h2.const_mul _), integral_indicator_const _ hm, integral_const_mul,
      smul_eq_mul]
  simp only [Pi.add_apply] at h3
  rw [integral_const_add_of_isProbabilityMeasure _ _ _ (hj.fun_add (h2.const_mul _)), e0] at h3
  have h4 := mul_le_mul_of_nonneg_right hY (by positivity : 0 ≤ Real.exp (l / 2) / 2)
  have h5 := mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ Real.exp (-(l / 2)) / 2)
  have e3 : Real.exp (-l) * (Real.exp (l / 2) / 2) ≤ 1 / 2 := by
    rw [mul_div_assoc', ← Real.exp_add]
    have := Real.exp_le_one_iff.2 (by linarith : -l + l / 2 ≤ 0)
    linarith
  have e4 : Real.exp (-(l / 2)) / 2 * Real.exp (l / 2) = 1 / 2 := by
    rw [div_mul_eq_mul_div, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h6 : 1 ≤ Real.exp (s * τ) := Real.one_le_exp (mul_nonneg hs hτ)
  rw [← Real.log_exp (s * τ), ← Real.log_mul (Real.exp_pos _).ne' two_ne_zero]
  exact Real.log_le_log (integral_exp_pos h1) (by linarith)

/-- **The mass of a half-space at one scale.** The mean of `log ∫ exp (s (a t ⬝ᵥ y)) dG` is at least
`2 E`. If the half-space has a mass at most `exp (-l)`, then either this function is at most `E`,
or `∫ exp (2 s (a t ⬝ᵥ y)) dG` is larger than `exp (l / 2)`. -/
private theorem measureReal_halfspace_le_exp_add (ha : Measurable a) (had : ∀ t, a t ⬝ᵥ a t ≤ d)
    (hB : 0 < B) (hs : 0 ≤ s) (hκB : ∀ i, ∀ᵐ x ∂κ i, |x| ≤ B) (hκ0 : ∀ i, ∫ x, x ∂κ i = 0)
    {E l τ : ℝ} (hE0 : 0 ≤ E)
    (hE : 2 * E ≤ ∫ y, Real.log (∫ t, Real.exp (s * a t ⬝ᵥ y) ∂G) ∂Measure.pi κ) (hτ : 0 ≤ τ)
    (hl : 0 ≤ l) (hsτ : s * τ + Real.log 2 ≤ E) :
    (Measure.pi κ).real {y | G.real {t | τ ≤ a t ⬝ᵥ y} ≤ Real.exp (-l)} ≤
      Real.exp (2 * d * B ^ 2 * s ^ 2 - l / 2) +
        4 * Real.exp (-(E / (2 * B * (s * √d))) ^ 2 / 256) := by
  have h1 := mul_measureReal_le_integral_exp_le (G := G) ha had hκB hκ0 (2 * s) (Real.exp (l / 2))
  have h2 := measureReal_le_abs_log_integral_exp_dotProduct_sub_integral_le (G := G) ha had hB hs
    hκB hE0
  have h3 : (Measure.pi κ).real {y | Real.exp (l / 2) ≤ ∫ t, Real.exp (2 * s * a t ⬝ᵥ y) ∂G} ≤
      Real.exp (2 * d * B ^ 2 * s ^ 2 - l / 2) := by
    rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _)]
    exact h1.trans_eq (congrArg Real.exp (by ring))
  refine le_trans ?_ (add_le_add h3 h2)
  refine (measureReal_mono fun y hy => ?_).trans (measureReal_union_le _ _)
  rcases le_total (Real.exp (l / 2)) (∫ t, Real.exp (2 * s * a t ⬝ᵥ y) ∂G) with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    have h4 := log_integral_exp_le_of_measureReal_le (ha.dotProduct measurable_const) hs hτ hl
      (integrable_exp_mul_dotProduct ha had s y) (integrable_exp_mul_dotProduct ha had (2 * s) y)
      hy h
    rw [mem_ofPred_eq, abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)

/-- The exponential bound for the energy is compensated by an exponentially small probability. -/
private theorem exp_mul_exp_neg_le_half {n δ : ℝ} (hd : 0 ≤ d) (hδ : 0 < δ) (hn : 2 / δ ≤ n)
    (h : 16 * (s ^ 2 * (d * B ^ 2)) ≤ δ ^ 2 * n) :
    Real.exp (2 * s * (√d * (B * √n))) * Real.exp (-(δ * n)) ≤ 1 / 2 := by
  have hn0 : 0 ≤ n := (by positivity : 0 ≤ 2 / δ).trans hn
  have h1 : 2 * s * (√d * (B * √n)) ≤ δ * n / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have e : (2 * s * (√d * (B * √n))) ^ 2 = 4 * (s ^ 2 * (√d ^ 2 * B ^ 2)) * √n ^ 2 := by ring
    rw [e, Real.sq_sqrt hd, Real.sq_sqrt hn0]
    linear_combination n / 4 * h
  have h2 : 2 ≤ δ * n := (div_le_iff₀' hδ).1 hn
  rw [← Real.exp_add]
  refine (Real.exp_le_exp.2 (by linarith : _ ≤ (-1 : ℝ))).trans ?_
  linarith [Real.exp_neg_one_lt_d9]

/-- The conditions of the growth theorem at the scale `s ^ 2 = l / (4 d B ^ 2 + 2)`. -/
private theorem scale_growth_le {n l δ R : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hn0 : 0 < n)
    (hsl : s ^ 2 * (4 * d * B ^ 2 + 2) = l) (h1 : B ^ 2 * R ^ 2 * l ≤ n) (h2 : 2 / δ ≤ n)
    (h3 : 4 / δ ^ 2 * l ≤ n) : s * B * (R / √n) ≤ 1 ∧
      Real.exp (2 * s * (√d * (B * √n))) * Real.exp (-(δ * n)) ≤ 1 / 2 := by
  have hr0 : 0 < √n := Real.sqrt_pos.2 hn0
  have h0 : 0 ≤ s ^ 2 * (d * B ^ 2) := by positivity
  constructor
  · rw [mul_div_assoc', div_le_one hr0]
    refine le_of_sq_le_sq ?_ hr0.le
    have h4 : s ^ 2 * (B ^ 2 * R ^ 2) ≤ l * (B ^ 2 * R ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg s]) (by positivity)
    rw [Real.sq_sqrt hn0.le]
    linarith [show (s * B * R) ^ 2 = s ^ 2 * (B ^ 2 * R ^ 2) by ring]
  · refine exp_mul_exp_neg_le_half hd.le hδ h2 ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
    linarith [sq_nonneg s]

/-- At the scale `s ^ 2 = l / K₀` the threshold `√l / K` contributes a small multiple of `s ^ 2`. -/
private theorem scale_mul_sqrt_div_add_log_two_le {l K K₀ θ : ℝ} (hθ : 0 < θ) (hK₀ : 1 ≤ K₀)
    (hK : 0 < K) (hl : 0 < l) (hsl : s ^ 2 * K₀ = l) (h1 : 768 * K₀ / θ ≤ K) (h2 : K ≤ l) :
    s * (√l / K) + Real.log 2 ≤ θ * s ^ 2 / 384 := by
  have h3 := h1.trans h2
  rw [div_le_iff₀ hθ] at h1 h3
  have hs2 : s ^ 2 = l / K₀ := by rw [← hsl]; field_simp
  have h4 : l / K ≤ θ * s ^ 2 / 768 := by
    rw [hs2, div_le_iff₀ hK]
    field_simp
    linarith
  have h5 : 1 ≤ θ * s ^ 2 / 768 := by
    rw [hs2]
    field_simp
    linarith
  have h6 : s * √l ≤ l := by
    refine le_of_sq_le_sq ?_ hl.le
    rw [mul_pow, Real.sq_sqrt hl.le, hs2, sq]
    exact mul_le_mul_of_nonneg_right (div_le_self hl.le hK₀) hl.le
  have h7 := div_le_div_of_nonneg_right h6 hK.le
  rw [mul_div_assoc] at h7
  linarith [Real.log_two_lt_d9]

/-- The two error terms at the scale `s ^ 2 = l / (4 d B ^ 2 + 2)`. -/
private theorem scale_exp_neg_le {l K θ : ℝ} (hd : 0 < d) (hB : 0 < B) (hθ : 0 < θ) (hl0 : 0 < l)
    (hs0 : 0 < s) (hsl : s ^ 2 * (4 * d * B ^ 2 + 2) = l) (h1 : 4 * d * B ^ 2 + 2 ≤ K)
    (h2 : 768 ^ 2 * 256 * (B ^ 2 * d * (4 * d * B ^ 2 + 2)) / θ ^ 2 ≤ K) :
    Real.exp (2 * d * B ^ 2 * s ^ 2 - l / 2) ≤ Real.exp (-(l / K)) ∧
      Real.exp (-(θ * s ^ 2 / 384 / (2 * B * (s * √d))) ^ 2 / 256) ≤ Real.exp (-(l / K)) := by
  set K₀ : ℝ := 4 * d * B ^ 2 + 2 with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  have hs2 : s ^ 2 = l / K₀ := by rw [← hsl]; field_simp
  constructor <;> refine Real.exp_le_exp.2 ?_
  · have h3 : l / K ≤ l / K₀ := div_le_div_of_nonneg_left hl0.le hK₀0 h1
    rw [← hs2] at h3
    linarith [show 2 * d * B ^ 2 * s ^ 2 - l / 2 = -s ^ 2 by rw [← hsl, hK₀]; ring]
  · have h3 := div_le_div_of_nonneg_left hl0.le (by positivity) h2
    have h4 : (θ * s ^ 2 / 384 / (2 * B * (s * √d))) ^ 2 =
        θ ^ 2 * s ^ 2 / (768 ^ 2 * (B ^ 2 * √d ^ 2)) := by field_simp; norm_num
    rw [neg_div, h4, Real.sq_sqrt hd.le, hs2]
    refine neg_le_neg (h3.trans_eq ?_)
    field_simp

/-- **The lower tail of the mass of a half-space for a bounded random direction.** Let `d`, `B`,
`R`, `θ`, `δ` be given. There is a constant `K` with the following property. Let `G` be a
probability measure and `a t` vectors of `ℝ^n` with `|a t| ^ 2 ≤ d`. Let `g i` be `1`-Lipschitz
functions with an oscillation of at most `2 R / √n`, for example truncations, and let
`∑ i ∈ I, (g i (a t i) - g i (a t' i)) ^ 2 ≤ θ` with probability at most `exp (-δ n)` for `G × G`.
Let `y` have independent coordinates in `[-B, B]` of mean `0`, with second moment at least `1 / 2`
for `i ∈ I`. Then `P (G {t | √l / K ≤ a t ⬝ᵥ y} ≤ exp (-l)) ≤ K exp (-l / K)` for
`K ≤ l ≤ n / K`. -/
theorem exists_forall_measureReal_halfspace_le_exp {d B θ δ : ℝ} (R : ℝ) (hd : 0 < d) (hB : 0 < B)
    (hθ : 0 < θ) (hδ : 0 < δ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ {T : Type*} [MeasurableSpace T] {G : Measure T}
      [IsProbabilityMeasure G] {ι : Type*} [Fintype ι] {a : T → ι → ℝ} {κ : ι → Measure ℝ}
      [∀ i, IsProbabilityMeasure (κ i)] {g : ι → ℝ → ℝ} {I : Finset ι}, Measurable a →
      (∀ t, a t ⬝ᵥ a t ≤ d) → (∀ i, LipschitzWith 1 (g i)) →
      (∀ i x y, |g i x - g i y| ≤ 2 * (R / √(Fintype.card ι))) → (∀ i, ∀ᵐ x ∂κ i, |x| ≤ B) →
      (∀ i, ∫ x, x ∂κ i = 0) → (∀ i ∈ I, 1 / 2 ≤ ∫ x, x ^ 2 ∂κ i) →
      (G.prod G).real {q | ∑ i ∈ I, (g i (a q.1 i) - g i (a q.2 i)) ^ 2 ≤ θ} ≤
        Real.exp (-(δ * Fintype.card ι)) →
      ∀ l ∈ Icc K (Fintype.card ι / K),
        (Measure.pi κ).real {y | G.real {t | √l / K ≤ a t ⬝ᵥ y} ≤ Real.exp (-l)} ≤
          K * Real.exp (-(l / K)) := by
  set K₀ : ℝ := 4 * d * B ^ 2 + 2 with hK₀
  have hK₀2 : 2 ≤ K₀ := by rw [hK₀]; linarith [show 0 ≤ 4 * d * B ^ 2 by positivity]
  set Q : ℝ := 768 ^ 2 * 256 * (B ^ 2 * d * K₀) / θ ^ 2 with hQ
  obtain ⟨q1, q2, q3, q4, q5⟩ : 0 ≤ B ^ 2 * R ^ 2 ∧ 0 ≤ 4 / δ ^ 2 ∧ 0 ≤ 2 / δ ∧
    0 ≤ 768 * K₀ / θ ∧ 0 ≤ Q := ⟨by positivity, by positivity, by positivity, by positivity,
      by positivity⟩
  refine ⟨5 + K₀ + B ^ 2 * R ^ 2 + 4 / δ ^ 2 + 2 / δ + 768 * K₀ / θ + Q, by linarith, ?_⟩
  intro T _ G _ ι _ a κ _ g I ha had hg hgr hκB hκ0 hκ2 hG l hl
  set K : ℝ := 5 + K₀ + B ^ 2 * R ^ 2 + 4 / δ ^ 2 + 2 / δ + 768 * K₀ / θ + Q with hK
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hK0 : 0 < K := by linarith
  have hl0 : 0 < l := hK0.trans_le hl.1
  have hln : l * K ≤ n := (le_div_iff₀ hK0).1 hl.2
  have hn0 : 0 < n := (mul_pos hl0 hK0).trans_le hln
  set s : ℝ := √(l / K₀) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = l / K₀ := Real.sq_sqrt (by positivity)
  have hsl : s ^ 2 * K₀ = l := by rw [hs2, div_mul_cancel₀ _ (by positivity)]
  have hK0' {z : ℝ} (hz : z ≤ K) : z * l ≤ n :=
    (mul_le_mul_of_nonneg_right hz hl0.le).trans ((mul_comm K l).trans_le hln)
  have hKn : K ≤ n := (le_mul_of_one_le_right hK0.le (by linarith [hl.1])).trans
    ((mul_comm K l).trans_le hln)
  obtain ⟨hsr, hβ⟩ := scale_growth_le (R := R) hd hδ hn0 hsl (hK0' (by linarith))
    (by linarith) (hK0' (by linarith))
  have hE := mul_sq_le_integral_log_integral_exp_dotProduct (G := G) ha had hs0 hg hgr hκB hκ0
    one_half_pos.le hκ2 hsr hθ.le hG hβ
  have hsτ := scale_mul_sqrt_div_add_log_two_le hθ (by linarith) hK0 hl0 hsl
    (by linarith : 768 * K₀ / θ ≤ K) hl.1
  refine (measureReal_halfspace_le_exp_add (G := G) ha had hB hs0.le hκB hκ0
    (by positivity : 0 ≤ θ * s ^ 2 / 384) (le_trans (le_of_eq (by ring)) hE) (by positivity) hl0.le
    hsτ).trans ?_
  obtain ⟨e1, e2⟩ := scale_exp_neg_le hd hB hθ hl0 hs0 hsl (by linarith : K₀ ≤ K)
    (by linarith : Q ≤ K)
  calc _ ≤ 5 * Real.exp (-(l / K)) := by linarith
    _ ≤ K * Real.exp (-(l / K)) := by gcongr; linarith

end ProbabilityTheory
