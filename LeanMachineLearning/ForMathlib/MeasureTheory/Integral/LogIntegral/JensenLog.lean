/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.TangentGap
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Jensen's inequality for the logarithm

`𝔼 log f ≤ log 𝔼 f` for a positive integrable `f` with integrable logarithm on a probability
space, from the elementary bound `log x ≤ x / c + log c - 1`, which integrates to the tangent-line
bound `𝔼 log f ≤ log c + 𝔼 f / c - 1` for every `c > 0`
(`integral_log_le_log_add_integral_div_sub_one`). A bound `𝔼 f ^ r ≤ K` of a power moment, with a
real exponent `r` of any sign, gives `r 𝔼 log f ≤ log K`
(`mul_integral_log_le_log_of_integral_rpow_le`).

It gives **Gibbs' inequality** for densities (`integral_log_le_integral_log_withDensity`): the
expected log-likelihood under `h ν` is largest for the true density `h`.

On `(0, K]` the second derivative of the logarithm is at most `-1 / K ^ 2`. So the logarithm is
bounded by a parabola (`Real.log_le_log_add_div_sub_sq`), and Jensen's inequality improves by the
variance: `𝔼 log f ≤ log 𝔼 f - Var f / (2 K ^ 2)` if `0 < f ≤ K`
(`integral_log_le_log_integral_sub_variance`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

/-- **The logarithm is strongly concave on `(0, K]`:** its graph lies below the tangent at `m` by at
least `(u - m) ^ 2 / (2 K ^ 2)`. -/
theorem Real.log_le_log_add_div_sub_sq {u m K : ℝ} (hu : 0 < u) (huK : u ≤ K) (hm : 0 < m)
    (hmK : m ≤ K) :
    Real.log u ≤ Real.log m + (u - m) / m - (u - m) ^ 2 / (2 * K ^ 2) := by
  have hK : 0 < K := hu.trans_le huK
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (fun x => Real.log x + x ^ 2 / (2 * K ^ 2))
      (x⁻¹ + x / K ^ 2) x := by
    refine ((Real.hasDerivAt_log hx.ne').add ((hasDerivAt_pow 2 x).div_const _)).congr_deriv ?_
    field_simp
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hc : ConcaveOn ℝ (Set.Ioc 0 K) fun x => Real.log x + x ^ 2 / (2 * K ^ 2) := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ioc 0 K)
      (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx).1).differentiableAt.differentiableWithinAt) ?_
    intro x hx y hy hxy
    have hx := interior_subset hx
    have hy := interior_subset hy
    rw [(hd x hx.1).deriv, (hd y hy.1).deriv, ← sub_nonneg]
    have e : x⁻¹ + x / K ^ 2 - (y⁻¹ + y / K ^ 2) =
        (y - x) * (K ^ 2 - x * y) / (x * y * K ^ 2) := by
      have := hx.1.ne'
      have := hy.1.ne'
      field_simp
      ring
    rw [e]
    have := mul_le_mul hx.2 hy.2 hy.1.le hK.le
    exact div_nonneg (mul_nonneg (sub_nonneg.2 hxy) (by linarith))
      (mul_pos (mul_pos hx.1 hy.1) (pow_pos hK 2)).le
  have h := hc.le_add_mul_sub_of_hasDerivAt ⟨hm, hmK⟩ (hd m hm) ⟨hu, huK⟩
  have e : Real.log m + (u - m) / m - (u - m) ^ 2 / (2 * K ^ 2) =
      Real.log m + m ^ 2 / (2 * K ^ 2) + (m⁻¹ + m / K ^ 2) * (u - m) - u ^ 2 / (2 * K ^ 2) := by
    field_simp
    ring
  rw [e]
  linarith

namespace MeasureTheory

/-- An integrable function which is almost everywhere positive has a positive integral, if the
measure is not zero. -/
theorem integral_pos_of_ae_pos {α : Type*} {m : MeasurableSpace α} {μ : Measure α} [NeZero μ]
    {f : α → ℝ} (hpos : ∀ᵐ x ∂μ, 0 < f x) (hf : Integrable f μ) : 0 < ∫ x, f x ∂μ := by
  simpa using TauCeti.setIntegral_pos_of_ae_pos (s := Set.univ)
    (Measure.measure_univ_ne_zero.2 (NeZero.ne μ)) hf.integrableOn (by simpa using hpos)

/-- **Tangent-line bound for `𝔼 log f`:** for every `c > 0`, an a.e. positive integrable `f` with
integrable logarithm on a probability space satisfies `𝔼 log f ≤ log c + 𝔼 f / c - 1`
(integrate `log x ≤ log c + x / c - 1`). -/
theorem integral_log_le_log_add_integral_div_sub_one {Ω' : Type*} {m : MeasurableSpace Ω'}
    {P : Measure Ω'} [IsProbabilityMeasure P] {f : Ω' → ℝ} {c : ℝ} (hc : 0 < c)
    (hpos : ∀ᵐ ω ∂P, 0 < f ω) (hf : Integrable f P)
    (hlog : Integrable (fun ω => Real.log (f ω)) P) :
    ∫ ω, Real.log (f ω) ∂P ≤ Real.log c + (∫ ω, f ω ∂P) / c - 1 := by
  have hpt : ∀ᵐ ω ∂P, Real.log (f ω) ≤ f ω / c - 1 + Real.log c := hpos.mono fun ω h => by
    have := Real.log_le_sub_one_of_pos (div_pos h hc)
    rw [Real.log_div h.ne' hc.ne'] at this
    linarith
  have h1 : Integrable (fun ω => f ω / c - 1) P := (hf.div_const c).sub (integrable_const _)
  calc ∫ ω, Real.log (f ω) ∂P ≤ ∫ ω, (f ω / c - 1 + Real.log c) ∂P :=
        integral_mono_ae hlog (h1.add (integrable_const _)) hpt
    _ = Real.log c + (∫ ω, f ω ∂P) / c - 1 := by
        rw [integral_add h1 (integrable_const _),
          integral_sub (hf.div_const c) (integrable_const _), integral_div]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        ring

/-- **Jensen for the logarithm:** for an a.e. positive integrable `f` with integrable logarithm
on a probability space, `𝔼 log f ≤ log 𝔼 f`.  (The tangent-line bound at `c = 𝔼 f`.) -/
theorem integral_log_le_log_integral_of_ae_pos {Ω' : Type*} {m : MeasurableSpace Ω'}
    {P : Measure Ω'} [IsProbabilityMeasure P] {f : Ω' → ℝ} (hpos : ∀ᵐ ω ∂P, 0 < f ω)
    (hf : Integrable f P)
    (hlog : Integrable (fun ω => Real.log (f ω)) P) :
    ∫ ω, Real.log (f ω) ∂P ≤ Real.log (∫ ω, f ω ∂P) := by
  have hc : 0 < ∫ ω, f ω ∂P := integral_pos_of_ae_pos hpos hf
  have := integral_log_le_log_add_integral_div_sub_one hc hpos hf hlog
  rwa [div_self hc.ne', add_sub_cancel_right] at this

/-- **Jensen for the logarithm, with a bound on the mean:** `𝔼 log f ≤ log K` if `𝔼 f ≤ K`. -/
theorem integral_log_le_log_of_integral_le {Ω' : Type*} {m : MeasurableSpace Ω'}
    {P : Measure Ω'} [IsProbabilityMeasure P] {f : Ω' → ℝ} {K : ℝ} (hpos : ∀ᵐ ω ∂P, 0 < f ω)
    (hf : Integrable f P) (hlog : Integrable (fun ω => Real.log (f ω)) P)
    (hK : ∫ ω, f ω ∂P ≤ K) :
    ∫ ω, Real.log (f ω) ∂P ≤ Real.log K :=
  (integral_log_le_log_integral_of_ae_pos hpos hf hlog).trans
    (Real.log_le_log (integral_pos_of_ae_pos hpos hf) hK)

/-- **Jensen for the logarithm, from a power moment:** if `𝔼 f ^ r ≤ K` for a real exponent `r` of
any sign, then `r 𝔼 log f ≤ log K`. For `r < 0` this is a lower bound of `𝔼 log f` from a negative
moment. -/
theorem mul_integral_log_le_log_of_integral_rpow_le {Ω' : Type*} {m : MeasurableSpace Ω'}
    {P : Measure Ω'} [IsProbabilityMeasure P] {f : Ω' → ℝ} {r K : ℝ} (hpos : ∀ᵐ ω ∂P, 0 < f ω)
    (hf : Integrable (fun ω => f ω ^ r) P) (hlog : Integrable (fun ω => Real.log (f ω)) P)
    (hK : ∫ ω, f ω ^ r ∂P ≤ K) :
    r * ∫ ω, Real.log (f ω) ∂P ≤ Real.log K := by
  have h : (fun ω => Real.log (f ω ^ r)) =ᵐ[P] fun ω => r * Real.log (f ω) :=
    hpos.mono fun ω hω => Real.log_rpow hω r
  rw [← integral_const_mul, ← integral_congr_ae h]
  exact integral_log_le_log_of_integral_le (hpos.mono fun ω hω => Real.rpow_pos_of_pos hω r) hf
    ((hlog.const_mul r).congr h.symm) hK

/-- **Jensen for the logarithm:** for a positive integrable `f` with integrable logarithm on a
probability space, `𝔼 log f ≤ log 𝔼 f`. -/
theorem integral_log_le_log_integral {Ω' : Type*} {m : MeasurableSpace Ω'} {P : Measure Ω'}
    [IsProbabilityMeasure P] {f : Ω' → ℝ} (hpos : ∀ ω, 0 < f ω) (hf : Integrable f P)
    (hlog : Integrable (fun ω => Real.log (f ω)) P) :
    ∫ ω, Real.log (f ω) ∂P ≤ Real.log (∫ ω, f ω ∂P) :=
  integral_log_le_log_integral_of_ae_pos (ae_of_all _ hpos) hf hlog

/-- **Gibbs' inequality for densities.** Let `h` be the density of a probability measure with
respect to `ν`, and let `g > 0` have `∫ g ∂ν ≤ 1`. If the data are drawn from `h ν`, the expected
log-likelihood of `g` is at most the one of `h`. -/
theorem integral_log_le_integral_log_withDensity {Y : Type*} {m : MeasurableSpace Y}
    {ν : Measure Y} {g h : Y → ℝ} (hhm : AEMeasurable h ν) (hg : ∀ᵐ y ∂ν, 0 < g y)
    (hh : ∀ᵐ y ∂ν, 0 < h y) (hgi : Integrable g ν) (hg1 : ∫ y, g y ∂ν ≤ 1)
    [IsProbabilityMeasure (ν.withDensity fun y => ENNReal.ofReal (h y))]
    (hlg : Integrable (fun y => Real.log (g y)) (ν.withDensity fun y => ENNReal.ofReal (h y)))
    (hlh : Integrable (fun y => Real.log (h y)) (ν.withDensity fun y => ENNReal.ofReal (h y))) :
    ∫ y, Real.log (g y) ∂ν.withDensity (fun y => ENNReal.ofReal (h y)) ≤
      ∫ y, Real.log (h y) ∂ν.withDensity (fun y => ENNReal.ofReal (h y)) := by
  have hac := withDensity_absolutelyContinuous ν fun y => ENNReal.ofReal (h y)
  have hfin : ∀ᵐ y ∂ν, ENNReal.ofReal (h y) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have he : ∀ᵐ y ∂ν, (ENNReal.ofReal (h y)).toReal • (g y / h y) = g y := by
    filter_upwards [hh] with y hy
    rw [ENNReal.toReal_ofReal hy.le, smul_eq_mul, mul_div_cancel₀ _ hy.ne']
  have hlog : (fun y => Real.log (g y / h y)) =ᵐ[ν.withDensity fun y => ENNReal.ofReal (h y)]
      fun y => Real.log (g y) - Real.log (h y) := by
    filter_upwards [hac.ae_le hg, hac.ae_le hh] with y h1 h2 using Real.log_div h1.ne' h2.ne'
  have key := integral_log_le_log_of_integral_le (K := 1)
    (P := ν.withDensity fun y => ENNReal.ofReal (h y)) (f := fun y => g y / h y)
    (by filter_upwards [hac.ae_le hg, hac.ae_le hh] with y h1 h2 using div_pos h1 h2)
    ((integrable_withDensity_iff_integrable_smul₀' hhm.ennreal_ofReal hfin).2
      (hgi.congr (he.mono fun _ h => h.symm)))
    ((hlg.sub hlh).congr hlog.symm)
    (by rwa [integral_withDensity_eq_integral_toReal_smul₀ hhm.ennreal_ofReal hfin,
      integral_congr_ae he])
  rw [integral_congr_ae hlog, integral_sub hlg hlh, Real.log_one] at key
  exact sub_nonpos.1 key

/-- **Jensen's inequality for the logarithm with a variance term:** for a function `f` with values
almost surely in `(0, K]` on a probability space, `𝔼 log f ≤ log 𝔼 f - Var f / (2 K ^ 2)`. -/
theorem integral_log_le_log_integral_sub_variance {Ω' : Type*} {m : MeasurableSpace Ω'}
    {P : Measure Ω'} [IsProbabilityMeasure P] {f : Ω' → ℝ} {K : ℝ} (hf : AEMeasurable f P)
    (hpos : ∀ᵐ ω ∂P, 0 < f ω) (hK : ∀ᵐ ω ∂P, f ω ≤ K)
    (hlog : Integrable (fun ω => Real.log (f ω)) P) :
    ∫ ω, Real.log (f ω) ∂P ≤ Real.log (∫ ω, f ω ∂P) - Var[f; P] / (2 * K ^ 2) := by
  have hb : ∀ᵐ ω ∂P, ‖f ω‖ ≤ K := by
    filter_upwards [hpos, hK] with ω h0 h1
    rwa [Real.norm_of_nonneg h0.le]
  have hi : Integrable f P := .of_bound hf.aestronglyMeasurable K hb
  have h2 : MemLp f 2 P := .of_bound hf.aestronglyMeasurable K hb
  set c := ∫ ω, f ω ∂P with hc
  have hc0 : 0 < c := integral_pos_of_ae_pos hpos hi
  have hcK : c ≤ K := by simpa using integral_mono_ae hi (integrable_const K) hK
  have hs : Integrable (fun ω => (f ω - c) ^ 2) P := (h2.sub (memLp_const c)).integrable_sq
  have hl : Integrable (fun ω => (f ω - c) / c) P := (hi.sub (integrable_const c)).div_const c
  calc ∫ ω, Real.log (f ω) ∂P
      ≤ ∫ ω, (Real.log c + (f ω - c) / c - (f ω - c) ^ 2 / (2 * K ^ 2)) ∂P :=
        integral_mono_ae hlog (((integrable_const _).add hl).sub (hs.div_const _)) <| by
          filter_upwards [hpos, hK] with ω h0 h1
          exact Real.log_le_log_add_div_sub_sq h0 h1 hc0 hcK
    _ = Real.log c - Var[f; P] / (2 * K ^ 2) := by
        have h1 : Integrable (fun ω => Real.log c + (f ω - c) / c) P := (integrable_const _).add hl
        rw [integral_sub h1 (hs.div_const _), integral_add (integrable_const _) hl, integral_div,
          integral_div, integral_sub hi (integrable_const _), variance_eq_integral hf]
        simp [← hc]

end MeasureTheory
