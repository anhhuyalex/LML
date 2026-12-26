/-
Copyright (c) 2026 LeanMachineLearning contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.DerivUnderIntegralCompact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A logarithmic singularity in two dimensions

For `F β = ∫∫ log (t β + B β * u x + C β * u y)` over a square `[-r, r]²`, where `B, C > 0`,
`u x` is comparable to `x²` and `t ≥ 0` vanishes to second order at `β₀`, the function `F` is not
twice continuously differentiable at `β₀`: its second derivative tends to `+∞` like
`∫∫ (x² + y² + t)⁻¹ ~ π log (1 / t)`.

This is the form of the singularity of Onsager's free energy at the critical temperature.

## Main results

* `MeasureTheory.not_contDiffAt_two_integral_log`: `F` is not `C²` at `β₀`, since its second
  derivative tends to `+∞` there.
-/

@[expose] public section

open MeasureTheory Set Filter Real intervalIntegral Function
open scoped Topology Interval

namespace MeasureTheory

/-- `∫_{-r}^{r} dx / (s + k x²) ≤ π / √(k s)`. -/
private lemma integral_inv_add_mul_sq_le {s k r : ℝ} (hs : 0 < s) (hk : 0 < k) :
    ∫ x in -r..r, (s + k * x ^ 2)⁻¹ ≤ π / √(k * s) := by
  set c := √(k / s) with hc
  have hc0 : 0 < c := sqrt_pos.2 (div_pos hk hs)
  have h (x : ℝ) : (s + k * x ^ 2)⁻¹ = s⁻¹ * (1 + (c * x) ^ 2)⁻¹ := by
    rw [mul_pow, hc, sq_sqrt (div_pos hk hs).le, ← mul_inv]
    congr 1
    field_simp
  have hsc : s * c = √(k * s) := by
    rw [hc, show k * s = s ^ 2 * (k / s) by field_simp, sqrt_mul (sq_nonneg _), sqrt_sq hs.le]
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x ↦ (1 + x ^ 2)⁻¹) hc0.ne',
    integral_inv_one_add_sq, smul_eq_mul, ← mul_assoc, ← mul_inv, ← hsc, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (mul_nonneg hs.le hc0.le))
  linarith [arctan_lt_pi_div_two (c * r), neg_pi_div_two_lt_arctan (c * -r)]

/-- A `C²` function has two derivatives, the second one continuous, near the point. -/
private lemma eventually_hasDerivAt_two {f : ℝ → ℝ} {β₀ : ℝ} (hf : ContDiffAt ℝ 2 f β₀) :
    ∀ᶠ β in 𝓝 β₀, HasDerivAt f (deriv f β) β ∧
      HasDerivAt (deriv f) (deriv (deriv f) β) β ∧ ContinuousAt (deriv (deriv f)) β := by
  obtain ⟨V, hV, hfV⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨W, hWV, hWo, hβ₀W⟩ := mem_nhds_iff.1 hV
  have h : ContDiffOn ℝ 2 f W := hfV.mono hWV
  have h' : ContDiffOn ℝ 1 (deriv f) W := h.deriv_of_isOpen hWo (by norm_num)
  have h'' : ContDiffOn ℝ 0 (deriv (deriv f)) W := h'.deriv_of_isOpen hWo (by norm_num)
  filter_upwards [hWo.mem_nhds hβ₀W] with β hβ
  exact ⟨((h.differentiableOn (by norm_num)).differentiableAt (hWo.mem_nhds hβ)).hasDerivAt,
    ((h'.differentiableOn one_ne_zero).differentiableAt (hWo.mem_nhds hβ)).hasDerivAt,
    h''.continuousOn.continuousAt (hWo.mem_nhds hβ)⟩

/-- A function with `t β₀ = t' β₀ = 0` and `t'' ≥ m` on a convex set lies above the parabola. -/
private lemma mul_sq_div_two_le_of_le_deriv_deriv {t t' t'' : ℝ → ℝ} {m β₀ β : ℝ} {s : Set ℝ}
    (hs : Convex ℝ s) (hβ₀ : β₀ ∈ s) (hβ : β ∈ s) (hd1 : ∀ x ∈ s, HasDerivAt t (t' x) x)
    (hd2 : ∀ x ∈ s, HasDerivAt t' (t'' x) x) (hm : ∀ x ∈ s, m ≤ t'' x) (h0 : t β₀ = 0)
    (h1 : t' β₀ = 0) : m * (β - β₀) ^ 2 / 2 ≤ t β := by
  -- `t - m (β - β₀)² / 2` has a nondecreasing derivative vanishing at `β₀`.
  set g : ℝ → ℝ := fun x ↦ t x - m * (x - β₀) ^ 2 / 2 with hg
  set g' : ℝ → ℝ := fun x ↦ t' x - m * (x - β₀) with hg'
  have hdg (x) (hx : x ∈ s) : HasDerivAt g (g' x) x := by
    refine ((hd1 x hx).sub (((((hasDerivAt_id x).sub_const β₀).pow 2).const_mul m).div_const
      2)).congr_deriv ?_
    simp only [hg', id_eq]
    ring
  have hmono : MonotoneOn g' s := by
    have hdg' (x) (hx : x ∈ s) : HasDerivAt g' (t'' x - m) x := by
      refine ((hd2 x hx).sub (((hasDerivAt_id x).sub_const β₀).const_mul m)).congr_deriv ?_
      rw [mul_one]
    refine monotoneOn_of_hasDerivWithinAt_nonneg hs
      (fun x hx ↦ (hdg' x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hdg' x (interior_subset hx)).hasDerivWithinAt)
      fun x hx ↦ sub_nonneg.2 (hm x (interior_subset hx))
  have hg'0 : g' β₀ = 0 := by simp [hg', h1]
  have hsub : [[β₀, β]] ⊆ s := by
    rw [← segment_eq_uIcc]
    exact hs.segment_subset hβ₀ hβ
  have hgle : g β₀ ≤ g β := by
    have hcg : ContinuousOn g [[β₀, β]] := fun x hx ↦
      (hdg x (hsub hx)).continuousAt.continuousWithinAt
    rcases le_total β₀ β with h | h
    · rw [uIcc_of_le h] at hcg hsub
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcg
        (fun x hx ↦ (hdg x (hsub (interior_subset hx))).hasDerivWithinAt) (fun x hx ↦ ?_)
        (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
      rw [← hg'0]
      exact hmono hβ₀ (hsub (interior_subset hx)) (interior_subset hx).1
    · rw [uIcc_of_ge h] at hcg hsub
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hcg
        (fun x hx ↦ (hdg x (hsub (interior_subset hx))).hasDerivWithinAt) (fun x hx ↦ ?_)
        (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
      rw [← hg'0]
      exact hmono (hsub (interior_subset hx)) hβ₀ (interior_subset hx).2
  simpa [hg, h0] using hgle

/-- A nonnegative function with a nondegenerate minimum value `0` satisfies `t'² ≤ K t` nearby,
and it is positive away from the minimum. -/
private lemma eventually_sq_deriv_le {t : ℝ → ℝ} {β₀ : ℝ} (ht : ContDiffAt ℝ 2 t β₀)
    (h0 : t β₀ = 0) (h1 : deriv t β₀ = 0) (h2 : 0 < deriv (deriv t) β₀) :
    ∃ K, ∀ᶠ β in 𝓝[≠] β₀, 0 < t β ∧ deriv t β ^ 2 ≤ K * t β := by
  set m := deriv (deriv t) β₀ / 2 with hm
  set M := deriv (deriv t) β₀ * 2 with hM
  have hm0 : 0 < m := half_pos h2
  have hcont : ContinuousAt (deriv (deriv t)) β₀ :=
    (eventually_hasDerivAt_two ht).self_of_nhds.2.2
  have hev : ∀ᶠ β in 𝓝 β₀, (HasDerivAt t (deriv t β) β ∧
      HasDerivAt (deriv t) (deriv (deriv t) β) β) ∧ deriv (deriv t) β ∈ Icc m M :=
    ((eventually_hasDerivAt_two ht).mono fun β h ↦ ⟨h.1, h.2.1⟩).and (hcont.preimage_mem_nhds
      (Icc_mem_nhds (by linarith) (by linarith)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨2 * M ^ 2 / m, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds β₀ hε)]
    with β hne hβ
  have hsub : [[β₀, β]] ⊆ Metric.ball β₀ ε := by
    rw [← segment_eq_uIcc]
    exact (convex_ball _ _).segment_subset (Metric.mem_ball_self hε) hβ
  have hd1 (x) (hx : x ∈ Metric.ball β₀ ε) : HasDerivAt t (deriv t x) x := (hball x hx).1.1
  have hd2 (x) (hx : x ∈ Metric.ball β₀ ε) : HasDerivAt (deriv t) (deriv (deriv t) x) x :=
    (hball x hx).1.2
  have hlow : m * (β - β₀) ^ 2 / 2 ≤ t β :=
    mul_sq_div_two_le_of_le_deriv_deriv (convex_ball _ _) (Metric.mem_ball_self hε) hβ hd1 hd2
      (fun x hx ↦ (hball x hx).2.1) h0 h1
  have hpos : 0 < (β - β₀) ^ 2 := by
    have : β - β₀ ≠ 0 := sub_ne_zero.2 hne
    positivity
  have hlip : |deriv t β| ≤ M * |β - β₀| := by
    have := (convex_ball β₀ ε).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M)
      (fun x hx ↦ (hd2 x hx).hasDerivWithinAt) (fun x hx ↦ by
        rw [norm_eq_abs, abs_of_nonneg (hm0.le.trans (hball x hx).2.1)]
        exact (hball x hx).2.2) (Metric.mem_ball_self hε) hβ
    simpa [h1] using this
  refine ⟨lt_of_lt_of_le (by positivity) hlow, ?_⟩
  calc deriv t β ^ 2 ≤ (M * |β - β₀|) ^ 2 := sq_le_sq' (abs_le.1 hlip).1 (abs_le.1 hlip).2
    _ = 2 * M ^ 2 / m * (m * (β - β₀) ^ 2 / 2) := by
      rw [mul_pow, sq_abs]
      field_simp
    _ ≤ 2 * M ^ 2 / m * t β := mul_le_mul_of_nonneg_left hlow (by positivity)

section Square

variable {u : ℝ → ℝ} {r κ M : ℝ}

/-- The square `[-r, r]²` with Lebesgue measure. -/
local notation "μ[" r "]" =>
  Measure.prod (volume.restrict (Icc (-r : ℝ) r)) (volume.restrict (Icc (-r : ℝ) r))

private lemma ae_mem_square (r : ℝ) : ∀ᵐ p ∂μ[r], p ∈ Icc (-r) r ×ˢ Icc (-r) r := by
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)

private lemma integrable_of_continuousOn_square {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-r) r ×ˢ Icc (-r) r)) : Integrable f μ[r] := by
  rw [Measure.prod_restrict]
  exact hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private lemma integral_square {f : ℝ × ℝ → ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (Icc (-r) r ×ˢ Icc (-r) r)) :
    ∫ p, f p ∂μ[r] = ∫ x in -r..r, ∫ y in -r..r, f (x, y) := by
  have h : -r ≤ r := by linarith
  rw [integral_prod _ (integrable_of_continuousOn_square hf), integral_of_le h,
    ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only
  rw [integral_of_le h, ← integral_Icc_eq_integral_Ioc]

/-- `∫∫ s / (s + κ x² + κ y²)² ≤ π² / (2 κ)`, uniformly in `s > 0`. -/
private lemma integral_div_sq_le {s : ℝ} (hs : 0 < s) (hκ : 0 < κ) (hr : 0 ≤ r) :
    ∫ p, s / (s + κ * p.1 ^ 2 + κ * p.2 ^ 2) ^ 2 ∂μ[r] ≤ π ^ 2 / (2 * κ) := by
  set g : ℝ → ℝ := fun x ↦ (s / 2 + κ * x ^ 2)⁻¹ with hg
  have hpos (x : ℝ) : 0 < s / 2 + κ * x ^ 2 := by positivity
  have hgc : Continuous g := (by fun_prop : Continuous fun x ↦ s / 2 + κ * x ^ 2).inv₀
    fun x ↦ (hpos x).ne'
  have hle (p : ℝ × ℝ) :
      s / (s + κ * p.1 ^ 2 + κ * p.2 ^ 2) ^ 2 ≤ s / 4 * (g p.1 * g p.2) := by
    have h4 : 4 * ((s / 2 + κ * p.1 ^ 2) * (s / 2 + κ * p.2 ^ 2)) ≤
        (s + κ * p.1 ^ 2 + κ * p.2 ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (κ * p.1 ^ 2 - κ * p.2 ^ 2)]
    refine (div_le_div_of_nonneg_left hs.le (by have := hpos p.1; have := hpos p.2; positivity)
      h4).trans_eq ?_
    simp only [hg]
    field_simp
  have hint : ∫ x, g x ∂volume.restrict (Icc (-r) r) ≤ π / √(κ * (s / 2)) := by
    rw [integral_Icc_eq_integral_Ioc, ← integral_of_le (by linarith)]
    exact integral_inv_add_mul_sq_le (half_pos hs) hκ
  have h0 : 0 ≤ ∫ x, g x ∂volume.restrict (Icc (-r) r) :=
    integral_nonneg fun x ↦ (inv_pos.2 (hpos x)).le
  refine (integral_mono_of_nonneg (Eventually.of_forall fun p ↦ div_nonneg hs.le (sq_nonneg _))
    ((integrable_of_continuousOn_square (by fun_prop)).const_mul _)
    (Eventually.of_forall hle)).trans ?_
  rw [MeasureTheory.integral_const_mul, integral_prod_mul g g]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hint hint h0 (by positivity))
    (by positivity)).trans_eq ?_
  rw [div_mul_div_comm, mul_self_sqrt (by positivity), ← sq]
  field_simp
  ring

/-- `∫∫ 1 / (s + K x² + K y²)` diverges at least logarithmically as `s → 0`. -/
private lemma le_integral_inv {s K : ℝ} (hs : 0 < s) (hK : 0 < K) (hsr : √s ≤ r) :
    (log r - log √s) / (1 + 2 * K) ≤ ∫ p, (s + K * p.1 ^ 2 + K * p.2 ^ 2)⁻¹ ∂μ[r] := by
  have hs' : 0 < √s := sqrt_pos.2 hs
  have hr : 0 < r := hs'.trans_le hsr
  have hpos (x y : ℝ) : 0 < s + K * x ^ 2 + K * y ^ 2 := by positivity
  have hc : Continuous fun p : ℝ × ℝ ↦ (s + K * p.1 ^ 2 + K * p.2 ^ 2)⁻¹ :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ s + K * p.1 ^ 2 + K * p.2 ^ 2).inv₀
      fun p ↦ (hpos _ _).ne'
  rw [integral_square hr.le hc.continuousOn]
  set I : ℝ → ℝ := fun x ↦ ∫ y in -r..r, (s + K * x ^ 2 + K * y ^ 2)⁻¹ with hI
  have hIc : Continuous I :=
    continuous_parametric_intervalIntegral_of_continuous' (f := fun x y ↦
      (s + K * x ^ 2 + K * y ^ 2)⁻¹) hc _ _
  have hI0 (x : ℝ) : 0 ≤ I x :=
    intervalIntegral.integral_nonneg (by linarith) fun y _ ↦ (inv_pos.2 (hpos x y)).le
  have hlow (x : ℝ) (hx : x ∈ Icc √s r) : x⁻¹ / (1 + 2 * K) ≤ I x := by
    have hx0 : 0 < x := hs'.trans_le hx.1
    have hsx : s ≤ x ^ 2 := by
      nlinarith [sq_sqrt hs.le, mul_self_le_mul_self hs'.le hx.1]
    have hsub : ∫ y in (0 : ℝ)..x, (x ^ 2 * (1 + 2 * K))⁻¹ ≤ I x := by
      refine (integral_mono_on hx0.le intervalIntegrable_const
        ((hc.comp (Continuous.prodMk_right x)).intervalIntegrable _ _) fun y hy ↦ ?_).trans
        (integral_mono_interval (by linarith) hx0.le hx.2
          (Eventually.of_forall fun y ↦ (inv_pos.2 (hpos x y)).le)
          ((hc.comp (Continuous.prodMk_right x)).intervalIntegrable _ _))
      refine inv_anti₀ (hpos x y) ?_
      have : y ^ 2 ≤ x ^ 2 := by nlinarith [hy.1, hy.2]
      nlinarith
    refine le_trans (le_of_eq ?_) hsub
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
  have h1 : ∫ x in √s..r, x⁻¹ / (1 + 2 * K) = (log r - log √s) / (1 + 2 * K) := by
    rw [intervalIntegral.integral_div, integral_inv_of_pos hs' hr, log_div hr.ne' hs'.ne']
  rw [← h1]
  refine (integral_mono_on hsr ?_ (hIc.intervalIntegrable _ _) hlow).trans
    (integral_mono_interval (by linarith) hsr le_rfl (Eventually.of_forall hI0)
      (hIc.intervalIntegrable _ _))
  refine (ContinuousOn.intervalIntegrable ?_)
  refine (continuousOn_id.inv₀ fun x hx ↦ ?_).div_const _
  rw [uIcc_of_le hsr] at hx
  exact (hs'.trans_le hx.1).ne'

variable {t B C : ℝ → ℝ}

/-- The argument of the logarithm. -/
local notation "D[" β ", " p "]" =>
  t β + B β * u (Prod.fst p) + C β * u (Prod.snd p)

/-- Joint continuity of `f β + g β * u x + h β * u y`. -/
private lemma continuousOn_add_mul_add_mul (hu : Continuous u) {f g h : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hh : ContinuousOn h s) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f q.1 + g q.1 * u q.2.1 + h q.1 * u q.2.2)
      (s ×ˢ (Icc (-r) r ×ˢ Icc (-r) r)) := by
  have hm : MapsTo Prod.fst (s ×ˢ (Icc (-r) r ×ˢ Icc (-r) r)) s := fun q hq ↦ hq.1
  exact ((hf.comp continuousOn_fst hm).add ((hg.comp continuousOn_fst hm).mul
    (by fun_prop))).add ((hh.comp continuousOn_fst hm).mul (by fun_prop))

/-- Differentiating twice under the integral sign, away from the singularity. -/
private lemma deriv_deriv_integral_log (hu : Continuous u) (hu0 : ∀ x ∈ Icc (-r) r, 0 ≤ u x)
    {s : Set ℝ} (hs : IsOpen s)
    (hd : ∀ f ∈ [t, B, C], ∀ β ∈ s, HasDerivAt f (deriv f β) β ∧
      HasDerivAt (deriv f) (deriv (deriv f) β) β ∧ ContinuousAt (deriv (deriv f)) β)
    (hpos : ∀ β ∈ s, 0 < t β ∧ 0 < B β ∧ 0 < C β) {β : ℝ} (hβ : β ∈ s) :
    deriv (deriv fun β ↦ ∫ p, log D[β, p] ∂μ[r]) β =
      ∫ p, ((deriv (deriv t) β + deriv (deriv B) β * u p.1 + deriv (deriv C) β * u p.2) /
          D[β, p] - ((deriv t β + deriv B β * u p.1 + deriv C β * u p.2) / D[β, p]) ^ 2)
        ∂μ[r] := by
  have hK : IsCompact (Icc (-r) r ×ˢ Icc (-r) r) := isCompact_Icc.prod isCompact_Icc
  have hD (β) (hβ : β ∈ s) (p) (hp : p ∈ Icc (-r) r ×ˢ Icc (-r) r) : D[β, p] ≠ 0 := by
    have h := hpos β hβ
    have h1 := mul_nonneg h.2.1.le (hu0 _ hp.1)
    have h2 := mul_nonneg h.2.2.le (hu0 _ hp.2)
    exact (by linarith [h.1] : 0 < D[β, p]).ne'
  have hcont (f g h : ℝ → ℝ) (hf : ContinuousOn f s) (hg : ContinuousOn g s)
      (hh : ContinuousOn h s) := continuousOn_add_mul_add_mul (r := r) hu hf hg hh
  have h0 (f) (hf : f ∈ [t, B, C]) : ContinuousOn f s := fun β hβ ↦
    (hd f hf β hβ).1.continuousAt.continuousWithinAt
  have h1 (f) (hf : f ∈ [t, B, C]) : ContinuousOn (deriv f) s := fun β hβ ↦
    (hd f hf β hβ).2.1.continuousAt.continuousWithinAt
  have h2 (f) (hf : f ∈ [t, B, C]) : ContinuousOn (deriv (deriv f)) s := fun β hβ ↦
    (hd f hf β hβ).2.2.continuousWithinAt
  have mt : t ∈ [t, B, C] := by simp
  have mB : B ∈ [t, B, C] := by simp
  have mC : C ∈ [t, B, C] := by simp
  have c0 := hcont _ _ _ (h0 _ mt) (h0 _ mB) (h0 _ mC)
  have c1 := hcont _ _ _ (h1 _ mt) (h1 _ mB) (h1 _ mC)
  have c2 := hcont _ _ _ (h2 _ mt) (h2 _ mB) (h2 _ mC)
  have hne : ∀ q ∈ s ×ˢ (Icc (-r) r ×ˢ Icc (-r) r), D[q.1, q.2] ≠ 0 :=
    fun q hq ↦ hD _ hq.1 _ hq.2
  have q1 : ContinuousOn (uncurry fun β p ↦
      (deriv t β + deriv B β * u p.1 + deriv C β * u p.2) / D[β, p])
      (s ×ˢ (Icc (-r) r ×ˢ Icc (-r) r)) := by
    simpa only [uncurry_def, Pi.div_def] using c1.div c0 hne
  have hF (β) (hβ : β ∈ s) : HasDerivAt (fun β ↦ ∫ p, log D[β, p] ∂μ[r])
      (∫ p, (deriv t β + deriv B β * u p.1 + deriv C β * u p.2) / D[β, p] ∂μ[r]) β :=
    hasDerivAt_integral_of_continuousOn_of_ae_mem (f := fun β p ↦ log D[β, p])
      (f' := fun β p ↦ (deriv t β + deriv B β * u p.1 + deriv C β * u p.2) / D[β, p])
      hK (ae_mem_square r) (hs.mem_nhds hβ)
      (by simpa only [uncurry_def] using c0.log hne) q1 fun p hp x hx ↦
        (((hd t mt x hx).1.add ((hd B mB x hx).1.mul_const _)).add
          ((hd C mC x hx).1.mul_const _)).log (hD x hx p hp)
  rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (hs.mem_nhds hβ)
    fun x hx ↦ (hF x hx).deriv)]
  refine (hasDerivAt_integral_of_continuousOn_of_ae_mem
    (f := fun β p ↦ (deriv t β + deriv B β * u p.1 + deriv C β * u p.2) / D[β, p])
    (f' := fun β p ↦ (deriv (deriv t) β + deriv (deriv B) β * u p.1 +
      deriv (deriv C) β * u p.2) / D[β, p] -
      ((deriv t β + deriv B β * u p.1 + deriv C β * u p.2) / D[β, p]) ^ 2)
    hK (ae_mem_square r) (hs.mem_nhds hβ) q1
    (by simpa only [Function.uncurry_def, Pi.div_def, Pi.sub_def, Pi.pow_def] using
      (c2.div c0 hne).sub ((c1.div c0 hne).pow 2)) fun p hp x hx ↦ ?_).deriv
  refine ((((hd t mt x hx).2.1.add ((hd B mB x hx).2.1.mul_const _)).add
    ((hd C mC x hx).2.1.mul_const _)).div (((hd t mt x hx).1.add ((hd B mB x hx).1.mul_const _)).add
    ((hd C mC x hx).1.mul_const _)) (hD x hx p hp)).congr_deriv ?_
  have := hD x hx p hp
  simp only [Pi.add_apply]
  field_simp

/-- The pointwise lower bound of the second derivative of `log D`. -/
private lemma le_second_derivative_log {T T' T'' b b' b'' c c' c'' x y m K L l : ℝ}
    (hT : 0 < T) (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 < l) (hb : l ≤ b) (hc : l ≤ c)
    (hm : m ≤ T'') (hK : T' ^ 2 ≤ K * T) (hb' : |b'| ≤ L) (hb'' : |b''| ≤ L) (hc' : |c'| ≤ L)
    (hc'' : |c''| ≤ L) :
    m * (T + b * x + c * y)⁻¹ - 3 * K * (T / (T + b * x + c * y) ^ 2) -
        (2 * L / l + 6 * L ^ 2 / l ^ 2) ≤
      (T'' + b'' * x + c'' * y) / (T + b * x + c * y) -
        ((T' + b' * x + c' * y) / (T + b * x + c * y)) ^ 2 := by
  set D := T + b * x + c * y with hD
  have hbx := mul_le_mul_of_nonneg_right hb hx
  have hcy := mul_le_mul_of_nonneg_right hc hy
  have hD0 : 0 < D := by
    have := mul_nonneg hl.le hx
    have := mul_nonneg hl.le hy
    linarith
  have hL : 0 ≤ L := (abs_nonneg _).trans hb'
  have hxD : x / D ≤ l⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ hl]
    nlinarith [mul_nonneg hl.le hy]
  have hyD : y / D ≤ l⁻¹ := by
    rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ hl]
    nlinarith [mul_nonneg hl.le hx]
  have hterm (a z : ℝ) (ha : |a| ≤ L) (hz : 0 ≤ z) (hzD : z / D ≤ l⁻¹) : |a * z / D| ≤ L / l := by
    rw [mul_div_assoc, abs_mul, abs_of_nonneg (div_nonneg hz hD0.le), div_eq_mul_inv L]
    exact mul_le_mul ha hzD (div_nonneg hz hD0.le) hL
  have e1 := abs_le.1 (hterm b'' x hb'' hx hxD)
  have e2 := abs_le.1 (hterm c'' y hc'' hy hyD)
  have e3 := sq_le_sq' (abs_le.1 (hterm b' x hb' hx hxD)).1 (abs_le.1 (hterm b' x hb' hx hxD)).2
  have e4 := sq_le_sq' (abs_le.1 (hterm c' y hc' hy hyD)).1 (abs_le.1 (hterm c' y hc' hy hyD)).2
  have e5 : (T' / D) ^ 2 ≤ K * (T / D ^ 2) := by
    rw [div_pow, mul_div_assoc']
    exact div_le_div_of_nonneg_right hK (sq_nonneg _)
  have e6 : m * D⁻¹ ≤ T'' / D := by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hm hD0.le
  have e7 : ((T' + b' * x + c' * y) / D) ^ 2 ≤
      3 * ((T' / D) ^ 2 + (b' * x / D) ^ 2 + (c' * y / D) ^ 2) := by
    rw [add_div, add_div]
    nlinarith [sq_nonneg (T' / D - b' * x / D), sq_nonneg (T' / D - c' * y / D),
      sq_nonneg (b' * x / D - c' * y / D)]
  have hsum : (T'' + b'' * x + c'' * y) / D = T'' / D + b'' * x / D + c'' * y / D := by
    rw [add_div, add_div]
  have h2 : 2 * L / l = L / l + L / l := by ring
  have h6 : 6 * L ^ 2 / l ^ 2 = 3 * (L / l) ^ 2 + 3 * (L / l) ^ 2 := by ring
  rw [hsum, h2, h6]
  linarith [e1.1, e2.1]

/-- Comparison of `T + b v + c w`, with `v, w` between `κ x²` and `M x²`, with quadratics. -/
private lemma inv_le_inv_and_div_sq_le {T b c l N x y v w κ M : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (hl : 0 < l) (hN : 0 < N) (hb : l ≤ b) (hc : l ≤ c) (hbN : b ≤ N) (hcN : c ≤ N)
    (hv : κ * x ^ 2 ≤ v) (hw : κ * y ^ 2 ≤ w) (hv' : v ≤ M * x ^ 2) (hw' : w ≤ M * y ^ 2) :
    (T + N * max M 1 * x ^ 2 + N * max M 1 * y ^ 2)⁻¹ ≤ (T + b * v + c * w)⁻¹ ∧
      T / (T + b * v + c * w) ^ 2 ≤ T / (T + l * κ * x ^ 2 + l * κ * y ^ 2) ^ 2 := by
  have hv0 : 0 ≤ v := (by positivity : 0 ≤ κ * x ^ 2).trans hv
  have hw0 : 0 ≤ w := (by positivity : 0 ≤ κ * y ^ 2).trans hw
  have hup (b v x : ℝ) (hbN : b ≤ N) (hv0 : 0 ≤ v) (hv : v ≤ M * x ^ 2) :
      b * v ≤ N * max M 1 * x ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul hbN (hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (sq_nonneg _))) hv0 hN.le
  have h1 := hup b v x hbN hv0 hv'
  have h2 := hup c w y hcN hw0 hw'
  have h3 := mul_le_mul hb hv (by positivity) (hl.trans_le hb).le
  have h4 := mul_le_mul hc hw (by positivity) (hl.trans_le hc).le
  have h0 : 0 < T + l * κ * x ^ 2 + l * κ * y ^ 2 := by positivity
  have hle : T + l * κ * x ^ 2 + l * κ * y ^ 2 ≤ T + b * v + c * w := by
    rw [mul_assoc, mul_assoc]
    linarith
  exact ⟨inv_anti₀ (h0.trans_le hle) (by linarith),
    div_le_div_of_nonneg_left hT.le (pow_pos h0 2) (pow_le_pow_left₀ h0.le hle 2)⟩

/-- The second derivative is bounded below by the integral of the singular term. -/
private lemma le_deriv_deriv_integral_log (hu : Continuous u) (hr : 0 < r) (hκ : 0 < κ)
    (hlow : ∀ x ∈ Icc (-r) r, κ * x ^ 2 ≤ u x) (hup : ∀ x ∈ Icc (-r) r, u x ≤ M * x ^ 2)
    {s : Set ℝ} (hs : IsOpen s)
    (hd : ∀ f ∈ [t, B, C], ∀ β ∈ s, HasDerivAt f (deriv f β) β ∧
      HasDerivAt (deriv f) (deriv (deriv f) β) β ∧ ContinuousAt (deriv (deriv f)) β)
    {β m K l L N : ℝ} (hβ : β ∈ s) (hm : 0 ≤ m) (hl : 0 < l) (hN : 0 < N)
    (hpos : ∀ β ∈ s, 0 < t β ∧ l < B β ∧ l < C β) (hBN : B β ≤ N) (hCN : C β ≤ N)
    (hmt : m ≤ deriv (deriv t) β) (hKt : deriv t β ^ 2 ≤ K * t β)
    (hL : |deriv B β| ≤ L ∧ |deriv (deriv B) β| ≤ L ∧ |deriv C β| ≤ L ∧
      |deriv (deriv C) β| ≤ L) (htr : √(t β) ≤ r) :
    m * ((log r - log √(t β)) / (1 + 2 * (N * max M 1))) - 3 * K * (π ^ 2 / (2 * (l * κ))) -
        (2 * L / l + 6 * L ^ 2 / l ^ 2) * (μ[r]).real univ ≤
      deriv (deriv fun β ↦ ∫ p, log D[β, p] ∂μ[r]) β := by
  have hu0 (x) (hx : x ∈ Icc (-r) r) : 0 ≤ u x := (by positivity : 0 ≤ κ * x ^ 2).trans (hlow x hx)
  have h := hpos β hβ
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans hKt) h.1
  set K2 := N * max M 1 with hK2
  have hK20 : 0 < K2 := mul_pos hN (lt_max_of_lt_right one_pos)
  rw [deriv_deriv_integral_log hu hu0 hs hd
    (fun β hβ ↦ ⟨(hpos β hβ).1, hl.trans (hpos β hβ).2.1, hl.trans (hpos β hβ).2.2⟩) hβ]
  have hinv : Continuous fun p : ℝ × ℝ ↦ (t β + K2 * p.1 ^ 2 + K2 * p.2 ^ 2)⁻¹ :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ t β + K2 * p.1 ^ 2 + K2 * p.2 ^ 2).inv₀
      fun p ↦ by have := h.1; positivity
  have hrat : Continuous fun p : ℝ × ℝ ↦
      t β / (t β + l * κ * p.1 ^ 2 + l * κ * p.2 ^ 2) ^ 2 :=
    continuous_const.div (by fun_prop) fun p ↦ by have := h.1; positivity
  have hi1 := (integrable_of_continuousOn_square (r := r) hinv.continuousOn).const_mul m
  have hi2 := (integrable_of_continuousOn_square (r := r) hrat.continuousOn).const_mul (3 * K)
  refine le_trans ?_ (integral_mono_ae ((hi1.sub hi2).sub
    (integrable_const (2 * L / l + 6 * L ^ 2 / l ^ 2))) ?_ ?_)
  · have e1 := le_integral_inv (r := r) h.1 hK20 htr
    have e2 := integral_div_sq_le (r := r) h.1 (mul_pos hl hκ) hr.le
    simp only [Pi.sub_apply]
    rw [integral_sub, integral_sub hi1 hi2, integral_const, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, smul_eq_mul, mul_comm ((μ[r]).real univ)]
    · exact sub_le_sub_right (sub_le_sub (mul_le_mul_of_nonneg_left e1 hm)
        (mul_le_mul_of_nonneg_left e2 (by positivity))) _
    · exact hi1.sub hi2
    · exact integrable_const _
  · refine integrable_of_continuousOn_square ?_
    have hD (p) (hp : p ∈ Icc (-r) r ×ˢ Icc (-r) r) : D[β, p] ≠ 0 := by
      have h1 := mul_nonneg (hl.trans h.2.1).le (hu0 _ hp.1)
      have h2 := mul_nonneg (hl.trans h.2.2).le (hu0 _ hp.2)
      exact (by linarith [h.1] : 0 < D[β, p]).ne'
    have hc (a b c : ℝ) : ContinuousOn (fun p : ℝ × ℝ ↦ a + b * u p.1 + c * u p.2)
        (Icc (-r) r ×ˢ Icc (-r) r) := by fun_prop
    have h0' := hc (t β) (B β) (C β)
    have h1' := hc (deriv t β) (deriv B β) (deriv C β)
    have h2' := hc (deriv (deriv t) β) (deriv (deriv B) β) (deriv (deriv C) β)
    simpa only [Pi.div_def, Pi.sub_def, Pi.pow_def] using
      (h2'.div h0' hD).sub ((h1'.div h0' hD).pow 2)
  · filter_upwards [ae_mem_square r] with p hp
    have hx := hu0 _ hp.1
    have hy := hu0 _ hp.2
    refine le_trans ?_ (le_second_derivative_log h.1 hx hy hl h.2.1.le h.2.2.le hmt hKt
      hL.1 hL.2.1 hL.2.2.1 hL.2.2.2)
    have key := inv_le_inv_and_div_sq_le (b := B β) (c := C β) (N := N) (M := M) h.1 hκ hl hN
      h.2.1.le h.2.2.le hBN hCN (hlow _ hp.1) (hlow _ hp.2) (hup _ hp.1) (hup _ hp.2)
    exact sub_le_sub_right (sub_le_sub (mul_le_mul_of_nonneg_left key.1 hm)
      (mul_le_mul_of_nonneg_left key.2 (by positivity))) _

/-- Near `β₀` the coefficients and their derivatives satisfy uniform bounds. -/
private lemma eventually_coefficient_bounds {β₀ l N L m : ℝ} (ht : ContDiffAt ℝ 2 t β₀)
    (hB : ContDiffAt ℝ 2 B β₀) (hC : ContDiffAt ℝ 2 C β₀) (hlB : l < B β₀) (hlC : l < C β₀)
    (hBN : B β₀ < N) (hCN : C β₀ < N) (hm : m < deriv (deriv t) β₀)
    (hL : L = |deriv B β₀| + |deriv (deriv B) β₀| + |deriv C β₀| + |deriv (deriv C) β₀| + 1) :
    ∀ᶠ β in 𝓝 β₀, (∀ f ∈ [t, B, C], HasDerivAt f (deriv f β) β ∧
      HasDerivAt (deriv f) (deriv (deriv f) β) β ∧ ContinuousAt (deriv (deriv f)) β) ∧
      (l < B β ∧ l < C β ∧ B β ≤ N ∧ C β ≤ N) ∧ m ≤ deriv (deriv t) β ∧
      (|deriv B β| ≤ L ∧ |deriv (deriv B) β| ≤ L ∧ |deriv C β| ≤ L ∧
        |deriv (deriv C) β| ≤ L) := by
  have eB := eventually_hasDerivAt_two hB
  have eC := eventually_hasDerivAt_two hC
  have et := eventually_hasDerivAt_two ht
  have hsmall {f : ℝ → ℝ} (hf : ContinuousAt f β₀) (h : |f β₀| < L) : ∀ᶠ β in 𝓝 β₀, |f β| ≤ L :=
    (hf.abs.eventually_lt_const h).mono fun _ h ↦ h.le
  have a1 := abs_nonneg (deriv B β₀)
  have a2 := abs_nonneg (deriv (deriv B) β₀)
  have a3 := abs_nonneg (deriv C β₀)
  have a4 := abs_nonneg (deriv (deriv C) β₀)
  filter_upwards [et, eB, eC, hB.continuousAt.eventually_const_lt hlB,
    hC.continuousAt.eventually_const_lt hlC, hB.continuousAt.eventually_le_const hBN,
    hC.continuousAt.eventually_le_const hCN, et.self_of_nhds.2.2.eventually_const_le hm,
    hsmall eB.self_of_nhds.2.1.continuousAt (by linarith),
    hsmall eB.self_of_nhds.2.2 (by linarith),
    hsmall eC.self_of_nhds.2.1.continuousAt (by linarith),
    hsmall eC.self_of_nhds.2.2 (by linarith)] with β h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  refine ⟨fun f hf ↦ ?_, ⟨h4, h5, h6, h7⟩, h8, h9, h10, h11, h12⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  exacts [h1, h2, h3]

/-- **The second derivative diverges.** -/
private lemma tendsto_deriv_deriv_integral_log_atTop (hu : Continuous u) (hr : 0 < r) (hκ : 0 < κ)
    (hlow : ∀ x ∈ Icc (-r) r, κ * x ^ 2 ≤ u x) (hup : ∀ x ∈ Icc (-r) r, u x ≤ M * x ^ 2)
    {β₀ : ℝ} (ht : ContDiffAt ℝ 2 t β₀) (hB : ContDiffAt ℝ 2 B β₀) (hC : ContDiffAt ℝ 2 C β₀)
    (ht0 : t β₀ = 0) (ht1 : deriv t β₀ = 0) (ht2 : 0 < deriv (deriv t) β₀) (hB0 : 0 < B β₀)
    (hC0 : 0 < C β₀) :
    Tendsto (deriv (deriv fun β ↦ ∫ p, log D[β, p] ∂μ[r])) (𝓝[≠] β₀) atTop := by
  obtain ⟨K, hK⟩ := eventually_sq_deriv_le ht ht0 ht1 ht2
  set l := min (B β₀) (C β₀) / 2 with hl
  set N := max (B β₀) (C β₀) * 2 with hN
  set L := |deriv B β₀| + |deriv (deriv B) β₀| + |deriv C β₀| + |deriv (deriv C) β₀| + 1 with hL
  set m := deriv (deriv t) β₀ / 2 with hm
  have hm0 : 0 < m := half_pos ht2
  have hl0 : 0 < l := half_pos (lt_min hB0 hC0)
  have hN0 : 0 < N := mul_pos (lt_max_of_lt_left hB0) two_pos
  have hev := eventually_coefficient_bounds (l := l) (N := N) (L := L) (m := m) ht hB hC
    (by rw [hl]; linarith [min_le_left (B β₀) (C β₀), lt_min hB0 hC0])
    (by rw [hl]; linarith [min_le_right (B β₀) (C β₀), lt_min hB0 hC0])
    (by rw [hN]; linarith [le_max_left (B β₀) (C β₀)])
    (by rw [hN]; linarith [le_max_right (B β₀) (C β₀)]) (show m < deriv (deriv t) β₀ by linarith)
    hL
  obtain ⟨s, hsub, hso, hβ₀s⟩ := mem_nhds_iff.1 hev
  have htlim : Tendsto (fun β ↦ √(t β)) (𝓝[≠] β₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hK.mono fun β h ↦ sqrt_pos.2 h.1⟩
    simpa [ht0] using (ht.continuousAt.sqrt.tendsto.mono_left nhdsWithin_le_nhds)
  have hlim : Tendsto (fun β ↦ m * ((log r - log √(t β)) / (1 + 2 * (N * max M 1))) -
      3 * K * (π ^ 2 / (2 * (l * κ))) - (2 * L / l + 6 * L ^ 2 / l ^ 2) * (μ[r]).real univ)
      (𝓝[≠] β₀) atTop := by
    have h : Tendsto (fun β ↦ log r - log √(t β)) (𝓝[≠] β₀) atTop := by
      simp only [sub_eq_add_neg]
      exact tendsto_atTop_add_const_left _ _
        (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp htlim))
    simp only [sub_eq_add_neg (m * _)]
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      ((h.atTop_div_const (by positivity)).const_mul_atTop hm0))
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [hK, mem_nhdsWithin_of_mem_nhds (hso.mem_nhds hβ₀s),
    (htlim.mono_right nhdsWithin_le_nhds).eventually_le_const hr] with β h hβs htr
  have htc : ContinuousOn t s := fun x hx ↦
    ((hsub hx).1 t (by simp)).1.continuousAt.continuousWithinAt
  have hs' := htc.isOpen_inter_preimage hso (isOpen_Ioi (a := 0))
  refine le_deriv_deriv_integral_log hu hr hκ hlow hup hs'
    (fun f hf x hx ↦ (hsub hx.1).1 f hf) ⟨hβs, h.1⟩ hm0.le hl0 hN0
    (fun x hx ↦ ⟨hx.2, (hsub hx.1).2.1.1, (hsub hx.1).2.1.2.1⟩) (hsub hβs).2.1.2.2.1
    (hsub hβs).2.1.2.2.2 (hsub hβs).2.2.1 h.2 (hsub hβs).2.2.2 htr

/-- **A logarithmic singularity is not twice differentiable.** Let `t ≥ 0` have a nondegenerate
zero at `β₀`, let `B, C > 0`, and let `u x` be comparable to `x²` on `[-r, r]`. Then
`β ↦ ∫∫ log (t β + B β * u x + C β * u y)` is not `C²` at `β₀`. -/
theorem not_contDiffAt_two_integral_log (hu : Continuous u) (hr : 0 < r) (hκ : 0 < κ)
    (hlow : ∀ x ∈ Icc (-r) r, κ * x ^ 2 ≤ u x) (hup : ∀ x ∈ Icc (-r) r, u x ≤ M * x ^ 2)
    {β₀ : ℝ} (ht : ContDiffAt ℝ 2 t β₀) (hB : ContDiffAt ℝ 2 B β₀) (hC : ContDiffAt ℝ 2 C β₀)
    (ht0 : t β₀ = 0) (ht1 : deriv t β₀ = 0) (ht2 : 0 < deriv (deriv t) β₀) (hB0 : 0 < B β₀)
    (hC0 : 0 < C β₀) :
    ¬ContDiffAt ℝ 2 (fun β ↦ ∫ x in -r..r, ∫ y in -r..r,
      log (t β + B β * u x + C β * u y)) β₀ := by
  intro h
  refine not_tendsto_atTop_of_tendsto_nhds
    ((eventually_hasDerivAt_two h).self_of_nhds.2.2.tendsto.mono_left nhdsWithin_le_nhds)
    ((tendsto_deriv_deriv_integral_log_atTop (t := t) (B := B) (C := C) hu hr hκ hlow hup ht hB hC
      ht0 ht1 ht2 hB0 hC0).congr' ?_)
  obtain ⟨K, hK⟩ := eventually_sq_deriv_le ht ht0 ht1 ht2
  have hgood : ∀ᶠ β in 𝓝[≠] β₀, 0 < t β ∧ 0 < B β ∧ 0 < C β :=
    (hK.mono fun _ h ↦ h.1).and (nhdsWithin_le_nhds
      ((hB.continuousAt.eventually_const_lt hB0).and (hC.continuousAt.eventually_const_lt hC0)))
  have heq : ∀ᶠ β in 𝓝[≠] β₀,
      (∫ p, log (t β + B β * u p.1 + C β * u p.2) ∂μ[r]) =
        ∫ x in -r..r, ∫ y in -r..r, log (t β + B β * u x + C β * u y) := by
    refine hgood.mono fun β h ↦ integral_square hr.le ?_
    have hu0 (x) (hx : x ∈ Icc (-r) r) : 0 ≤ u x :=
      (by positivity : 0 ≤ κ * x ^ 2).trans (hlow x hx)
    refine (by fun_prop : Continuous fun p : ℝ × ℝ ↦
      t β + B β * u p.1 + C β * u p.2).continuousOn.log fun p hp ↦ ?_
    have h1 := mul_nonneg h.2.1.le (hu0 _ hp.1)
    have h2 := mul_nonneg h.2.2.le (hu0 _ hp.2)
    exact (by linarith [h.1] : 0 < t β + B β * u p.1 + C β * u p.2).ne'
  filter_upwards [eventually_eventually_nhdsWithin.2 heq, self_mem_nhdsWithin] with β h hne
  rw [isOpen_compl_singleton.nhdsWithin_eq hne] at h
  exact (EventuallyEq.deriv h).deriv_eq

end Square

end MeasureTheory
