/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceMassLowerBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SeparatedHalfspaceConcentration
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspaceMassNegativeMoment
import Mathlib.Analysis.Complex.ExponentialBounds
import LeanMachineLearning.ForMathlib.Probability.Moments.IntegrableExpOfTail

/-!
# Concentration of Gaussian half-space partition functions, explicit in the threshold

Let `g` be a standard Gaussian vector, `σ t` vectors of square norm about `N` under a probability
measure `ν` which gives a small mass to the vectors that nearly agree with a given one, and
`G ≤ exp (κ N) ν`. The mass `m = G {t | τ ≤ ⟨σ t, g⟩ / √N}` of the random half-space satisfies
`E exp (θ V / (1 + τ ^ 2)) ≤ C` for `V = -log (max (exp (-κ N)) m)`, where `θ` and `C` depend on
neither `N`, `τ` nor `G`. Hence the logarithm `X` of a partition function with independent
Gaussian half-space factors, truncated at `exp (-κ N)`, satisfies Bernstein's inequality
`P (|X - E X| ≥ s) ≤ 2 exp (-min (s ^ 2 / (M (1 + τ ^ 2) ^ 2)) (s / (1 + τ ^ 2)) / L)`
for `M` factors. This is Lemma 9.2.2 and Proposition 9.2.6 of Talagrand, *Mean Field Models for
Spin Glasses*, Volume II, for any separated reference measure instead of the discrete cube. The
book states (9.21) with `1 + τ ^ 2` to the first power in the quadratic term. Bernstein's
inequality gives the second power, as in (9.107).

## Main results

* `ProbabilityTheory.exists_forall_integral_exp_neg_log_mass_le`
* `ProbabilityTheory.exists_forall_measureReal_le_abs_log_max_integral_sub_le_gaussian`
-/

public section

open MeasureTheory Set
open scoped RealInnerProductSpace

universe u

namespace ProbabilityTheory

/-- A tail which is exponential for `l₀ ≤ l ≤ N / K - K`, of a variable with values below `κ N`,
is exponential for all `l ≥ l₀`, with a smaller rate. -/
private theorem measureReal_le_mul_exp_of_tail_above {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → ℝ} {K κ N l₀ l : ℝ} (hK : 1 ≤ K) (hκ : 0 ≤ κ)
    (hVN : ∀ ω, V ω ≤ κ * N) (hl₀0 : 0 ≤ l₀) (hlarge : l₀ ≤ N / K - K)
    (htail : ∀ l, l₀ ≤ l → l ≤ N / K - K → P.real {ω | l ≤ V ω} ≤ K * Real.exp (-(l / K)))
    (hl : l₀ ≤ l) :
    P.real {ω | l ≤ V ω} ≤ K * Real.exp 1 * Real.exp (-(l / (K + κ * K ^ 2))) := by
  have hK0 : 0 < K := one_pos.trans_le hK
  have hKR : K ≤ K + κ * K ^ 2 := le_add_of_nonneg_right (by positivity)
  have hR0 : 0 < K + κ * K ^ 2 := hK0.trans_le hKR
  have hl0 : 0 ≤ l := hl₀0.trans hl
  rw [mul_assoc, ← Real.exp_add]
  rcases le_or_gt l (N / K - K) with h1 | h1
  · refine (htail _ hl h1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le)
    have h2 := div_le_div_of_nonneg_left hl0 hK0 hKR
    linarith
  rcases le_or_gt l (κ * N) with h2 | h2
  · refine ((measureReal_mono fun ω hω => h1.le.trans hω).trans (htail _ hlarge le_rfl)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0.le)
    have hN : 0 ≤ N := by
      have h : 0 ≤ N / K := by linarith
      simpa [hK0.ne'] using mul_nonneg h hK0.le
    have h4 : l / (K + κ * K ^ 2) ≤ N / K ^ 2 := by
      have h5 : κ * K ^ 2 ≤ K + κ * K ^ 2 := le_add_of_nonneg_left hK0.le
      rw [div_le_div_iff₀ hR0 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg K), mul_le_mul_of_nonneg_left h5 hN]
    have h7 : (N / K - K) / K = N / K ^ 2 - 1 := by field
    linarith
  · have h4 : {ω | l ≤ V ω} = ∅ := eq_empty_of_forall_notMem fun ω hω =>
      h2.not_ge (le_trans hω (hVN ω))
    rw [h4, measureReal_empty]
    positivity

/-- The tail of `measureReal_le_mul_exp_of_tail_above`, shifted by `l₀`. -/
private theorem measureReal_le_sub_le_of_tail_above {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → ℝ} {K κ N l₀ s : ℝ} (hK : 1 ≤ K) (hκ : 0 ≤ κ)
    (hVN : ∀ ω, V ω ≤ κ * N) (hl₀0 : 0 ≤ l₀) (hlarge : l₀ ≤ N / K - K)
    (htail : ∀ l, l₀ ≤ l → l ≤ N / K - K → P.real {ω | l ≤ V ω} ≤ K * Real.exp (-(l / K)))
    (hs : 0 ≤ s) :
    P.real {ω | s ≤ V ω - l₀} ≤ 3 * K * Real.exp (-(s / (K + κ * K ^ 2))) := by
  have hK0 : 0 < K := one_pos.trans_le hK
  have hR0 : 0 < K + κ * K ^ 2 := hK0.trans_le (le_add_of_nonneg_right (by positivity))
  have hset : {ω | s ≤ V ω - l₀} = {ω | s + l₀ ≤ V ω} := by
    ext ω; exact le_sub_iff_add_le
  rw [hset]
  refine (measureReal_le_mul_exp_of_tail_above hK hκ hVN hl₀0 hlarge htail
    (le_add_of_nonneg_left hs)).trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
  · rw [mul_comm 3]
    exact mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le hK0.le
  · exact Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right hl₀0) hR0.le))

/-- If the exponential tail of `measureReal_le_mul_exp_of_tail_above` never starts, because
`N / K - K < K τ ^ 2 + K`, then the variable is at most a multiple of `1 + τ ^ 2`. -/
private theorem mul_le_one_of_lt_tail_end {v K κ N τ : ℝ} (hK : 1 ≤ K) (hκ : 0 ≤ κ)
    (hv : v ≤ κ * N) (hsmall : N / K - K < K * τ ^ 2 + K) :
    (2 * (K + κ * K ^ 2))⁻¹ / (1 + τ ^ 2) * v ≤ 1 := by
  have hK0 : 0 < K := one_pos.trans_le hK
  set R : ℝ := K + κ * K ^ 2 with hR
  have hR0 : 0 < R := hK0.trans_le (le_add_of_nonneg_right (by positivity))
  have hN : N ≤ K ^ 2 * (τ ^ 2 + 2) := by
    have h := (div_le_iff₀ hK0).1 (show N / K ≤ K * τ ^ 2 + 2 * K by linarith)
    linarith
  have h1 : v ≤ 2 * R * (1 + τ ^ 2) := by
    refine hv.trans ((mul_le_mul_of_nonneg_left hN hκ).trans ?_)
    have h2 : κ * K ^ 2 ≤ R := le_add_of_nonneg_left hK0.le
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ τ ^ 2 + 2),
      mul_nonneg hR0.le (sq_nonneg τ)]
  rw [inv_eq_one_div, div_div, one_div_mul_eq_div, div_le_one (by positivity)]
  exact h1

/-- The exponential moment from a tail which is exponential beyond `K τ ^ 2 + K` and bounded
variables which are small if that point is large. -/
private theorem integral_exp_div_one_add_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Ω → ℝ} {K κ N τ : ℝ} (hK : 1 ≤ K) (hκ : 0 ≤ κ)
    (hVm : Measurable V) (hVN : ∀ ω, V ω ≤ κ * N)
    (htail : ∀ l, K * τ ^ 2 + K ≤ l → l ≤ N / K - K →
      P.real {ω | l ≤ V ω} ≤ K * Real.exp (-(l / K))) :
    ∫ ω, Real.exp ((2 * (K + κ * K ^ 2))⁻¹ / (1 + τ ^ 2) * V ω) ∂P ≤
      Real.exp 1 * (2 + 3 * K) := by
  have hK0 : 0 < K := one_pos.trans_le hK
  set R : ℝ := K + κ * K ^ 2 with hR
  have hR0 : 0 < R := hK0.trans_le (le_add_of_nonneg_right (by positivity))
  set θ : ℝ := (2 * R)⁻¹ with hθ
  have hθ0 : 0 < θ := by positivity
  have h2θ : 2 * θ = R⁻¹ := by rw [hθ]; field
  have hint : Integrable (fun ω => Real.exp (θ / (1 + τ ^ 2) * V ω)) P := by
    refine .of_bound (hVm.const_mul _).exp.aestronglyMeasurable
      (Real.exp (θ / (1 + τ ^ 2) * (κ * N))) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hVN ω) (by positivity))
  rcases lt_or_ge (N / K - K) (K * τ ^ 2 + K) with hsmall | hlarge
  · refine (integral_mono hint (integrable_const (Real.exp 1)) fun ω => Real.exp_le_exp.2
      (mul_le_one_of_lt_tail_end hK hκ (hVN ω) hsmall)).trans ?_
    rw [integral_const, probReal_univ, one_smul]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)
  set l₀ : ℝ := K * τ ^ 2 + K with hl₀
  have hl₀0 : 0 ≤ l₀ := by positivity
  have htail' (s : ℝ) (hs : 0 < s) :
      P.real {ω | s ≤ V ω - l₀} ≤ 3 * K * Real.exp (-(2 * θ * s)) := by
    rw [h2θ, inv_mul_eq_div]
    exact measureReal_le_sub_le_of_tail_above hK hκ hVN hl₀0 hlarge htail hs.le
  obtain ⟨hi, hle⟩ := integral_exp_mul_le_of_measureReal_le (μ := P)
    (hVm.sub_const l₀).aemeasurable hθ0.le (by linarith : θ < 2 * θ) htail'
  have hl₀θ : θ / (1 + τ ^ 2) * l₀ ≤ 1 := by
    have h : l₀ = K * (1 + τ ^ 2) := by rw [hl₀]; ring
    rw [h, show θ / (1 + τ ^ 2) * (K * (1 + τ ^ 2)) = θ * K by field, hθ, inv_mul_eq_div,
      div_le_one (by positivity)]
    have h : K ≤ R := le_add_of_nonneg_right (by positivity)
    linarith
  have hpt (ω : Ω) : Real.exp (θ / (1 + τ ^ 2) * V ω) ≤
      Real.exp 1 * (1 + Real.exp (θ * (V ω - l₀))) := by
    have h1 : θ / (1 + τ ^ 2) ≤ θ := div_le_self hθ0.le (le_add_of_nonneg_right (sq_nonneg τ))
    rw [show θ / (1 + τ ^ 2) * V ω = θ / (1 + τ ^ 2) * l₀ + θ / (1 + τ ^ 2) * (V ω - l₀) by ring,
      Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.2 hl₀θ) ?_ (Real.exp_pos _).le (Real.exp_pos _).le
    rcases le_total 0 (V ω - l₀) with h | h
    · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 h)).trans
        (le_add_of_nonneg_left zero_le_one)
    · exact (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
  refine (integral_mono hint (((integrable_const 1).add hi).const_mul _) hpt).trans ?_
  rw [integral_const_mul, integral_add' (integrable_const 1) hi, integral_const, probReal_univ,
    one_smul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [probReal_univ, show 3 * K * θ / (2 * θ - θ) = 3 * K by field] at hle
  linarith

/-- The hypotheses of `measureReal_stdGaussian_measureReal_le_le_const_mul_rpow` for the law of
`σ` under a measure `G` with a bounded density with respect to a separated measure `ν`. -/
private theorem le_measureReal_map_of_separated {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {T : Type*} [MeasurableSpace T] {ν G : Measure T}
    [IsProbabilityMeasure G] {σ : T → E} {b c d d' δ κ N : ℝ} (hσ : Measurable σ) (hN : 0 ≤ N)
    (hd : d ≤ d') (hd0 : 0 < d') (hdδ : 1 ≤ d' * (δ - κ))
    (hnorm : ∀ t, b * N ≤ ‖σ t‖ ^ 2 ∧ ‖σ t‖ ^ 2 ≤ d * N)
    (hsep : ∀ t, ν.real {s | c * N < ⟪σ s, σ t⟫} ≤ Real.exp (-(δ * N)))
    (hG : ∀ S, G.real S ≤ ν.real S / Real.exp (-(κ * N))) :
    1 - Real.exp (-(N / d')) ≤ (G.map σ).real {x | b * N ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ d' * N} ∧
      1 - Real.exp (-(N / d')) ≤ ((G.map σ).prod (G.map σ)).real {q | ⟪q.1, q.2⟫ ≤ c * N} := by
  constructor
  · have hm : MeasurableSet {x : E | b * N ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ d' * N} :=
      (measurableSet_le measurable_const (measurable_norm.pow_const 2)).inter
        (measurableSet_le (measurable_norm.pow_const 2) measurable_const)
    have h : σ ⁻¹' {x | b * N ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ d' * N} = univ :=
      eq_univ_of_forall fun t => ⟨(hnorm t).1, (hnorm t).2.trans
        (mul_le_mul_of_nonneg_right hd hN)⟩
    rw [map_measureReal_apply hσ hm, h, probReal_univ]
    exact sub_le_self _ (Real.exp_pos _).le
  · have hS : MeasurableSet {q : T × T | c * N < ⟪σ q.1, σ q.2⟫} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hle : (G.prod G).real {q : T × T | c * N < ⟪σ q.1, σ q.2⟫} ≤ Real.exp (-(N / d')) := by
      refine (measureReal_prod_le_exp_of_forall_measureReal_le hS hsep hG).trans
        (Real.exp_le_exp.2 (neg_le_neg ?_))
      rw [div_le_iff₀ hd0]
      nlinarith [mul_le_mul_of_nonneg_left hdδ hN]
    have hm : MeasurableSet {q : E × E | ⟪q.1, q.2⟫ ≤ c * N} :=
      measurableSet_le (by fun_prop) measurable_const
    have hcompl : Prod.map σ σ ⁻¹' {q | ⟪q.1, q.2⟫ ≤ c * N} =
        {q : T × T | c * N < ⟪σ q.1, σ q.2⟫}ᶜ := by
      ext q
      simp
    have := (Measure.isProbabilityMeasure_map_iff (μ := G) hσ.aemeasurable).2 inferInstance
    rw [Measure.map_prod_map _ _ hσ hσ, map_measureReal_apply (hσ.prodMap hσ) hm, hcompl,
      probReal_compl_eq_one_sub hS]
    linarith

/-- **The negative exponential moments of the mass of a random Gaussian half-space**, explicit in
the threshold `τ` (Talagrand, Volume II, Lemma 9.2.2). The constants `θ` and `C` depend only on
`b`, `c`, `d`, `δ` and `κ`. -/
theorem exists_forall_integral_exp_neg_log_mass_le {b c d δ κ : ℝ} (hc0 : 0 ≤ c) (hcb : c < b)
    (hbd : b ≤ d) (hκ0 : 0 ≤ κ) (hκ : κ < δ) : ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (T : Type*) [MeasurableSpace T] (ν G : Measure T)
        [IsProbabilityMeasure ν] [IsProbabilityMeasure G] (σ : T → E) (N τ : ℝ), Measurable σ →
        0 ≤ N → (∀ t, b * N ≤ ‖σ t‖ ^ 2 ∧ ‖σ t‖ ^ 2 ≤ d * N) →
        (∀ t, ν.real {s | c * N < ⟪σ s, σ t⟫} ≤ Real.exp (-(δ * N))) →
        (∀ S, G.real S ≤ ν.real S / Real.exp (-(κ * N))) →
        ∫ g, Real.exp (θ / (1 + τ ^ 2) * -Real.log (max (Real.exp (-(κ * N)))
          (G.real {t | τ ≤ (√N)⁻¹ * ⟪σ t, g⟫}))) ∂stdGaussian E ≤ C := by
  set d' : ℝ := max (max d 1) (max (δ - κ)⁻¹ (b - c)⁻¹) with hd'
  have hdd : d ≤ d' := (le_max_left _ _).trans (le_max_left _ _)
  have hd1 : 1 ≤ d' := (le_max_right _ _).trans (le_max_left _ _)
  have hinv {x : ℝ} (hx : 0 < x) (h : x⁻¹ ≤ d') : 1 ≤ d' * x := by
    have := mul_le_mul_of_nonneg_right h hx.le
    rwa [inv_mul_cancel₀ hx.ne'] at this
  have hdδ : 1 ≤ d' * (δ - κ) := hinv (sub_pos.2 hκ) ((le_max_left _ _).trans (le_max_right _ _))
  have hdc : 1 ≤ d' * (b - c) := hinv (sub_pos.2 hcb) ((le_max_right _ _).trans (le_max_right _ _))
  set K : ℝ := 4 * Real.exp (768 * d' ^ 4) with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (by norm_num)
    (Real.one_le_exp (by positivity))
  have hK0 : 0 < K := one_pos.trans_le hK1
  refine ⟨(2 * (K + κ * K ^ 2))⁻¹, Real.exp 1 * (2 + 3 * K), by positivity, by positivity, ?_⟩
  intro E _ _ _ _ _ T _ ν G _ _ σ N τ hσ hN0 hnorm hsep hG
  have hu : Measurable fun z : T × E => (√N)⁻¹ * ⟪σ z.1, z.2⟫ := by fun_prop
  have hpos (x : ℝ) : 0 < max (Real.exp (-(κ * N))) x := (Real.exp_pos _).trans_le (le_max_left _ _)
  have hb1 : Real.exp (-(κ * N)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ0 hN0))
  refine integral_exp_div_one_add_sq_le (N := N) hK1 hκ0
    (measurable_const.max (measurable_measureReal_setOf_le (G := G) hu τ)).log.neg
    (fun g => ?_) fun l hl hlN => ?_
  · have h := Real.log_le_log (Real.exp_pos (-(κ * N)))
      (le_max_left _ (G.real {t | τ ≤ (√N)⁻¹ * ⟪σ t, g⟫}))
    rw [Real.log_exp] at h
    linarith
  have hN : 0 < N := by
    have h1 : 0 < N / K := by nlinarith [sq_nonneg τ]
    simpa [hK0.ne'] using mul_pos h1 hK0
  have := (Measure.isProbabilityMeasure_map_iff (μ := G) hσ.aemeasurable).2 inferInstance
  obtain ⟨hb, hc⟩ := le_measureReal_map_of_separated hσ hN0 hdd (one_pos.trans_le hd1) hdδ
    hnorm hsep hG
  have hlogK : Real.log K ≤ K := Real.log_le_self hK0.le
  have he : K * Real.exp (-(N / K)) ≤ Real.exp (-l) := by
    nth_rw 1 [← Real.exp_log hK0]
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have he' : Real.exp (-l) ≤ Real.exp (-(K * τ ^ 2)) / K := by
    have h : Real.exp (-l) * K = Real.exp (-l + Real.log K) := by
      rw [Real.exp_add, Real.exp_log hK0]
    rw [le_div_iff₀ hK0, h, Real.exp_le_exp]
    linarith
  have key := measureReal_stdGaussian_measureReal_le_le_const_mul_rpow (G := G.map σ) (N := N)
    (b := b) (c := c) (d := d') (ε := Real.exp (-l)) (τ := τ) hK hN hc0 hcb (hbd.trans hdd) hdc
    hb hc he he'
  have hset (g : E) : (G.map σ).real {x | τ ≤ (√N)⁻¹ * ⟪x, g⟫} =
      G.real {t | τ ≤ (√N)⁻¹ * ⟪σ t, g⟫} :=
    map_measureReal_apply hσ (measurableSet_le measurable_const (by fun_prop))
  simp only [hset, ← Real.exp_mul, show -l * (1 / K) = -(l / K) by ring] at key
  refine (measureReal_mono fun g hg => ?_).trans key
  exact (le_max_right _ _).trans ((Real.log_le_iff_le_exp (hpos _)).1 (le_neg_of_le_neg hg))

/-- **Bernstein's inequality for a truncated Gaussian half-space partition function**, explicit in
the threshold `τ` (Talagrand, Volume II, Proposition 9.2.6). The number `L` depends only on `b`,
`c`, `d`, `δ` and `κ`. -/
theorem exists_forall_measureReal_le_abs_log_max_integral_sub_le_gaussian {b c d δ κ : ℝ}
    (hc0 : 0 ≤ c) (hcb : c < b) (hbd : b ≤ d) (hκ0 : 0 ≤ κ) (hκ : κ < δ) : ∃ L : ℝ, 0 < L ∧
      ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (T : Type*) [MeasurableSpace T] (ν : Measure T)
        [IsProbabilityMeasure ν] (J : Type*) [Fintype J] (σ : T → E) (N τ s : ℝ) (W : T → ℝ)
        (w : J → ℝ → ℝ) (X : (J → E) → ℝ), Measurable σ → 0 ≤ N →
        (∀ t, b * N ≤ ‖σ t‖ ^ 2 ∧ ‖σ t‖ ^ 2 ≤ d * N) →
        (∀ t, ν.real {s | c * N < ⟪σ s, σ t⟫} ≤ Real.exp (-(δ * N))) →
        Measurable W → (∀ t, 0 ≤ W t) → (∀ t, W t ≤ 1) → (∀ j, Measurable (w j)) →
        (∀ j x, 0 ≤ w j x) → (∀ j x, w j x ≤ 1) → (∀ j x, τ ≤ x → w j x = 1) →
        (∀ x, X x = Real.log (max (Real.exp (-(κ * N)))
          (∫ t, W t * ∏ j, w j ((√N)⁻¹ * ⟪σ t, x j⟫) ∂ν))) → 0 ≤ s →
        (Measure.pi fun _ : J => stdGaussian E).real
            {x | s ≤ |X x - ∫ y, X y ∂Measure.pi fun _ : J => stdGaussian E|} ≤
          2 * Real.exp (-(min (s ^ 2 / (Fintype.card J * (1 + τ ^ 2) ^ 2))
            (s / (1 + τ ^ 2)) / L)) := by
  obtain ⟨θ, C, hθ, hC, h⟩ := exists_forall_integral_exp_neg_log_mass_le.{u} hc0 hcb hbd hκ0 hκ
  set L : ℝ := 16 * C ^ 2 / θ ^ 2 + 4 / θ + 1 with hL
  have hL0 : 0 < L := by positivity
  refine ⟨L, hL0, ?_⟩
  intro E _ _ _ _ _ T _ ν _ J _ σ N τ s W w X hσ hN hnorm hsep hW hW0 hW1 hw hw0 hw1 hwτ hX hs
  have hτ : 0 < 1 + τ ^ 2 := by positivity
  have hsub := hasSubexponentialMGF_log_max_sub_integral_pi (ν := ν) (J := J) (Ω := fun _ => E)
    (u := fun _ t g => (√N)⁻¹ * ⟪σ t, g⟫) (b := Real.exp (-(κ * N))) (τ := τ) (W := W) (w := w)
    (P := fun _ => stdGaussian E) (θ := θ / (1 + τ ^ 2)) (C := C) (X := X) (div_pos hθ hτ)
    (Real.exp_pos _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ0 hN))) hW hW0 hW1
    (fun _ => by fun_prop) hw hw0 hw1 hwτ
    (fun _ G _ hG => h E T ν G σ N τ hσ hN hnorm hsep hG) hX
  refine (hsub.measure_abs_ge_le hs).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) zero_le_two)
  have h1 : 16 * C ^ 2 / θ ^ 2 ≤ L := by
    have : 0 ≤ 4 / θ := by positivity
    linarith
  have h2 : 4 / θ ≤ L := by
    have : 0 ≤ 16 * C ^ 2 / θ ^ 2 := by positivity
    linarith
  rw [← min_div_div_right hL0.le]
  refine min_le_min ?_ ?_
  · have hM : (0 : ℝ) ≤ s ^ 2 / (Fintype.card J * (1 + τ ^ 2) ^ 2) := by positivity
    have e : s ^ 2 / (2 * (Fintype.card J * (8 * C ^ 2 / (θ / (1 + τ ^ 2)) ^ 2))) =
        s ^ 2 / (Fintype.card J * (1 + τ ^ 2) ^ 2) / (16 * C ^ 2 / θ ^ 2) := by
      rw [div_div]; congr 1; field
    rw [e]
    exact div_le_div_of_nonneg_left hM (by positivity) h1
  · have e : s / (1 + τ ^ 2) / (4 / θ) = s / (1 + τ ^ 2) * θ / 4 := by field
    have e' : s / (2 * (2 / (θ / (1 + τ ^ 2)))) = s / (1 + τ ^ 2) * θ / 4 := by field
    rw [e', ← e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2

end ProbabilityTheory
