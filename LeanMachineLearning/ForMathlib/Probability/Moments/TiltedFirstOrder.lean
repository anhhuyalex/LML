/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# First order expansion of a tilted mean with a concentrating exponent

Tilt a probability measure by `exp (f (δ ω))`, where `δ` is a random vector with
`E ‖δ‖⁴ ≤ ε²` and `f` is bounded above and linear to second order, `|f x - L x| ≤ M ‖x‖²`. Then
for `O ∈ L²` the tilted mean is `E O + cov (O, L δ) + O (sd (O) ε)`. When `sd (O) = O (√ε)` the
remainder is of smaller order than the covariance term.

The version for a bounded exponent and bounded observable is
`MeasureTheory.abs_integral_tilted_sub_sub_covariance_le`; there the remainder is of order
`E A²`, which is not small compared with the covariance term.

## Main results

* `MeasureTheory.abs_integral_tilted_sub_sub_le_of_integral_sq_le`: the abstract form, with
  `L²` bounds on the linear part and the remainder of `exp`.
* `MeasureTheory.abs_integral_tilted_sub_sub_le_of_abs_sub_le_mul_sq`.
* `MeasureTheory.abs_covariance_tilted_sub_sub_le`: the tilted covariance.
-/

public section

open Real ProbabilityTheory

namespace MeasureTheory

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pointwise second order remainder of `exp ∘ f` for `f` bounded above. -/
private lemma abs_exp_sub_one_sub_le {x2 K M c u l : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hc : u ≤ c) (hx : 0 ≤ x2) (hl : |l| ≤ K * x2) (hul : |u - l| ≤ M * x2 ^ 2) :
    |exp u - 1 - l| ≤ ((exp c + 2) * (1 + (K + M) ^ 2) + (K + M) + M) * x2 ^ 2 := by
  have hu : |u| ≤ K * x2 + M * x2 ^ 2 := by
    have := abs_add_le l (u - l)
    rw [add_sub_cancel] at this
    linarith
  have he : |exp u - 1 - u| ≤ ((exp c + 2) * (1 + (K + M) ^ 2) + (K + M)) * x2 ^ 2 := by
    have hec := exp_pos c
    have hbig : |exp u - 1 - u| ≤ exp c + 1 + |u| := by
      have h1 : |exp u - 1| ≤ exp c + 1 := by
        rw [abs_le]
        have := exp_le_exp.2 hc
        have := exp_pos u
        constructor <;> linarith
      exact (abs_sub _ _).trans (by linarith)
    rcases le_total x2 1 with h | h
    · have huK : |u| ≤ (K + M) * x2 := by
        have : M * x2 ^ 2 ≤ M * x2 := mul_le_mul_of_nonneg_left (by nlinarith) hM
        linarith
      have h2 : |exp u - 1 - u| ≤ (exp c + 2) * u ^ 2 := by
        rcases le_total |u| 1 with h1 | h1
        · exact (abs_exp_sub_one_sub_id_le h1).trans
            (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
        · have hsq : 1 ≤ u ^ 2 := (one_le_sq_iff_one_le_abs u).2 h1
          have h3 : |u| ≤ u ^ 2 := by
            rw [← sq_abs]
            exact le_self_pow₀ h1 two_ne_zero
          nlinarith [mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ exp c + 1)]
      have h4 : u ^ 2 ≤ (K + M) ^ 2 * x2 ^ 2 := by
        rw [← mul_pow, ← sq_abs u]
        exact pow_le_pow_left₀ (abs_nonneg _) huK 2
      refine (h2.trans (mul_le_mul_of_nonneg_left h4 (by linarith))).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith [sq_nonneg (K + M)]
    · have h1 : 1 ≤ x2 ^ 2 := one_le_pow₀ h
      have huK : |u| ≤ (K + M) * x2 ^ 2 := by
        have : K * x2 ≤ K * x2 ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hK
        linarith
      have h2 : exp c + 1 ≤ (exp c + 2) * (1 + (K + M) ^ 2) * x2 ^ 2 := by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1)
        nlinarith [sq_nonneg (K + M)]
      linarith [add_mul ((exp c + 2) * (1 + (K + M) ^ 2)) (K + M) (x2 ^ 2)]
  have := abs_add_le (exp u - 1 - u) (u - l)
  rw [show exp u - 1 - u + (u - l) = exp u - 1 - l by ring] at this
  linarith [add_mul ((exp c + 2) * (1 + (K + M) ^ 2) + (K + M)) M (x2 ^ 2)]

/-- The tilted mean minus the mean, when `exp u = 1 + l + r`. -/
private lemma integral_tilted_sub_integral_eq_div {u l r O : Ω → ℝ} (hO : Integrable O μ)
    (hl : Integrable l μ) (hr : Integrable r μ)
    (hDl : Integrable (fun ω => (O ω - ∫ x, O x ∂μ) * l ω) μ)
    (hDr : Integrable (fun ω => (O ω - ∫ x, O x ∂μ) * r ω) μ)
    (hexp : ∀ ω, exp (u ω) = 1 + l ω + r ω) (hZ : ∫ ω, exp (u ω) ∂μ ≠ 0) :
    ∫ ω, O ω ∂μ.tilted u - ∫ ω, O ω ∂μ =
      (∫ ω, (O ω - ∫ x, O x ∂μ) * l ω ∂μ + ∫ ω, (O ω - ∫ x, O x ∂μ) * r ω ∂μ) /
        ∫ ω, exp (u ω) ∂μ := by
  set m := ∫ x, O x ∂μ with hm
  set D := fun ω => O ω - m with hD
  have hDi : Integrable D μ := hO.sub (integrable_const _)
  have hDli : Integrable (fun ω => D ω * l ω) μ := hDl
  have hDri : Integrable (fun ω => D ω * r ω) μ := hDr
  have hD0 : ∫ ω, D ω ∂μ = 0 := by
    rw [hD, integral_sub hO (integrable_const _)]
    simp [hm]
  have h (ω : Ω) : (exp (u ω) / ∫ x, exp (u x) ∂μ) • O ω =
      (D ω + D ω * l ω + D ω * r ω) / (∫ x, exp (u x) ∂μ) +
        m * (exp (u ω) / ∫ x, exp (u x) ∂μ) := by
    have e : O ω = D ω + m := by simp only [hD]; ring
    rw [smul_eq_mul, e, hexp]
    ring
  have h1lr : Integrable (fun ω => 1 + l ω + r ω) μ :=
    ((integrable_const (1 : ℝ)).add hl).add hr
  have hei : Integrable (fun ω => exp (u ω)) μ :=
    h1lr.congr (.of_forall fun ω => (hexp ω).symm)
  have h3 : Integrable (fun ω => D ω + D ω * l ω) μ := hDi.add hDli
  have h4 : Integrable (fun ω => D ω + D ω * l ω + D ω * r ω) μ := h3.add hDri
  change _ = (∫ ω, D ω * l ω ∂μ + ∫ ω, D ω * r ω ∂μ) / _
  rw [integral_tilted]
  simp only [h]
  rw [integral_add (h4.div_const _) ((hei.div_const _).const_mul _), integral_div,
    integral_const_mul, integral_div, div_self hZ, integral_add h3 hDri, integral_add hDi hDli,
    hD0]
  ring

/-- **A tilted mean to first order, abstract form.** Write `exp u = 1 + l + r` with
`E l² ≤ λ²`, `E r² ≤ ρ²` and `λ + ρ ≤ 1/2`. Then the mean of `O` under the tilt by `exp u`
is `E O + cov (O, l)` up to `2 a (ρ + λ (λ + ρ))`, where `a ≥ sd (O)`. -/
theorem abs_integral_tilted_sub_sub_le_of_integral_sq_le {u l O : Ω → ℝ} {a lam ρ : ℝ}
    (ha : 0 ≤ a) (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (hO : MemLp O 2 μ)
    (hvar : ∫ ω, (O ω - ∫ x, O x ∂μ) ^ 2 ∂μ ≤ a ^ 2) (hl : MemLp l 2 μ)
    (hr : MemLp (fun ω => exp (u ω) - 1 - l ω) 2 μ) (hlsq : ∫ ω, l ω ^ 2 ∂μ ≤ lam ^ 2)
    (hrsq : ∫ ω, (exp (u ω) - 1 - l ω) ^ 2 ∂μ ≤ ρ ^ 2) (hsmall : lam + ρ ≤ 1 / 2) :
    |∫ ω, O ω ∂μ.tilted u - ∫ ω, O ω ∂μ -
        (∫ ω, O ω * l ω ∂μ - (∫ ω, O ω ∂μ) * ∫ ω, l ω ∂μ)| ≤
      2 * a * (ρ + lam * (lam + ρ)) := by
  set r := fun ω => exp (u ω) - 1 - l ω with hrdef
  set m := ∫ x, O x ∂μ with hm
  set D := fun ω => O ω - m with hD
  have hDm : MemLp D 2 μ := hO.sub (memLp_const _)
  have h1 : MemLp (fun _ : Ω => (1 : ℝ)) 2 μ := memLp_const _
  have h1s : ∫ _ : Ω, (1 : ℝ) ^ 2 ∂μ ≤ 1 ^ 2 := by simp
  have hDl := ProbabilityTheory.abs_integral_mul_le_of_integral_sq_le hDm hl ha hlam hvar hlsq
  have hDr := ProbabilityTheory.abs_integral_mul_le_of_integral_sq_le hDm hr ha hρ hvar hrsq
  have hl1 := ProbabilityTheory.abs_integral_mul_le_of_integral_sq_le hl h1 hlam zero_le_one
    hlsq h1s
  have hr1 := ProbabilityTheory.abs_integral_mul_le_of_integral_sq_le hr h1 hρ zero_le_one
    hrsq h1s
  simp only [mul_one] at hl1 hr1
  have hli := hl.integrable one_le_two
  have hri := hr.integrable one_le_two
  set Z := ∫ ω, exp (u ω) ∂μ with hZ
  have hexp (ω : Ω) : exp (u ω) = 1 + l ω + r ω := by simp only [hrdef]; ring
  have h1l : Integrable (fun ω => 1 + l ω) μ := (integrable_const (1 : ℝ)).add hli
  have hZ1 : Z = 1 + ∫ ω, l ω ∂μ + ∫ ω, r ω ∂μ := by
    simp only [hZ, hexp]
    rw [integral_add h1l hri, integral_add (integrable_const _) hli]
    simp
  have hZh : 1 / 2 ≤ Z := by
    have := (abs_le.1 hl1).1
    have := (abs_le.1 hr1).1
    linarith
  have hZ0 : 0 < Z := lt_of_lt_of_le (by norm_num) hZh
  have htilt := integral_tilted_sub_integral_eq_div (O := O) (hO.integrable one_le_two) hli hri
    (hDm.integrable_mul hl) (hDm.integrable_mul hr) hexp hZ0.ne'
  have hcov : ∫ ω, O ω * l ω ∂μ - m * ∫ ω, l ω ∂μ = ∫ ω, D ω * l ω ∂μ := by
    have h (ω : Ω) : D ω * l ω = O ω * l ω - m * l ω := by simp only [hD]; ring
    have hOl : Integrable (fun ω => O ω * l ω) μ := hO.integrable_mul hl
    simp only [h]
    rw [integral_sub hOl (hli.const_mul _), integral_const_mul]
  rw [htilt, hcov, div_sub' hZ0.ne', abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
  have h3 : |1 - Z| ≤ lam + ρ := by
    rw [hZ1, abs_le]
    have := abs_le.1 hl1
    have := abs_le.1 hr1
    constructor <;> linarith [this.1, this.2]
  have hnum : |∫ ω, D ω * l ω ∂μ + ∫ ω, D ω * r ω ∂μ - Z * ∫ ω, D ω * l ω ∂μ| ≤
      a * ρ + a * lam * (lam + ρ) := by
    rw [show ∫ ω, D ω * l ω ∂μ + ∫ ω, D ω * r ω ∂μ - Z * ∫ ω, D ω * l ω ∂μ =
      ∫ ω, D ω * r ω ∂μ + (∫ ω, D ω * l ω ∂μ) * (1 - Z) by ring]
    refine (abs_add_le _ _).trans (add_le_add hDr ?_)
    rw [abs_mul]
    exact mul_le_mul hDl h3 (abs_nonneg _) (mul_nonneg ha hlam)
  have h0 : 0 ≤ a * (ρ + lam * (lam + ρ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hZh h0]

omit [NormedSpace ℝ E] in
/-- The second moment of `‖δ‖` from the fourth. -/
private lemma memLp_norm_sq_and_integral_le {δ : Ω → E} {ε : ℝ} (hε : 0 ≤ ε)
    (hδ : AEStronglyMeasurable δ μ) (hδ4 : Integrable (fun ω => ‖δ ω‖ ^ 4) μ)
    (hmom : ∫ ω, ‖δ ω‖ ^ 4 ∂μ ≤ ε ^ 2) :
    MemLp (fun ω => ‖δ ω‖ ^ 2) 2 μ ∧ ∫ ω, ‖δ ω‖ ^ 2 ∂μ ≤ ε := by
  have hsq : MemLp (fun ω => ‖δ ω‖ ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hδ.norm.pow 2)).2 ?_
    exact hδ4.congr (.of_forall fun ω => (pow_mul ‖δ ω‖ 2 2))
  have hsq2 : ∫ ω, (‖δ ω‖ ^ 2) ^ 2 ∂μ ≤ ε ^ 2 := by simpa only [← pow_mul] using hmom
  refine ⟨hsq, ?_⟩
  have h := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hsq
    (memLp_const (1 : ℝ) (μ := μ) (p := 2))
  simp only [mul_one, one_pow, integral_const, probReal_univ, one_smul] at h
  exact (sq_le_sq₀ (integral_nonneg fun _ => sq_nonneg _) hε).1 (h.trans hsq2)

omit [IsProbabilityMeasure μ] in
/-- The linear score `L δ` is square integrable, of second moment at most `‖L‖² ε`. -/
private lemma memLp_and_integral_sq_apply_le (L : E →L[ℝ] ℝ) {δ : Ω → E} {ε : ℝ} (hε : 0 ≤ ε)
    (hsq : Integrable (fun ω => ‖δ ω‖ ^ 2) μ ∧ AEStronglyMeasurable δ μ)
    (h2 : ∫ ω, ‖δ ω‖ ^ 2 ∂μ ≤ ε) :
    MemLp (fun ω => L (δ ω)) 2 μ ∧ ∫ ω, L (δ ω) ^ 2 ∂μ ≤ (‖L‖ * √ε) ^ 2 := by
  have hlm : MemLp (fun ω => L (δ ω)) 2 μ :=
    L.comp_memLp' ((memLp_two_iff_integrable_sq_norm hsq.2).2 hsq.1)
  refine ⟨hlm, ?_⟩
  have h (ω : Ω) : L (δ ω) ^ 2 ≤ ‖L‖ ^ 2 * ‖δ ω‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs (L (δ ω))]
    exact pow_le_pow_left₀ (abs_nonneg _) (L.le_opNorm _) 2
  refine (integral_mono hlm.integrable_sq (hsq.1.const_mul _) h).trans ?_
  rw [integral_const_mul, mul_pow, sq_sqrt hε]
  exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-- **A tilted mean to first order.** With `C` the explicit remainder constant, if
`‖L‖ √ε + C ε ≤ 1/2` then the tilted mean of `O` differs from
`E O + cov (O, L δ)` by at most `2 a ε (C + ‖L‖² + ‖L‖ C √ε)`, where `a ≥ sd (O)`. -/
theorem abs_integral_tilted_sub_sub_le_of_abs_sub_le_mul_sq {f : E → ℝ} {L : E →L[ℝ] ℝ}
    {δ : Ω → E} {O : Ω → ℝ} {M c a ε C : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hδ : AEStronglyMeasurable δ μ) (hδ4 : Integrable (fun ω => ‖δ ω‖ ^ 4) μ)
    (hmom : ∫ ω, ‖δ ω‖ ^ 4 ∂μ ≤ ε ^ 2) (hO : MemLp O 2 μ)
    (hvar : ∫ ω, (O ω - ∫ x, O x ∂μ) ^ 2 ∂μ ≤ a ^ 2)
    (hfm : AEStronglyMeasurable (fun ω => f (δ ω)) μ) (hfc : ∀ᵐ ω ∂μ, f (δ ω) ≤ c)
    (hfL : ∀ᵐ ω ∂μ, |f (δ ω) - L (δ ω)| ≤ M * ‖δ ω‖ ^ 2)
    (hC : C = (exp c + 2) * (1 + (‖L‖ + M) ^ 2) + (‖L‖ + M) + M)
    (hsmall : ‖L‖ * √ε + C * ε ≤ 1 / 2) :
    |∫ ω, O ω ∂μ.tilted (fun ω => f (δ ω)) - ∫ ω, O ω ∂μ -
        (∫ ω, O ω * L (δ ω) ∂μ - (∫ ω, O ω ∂μ) * ∫ ω, L (δ ω) ∂μ)| ≤
      2 * a * ε * (C + ‖L‖ ^ 2 + ‖L‖ * C * √ε) := by
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨hsq, h2⟩ := memLp_norm_sq_and_integral_le hε hδ hδ4 hmom
  have hsq2 : ∫ ω, (‖δ ω‖ ^ 2) ^ 2 ∂μ ≤ ε ^ 2 := by simpa only [← pow_mul] using hmom
  obtain ⟨hlm, hlsq⟩ := memLp_and_integral_sq_apply_le L hε ⟨hsq.integrable one_le_two, hδ⟩ h2
  have hrb : ∀ᵐ ω ∂μ, |exp (f (δ ω)) - 1 - L (δ ω)| ≤ C * ‖δ ω‖ ^ 2 := by
    filter_upwards [hfc, hfL] with ω h1 h3
    rw [hC]
    exact abs_exp_sub_one_sub_le (norm_nonneg _) hM h1 (norm_nonneg _) (L.le_opNorm _) h3
  have hrm : MemLp (fun ω => exp (f (δ ω)) - 1 - L (δ ω)) 2 μ :=
    (hsq.const_mul C).mono' (((continuous_exp.comp_aestronglyMeasurable hfm).sub
      aestronglyMeasurable_const).sub hlm.aestronglyMeasurable) hrb
  have hrsq : ∫ ω, (exp (f (δ ω)) - 1 - L (δ ω)) ^ 2 ∂μ ≤ (C * ε) ^ 2 := by
    have h : ∀ᵐ ω ∂μ, (exp (f (δ ω)) - 1 - L (δ ω)) ^ 2 ≤ C ^ 2 * (‖δ ω‖ ^ 2) ^ 2 := by
      filter_upwards [hrb] with ω h
      rw [← mul_pow, ← sq_abs (exp (f (δ ω)) - 1 - L (δ ω))]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    refine (integral_mono_ae hrm.integrable_sq (hsq.integrable_sq.const_mul _) h).trans ?_
    rw [integral_const_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
  refine (abs_integral_tilted_sub_sub_le_of_integral_sq_le ha (by positivity)
    (mul_nonneg hC0 hε) hO hvar hlm hrm hlsq hrsq hsmall).trans_eq ?_
  have hs : √ε * √ε = ε := mul_self_sqrt hε
  linear_combination 2 * a * ‖L‖ ^ 2 * hs

omit [IsProbabilityMeasure μ] in
/-- A probability measure tilted by a bounded-above exponent is dominated by the measure. -/
private lemma tilted_le_smul {g : Ω → ℝ} {c : ℝ} (hg : ∀ᵐ ω ∂μ, g ω ≤ c) :
    μ.tilted g ≤ ENNReal.ofReal (exp c / ∫ ω, exp (g ω) ∂μ) • μ := by
  rw [Measure.tilted, ← withDensity_const]
  refine withDensity_mono (hg.mono fun ω h => ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right (exp_le_exp.2 h) (integral_nonneg fun _ => (exp_pos _).le)

/-- **A tilted covariance to first order**: it is the covariance plus the third joint cumulant of
the two observables with the linear score `L δ`, up to `O(ε)`. -/
theorem abs_covariance_tilted_sub_sub_le {f : E → ℝ} {L : E →L[ℝ] ℝ} {δ : Ω → E}
    {O₁ O₂ : Ω → ℝ} {M c a₁ a₂ b ε C : ℝ} (hM : 0 ≤ M) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb : 0 ≤ b) (hε : 0 ≤ ε) (hδ : AEStronglyMeasurable δ μ)
    (hδ4 : Integrable (fun ω => ‖δ ω‖ ^ 4) μ) (hmom : ∫ ω, ‖δ ω‖ ^ 4 ∂μ ≤ ε ^ 2)
    (hO₁ : MemLp O₁ 2 μ) (hO₂ : MemLp O₂ 2 μ)
    (hP : MemLp (fun ω => (O₁ ω - ∫ x, O₁ x ∂μ) * (O₂ ω - ∫ x, O₂ x ∂μ)) 2 μ)
    (hv₁ : ∫ ω, (O₁ ω - ∫ x, O₁ x ∂μ) ^ 2 ∂μ ≤ a₁ ^ 2)
    (hv₂ : ∫ ω, (O₂ ω - ∫ x, O₂ x ∂μ) ^ 2 ∂μ ≤ a₂ ^ 2)
    (hvP : ∫ ω, ((O₁ ω - ∫ x, O₁ x ∂μ) * (O₂ ω - ∫ x, O₂ x ∂μ) - cov[O₁, O₂; μ]) ^ 2 ∂μ
      ≤ b ^ 2)
    (hfm : AEStronglyMeasurable (fun ω => f (δ ω)) μ) (hfc : ∀ᵐ ω ∂μ, f (δ ω) ≤ c)
    (hfL : ∀ᵐ ω ∂μ, |f (δ ω) - L (δ ω)| ≤ M * ‖δ ω‖ ^ 2)
    (hC : C = (exp c + 2) * (1 + (‖L‖ + M) ^ 2) + (‖L‖ + M) + M)
    (hsmall : ‖L‖ * √ε + C * ε ≤ 1 / 2) :
    |cov[O₁, O₂; μ.tilted fun ω => f (δ ω)] - cov[O₁, O₂; μ] -
        (∫ ω, (O₁ ω - ∫ x, O₁ x ∂μ) * (O₂ ω - ∫ x, O₂ x ∂μ) * L (δ ω) ∂μ
          - cov[O₁, O₂; μ] * ∫ ω, L (δ ω) ∂μ)| ≤
      2 * b * ε * (C + ‖L‖ ^ 2 + ‖L‖ * C * √ε)
        + a₁ * a₂ * (‖L‖ * √ε + 2 * ε * (C + ‖L‖ ^ 2 + ‖L‖ * C * √ε)) ^ 2 := by
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  set K := C + ‖L‖ ^ 2 + ‖L‖ * C * √ε with hK
  obtain ⟨hsq, h2⟩ := memLp_norm_sq_and_integral_le hε hδ hδ4 hmom
  obtain ⟨hlm, hlsq⟩ := memLp_and_integral_sq_apply_le L hε ⟨hsq.integrable one_le_two, hδ⟩ h2
  have hmean : ∀ {O : Ω → ℝ} {a : ℝ}, 0 ≤ a → MemLp O 2 μ →
      ∫ ω, (O ω - ∫ x, O x ∂μ) ^ 2 ∂μ ≤ a ^ 2 →
      |∫ ω, O ω ∂μ.tilted (fun ω => f (δ ω)) - ∫ ω, O ω ∂μ -
        (∫ ω, O ω * L (δ ω) ∂μ - (∫ ω, O ω ∂μ) * ∫ ω, L (δ ω) ∂μ)| ≤ 2 * a * ε * K :=
    fun ha hO hv => abs_integral_tilted_sub_sub_le_of_abs_sub_le_mul_sq hM ha hε hδ hδ4 hmom hO
      hv hfm hfc hfL hC hsmall
  set ν := μ.tilted fun ω => f (δ ω) with hν
  have hfi : Integrable (fun ω => exp (f (δ ω))) μ :=
    .of_bound (continuous_exp.comp_aestronglyMeasurable hfm) (exp c) (hfc.mono fun ω h => by
      rw [Real.norm_eq_abs, abs_exp]
      exact exp_le_exp.2 h)
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hfi
  have hν2 : ∀ {O : Ω → ℝ}, MemLp O 2 μ → MemLp O 2 ν := fun hO =>
    hO.of_measure_le_smul ENNReal.ofReal_ne_top (tilted_le_smul hfc)
  set D₁ := fun ω => O₁ ω - ∫ x, O₁ x ∂μ with hD₁
  set D₂ := fun ω => O₂ ω - ∫ x, O₂ x ∂μ with hD₂
  have hD : ∀ {O : Ω → ℝ} {a : ℝ}, 0 ≤ a → MemLp O 2 μ →
      ∫ ω, (O ω - ∫ x, O x ∂μ) ^ 2 ∂μ ≤ a ^ 2 →
      |∫ ω, (O ω - ∫ x, O x ∂μ) ∂ν| ≤ a * (‖L‖ * √ε + 2 * ε * K) := fun {O a} ha hO hv => by
    set D := fun ω => O ω - ∫ x, O x ∂μ with hDdef
    have hDm : MemLp D 2 μ := hO.sub (memLp_const _)
    have hD0 : ∫ ω, D ω ∂μ = 0 := by
      rw [hDdef, integral_sub (hO.integrable one_le_two) (integrable_const _)]
      simp
    have h := hmean (O := D) ha hDm (by simpa [hD0] using hv)
    rw [hD0, sub_zero, zero_mul, sub_zero] at h
    have hcs := ProbabilityTheory.abs_integral_mul_le_of_integral_sq_le hDm hlm ha
      (by positivity) hv hlsq
    linarith [abs_sub_abs_le_abs_sub (∫ ω, D ω ∂ν) (∫ ω, D ω * L (δ ω) ∂μ)]
  have hcov : cov[O₁, O₂; μ] = ∫ ω, D₁ ω * D₂ ω ∂μ := rfl
  have hcovν : cov[O₁, O₂; ν] = ∫ ω, D₁ ω * D₂ ω ∂ν - (∫ ω, D₁ ω ∂ν) * ∫ ω, D₂ ω ∂ν := by
    rw [← covariance_sub_const_left ((hν2 hO₁).integrable one_le_two) (∫ x, O₁ x ∂μ),
      ← covariance_sub_const_right ((hν2 hO₂).integrable one_le_two) (∫ x, O₂ x ∂μ)]
    exact covariance_eq_sub (hν2 (hO₁.sub (memLp_const _))) (hν2 (hO₂.sub (memLp_const _)))
  have hprod := hmean (O := fun ω => D₁ ω * D₂ ω) hb hP (by rw [← hcov]; exact hvP)
  rw [← hcov] at hprod
  have h12 := mul_le_mul (hD ha₁ hO₁ hv₁) (hD ha₂ hO₂ hv₂) (abs_nonneg _)
    (le_trans (abs_nonneg _) (hD ha₁ hO₁ hv₁))
  rw [← abs_mul] at h12
  rw [hcovν]
  have habs := abs_sub
    (∫ ω, D₁ ω * D₂ ω ∂ν - cov[O₁, O₂; μ] - (∫ ω, D₁ ω * D₂ ω * L (δ ω) ∂μ
      - cov[O₁, O₂; μ] * ∫ ω, L (δ ω) ∂μ)) ((∫ ω, D₁ ω ∂ν) * ∫ ω, D₂ ω ∂ν)
  refine le_trans (le_of_eq (by congr 1; ring)) (habs.trans (add_le_add hprod (h12.trans_eq ?_)))
  ring

end MeasureTheory
