/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ConditionalProbability
import LeanMachineLearning.ForMathlib.InformationTheory.KullbackLeibler.ExponentialMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Basic
import TauCeti.InformationTheory.KullbackLeibler.Convex
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Legendre transform of a logarithmic moment generating function

Among the probability measures under which a random variable has a mean of at least `t`, the least
relative entropy to a given measure is the Legendre transform of the logarithmic moment generating
function at `t`. The proof takes a supporting line of the least relative entropy, which is convex in
the mean. If `t` is the largest possible mean, it uses the limit `l → ∞` instead.

## Main results

* `InformationTheory.iSup_mul_sub_log_integral_exp_eq_iInf_klDiv`: the duality.
* `InformationTheory.klDiv_cond_eq`: the relative entropy of a conditional law.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 4.13.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real

open scoped ENNReal NNReal Topology

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
  {c t : ℝ}

/-- The least relative entropy with a given mean of `Y` is convex in the mean. Here `c` is a lower
bound at the mean `t`, and the slopes to the left and to the right of `t` are compared. -/
private theorem div_sub_integral_le_div_integral_sub
    (hc : ∀ ν : Measure Ω, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ → Integrable Y ν →
      ∫ x, Y x ∂ν = t → c ≤ (klDiv ν μ).toReal)
    {ν₁ ν₂ : Measure Ω} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hf₁ : klDiv ν₁ μ ≠ ∞) (hi₁ : Integrable Y ν₁) (hf₂ : klDiv ν₂ μ ≠ ∞) (hi₂ : Integrable Y ν₂)
    (h1 : ∫ x, Y x ∂ν₁ < t) (h2 : t < ∫ x, Y x ∂ν₂) :
    (c - (klDiv ν₁ μ).toReal) / (t - ∫ x, Y x ∂ν₁) ≤
      ((klDiv ν₂ μ).toReal - c) / (∫ x, Y x ∂ν₂ - t) := by
  set m₁ := ∫ x, Y x ∂ν₁
  set m₂ := ∫ x, Y x ∂ν₂
  have h12 : 0 < m₂ - m₁ := by linarith
  let a : ℝ≥0 := ⟨(m₂ - t) / (m₂ - m₁), by apply div_nonneg <;> linarith⟩
  let b : ℝ≥0 := ⟨(t - m₁) / (m₂ - m₁), by apply div_nonneg <;> linarith⟩
  have ha : (a : ℝ) = (m₂ - t) / (m₂ - m₁) := rfl
  have hb : (b : ℝ) = (t - m₁) / (m₂ - m₁) := rfl
  have hab : a + b = 1 := by
    rw [← NNReal.coe_inj, NNReal.coe_add, ha, hb]
    field_simp
    simp
  have hle := TauCeti.klDiv_smul_add_smul_le (μ := ν₁) (ν := ν₂) (ρ := μ) hab
  have hprob : IsProbabilityMeasure (a • ν₁ + b • ν₂) :=
    TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul (by exact_mod_cast hab) ν₁ ν₂
  have hfin : a * klDiv ν₁ μ + b * klDiv ν₂ μ ≠ ∞ := by finiteness
  have h3 := hc _ hprob (ne_top_of_le_ne_top hfin hle)
    ((hi₁.smul_measure_nnreal).add_measure hi₂.smul_measure_nnreal) (by
      rw [integral_add_measure hi₁.smul_measure_nnreal hi₂.smul_measure_nnreal]
      simp only [integral_smul_nnreal_measure, NNReal.smul_def, ha, hb, smul_eq_mul]
      change (m₂ - t) / (m₂ - m₁) * m₁ + (t - m₁) / (m₂ - m₁) * m₂ = t
      field_simp
      ring)
  have h4 := h3.trans (ENNReal.toReal_mono hfin hle)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at h4
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ha, hb, div_mul_eq_mul_div] at h4
  rw [← add_div, le_div_iff₀ h12] at h4
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- The supporting line of the least relative entropy with a given mean of `Y`, at a mean `t` that
is between two possible means. -/
private theorem exists_forall_mul_integral_le (hY : Integrable Y μ) (hY0 : ∫ x, Y x ∂μ < t)
    (hc : ∀ ν : Measure Ω, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ → Integrable Y ν →
      ∫ x, Y x ∂ν = t → c ≤ (klDiv ν μ).toReal)
    (h : ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧ klDiv ν μ ≠ ∞ ∧ Integrable Y ν ∧
      t < ∫ x, Y x ∂ν) :
    ∃ l : ℝ, ∀ ν : Measure Ω, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ → Integrable Y ν →
      l * ∫ x, Y x ∂ν ≤ (klDiv ν μ).toReal + (l * t - c) := by
  let A : Set (ℝ × ℝ) := {p | ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧ klDiv ν μ ≠ ∞ ∧
    Integrable Y ν ∧ ∫ x, Y x ∂ν = p.1 ∧ (klDiv ν μ).toReal = p.2}
  have key : ∀ p ∈ A, ∀ q ∈ A, p.1 < t → t < q.1 →
      (c - p.2) / (t - p.1) ≤ (q.2 - c) / (q.1 - t) := by
    rintro ⟨m₁, d₁⟩ ⟨ν₁, hν₁, hf₁, hi₁, rfl, rfl⟩ ⟨m₂, d₂⟩ ⟨ν₂, hν₂, hf₂, hi₂, rfl, rfl⟩ h1 h2
    exact div_sub_integral_le_div_integral_sub hc hf₁ hi₁ hf₂ hi₂ h1 h2
  obtain ⟨ν, hν, hf, hi, hν2⟩ := h
  obtain ⟨l, hl₁, hl₂⟩ := exists_between_of_forall_le
    (s := (fun p : ℝ × ℝ ↦ (c - p.2) / (t - p.1)) '' {p ∈ A | p.1 < t})
    (t := (fun p : ℝ × ℝ ↦ (p.2 - c) / (p.1 - t)) '' {p ∈ A | t < p.1})
    ⟨_, (_, _), ⟨⟨μ, inferInstance, by simp, hY, rfl, rfl⟩, hY0⟩, rfl⟩
    ⟨_, (_, _), ⟨⟨ν, hν, hf, hi, rfl, rfl⟩, hν2⟩, rfl⟩ (by
      rintro _ ⟨p, ⟨hp, hpt⟩, rfl⟩ _ ⟨q, ⟨hq, hqt⟩, rfl⟩
      exact key p hp q hq hpt hqt)
  refine ⟨l, fun ν hν hf hi ↦ ?_⟩
  rcases lt_trichotomy (∫ x, Y x ∂ν) t with hlt | heq | hgt
  · have : (c - (klDiv ν μ).toReal) / (t - ∫ x, Y x ∂ν) ≤ l :=
      hl₁ ⟨(_, _), ⟨⟨ν, hν, hf, hi, rfl, rfl⟩, hlt⟩, rfl⟩
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  · rw [heq]
    linarith [hc ν hν hf hi heq]
  · have : l ≤ ((klDiv ν μ).toReal - c) / (∫ x, Y x ∂ν - t) :=
      hl₂ ⟨(_, _), ⟨⟨ν, hν, hf, hi, rfl, rfl⟩, hgt⟩, rfl⟩
    rw [le_div_iff₀ (by linarith)] at this
    linarith

/-- The relative entropy of a conditional law `μ[|S]` to `μ` is `-log (μ S)`. -/
theorem klDiv_cond_eq {S : Set Ω} (hS : NullMeasurableSet S μ) (h0 : μ S ≠ 0) :
    klDiv μ[|S] μ = ENNReal.ofReal (-log (μ.real S)) := by
  have hd : μ[|S] = μ.withDensity (S.indicator fun _ ↦ (μ S)⁻¹) := by
    rw [ProbabilityTheory.cond, withDensity_indicator₀ hS, withDensity_const]
  have := cond_isProbabilityMeasure h0
  have hac : μ[|S] ≪ μ := cond_absolutelyContinuous
  have hllr : llr μ[|S] μ =ᵐ[μ[|S]] fun _ ↦ -log (μ.real S) := by
    have h1 := hac.ae_le (hd ▸ Measure.rnDeriv_withDensity₀ μ (aemeasurable_const.indicator₀ hS))
    filter_upwards [h1, ae_cond_mem₀ hS] with x hx hxS
    simp only [llr, hx, Set.indicator_of_mem hxS, ENNReal.toReal_inv, log_inv, measureReal_def]
  rw [klDiv_of_ac_of_integrable hac ((integrable_const _).congr hllr.symm),
    integral_congr_ae hllr]
  simp

/-- If `log ∫ exp (n Y) ≤ n t` for all natural numbers `n`, then `Y ≤ t` almost surely. -/
private theorem ae_le_of_forall_log_integral_exp_le
    (h1 : ∀ n : ℕ, Integrable (fun x ↦ exp (n * Y x)) μ ∧ log (∫ x, exp (n * Y x) ∂μ) ≤ n * t) :
    ∀ᵐ x ∂μ, Y x ≤ t := by
  have h2 (k : ℕ) : ∀ᵐ x ∂μ, Y x < t + 1 / ((k : ℝ) + 1) := by
    have hε : 0 < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat
    have h3 (n : ℕ) : μ.real {x | t + 1 / ((k : ℝ) + 1) ≤ Y x} ≤
        exp (-(1 / ((k : ℝ) + 1)) * n) := by
      have hn := h1 n
      refine (measure_ge_le_exp_mul_mgf _ n.cast_nonneg hn.1).trans ?_
      have h4 := (log_le_iff_le_exp (integral_exp_pos hn.1)).1 hn.2
      refine (mul_le_mul_of_nonneg_left h4 (exp_pos _).le).trans_eq ?_
      rw [← exp_add]
      ring_nf
    have h5 := ge_of_tendsto' (tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hε))) h3
    rw [ae_iff]
    simpa only [not_lt] using (measureReal_eq_zero_iff).1 (h5.antisymm measureReal_nonneg)
  filter_upwards [ae_all_iff.2 h2] with x hx
  by_contra! hlt
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
  linarith [hx k]

/-- If `Y ≤ t` almost surely, then `∫ exp (n (Y - t))` tends to `ℙ (Y = t)`. -/
private theorem tendsto_integral_exp_mul_sub (hY : AEMeasurable Y μ) (hle : ∀ᵐ x ∂μ, Y x ≤ t) :
    Tendsto (fun n : ℕ ↦ ∫ x, exp (n * (Y x - t)) ∂μ) atTop (𝓝 (μ.real {x | Y x = t})) := by
  have hS : NullMeasurableSet {x | Y x = t} μ := hY.nullMeasurable (measurableSet_singleton t)
  have hind : ∫ x, {x | Y x = t}.indicator (1 : Ω → ℝ) x ∂μ = μ.real {x | Y x = t} := by
    rw [integral_indicator₀ hS]
    simp
  rw [← hind]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun n ↦ ((hY.sub_const t).const_mul _).exp.aestronglyMeasurable) (integrable_const 1)
    (fun n ↦ ?_) ?_
  · filter_upwards [hle] with x hx
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (sub_nonpos.2 hx)
  · filter_upwards [hle] with x hx
    rcases hx.eq_or_lt with heq | hlt
    · simp [heq]
    · rw [Set.indicator_of_notMem (show x ∉ {x | Y x = t} from hlt.ne)]
      exact tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.2 hlt))

/-- The case of the duality where `t` is the largest possible mean of `Y`. -/
private theorem exists_log_integral_exp_le_of_forall_integral_le (hY : AEMeasurable Y μ)
    (hc : 0 ≤ c)
    (h : ∀ ν : Measure Ω, IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ → Integrable Y ν →
      ∫ x, Y x ∂ν ≤ t)
    (hc' : ∀ ν : Measure Ω, IsProbabilityMeasure ν → Integrable Y ν → ∫ x, Y x ∂ν = t →
      ENNReal.ofReal c < klDiv ν μ) :
    ∃ l : ℝ, Integrable (fun x ↦ exp (l * Y x)) μ ∧
      log (∫ x, exp (l * Y x) ∂μ) ≤ l * t - c := by
  have h1 (l : ℝ) (hl : 0 ≤ l) : Integrable (fun x ↦ exp (l * Y x)) μ ∧
      log (∫ x, exp (l * Y x) ∂μ) ≤ l * t := by
    refine (integrable_exp_and_log_integral_exp_le_iff (hY.const_mul l)).2 fun ν hν hf hi ↦ ?_
    rw [integral_const_mul]
    rcases hl.eq_or_lt with rfl | hl0
    · simp
    have hi' := (integrable_const_mul_iff (isUnit_iff_ne_zero.2 hl0.ne') Y).1 hi
    linarith [mul_le_mul_of_nonneg_left (h ν hν hf hi') hl, ENNReal.toReal_nonneg (a := klDiv ν μ)]
  have hle := ae_le_of_forall_log_integral_exp_le fun n : ℕ ↦ h1 n n.cast_nonneg
  set q := μ.real {x | Y x = t}
  have hS : NullMeasurableSet {x | Y x = t} μ := hY.nullMeasurable (measurableSet_singleton t)
  have hlim : Tendsto (fun n : ℕ ↦ ∫ x, exp (n * (Y x - t)) ∂μ) atTop (𝓝 q) :=
    tendsto_integral_exp_mul_sub hY hle
  have hq : q < exp (-c) := by
    rcases measureReal_nonneg.eq_or_lt with h0 | h0
    · exact h0.symm.trans_lt (exp_pos _)
    have hμ0 : μ {x | Y x = t} ≠ 0 := fun h ↦ h0.ne' (by simp [measureReal_def, h])
    have := cond_isProbabilityMeasure hμ0
    have hYt : Y =ᵐ[μ[|{x | Y x = t}]] fun _ ↦ t := ae_cond_mem₀ hS
    have h2 := hc' _ this ((integrable_const t).congr hYt.symm) (by
      rw [integral_congr_ae hYt]
      simp)
    rw [klDiv_cond_eq hS hμ0] at h2
    rw [← log_lt_iff_lt_exp h0]
    linarith [(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc).1 h2]
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hq).exists
  refine ⟨n, (h1 n n.cast_nonneg).1, ?_⟩
  have h2 : ∫ x, exp (n * Y x) ∂μ = exp (n * t) * ∫ x, exp (n * (Y x - t)) ∂μ := by
    rw [← integral_const_mul]
    congr with x
    rw [← exp_add]
    ring_nf
  have h3 : 0 < ∫ x, exp (n * (Y x - t)) ∂μ := by
    have h4 := integral_exp_pos (h1 n n.cast_nonneg).1
    rw [h2] at h4
    exact pos_of_mul_pos_right h4 (exp_pos _).le
  rw [h2, log_mul (exp_pos _).ne' h3.ne', log_exp]
  linarith [(log_lt_iff_lt_exp h3).2 hn]

/-- **The Legendre transform of the logarithmic moment generating function is a least relative
entropy.** Let `Y` be integrable for the probability measure `μ`, and let `t` be at least its mean.
The supremum of `l t - log ∫ exp (l Y) ∂μ` over the real numbers `l` with a finite exponential
moment is the infimum of the relative entropy `D(ν ‖ μ)` over the probability measures `ν` for which
`Y` is integrable with a mean of at least `t`. No exponential moment is assumed, and both sides may
be infinite. -/
theorem iSup_mul_sub_log_integral_exp_eq_iInf_klDiv (hY : Integrable Y μ) (ht : ∫ x, Y x ∂μ ≤ t) :
    ⨆ (l : ℝ) (_ : Integrable (fun x ↦ exp (l * Y x)) μ),
        ENNReal.ofReal (l * t - log (∫ x, exp (l * Y x) ∂μ)) =
      ⨅ (ν : Measure Ω) (_ : IsProbabilityMeasure ν) (_ : Integrable Y ν)
        (_ : t ≤ ∫ x, Y x ∂ν), klDiv ν μ := by
  refine le_antisymm (iSup₂_le fun l hl ↦ le_iInf₂ fun ν hν ↦ le_iInf₂ fun hi htν ↦ ?_)
    (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
  · rcases eq_or_ne (klDiv ν μ) ∞ with htop | hf
    · exact htop ▸ le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have h := (integrable_exp_and_log_integral_exp_le_iff (hY.aemeasurable.const_mul l)).1
      ⟨hl, le_rfl⟩
    have h1 := h ν hν hf (hi.const_mul l)
    have h2 := h μ inferInstance (by simp) (hY.const_mul l)
    rw [integral_const_mul] at h1 h2
    rw [klDiv_self, ENNReal.toReal_zero, zero_add] at h2
    rcases le_total 0 l with hl0 | hl0
    · linarith [mul_le_mul_of_nonneg_left htν hl0]
    · linarith [mul_le_mul_of_nonpos_left ht hl0, ENNReal.toReal_nonneg (a := klDiv ν μ)]
  have hinf (ν : Measure Ω) (hν : IsProbabilityMeasure ν) (hi : Integrable Y ν)
      (htν : t ≤ ∫ x, Y x ∂ν) : a < klDiv ν μ :=
    ha.trans_le (iInf₂_le_of_le ν hν (iInf₂_le hi htν))
  have hat : a ≠ ∞ := ha.ne_top
  have ht0 : ∫ x, Y x ∂μ < t := lt_of_not_ge fun h ↦
    not_lt_zero ((hinf μ inferInstance hY h).trans_eq (klDiv_self μ))
  have hc0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
  obtain ⟨l, hl, hle⟩ : ∃ l : ℝ, Integrable (fun x ↦ exp (l * Y x)) μ ∧
      log (∫ x, exp (l * Y x) ∂μ) ≤ l * t - a.toReal := by
    by_cases h : ∃ ν : Measure Ω, IsProbabilityMeasure ν ∧ klDiv ν μ ≠ ∞ ∧ Integrable Y ν ∧
        t < ∫ x, Y x ∂ν
    · obtain ⟨l, hl⟩ := exists_forall_mul_integral_le hY ht0 (fun ν hν hf hi heq ↦
        ENNReal.toReal_mono hf (hinf ν hν hi heq.ge).le) h
      refine ⟨l, (integrable_exp_and_log_integral_exp_le_iff (hY.aemeasurable.const_mul l)).2
        fun ν hν hf hi ↦ ?_⟩
      rcases eq_or_ne l 0 with rfl | hl0
      · have h0 := hl μ inferInstance (by simp) hY
        simp only [zero_mul, klDiv_self, ENNReal.toReal_zero, zero_add, integral_zero] at h0 ⊢
        linarith [ENNReal.toReal_nonneg (a := klDiv ν μ)]
      rw [integral_const_mul]
      exact hl ν hν hf ((integrable_const_mul_iff (isUnit_iff_ne_zero.2 hl0) Y).1 hi)
    · push Not at h
      exact exists_log_integral_exp_le_of_forall_integral_le hY.aemeasurable hc0 h
        fun ν hν hi heq ↦ by rw [ENNReal.ofReal_toReal hat]; exact hinf ν hν hi heq.ge
  rw [← ENNReal.ofReal_toReal hat]
  have h1 : a.toReal ≤ l * t - log (∫ x, exp (l * Y x) ∂μ) := by linarith
  exact (ENNReal.ofReal_le_ofReal h1).trans (le_iSup₂ (f := fun (l : ℝ)
    (_ : Integrable (fun x ↦ exp (l * Y x)) μ) ↦
      ENNReal.ofReal (l * t - log (∫ x, exp (l * Y x) ∂μ))) l hl)

end InformationTheory
