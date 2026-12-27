/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.MeasureTheory.Integral.Entropy.Basic
import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
import TauCeti.MeasureTheory.Integral.Entropy.Duality
import TauCeti.Probability.Concentration.EntropyMethod.Herbst

/-!
# Entropy of an exponential

Let `K` be the cumulant generating function of `X`. The entropy of `exp (t X)`, divided by its mean,
is `t K' t - K t`. Herbst's argument (`TauCeti.cgf_le_of_entropy_le`) integrates a bound on this
expression to a bound on `K`. This file contains bounds in the other direction, and a version of
Herbst's argument for a random variance proxy.

## Main results

* `ProbabilityTheory.entropy_exp_le_mgf_mul_cgf`: the entropy of `exp X` in terms of `K p` and `K 1`
  for `p > 1`, by convexity of `K`.
* `ProbabilityTheory.HasSubgaussianMGF.entropy_exp_mul_le`: the converse of Herbst's argument for
  sub-Gaussian variables.
* `ProbabilityTheory.hasSubgaussianMGF_sub_iff_sq_integral_sub_mul_exp_le`: a dual logarithmic
  Sobolev inequality characterizes sub-Gaussian variables, with the same variance proxy.
* `ProbabilityTheory.entropy_exp_le_of_hasSubgaussianMGF_tilted`,
  `ProbabilityTheory.entropy_exp_le_of_mem_Icc`: if `X ∈ [a, b]`, then
  `Ent (exp X) ≤ (b - a)² / 8 E exp X`. This is Hoeffding's lemma for the tilted measure at `-1`.
* `ProbabilityTheory.cgf_le_of_entropy_le_integral_mul`,
  `ProbabilityTheory.integral_exp_sub_integral_le_of_entropy_le`: exponential Poincaré inequalities.
  A modified logarithmic Sobolev inequality with a square gradient `Γ` gives
  `E exp (X - E X) ≤ E exp Γ`.

## References

* R. van Handel, *Probability in High Dimension*, Problems 3.12, 3.13, 3.16
  and 4.1.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 6.16. The proof of the exponential Poincaré inequality is the one of
  `TauCeti.log_mgf_le_of_efronStein_of_le`, without the product structure.
-/

open MeasureTheory Real Set
open scoped NNReal

public section

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X V : Ω → ℝ} {t : ℝ}

/-- **Entropy and exponential moments.** For `p > 1`, the entropy of `exp X`, divided by its mean,
is at most `(K p - p K 1) / (p - 1)`, where `K` is the cumulant generating function of `X`. This is
the tangent inequality for the convex function `K` at the point `1`. -/
theorem entropy_exp_le_mgf_mul_cgf [IsFiniteMeasure μ] {p : ℝ} (hp : 1 < p)
    (hX : Integrable (fun ω ↦ exp (p * X ω)) μ) :
    μ.entropy (fun ω ↦ exp (X ω)) ≤
      mgf X μ 1 * ((cgf X μ p - p * cgf X μ 1) / (p - 1)) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have h0 : (0 : ℝ) ∈ integrableExpSet X μ := by simp [integrableExpSet]
  have h1 : (1 : ℝ) ∈ interior (integrableExpSet X μ) :=
    interior_mono (convex_integrableExpSet.ordConnected.out h0 hX |>.trans' Ioo_subset_Icc_self)
      (by rw [interior_Ioo]; exact ⟨one_pos, hp⟩)
  have hd : DifferentiableAt ℝ (cgf X μ) 1 := (analyticAt_cgf h1).differentiableAt
  have hs := TauCeti.convexOn_cgf.deriv_le_slope (interior_subset h1) hX hp hd
  have hm : 0 < mgf X μ 1 := mgf_pos' hμ.out (interior_subset h1)
  have he := TauCeti.entropy_exp_mul_div_mgf_eq h1
  simp only [one_mul] at he
  rw [div_eq_iff hm.ne'] at he
  rw [he, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hm.le
  rw [slope_def_field] at hs
  have hp' : p - 1 ≠ 0 := (sub_pos.2 hp).ne'
  refine (sub_le_sub_right hs _).trans_eq ?_
  field_simp
  ring

/-- **Converse of Herbst's argument.** If `X` is sub-Gaussian about its mean with variance proxy
`c`, then `Ent (exp (t X)) ≤ 2 c t² E exp (t X)`. Herbst's argument gives the variance proxy `4 c`
back from this bound. -/
theorem HasSubgaussianMGF.entropy_exp_mul_le [IsProbabilityMeasure μ] {c : ℝ≥0}
    (h : HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂μ) c μ) (t : ℝ) :
    μ.entropy (fun ω ↦ exp (t * X ω)) ≤ 2 * c * t ^ 2 * ∫ ω, exp (t * X ω) ∂μ := by
  have hi (s : ℝ) : Integrable (fun ω ↦ exp (s * X ω)) μ := by
    refine ((h.integrable_exp_mul s).const_mul (exp (s * ∫ ω, X ω ∂μ))).congr
      (ae_of_all _ fun ω ↦ ?_)
    simp only [← exp_add]
    ring_nf
  have key := entropy_exp_le_mgf_mul_cgf (X := fun ω ↦ t * X ω) one_lt_two
    (by simpa only [← mul_assoc] using hi (2 * t))
  have hc (s : ℝ) : cgf (fun ω ↦ t * X ω) μ s = cgf X μ (s * t) := by
    simp only [cgf, mgf, mul_assoc]
  have hm : mgf (fun ω ↦ t * X ω) μ 1 = ∫ ω, exp (t * X ω) ∂μ := by simp only [mgf, one_mul]
  rw [hc, hc, hm, one_mul] at key
  refine key.trans ((mul_le_mul_of_nonneg_left ?_
    (integral_nonneg fun ω ↦ (exp_pos _).le)).trans_eq (mul_comm _ _))
  have h1 := (cgf_sandwich_of_hasSubgaussianMGF h (2 * t)).2
  have h2 := (cgf_sandwich_of_hasSubgaussianMGF h t).1
  norm_num
  linarith

/-- **The dual logarithmic Sobolev inequality of a sub-Gaussian variable.** If `X - m` is
sub-Gaussian with the variance proxy `c`, then
`(E (X - m) exp (t X))² ≤ 2 c Ent (exp (t X)) E exp (t X)`. This is the Gibbs variational principle
for the law with density proportional to `exp (t X)`, optimized over the test functions
`s (X - m)`. -/
theorem HasSubgaussianMGF.sq_integral_sub_mul_exp_le [IsProbabilityMeasure μ] {c : ℝ≥0} {m : ℝ}
    (h : HasSubgaussianMGF (fun ω ↦ X ω - m) c μ) (t : ℝ) :
    (∫ ω, (X ω - m) * exp (t * X ω) ∂μ) ^ 2 ≤
      2 * c * μ.entropy (fun ω ↦ exp (t * X ω)) * mgf X μ t := by
  have hexp (s : ℝ) (ω : Ω) : exp (s * X ω) = exp (s * m) * exp (s * (X ω - m)) := by
    rw [← exp_add]
    ring_nf
  have hi : Integrable (fun ω ↦ exp (t * X ω)) μ := by
    simpa only [hexp t] using (h.integrable_exp_mul t).const_mul (exp (t * m))
  have hXi : Integrable (fun ω ↦ (X ω - m) * exp (t * X ω)) μ := by
    have := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (X := fun ω ↦ X ω - m)
      (μ := μ) (v := t) (by simp [h.integrableExpSet_eq_univ]) 1
    refine (this.const_mul (exp (t * m))).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [hexp t, pow_one]
    ring
  have key (s : ℝ) : 0 ≤ c / 2 * mgf X μ t * (s * s) +
      -(∫ ω, (X ω - m) * exp (t * X ω) ∂μ) * s + μ.entropy fun ω ↦ exp (t * X ω) := by
    have h1 := μ.integral_mul_le_entropy_add_mul_log_integral_exp
      (g := fun ω ↦ exp (t * X ω)) (W := fun ω ↦ s * (X ω - m))
      (ae_of_all _ fun ω ↦ (exp_pos _).le) hi
      (((hXi.const_mul t).add (hi.const_mul (t * m))).congr
        (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply, log_exp]; ring))
      (h.integrable_exp_mul s) ((hXi.const_mul s).congr (ae_of_all _ fun ω ↦ by ring))
    have h2 : log (∫ ω, exp (s * (X ω - m)) ∂μ) ≤ c * s ^ 2 / 2 := h.cgf_le s
    have h3 := mul_le_mul_of_nonneg_left h2 (mgf_nonneg (X := X) (μ := μ) (t := t))
    simp only [mul_assoc s, integral_const_mul] at h1
    rw [mgf] at h3 ⊢
    linarith
  have := discrim_le_zero key
  rw [discrim, neg_sq] at this
  linarith

/-- **From the dual logarithmic Sobolev inequality to the exponential moment**, for a single `t`. If
`(E (X - m) exp (t X))² ≤ 2 c Ent (exp (t X)) E exp (t X)`, then
`E exp (t (X - m)) ≤ exp (c t² / 2)`. With `K` the cumulant generating function of `X - m`, the
assumption says `K'(t)² ≤ 2 c (t K'(t) - K(t))`. So `K(t) ≤ t u - u² / (2 c) ≤ c t² / 2` for
`u = K'(t)`. -/
theorem mgf_sub_le_of_sq_integral_sub_mul_exp_le [IsProbabilityMeasure μ] {c : ℝ≥0} {m : ℝ}
    (ht : t ∈ interior (integrableExpSet X μ))
    (h : (∫ ω, (X ω - m) * exp (t * X ω) ∂μ) ^ 2 ≤
      2 * c * μ.entropy (fun ω ↦ exp (t * X ω)) * mgf X μ t) :
    mgf (fun ω ↦ X ω - m) μ t ≤ exp (c * t ^ 2 / 2) := by
  have hi : Integrable (fun ω ↦ exp (t * X ω)) μ := interior_subset ht
  have hXi : Integrable (fun ω ↦ X ω * exp (t * X ω)) μ := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht 1
  have hM : 0 < mgf X μ t := mgf_pos hi
  have hE : 0 ≤ μ.entropy fun ω ↦ exp (t * X ω) :=
    Measure.entropy_nonneg μ (ae_of_all _ fun ω ↦ (exp_pos _).le) hi
      ((hXi.const_mul t).congr (ae_of_all _ fun ω ↦ by simp only [log_exp]; ring))
  obtain ⟨u, hu⟩ : ∃ u, ∫ ω, (X ω - m) * exp (t * X ω) ∂μ = mgf X μ t * u :=
    ⟨_, (mul_div_cancel₀ _ hM.ne').symm⟩
  have hA : ∫ ω, X ω * exp (t * X ω) ∂μ = mgf X μ t * (u + m) := by
    simp only [sub_mul] at hu
    rw [integral_sub hXi (hi.const_mul m), integral_const_mul, ← mgf] at hu
    linarith
  obtain ⟨k, hk⟩ : ∃ k, k = t * u - (log (mgf X μ t) - t * m) := ⟨_, rfl⟩
  have hEk : μ.entropy (fun ω ↦ exp (t * X ω)) = mgf X μ t * k := by
    rw [TauCeti.entropy_exp_mul_eq, hA, hk]
    ring
  rw [hu, hEk] at h
  rw [hEk] at hE
  have hk0 : 0 ≤ k := nonneg_of_mul_nonneg_right hE hM
  have hle : u ^ 2 ≤ 2 * c * k := by
    refine le_of_mul_le_mul_left (a := mgf X μ t ^ 2) ?_ (by positivity)
    linarith
  have hs : mgf (fun ω ↦ X ω - m) μ t = mgf X μ t * exp (t * -m) := by
    simp only [sub_eq_add_neg, mgf_add_const]
  rw [hs, ← exp_log hM, ← exp_add, exp_le_exp]
  suffices t * u - k ≤ c * t ^ 2 / 2 by linarith
  rcases c.coe_nonneg.eq_or_lt with hc | hc
  · have : u = 0 := by nlinarith
    rw [this, ← hc]
    linarith
  · have : 0 ≤ c * (c * t ^ 2 / 2 - (t * u - k)) := by nlinarith [sq_nonneg (c * t - u)]
    linarith [nonneg_of_mul_nonneg_right this hc]

/-- **Sub-Gaussian variables are characterized by the dual logarithmic Sobolev inequality.** If
all exponential moments of `X` are finite, then `X - m` is sub-Gaussian with the variance proxy
`c` if and only if `(E (X - m) exp (t X))² ≤ 2 c Ent (exp (t X)) E exp (t X)` for all `t`. For
`m = E X` the left-hand side is the square of the covariance of `X` and `exp (t X)`. -/
theorem hasSubgaussianMGF_sub_iff_sq_integral_sub_mul_exp_le [IsProbabilityMeasure μ] {c : ℝ≥0}
    {m : ℝ} (hX : ∀ t, Integrable (fun ω ↦ exp (t * X ω)) μ) :
    HasSubgaussianMGF (fun ω ↦ X ω - m) c μ ↔
      ∀ t, (∫ ω, (X ω - m) * exp (t * X ω) ∂μ) ^ 2 ≤
        2 * c * μ.entropy (fun ω ↦ exp (t * X ω)) * mgf X μ t := by
  refine ⟨fun h ↦ h.sq_integral_sub_mul_exp_le, fun h ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · refine ((hX t).const_mul (exp (-(t * m)))).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [← exp_add]
    ring_nf
  · refine mgf_sub_le_of_sq_integral_sub_mul_exp_le ?_ (h t)
    rw [show integrableExpSet X μ = univ from eq_univ_of_forall hX, interior_univ]
    trivial

/-- **Entropy from the tilted measure.** If `X` is sub-Gaussian about its mean under the measure
with density proportional to `exp X`, with variance proxy `c`, then
`Ent (exp X) ≤ (c / 2) E exp X`. -/
theorem entropy_exp_le_of_hasSubgaussianMGF_tilted [IsProbabilityMeasure μ] {c : ℝ≥0}
    (hX : Integrable (fun ω ↦ exp (X ω)) μ)
    (h : HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂μ.tilted X) c (μ.tilted X)) :
    μ.entropy (fun ω ↦ exp (X ω)) ≤ c / 2 * ∫ ω, exp (X ω) ∂μ := by
  set M := ∫ ω, exp (X ω) ∂μ with hM
  have hM0 : 0 < M := integral_exp_pos hX
  set m := ∫ ω, X ω ∂μ.tilted X with hm
  have hmM : ∫ ω, exp (X ω) * X ω ∂μ = M * m := by
    rw [hm, integral_tilted, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [smul_eq_mul, ← hM]
    field_simp
  have h1 : mgf (fun ω ↦ X ω - m) (μ.tilted X) (-1) = exp m / M := by
    rw [mgf, integral_tilted]
    have (ω : Ω) : (exp (X ω) / ∫ x, exp (X x) ∂μ) • exp (-1 * (X ω - m)) = exp m / M := by
      rw [smul_eq_mul, ← hM, div_mul_eq_mul_div, ← exp_add]
      ring_nf
    simp only [this, integral_const, probReal_univ, one_smul]
  have h2 := h.mgf_le (-1)
  rw [h1, div_le_iff₀ hM0, ← exp_log hM0] at h2
  rw [← exp_add, exp_le_exp] at h2
  rw [Measure.entropy_def, ← hM]
  simp only [log_exp, hmM]
  nlinarith

/-- **Entropy of the exponential of a bounded variable:** if `X` takes values in `[a, b]`, then
`Ent (exp X) ≤ (b - a)² / 8 E exp X`. -/
theorem entropy_exp_le_of_mem_Icc [IsProbabilityMeasure μ] {a b : ℝ} (hXm : AEMeasurable X μ)
    (h : ∀ᵐ ω ∂μ, X ω ∈ Icc a b) :
    μ.entropy (fun ω ↦ exp (X ω)) ≤ (b - a) ^ 2 / 8 * ∫ ω, exp (X ω) ∂μ := by
  have hi : Integrable (fun ω ↦ exp (X ω)) μ :=
    Integrable.of_bound hXm.exp.aestronglyMeasurable (exp b) (h.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_exp.2 hω.2)
  have := isProbabilityMeasure_tilted hi
  have hac := tilted_absolutelyContinuous μ X
  have h1 := hasSubgaussianMGF_of_mem_Icc (hXm.mono_ac hac) (hac.ae_le h)
  refine (entropy_exp_le_of_hasSubgaussianMGF_tilted hi h1).trans_eq ?_
  push_cast
  rw [Real.norm_eq_abs, div_pow, sq_abs]
  ring_nf

/-- **Exponential Poincaré inequality.** Let `V ≥ 0` be such that
`Ent (exp (s X)) ≤ s² E[V exp (s X)]` for `0 < s < t`. If `a > t²`, then
`log E exp (t X) ≤ t E X + t² / (a - t²) log E exp (a V)`. -/
theorem cgf_le_of_entropy_le_integral_mul [IsProbabilityMeasure μ] (hX : Integrable X μ)
    (ht : 0 < t) (hXt : Integrable (fun ω ↦ exp (t * X ω)) μ) {a : ℝ} (ha : t ^ 2 < a)
    (hV : 0 ≤ᵐ[μ] V) (hVa : Integrable (fun ω ↦ exp (a * V ω)) μ)
    (h : ∀ s ∈ Ioo 0 t, μ.entropy (fun ω ↦ exp (s * X ω)) ≤ s ^ 2 * ∫ ω, V ω * exp (s * X ω) ∂μ) :
    cgf X μ t ≤ t * ∫ ω, X ω ∂μ + t ^ 2 / (a - t ^ 2) * cgf V μ a := by
  have ha0 : 0 < a := (sq_nonneg t).trans_lt ha
  have hL : 0 ≤ cgf V μ a := by
    refine log_nonneg ?_
    calc (1 : ℝ) = ∫ _, 1 ∂μ := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _) hVa
        (hV.mono fun ω hω ↦ one_le_exp (mul_nonneg ha0.le hω))
  refine (TauCeti.cgf_le_of_entropy_le (v := 2 * (cgf V μ a / (a - t ^ 2))) hX ht hXt
    fun s hs ↦ ?_).trans_eq (by ring)
  have hsi : s ∈ interior (integrableExpSet X μ) :=
    interior_mono (s := Ioo 0 t)
      (fun r hr ↦ integrable_exp_mul_of_nonneg_of_le hXt hr.1.le hr.2.le) (by rwa [interior_Ioo])
  have hes : Integrable (fun ω ↦ exp (s * X ω)) μ := interior_subset hsi
  have hXe : Integrable (fun ω ↦ X ω * exp (s * X ω)) μ := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet hsi 1
  have hVm : AEMeasurable V μ := aemeasurable_of_aemeasurable_exp_mul ha0.ne' hVa.aemeasurable
  -- Young's inequality `u r ≤ r log r - r + exp u` makes `V exp (s X)` integrable.
  have hVe : Integrable (fun ω ↦ a * V ω * exp (s * X ω)) μ := by
    refine ((hXe.const_mul s).add hVa).mono'
      ((hVm.const_mul a).mul hes.aemeasurable).aestronglyMeasurable (hV.mono fun ω hω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ha0.le hω) (exp_pos _).le), Pi.add_apply]
    have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (a * V ω - s * X ω))
      (exp_pos (s * X ω)).le
    rw [← exp_add, sub_add_cancel] at h1
    linarith [exp_pos (s * X ω)]
  have hdual := μ.integral_mul_le_entropy_add_mul_log_integral_exp
    (ae_of_all _ fun ω ↦ (exp_pos (s * X ω)).le) hes
    ((hXe.const_mul s).congr (ae_of_all _ fun ω ↦ by simp only [log_exp]; ring)) hVa hVe
  simp only [mul_assoc a, integral_const_mul] at hdual
  have hn : 0 ≤ ∫ ω, V ω * exp (s * X ω) ∂μ :=
    integral_nonneg_of_ae (hV.mono fun ω hω ↦ mul_nonneg hω (exp_pos _).le)
  have hkey : ∫ ω, V ω * exp (s * X ω) ∂μ ≤ mgf X μ s * cgf V μ a / (a - t ^ 2) := by
    rw [le_div_iff₀ (sub_pos.2 ha), mgf, cgf, mgf]
    linarith [h s hs, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1.le hs.2.le 2) hn]
  exact (h s hs).trans ((mul_le_mul_of_nonneg_left hkey (sq_nonneg s)).trans_eq (by ring))

/-- **Exponential Poincaré inequality, van Handel's form.** If `Γ ≥ 0` satisfies
`Ent (exp (s X)) ≤ s² / 2 E[Γ exp (s X)]` for `0 < s < 1`, then
`E exp (X - E X) ≤ E exp Γ`. -/
theorem integral_exp_sub_integral_le_of_entropy_le [IsProbabilityMeasure μ] (hX : Integrable X μ)
    (hXe : Integrable (fun ω ↦ exp (X ω)) μ) {Γ : Ω → ℝ} (hΓ : 0 ≤ᵐ[μ] Γ)
    (hΓe : Integrable (fun ω ↦ exp (Γ ω)) μ)
    (h : ∀ s ∈ Ioo (0 : ℝ) 1,
      μ.entropy (fun ω ↦ exp (s * X ω)) ≤ s ^ 2 / 2 * ∫ ω, Γ ω * exp (s * X ω) ∂μ) :
    ∫ ω, exp (X ω - ∫ ω', X ω' ∂μ) ∂μ ≤ ∫ ω, exp (Γ ω) ∂μ := by
  have h2 (ω : Ω) : 2 * (Γ ω / 2) = Γ ω := mul_div_cancel₀ _ two_ne_zero
  have key := cgf_le_of_entropy_le_integral_mul (V := fun ω ↦ Γ ω / 2) (a := 2) hX one_pos
    (by simpa only [one_mul] using hXe) (by norm_num)
    (hΓ.mono fun ω hω ↦ div_nonneg hω zero_le_two) (by simpa only [h2] using hΓe)
    fun s hs ↦ (h s hs).trans_eq (by simp only [div_mul_eq_mul_div, integral_div]; ring)
  simp only [cgf, mgf, one_mul, h2] at key
  norm_num at key
  rw [← exp_le_exp, exp_add, exp_log (integral_exp_pos hXe), exp_log (integral_exp_pos hΓe)] at key
  simp only [exp_sub, integral_div]
  rwa [div_le_iff₀' (exp_pos _)]

end ProbabilityTheory
