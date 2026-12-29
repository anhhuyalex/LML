/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSqBound
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaDisorderEstimates

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityLastSpinMoments
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ExpMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityGibbs
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfined
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityOverlapConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.LastSpinTail
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The Shcherbina--Tirozzi model: overlap stability along the cavity path (Lemma 3.2.11)

This file proves **Lemma 3.2.11** (at rate `K / √(N + 1)`, Eq. (3.112)): for `q_t = ν_t(R_{1,2})`
and `ρ_t = ν_t(R_{1,1})` along the cavity path `H_{N,M,t}` on `ℝ^(N+1)` (`M ≤ 10 (N + 1)`),
`|q_t - q| ≤ K / √(N + 1)` and `|ρ_t - ρ| ≤ K / √(N + 1)` uniformly in `t ∈ [0, 1]`, for every `N`.

## Main declarations

* `SpinGlasses.exists_abs_shcherbinaTirozziCavity_selfOverlap_sub_le`: `|ρ_t - ρ| ≤ K / √(N + 1)`.
* `SpinGlasses.exists_abs_shcherbinaTirozziCavity_overlap_sub_le`: `|q_t - q| ≤ K / √(N + 1)`.
* `SpinGlasses.exists_integral_shcherbinaTirozziCavity_overlap_sub_one_pow_le`: even moments
  about the mean at time one, for any pair of replica labels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal Topology RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

section CavityDerivativeBound

/-- The last spin has a finite fourth moment under the cavity Gibbs measure, and its mean `ν_t(ε⁴)`
is bounded along the cavity path. This follows from Lemma 3.2.6 (`ν_t(exp(ε² / K)) ≤ K`) and
`ε⁴ ≤ 2 K² exp(ε² / K)`. -/
private theorem exists_integral_shcherbinaTirozziCavity_last_pow_four_le (κ₀ h₀ D R : ℝ)
    (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u → (∀ x, |deriv u x| ≤ D) →
      (∀ d, Integrable (fun σ : ℝ^(N + 1) => σ (Fin.last N) ^ 4)
        cavGibbs[N, M, κ, h, r, rBar, t, u, d]) ∧
      Integrable (fun d => ∫ σ : ℝ^(N + 1), σ (Fin.last N) ^ 4
        ∂cavGibbs[N, M, κ, h, r, rBar, t, u, d]) cavLaw[N, M, r] ∧
      ∫ d, ∫ σ : ℝ^(N + 1), σ (Fin.last N) ^ 4 ∂cavGibbs[N, M, κ, h, r, rBar, t, u, d]
        ∂cavLaw[N, M, r] ≤ K := by
  obtain ⟨L, hL, hLκ, hexp⟩ :=
    exists_integral_exp_sq_shcherbinaTirozziCavity_last_le κ₀ h₀ D R hκ₀
  refine ⟨2 * L ^ 2 * L, by positivity, fun N M κ h t rBar r u hκ hh ht0 ht1 hrr hrR hM huc hu0 hu1
    hD1 => ?_⟩
  obtain ⟨hi, hle⟩ := hexp N M κ h t rBar r (fun _ => u) hκ hh ht0 ht1 hrr hrR (by omega)
    (fun _ => huc) (fun _ => hu0) (fun _ => hu1) (fun _ => hD1)
  have hE : Measurable fun p : CavDis[N, M] × ℝ^(N + 1) =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 (fun _ => u) p.1.2.1 p.1.2.2 p.2 :=
    (measurable_shcherbinaTirozziCavityHamiltonian κ h r rBar t fun _ =>
      hu1.continuous.measurable).neg
  have hεm : Measurable fun σ : ℝ^(N + 1) => σ (Fin.last N) := by fun_prop
  have hexp_d (d : CavDis[N, M]) : Integrable (fun σ : ℝ^(N + 1) =>
      Real.exp (σ (Fin.last N) ^ 2 / L)) cavGibbs[N, M, κ, h, r, rBar, t, u, d] := by
    refine (integrable_exp_mul_sq_norm_tilted_of_confining (hκ₀.trans_le hκ)
      (inv_lt_of_div_le_of_one_lt hκ₀ hκ (by norm_num) hLκ)
      (hE.comp measurable_prodMk_left).aestronglyMeasurable (A := 0) fun σ => by
        rw [zero_add]
        exact neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht0 ht1 (fun _ => hu0) d.2.1
          d.2.2 σ).mono' ((hεm.pow_const 2).div_const L).exp.aestronglyMeasurable
          (ae_of_all _ fun σ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp, div_eq_inv_mul, ← sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
      (PiLp.norm_apply_le σ (Fin.last N)) 2) (inv_nonneg.2 hL.le)
  have hpt (d : CavDis[N, M]) := integral_pow_two_mul_le_of_integrable_exp_sq
    hεm.aestronglyMeasurable hL (hexp_d d) 2
  simp only [Nat.reduceMul, Nat.factorial_two, Nat.cast_ofNat] at hpt
  have hm := (measurable_integral_tilted (μ := volume) (e := fun (d : CavDis[N, M]) σ =>
    -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 σ) hE
      (hεm.pow_const 4)).aestronglyMeasurable (μ := cavLaw[N, M, r])
  have hi4 := (hi.const_mul (2 * L ^ 2)).mono' hm (ae_of_all _ fun d => by
    rw [Real.norm_of_nonneg (integral_nonneg fun σ => by positivity)]
    exact (hpt d).2)
  refine ⟨fun d => (hpt d).1, hi4, (integral_mono hi4 (hi.const_mul _) fun d => (hpt d).2).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- A bound of the right-hand side of Proposition 3.2.1 from bounds of its four kinds of terms: the
sum over the constraints has at most `10 (N + 1)` terms. -/
private theorem abs_cavity_derivative_le {N M : ℕ} {r rBar R R_diff p q A B P Q : ℝ}
    {a b : Fin M → ℝ} (hM : M ≤ 10 * (N + 1)) (hr0 : 0 ≤ r) (hrr : rBar ≤ r) (hrR : r ≤ R)
    (hdiff : r - rBar ≤ R_diff) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ k, |a k| ≤ A)
    (hb : ∀ k, |b k| ≤ B) (hp : |p| ≤ P) (hq : |q| ≤ Q) :
    |((N : ℝ) + 1)⁻¹ * (∑ k, (a k / 2 + b k)) - (r * p + rBar * q / 2)| ≤
      10 * (A / 2 + B) + (R * P + (R + R_diff) * Q / 2) := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hrBar : |rBar| ≤ R + R_diff :=
    abs_le.2 ⟨by linarith only [hr0, hrr, hrR, hdiff], by linarith only [hrr, hrR, hdiff]⟩
  have h1 := Finset.abs_sum_le_card_mul_of_abs_le (f := fun k => a k / 2 + b k) (C := A / 2 + B)
    fun k => (abs_add_le _ _).trans (by
      rw [abs_div, abs_two]
      linarith only [ha k, hb k])
  have h2 : ((N : ℝ) + 1)⁻¹ * |∑ k, (a k / 2 + b k)| ≤ 10 * (A / 2 + B) := by
    rw [inv_mul_le_iff₀ hN, ← mul_assoc, mul_comm _ (10 : ℝ)]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [Fintype.card_fin]
    exact_mod_cast hM
  refine (abs_sub _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · rwa [abs_mul, abs_of_pos (inv_pos.2 hN)]
  · exact abs_mul_le_mul_of_abs_le ((abs_of_nonneg hr0).trans_le hrR) hp
  · rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right (abs_mul_le_mul_of_abs_le hrBar hq) zero_le_two

/-- Subtracting a constant from an observable does not change the derivative of its cavity
average at an interior time. -/
private lemma hasDerivAt_shcherbinaTirozziCavity_of_sub_const {N M : ℕ}
    {R_rep : Type*} [Fintype R_rep] {κ h t rBar D c d' : ℝ} {r : ℝ≥0} {u : ℝ → ℝ}
    {f : (R_rep → ℝ^(N + 1)) → ℝ} {C : ℝ} {m : ℕ} (hκ0 : 0 < κ) (hrr : rBar ≤ r)
    (ht0 : 0 < t) (ht1 : t < 1) (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u)
    (hD1 : ∀ x, |deriv u x| ≤ D) (hf : Measurable f)
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m)
    (hd : HasDerivAt (fun s => ∫ d, ∫ σ : R_rep → ℝ^(N + 1), (f σ - c)
      ∂(Measure.pi fun _ : R_rep => volume.tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar s d.1 (fun _ => u) d.2.1 d.2.2 x)
      ∂cavLaw[N, M, r]) d' t) :
    HasDerivAt (fun s => ∫ d, ∫ σ : R_rep → ℝ^(N + 1), f σ
      ∂(Measure.pi fun _ : R_rep => volume.tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar s d.1 (fun _ => u) d.2.1 d.2.2 x)
      ∂cavLaw[N, M, r]) d' t := by
  have hum : Measurable u := hu1.continuous.measurable
  refine (hd.add_const c).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
  have hs' : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2.le⟩
  have (d : CavDis[N, M]) : IsProbabilityMeasure cavGibbs[N, M, κ, h, r, rBar, s, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ0 hrr hs.2.le (fun _ => hum) (fun _ => hu0)
      d.2.1 d.2.2
  simp_rw [integral_sub_const_of_isProbabilityMeasure _ _ _
    (integrable_pi_shcherbinaTirozziCavity (h := h) hκ0 hrr hs' hum hu0 hf hfb _)]
  rw [integral_sub_const_of_isProbabilityMeasure _ _ _
    (integrable_integral_pi_shcherbinaTirozziCavity hκ0 r hrr hs' hu0 hu1 hD1 (f := fun _ => f)
      (fun _ => hfb) (hf.comp measurable_snd)),
    sub_add_cancel]

/-- **Derivative bound along `ν_t` from L² smallness of `f - c`:**
if `t ∈ (0, 1)` and `ν_t((f - c)²) ≤ A²`, then `|d/dt ν_t(f)| ≤ K * A` where `K` depends only on
`|R_rep|, κ₀, h₀, D, R, R_diff`. This is the `K / √N` proof of Talagrand's Lemma 3.2.11. -/
private theorem exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_sub_const_sq_le
    {R_rep : Type} [Fintype R_rep] [LinearOrder R_rep]
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      {f : (R_rep → ℝ^(N + 1)) → ℝ} {C : ℝ} {m : ℕ} {c A : ℝ},
      κ₀ ≤ κ → |h| ≤ h₀ → 0 < t → t < 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      Measurable f → (∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) → 0 ≤ A →
      Integrable (fun d => ∫ σ : R_rep → ℝ^(N + 1), (f σ - c) ^ 2
          ∂(Measure.pi fun _ : R_rep => cavGibbs[N, M, κ, h, r, rBar, t, u, d]))
        cavLaw[N, M, r] →
      ∫ d, ∫ σ : R_rep → ℝ^(N + 1), (f σ - c) ^ 2
          ∂(Measure.pi fun _ : R_rep => cavGibbs[N, M, κ, h, r, rBar, t, u, d])
          ∂cavLaw[N, M, r] ≤ A ^ 2 →
      ∃ D_val : ℝ, HasDerivAt (fun s => ∫ d, ∫ σ : R_rep → ℝ^(N + 1), f σ
          ∂(Measure.pi fun _ : R_rep => cavGibbs[N, M, κ, h, r, rBar, s, u, d])
          ∂cavLaw[N, M, r]) D_val t ∧ |D_val| ≤ K * A := by
  obtain ⟨L, hL, hlast⟩ :=
    exists_integral_shcherbinaTirozziCavity_last_pow_four_le κ₀ h₀ D R hκ₀
  set n : ℝ := (Fintype.card R_rep : ℝ)
  refine ⟨(10 * (2 * n * (|D| + |D| ^ 2) / 2 + 3 * (n + 1) ^ 2 * |D| ^ 2) +
    (|R| * (3 * (n + 1) ^ 2 * 1 ^ 2) + (|R| + |R_diff|) * (2 * n * 1) / 2)) * √L + 1, by positivity,
    fun N M κ h t rBar r u f C m c A hκ hh ht0 ht1 hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD1 hD2 hf
      hfb hA hf2_i hf2_le => ?_⟩
  let G (d : CavDis[N, M]) := cavGibbs[N, M, κ, h, r, rBar, t, u, d]
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have (d : CavDis[N, M]) : IsProbabilityMeasure (G d) :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ0 hrr ht1.le
      (fun _ => hu1.continuous.measurable) (fun _ => hu0) d.2.1 d.2.2
  have hfm : Measurable fun σ : R_rep → ℝ^(N + 1) => f σ - c := hf.sub_const c
  have hfc (σ : R_rep → ℝ^(N + 1)) : |f σ - c| ≤ (C + |c|) * ∏ l, (1 + ‖σ l‖) ^ m :=
    norm_sub_const_le_mul_prod_one_add_norm_pow c (hfb σ)
  have hf2 := integrable_pi_shcherbinaTirozziCavity (M := M) (h := h) hκ0 hrr ⟨ht0.le, ht1.le⟩
    hu1.continuous.measurable hu0 (hfm.pow_const 2) fun σ => by
      simpa only [sq] using abs_mul_le_mul_prod_one_add_norm_pow (hfc σ) (hfc σ)
  obtain ⟨hε4, hε4_i, hε4_le⟩ := hlast N M κ h t rBar r u hκ hh ht0.le ht1.le hrr hrR hM huc hu0 hu1
    hD1
  rw [← Real.sq_sqrt hL.le] at hε4_le
  have hD0 := (abs_nonneg _).trans (hD1 0)
  rw [← abs_of_nonneg hD0] at hD1 hD2
  -- the four kinds of terms of Proposition 3.2.1, applied to `f - c`
  have hΔ {B : ℝ} (hB : 0 ≤ B) {g : CavDis[N, M] → ℝ^(N + 1) → ℝ} (hg : ∀ d, Measurable (g d))
      (hgb : ∀ d σ, |g d σ| ≤ B * σ (Fin.last N) ^ 2) :=
    abs_integral_replicaDiff_le_of_le_mul_sq (G := G) hfm hg hB hgb hf2 hε4 hA (Real.sqrt_nonneg _)
      hf2_i hε4_i hf2_le hε4_le
  have hP {B : ℝ} {g : CavDis[N, M] → ℝ^(N + 1) → ℝ} (hg : ∀ d, Measurable (g d))
      (hgb : ∀ d σ, |g d σ| ≤ B * |σ (Fin.last N)|) :=
    abs_integral_replicaPairAverage_le_of_le_mul_abs (G := G) hfm hg hgb hf2 hε4 hA
      (Real.sqrt_nonneg _) hf2_i hε4_i hf2_le hε4_le
  obtain ⟨-, -, -, -, hderiv⟩ :=
    hasDerivAt_integral_integral_pi_shcherbinaTirozziCavity (N := N) (M := M) (R := R_rep) (h := h)
      hκ0 r hrr hu0 hu1 hu2 hD1 hD2 ht0 ht1 hfm hfc (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl)
  refine ⟨_, hasDerivAt_shcherbinaTirozziCavity_of_sub_const (h := h) hκ0 hrr ht0 ht1 hu0
    hu1 hD1 hf hfb hderiv, (abs_cavity_derivative_le hM r.coe_nonneg hrr (hrR.trans (le_abs_self R))
      (hrr_diff.trans (le_abs_self R_diff)) (by positivity) (by positivity)
      (fun k => hΔ (B := |D| + |D| ^ 2) (g := fun d σ =>
        (deriv (deriv u) cfield[N, t, d.2.1, k, σ] + deriv u cfield[N, t, d.2.1, k, σ] ^ 2) *
          σ (Fin.last N) ^ 2) (by positivity) (fun d => by fun_prop) fun d σ => ?_)
      (fun k => hP (B := |D|) (g := fun d σ => deriv u cfield[N, t, d.2.1, k, σ] * σ (Fin.last N))
        (fun d => by fun_prop) fun d σ => (abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_right (hD1 _) (abs_nonneg _)))
      (hP (B := 1) (fun _ => by fun_prop) fun _ σ => (one_mul _).ge)
      (hΔ zero_le_one (fun _ => by fun_prop) fun _ σ => by
        rw [one_mul, abs_of_nonneg (sq_nonneg _)])).trans (by linarith only [hA])⟩
  rw [abs_mul, abs_of_nonneg (sq_nonneg (σ (Fin.last N)))]
  exact mul_le_mul_of_nonneg_right (abs_deriv_deriv_add_sq_deriv_le hD1 hD2 _) (sq_nonneg _)

end CavityDerivativeBound

section Lemma3211

/-- **The rate of a general observable along `ν_t`.** If at every time `s ∈ (0, 1)` the observable
`f` is within `V` of a constant in quenched mean square, then
`|ν_t(f) - ν_1(f)| ≤ K √V` for `t ∈ [0, 1]`. -/
private theorem exists_abs_shcherbinaTirozziCavity_sub_le_of_sub_const_sq_le
    {R_rep : Type} [Fintype R_rep] [LinearOrder R_rep]
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      {f : (R_rep → ℝ^(N + 1)) → ℝ} {C : ℝ} {m : ℕ} {V : ℝ},
      κ₀ ≤ κ → |h| ≤ h₀ → rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      Measurable f → (∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) → 0 ≤ V →
      (∀ s ∈ Ioo (0 : ℝ) 1, ∃ c, Integrable (fun d => ∫ σ, (f σ - c) ^ 2
          ∂(Measure.pi fun _ : R_rep => cavGibbs[N, M, κ, h, r, rBar, s, u, d])) cavLaw[N, M, r] ∧
        ∫ d, ∫ σ, (f σ - c) ^ 2
          ∂(Measure.pi fun _ : R_rep => cavGibbs[N, M, κ, h, r, rBar, s, u, d])
          ∂cavLaw[N, M, r] ≤ V) →
      ∀ t ∈ Icc (0 : ℝ) 1,
        |(∫ d, ∫ σ, f σ ∂(Measure.pi fun _ : R_rep => cavGibbs[N, M, κ, h, r, rBar, t, u, d])
            ∂cavLaw[N, M, r]) -
          ∫ d, ∫ σ, f σ ∂(Measure.pi fun _ : R_rep => cavGibbs[N, M, κ, h, r, rBar, 1, u, d])
            ∂cavLaw[N, M, r]| ≤ K * √V := by
  obtain ⟨K, hK, hderiv⟩ :=
    exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_sub_const_sq_le (R_rep := R_rep)
      κ₀ h₀ D R R_diff hκ₀
  refine ⟨K, hK, fun N M κ h rBar r u f C m V hκ hh hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD1 hD2
    hf hfb hV hconc t ht => ?_⟩
  have hcont := continuousOn_integral_integral_pi_shcherbinaTirozziCavity (N := N) (M := M)
    (h := h) (hκ₀.trans_le hκ) r hrr hu0 hu1 hD1 hf hfb
  have hmv := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hcont (fun s hs => by
      obtain ⟨c, hi, hle⟩ := hconc s hs
      exact hderiv N M κ h s rBar r u hκ hh hs.1 hs.2 hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD1
        hD2 hf hfb (Real.sqrt_nonneg V) hi (hle.trans_eq (Real.sq_sqrt hV).symm))
    (x := 1) (y := t) ⟨zero_le_one, le_rfl⟩ ht
  exact hmv.trans (mul_le_of_le_one_right (by positivity)
    (abs_le.2 ⟨by linarith only [ht.1], by linarith only [ht.2]⟩))

/-- The mean overlap of two replicas, which can coincide, is bounded along the cavity path. -/
private lemma exists_abs_shcherbinaTirozziCavity_overlap_mean_le
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {J : Type*} [Fintype J] (a b : J) (N M : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0)
      (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) → Measurable u → (∀ x, u x ≤ 0) →
      (∀ x, -D * (1 + |x|) ≤ u x) →
      |∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ a, σ b⟫
        ∂(Measure.pi fun _ : J => cavGibbs[N, M, κ, h, r, rBar, t, u, d]) ∂cavLaw[N, M, r]|
          ≤ K := by
  obtain ⟨K, hK, hmom⟩ := exists_integral_integral_sq_norm_pow_shcherbinaTirozziCavity_le
    κ₀ h₀ D R R_diff hκ₀
  obtain ⟨K₉, -, h319⟩ :=
    exists_integral_sq_norm_pow_shcherbinaTirozziCavity_le κ₀ h₀ D R_diff hκ₀
  refine ⟨K, hK, fun {J} _ a b N M κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM hum hu0 hD =>
    ?_⟩
  let G (d : CavDis[N, M]) := cavGibbs[N, M, κ, h, r, rBar, t, u, d]
  obtain ⟨hi, hle⟩ := hmom N M 1 κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM (by omega) hum
    hu0 hD G fun _ => rfl
  simp only [mul_one, pow_one] at hi hle
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul ((N : ℝ) + 1)⁻¹)
    (ae_of_all _ fun d => ?_)).trans (by
      rwa [integral_const_mul, inv_mul_le_iff₀ (by positivity), mul_comm])
  have : IsProbabilityMeasure (G d) :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs (hκ₀.trans_le hκ) hrr ht1 (fun _ => hum)
      (fun _ => hu0) d.2.1 d.2.2
  have h2 : Integrable (fun σ : ℝ^(N + 1) => ‖σ‖ ^ 2) (G d) := by
    simpa only [mul_one] using (h319 N M 1 κ h r rBar t d.1 u d.2.1 d.2.2 hκ hh ht0 ht1 hrr
      hrr_diff hM (by omega) hum hu0 hD rfl).1
  have he (i : J) : Integrable (fun p : J → ℝ^(N + 1) => ‖p i‖ ^ 2)
      (Measure.pi fun _ : J => G d) :=
    (measurePreserving_eval (fun _ : J => G d) i).integrable_comp_of_integrable h2
  have hv (i : J) := integral_pi_eval (G d) i (fun σ : ℝ^(N + 1) => ‖σ‖ ^ 2) h2.aestronglyMeasurable
  refine (norm_integral_le_of_norm_le
    ((((he a).add (he b)).div_const 2).const_mul ((N : ℝ) + 1)⁻¹)
    (ae_of_all _ fun p => ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹),
      Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [Pi.add_apply]
    linarith only [abs_real_inner_le_norm (p a) (p b), two_mul_le_add_sq ‖p a‖ ‖p b‖]
  · simp only [Pi.add_apply]
    have hsum := (integral_add (he a) (he b)).trans (congrArg₂ (· + ·) (hv a) (hv b))
    rw [integral_const_mul, integral_div, hsum, add_self_div_two]

/-- Eq. (3.111) for the overlap of two replicas that can coincide: the even moments about the
mean along the cavity path. -/
private lemma exists_integral_shcherbinaTirozziCavity_pair_overlap_sub_mean_pow_le
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {J : Type*} [Fintype J] (a b : J) (N M k : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0)
      (u : ℝ → ℝ) (c : ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) → 4 * k ≤ N + 1 →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → (∀ x, |deriv u x| ≤ D) →
      (∀ a b, |deriv u a - deriv u b| ≤ D * |a - b|) →
      c = ∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ a, σ b⟫
        ∂(Measure.pi fun _ : J => cavGibbs[N, M, κ, h, r, rBar, t, u, d]) ∂cavLaw[N, M, r] →
      Integrable (fun d => ∫ σ : J → ℝ^(N + 1), (((N : ℝ) + 1)⁻¹ * ⟪σ a, σ b⟫ - c) ^ (2 * k)
        ∂(Measure.pi fun _ : J => cavGibbs[N, M, κ, h, r, rBar, t, u, d])) cavLaw[N, M, r] ∧
      ∫ d, ∫ σ : J → ℝ^(N + 1), (((N : ℝ) + 1)⁻¹ * ⟪σ a, σ b⟫ - c) ^ (2 * k)
        ∂(Measure.pi fun _ : J => cavGibbs[N, M, κ, h, r, rBar, t, u, d]) ∂cavLaw[N, M, r] ≤
          (K * k / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨B₁, hB₁, hconc₁⟩ :=
    exists_integral_shcherbinaTirozziCavity_selfOverlap_sub_pow_le κ₀ h₀ D R R_diff hκ₀
  obtain ⟨B₂, hB₂, hconc₂⟩ :=
    exists_integral_shcherbinaTirozziCavity_overlap_sub_pow_le κ₀ h₀ D R R_diff hκ₀
  refine ⟨max B₁ B₂, hB₁.trans (le_max_left _ _), fun {J} _ a b N M k κ h t rBar r u c hκ hh ht0 ht1
    hrr hrR hrr_diff hM hk huc hu0 hgrow hu1 hD1 hD2 hc => ?_⟩
  let G (d : CavDis[N, M]) := cavGibbs[N, M, κ, h, r, rBar, t, u, d]
  have (d : CavDis[N, M]) : IsProbabilityMeasure (G d) :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs (hκ₀.trans_le hκ) hrr ht1
      (fun _ => hu1.continuous.measurable) (fun _ => hu0) d.2.1 d.2.2
  rcases eq_or_ne a b with rfl | hab
  · have hlaw (φ : ℝ → ℝ) (hφ : Measurable φ) (d : CavDis[N, M]) :
        ∫ σ : J → ℝ^(N + 1), φ (((N : ℝ) + 1)⁻¹ * ⟪σ a, σ a⟫) ∂(Measure.pi fun _ : J => G d) =
          ∫ x, φ (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2) ∂(G d) := by
      simpa only [real_inner_self_eq_norm_sq] using
        integral_pi_eval (G d) a (fun x : ℝ^(N + 1) => φ (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2))
          (hφ.comp (by fun_prop)).aestronglyMeasurable
    obtain rfl := hc.trans (integral_congr_ae (ae_of_all _ (hlaw id measurable_id)))
    obtain ⟨hi, hb⟩ := hconc₁ N M k κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM hk
      huc hu0 hgrow hu1 hD1 hD2 G fun _ => rfl
    rw [funext (hlaw (fun x => (x - _) ^ (2 * k)) (by fun_prop))]
    exact ⟨hi, hb.trans (by gcongr; exact le_max_left _ _)⟩
  · have hlaw (φ : ℝ → ℝ) (hφ : Measurable φ) (d : CavDis[N, M]) :
        ∫ σ : J → ℝ^(N + 1), φ (((N : ℝ) + 1)⁻¹ * ⟪σ a, σ b⟫) ∂(Measure.pi fun _ : J => G d) =
          ∫ p, φ (((N : ℝ) + 1)⁻¹ * ⟪p.1, p.2⟫) ∂((G d).prod (G d)) :=
      integral_pi_pair_eq_prod (fun _ => G d) hab (fun x y => φ (((N : ℝ) + 1)⁻¹ * ⟪x, y⟫))
        (hφ.comp (by fun_prop)).aestronglyMeasurable
    obtain rfl := hc.trans (integral_congr_ae (ae_of_all _ (hlaw id measurable_id)))
    obtain ⟨hi, hb⟩ := hconc₂ N M k κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM hk
      huc hu0 hgrow hu1 hD1 hD2 G fun _ => rfl
    rw [funext (hlaw (fun x => (x - _) ^ (2 * k)) (by fun_prop))]
    exact ⟨hi, hb.trans (by gcongr; exact le_max_right _ _)⟩

/-- For the finitely many small sizes, bounded means differ by `O(1 / √(N + 1))`. -/
private lemma abs_sub_le_div_sqrt_of_small {a b K₂ K : ℝ} {N : ℕ} (hN : ¬4 ≤ N + 1)
    (ha : |a| ≤ K₂) (hb : |b| ≤ K₂) (hK : 4 * K₂ ≤ K) :
    |a - b| ≤ K / Real.sqrt ((N : ℝ) + 1) := by
  have hsq : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h2 : Real.sqrt ((N : ℝ) + 1) ≤ 2 := by
    have : (N : ℝ) ≤ 2 := by exact_mod_cast (show N ≤ 2 by omega)
    exact Real.sqrt_le_iff.2 ⟨zero_le_two, by linarith⟩
  have hK₂ : 0 ≤ K₂ := (abs_nonneg a).trans ha
  refine (show _ ≤ 2 * K₂ from (abs_sub _ _).trans (by linarith)).trans ?_
  rw [le_div_iff₀ hsq]
  nlinarith

/-- Lemma 3.2.11 for the overlap of two of two replicas, which can coincide. -/
private theorem exists_abs_shcherbinaTirozziCavity_fin_two_overlap_sub_le
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (i j : Fin 2) (N M : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      |(∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p i, p j⟫
            ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M, κ, h, r, rBar, t, u, d])
            ∂cavLaw[N, M, r]) -
          ∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p i, p j⟫
            ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M, κ, h, r, rBar, 1, u, d])
            ∂cavLaw[N, M, r]| ≤ K / √((N : ℝ) + 1) := by
  obtain ⟨K_c, hK_c, hconc⟩ :=
    exists_integral_shcherbinaTirozziCavity_pair_overlap_sub_mean_pow_le κ₀ h₀ D R R_diff hκ₀
  obtain ⟨K_d, hK_d, hrate⟩ :=
    exists_abs_shcherbinaTirozziCavity_sub_le_of_sub_const_sq_le (R_rep := Fin 2)
      κ₀ h₀ D R R_diff hκ₀
  obtain ⟨K_s, hK_s, hsmall⟩ :=
    exists_abs_shcherbinaTirozziCavity_overlap_mean_le κ₀ h₀ D R R_diff hκ₀
  have hK : 0 ≤ K_d * √K_c := by positivity
  refine ⟨K_d * √K_c + 1 + 4 * K_s, by positivity, fun i j N M κ h t rBar r u hκ hh ht0 ht1 hrr
    hrR hrr_diff hM huc hu0 hgrow hu1 hu2 hD1 hD2 => ?_⟩
  by_cases hN4 : 4 ≤ N + 1
  swap
  · have hm (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) := hsmall i j N M κ h s rBar r u hκ hh hs0 hs1 hrr
      hrR hrr_diff hM hu1.continuous.measurable hu0 hgrow
    exact abs_sub_le_div_sqrt_of_small hN4 (hm t ht0 ht1) (hm 1 zero_le_one le_rfl)
      (by linarith only [hK])
  have hfb (p : Fin 2 → ℝ^(N + 1)) := abs_scaled_inner_sub_le_prod_one_add_norm
    (X := fun x : ℝ^(N + 1) => x) (fun _ => le_rfl) ((N : ℝ) + 1)⁻¹ 0 i j p
  simp only [sub_zero] at hfb
  refine (hrate N M κ h rBar r u hκ hh hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD1 hD2
    (f := fun p => ((N : ℝ) + 1)⁻¹ * ⟪p i, p j⟫) (V := K_c / ((N : ℝ) + 1)) (by fun_prop)
    hfb (by positivity)
    (fun s hs => ⟨_, by
      simpa only [mul_one, Nat.cast_one, pow_one] using hconc i j N M 1 κ h s rBar r u _ hκ hh
        hs.1.le hs.2.le hrr hrR hrr_diff hM (by omega) huc hu0 hgrow hu1 hD1
        (norm_sub_le_mul_norm_sub_of_norm_deriv_le hu2 hD2) rfl⟩) t ⟨ht0, ht1⟩).trans ?_
  rw [Real.sqrt_div hK_c, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [hK_s]) (Real.sqrt_nonneg _)

/-- Lemma 3.2.11 for the overlap of any two replicas, which can coincide. The constant does not
depend on the family of replicas. -/
private theorem exists_abs_shcherbinaTirozziCavity_pair_overlap_sub_le
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {J : Type*} [Fintype J] (a b : J) (N M : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0)
      (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      |(∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ a, σ b⟫
            ∂(Measure.pi fun _ : J => cavGibbs[N, M, κ, h, r, rBar, t, u, d]) ∂cavLaw[N, M, r]) -
          ∫ d, ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ a, σ b⟫
            ∂(Measure.pi fun _ : J => cavGibbs[N, M, κ, h, r, rBar, 1, u, d]) ∂cavLaw[N, M, r]| ≤
        K / √((N : ℝ) + 1) := by
  classical
  obtain ⟨K, hK, hmain⟩ :=
    exists_abs_shcherbinaTirozziCavity_fin_two_overlap_sub_le κ₀ h₀ D R R_diff hκ₀
  refine ⟨K, hK, fun {J} _ a b N M κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM huc hu0 hgrow
    hu1 hu2 hD1 hD2 => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, a = b ↔ 0 = j := by
    by_cases hab : a = b
    · exact ⟨0, by simp [hab]⟩
    · exact ⟨1, by simp [hab]⟩
  have hlaw (s : ℝ) (hs : s ≤ 1) (d : CavDis[N, M]) :
      ∫ σ : J → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪σ a, σ b⟫
          ∂(Measure.pi fun _ : J => cavGibbs[N, M, κ, h, r, rBar, s, u, d]) =
        ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p j⟫
          ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M, κ, h, r, rBar, s, u, d]) := by
    have : IsProbabilityMeasure cavGibbs[N, M, κ, h, r, rBar, s, u, d] :=
      isProbabilityMeasure_shcherbinaTirozziCavityGibbs (hκ₀.trans_le hκ) hrr hs
        (fun _ => hu1.continuous.measurable) (fun _ => hu0) d.2.1 d.2.2
    have h {I : Type _} [Fintype I] (a b : I) := integral_pi_comp_eval_pair_eq_ite
      cavGibbs[N, M, κ, h, r, rBar, s, u, d] a b (fun x y => ((N : ℝ) + 1)⁻¹ * ⟪x, y⟫)
      (by fun_prop) (by fun_prop)
    rw [h a b]
    simp only [hj]
    exact (integral_pi_comp_eval_pair_eq_ite _ (0 : Fin 2) j (fun x y => ((N : ℝ) + 1)⁻¹ * ⟪x, y⟫)
      (by fun_prop) (by fun_prop)).symm
  simp only [hlaw t ht1, hlaw 1 le_rfl]
  exact hmain 0 j N M κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM huc hu0 hgrow hu1 hu2 hD1 hD2

/-- **Talagrand, Lemma 3.2.11 (at rate `K / √N`, Eq. (3.112)) for `ρ_t`:**
uniformly in `t ∈ [0, 1]` and in `N`,
`|ν_t(R_{1,1}) - ν_1(R_{1,1})| ≤ K / √(N + 1)`, where `K` depends only on
`κ₀, h₀, D, R, R_diff`. -/
theorem exists_abs_shcherbinaTirozziCavity_selfOverlap_sub_le
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      ∀ {G : ℝ → CavDis[N, M] → Measure (ℝ^(N + 1))},
      (∀ s d, G s d = cavGibbs[N, M, κ, h, r, rBar, s, u, d]) →
      |(∫ d, ∫ x : ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G t d) ∂cavLaw[N, M, r]) -
          ∫ d, ∫ x : ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G 1 d) ∂cavLaw[N, M, r]| ≤
        K / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨K, hK, hmain⟩ :=
    exists_abs_shcherbinaTirozziCavity_pair_overlap_sub_le κ₀ h₀ D R R_diff hκ₀
  refine ⟨K, hK, fun N M κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM huc hu0 hgrow hu1 hu2
    hD1 hD2 {G} hG => ?_⟩
  simp only [hG]
  have hlaw (s : ℝ) (hs : s ≤ 1) (d : CavDis[N, M]) :
      ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 0⟫
          ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M, κ, h, r, rBar, s, u, d]) =
        ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂cavGibbs[N, M, κ, h, r, rBar, s, u, d] := by
    have : IsProbabilityMeasure cavGibbs[N, M, κ, h, r, rBar, s, u, d] :=
      isProbabilityMeasure_shcherbinaTirozziCavityGibbs (hκ₀.trans_le hκ) hrr hs
        (fun _ => hu1.continuous.measurable) (fun _ => hu0) d.2.1 d.2.2
    simpa only [real_inner_self_eq_norm_sq] using integral_pi_eval
      cavGibbs[N, M, κ, h, r, rBar, s, u, d] (0 : Fin 2)
      (fun x : ℝ^(N + 1) => ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2) (by fun_prop)
  have h := hmain (0 : Fin 2) 0 N M κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM huc hu0 hgrow
    hu1 hu2 hD1 hD2
  rwa [integral_congr_ae (ae_of_all _ (hlaw t ht1)),
    integral_congr_ae (ae_of_all _ (hlaw 1 le_rfl))] at h

/-- **Talagrand, Lemma 3.2.11 (at rate `K / √N`, Eq. (3.112)) for `q_t`:**
uniformly in `t ∈ [0, 1]` and in `N`,
`|ν_t(R_{1,2}) - ν_1(R_{1,2})| ≤ K / √(N + 1)`, where `K` depends only on
`κ₀, h₀, D, R, R_diff`. -/
theorem exists_abs_shcherbinaTirozziCavity_overlap_sub_le
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      ∀ {G : ℝ → CavDis[N, M] → Measure (ℝ^(N + 1))},
      (∀ s d, G s d = cavGibbs[N, M, κ, h, r, rBar, s, u, d]) →
      |(∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
            ∂(Measure.pi fun _ : Fin 2 => G t d) ∂cavLaw[N, M, r]) -
          ∫ d, ∫ p : Fin 2 → ℝ^(N + 1), ((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫
            ∂(Measure.pi fun _ : Fin 2 => G 1 d) ∂cavLaw[N, M, r]| ≤
        K / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨K, hK, hmain⟩ :=
    exists_abs_shcherbinaTirozziCavity_pair_overlap_sub_le κ₀ h₀ D R R_diff hκ₀
  refine ⟨K, hK, fun N M κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM huc hu0 hgrow hu1 hu2
    hD1 hD2 {G} hG => ?_⟩
  simp only [hG]
  exact hmain (0 : Fin 2) 1 N M κ h t rBar r u hκ hh ht0 ht1 hrr hrR hrr_diff hM huc hu0 hgrow hu1
    hu2 hD1 hD2

end Lemma3211

/-- Recenter the even cavity overlap moments at the mean at time one. The result applies to
any pair of replica labels, including a repeated label. -/
theorem exists_integral_shcherbinaTirozziCavity_overlap_sub_one_pow_le
    (κ₀ h₀ D R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {J : Type*} [Fintype J] (a b : J) (N M k : ℕ)
      (κ h t rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → rBar ≤ r → (r : ℝ) ≤ R →
      (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) → 4 * k ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      ∀ {G : ℝ → CavDis[N, M] → Measure (ℝ^(N + 1))},
      (∀ s d, G s d = cavGibbs[N, M, κ, h, r, rBar, s, u, d]) →
      ∀ {c : ℝ}, ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ⟪σ a, σ b⟫ ∂(Measure.pi fun _ : J => G 1 d)
        ∂cavLaw[N, M, r] = c →
      Integrable (fun d => ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪σ a, σ b⟫ - c) ^ (2 * k)
        ∂(Measure.pi fun _ : J => G t d)) cavLaw[N, M, r] ∧
        ∫ d, ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪σ a, σ b⟫ - c) ^ (2 * k) ∂(Measure.pi fun _ : J => G t d)
          ∂cavLaw[N, M, r] ≤ (K * k / ((N : ℝ) + 1)) ^ k := by
  obtain ⟨B, hB, hconc⟩ :=
    exists_integral_shcherbinaTirozziCavity_pair_overlap_sub_mean_pow_le κ₀ h₀ D R R_diff hκ₀
  obtain ⟨L, hL, hrate⟩ :=
    exists_abs_shcherbinaTirozziCavity_pair_overlap_sub_le κ₀ h₀ D R R_diff hκ₀
  refine ⟨4 * (B + L ^ 2), by positivity, ?_⟩
  intro J _ a b N M k κ h t rBar r u hκ hh ht hrr hrR hdiff hM hNk
    hcv hu0 huD hu1 hu2 hD₁ hD₂ G hG c hc
  simp only [hG] at hc ⊢
  have hum := hu1.continuous.measurable
  have (d : CavDis[N, M]) : IsProbabilityMeasure cavGibbs[N, M, κ, h, r, rBar, t, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs (hκ₀.trans_le hκ) hrr ht.2
      (fun _ => hum) (fun _ => hu0) d.2.1 d.2.2
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  let f (σ : J → ℝ^(N + 1)) := ((N : ℝ) + 1)⁻¹ * ⟪σ a, σ b⟫
  have hf : Measurable f := by fun_prop
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD₁ huD
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ d, ∫ σ, f σ
    ∂(Measure.pi fun _ : J => cavGibbs[N, M, κ, h, r, rBar, t, u, d]) ∂cavLaw[N, M, r] := ⟨_, rfl⟩
  obtain ⟨hi, hle⟩ := hconc a b N M k κ h t rBar r u m hκ hh ht.1 ht.2 hrr hrR hdiff hM hNk hcv hu0
    hgrow hu1 hD₁ (norm_sub_le_mul_norm_sub_of_norm_deriv_le hu2 hD₂) hm
  have hmc : |m - c| ≤ L / √((N : ℝ) + 1) := by
    rw [hm, ← hc]
    exact hrate a b N M κ h t rBar r u hκ hh ht.1 ht.2 hrr hrR hdiff hM hcv hu0 hgrow hu1 hu2 hD₁
      hD₂
  have hshift : (m - c) ^ (2 * k) ≤ (L ^ 2 * k / ((N : ℝ) + 1)) ^ k := by
    rw [← (even_two_mul k).pow_abs, pow_mul]
    refine pow_le_pow_left₀ (sq_nonneg _) ((pow_le_pow_left₀ (abs_nonneg _) hmc 2).trans ?_) _
    rw [div_pow, Real.sq_sqrt (by positivity)]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)) (by positivity)
  have hpow (d : CavDis[N, M]) :
      Integrable (fun σ => (f σ - m) ^ (2 * k))
        (Measure.pi fun _ : J => cavGibbs[N, M, κ, h, r, rBar, t, u, d]) :=
    integrable_pi_shcherbinaTirozziCavity (h := h) (hκ₀.trans_le hκ) hrr ht hum hu0
      ((hf.sub_const m).pow_const _) (C := (|((N : ℝ) + 1)⁻¹| + |m|) ^ (2 * k)) (m := 2 * (2 * k))
      (abs_scaled_inner_sub_pow_le_prod_one_add_norm (X := id) (fun _ => le_rfl) _ m a b _) d
  have h := integral_integral_sub_pow_le_of_center hf hk (center := fun _ => m) c
    (measurable_integral_pi_tilted (measurable_cavity_exponent (κ := κ) (h := h) (r := r)
      (rBar := rBar) (fun _ => hum) t) (((hf.sub_const c).pow_const _).comp measurable_snd)) hpow
    (show 0 ≤ B * k / ((N : ℝ) + 1) by positivity)
    (show 0 ≤ L ^ 2 * k / ((N : ℝ) + 1) by positivity) hi hle (integrable_const _)
    (by simpa only [integral_const, probReal_univ, one_smul] using hshift)
  refine ⟨h.1, h.2.trans_eq ?_⟩
  congr 1
  ring

end SpinGlasses
