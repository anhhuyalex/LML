/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityGibbs
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSParameters
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.LastSpinTail
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Moments

/-!
# The Shcherbina--Tirozzi model: the replica-symmetric choice of the parameters

Statements of Talagrand, *Spin Glasses*, Vol. I, Section 3.2, at the choice (3.69)
`r = Ψ (q, ρ)`, `r̄ = Ψ̄ (q, ρ)` of the parameters of the cavity path. With `c = √(ρ - q)`,
`Z y = 𝔼 e^{u (y + c ξ)}`, `V y = 𝔼 u' e^{u} / Z y` and `W y = 𝔼 (u'' + u'²) e^{u} / Z y`, one has
`r = α 𝔼 V (√q z)²` and `r̄ = α 𝔼 W (√q z)`.

## Main declarations

* `SpinGlasses.shcherbinaTirozzi_rsParameters_uniform_bounds`: the bounds on `r, r̄` under a
  load cap.
* `SpinGlasses.shcherbinaTirozzi_rsParameters_bounds`: `0 ≤ r ≤ α D²` and `r̄ ≤ r`.
* `SpinGlasses.exists_integral_exp_sq_shcherbinaTirozziCavity_last_le_of_rsParameters`:
  Lemma 3.2.6 at this choice, with a constant depending only on `κ₀`, `h₀` and `D`.
* `SpinGlasses.shcherbinaTirozzi_overlaps_sub_decoupled`: Proposition 3.2.4, the overlaps minus
  their values at the decoupled end are the increments of the last-spin averages along the path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal SpinGlasses.DisorderNotation SpinGlasses.ConstraintOverlaps

namespace SpinGlasses

/-- **The choice (3.69) of the parameters** satisfies `0 ≤ r ≤ α D²` and `r̄ ≤ r`, for every
`q` and every smoothing scale `c` (the book takes `c = √(ρ - q)`). -/
theorem shcherbinaTirozzi_rsParameters_bounds {u : ℝ → ℝ} (hu : ConcaveOn ℝ Set.univ u)
    (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u))
    {D D₂ : ℝ} (hD : ∀ x, |deriv u x| ≤ D) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) {α : ℝ}
    (hα : 0 ≤ α) (q c : ℝ) :
    0 ≤ shcherbinaTirozziR u α q c ∧ shcherbinaTirozziR u α q c ≤ α * D ^ 2 ∧
      shcherbinaTirozziRBar u α q c ≤ shcherbinaTirozziR u α q c ∧
      -(α * (D₂ + D ^ 2)) ≤ shcherbinaTirozziRBar u α q c := by
  let Z (y : ℝ) := ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)
  let V (y : ℝ) := (∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z y
  let W (y : ℝ) := (∫ ξ, (deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2) *
    Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z y
  rw [shcherbinaTirozziRBar_def, shcherbinaTirozziR]
  have hum : Measurable u := hu1.continuous.measurable
  have hVD : ∀ y, |V y| ≤ D := fun y => abs_integral_mul_exp_comp_add_div_le hD
  have hWD : ∀ y, |W y| ≤ D₂ + D ^ 2 := fun y =>
    abs_integral_mul_exp_comp_add_div_le (f := fun x => deriv (deriv u) x + deriv u x ^ 2)
      (abs_deriv_deriv_add_sq_deriv_le hD hD₂)
  refine ⟨mul_nonneg hα (integral_nonneg fun _ => sq_nonneg _),
    mul_le_mul_of_nonneg_left ?_ hα, mul_le_mul_of_nonneg_left
      (integral_deriv_two_add_sq_div_le_integral_sq_div (μ := gaussianReal 0 1) hu hu1 hu2
        hD hD₂ (a := fun z => Real.sqrt q * z) (by fun_prop) c) hα, ?_⟩
  · refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const (D ^ 2))
      (ae_of_all _ fun z => ?_)).trans_eq (by simp)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hVD (Real.sqrt q * z)) 2
  · rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ hα
    have hWm : Measurable W :=
      measurable_integral_mul_exp_comp_add_div hum
        ((measurable_deriv (deriv u)).add ((measurable_deriv u).pow_const 2)) measurable_id c
    have hWi : Integrable (fun z => W (Real.sqrt q * z)) (gaussianReal 0 1) :=
      Integrable.of_bound (hWm.comp (by fun_prop)).aestronglyMeasurable (D₂ + D ^ 2)
        (ae_of_all _ fun z => (Real.norm_eq_abs _).trans_le (hWD _))
    have hconst : ∫ _ : ℝ, -(D₂ + D ^ 2) ∂(gaussianReal 0 1) = -(D₂ + D ^ 2) := by simp
    rw [← hconst]
    exact integral_mono (integrable_const _) hWi fun z => neg_le_of_abs_le (hWD _)

/-- The parameters (3.69) under a load cap `α ≤ α₀`: all the bounds on `r, r̄` used along the
cavity path. -/
theorem shcherbinaTirozzi_rsParameters_uniform_bounds {u : ℝ → ℝ}
    (huc : ConcaveOn ℝ Set.univ u) (hu1 : Differentiable ℝ u)
    (hu2 : Differentiable ℝ (deriv u)) {D D₂ : ℝ} (hD : ∀ x, |deriv u x| ≤ D)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) {α α₀ : ℝ} (hα : 0 ≤ α) (hα₀ : α ≤ α₀) (q c : ℝ) :
    0 ≤ shcherbinaTirozziR u α q c ∧ shcherbinaTirozziR u α q c ≤ α₀ * D ^ 2 ∧
      shcherbinaTirozziRBar u α q c ≤ shcherbinaTirozziR u α q c ∧
      shcherbinaTirozziR u α q c - shcherbinaTirozziRBar u α q c ≤ α₀ * (D₂ + 2 * D ^ 2) := by
  obtain ⟨hr0, hrD, hrr, hlow⟩ := shcherbinaTirozzi_rsParameters_bounds huc hu1 hu2 hD hD₂
    hα q c
  have hD₂0 : 0 ≤ D₂ := (abs_nonneg _).trans (hD₂ 0)
  refine ⟨hr0, hrD.trans (mul_le_mul_of_nonneg_right hα₀ (sq_nonneg D)), hrr, ?_⟩
  have h : α * (D₂ + 2 * D ^ 2) ≤ α₀ * (D₂ + 2 * D ^ 2) :=
    mul_le_mul_of_nonneg_right hα₀ (by positivity)
  linarith

/-- **Talagrand, Lemma 3.2.6, at the choice (3.69):** `ν_t (exp (ε² / K)) ≤ K` with `K`
depending only on `κ₀`, `h₀` and `D`, uniformly in the size, in `t ∈ [0, 1]` and in `q`, `ρ`. -/
theorem exists_integral_exp_sq_shcherbinaTirozziCavity_last_le_of_rsParameters (κ₀ h₀ D : ℝ)
    (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ : ℝ) (u : ℝ → ℝ) (D₂ : ℝ) {r rBar : ℝ}, κ₀ ≤ κ →
      |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D₂) →
      r = shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q)) →
      Integrable (fun d : CavDis[N, M] => ∫ σ, Real.exp (σ (Fin.last N) ^ 2 / K)
          ∂cavGibbs[N, M, κ, h, r.toNNReal, rBar, t, u, d]) cavLaw[N, M, r.toNNReal] ∧
        ∫ d : CavDis[N, M], ∫ σ, Real.exp (σ (Fin.last N) ^ 2 / K)
          ∂cavGibbs[N, M, κ, h, r.toNNReal, rBar, t, u, d] ∂cavLaw[N, M, r.toNNReal] ≤ K := by
  obtain ⟨K, hK0, -, hK⟩ :=
    exists_integral_exp_sq_shcherbinaTirozziCavity_last_le κ₀ h₀ D (10 * D ^ 2) hκ₀
  refine ⟨K, hK0, fun N M κ h t q ρ u D₂ r rBar hκ hh ht0 ht1 hM huc hu0 hu1 hu2 hD hD₂ hr hrBar =>
    ?_⟩
  obtain ⟨hr0, hrD, hrr, -⟩ := shcherbinaTirozzi_rsParameters_uniform_bounds huc hu1 hu2 hD hD₂
    (α := M / (N + 1)) (α₀ := 10) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; exact_mod_cast hM) q (Real.sqrt (ρ - q))
  rw [← hr] at hr0 hrD
  rw [← hr, ← hrBar] at hrr
  rw [← Real.coe_toNNReal r hr0] at hrD hrr
  exact hK N M κ h t rBar r.toNNReal (fun _ => u) hκ hh ht0 ht1 hrr hrD (by omega)
    (fun _ => huc) (fun _ => hu0) (fun _ => hu1) fun _ => hD

/-- **Talagrand, Proposition 3.2.4**, for the model with `N + 1` spins at the choice (3.69) of
the parameters, `ρ` and `q` being the quenched self-overlap and overlap. With
`a = 2 κ + r - r̄ > 0`, the differences `ρ - (1 / a + (r + h²) / a²)` and `q - (r + h²) / a²`
are the increments of `ν_t (ε²)` and `ν_t (⟨ε⟩²)` from `t = 0` to `t = 1`. No growth bound
`-D (1 + |x|) ≤ u x` is assumed: the bound on `u'` already gives one. -/
theorem shcherbinaTirozzi_overlaps_sub_decoupled {N M : ℕ} {κ h D D₂ : ℝ} (hκ : 0 < κ)
    (hM : M ≤ 10 * (N + 1)) {u : ℝ → ℝ} (huc : ConcaveOn ℝ Set.univ u)
    (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u)
    (hu2 : Differentiable ℝ (deriv u)) (hD : ∀ x, |deriv u x| ≤ D)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) {ρ q r rBar : ℝ}
    (hρ : ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M])
    (hq : q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
      ∂law[N + 1, M])
    (hr : r = shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q)))
    (hrBar : rBar = shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q))) :
    0 < 2 * κ + r - rBar ∧
      ρ - ((2 * κ + r - rBar)⁻¹ + (r + h ^ 2) / (2 * κ + r - rBar) ^ 2) =
        (∫ d, ∫ σ, σ (Fin.last N) ^ 2 ∂cavGibbs[N, M, κ, h, r.toNNReal, rBar, 1, u, d]
          ∂cavLaw[N, M, r.toNNReal]) -
          ∫ d, ∫ σ, σ (Fin.last N) ^ 2 ∂cavGibbs[N, M, κ, h, r.toNNReal, rBar, 0, u, d]
            ∂cavLaw[N, M, r.toNNReal] ∧
      q - (r + h ^ 2) / (2 * κ + r - rBar) ^ 2 =
        (∫ d, (∫ σ, σ (Fin.last N) ∂cavGibbs[N, M, κ, h, r.toNNReal, rBar, 1, u, d]) ^ 2
          ∂cavLaw[N, M, r.toNNReal]) -
          ∫ d, (∫ σ, σ (Fin.last N) ∂cavGibbs[N, M, κ, h, r.toNNReal, rBar, 0, u, d]) ^ 2
            ∂cavLaw[N, M, r.toNNReal] := by
  have hum : Measurable u := hu1.continuous.measurable
  obtain ⟨hr0, -, hrr, -⟩ := shcherbinaTirozzi_rsParameters_bounds huc hu1 hu2 hD hD₂
    (α := M / (N + 1)) (by positivity) q (Real.sqrt (ρ - q))
  rw [← hr] at hr0
  rw [← hr, ← hrBar] at hrr
  have ha : 0 < 2 * κ + r - rBar := by linarith
  -- the quenched second moment is finite
  obtain ⟨D', -, hgrow⟩ := exists_ge_neg_mul_one_add_abs_of_abs_deriv_le hu1 hD
  obtain ⟨K, -, hK⟩ := exists_integral_integral_sq_norm_pow_shcherbinaTirozziGibbs_le κ |h| D' hκ
  have hint := (hK (N + 1) M 1 κ h (fun _ => u) le_rfl le_rfl hM (by omega) (fun _ => hum)
    (fun _ => hu0) (fun _ => hgrow) _ fun _ => rfl).1
  obtain ⟨hρ1, hq1⟩ := integral_shcherbinaTirozzi_overlaps_eq_last_spin (M := M) (N := N)
    (h := h) hκ (fun _ => hum) (fun _ => hu0) _ (fun _ => rfl) _ rfl hint
  have h1 (Φ : Measure (ℝ^(N + 1)) → ℝ) := integral_apply_shcherbinaTirozziCavity_one κ h r.toNNReal
    rBar (fun _ => u) (gaussianReal 0 r.toNNReal) law[N + 1, M] Φ
  have hcoe := Real.coe_toNNReal r hr0
  have ha' : 0 < 2 * κ + (r.toNNReal : ℝ) - rBar := by rwa [hcoe]
  have h0sq := integral_integral_shcherbinaTirozziCavityGibbs_zero_sq_last (M := M) (N := N)
    (h := h) hκ ha' (fun _ => hum) (fun _ => hu0)
  have h0 := integral_integral_sq_shcherbinaTirozziCavityGibbs_zero_last (M := M) (N := N)
    (h := h) hκ ha' (fun _ => hum) (fun _ => hu0)
  exact ⟨ha, congrArg₂ (· - ·) (hρ.trans (hρ1.trans (h1 fun ν => ∫ σ, σ (Fin.last N) ^ 2 ∂ν).symm))
    (h0sq.trans (by rw [hcoe])).symm, congrArg₂ (· - ·) (hq.trans (hq1.trans
      (h1 fun ν => (∫ σ, σ (Fin.last N) ∂ν) ^ 2).symm)) (h0.trans (by rw [hcoe])).symm⟩

/-- **Uniform bounds on the physical parameters `(q, ρ, r, r̄)`:** under the standing bounds
`κ₀ ≤ κ`, `|h| ≤ h₀`, `M ≤ 10 (N + 1)`, `u ≤ 0` concave with `-D (1 + |x|) ≤ u x`, `|u'| ≤ D`,
`|u''| ≤ D₂`, there is a constant `Q ≥ 0` (depending only on `κ₀, h₀, D`) such that the physical
overlaps satisfy `0 ≤ q ≤ ρ ≤ Q` and the RS parameters `(r, r̄)` of (3.69) satisfy
`0 ≤ r ≤ 10 D²`, `r̄ ≤ r`, and `r - r̄ ≤ 10 (2 D² + D₂)`. -/
theorem exists_shcherbinaTirozzi_physical_parameter_bounds (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ (N M : ℕ) (κ h D₂ : ℝ) (u : ℝ → ℝ) {ρ q r rBar : ℝ},
      κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D₂) →
      ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M] →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
        ∂law[N + 1, M] →
      r = shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q)) →
      rBar = shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q)) →
      0 ≤ q ∧ q ≤ ρ ∧ ρ ≤ Q ∧
        0 ≤ r ∧ r ≤ 10 * D ^ 2 ∧ rBar ≤ r ∧ r - rBar ≤ 10 * (2 * D ^ 2 + D₂) := by
  obtain ⟨K, hK, hmom⟩ :=
    exists_integral_integral_sq_norm_pow_shcherbinaTirozziGibbs_le κ₀ h₀ D hκ₀
  refine ⟨K, hK, fun N M κ h D₂ u ρ q r rBar hκ hh hM huc hu0 hgrow hu1 hu2 hD hD₂ hρ hq hr hrBar =>
    ?_⟩
  have hum : Measurable u := hu1.continuous.measurable
  have hn : 0 < (N : ℝ) + 1 := by positivity
  obtain ⟨hi, hb⟩ := hmom (N + 1) M 1 κ h (fun _ => u) hκ hh hM (by omega) (fun _ => hum)
    (fun _ => hu0) (fun _ => hgrow) _ fun _ => rfl
  simp only [mul_one, pow_one, Nat.cast_add_one] at hi hb
  have hi' := hi.const_mul ((N : ℝ) + 1)⁻¹
  simp only [← integral_const_mul] at hi'
  obtain ⟨hq0, hqρ⟩ : 0 ≤ q ∧ q ≤ ρ := by
    rw [hq, hρ]
    simpa only [Nat.cast_add_one] using shcherbinaTirozzi_overlap_nonneg_and_le (N := N + 1)
      (hκ₀.trans_le hκ) (fun _ => hum) (fun _ => hu0) (fun _ => rfl)
      (by simpa only [Nat.cast_add_one] using hi')
  have hρK : ρ ≤ K := by
    simp only [hρ, integral_const_mul]
    exact (inv_mul_le_iff₀ hn).2 (hb.trans_eq (mul_comm _ _))
  obtain ⟨hr0, hrD, hrr, hdiff⟩ := shcherbinaTirozzi_rsParameters_uniform_bounds huc hu1 hu2 hD hD₂
    (α := M / (N + 1)) (α₀ := 10) (by positivity)
    (by rw [div_le_iff₀ hn]; exact_mod_cast hM) q (Real.sqrt (ρ - q))
  rw [← hr] at hr0 hrD
  rw [← hr, ← hrBar] at hrr hdiff
  exact ⟨hq0, hqρ, hρK, hr0, hrD, hrr, hdiff.trans_eq (by ring)⟩

end SpinGlasses
