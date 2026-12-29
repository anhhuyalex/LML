/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.InvNat
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.FiniteMeasureExpContinuity

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSParameters
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSAccuracy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSEquations

/-!
# The Shcherbina--Tirozzi model: continuity and existence for the soft RS equations

Talagrand, *Spin Glasses*, Vol. I, Section 3.2 (after Proposition 3.2.12): letting `N → ∞`, the
physical overlaps `(q, ρ)` of Proposition 3.2.12 yield an exact solution to the replica-symmetric
equations `(3.69)`, `(3.76)`, `(3.104)` with `0 ≤ q < ρ`. Moreover, for a fixed smooth concave
potential `u` and large `N`, the physical parameters `(M / (N + 1), κ, h, q, ρ)` are uniformly close
to exact solutions of the soft RS equations.

## Main declarations

* `SpinGlasses.continuous_shcherbinaTirozzi_rsParameters`: joint continuity of `(α, q, ρ) ↦ (r, r̄)`
  under `(3.69)`.
* `SpinGlasses.exists_shcherbinaTirozzi_rsEquations_subseq_limit`: compactness and passage to the
  limit along any sequence of sizes `(N k, M k)` with `N k → ∞`.
* `SpinGlasses.exists_shcherbinaTirozzi_rsEquations_solution`: existence of an exact solution to the
  soft RS equations `(3.69)`, `(3.76)`, `(3.104)` with `0 ≤ q < ρ` for any `0 ≤ α ≤ 10`, `0 < κ`.
* `SpinGlasses.exists_shcherbinaTirozzi_rsEquations_near_of_large`: uniform closeness of finite-size
  parameters `(M / (N + 1), κ, h, q, ρ)` to exact solutions for fixed `u` and large `N`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology SpinGlasses.DisorderNotation

namespace SpinGlasses

open scoped ConstraintOverlaps

section Continuity

/-- **Continuity of the RS parameters (3.69):** for `u ≤ 0` continuous with continuous bounded first
and second derivatives `|u'| ≤ D`, `|u''| ≤ D₂`, the maps `(α, q, ρ) ↦ r(α, q, ρ)` and
`(α, q, ρ) ↦ r̄(α, q, ρ)` are continuous on `ℝ × ℝ × ℝ`. -/
theorem continuous_shcherbinaTirozzi_rsParameters {u : ℝ → ℝ} (hu : Continuous u)
    (hu0 : ∀ x, u x ≤ 0) (hu1c : Continuous (deriv u)) (hu2c : Continuous (deriv (deriv u)))
    {D D₂ : ℝ} (hD : ∀ x, |deriv u x| ≤ D) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) :
    Continuous (fun p : ℝ × ℝ × ℝ => shcherbinaTirozziR u p.1 p.2.1 (√(p.2.2 - p.2.1))) ∧
    Continuous (fun p : ℝ × ℝ × ℝ => shcherbinaTirozziRBar u p.1 p.2.1 (√(p.2.2 - p.2.1))) := by
  have harg_c : ∀ z ξ : ℝ,
      Continuous fun p : ℝ × ℝ × ℝ => Real.sqrt p.2.1 * z + Real.sqrt (p.2.2 - p.2.1) * ξ :=
    fun _ _ => by fun_prop
  have harg_m : ∀ p : ℝ × ℝ × ℝ,
      Measurable fun q : ℝ × ℝ => Real.sqrt p.2.1 * q.1 + Real.sqrt (p.2.2 - p.2.1) * q.2 :=
    fun _ => by fun_prop
  have hcomp {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) {φ : ℝ → ℝ}
      (hφ : Continuous φ) {Bφ : ℝ} (hBφ : ∀ t, |t| ≤ B → |φ t| ≤ Bφ) :
      Continuous fun p : ℝ × ℝ × ℝ => ∫ z, φ ((∫ ξ,
        f (Real.sqrt p.2.1 * z + Real.sqrt (p.2.2 - p.2.1) * ξ) *
          Real.exp (u (Real.sqrt p.2.1 * z + Real.sqrt (p.2.2 - p.2.1) * ξ))
            ∂(gaussianReal 0 1)) /
        ∫ ξ, Real.exp (u (Real.sqrt p.2.1 * z + Real.sqrt (p.2.2 - p.2.1) * ξ))
          ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) := by
    simpa only [integral_tilted_eq_div] using
      continuous_integral_comp_integral_tilted_of_isFiniteMeasure
        (ν := gaussianReal 0 1) (μ := gaussianReal 0 1)
        (arg := fun p : ℝ × ℝ × ℝ => fun z ξ =>
          Real.sqrt p.2.1 * z + Real.sqrt (p.2.2 - p.2.1) * ξ)
        (C := 0) harg_c harg_m hf hu hφ hB hu0 hBφ
  refine ⟨continuous_fst.mul (hcomp hu1c hD (continuous_pow 2) (Bφ := D ^ 2) fun t ht => ?_), ?_⟩
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  · simp only [shcherbinaTirozziRBar_def]
    exact continuous_fst.mul (hcomp (hu2c.add (hu1c.pow 2))
      (abs_deriv_deriv_add_sq_deriv_le hD hD₂) continuous_id fun _ ht => ht)

end Continuity

section Existence

/-- **Compactness and passage to the limit for finite-size physical RS parameters:** for a fixed
potential `u` satisfying the standing bounds, along any sequence of sizes `(N k, M k)` with
`N k → ∞`, `M k / (N k + 1) ≤ α₀ ≤ 10`, `κ₀ ≤ κ k ≤ κ₁`, and `|h k| ≤ h₀`, a subsequence converges
to `(α', κ', h', q', ρ')` with `0 ≤ q' < ρ'` solving the exact soft RS equations `(3.69)`,
`(3.76)`, `(3.104)`. -/
theorem exists_shcherbinaTirozzi_rsEquations_subseq_limit
    {κ₀ κ₁ α₀ h₀ D : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ ≤ 10) {u : ℝ → ℝ}
    (huc : ConcaveOn ℝ Set.univ u) (hu0 : ∀ x, u x ≤ 0)
    (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u))
    (hu3 : Differentiable ℝ (deriv (deriv u)))
    (hu4 : Differentiable ℝ (deriv (deriv (deriv u))))
    (hD1 : ∀ x, |deriv u x| ≤ D) (hD2 : ∀ x, |deriv (deriv u) x| ≤ D)
    (hD3 : ∀ x, |deriv (deriv (deriv u)) x| ≤ D)
    (hD4 : ∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D)
    {N M : ℕ → ℕ} {κ h : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hα_bd : ∀ k, (M k : ℝ) / ((N k : ℝ) + 1) ≤ α₀)
    (hκ_bd : ∀ k, κ₀ ≤ κ k ∧ κ k ≤ κ₁) (hh_bd : ∀ k, |h k| ≤ h₀)
    {q ρ : ℕ → ℝ}
    (hρ : ∀ k, ρ k = ∫ d, ∫ σ, ((N k : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ k, h k, fun _ => u, d]
      ∂law[N k + 1, M k])
    (hq : ∀ k, q k = ∫ d, ((N k : ℝ) + 1)⁻¹ *
      ∑ i, (∫ σ, σ i ∂gibbs[κ k, h k, fun _ => u, d]) ^ 2 ∂law[N k + 1, M k]) :
    ∃ (φ : ℕ → ℕ) (α' κ' h' q' ρ' r rBar : ℝ), StrictMono φ ∧
      0 ≤ α' ∧ α' ≤ α₀ ∧ κ₀ ≤ κ' ∧ κ' ≤ κ₁ ∧ |h'| ≤ h₀ ∧ 0 ≤ q' ∧ q' < ρ' ∧
      Tendsto (fun k => (M (φ k) : ℝ) / ((N (φ k) : ℝ) + 1)) atTop (𝓝 α') ∧
      Tendsto (κ ∘ φ) atTop (𝓝 κ') ∧ Tendsto (h ∘ φ) atTop (𝓝 h') ∧
      Tendsto (q ∘ φ) atTop (𝓝 q') ∧ Tendsto (ρ ∘ φ) atTop (𝓝 ρ') ∧
      r = shcherbinaTirozziR u α' q' (Real.sqrt (ρ' - q')) ∧
      rBar = shcherbinaTirozziRBar u α' q' (Real.sqrt (ρ' - q')) ∧
      0 < 2 * κ' + r - rBar ∧
      ρ' = (2 * κ' + r - rBar)⁻¹ + (r + h' ^ 2) / (2 * κ' + r - rBar) ^ 2 ∧
      q' = (r + h' ^ 2) / (2 * κ' + r - rBar) ^ 2 := by
  -- the lower growth bound (3.6) follows from the first derivative bound
  obtain ⟨D', hDD', hgrow⟩ := exists_ge_neg_mul_one_add_abs_of_abs_deriv_le hu1 hD1
  replace hD1 := fun x => (hD1 x).trans hDD'
  replace hD2 := fun x => (hD2 x).trans hDD'
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D' hκ₀
  obtain ⟨K, -, hacc⟩ := exists_shcherbinaTirozzi_rsEquations_accuracy κ₀ h₀ D' hκ₀
  have hM (k : ℕ) : M k ≤ 10 * (N k + 1) := by
    exact_mod_cast (div_le_iff₀ (by positivity)).1 ((hα_bd k).trans hα₀)
  have hbd (k : ℕ) := hphys (N k) (M k) (κ k) (h k) D' u (hκ_bd k).1 (hh_bd k) (hM k) huc hu0
    hgrow hu1 hu2 hD1 hD2 (hρ k) (hq k) rfl rfl
  have hres (k : ℕ) := (hacc (N k) (M k) (κ k) (h k) u (hκ_bd k).1 (hh_bd k) (hM k) huc hu0
    hgrow hu1 hu2 hu3 hu4 hD1 hD2 (fun x => (hD3 x).trans hDD') (fun x => (hD4 x).trans hDD')
    (hρ k) (hq k) rfl rfl).2
  -- a converging subsequence in the compact box `[0, α₀] × [κ₀, κ₁] × [-h₀, h₀] × [0, Q]²`
  have hbox : IsCompact ((Icc 0 α₀ ×ˢ (Icc κ₀ κ₁ ×ˢ Icc (-h₀) h₀)) ×ˢ (Icc 0 Q ×ˢ Icc 0 Q)) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨⟨α', κ', h'⟩, ⟨q', ρ'⟩⟩, ⟨⟨hα', hκ', hh'⟩, hq', -⟩, φ, hφ, hlim⟩ :=
    hbox.tendsto_subseq (x := fun k => (((M k : ℝ) / ((N k : ℝ) + 1), κ k, h k), (q k, ρ k)))
      fun k => ⟨⟨⟨by positivity, hα_bd k⟩, hκ_bd k, abs_le.1 (hh_bd k)⟩,
        ⟨(hbd k).1, (hbd k).2.1.trans (hbd k).2.2.1⟩, (hbd k).1.trans (hbd k).2.1, (hbd k).2.2.1⟩
  simp only [Prod.tendsto_iff, Function.comp_apply] at hlim
  obtain ⟨⟨hα_l, hκ_l, hh_l⟩, hq_l, hρ_l⟩ := hlim
  -- continuity of `(α, q, ρ) ↦ (r, r̄)`
  have hp := hα_l.prodMk_nhds (hq_l.prodMk_nhds hρ_l)
  obtain ⟨hr, hrBar⟩ := continuous_shcherbinaTirozzi_rsParameters hu1.continuous hu0 hu2.continuous
    hu3.continuous hD1 hD2
  obtain ⟨r, hr_eq⟩ : ∃ r, r = shcherbinaTirozziR u α' q' √(ρ' - q') := ⟨_, rfl⟩
  obtain ⟨rBar, hrBar_eq⟩ : ∃ r, r = shcherbinaTirozziRBar u α' q' √(ρ' - q') := ⟨_, rfl⟩
  have hr_l := (hr.tendsto' _ r hr_eq.symm).comp hp
  have ha_l := ((hκ_l.const_mul 2).add hr_l).sub ((hrBar.tendsto' _ rBar hrBar_eq.symm).comp hp)
  have ha : 0 < 2 * κ' + r - rBar := by
    rw [hr_eq, hrBar_eq]
    linarith only [hκ₀, hκ'.1,
      (shcherbinaTirozzi_rsParameters_bounds huc hu1 hu2 hD1 hD2 hα'.1 q' (√(ρ' - q'))).2.2.1]
  have hq_rhs := (hr_l.add (hh_l.pow 2)).div (ha_l.pow 2) (pow_pos ha 2).ne'
  have heq {x y : ℕ → ℝ} {a b : ℝ} (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
      (hxy : ∀ k, |x k - y k| ≤ K / √((N (φ k) : ℝ) + 1)) : a = b :=
    sub_eq_zero.1 (tendsto_nhds_unique (hx.sub hy) (squeeze_zero_norm hxy
      ((tendsto_const_div_sqrt_natCast_add K 1).comp (hN.comp hφ.tendsto_atTop))))
  have hρ_eq := heq hρ_l ((ha_l.inv₀ ha.ne').add hq_rhs) fun k => (hres (φ k)).1
  have hq_eq := heq hq_l hq_rhs fun k => (hres (φ k)).2
  exact ⟨φ, α', κ', h', q', ρ', r, rBar, hφ, hα'.1, hα'.2, hκ'.1, hκ'.2, abs_le.2 hh', hq'.1,
    hq_eq.trans_lt ((lt_add_of_pos_left _ (inv_pos.2 ha)).trans_eq hρ_eq.symm),
    hα_l, hκ_l, hh_l, hq_l, hρ_l, hr_eq, hrBar_eq, ha, hρ_eq, hq_eq⟩

/-- **Existence of a solution to the soft RS equations (Talagrand, Section 3.2, after
Proposition 3.2.12):** for any `0 ≤ α ≤ 10`, `κ > 0`, `h : ℝ`, and `C^4` concave nonpositive
potential `u` with bounded derivatives `|u^(j)| ≤ D` (`1 ≤ j ≤ 4`), there
exist `(q, ρ, r, r̄)` with `0 ≤ q < ρ` and `0 < 2κ + r - r̄` solving the exact replica-symmetric
equations `(3.69)`, `(3.76)`, `(3.104)`. -/
theorem exists_shcherbinaTirozzi_rsEquations_solution {α κ h D : ℝ} (hα0 : 0 ≤ α)
    (hα10 : α ≤ 10) (hκ : 0 < κ) {u : ℝ → ℝ} (huc : ConcaveOn ℝ Set.univ u)
    (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u)
    (hu2 : Differentiable ℝ (deriv u)) (hu3 : Differentiable ℝ (deriv (deriv u)))
    (hu4 : Differentiable ℝ (deriv (deriv (deriv u))))
    (hD1 : ∀ x, |deriv u x| ≤ D) (hD2 : ∀ x, |deriv (deriv u) x| ≤ D)
    (hD3 : ∀ x, |deriv (deriv (deriv u)) x| ≤ D)
    (hD4 : ∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D) :
    ∃ q ρ r rBar : ℝ, 0 ≤ q ∧ q < ρ ∧
      r = shcherbinaTirozziR u α q (Real.sqrt (ρ - q)) ∧
      rBar = shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q)) ∧
      0 < 2 * κ + r - rBar ∧
      ρ = (2 * κ + r - rBar)⁻¹ + (r + h ^ 2) / (2 * κ + r - rBar) ^ 2 ∧
      q = (r + h ^ 2) / (2 * κ + r - rBar) ^ 2 := by
  let M : ℕ → ℕ := fun k => Nat.floor (α * ((k : ℝ) + 1))
  have hα_bd : ∀ k, (M k : ℝ) / ((k : ℝ) + 1) ≤ α := fun k => by
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hα_tend : Tendsto (fun k => (M k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop hα0).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨φ, α', κ', h', q', ρ', r, rBar, hφ_mono, _, _, _, _, _, hq0, hqρ, hα_sub, hκ_sub,
      hh_sub, _, _, hsol⟩ :=
    exists_shcherbinaTirozzi_rsEquations_subseq_limit hκ hα10 huc hu0 hu1 hu2 hu3 hu4
      hD1 hD2 hD3 hD4 tendsto_id hα_bd (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ => le_rfl)
      (fun _ => rfl) (fun _ => rfl)
  have hα'_eq : α' = α :=
    tendsto_nhds_unique hα_sub (hα_tend.comp hφ_mono.tendsto_atTop)
  have hκ'_eq : κ' = κ := tendsto_nhds_unique hκ_sub tendsto_const_nhds
  have hh'_eq : h' = h := tendsto_nhds_unique hh_sub tendsto_const_nhds
  subst hα'_eq hκ'_eq hh'_eq
  exact ⟨q', ρ', r, rBar, hq0, hqρ, hsol⟩

/-- **Uniform closeness of finite-size RS parameters to exact solutions (Talagrand, Section 3.3,
proof of Theorem 3.3.2):** fix `0 < κ₀ ≤ κ₁`, `0 ≤ α₀ ≤ 10`, `0 ≤ h₀`, a potential `u` satisfying
the standing bounds, and a tolerance `δ > 0`. Then for all sufficiently large `N` and all
`M / (N + 1) ≤ α₀`, `κ ∈ [κ₀, κ₁]`, `|h| ≤ h₀`, the physical parameters
`(M / (N + 1), κ, h, q_{N+1,M}, ρ_{N+1,M})` lie within `δ` of an exact solution
`(α', κ', h', q', ρ')` to the soft RS equations `(3.69)`, `(3.76)`, `(3.104)` in
`[0, α₀] × [κ₀, κ₁] × [-h₀, h₀]`. -/
theorem exists_shcherbinaTirozzi_rsEquations_near_of_large
    {κ₀ κ₁ α₀ h₀ D δ : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ ≤ 10) (hδ : 0 < δ) {u : ℝ → ℝ}
    (huc : ConcaveOn ℝ Set.univ u) (hu0 : ∀ x, u x ≤ 0)
    (hu1 : Differentiable ℝ u) (hu2 : Differentiable ℝ (deriv u))
    (hu3 : Differentiable ℝ (deriv (deriv u)))
    (hu4 : Differentiable ℝ (deriv (deriv (deriv u))))
    (hD1 : ∀ x, |deriv u x| ≤ D) (hD2 : ∀ x, |deriv (deriv u) x| ≤ D)
    (hD3 : ∀ x, |deriv (deriv (deriv u)) x| ≤ D)
    (hD4 : ∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D) :
    ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ h : ℝ) {q ρ : ℝ}, N₀ ≤ N →
      (M : ℝ) / ((N : ℝ) + 1) ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M] →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
        ∂law[N + 1, M] →
      ∃ α' κ' h' q' ρ' r rBar : ℝ,
        0 ≤ α' ∧ α' ≤ α₀ ∧ κ₀ ≤ κ' ∧ κ' ≤ κ₁ ∧ |h'| ≤ h₀ ∧ 0 ≤ q' ∧ q' < ρ' ∧
        (r = shcherbinaTirozziR u α' q' (Real.sqrt (ρ' - q')) ∧
          rBar = shcherbinaTirozziRBar u α' q' (Real.sqrt (ρ' - q')) ∧
          0 < 2 * κ' + r - rBar ∧
          ρ' = (2 * κ' + r - rBar)⁻¹ + (r + h' ^ 2) / (2 * κ' + r - rBar) ^ 2 ∧
          q' = (r + h' ^ 2) / (2 * κ' + r - rBar) ^ 2) ∧
        |(M : ℝ) / ((N : ℝ) + 1) - α'| ≤ δ ∧ |κ - κ'| ≤ δ ∧ |h - h'| ≤ δ ∧
        |q - q'| ≤ δ ∧ |ρ - ρ'| ≤ δ := by
  by_contra hcon
  push Not at hcon
  choose N M κ h q ρ hN hα_bd hκ0 hκ1 hh_bd hρ hq hbad using hcon
  obtain ⟨φ, α', κ', h', q', ρ', r, rBar, _, hα'0, hα'1, hκ'0, hκ'1, hh', hq'0, hq'ρ',
      hα_l, hκ_l, hh_l, hq_l, hρ_l, hsol⟩ :=
    exists_shcherbinaTirozzi_rsEquations_subseq_limit hκ₀ hα₀ huc hu0 hu1 hu2 hu3 hu4
      hD1 hD2 hD3 hD4 (tendsto_atTop_mono hN tendsto_id) hα_bd (fun k => ⟨hκ0 k, hκ1 k⟩) hh_bd hρ hq
  have hc {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) : ∀ᶠ k in atTop, |f k - a| ≤ δ :=
    hf.eventually (Metric.closedBall_mem_nhds a hδ)
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := ((hc hα_l).and ((hc hκ_l).and ((hc hh_l).and
    ((hc hq_l).and (hc hρ_l))))).exists
  exact (hbad (φ k) α' κ' h' q' ρ' r rBar hα'0 hα'1 hκ'0 hκ'1 hh' hq'0 hq'ρ' hsol hk1 hk2 hk3
    hk4).not_ge hk5

end Existence

end SpinGlasses
