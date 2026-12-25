/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.FiniteMeasureExpContinuity

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSParameters
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSAccuracy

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
    (hκ_bd : ∀ k, κ₀ ≤ κ k ∧ κ k ≤ κ₁) (hh_bd : ∀ k, |h k| ≤ h₀) :
    let P_fn (N M : ℕ) : Measure ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    let G_fn (N M : ℕ) (κ h : ℝ) :
        (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) → Measure (ℝ^(N + 1)) := fun d =>
      volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ
    let ρ_fn (N M : ℕ) (κ h : ℝ) : ℝ :=
      ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂(G_fn N M κ h d) ∂(P_fn N M)
    let q_fn (N M : ℕ) (κ h : ℝ) : ℝ :=
      ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂(G_fn N M κ h d)) ^ 2 ∂(P_fn N M)
    ∃ (φ : ℕ → ℕ) (α' κ' h' q' ρ' : ℝ), StrictMono φ ∧
      0 ≤ α' ∧ α' ≤ α₀ ∧ κ₀ ≤ κ' ∧ κ' ≤ κ₁ ∧ |h'| ≤ h₀ ∧ 0 ≤ q' ∧ q' < ρ' ∧
      Tendsto (fun k => (M (φ k) : ℝ) / ((N (φ k) : ℝ) + 1)) atTop (𝓝 α') ∧
      Tendsto (κ ∘ φ) atTop (𝓝 κ') ∧ Tendsto (h ∘ φ) atTop (𝓝 h') ∧
      Tendsto (fun k => q_fn (N (φ k)) (M (φ k)) (κ (φ k)) (h (φ k))) atTop (𝓝 q') ∧
      Tendsto (fun k => ρ_fn (N (φ k)) (M (φ k)) (κ (φ k)) (h (φ k))) atTop (𝓝 ρ') ∧
      let r : ℝ := shcherbinaTirozziR u α' q' (Real.sqrt (ρ' - q'))
      let rBar : ℝ := shcherbinaTirozziRBar u α' q' (Real.sqrt (ρ' - q'))
      0 < 2 * κ' + r - rBar ∧
        ρ' = (2 * κ' + r - rBar)⁻¹ + (r + h' ^ 2) / (2 * κ' + r - rBar) ^ 2 ∧
        q' = (r + h' ^ 2) / (2 * κ' + r - rBar) ^ 2 := by
  intro P_fn G_fn ρ_fn q_fn
  -- the lower growth bound (3.6) follows from the first derivative bound
  obtain ⟨D', hDD', hgrow⟩ := exists_ge_neg_mul_one_add_abs_of_abs_deriv_le hu1 hD1
  replace hD1 : ∀ x, |deriv u x| ≤ D' := fun x => (hD1 x).trans hDD'
  replace hD2 : ∀ x, |deriv (deriv u) x| ≤ D' := fun x => (hD2 x).trans hDD'
  replace hD3 : ∀ x, |deriv (deriv (deriv u)) x| ≤ D' := fun x => (hD3 x).trans hDD'
  replace hD4 : ∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D' := fun x => (hD4 x).trans hDD'
  obtain ⟨Q, hQ0, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D' hκ₀
  obtain ⟨K, hK0, hacc⟩ := exists_shcherbinaTirozzi_rsEquations_accuracy κ₀ h₀ D' hκ₀
  have hD0 : 0 ≤ D' := (abs_nonneg _).trans (hD1 0)
  have hκ₁ : κ₀ ≤ κ₁ := (hκ_bd 0).1.trans (hκ_bd 0).2
  have hκ₁_pos : 0 < κ₁ := hκ₀.trans_le hκ₁
  let α : ℕ → ℝ := fun k => (M k : ℝ) / ((N k : ℝ) + 1)
  let q : ℕ → ℝ := fun k => q_fn (N k) (M k) (κ k) (h k)
  let ρ : ℕ → ℝ := fun k => ρ_fn (N k) (M k) (κ k) (h k)
  let r : ℕ → ℝ := fun k => shcherbinaTirozziR u (α k) (q k) (√(ρ k - q k))
  let rBar : ℕ → ℝ := fun k => shcherbinaTirozziRBar u (α k) (q k) (√(ρ k - q k))
  let a : ℕ → ℝ := fun k => 2 * κ k + r k - rBar k
  have hM_bd (k : ℕ) : M k ≤ 10 * (N k + 1) := by
    exact_mod_cast (div_le_iff₀ (by positivity)).1 ((hα_bd k).trans hα₀)
  have hα_nonneg (k : ℕ) : 0 ≤ α k := by positivity
  have hbd (k : ℕ) := hphys (N k) (M k) (κ k) (h k) D' u (hκ_bd k).1 (hh_bd k) (hM_bd k) huc hu0
    hgrow hu1 hu2 hD1 hD2 (ρ := ρ k) (q := q k) (r := r k) (rBar := rBar k) rfl rfl rfl rfl
  have hres (k : ℕ) : 0 < a k ∧
      |ρ k - ((a k)⁻¹ + (r k + h k ^ 2) / a k ^ 2)| ≤ K / √((N k : ℝ) + 1) ∧
      |q k - (r k + h k ^ 2) / a k ^ 2| ≤ K / √((N k : ℝ) + 1) :=
    hacc (N k) (M k) (κ k) (h k) u (hκ_bd k).1 (hh_bd k) (hM_bd k) huc hu0 hgrow hu1 hu2 hu3 hu4
      hD1 hD2 hD3 hD4 rfl rfl rfl rfl
  let U : ℝ := 2 * κ₁ + 10 * (2 * D' ^ 2 + D')
  have hU_pos : 0 < U := by positivity
  have ha_bounds (k : ℕ) : 2 * κ₀ ≤ a k ∧ a k ≤ U := by
    obtain ⟨-, -, -, -, -, hrr, hdiff⟩ := hbd k
    dsimp only [a, U]
    constructor <;> linarith only [(hκ_bd k).1, (hκ_bd k).2, hrr, hdiff]
  -- Extract a converging subsequence in the compact box `[0, α₀] × [κ₀, κ₁] × [-h₀, h₀] × [0, Q]²`
  have hK_comp : IsCompact ((Icc 0 α₀ ×ˢ (Icc κ₀ κ₁ ×ˢ Icc (-h₀) h₀)) ×ˢ (Icc 0 Q ×ˢ Icc 0 Q)) :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨⟨α', κ', h'⟩, ⟨q', ρ'⟩⟩, hlim_mem, φ, hφ_mono, hφ_lim⟩ :=
    hK_comp.tendsto_subseq (x := fun k => ((α k, κ k, h k), (q k, ρ k))) fun k => by
      obtain ⟨hq0, hqρ, hρQ, -⟩ := hbd k
      exact ⟨⟨⟨hα_nonneg k, hα_bd k⟩, ⟨hκ_bd k, abs_le.1 (hh_bd k)⟩⟩,
        ⟨⟨hq0, hqρ.trans hρQ⟩, ⟨hq0.trans hqρ, hρQ⟩⟩⟩
  have hα_l : Tendsto (α ∘ φ) atTop (𝓝 α') := hφ_lim.fst_nhds.fst_nhds
  have hκ_l : Tendsto (κ ∘ φ) atTop (𝓝 κ') := hφ_lim.fst_nhds.snd_nhds.fst_nhds
  have hh_l : Tendsto (h ∘ φ) atTop (𝓝 h') := hφ_lim.fst_nhds.snd_nhds.snd_nhds
  have hq_l : Tendsto (q ∘ φ) atTop (𝓝 q') := hφ_lim.snd_nhds.fst_nhds
  have hρ_l : Tendsto (ρ ∘ φ) atTop (𝓝 ρ') := hφ_lim.snd_nhds.snd_nhds
  have hsqrt_atTop : Tendsto (fun k => Real.sqrt ((N (φ k) : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp (hN.comp hφ_mono.tendsto_atTop)).atTop_add
        tendsto_const_nhds)
  have herr_l : Tendsto (fun k => K / Real.sqrt ((N (φ k) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  have hqρ' : q' < ρ' := by
    have hlo : Tendsto (fun k => U⁻¹ - 2 * (K / √((N (φ k) : ℝ) + 1))) atTop (𝓝 U⁻¹) := by
      simpa using (tendsto_const_nhds (x := U⁻¹)).sub (herr_l.const_mul 2)
    refine sub_pos.1 ((inv_pos.2 hU_pos).trans_le
      (le_of_tendsto_of_tendsto' hlo (hρ_l.sub hq_l) fun k => ?_))
    have ha_inv := inv_anti₀ (hres (φ k)).1 (ha_bounds (φ k)).2
    have h1 := (abs_le.1 (hres (φ k)).2.1).1
    have h2 := (abs_le.1 (hres (φ k)).2.2).2
    dsimp only [Function.comp_apply]
    linarith only [ha_inv, h1, h2]
  -- Continuity of `(α, q, ρ) ↦ (r, r̄)`
  obtain ⟨hr_cont, hrBar_cont⟩ := continuous_shcherbinaTirozzi_rsParameters
    hu1.continuous hu0 hu2.continuous hu3.continuous hD1 hD2
  have hp_l := hα_l.prodMk_nhds (hq_l.prodMk_nhds hρ_l)
  have hr_l : Tendsto (r ∘ φ) atTop (𝓝 _) := (hr_cont.tendsto _).comp hp_l
  have hrBar_l : Tendsto (rBar ∘ φ) atTop (𝓝 _) := (hrBar_cont.tendsto _).comp hp_l
  have ha_l := ((hκ_l.const_mul 2).add hr_l).sub hrBar_l
  have ha'_pos := (mul_pos two_pos hκ₀).trans_le
    (ge_of_tendsto' ha_l fun k => (ha_bounds (φ k)).1)
  have hq_rhs_l := (hr_l.add (hh_l.pow 2)).div (ha_l.pow 2) (pow_pos ha'_pos 2).ne'
  have hρ_rhs_l := (ha_l.inv₀ ha'_pos.ne').add hq_rhs_l
  have hρ_eq := sub_eq_zero.1 (tendsto_nhds_unique (hρ_l.sub hρ_rhs_l)
    (squeeze_zero_norm (fun k => (Real.norm_eq_abs _).trans_le (hres (φ k)).2.1) herr_l))
  have hq_eq := sub_eq_zero.1 (tendsto_nhds_unique (hq_l.sub hq_rhs_l)
    (squeeze_zero_norm (fun k => (Real.norm_eq_abs _).trans_le (hres (φ k)).2.2) herr_l))
  refine ⟨φ, α', κ', h', q', ρ', hφ_mono, hlim_mem.1.1.1, hlim_mem.1.1.2, hlim_mem.1.2.1.1,
    hlim_mem.1.2.1.2, abs_le.2 hlim_mem.1.2.2, hlim_mem.2.1.1, hqρ', hα_l, hκ_l, hh_l,
    hq_l, hρ_l, ha'_pos, hρ_eq, hq_eq⟩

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
    ∃ q ρ : ℝ, 0 ≤ q ∧ q < ρ ∧
      let r : ℝ := shcherbinaTirozziR u α q (Real.sqrt (ρ - q))
      let rBar : ℝ := shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q))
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
  obtain ⟨φ, α', κ', h', q', ρ', hφ_mono, _, _, hκ_lo, hκ_hi, _, hq0, hqρ, hα_sub, hκ_sub, hh_sub,
      _, _, ha_pos, hρ_eq, hq_eq⟩ :=
    exists_shcherbinaTirozzi_rsEquations_subseq_limit hκ hα10 huc hu0 hu1 hu2 hu3 hu4
      hD1 hD2 hD3 hD4 tendsto_id hα_bd (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ => le_rfl)
  have hα'_eq : α' = α :=
    tendsto_nhds_unique hα_sub (hα_tend.comp hφ_mono.tendsto_atTop)
  have hκ'_eq : κ' = κ := tendsto_nhds_unique hκ_sub tendsto_const_nhds
  have hh'_eq : h' = h := tendsto_nhds_unique hh_sub tendsto_const_nhds
  subst hα'_eq hκ'_eq hh'_eq
  exact ⟨q', ρ', hq0, hqρ, ha_pos, hρ_eq, hq_eq⟩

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
    let P_fn (N M : ℕ) : Measure ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    let G_fn (N M : ℕ) (κ h : ℝ) :
        (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) → Measure (ℝ^(N + 1)) := fun d =>
      volume.tilted fun σ => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ
    let ρ_fn (N M : ℕ) (κ h : ℝ) : ℝ :=
      ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂(G_fn N M κ h d) ∂(P_fn N M)
    let q_fn (N M : ℕ) (κ h : ℝ) : ℝ :=
      ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂(G_fn N M κ h d)) ^ 2 ∂(P_fn N M)
    ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ h : ℝ), N₀ ≤ N →
      (M : ℝ) / ((N : ℝ) + 1) ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      ∃ α' κ' h' q' ρ' : ℝ,
        0 ≤ α' ∧ α' ≤ α₀ ∧ κ₀ ≤ κ' ∧ κ' ≤ κ₁ ∧ |h'| ≤ h₀ ∧ 0 ≤ q' ∧ q' < ρ' ∧
        (let r : ℝ := shcherbinaTirozziR u α' q' (Real.sqrt (ρ' - q'))
         let rBar : ℝ := shcherbinaTirozziRBar u α' q' (Real.sqrt (ρ' - q'))
         0 < 2 * κ' + r - rBar ∧
           ρ' = (2 * κ' + r - rBar)⁻¹ + (r + h' ^ 2) / (2 * κ' + r - rBar) ^ 2 ∧
           q' = (r + h' ^ 2) / (2 * κ' + r - rBar) ^ 2) ∧
        |(M : ℝ) / ((N : ℝ) + 1) - α'| ≤ δ ∧ |κ - κ'| ≤ δ ∧ |h - h'| ≤ δ ∧
        |q_fn N M κ h - q'| ≤ δ ∧ |ρ_fn N M κ h - ρ'| ≤ δ := by
  intro P_fn G_fn ρ_fn q_fn
  by_contra hcon
  push Not at hcon
  choose N M κ h hN_ge hα_bd hκ0 hκ1 hh_bd hbad using hcon
  have hN_atTop : Tendsto N atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun k hk => hk.trans (hN_ge k)⟩
  obtain ⟨φ, α', κ', h', q', ρ', _, hα'0, hα'1, hκ'0, hκ'1, hh', hq'0, hq'ρ',
      hα_l, hκ_l, hh_l, hq_l, hρ_l, ha'_pos, hρ_eq, hq_eq⟩ :=
    exists_shcherbinaTirozzi_rsEquations_subseq_limit hκ₀ hα₀ huc hu0 hu1 hu2 hu3 hu4
      hD1 hD2 hD3 hD4 hN_atTop hα_bd (fun k => ⟨hκ0 k, hκ1 k⟩) hh_bd
  have hev : ∀ᶠ k in atTop,
      |(M (φ k) : ℝ) / ((N (φ k) : ℝ) + 1) - α'| < δ ∧ |κ (φ k) - κ'| < δ ∧
        |h (φ k) - h'| < δ ∧ |q_fn (N (φ k)) (M (φ k)) (κ (φ k)) (h (φ k)) - q'| < δ ∧
        |ρ_fn (N (φ k)) (M (φ k)) (κ (φ k)) (h (φ k)) - ρ'| < δ := by
    have hc {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) :
        ∀ᶠ k in atTop, |f k - a| < δ := by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.1 hf δ hδ
    exact (hc hα_l).and ((hc hκ_l).and ((hc hh_l).and ((hc hq_l).and (hc hρ_l))))
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := hev.exists
  have hcontra := hbad (φ k) α' κ' h' q' ρ' hα'0 hα'1 hκ'0 hκ'1 hh' hq'0 hq'ρ'
    ⟨ha'_pos, hρ_eq, hq_eq⟩ hk1.le hk2.le hk3.le hk4.le
  exact hk5.not_gt hcontra

end Existence

end SpinGlasses
