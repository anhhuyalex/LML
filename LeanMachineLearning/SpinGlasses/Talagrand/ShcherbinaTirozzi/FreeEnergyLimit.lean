/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Convex.SmoothCutoff
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.LogTailApproximation
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSEquations
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSFreeEnergyEnvelope

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyIncrementBounds
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintExistence

/-! # The Shcherbina--Tirozzi model: comparison with hard-constraint free energy -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff

namespace SpinGlasses

local notation "Dis[" N ", " M "]" => (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)
local notation "γ" => gaussianReal 0 1
local notation "law[" N ", " M "]" =>
  Measure.prod (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ)
    (Measure.pi fun _ : Fin (N + 1) => γ)
local notation "logTail(" τ ", " q ", " ρ ")" =>
  ∫ z, Real.log (Measure.real γ (Ici ((τ - Real.sqrt q * z) / Real.sqrt (ρ - q)))) ∂γ

/-- The expected log-partition increment for a sufficiently narrow cutoff is uniformly
close to the hard Gaussian log tail at the critical point for the load after adding the row. -/
theorem exists_abs_shcherbinaTirozzi_logPartition_succ_sub_hard_le_of_large
    {κ₀ κ₁ α₀ h₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : ℝ → ℝ} {D : ℝ}, ConcaveOn ℝ univ u →
      (∀ x, τ ≤ x → u x = 0) → Real.exp (u (τ - δ)) ≤ δ →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ h q₀ ρ₀ : ℝ), N₀ ≤ N →
        let α := ((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)
        α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → 0 ≤ q₀ → q₀ < ρ₀ →
        HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ →
        HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ →
        let L (m : ℕ) := ∫ d : Dis[N, m],
          Real.log (∫ σ, Real.exp
            (-shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ)) ∂law[N, m]
        |(L (M + 1) - L M) - logTail(τ, q₀, ρ₀)| ≤ ε := by
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨b, hb, g, hg, Q, hbox⟩ :=
    exists_forall_dist_le_of_shcherbinaTirozziHardFunctional_critical
      (f := fun p => logTail(τ, p.1, p.2))
      (continuousOn_const.integral_log_gaussianTail_overlap continuousOn_fst continuousOn_snd
        fun _ hp => hp) κ₀ κ₁ α₀ h₀ τ hκ₀ hα₀ hτ hε'
  obtain ⟨δp, hδp, hnear⟩ :=
    exists_abs_shcherbinaTirozzi_overlapMeans_sub_hard_le_of_large hκ₀ hα₀ hτ hb
  have hX : MemLp (fun z : ℝ => Real.sqrt Q * z) 2 γ :=
    (memLp_id_gaussianReal 2).const_mul _
  obtain ⟨δg, hδg, hgauss⟩ :=
    exists_integral_log_integral_exp_sub_log_gaussianTail_le hX τ (Real.sqrt_pos.2 hg) hε'
  refine ⟨min δp δg, lt_min hδp hδg, ?_⟩
  intro u D hconc hut hcut hu hD
  have hu0 : ∀ x, u x ≤ 0 := hconc.le_of_forall_ge_eq hut
  have hu1 : Differentiable ℝ u := by
    simpa only [iteratedDeriv_zero] using hu 0 (by omega)
  have hu2 : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hu 1 (by omega)
  have hu3 : Differentiable ℝ (deriv (deriv u)) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hu 2 (by omega)
  have hu4 : Differentiable ℝ (deriv (deriv (deriv u))) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hu 3 (by omega)
  have hD1 : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using hD 1 le_rfl (by omega)
  have hD2 : ∀ x, |deriv (deriv u) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hD 2 (by omega) (by omega)
  have hD3 : ∀ x, |deriv (deriv (deriv u)) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hD 3 (by omega) (by omega)
  have hD4 : ∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hD 4 (by omega) le_rfl
  have hbelow {d x : ℝ} (hd : min δp δg ≤ d) (hx : x ≤ τ - d) : Real.exp (u x) ≤ d := by
    have hmono := hconc.monotone_of_forall_ge_eq hut
    exact ((Real.exp_le_exp.2 (hmono (hx.trans (sub_le_sub_left hd _)))).trans hcut).trans hd
  obtain ⟨Np, hNp⟩ := hnear hconc hut (hbelow (min_le_left _ _) le_rfl)
    hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4
  obtain ⟨D', hDD', hgrow⟩ := exists_ge_neg_mul_one_add_abs_of_abs_deriv_le hu1 hD1
  have hD1' (x : ℝ) := (hD1 x).trans hDD'
  have hD2' (x : ℝ) := (hD2 x).trans hDD'
  obtain ⟨K, hK, hstep⟩ := exists_abs_shcherbinaTirozzi_logPartition_succ_sub_le κ₀ h₀ D' hκ₀
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨Ng, hNg⟩ := eventually_atTop.1 (hsqrt.eventually_ge_atTop (K / (ε / 3)))
  refine ⟨max Np Ng, ?_⟩
  intro N M κ h q₀ ρ₀ hN α hα hk0 hk1 hh hq₀ hqρ₀ hcq hcρ L
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hM : M + 1 ≤ 10 * (N + 1) := by
    have hload : α ≤ (10 : ℝ) := hα.trans (hα₀.le.trans (by norm_num))
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).1 hload
    exact_mod_cast h
  let G (d : Dis[N, M + 1]) :=
    (volume : Measure (EuclideanSpace ℝ (Fin (N + 1)))).tilted
      fun σ => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ
  let q := ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂(G d)) ^ 2 ∂law[N, M + 1]
  let ρ := ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂(G d) ∂law[N, M + 1]
  obtain ⟨hqclose, hρclose⟩ : |q - q₀| ≤ b ∧ |ρ - ρ₀| ≤ b :=
    hNp N (M + 1) κ h q₀ ρ₀ ((le_max_left _ _).trans hN) hα hk0 hk1 hh hq₀ hqρ₀ hcq hcρ
  obtain ⟨hgap', hqQ, hdist⟩ := hbox α κ h q₀ ρ₀ hα0 hα hk0 hk1 hh hq₀ hqρ₀ hcq hcρ (q, ρ)
    (by rw [Prod.dist_eq]; exact max_le hqclose hρclose)
  have htail : |logTail(τ, q, ρ) - logTail(τ, q₀, ρ₀)| ≤ ε / 3 := by
    simpa only [Real.dist_eq] using hdist
  let Slog := ∫ z, Real.log
    (∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂γ) ∂γ
  have hY : ∀ᵐ z : ℝ ∂γ, |Real.sqrt q * z| ≤ |Real.sqrt Q * z| :=
    ae_of_all _ fun z => by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg q), abs_of_nonneg (Real.sqrt_nonneg Q)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hqQ) (abs_nonneg _)
  obtain ⟨-, -, hsoft0, hsoft⟩ := hgauss hu1.continuous.measurable hu0 hut
    (fun _ hx => hbelow (min_le_right _ _) hx) (measurable_id.const_mul _) hY
    (Real.sqrt_le_sqrt hgap')
  have hsoft' : |Slog - logTail(τ, q, ρ)| ≤ ε / 3 :=
    (abs_of_nonneg hsoft0).trans_le hsoft
  have hinc : |(L (M + 1) - L M) - Slog| ≤ K / Real.sqrt ((N : ℝ) + 1) :=
    hstep N M κ h u hk0 hh hM hconc hu0 hgrow hu1 hu2 hD1' hD2'
  have hk : K / Real.sqrt ((N : ℝ) + 1) ≤ ε / 3 := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hε').1 (hNg N ((le_max_right _ _).trans hN))
  refine (abs_sub_le _ Slog _).trans ?_
  linarith [hinc.trans hk, abs_sub_le Slog (logTail(τ, q, ρ)) (logTail(τ, q₀, ρ₀))]

/-- On a short load interval, the hard free-energy increment is the upper-endpoint
log tail times the interval length, up to a uniform error proportional to that length. -/
private theorem exists_abs_sub_shcherbinaTirozziHardFunctional_sub_logTail_mul_le
    {κ₀ κ₁ α₀ h₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {κ h : ℝ}, κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
      ∀ {q ρ : ℝ → ℝ},
      (∀ a ∈ Icc 0 α₀, 0 ≤ q a ∧ q a < ρ a ∧
        HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional a κ h τ q' (ρ a))
          0 (Ici 0) (q a) ∧
        HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional a κ h τ (q a) ρ') 0 (ρ a)) →
      ∀ x ∈ Icc 0 α₀, ∀ y ∈ Icc 0 α₀, x < y → y - x ≤ δ →
        let F := fun a => shcherbinaTirozziHardFunctional a κ h τ (q a) (ρ a)
        |F y - F x - logTail(τ, q y, ρ y) * (y - x)| ≤ ε * (y - x) := by
  obtain ⟨η, hη, g, -, Q, hbox⟩ :=
    exists_forall_dist_le_of_shcherbinaTirozziHardFunctional_critical
      (f := fun p => logTail(τ, p.1, p.2))
      (continuousOn_const.integral_log_gaussianTail_overlap continuousOn_fst continuousOn_snd
        fun _ hp => hp) κ₀ κ₁ α₀ h₀ τ hκ₀ hα₀ hτ hε
  obtain ⟨δ, hδ, hmod⟩ := uniform_close_shcherbinaTirozziHardFunctional_critical
    κ₀ κ₁ α₀ h₀ τ η hκ₀ hα₀ hτ hη
  refine ⟨δ, hδ, ?_⟩
  intro κ h hk0 hk1 hh q ρ hcrit x hx y hy hxy hsize F
  let A : Set ℝ := Icc 0 α₀
  have hpair : ContinuousOn (fun a => (q a, ρ a)) A :=
    continuousOn_shcherbinaTirozziHardFunctional_critical_branch hκ₀ hα₀ hτ
      continuousOn_id continuousOn_const continuousOn_const
      (fun a ha => ⟨ha.1, ha.2, hk0, hk1, hh⟩) hcrit
  have hF : ContinuousOn F A :=
    continuousOn_id.shcherbinaTirozziHardFunctional continuousOn_const continuousOn_const
      continuousOn_const hpair.fst hpair.snd fun a ha => (hcrit a ha).2.1
  have hderiv (v : ℝ) (hv : v ∈ Ioo x y) : HasDerivAt F (logTail(τ, q v, ρ v)) v := by
    have hv' : v ∈ Ioo 0 α₀ := ⟨hx.1.trans_lt hv.1, hv.2.trans_le hy.2⟩
    refine hasDerivAt_shcherbinaTirozziHardFunctional_of_critical hv'.1 hτ ?_
    filter_upwards [Ioo_mem_nhds hv'.1 hv'.2] with a ha
    exact hcrit a (Ioo_subset_Icc_self ha)
  obtain ⟨c, hc, hsec⟩ := exists_hasDerivAt_eq_slope F (fun a => logTail(τ, q a, ρ a)) hxy
    (hF.mono (Icc_subset_Icc hx.1 hy.2)) hderiv
  have hcA : c ∈ A := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
  obtain ⟨eq', eρ'⟩ := hmod c y κ κ h h (q c) (ρ c) (q y) (ρ y)
    hcA.1 hcA.2 hy.1 hy.2 hk0 hk1 hk0 hk1 hh hh
    (by rw [abs_of_neg (sub_neg.2 hc.2)]; linarith [hc.1.le])
    (by simpa using hδ.le) (by simpa using hδ.le)
    (hcrit c hcA).1 (hcrit c hcA).2.1 (hcrit c hcA).2.2.1 (hcrit c hcA).2.2.2
    (hcrit y hy).1 (hcrit y hy).2.1 (hcrit y hy).2.2.1 (hcrit y hy).2.2.2
  obtain ⟨hqy, hqρy, hcqy, hcρy⟩ := hcrit y hy
  have hlog' := (hbox y κ h (q y) (ρ y) hy.1 hy.2 hk0 hk1 hh hqy hqρy hcqy hcρy (q c, ρ c)
    (by rw [Prod.dist_eq]; exact max_le eq' eρ')).2.2
  rw [Real.dist_eq] at hlog'
  rw [← (eq_div_iff (sub_ne_zero.2 hxy.ne')).1 hsec, ← sub_mul, abs_mul,
    abs_of_pos (sub_pos.2 hxy)]
  exact mul_le_mul_of_nonneg_right hlog' (sub_nonneg.2 hxy.le)

/-- One-row telescoping step in Theorem 3.3.2: the difference between consecutive free-energy
residuals is at most `ε / (2 (N + 1))`. -/
private theorem abs_shcherbinaTirozzi_freeEnergy_step_le
    {N m : ℕ} {κ h τ η ε : ℝ} {u : ℝ → ℝ} {q ρ : ℝ → ℝ}
    (hn : 0 < (N : ℝ) + 1) (hsize : ((N : ℝ) + 1)⁻¹ ≤ η)
    (hsoft : let L (k : ℕ) := ∫ d : Dis[N, k],
        Real.log (∫ σ, Real.exp
          (-shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ)) ∂law[N, k]
      |(L (m + 1) - L m) -
        logTail(τ, q (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)),
          ρ (((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)))| ≤ ε / 4)
    (hslope : let n : ℝ := (N : ℝ) + 1
      let a (k : ℕ) : ℝ := (k : ℝ) / n
      a m < a (m + 1) → a (m + 1) - a m ≤ η →
      |shcherbinaTirozziHardFunctional (a (m + 1)) κ h τ (q (a (m + 1))) (ρ (a (m + 1))) -
        shcherbinaTirozziHardFunctional (a m) κ h τ (q (a m)) (ρ (a m)) -
        logTail(τ, q (a (m + 1)), ρ (a (m + 1))) * (a (m + 1) - a m)| ≤
        ε / 4 * (a (m + 1) - a m)) :
    let n : ℝ := (N : ℝ) + 1
    let L (k : ℕ) := ∫ d : Dis[N, k],
      Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ)) ∂law[N, k]
    let E (k : ℕ) := n⁻¹ * L k -
      (shcherbinaTirozziHardFunctional ((k : ℝ) / n) κ h τ (q ((k : ℝ) / n)) (ρ ((k : ℝ) / n)) +
        Real.log (2 * Real.exp 1 * Real.pi) / 2)
    |E (m + 1) - E m| ≤ ε / 2 / n := by
  intro n L E
  let a (k : ℕ) : ℝ := (k : ℝ) / n
  let B := logTail(τ, q (a (m + 1)), ρ (a (m + 1)))
  have hm_lt : a m < a (m + 1) :=
    div_lt_div_of_pos_right (Nat.cast_lt.2 (Nat.lt_succ_self m)) hn
  have ha : a (m + 1) - a m = n⁻¹ := by
    simp only [a, Nat.cast_add_one, ← sub_div, add_sub_cancel_left, one_div]
  have hhard : |shcherbinaTirozziHardFunctional (a (m + 1)) κ h τ (q (a (m + 1)))
      (ρ (a (m + 1))) -
      shcherbinaTirozziHardFunctional (a m) κ h τ (q (a m)) (ρ (a m)) - B * n⁻¹| ≤
      ε / 4 * n⁻¹ := by
    have he' := hslope hm_lt (ha.trans_le hsize)
    rwa [ha] at he'
  have hs : |n⁻¹ * (L (m + 1) - L m - B)| ≤ ε / 4 * n⁻¹ := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le), mul_comm]
    exact mul_le_mul_of_nonneg_right hsoft (inv_nonneg.2 hn.le)
  have hd : E (m + 1) - E m = n⁻¹ * (L (m + 1) - L m - B) -
      (shcherbinaTirozziHardFunctional (a (m + 1)) κ h τ (q (a (m + 1))) (ρ (a (m + 1))) -
        shcherbinaTirozziHardFunctional (a m) κ h τ (q (a m)) (ρ (a m)) - B * n⁻¹) := by
    dsimp only [E, a, B]
    ring
  rw [hd]
  refine (abs_sub _ _).trans ((add_le_add hs hhard).trans_eq ?_)
  ring

/-- **Talagrand, Theorem 3.3.2, Eq. (3.127).** For a sufficiently narrow cutoff
satisfying (3.124)--(3.126), the normalized quenched log partition is uniformly
close to the hard replica-symmetric value, up to the constant `log (2 e π) / 2`. -/
theorem exists_abs_shcherbinaTirozzi_freeEnergy_sub_hard_le_of_large
    {κ₀ κ₁ α₀ h₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : ℝ → ℝ} {D : ℝ}, ConcaveOn ℝ univ u →
      (∀ x, τ ≤ x → u x = 0) → Real.exp (u (τ - δ)) ≤ δ →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ h q₀ ρ₀ : ℝ), N₀ ≤ N →
        let n : ℝ := (N : ℝ) + 1
        let α := (M : ℝ) / n
        α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → 0 ≤ q₀ → q₀ < ρ₀ →
        HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ →
        HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ →
        let ℓ (d : Dis[N, M]) :=
          Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ))
        Integrable ℓ law[N, M] ∧
          |n⁻¹ * (∫ d, ℓ d ∂law[N, M]) -
            (shcherbinaTirozziHardFunctional α κ h τ q₀ ρ₀ +
              Real.log (2 * Real.exp 1 * Real.pi) / 2)| ≤ ε := by
  have he : 0 < ε / 4 := by positivity
  obtain ⟨η, hη, hslope⟩ := exists_abs_sub_shcherbinaTirozziHardFunctional_sub_logTail_mul_le
    (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hτ he
  obtain ⟨δ, hδ, hrow⟩ := exists_abs_shcherbinaTirozzi_logPartition_succ_sub_hard_le_of_large
    (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hτ he
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge η⁻¹
  refine ⟨δ, hδ, ?_⟩
  intro u D hconc hut hcut hu hD
  have hu0 : ∀ x, u x ≤ 0 := hconc.le_of_forall_ge_eq hut
  have hu1 : Differentiable ℝ u := by
    simpa only [iteratedDeriv_zero] using hu 0 (by omega)
  have hD1 : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using hD 1 le_rfl (by omega)
  obtain ⟨N₂, hN₂⟩ := hrow hconc hut hcut hu hD
  obtain ⟨D', -, hgrow⟩ := exists_ge_neg_mul_one_add_abs_of_abs_deriv_le hu1 hD1
  refine ⟨max N₁ N₂, ?_⟩
  intro N M κ h q₀ ρ₀ hN n α hα hk0 hk1 hh hq₀ hqρ₀ hcq hcρ ℓ
  have hκ := hκ₀.trans_le hk0
  refine ⟨integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian hκ
    (fun _ => hu1.continuous.measurable) (fun _ => hu0) fun _ => hgrow, ?_⟩
  have hn : 0 < n := by dsimp only [n]; positivity
  have hsize : n⁻¹ ≤ η := by
    have hcast : (N₁ : ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
    exact inv_le_of_inv_le₀ hη (hN₁.trans (hcast.trans (le_add_of_nonneg_right zero_le_one)))
  let A : Set ℝ := Icc 0 α₀
  have hbranch (a : ℝ) (ha : a ∈ A) :
      ∃ q ρ : ℝ, 0 ≤ q ∧ q < ρ ∧
        HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional a κ h τ q' ρ) 0 (Ici 0) q ∧
        HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional a κ h τ q ρ') 0 ρ :=
    exists_shcherbinaTirozziHardFunctional_critical ha.1 (ha.2.trans_lt hα₀) hκ hτ
  choose! q ρ hcrit using hbranch
  let L (m : ℕ) := ∫ d : Dis[N, m],
    Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ)) ∂law[N, m]
  let F (a : ℝ) := shcherbinaTirozziHardFunctional a κ h τ (q a) (ρ a)
  let C := Real.log (2 * Real.exp 1 * Real.pi) / 2
  let a (m : ℕ) := (m : ℝ) / n
  let E (m : ℕ) := n⁻¹ * L m - (F (a m) + C)
  have hA (m : ℕ) (hm : m ≤ M) : a m ∈ A :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn.le,
      (div_le_div_of_nonneg_right (Nat.cast_le.2 hm) hn.le).trans hα⟩
  have ha0 : a 0 = 0 := by simp [a]
  have hzeroA : (0 : ℝ) ∈ A := ha0 ▸ hA 0 (Nat.zero_le _)
  have hzero : E 0 = 0 := by
    have h0 := inv_mul_integral_log_shcherbinaTirozzi_zero_load_eq hκ h hτ u N
      (hcrit 0 hzeroA).1 (hcrit 0 hzeroA).2.1 (hcrit 0 hzeroA).2.2.1 (hcrit 0 hzeroA).2.2.2
    change n⁻¹ * L 0 - (F (a 0) + C) = 0
    rw [ha0]
    exact sub_eq_zero.2 h0
  have hstep (m : ℕ) (hm : m + 1 ≤ M) : |E (m + 1) - E m| ≤ ε / 2 / n := by
    have hm1A := hA (m + 1) hm
    obtain ⟨hq, hqρ, hq', hρ'⟩ := hcrit _ hm1A
    exact abs_shcherbinaTirozzi_freeEnergy_step_le hn hsize
      (hN₂ N m κ h _ _ ((le_max_right _ _).trans hN) hm1A.2 hk0 hk1 hh hq hqρ hq' hρ')
      (fun hlt hle => hslope hk0 hk1 hh hcrit _ (hA m (by omega)) _ hm1A hlt hle)
  have hsum : |E M| ≤ (M : ℝ) * (ε / 2 / n) := by
    have h := dist_le_range_sum_of_dist_le (f := E) M (d := fun _ => ε / 2 / n) fun {m} hm => by
      rw [dist_comm, Real.dist_eq]
      exact hstep m hm
    simpa [Real.dist_eq, hzero] using h
  have hM : (M : ℝ) ≤ 2 * n := by
    have h : a M ≤ 2 := hα.trans hα₀.le
    simpa only [mul_comm] using (div_le_iff₀ hn).1 h
  have hbound : |E M| ≤ ε :=
    hsum.trans ((mul_le_mul_of_nonneg_right hM (by positivity)).trans_eq (by
      field_simp [hn.ne']))
  obtain ⟨eqQ, eqR⟩ := eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_zero κ h
    (hA M le_rfl).1 hτ (hcrit _ (hA M le_rfl)).1 (hcrit _ (hA M le_rfl)).2.1 hq₀ hqρ₀
    (hcrit _ (hA M le_rfl)).2.2.1 (hcrit _ (hA M le_rfl)).2.2.2 hcq hcρ
  change |n⁻¹ * L M - (shcherbinaTirozziHardFunctional (a M) κ h τ q₀ ρ₀ + C)| ≤ ε
  simpa only [E, F, eqQ, eqR] using hbound

/-- **Talagrand, Theorems 3.3.1 and 3.3.2 combined:** the unique hard critical point `(q₀, ρ₀)`
exists and the normalized quenched log partition lies within `ε` of `F(α, q₀, ρ₀) + log (2 e π) / 2`
without assuming `(q₀, ρ₀)` or `u ≤ 0` as premises. -/
theorem exists_hard_point_and_abs_shcherbinaTirozzi_freeEnergy_sub_le_of_large
    {κ₀ κ₁ α₀ h₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : ℝ → ℝ} {D : ℝ}, ConcaveOn ℝ univ u →
      (∀ x, τ ≤ x → u x = 0) → Real.exp (u (τ - δ)) ≤ δ →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ h : ℝ), N₀ ≤ N →
        let n : ℝ := (N : ℝ) + 1
        let α := (M : ℝ) / n
        α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
        let crit (q ρ : ℝ) := 0 ≤ q ∧ q < ρ ∧
          HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ) 0
            (Ici 0) q ∧
          HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q ρ') 0 ρ
        let ℓ (d : Dis[N, M]) :=
          Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ))
        ∃ q₀ ρ₀ : ℝ, crit q₀ ρ₀ ∧ (∀ q ρ, crit q ρ → q = q₀ ∧ ρ = ρ₀) ∧
          Integrable ℓ law[N, M] ∧
          |n⁻¹ * (∫ d, ℓ d ∂law[N, M]) -
            (shcherbinaTirozziHardFunctional α κ h τ q₀ ρ₀ +
              Real.log (2 * Real.exp 1 * Real.pi) / 2)| ≤ ε := by
  obtain ⟨δ, hδ, H⟩ := exists_abs_shcherbinaTirozzi_freeEnergy_sub_hard_le_of_large
    (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hτ hε
  refine ⟨δ, hδ, ?_⟩
  intro u D hc hut hcut hu hD
  obtain ⟨N₀, H'⟩ := H hc hut hcut hu hD
  refine ⟨N₀, ?_⟩
  intro N M κ h hN n α ha hk0 hk1 hh crit ℓ
  have hα0 : 0 ≤ α := by dsimp only [α, n]; positivity
  obtain ⟨q₀, ρ₀, hq, hqρ, hcq, hcρ⟩ := exists_shcherbinaTirozziHardFunctional_critical hα0
    (ha.trans_lt hα₀) (hκ₀.trans_le hk0) hτ
  refine ⟨q₀, ρ₀, ⟨hq, hqρ, hcq, hcρ⟩, fun q ρ hc' => ?_,
    H' N M κ h q₀ ρ₀ hN ha hk0 hk1 hh hq hqρ hcq hcρ⟩
  exact eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_zero κ h hα0 hτ hc'.1 hc'.2.1
    hq hqρ hc'.2.2.1 hc'.2.2.2 hcq hcρ

/-- Smooth cutoffs approaching the hard constraint attain the free-energy estimate.
For each tolerance all sufficiently narrow cutoffs in the family work, each with its own
minimum size. The approximation is uniform over loads and parameters in the prescribed box. -/
theorem exists_smoothCutoff_tendsto_indicator_and_freeEnergy_sub_hard_le
    {κ₀ κ₁ α₀ h₀ τ : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) :
    ∃ u : ℕ → ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (u j) ∧ ConcaveOn ℝ univ (u j) ∧ ∀ x, u j x ≤ 0) ∧
      (∀ x, Tendsto (fun j => Real.exp (u j x)) atTop (𝓝 (if τ ≤ x then 1 else 0))) ∧
      ∀ ε > 0, ∀ᶠ (j : ℕ) in atTop, ∀ᶠ (N : ℕ) in atTop,
        ∀ (M : ℕ) (κ h q₀ ρ₀ : ℝ),
        let n : ℝ := (N : ℝ) + 1
        let α := (M : ℝ) / n
        α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → 0 ≤ q₀ → q₀ < ρ₀ →
        HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ →
        HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ →
        let L := ∫ d : Dis[N, M],
          Real.log (∫ σ, Real.exp
            (-shcherbinaTirozziHamiltonian κ h (fun _ => u j) d.1 d.2 σ)) ∂law[N, M]
        |n⁻¹ * L - (shcherbinaTirozziHardFunctional α κ h τ q₀ ρ₀ +
          Real.log (2 * Real.exp 1 * Real.pi) / 2)| ≤ ε := by
  let d (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have hd0 (j : ℕ) : 0 < d j := by dsimp only [d]; positivity
  have hdt : Tendsto d atTop (𝓝 0) := by
    simpa only [d, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcut (j : ℕ) := exists_contDiff_concaveOn_nonpos_eq_zero_of_ge τ (hd0 j) 4
  choose u D hs hc hu0 huτ hlow hD0 hD using hcut
  have hbelow {j : ℕ} {x : ℝ} (hx : x ≤ τ - d j) : Real.exp (u j x) ≤ d j :=
    (Real.exp_le_exp.2 ((hc j).monotone_of_forall_ge_eq (huτ j) hx)).trans (hlow j)
  refine ⟨u, fun j => ⟨hs j, hc j, hu0 j⟩, ?_, ?_⟩
  · intro x
    by_cases hx : τ ≤ x
    · simp only [ite_eq_left hx, show ∀ j, u j x = 0 from fun j => huτ j x hx, Real.exp_zero]
      exact tendsto_const_nhds
    · rw [ite_eq_right hx]
      refine squeeze_zero' (Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_ hdt
      filter_upwards [hdt.eventually (gt_mem_nhds (sub_pos.2 (lt_of_not_ge hx)))] with j hj
      exact hbelow (le_sub_comm.1 hj.le)
  intro ε hε
  obtain ⟨δ, hδ, hest⟩ := exists_abs_shcherbinaTirozzi_freeEnergy_sub_hard_le_of_large
    (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hτ hε
  filter_upwards [hdt.eventually (gt_mem_nhds hδ)] with j hj
  have hj' : d j ≤ δ := hj.le
  have hpoint : Real.exp (u j (τ - δ)) ≤ δ := (hbelow (sub_le_sub_left hj' _)).trans hj'
  have hdiff (k : ℕ) (hk : k < 4) : Differentiable ℝ (iteratedDeriv k (u j)) :=
    (contDiff_infty.1 (hs j) 4).differentiable_iteratedDeriv k (by exact_mod_cast hk)
  obtain ⟨N₀, hN₀⟩ := hest (hc j) (huτ j) hpoint hdiff (hD j)
  refine eventually_atTop.2 ⟨N₀, ?_⟩
  intro N hN M κ h q₀ ρ₀ n α ha hk0 hk1 hh hq hqρ hqc hρc L
  exact (hN₀ N M κ h q₀ ρ₀ hN ha hk0 hk1 hh hq hqρ hqc hρc).2

/-- **Limsup form of Talagrand (3.128).** Along any growing sequence of systems whose loads tend to
`α < 2`, the limsup of the normalized quenched free energy tends to the hard critical value as
the smooth cutoff approaches the indicator. -/
theorem exists_smoothCutoff_tendsto_limsup_freeEnergy
    {ι : Type*} {l : Filter ι} [l.NeBot] {N M : ι → ℕ} (hN : Tendsto N l atTop)
    {α κ h τ : ℝ} (hα : α < 2) (hκ : 0 < κ) (hτ : 0 ≤ τ)
    (hload : Tendsto (fun i => (M i : ℝ) / ((N i : ℝ) + 1)) l (𝓝 α)) :
    ∃ (u : ℕ → ℝ → ℝ) (q₀ ρ₀ : ℝ),
      (∀ j, ContDiff ℝ ∞ (u j) ∧ ConcaveOn ℝ univ (u j) ∧ ∀ x, u j x ≤ 0) ∧
      (∀ x, Tendsto (fun j => Real.exp (u j x)) atTop (𝓝 (if τ ≤ x then 1 else 0))) ∧
      0 ≤ q₀ ∧ q₀ < ρ₀ ∧
      HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ ∧
      HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ ∧
      let f (j : ℕ) (i : ι) := ((N i : ℝ) + 1)⁻¹ * ∫ d : Dis[N i, M i],
        Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h (fun _ => u j) d.1 d.2 σ))
          ∂law[N i, M i]
      Tendsto (fun j => limsup (f j) l) atTop
        (𝓝 (shcherbinaTirozziHardFunctional α κ h τ q₀ ρ₀ +
            Real.log (2 * Real.exp 1 * Real.pi) / 2)) := by
  let a (i : ι) := (M i : ℝ) / ((N i : ℝ) + 1)
  have ha (i : ι) : 0 ≤ a i := by dsimp only [a]; positivity
  have hα₀ : 0 ≤ α := ge_of_tendsto hload (Eventually.of_forall ha)
  let A := (α + 2) / 2
  have hA : A < 2 := by dsimp [A]; linarith
  have hαA : α < A := by dsimp [A]; linarith
  let S := Icc 0 A
  have hαS : α ∈ S := ⟨hα₀, hαA.le⟩
  have hmem : ∀ᶠ i in l, a i ∈ S :=
    (hload.eventually (Iio_mem_nhds hαA)).mono fun i hi => ⟨ha i, hi.le⟩
  have hbranch (a : ℝ) (ha : a ∈ S) :
      ∃ q ρ : ℝ, 0 ≤ q ∧ q < ρ ∧
        HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional a κ h τ q' ρ) 0 (Ici 0) q ∧
        HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional a κ h τ q ρ') 0 ρ :=
    exists_shcherbinaTirozziHardFunctional_critical ha.1 (ha.2.trans_lt hA) hκ hτ
  choose! q ρ hcrit using hbranch
  have hc := continuousOn_shcherbinaTirozziHardFunctional_critical_branch
    (s := S) (κ₀ := κ) (κ₁ := κ) (α₀ := A) (h₀ := |h|) (τ := τ)
    hκ hA hτ continuousOn_id continuousOn_const continuousOn_const
    (fun _ hi => ⟨hi.1, hi.2, le_rfl, le_rfl, le_rfl⟩) hcrit
  let F (b : ℝ) := shcherbinaTirozziHardFunctional b κ h τ (q b) (ρ b) +
    Real.log (2 * Real.exp 1 * Real.pi) / 2
  have hF : ContinuousOn F S := by
    exact (ContinuousOn.shcherbinaTirozziHardFunctional continuousOn_id continuousOn_const
      continuousOn_const continuousOn_const hc.fst hc.snd
      (fun b hb => (hcrit b hb).2.1)).add_const _
  have hFload : Tendsto (fun i => F (a i)) l (𝓝 (F α)) :=
    (hF α hαS).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hload, hmem⟩)
  obtain ⟨u, hu, hpoint, hbound⟩ :=
    exists_smoothCutoff_tendsto_indicator_and_freeEnergy_sub_hard_le
      (κ₁ := κ) (h₀ := |h|) hκ hA hτ
  have hq := hcrit α hαS
  refine ⟨u, q α, ρ α, hu, hpoint, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, ?_⟩
  intro f
  change Tendsto (fun j => limsup (f j) l) atTop (𝓝 (F α))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hbound (ε / 4) (by positivity)] with j hj
  have hnear : ∀ᶠ i in l, |F (a i) - F α| ≤ ε / 4 := by
    simpa only [Metric.mem_closedBall, Real.dist_eq] using
      hFload.eventually (Metric.closedBall_mem_nhds _ (show 0 < ε / 4 by positivity))
  have hb : ∀ᶠ i in l, |f j i - F α| ≤ ε / 2 := by
    filter_upwards [hN.eventually hj, hmem, hnear] with i hit hi hnear'
    obtain ⟨hq, hqρ, hcq, hcρ⟩ := hcrit (a i) hi
    have hh := hit (M i) κ h (q (a i)) (ρ (a i)) hi.2 le_rfl le_rfl le_rfl hq hqρ hcq hcρ
    have he : |f j i - F (a i)| ≤ ε / 4 := hh
    exact (abs_sub_le (f j i) (F (a i)) (F α)).trans (by linarith [he, hnear'])
  have hu' : ∀ᶠ i in l, f j i ≤ F α + ε / 2 :=
    hb.mono fun _ hi => by linarith [(abs_le.mp hi).2]
  have hl' : ∀ᶠ i in l, F α - ε / 2 ≤ f j i :=
    hb.mono fun _ hi => by linarith [(abs_le.mp hi).1]
  have hupper : limsup (f j) l ≤ F α + ε / 2 :=
    limsup_le_of_le (IsCoboundedUnder.of_frequently_ge hl'.frequently) hu'
  have hlower : F α - ε / 2 ≤ limsup (f j) l :=
    le_limsup_of_frequently_le hl'.frequently (isBoundedUnder_of_eventually_le hu')
  rw [Real.dist_eq]
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt (half_lt_self hε)

end SpinGlasses
