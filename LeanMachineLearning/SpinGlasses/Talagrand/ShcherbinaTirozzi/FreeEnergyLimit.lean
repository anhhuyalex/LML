/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
import LeanMachineLearning.ForMathlib.Analysis.Convex.SmoothCutoff
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.IncrementSum
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Analysis.SpecificLimits.InvNat
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.LogTailApproximation
import LeanMachineLearning.ForMathlib.Topology.Order.IteratedLimsup
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSEquations
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSFreeEnergyEnvelope

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyIncrementBounds
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintExistence
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.Convexity
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintUniqueness
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.OverlapNotation
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyIncrement
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintBoundary
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.HardConstraintStability

/-! # The Shcherbina--Tirozzi model: comparison with hard-constraint free energy -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff SpinGlasses.DisorderNotation

namespace SpinGlasses

open scoped ConstraintOverlaps

local notation "γ" => gaussianReal 0 1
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
      ∃ N₀ : ℕ, ∀ (N M : ℕ) {α κ h q₀ ρ₀ : ℝ}, N₀ ≤ N → α = ((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) →
        α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → 0 ≤ q₀ → q₀ < ρ₀ →
        HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ →
        HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ →
        |((∫ d : Dis[N + 1, M + 1], logZ[κ, h, fun _ => u, d] ∂law[N + 1, M + 1]) -
          ∫ d : Dis[N + 1, M], logZ[κ, h, fun _ => u, d] ∂law[N + 1, M]) - logTail(τ, q₀, ρ₀)| ≤
            ε := by
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨b, hb, g, hg, Q, hbox⟩ :=
    exists_forall_dist_le_of_shcherbinaTirozziHardFunctional_critical
      (f := fun p => logTail(τ, p.1, p.2))
      (continuousOn_const.integral_log_gaussianTail_overlap continuousOn_fst continuousOn_snd
        fun _ hp => hp) κ₀ κ₁ α₀ h₀ τ hκ₀ hα₀ hτ hε'
  obtain ⟨δp, hδp, hnear⟩ :=
    exists_abs_shcherbinaTirozzi_overlapMeans_sub_hard_le_of_large hκ₀ hα₀ hτ hb
  obtain ⟨δg, hδg, hgauss⟩ :=
    exists_abs_integral_log_integral_exp_overlap_sub_log_gaussianTail_le τ Q hg hε'
  refine ⟨min δp δg, lt_min hδp hδg, fun {u D} hconc hut hcut hu hD => ?_⟩
  have hu0 : ∀ x, u x ≤ 0 := hconc.le_of_forall_ge_eq hut
  obtain ⟨⟨hu1, hu2, hu3, hu4⟩, hD1, hD2, hD3, hD4⟩ :=
    differentiable_and_norm_deriv_le_of_iteratedDeriv_four hu hD
  have hbelow {d x : ℝ} (hd : min δp δg ≤ d) (hx : x ≤ τ - d) : Real.exp (u x) ≤ d :=
    ((Real.exp_le_exp.2 (hconc.monotone_of_forall_ge_eq hut
      (hx.trans (sub_le_sub_left hd _)))).trans hcut).trans hd
  obtain ⟨Np, hNp⟩ := hnear hconc hut (hbelow (min_le_left _ _) le_rfl)
    hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4
  obtain ⟨D', hDD', hgrow⟩ := exists_ge_neg_mul_one_add_abs_of_abs_deriv_le hu1 hD1
  obtain ⟨K, -, hstep⟩ := exists_abs_shcherbinaTirozzi_logPartition_succ_sub_le κ₀ h₀ D' hκ₀
  obtain ⟨Ng, hNg⟩ := eventually_atTop.1
    ((tendsto_const_div_sqrt_natCast_add K 1).eventually_le_const hε')
  refine ⟨max Np Ng, fun N M α κ h q₀ ρ₀ hN hαd hα hk0 hk1 hh hq₀ hqρ₀ hcq hcρ => ?_⟩
  have hM : M + 1 ≤ 10 * (N + 1) := by
    have h := (div_le_iff₀ (by positivity)).1 (hαd ▸ hα.trans (hα₀.le.trans (by norm_num :
      (2 : ℝ) ≤ 10)))
    exact_mod_cast h
  -- the overlaps `q` and `ρ` of the system with the new constraint
  obtain ⟨q, hqd⟩ : ∃ q, q = ∫ d, ((N : ℝ) + 1)⁻¹ *
      ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2 ∂law[N + 1, M + 1] := ⟨_, rfl⟩
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d]
      ∂law[N + 1, M + 1] := ⟨_, rfl⟩
  obtain ⟨hq, hρ⟩ := hNp N (M + 1) ((le_max_left _ _).trans hN) hαd hα hk0 hk1 hh hq₀ hqρ₀ hcq hcρ
    hρd hqd
  obtain ⟨hgap, hqQ, htail⟩ := hbox α κ h q₀ ρ₀ (hαd ▸ by positivity) hα hk0 hk1 hh hq₀ hqρ₀ hcq hcρ
    (q, ρ) (max_le hq hρ)
  have hinc := (hstep N M κ h u hk0 hh hM hconc hu0 hgrow hu1 hu2 (fun x => (hD1 x).trans hDD')
    (fun x => (hD2 x).trans hDD') hρd hqd).trans (hNg N ((le_max_right _ _).trans hN))
  have hsoft := hgauss hu1.continuous.measurable hu0 hut
    (fun _ hx => hbelow (min_le_right _ _) hx) hqQ hgap
  rw [← Real.dist_eq] at hinc hsoft ⊢
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add_three hinc hsoft htail).trans_eq (add_thirds ε))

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
      ∀ {F : ℝ → ℝ}, (F = fun a => shcherbinaTirozziHardFunctional a κ h τ (q a) (ρ a)) →
      ∀ x ∈ Icc 0 α₀, ∀ y ∈ Icc 0 α₀, x < y → y - x ≤ δ →
        |F y - F x - logTail(τ, q y, ρ y) * (y - x)| ≤ ε * (y - x) := by
  obtain ⟨η, hη, g, -, Q, hbox⟩ :=
    exists_forall_dist_le_of_shcherbinaTirozziHardFunctional_critical
      (f := fun p => logTail(τ, p.1, p.2))
      (continuousOn_const.integral_log_gaussianTail_overlap continuousOn_fst continuousOn_snd
        fun _ hp => hp) κ₀ κ₁ α₀ h₀ τ hκ₀ hα₀ hτ hε
  obtain ⟨δ, hδ, hmod⟩ := uniform_close_shcherbinaTirozziHardFunctional_critical
    κ₀ κ₁ α₀ h₀ τ η hκ₀ hα₀ hτ hη
  refine ⟨δ, hδ, ?_⟩
  intro κ h hk0 hk1 hh q ρ hcrit F hFd x hx y hy hxy hsize
  let A : Set ℝ := Icc 0 α₀
  have hpair : ContinuousOn (fun a => (q a, ρ a)) A :=
    continuousOn_shcherbinaTirozziHardFunctional_critical_branch hκ₀ hα₀ hτ
      continuousOn_id continuousOn_const continuousOn_const
      (fun a ha => ⟨ha.1, ha.2, hk0, hk1, hh⟩) hcrit
  have hF : ContinuousOn F A :=
    hFd ▸ continuousOn_id.shcherbinaTirozziHardFunctional continuousOn_const continuousOn_const
      continuousOn_const hpair.fst hpair.snd fun a ha => (hcrit a ha).2.1
  have hderiv (v : ℝ) (hv : v ∈ Ioo x y) : HasDerivAt F (logTail(τ, q v, ρ v)) v := by
    rw [hFd]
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

/-- **Talagrand, Theorem 3.3.2, Eq. (3.127).** For a sufficiently narrow cutoff
satisfying (3.124)--(3.126), the normalized quenched log partition is uniformly
close to the hard replica-symmetric value, up to the constant `log (2 e π) / 2`. -/
theorem exists_abs_shcherbinaTirozzi_freeEnergy_sub_hard_le_of_large
    {κ₀ κ₁ α₀ h₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : ℝ → ℝ} {D : ℝ}, ConcaveOn ℝ univ u →
      (∀ x, τ ≤ x → u x = 0) → Real.exp (u (τ - δ)) ≤ δ →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      ∃ N₀ : ℕ, ∀ (N M : ℕ) {α κ h q₀ ρ₀ : ℝ}, N₀ ≤ N → α = (M : ℝ) / ((N : ℝ) + 1) →
        α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → 0 ≤ q₀ → q₀ < ρ₀ →
        HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ →
        HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ →
        Integrable (fun d : Dis[N + 1, M] => logZ[κ, h, fun _ => u, d]) law[N + 1, M] ∧
          |((N : ℝ) + 1)⁻¹ * (∫ d : Dis[N + 1, M], logZ[κ, h, fun _ => u, d] ∂law[N + 1, M]) -
            (shcherbinaTirozziHardFunctional α κ h τ q₀ ρ₀ +
              Real.log (2 * Real.exp 1 * Real.pi) / 2)| ≤ ε := by
  obtain ⟨η, hη, hslope⟩ := exists_abs_sub_shcherbinaTirozziHardFunctional_sub_logTail_mul_le
    (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hτ (ε := ε / 4) (by positivity)
  obtain ⟨δ, hδ, hrow⟩ := exists_abs_shcherbinaTirozzi_logPartition_succ_sub_hard_le_of_large
    (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hτ (ε := ε / 4) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge η⁻¹
  refine ⟨δ, hδ, fun {u D} hconc hut hcut hu hD => ?_⟩
  obtain ⟨⟨hu1, -⟩, hD1, -⟩ := differentiable_and_norm_deriv_le_of_iteratedDeriv_four hu hD
  obtain ⟨N₂, hN₂⟩ := hrow hconc hut hcut hu hD
  obtain ⟨D', -, hgrow⟩ := exists_ge_neg_mul_one_add_abs_of_abs_deriv_le hu1 hD1
  refine ⟨max N₁ N₂, ?_⟩
  rintro N M _ κ h q₀ ρ₀ hN rfl hα hk0 hk1 hh hq₀ hqρ₀ hcq hcρ
  have hκ := hκ₀.trans_le hk0
  refine ⟨integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian hκ
    (fun _ => hu1.continuous.measurable) (fun _ => hconc.le_of_forall_ge_eq hut)
    fun _ => hgrow, ?_⟩
  have hn : 0 < (N : ℝ) + 1 := by positivity
  have hsize : ((N : ℝ) + 1)⁻¹ ≤ η := inv_le_of_inv_le₀ hη (hN₁.trans
    ((Nat.cast_le.2 ((le_max_left _ _).trans hN)).trans (le_add_of_nonneg_right zero_le_one)))
  obtain ⟨q, ρ, -, hcrit⟩ :=
    exists_continuousOn_shcherbinaTirozziHardFunctional_critical_branch h hα₀ hκ hτ
  -- compare the increments at the loads `a m = m / (N + 1)`, `m ≤ M`
  let a (m : ℕ) := (m : ℝ) / ((N : ℝ) + 1)
  have hA {m : ℕ} (hm : m ≤ M) : a m ∈ Icc 0 α₀ :=
    ⟨by positivity, (div_le_div_of_nonneg_right (Nat.cast_le.2 hm) hn.le).trans hα⟩
  have ha (m : ℕ) : a (m + 1) - a m = ((N : ℝ) + 1)⁻¹ := by
    simp only [a, Nat.cast_add_one, ← sub_div, add_sub_cancel_left, one_div]
  have ha0 : a 0 = 0 := by simp [a]
  obtain ⟨hq0, hqρ0, hcq0, hcρ0⟩ := ha0 ▸ hcrit _ (hA M.zero_le)
  have hzero := inv_mul_integral_log_shcherbinaTirozzi_zero_load_eq hκ h hτ u N hq0 hqρ0 hcq0 hcρ0
  have hsum := norm_sub_le_mul_of_norm_increment_sub_le (M := M)
    (p := fun m => ((N : ℝ) + 1)⁻¹ * ∫ d : Dis[N + 1, m], logZ[κ, h, fun _ => u, d] ∂law[N + 1, m])
    (F := fun m => shcherbinaTirozziHardFunctional (a m) κ h τ (q (a m)) (ρ (a m)) +
      Real.log (2 * Real.exp 1 * Real.pi) / 2)
    (I := fun m => ((N : ℝ) + 1)⁻¹ * logTail(τ, q (a (m + 1)), ρ (a (m + 1))))
    (a := ((N : ℝ) + 1)⁻¹ * (ε / 4)) (b := ε / 4 * ((N : ℝ) + 1)⁻¹)
    (by simpa only [ha0] using hzero)
    (fun m hm => by
      obtain ⟨hq, hqρ, hq', hρ'⟩ := hcrit _ (hA (Nat.succ_le_of_lt hm))
      rw [← mul_sub, ← mul_sub, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hn.le)]
      exact mul_le_mul_of_nonneg_left (hN₂ N m ((le_max_right _ _).trans hN) rfl
        (hA (Nat.succ_le_of_lt hm)).2 hk0 hk1 hh hq hqρ hq' hρ') (inv_nonneg.2 hn.le))
    fun m hm => by
      rw [add_sub_add_right_eq_sub, mul_comm (_)⁻¹, ← ha m]
      exact hslope hk0 hk1 hh hcrit rfl _ (hA hm.le) _ (hA (Nat.succ_le_of_lt hm))
        (sub_pos.1 (ha m ▸ inv_pos.2 hn)) ((ha m).trans_le hsize)
  obtain ⟨hq, hqρ, hcq', hcρ'⟩ := hcrit _ (hA le_rfl)
  obtain ⟨rfl, rfl⟩ := eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_zero κ h
    (hA le_rfl).1 hτ hq hqρ hq₀ hqρ₀ hcq' hcρ' hcq hcρ
  refine hsum.trans (le_of_eq_of_le (b := a M * (ε / 2)) (by simp only [a]; ring) ?_)
  exact (le_div_iff₀ (half_pos hε)).1 ((hα.trans hα₀.le).trans_eq (by field_simp))

/-- **Talagrand, Theorems 3.3.1 and 3.3.2 combined:** the unique hard critical point `(q₀, ρ₀)`
exists and the normalized quenched log partition lies within `ε` of `F(α, q₀, ρ₀) + log (2 e π) / 2`
without assuming `(q₀, ρ₀)` or `u ≤ 0` as premises. -/
theorem exists_hard_point_and_abs_shcherbinaTirozzi_freeEnergy_sub_le_of_large
    {κ₀ κ₁ α₀ h₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : ℝ → ℝ} {D : ℝ}, ConcaveOn ℝ univ u →
      (∀ x, τ ≤ x → u x = 0) → Real.exp (u (τ - δ)) ≤ δ →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      ∃ N₀ : ℕ, ∀ (N M : ℕ) {α κ h : ℝ}, N₀ ≤ N → α = (M : ℝ) / ((N : ℝ) + 1) →
        α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ →
        ∃ q₀ ρ₀ : ℝ, 0 ≤ q₀ ∧ q₀ < ρ₀ ∧
          HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ ∧
          HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ ∧
          (∀ q ρ, 0 ≤ q → q < ρ →
            HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ) 0 (Ici 0) q →
            HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q ρ') 0 ρ →
            q = q₀ ∧ ρ = ρ₀) ∧
          Integrable (fun d : Dis[N + 1, M] => logZ[κ, h, fun _ => u, d]) law[N + 1, M] ∧
          |((N : ℝ) + 1)⁻¹ * (∫ d : Dis[N + 1, M], logZ[κ, h, fun _ => u, d] ∂law[N + 1, M]) -
            (shcherbinaTirozziHardFunctional α κ h τ q₀ ρ₀ +
              Real.log (2 * Real.exp 1 * Real.pi) / 2)| ≤ ε := by
  obtain ⟨δ, hδ, H⟩ := exists_abs_shcherbinaTirozzi_freeEnergy_sub_hard_le_of_large
    (κ₁ := κ₁) (h₀ := h₀) hκ₀ hα₀ hτ hε
  refine ⟨δ, hδ, fun {u D} hc hut hcut hu hD => ?_⟩
  obtain ⟨N₀, H'⟩ := H hc hut hcut hu hD
  refine ⟨N₀, fun N M α κ h hN hαd ha hk0 hk1 hh => ?_⟩
  have hα0 : 0 ≤ α := hαd ▸ by positivity
  obtain ⟨q₀, ρ₀, hq, hqρ, hcq, hcρ⟩ := exists_shcherbinaTirozziHardFunctional_critical hα0
    (ha.trans_lt hα₀) (hκ₀.trans_le hk0) hτ
  exact ⟨q₀, ρ₀, hq, hqρ, hcq, hcρ, fun q ρ hq' hqρ' hcq' hcρ' =>
    eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_zero κ h hα0 hτ hq' hqρ'
      hq hqρ hcq' hcρ' hcq hcρ, H' N M hN hαd ha hk0 hk1 hh hq hqρ hcq hcρ⟩

/-- Smooth cutoffs approaching the hard constraint attain the free-energy estimate.
For each tolerance all sufficiently narrow cutoffs in the family work, each with its own
minimum size. The approximation is uniform over loads and parameters in the prescribed box. -/
theorem exists_smoothCutoff_tendsto_indicator_and_freeEnergy_sub_hard_le
    {κ₀ κ₁ α₀ h₀ τ : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) :
    ∃ u : ℕ → ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (u j) ∧ ConcaveOn ℝ univ (u j) ∧ ∀ x, u j x ≤ 0) ∧
      (∀ x, Tendsto (fun j => Real.exp (u j x)) atTop (𝓝 (if τ ≤ x then 1 else 0))) ∧
      ∀ ε > 0, ∀ᶠ (j : ℕ) in atTop, ∀ᶠ (N : ℕ) in atTop,
        ∀ (M : ℕ) {α κ h q₀ ρ₀ : ℝ}, α = (M : ℝ) / ((N : ℝ) + 1) →
        α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → 0 ≤ q₀ → q₀ < ρ₀ →
        HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ →
        HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ →
        |((N : ℝ) + 1)⁻¹ * (∫ d : Dis[N + 1, M], logZ[κ, h, fun _ => u j, d] ∂law[N + 1, M]) -
            (shcherbinaTirozziHardFunctional α κ h τ q₀ ρ₀ +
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
  exact fun N hN M α κ h q₀ ρ₀ hα ha hk0 hk1 hh hq hqρ hqc hρc =>
    (hN₀ N M hN hα ha hk0 hk1 hh hq hqρ hqc hρc).2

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
      Tendsto (fun j => limsup (fun i => ((N i : ℝ) + 1)⁻¹ *
          ∫ d : Dis[N i + 1, M i], logZ[κ, h, fun _ => u j, d] ∂law[N i + 1, M i]) l) atTop
        (𝓝 (shcherbinaTirozziHardFunctional α κ h τ q₀ ρ₀ +
            Real.log (2 * Real.exp 1 * Real.pi) / 2)) := by
  let a (i : ι) := (M i : ℝ) / ((N i : ℝ) + 1)
  have ha (i : ι) : 0 ≤ a i := by positivity
  -- a load `A < 2` that is eventually an upper bound
  obtain ⟨A, hαA, hA⟩ := exists_between hα
  have hαS : α ∈ Icc 0 A := ⟨ge_of_tendsto hload (Eventually.of_forall ha), hαA.le⟩
  have hmem : ∀ᶠ i in l, a i ∈ Icc 0 A :=
    (hload.eventually (Iio_mem_nhds hαA)).mono fun i hi => ⟨ha i, hi.le⟩
  obtain ⟨q, ρ, hc, hcrit⟩ :=
    exists_continuousOn_shcherbinaTirozziHardFunctional_critical_branch h hA hκ hτ
  let F (b : ℝ) := shcherbinaTirozziHardFunctional b κ h τ (q b) (ρ b) +
    Real.log (2 * Real.exp 1 * Real.pi) / 2
  have hF : ContinuousOn F (Icc 0 A) :=
    (continuousOn_id.shcherbinaTirozziHardFunctional continuousOn_const continuousOn_const
      continuousOn_const hc.fst hc.snd fun b hb => (hcrit b hb).2.1).add_const _
  have hFload : Tendsto (fun i => F (a i)) l (𝓝 (F α)) :=
    (hF α hαS).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hload, hmem⟩)
  obtain ⟨u, hu, hpoint, hbound⟩ :=
    exists_smoothCutoff_tendsto_indicator_and_freeEnergy_sub_hard_le
      (κ₁ := κ) (h₀ := |h|) hκ hA hτ
  obtain ⟨hq, hqρ, hcq, hcρ⟩ := hcrit α hαS
  refine ⟨u, q α, ρ α, hu, hpoint, hq, hqρ, hcq, hcρ,
    Tendsto.limsup_curry (Metric.tendsto_nhds.2 fun ε hε => eventually_curry_iff.2 ?_)⟩
  filter_upwards [hbound (ε / 2) (half_pos hε)] with j hj
  filter_upwards [hN.eventually hj, hmem, Metric.tendsto_nhds.1 hFload _ (half_pos hε)]
    with i hi hiA hnear
  obtain ⟨hq, hqρ, hcq, hcρ⟩ := hcrit (a i) hiA
  exact (dist_triangle _ (F (a i)) _).trans_lt ((add_lt_add_of_le_of_lt
    (hi (M i) rfl hiA.2 le_rfl le_rfl le_rfl hq hqρ hcq hcρ) hnear).trans_eq (add_halves ε))

end SpinGlasses
