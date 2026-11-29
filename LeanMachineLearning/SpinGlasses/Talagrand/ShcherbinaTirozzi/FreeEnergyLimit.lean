/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Convex.SmoothCutoff
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogTailApproximation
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

private theorem continuousOn_integral_log_gaussianTail_overlap (τ : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => logTail(τ, p.1, p.2)) {p | p.1 < p.2} := by
  intro p hp
  have hg : Real.sqrt (p.2 - p.1) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hp)).ne'
  have hc : ContinuousAt (fun w : ℝ × ℝ =>
      (τ / Real.sqrt (w.2 - w.1), -Real.sqrt w.1 / Real.sqrt (w.2 - w.1))) p := by
    apply ContinuousAt.prodMk
    · exact ContinuousAt.div continuousAt_const (by fun_prop) hg
    · exact ContinuousAt.div (by fun_prop) (by fun_prop) hg
  have h := ((continuous_integral_log_measureReal_gaussianReal_Ici_affine
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2)).continuousAt.comp hc).continuousWithinAt
      (s := {w : ℝ × ℝ | w.1 < w.2})
  simpa only [Function.comp_def, id_eq, sub_eq_add_neg, add_div, div_mul_eq_mul_div, neg_mul,
    neg_div] using h

/-- The hard Gaussian log average is uniformly continuous on any bounded overlap
box whose gaps are bounded below by a positive number. -/
private theorem uniformContinuousOn_integral_log_gaussianTail_overlap (τ Q a : ℝ) (ha : 0 < a) :
    UniformContinuousOn (fun p : ℝ × ℝ => logTail(τ, p.1, p.2))
      ((Icc 0 Q ×ˢ Icc 0 Q) ∩ {p | a ≤ p.2 - p.1}) := by
  apply IsCompact.uniformContinuousOn_of_continuous
  · exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_snd.sub continuous_fst))
  · exact (continuousOn_integral_log_gaussianTail_overlap τ).mono
      (fun p hp => sub_pos.1 (ha.trans_le hp.2))

/-- The expected log-partition increment for a sufficiently narrow cutoff is uniformly
close to the hard Gaussian log tail at the critical point for the load after adding the row. -/
theorem exists_abs_shcherbinaTirozzi_logPartition_succ_sub_hard_le_of_large
    {κ₀ κ₁ α₀ h₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : ℝ → ℝ} {D : ℝ}, ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) →
      (∀ x, τ ≤ x → u x = 0) → Real.exp (u (τ - δ)) ≤ δ →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      Differentiable ℝ (deriv (deriv u)) → Differentiable ℝ (deriv (deriv (deriv u))) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv u)) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D) →
      ∃ N₀ : ℕ, ∀ (N M : ℕ) (κ h q₀ ρ₀ : ℝ), N₀ ≤ N →
        let α := ((M + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)
        α ≤ α₀ → κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → 0 ≤ q₀ → q₀ < ρ₀ →
        HasDerivWithinAt (fun q' => shcherbinaTirozziHardFunctional α κ h τ q' ρ₀) 0 (Ici 0) q₀ →
        HasDerivAt (fun ρ' => shcherbinaTirozziHardFunctional α κ h τ q₀ ρ') 0 ρ₀ →
        let L (m : ℕ) := ∫ d : Dis[N, m],
          Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) ∂law[N, m]
        |(L (M + 1) - L M) - logTail(τ, q₀, ρ₀)| ≤ ε := by
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨C, hC⟩ := exists_bound_of_shcherbinaTirozziHardFunctional_critical κ₀ κ₁ α₀ h₀ τ
    hκ₀ hα₀ hτ
  let Q := max C 1 + 1
  let a := (max C 1)⁻¹ / 2
  have ha : 0 < a := half_pos (inv_pos.2 (one_pos.trans_le (le_max_right _ _)))
  let S : Set (ℝ × ℝ) := (Icc 0 Q ×ˢ Icc 0 Q) ∩ {p | a ≤ p.2 - p.1}
  obtain ⟨η, hη, hlog⟩ := Metric.uniformContinuousOn_iff_le.1
    (uniformContinuousOn_integral_log_gaussianTail_overlap τ Q a ha) _ hε'
  let b := min 1 (min η (a / 2))
  have hb : 0 < b := lt_min one_pos (lt_min hη (half_pos ha))
  obtain ⟨δp, hδp, hnear⟩ :=
    exists_abs_shcherbinaTirozzi_overlapMeans_sub_hard_le_of_large hκ₀ hα₀ hτ hb
  have hX : MemLp (fun z : ℝ => Real.sqrt Q * z) 2 γ :=
    (memLp_id_gaussianReal 2).const_mul _
  obtain ⟨δg, hδg, hgauss⟩ :=
    exists_integral_log_integral_exp_sub_log_gaussianTail_le hX τ (Real.sqrt_pos.2 ha) hε'
  refine ⟨min δp δg, lt_min hδp hδg, ?_⟩
  intro u D hconc hu0 hut hcut hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4
  have hbelow {d x : ℝ} (hd : min δp δg ≤ d) (hx : x ≤ τ - d) : Real.exp (u x) ≤ d := by
    have hmono := hconc.monotone_of_forall_ge_eq hut
    exact ((Real.exp_le_exp.2 (hmono (hx.trans (sub_le_sub_left hd _)))).trans hcut).trans hd
  obtain ⟨Np, hNp⟩ := hnear hconc hu0 hut (hbelow (min_le_left _ _) le_rfl)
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
  obtain ⟨hqC, hρC, hgapC⟩ := hC α κ h q₀ ρ₀ hα0 hα hk0 hk1 hh hq₀ hqρ₀ hcq hcρ
  have hgap : 2 * a ≤ ρ₀ - q₀ := by
    have h := inv_le_of_inv_le₀ (sub_pos.2 hqρ₀) (hgapC.trans (le_max_left C 1))
    dsimp only [a]
    linarith
  let G (d : Dis[N, M + 1]) :=
    (volume : Measure (EuclideanSpace ℝ (Fin (N + 1)))).tilted
      fun σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ
  let q := ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂(G d)) ^ 2 ∂law[N, M + 1]
  let ρ := ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂(G d) ∂law[N, M + 1]
  have hq : 0 ≤ q := integral_nonneg fun _ => by positivity
  obtain ⟨hqclose, hρclose⟩ : |q - q₀| ≤ b ∧ |ρ - ρ₀| ≤ b :=
    hNp N (M + 1) κ h q₀ ρ₀ ((le_max_left _ _).trans hN) hα hk0 hk1 hh hq₀ hqρ₀ hcq hcρ
  have hgap' : a ≤ ρ - q := by
    have hb' : b ≤ a / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(abs_le.1 hqclose).2, (abs_le.1 hρclose).1]
  have hQ {x y : ℝ} (hy : y ≤ C) (hxy : |x - y| ≤ b) : x ≤ Q := by
    dsimp only [Q]
    linarith [(abs_le.1 hxy).2, min_le_left (1 : ℝ) (min η (a / 2)), le_max_left C 1]
  have hmem : (q, ρ) ∈ S := ⟨⟨⟨hq, hQ hqC hqclose⟩,
    ⟨by linarith, hQ hρC hρclose⟩⟩, hgap'⟩
  have hmem₀ : (q₀, ρ₀) ∈ S := ⟨⟨⟨hq₀, hQ hqC (by simpa using hb.le)⟩,
    ⟨hq₀.trans hqρ₀.le, hQ hρC (by simpa using hb.le)⟩⟩,
    show a ≤ ρ₀ - q₀ by linarith [ha.le]⟩
  have hd : dist (q, ρ) (q₀, ρ₀) ≤ η := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (max_le hqclose hρclose).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htail : |logTail(τ, q, ρ) - logTail(τ, q₀, ρ₀)| ≤ ε / 3 := by
    simpa only [Real.dist_eq] using hlog _ hmem _ hmem₀ hd
  let Slog := ∫ z, Real.log
    (∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂γ) ∂γ
  have hY : ∀ᵐ z : ℝ ∂γ, |Real.sqrt q * z| ≤ |Real.sqrt Q * z| :=
    ae_of_all _ fun z => by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg q), abs_of_nonneg (Real.sqrt_nonneg Q)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmem.1.1.2) (abs_nonneg _)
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
  obtain ⟨C, hC⟩ := exists_bound_of_shcherbinaTirozziHardFunctional_critical κ₀ κ₁ α₀ h₀ τ
    hκ₀ hα₀ hτ
  let Q := max C 1
  let gap := Q⁻¹
  have hgap : 0 < gap := inv_pos.2 (one_pos.trans_le (le_max_right _ _))
  let S : Set (ℝ × ℝ) := (Icc 0 Q ×ˢ Icc 0 Q) ∩ {p | gap ≤ p.2 - p.1}
  obtain ⟨η, hη, hlog⟩ := Metric.uniformContinuousOn_iff_le.1
    (uniformContinuousOn_integral_log_gaussianTail_overlap τ Q gap hgap) _ hε
  obtain ⟨δ, hδ, hmod⟩ := uniform_close_shcherbinaTirozziHardFunctional_critical
    κ₀ κ₁ α₀ h₀ τ η hκ₀ hα₀ hτ hη
  refine ⟨δ, hδ, ?_⟩
  intro κ h hk0 hk1 hh q ρ hcrit x hx y hy hxy hsize F
  let A : Set ℝ := Icc 0 α₀
  have hmem (v : ℝ) (hv : v ∈ A) : (q v, ρ v) ∈ S := by
    obtain ⟨hq, hqρ, hq', hρ'⟩ := hcrit v hv
    obtain ⟨hqC, hρC, hgapC⟩ := hC v κ h (q v) (ρ v) hv.1 hv.2 hk0 hk1 hh hq hqρ hq' hρ'
    exact ⟨⟨⟨hq, hqC.trans (le_max_left _ _)⟩, ⟨hq.trans hqρ.le, hρC.trans (le_max_left _ _)⟩⟩,
      inv_le_of_inv_le₀ (sub_pos.2 hqρ) (hgapC.trans (le_max_left _ _))⟩
  have hpair : ContinuousOn (fun a => (q a, ρ a)) A := by
    refine Metric.continuousOn_iff.2 fun a ha e he => ?_
    obtain ⟨d, hd, hcl⟩ := uniform_close_shcherbinaTirozziHardFunctional_critical
      κ₀ κ₁ α₀ h₀ τ (e / 2) hκ₀ hα₀ hτ (half_pos he)
    refine ⟨d, hd, fun b hb hab => ?_⟩
    obtain ⟨hqA, hqρA, hcqA, hcρA⟩ := hcrit a ha
    obtain ⟨hqB, hqρB, hcqB, hcρB⟩ := hcrit b hb
    obtain ⟨eq', eρ'⟩ := hcl b a κ κ h h (q b) (ρ b) (q a) (ρ a)
      hb.1 hb.2 ha.1 ha.2 hk0 hk1 hk0 hk1 hh hh
      (by simpa only [Real.dist_eq] using hab.le) (by simpa using hd.le) (by simpa using hd.le)
      hqB hqρB hcqB hcρB hqA hqρA hcqA hcρA
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact (max_le eq' eρ').trans_lt (half_lt_self he)
  have htail : ContinuousOn (fun a => logTail(τ, q a, ρ a)) A :=
    ContinuousOn.comp' (g := fun p : ℝ × ℝ => logTail(τ, p.1, p.2))
      (f := fun a => (q a, ρ a)) (continuousOn_integral_log_gaussianTail_overlap τ) hpair
      (fun a ha => (hcrit a ha).2.1)
  have hF : ContinuousOn F A := by
    intro v hv
    have hq : ContinuousWithinAt q A v := hpair.fst v hv
    have hρ : ContinuousWithinAt ρ A v := hpair.snd v hv
    have hΔ := hρ.sub hq
    have hΔ0 := (sub_pos.2 (hcrit v hv).2.1).ne'
    change ContinuousWithinAt (fun a => shcherbinaTirozziHardFunctional a κ h τ (q a) (ρ a)) A v
    simp only [shcherbinaTirozziHardFunctional]
    exact ((((continuousWithinAt_id.mul (htail v hv)).add
      (hq.div (continuousWithinAt_const.mul hΔ) (mul_ne_zero two_ne_zero hΔ0))).add
        ((hΔ.log hΔ0).div_const 2)).sub (continuousWithinAt_const.mul hρ)).add
          ((continuousWithinAt_const.mul hΔ).div_const 2)
  have hderiv (v : ℝ) (hv : v ∈ Ioo x y) : HasDerivAt F (logTail(τ, q v, ρ v)) v := by
    have hv' : v ∈ Ioo 0 α₀ := ⟨hx.1.trans_lt hv.1, hv.2.trans_le hy.2⟩
    have hpos {a : ℝ} (ha : a ∈ Ioo 0 α₀) : 0 < q a := by
      obtain ⟨hq, hqρ, hcq, -⟩ := hcrit a (Ioo_subset_Icc_self ha)
      by_contra! hn
      have hz := le_antisymm hn hq
      rw [hz] at hcq
      have he := eq_zero_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_overlap_zero
        κ τ ha.1.le (hq.trans_lt hqρ) hcq
      exact ha.1.ne' he.1
    exact (hasDerivWithinAt_shcherbinaTirozziHardFunctional_branch
      (A := Ioo 0 α₀) (U := univ) (q := q) (ρ := ρ) (fun _ ha => ha.1.le) hv' hτ univ_mem
      (fun _ ha => hpos ha.1) (fun a ha => (hcrit a (Ioo_subset_Icc_self ha.1)).2.1)
      (fun a ha => (hcrit a (Ioo_subset_Icc_self ha.1)).2.2.1.hasDerivAt (Ici_mem_nhds (hpos ha.1)))
      (fun a ha => (hcrit a (Ioo_subset_Icc_self ha.1)).2.2.2)).hasDerivAt
        (Ioo_mem_nhds hv'.1 hv'.2)
  obtain ⟨c, hc, hsec⟩ := exists_hasDerivAt_eq_slope F (fun a => logTail(τ, q a, ρ a)) hxy
    (hF.mono (Icc_subset_Icc hx.1 hy.2)) hderiv
  have hcA : c ∈ A := ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩
  obtain ⟨eq', eρ'⟩ := hmod c y κ κ h h (q c) (ρ c) (q y) (ρ y)
    hcA.1 hcA.2 hy.1 hy.2 hk0 hk1 hk0 hk1 hh hh
    (by rw [abs_of_neg (sub_neg.2 hc.2)]; linarith [hc.1.le])
    (by simpa using hδ.le) (by simpa using hδ.le)
    (hcrit c hcA).1 (hcrit c hcA).2.1 (hcrit c hcA).2.2.1 (hcrit c hcA).2.2.2
    (hcrit y hy).1 (hcrit y hy).2.1 (hcrit y hy).2.2.1 (hcrit y hy).2.2.2
  have hlog' := hlog _ (hmem c hcA) _ (hmem y hy)
    (by simpa only [Prod.dist_eq, Real.dist_eq, max_le_iff] using And.intro eq' eρ')
  rw [← (eq_div_iff (sub_ne_zero.2 hxy.ne')).1 hsec, ← sub_mul, abs_mul,
    abs_of_pos (sub_pos.2 hxy)]
  exact mul_le_mul_of_nonneg_right hlog' (sub_nonneg.2 hxy.le)

/-- The pair in the zero-load evaluation satisfies the critical equations. -/
private theorem shcherbinaTirozziHardFunctional_critical_zero_load {κ : ℝ} (hκ : 0 < κ) (h τ : ℝ) :
    let q := h ^ 2 / (4 * κ ^ 2)
    let ρ := (2 * κ)⁻¹ + q
    HasDerivWithinAt (fun a => shcherbinaTirozziHardFunctional 0 κ h τ a ρ) 0 (Ici 0) q ∧
      HasDerivAt (fun a => shcherbinaTirozziHardFunctional 0 κ h τ q a) 0 ρ := by
  intro q ρ
  have hκ0 := hκ.ne'
  have heq : ρ - q = (2 * κ)⁻¹ := add_sub_cancel_right _ _
  have hg : 0 < ρ - q := heq ▸ inv_pos.2 (by positivity)
  have hF (a b : ℝ) : shcherbinaTirozziHardFunctional 0 κ h τ a b =
      a / (2 * (b - a)) + Real.log (b - a) / 2 - κ * b + h ^ 2 * (b - a) / 2 := by
    simp only [shcherbinaTirozziHardFunctional, zero_mul, zero_add]
  constructor
  · simp only [hF]
    apply HasDerivAt.hasDerivWithinAt
    have hd := (hasDerivAt_const q ρ).sub (hasDerivAt_id q)
    have h₁ := (hasDerivAt_id q).div (hd.const_mul 2) (show 2 * (ρ - q) ≠ 0 by positivity)
    have h₂ := (hd.log hg.ne').div_const 2
    have h₃ := (hd.const_mul (h ^ 2)).div_const 2
    convert ((h₁.add h₂).sub_const (κ * ρ)).add h₃ using 1
    all_goals first
    | rfl
    | (simp only [Pi.sub_apply, id_eq, heq]; dsimp only [q]; field_simp; ring)
  · simp only [hF]
    have hd := (hasDerivAt_id ρ).sub_const q
    have h₁ := (hasDerivAt_const ρ q).div (hd.const_mul 2) (show 2 * (ρ - q) ≠ 0 by positivity)
    have h₂ := (hd.log hg.ne').div_const 2
    have h₃ := (hd.const_mul (h ^ 2)).div_const 2
    convert ((h₁.add h₂).sub ((hasDerivAt_id ρ).const_mul κ)).add h₃ using 1
    all_goals first
    | rfl
    | (simp only [id_eq, heq]; dsimp only [q]; field_simp; ring)

/-- **Talagrand, Theorem 3.3.2, Eq. (3.127).** For a sufficiently narrow cutoff
satisfying (3.124)--(3.126), the normalized quenched log partition is uniformly
close to the hard replica-symmetric value, up to the constant `log (2 e π) / 2`. -/
theorem exists_abs_shcherbinaTirozzi_freeEnergy_sub_hard_le_of_large
    {κ₀ κ₁ α₀ h₀ τ ε : ℝ} (hκ₀ : 0 < κ₀) (hα₀ : α₀ < 2) (hτ : 0 ≤ τ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {u : ℝ → ℝ} {D : ℝ}, ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) →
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
          Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ))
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
  intro u D hconc hu0 hut hcut hu hD
  have hd (j : ℕ) (hj : j < 4) := hu j hj
  have hB (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 4) := hD j hj hj'
  have hu1 : Differentiable ℝ u := by
    simpa only [iteratedDeriv_zero] using hd 0 (by omega)
  have hD1 : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using hB 1 le_rfl (by omega)
  obtain ⟨N₂, hN₂⟩ := hrow hconc hu0 hut hcut hu1
    (by simpa only [iteratedDeriv_one] using hd 1 (by omega))
    (by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hd 2 (by omega))
    (by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hd 3 (by omega))
    hD1
    (by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hB 2 (by omega) (by omega))
    (by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hB 3 (by omega) (by omega))
    (by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hB 4 (by omega) le_rfl)
  obtain ⟨D', -, hgrow⟩ := exists_ge_neg_mul_one_add_abs_of_abs_deriv_le hu1 hD1
  refine ⟨max N₁ N₂, ?_⟩
  intro N M κ h q₀ ρ₀ hN n α hα hk0 hk1 hh hq₀ hqρ₀ hcq hcρ ℓ
  have hκ := hκ₀.trans_le hk0
  refine ⟨integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian hκ hu1.continuous.measurable
    hu0 hgrow, ?_⟩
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
    Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)) ∂law[N, m]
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
    obtain ⟨hQ, hQρ, -, hval⟩ := shcherbinaTirozziHardFunctional_zero_load hκ h τ
    obtain ⟨hQc, hRc⟩ := shcherbinaTirozziHardFunctional_critical_zero_load hκ h τ
    obtain ⟨eqQ, eqR⟩ := eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_zero κ h
      (α := 0) le_rfl hτ (hcrit 0 hzeroA).1 (hcrit 0 hzeroA).2.1 hQ hQρ
      (hcrit 0 hzeroA).2.2.1 (hcrit 0 hzeroA).2.2.2 hQc hRc
    have hp : n⁻¹ * L 0 = Real.log (Real.pi / κ) / 2 + h ^ 2 / (4 * κ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (integral_log_integral_exp_neg_shcherbinaTirozziHamiltonian_zero
          (N := N + 1) (by omega) hκ h u).2
    change n⁻¹ * L 0 - (F (a 0) + C) = 0
    have hf : F 0 + C = Real.log (Real.pi / κ) / 2 + h ^ 2 / (4 * κ) := by
      simpa only [F, C, eqQ, eqR] using hval
    rw [hp, ha0, hf, sub_self]
  have hstep (m : ℕ) (hm : m + 1 ≤ M) : |E (m + 1) - E m| ≤ ε / 2 / n := by
    have hmA := hA m (by omega)
    have hm1A := hA (m + 1) hm
    have hm_lt : a m < a (m + 1) :=
      div_lt_div_of_pos_right (Nat.cast_lt.2 (Nat.lt_succ_self m)) hn
    have ha : a (m + 1) - a m = n⁻¹ := by simp only [a, Nat.cast_add_one, ← sub_div,
      add_sub_cancel_left, one_div]
    let B := logTail(τ, q (a (m + 1)), ρ (a (m + 1)))
    obtain ⟨hq, hqρ, hq', hρ'⟩ := hcrit _ hm1A
    have hsoft : |L (m + 1) - L m - B| ≤ ε / 4 :=
      hN₂ N m κ h _ _ ((le_max_right _ _).trans hN) hm1A.2 hk0 hk1 hh hq hqρ hq' hρ'
    have hhard : |F (a (m + 1)) - F (a m) - B * n⁻¹| ≤ ε / 4 * n⁻¹ := by
      have he' := hslope hk0 hk1 hh hcrit (a m) hmA (a (m + 1)) hm1A hm_lt
        (ha.trans_le hsize)
      dsimp only at he'
      rwa [ha] at he'
    have hs : |n⁻¹ * (L (m + 1) - L m - B)| ≤ ε / 4 * n⁻¹ := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le), mul_comm]
      exact mul_le_mul_of_nonneg_right hsoft (inv_nonneg.2 hn.le)
    have hd : E (m + 1) - E m =
        n⁻¹ * (L (m + 1) - L m - B) - (F (a (m + 1)) - F (a m) - B * n⁻¹) := by
      dsimp only [E]
      ring
    rw [hd]
    refine (abs_sub _ _).trans ((add_le_add hs hhard).trans_eq ?_)
    ring
  have hsum (m : ℕ) (hm : m ≤ M) : |E m| ≤ (m : ℝ) * (ε / 2 / n) := by
    induction m with
    | zero => simp [hzero]
    | succ m ih =>
      have ht := (abs_sub_le (E (m + 1)) (E m) 0).trans
        (add_le_add (hstep m hm) (by simpa only [sub_zero] using ih (by omega)))
      simp only [sub_zero, Nat.cast_succ, add_mul, one_mul] at ht ⊢
      exact ht.trans_eq (add_comm _ _)
  have hM : (M : ℝ) ≤ 2 * n := by
    have h : a M ≤ 2 := hα.trans hα₀.le
    simpa only [mul_comm] using (div_le_iff₀ hn).1 h
  have hbound : |E M| ≤ ε :=
    (hsum M le_rfl).trans ((mul_le_mul_of_nonneg_right hM (by positivity)).trans_eq (by
      field_simp [hn.ne']))
  obtain ⟨eqQ, eqR⟩ := eq_of_hasDerivWithinAt_shcherbinaTirozziHardFunctional_zero κ h
    (hA M le_rfl).1 hτ (hcrit _ (hA M le_rfl)).1 (hcrit _ (hA M le_rfl)).2.1 hq₀ hqρ₀
    (hcrit _ (hA M le_rfl)).2.2.1 (hcrit _ (hA M le_rfl)).2.2.2 hcq hcρ
  change |n⁻¹ * L M - (shcherbinaTirozziHardFunctional (a M) κ h τ q₀ ρ₀ + C)| ≤ ε
  simpa only [E, F, eqQ, eqR] using hbound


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
          Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h (u j) d.1 d.2 σ)) ∂law[N, M]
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
  obtain ⟨N₀, hN₀⟩ := hest (hc j) (hu0 j) (huτ j) hpoint hdiff (hD j)
  refine eventually_atTop.2 ⟨N₀, ?_⟩
  intro N hN M κ h q₀ ρ₀ n α ha hk0 hk1 hh hq hqρ hqc hρc L
  exact (hN₀ N M κ h q₀ ρ₀ hN ha hk0 hk1 hh hq hqρ hqc hρc).2

end SpinGlasses
