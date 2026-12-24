/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.GramKernel
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityLastSpinDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.DisorderConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.PathOverlapConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSEquations

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyIncrement

/-!
# Quantitative comparison for the Shcherbina--Tirozzi free-energy increment

The auxiliary square-moment comparison and the full-model overlap estimates bound
the derivative of the log-partition path. The mean value theorem and the two
endpoint identities then give Talagrand's Lemma 3.3.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace NNReal Matrix

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

/-- The disorder `((y, (g, g₀)), z)` of the auxiliary cavity system with `M + 1` constraints and
shared Gaussian `z`. -/
local notation "AuxDis[" N ", " M "]" =>
  (ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) × ℝ

/-- The law of `AuxDis` with `y ~ 𝒩(0, r)` and standard Gaussian `g, g₀, z`. -/
local notation "auxLaw[" N ", " M ", " r "]" =>
  Measure.prod
    (Measure.prod (gaussianReal 0 r)
      (Measure.prod
        (Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
    (gaussianReal 0 1)

/-- The cavity field `S_{k,t}` on `ℝ^(N+1)`. -/
local notation "cfield[" N ", " t ", " g ", " k ", " σ "]" =>
  (Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, g k (Fin.castSucc i) * σ (Fin.castSucc i)) +
    Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N)))


local notation "Dis[" N ", " M "]" => ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))
local notation "law[" N ", " M "]" =>
  Measure.prod (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)

/-- At the full-spin endpoint, the auxiliary centered overlap retains an order-one
second-moment bound of order `1 / (N + 1)`. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_overlap_sq_le_of_spin_path_one
    (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h v : ℝ) (u : ℝ → ℝ)
      {R : Type} [Fintype R] [DecidableEq R] (a b : R),
      κ₀ ≤ κ → |h| ≤ h₀ → M + 1 ≤ 10 * (N + 1) → v ∈ Icc 0 1 →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      let P := law[N, M + 1]
      let G (d : Dis[N, M + 1]) := (volume : Measure (ℝ^(N + 1))).tilted
        fun x => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 x
      let ρ := ∫ d, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G d) ∂P
      let q := ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ x, x i ∂(G d)) ^ 2 ∂P
      let E₀ (w : AuxDis[N, M]) (x : ℝ^(N + 1)) :=
        -shcherbinaTirozziCavityHamiltonian κ h 0 0 1 w.1.1 (fun _ => u)
          (fun j => w.1.2.1 j.castSucc) w.1.2.2 x
      let S (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ) :=
        Real.sqrt v * cfield[N, 1, w.1.2.1, Fin.last M, p.1] +
          Real.sqrt (1 - v) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
      let A (w : AuxDis[N, M]) := ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
        fun p => E₀ w p.1 + u (S w p)
      let U (σ : R → ℝ^(N + 1) × ℝ) :=
        ((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q
      Integrable (fun w => ∫ σ, U σ ^ 2 ∂(Measure.pi fun _ : R => A w)) auxLaw[N, M, 0] ∧
        ∫ w, ∫ σ, U σ ^ 2 ∂(Measure.pi fun _ : R => A w) ∂auxLaw[N, M, 0]
          ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  obtain ⟨Km, hKm, hmom⟩ := exists_integral_shcherbinaTirozzi_overlaps_sub_sq_le κ₀ h₀ D hκ₀
  obtain ⟨Kc, hKc, haux⟩ := exists_integral_shcherbinaTirozziAuxCavity_overlap_sq_le
    κ₀ h₀ D Q 0 0 hκ₀
  refine ⟨Kc * (Km + 1), by positivity, ?_⟩
  intro N M κ h v u R _ _ a b hκ hh hM hv huc hu0 hgrow hu hu₂ hD hD₂ P G ρ q E₀ S A U
  have hum := hu.continuous.measurable
  have hκpos := hκ₀.trans_le hκ
  obtain ⟨hq, hqρ, hρQ, -⟩ :=
    hphys N (M + 1) κ h D u hκ hh hM huc hu0 hgrow hu hu₂ hD hD₂
  have hDlip := norm_sub_le_mul_norm_sub_of_norm_deriv_le hu₂ hD₂
  have hm := hmom (N + 1) (M + 1) κ h (fun _ => u) hκ hh hM (by omega) (fun _ => huc)
    (fun _ => hu0) (fun _ => hgrow) (fun _ => hu) (fun _ => hD) fun _ => hDlip
  simp only [Nat.cast_add_one] at hm
  let n : ℝ := (N : ℝ) + 1
  have hqe : (∫ d, ∫ p : ℝ^(N + 1) × ℝ^(N + 1), n⁻¹ * ⟪p.1, p.2⟫
      ∂((G d).prod (G d)) ∂P) = q := by
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    change (∫ p : ℝ^(N + 1) × ℝ^(N + 1), n⁻¹ * ⟪p.1, p.2⟫
      ∂((G d).prod (G d))) = n⁻¹ * ∑ i, (∫ x, x i ∂(G d)) ^ 2
    rw [integral_const_mul]
    exact congrArg (n⁻¹ * ·) (integral_prod_inner_eq_sum_sq_integral_apply
      ((memLp_id_shcherbinaTirozziGibbs hκpos (fun _ => hum) (fun _ => hu0)
        d.1 d.2).integrable one_le_two))
  rw [hqe] at hm
  have huD : -D ≤ u 0 := by simpa using hgrow 0
  have hc := haux N M κ h 1 v q ρ 0 0 u a b hκ hh zero_le_one le_rfl hv.1 hv.2 hq
    hqρ hρQ (by simp) (by simp) (by simp) (by omega) huc hu0 hu hu₂ hD hD₂ huD
  refine ⟨hc.1, hc.2.trans ?_⟩
  have hsmall : n⁻¹ ^ 2 ≤ n⁻¹ := by
    have h : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg N))
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left h (inv_nonneg.2 (by positivity))
  have hrhs :
      Kc * (Km / n + n⁻¹ ^ 2) ≤ Kc * (Km + 1) / n := by
    rw [show Kc * (Km + 1) / n = Kc * (Km / n + n⁻¹) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hsmall) hKc.le
  by_cases hab : a = b
  · simp only [hab, ite_true]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hKc.le) hrhs
    have he := integral_apply_shcherbinaTirozziCavity_one κ h 0 0 (fun _ => u) (gaussianReal 0 0) P
      (fun μ => ∫ x : ℝ^(N + 1), (n⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂μ)
    exact he.trans_le hm.1.2
  · simp only [hab, ite_false]
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hKc.le) hrhs
    have he := integral_apply_shcherbinaTirozziCavity_one κ h 0 0 (fun _ => u) (gaussianReal 0 0) P
      (fun μ => ∫ σ : Fin 2 → ℝ^(N + 1), (n⁻¹ * ⟪σ 0, σ 1⟫ - q) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => μ))
    refine he.trans_le (le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun d => ?_)) hm.2.2)
    have : IsProbabilityMeasure (G d) :=
      isProbabilityMeasure_shcherbinaTirozziGibbs hκpos (fun _ => hum) (fun _ => hu0) _ _
    exact integral_pi_pair_eq_prod (G d) (show (0 : Fin 2) ≠ 1 by decide)
      (fun x y => (n⁻¹ * ⟪x, y⟫ - q) ^ 2) (by fun_prop)

/-- Bound an overlap on the shared-coordinate path by its auxiliary square moment. -/
private theorem abs_integral_pi_shcherbinaTirozziCavity_overlap_mul_le
    {N M : ℕ} {κ h q ρ v D : ℝ} (hκ : 0 < κ) (hv : v ∈ Icc 0 1)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0) (hD : ∀ x, |deriv u x| ≤ D)
    {R : Type} [Fintype R] (a b : R) (m : ℝ)
    {V : (Fin (N + 1) ⊕ Unit → ℝ) → (R → ℝ^(N + 1) × ℝ) → ℝ}
    {B T : ℝ} (hB : 0 ≤ B)
    (hVm : Measurable fun p : (Fin (N + 1) ⊕ Unit → ℝ) ×
      (R → ℝ^(N + 1) × ℝ) => V p.1 p.2)
    (hVb : ∀ w σ, |V w σ| ≤ B) :
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let S (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ * ∑ i, w (Sum.inl i) * p.1 i) +
        Real.sqrt (1 - v) * (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    let G (d : Dis[N, M]) (w : Fin (N + 1) ⊕ Unit → ℝ) :=
      ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
        fun p => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 p.1 + u (S w p)
    let E₀ (w : AuxDis[N, M]) (x : ℝ^(N + 1)) :=
      -shcherbinaTirozziCavityHamiltonian κ h 0 0 1 w.1.1 (fun _ => u)
        (fun j => w.1.2.1 j.castSucc) w.1.2.2 x
    let S₀ (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt v * cfield[N, 1, w.1.2.1, Fin.last M, p.1] +
        Real.sqrt (1 - v) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
    let A (w : AuxDis[N, M]) := ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
      fun p => E₀ w p.1 + u (S₀ w p)
    let U (σ : R → ℝ^(N + 1) × ℝ) :=
      ((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - m
    Integrable (fun w => ∫ σ, U σ ^ 2 ∂(Measure.pi fun _ : R => A w)) auxLaw[N, M, 0] →
    (∫ w, ∫ σ, U σ ^ 2 ∂(Measure.pi fun _ : R => A w) ∂auxLaw[N, M, 0]) ≤ T →
    |∫ d, ∫ w, ∫ σ, U σ * V w σ ∂(Measure.pi fun _ : R => G d w) ∂γ ∂law[N, M]| ≤
      B * Real.sqrt T := by
  intro γ S G E₀ S₀ A U hi hTbound
  have hUm : Measurable U := by dsimp only [U]; fun_prop
  have hC : 0 < 2 / κ := div_pos two_pos hκ
  have hCi : (2 / κ)⁻¹ < κ := by
    rw [inv_div]
    linarith
  have hstate := shcherbinaTirozziAuxCavity_state_properties (R_rep := R) (N := N) (M := M)
    (h := h) (t := 1) (v := v) (q := q) (ρ := ρ) (r := 0) (rBar := 0)
    hκ (by simp) zero_le_one le_rfl hu.continuous.measurable hu0 hCi
  have hprob (w : AuxDis[N, M]) : IsProbabilityMeasure (A w) := hstate.1 w
  let fresh (w : AuxDis[N, M]) : Fin (N + 1) ⊕ Unit → ℝ :=
    Sum.elim (w.1.2.1 (Fin.last M)) (fun _ => w.2)
  let old (w : AuxDis[N, M]) : Dis[N, M] := ((fun j => w.1.2.1 j.castSucc), w.1.2.2)
  have hAeq (w : AuxDis[N, M]) : G (old w) (fresh w) = A w := by
    dsimp only [G, A]
    congr 1
    funext p
    have hs : S (fresh w) p = S₀ w p := by
      simp only [S, S₀, fresh, Sum.elim_inl, Sum.elim_inr, Real.sqrt_one, one_mul]
      rw [Fin.sum_univ_castSucc (fun i => w.1.2.1 (Fin.last M) i * p.1 i)]
    rw [hs]
    simp only [E₀, old, shcherbinaTirozziCavityHamiltonian_one]
  have hi' : Integrable (fun w => ∫ σ, |U σ| ^ 2 ∂(Measure.pi fun _ : R => A w))
      auxLaw[N, M, 0] := by simpa only [sq_abs] using hi
  have hT' : (∫ w, ∫ σ, |U σ| ^ 2 ∂(Measure.pi fun _ : R => A w)
      ∂auxLaw[N, M, 0]) ≤ T := by simpa only [sq_abs] using hTbound
  have hU2 (w : AuxDis[N, M]) :
      MemLp (fun σ => |U σ|) 2 (Measure.pi fun _ : R => A w) :=
    memLp_overlap_of_exp_sq_norm (G := A w) hC (hstate.2.1 w) a b 2
  have hbnd := abs_integral_integral_le_mul_sqrt_of_abs_le
    (P := auxLaw[N, M, 0]) (μ := fun w => Measure.pi fun _ : R => A w)
    (U := fun _ σ => |U σ|) (F := fun w σ => U σ * V (fresh w) σ)
    hU2 hi' hB hT'
    (fun w σ => by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hVb (fresh w) σ) (abs_nonneg _))
  have hm : Measurable (fun p : (Fin (N + 1) ⊕ Unit → ℝ) ×
      (R → ℝ^(N + 1) × ℝ) => U p.2 * V p.1 p.2) := (hUm.comp measurable_snd).mul hVm
  let c : ℝ := ((N : ℝ) + 1)⁻¹
  have hpoly (w : Fin (N + 1) ⊕ Unit → ℝ) (σ : R → ℝ^(N + 1) × ℝ) :
      |U σ * V w σ| ≤ ((|c| + |m|) * B) * ∏ i, (1 + ‖σ i‖) ^ 2 := by
    rw [abs_mul]
    have hb : |U σ| ≤ (|c| + |m|) * ∏ i, (1 + ‖σ i‖) ^ 2 :=
      abs_scaled_inner_sub_le_prod_one_add_norm (fun p : ℝ^(N + 1) × ℝ => norm_fst_le p)
        c m a b σ
    exact (mul_le_mul hb (hVb w σ) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have htr := integral_pi_shcherbinaTirozziCavity_eq_auxiliary (N := N) (M := M) (h := h)
    hκ hv q ρ (U := fun _ => u) (fun _ => hu) (fun _ => hu0) (fun _ => hD) hu hu0 hD hm hpoly
  have htr' : (∫ d, ∫ w, ∫ σ, U σ * V w σ ∂(Measure.pi fun _ : R => G d w) ∂γ ∂law[N, M]) =
      ∫ w, ∫ σ, U σ * V (fresh w) σ ∂(Measure.pi fun _ : R => G (old w) (fresh w))
        ∂auxLaw[N, M, 0] := htr
  rw [htr']
  simp only [hAeq]
  exact hbnd

private theorem isProbabilityMeasure_tilted_prod_gaussianReal_shcherbinaTirozzi
    {N M : ℕ} {κ h : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ}
    (hum : Measurable u) (hu0 : ∀ x, u x ≤ 0)
    (d : Dis[N, M]) {S : ℝ^(N + 1) × ℝ → ℝ} (hS : Measurable S) :
    IsProbabilityMeasure (((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
      fun p => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 p.1 + u (S p)) := by
  have hc x := neg_shcherbinaTirozziCavityHamiltonian_le κ h 0 (r := 0) (rBar := 0) (t := 1)
    le_rfl zero_le_one le_rfl (fun _ => hu0) d.1 d.2 x
  simp only [shcherbinaTirozziCavityHamiltonian_one] at hc
  exact isProbabilityMeasure_tilted_prod_gaussianReal_of_confining volume hκ
    (measurable_shcherbinaTirozziHamiltonian_apply κ h (fun _ => hum) _ _).neg hc hum hu0 hS

/-- A common bound on the auxiliary square moments bounds the derivative at a fixed interior
point. The two overlap centers need only satisfy the covariance inequalities. -/
private theorem exists_hasDerivAt_log_integral_exp_shcherbinaTirozziCavity_abs_le
    {N M : ℕ} {κ h q ρ v D T : ℝ} (hκpos : 0 < κ) (hq : 0 ≤ q) (hqρ : q ≤ ρ)
    (hv : v ∈ Ioo 0 1) {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0)
    (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
    (hD : ∀ x, |deriv u x| ≤ D) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D) :
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let S (v : ℝ) (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ * ∑ i, w (Sum.inl i) * p.1 i) +
        Real.sqrt (1 - v) * (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    let B (d : Dis[N, M]) := (volume : Measure (ℝ^(N + 1))).tilted
      fun σ => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ
    let Φ (v : ℝ) := ∫ d, ∫ w, Real.log (∫ p, Real.exp (u (S v w p))
      ∂((B d).prod (gaussianReal 0 1))) ∂γ ∂law[N, M]
    let E₀ (w : AuxDis[N, M]) (x : ℝ^(N + 1)) :=
      -shcherbinaTirozziCavityHamiltonian κ h 0 0 1 w.1.1 (fun _ => u)
        (fun j => w.1.2.1 j.castSucc) w.1.2.2 x
    let S₀ (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt v * cfield[N, 1, w.1.2.1, Fin.last M, p.1] +
        Real.sqrt (1 - v) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
    let A₀ (w : AuxDis[N, M]) := ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
      fun p => E₀ w p.1 + u (S₀ w p)
    let U (a b : Fin 2) (z : ℝ) (σ : Fin 2 → ℝ^(N + 1) × ℝ) :=
      ((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - z
    (Integrable (fun w => ∫ σ, U 0 0 ρ σ ^ 2 ∂(Measure.pi fun _ : Fin 2 => A₀ w))
      auxLaw[N, M, 0] ∧
      ∫ w, ∫ σ, U 0 0 ρ σ ^ 2 ∂(Measure.pi fun _ : Fin 2 => A₀ w) ∂auxLaw[N, M, 0] ≤ T) →
    (Integrable (fun w => ∫ σ, U 0 1 q σ ^ 2 ∂(Measure.pi fun _ : Fin 2 => A₀ w))
      auxLaw[N, M, 0] ∧
      ∫ w, ∫ σ, U 0 1 q σ ^ 2 ∂(Measure.pi fun _ : Fin 2 => A₀ w) ∂auxLaw[N, M, 0] ≤ T) →
    ∃ d, HasDerivAt Φ d v ∧ |d| ≤ ((D + 2 * D ^ 2) / 2) * Real.sqrt T := by
  intro γ S B Φ E₀ S₀ A₀ U hda hoa
  let A (v : ℝ) (d : Dis[N, M]) (w : Fin (N + 1) ⊕ Unit → ℝ) :=
    ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
      fun p => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 p.1 + u (S v w p)
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  have hum := hu.continuous.measurable
  have hD0 := (abs_nonneg _).trans (hD 0)
  let n : ℝ := (N : ℝ) + 1
  obtain ⟨-, hder⟩ := hasDerivAt_and_continuousOn_log_integral_exp_shcherbinaTirozziCavity
    (N := N) (M := M) (h := h) hκpos hq hqρ (U := fun _ => u)
    (fun _ => hu0) (fun _ => hu) (fun _ => hD) hu0 hu hu₂ hD hD₂
  have hW (i : Fin 2) :
      Measurable fun p : (Fin (N + 1) ⊕ Unit → ℝ) × (Fin 2 → ℝ^(N + 1) × ℝ) =>
        S v p.1 (p.2 i) := by
    dsimp only [S]
    fun_prop
  let Vd (w : Fin (N + 1) ⊕ Unit → ℝ) (σ : Fin 2 → ℝ^(N + 1) × ℝ) :=
    deriv (deriv u) (S v w (σ 0)) + deriv u (S v w (σ 0)) ^ 2
  let Vo (w : Fin (N + 1) ⊕ Unit → ℝ) (σ : Fin 2 → ℝ^(N + 1) × ℝ) :=
    deriv u (S v w (σ 0)) * deriv u (S v w (σ 1))
  have hdm : Measurable fun p : (Fin (N + 1) ⊕ Unit → ℝ) × (Fin 2 → ℝ^(N + 1) × ℝ) =>
      Vd p.1 p.2 :=
    ((measurable_deriv (deriv u)).comp (hW 0)).add
      (((measurable_deriv u).comp (hW 0)).pow_const 2)
  have hom : Measurable fun p : (Fin (N + 1) ⊕ Unit → ℝ) × (Fin 2 → ℝ^(N + 1) × ℝ) =>
      Vo p.1 p.2 :=
    ((measurable_deriv u).comp (hW 0)).mul ((measurable_deriv u).comp (hW 1))
  have hd := abs_integral_pi_shcherbinaTirozziCavity_overlap_mul_le (N := N) (M := M)
    (h := h) (q := q) (ρ := ρ) hκpos hv' hu hu0 hD (0 : Fin 2) 0 ρ
    (V := Vd) (B := D + D ^ 2) (T := T) (by positivity) hdm
    (fun w σ => abs_deriv_deriv_add_sq_deriv_le hD hD₂ _) hda.1 hda.2
  have ho := abs_integral_pi_shcherbinaTirozziCavity_overlap_mul_le (N := N) (M := M)
    (h := h) (q := q) (ρ := ρ) hκpos hv' hu hu0 hD (0 : Fin 2) 1 q
    (V := Vo) (B := D ^ 2) (T := T) (sq_nonneg _) hom
    (fun w σ => by
      dsimp only [Vo]
      rw [abs_mul, pow_two]
      exact mul_le_mul (hD _) (hD _) (abs_nonneg _) hD0) hoa.1 hoa.2
  let Id := ∫ d, ∫ w, ∫ p, (n⁻¹ * ‖p.1‖ ^ 2 - ρ) *
    (deriv (deriv u) (S v w p) + deriv u (S v w p) ^ 2) ∂(A v d w) ∂γ ∂law[N, M]
  let Io := ∫ d, ∫ w, ∫ σ : Fin 2 → ℝ^(N + 1) × ℝ,
    (n⁻¹ * (∑ i, (σ 0).1 i * (σ 1).1 i) - q) *
      deriv u (S v w (σ 0)) * deriv u (S v w (σ 1))
    ∂(Measure.pi fun _ : Fin 2 => A v d w) ∂γ ∂law[N, M]
  have hδeq :
      (∫ d, ∫ w, ∫ σ : Fin 2 → ℝ^(N + 1) × ℝ,
        (n⁻¹ * ⟪(σ 0).1, (σ 0).1⟫ - ρ) * Vd w σ
        ∂(Measure.pi fun _ : Fin 2 => A v d w) ∂γ ∂law[N, M]) = Id := by
    refine integral_congr_ae (ae_of_all _ fun d =>
      integral_congr_ae (ae_of_all _ fun w => ?_))
    have hSm : Measurable (S v w) := by dsimp only [S]; fun_prop
    have : IsProbabilityMeasure (A v d w) :=
      isProbabilityMeasure_tilted_prod_gaussianReal_shcherbinaTirozzi hκpos hum hu0 d hSm
    let f (p : ℝ^(N + 1) × ℝ) := (n⁻¹ * ‖p.1‖ ^ 2 - ρ) *
      (deriv (deriv u) (S v w p) + deriv u (S v w p) ^ 2)
    have hfm : Measurable f :=
      ((((measurable_fst.norm.pow_const 2).const_mul _).sub_const ρ).mul
        (((measurable_deriv (deriv u)).comp hSm).add
          (((measurable_deriv u).comp hSm).pow_const 2)))
    simpa only [f, Vd, real_inner_self_eq_norm_sq] using integral_pi_eval (A v d w) (0 : Fin 2)
      f hfm.aestronglyMeasurable
  have hd' : |Id| ≤ (D + D ^ 2) * Real.sqrt T := by
    rw [← hδeq]
    exact hd
  have hoeq : Io = ∫ d, ∫ w, ∫ σ : Fin 2 → ℝ^(N + 1) × ℝ,
      (n⁻¹ * ⟪(σ 0).1, (σ 1).1⟫ - q) * Vo w σ
      ∂(Measure.pi fun _ : Fin 2 => A v d w) ∂γ ∂law[N, M] := by
    refine integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae (ae_of_all _ fun _ =>
      integral_congr_ae (ae_of_all _ fun σ => ?_)))
    simp only [Vo, mul_assoc]
    congr 2
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact congrArg (n⁻¹ * ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have ho' : |Io| ≤ D ^ 2 * Real.sqrt T := hoeq ▸ ho
  refine ⟨(1 / 2) * (Id - Io), hder v hv, ?_⟩
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  calc (1 / 2) * |Id - Io|
      ≤ (1 / 2) * ((D + D ^ 2) * Real.sqrt T + D ^ 2 * Real.sqrt T) :=
    mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hd' ho')) (by norm_num)
  _ = _ := by ring

/-- **Talagrand, Lemma 3.3.5.** The quenched log-partition increment from adding a row differs
from its Gaussian smoothing at the full-model overlap centers by at most `K / √(N + 1)`. -/
theorem exists_abs_shcherbinaTirozzi_logPartition_succ_sub_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → M + 1 ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      let L (m : ℕ) (d : Dis[N, m]) :=
        Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ))
      let G (d : Dis[N, M + 1]) := (volume : Measure (ℝ^(N + 1))).tilted
        fun σ => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ
      let ρ := ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂(G d) ∂law[N, M + 1]
      let q := ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂(G d)) ^ 2 ∂law[N, M + 1]
      |((∫ d, L (M + 1) d ∂law[N, M + 1]) - ∫ d, L M d ∂law[N, M]) -
          ∫ z, Real.log (∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ))
            ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1)| ≤ K / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨K, hK, haux⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_overlap_sq_le_of_spin_path_one κ₀ h₀ D hκ₀
  obtain ⟨Q, hQ, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  refine ⟨((|D| + 2 * D ^ 2) / 2) * Real.sqrt K, by positivity, ?_⟩
  intro N M κ h u hκ hh hM huc hu0 hgrow hu hu₂ hD hD₂ L G ρ q
  have hκpos := hκ₀.trans_le hκ
  have hum := hu.continuous.measurable
  have hD0 := (abs_nonneg _).trans (hD 0)
  obtain ⟨hq, hqρ, -, -⟩ := hphys N (M + 1) κ h D u hκ hh hM huc hu0 hgrow hu hu₂ hD hD₂
  let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
  let S (v : ℝ) (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
    Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ * ∑ i, w (Sum.inl i) * p.1 i) +
      Real.sqrt (1 - v) * (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
  let B (d : Dis[N, M]) := (volume : Measure (ℝ^(N + 1))).tilted
    fun σ => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 σ
  let Φ (v : ℝ) := ∫ d, ∫ w, Real.log (∫ p, Real.exp (u (S v w p))
    ∂((B d).prod (gaussianReal 0 1))) ∂γ ∂law[N, M]
  let n : ℝ := (N : ℝ) + 1
  obtain ⟨hcont, -⟩ := hasDerivAt_and_continuousOn_log_integral_exp_shcherbinaTirozziCavity
    (N := N) (M := M) (h := h) hκpos hq hqρ (U := fun _ => u)
    (fun _ => hu0) (fun _ => hu) (fun _ => hD) hu0 hu hu₂ hD hD₂
  have hΦcont : ContinuousOn Φ (Icc 0 1) := hcont
  have hpath : ∀ v ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt Φ d v ∧
      |d| ≤ ((D + 2 * D ^ 2) / 2) * Real.sqrt (K / n) := by
    intro v hv
    have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
    have hda := haux N M κ h v u (0 : Fin 2) 0 hκ hh hM hv' huc hu0 hgrow hu hu₂ hD hD₂
    have hoa := haux N M κ h v u (0 : Fin 2) 1 hκ hh hM hv' huc hu0 hgrow hu hu₂ hD hD₂
    simp only [ite_true] at hda
    simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false] at hoa
    exact exists_hasDerivAt_log_integral_exp_shcherbinaTirozziCavity_abs_le (N := N) (M := M)
      (h := h) (T := K / n) hκpos hq hqρ hv hu0 hu hu₂ hD hD₂ hda hoa
  have hdiff := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo
    hΦcont hpath ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hΦ0 : Φ 0 = ∫ z, Real.log (∫ ξ,
      Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1))
      ∂(gaussianReal 0 1) := by
    simpa only [Φ, S, Real.sqrt_zero, zero_mul, zero_add, sub_zero, Real.sqrt_one, one_mul]
      using integral_log_integral_exp_shcherbinaTirozziCavity_zero (N := N) (M := M) (h := h)
        (q := q) (ρ := ρ) hκpos (fun _ => hum) (fun _ => hu0) hum
  have hΦ1 : Φ 1 = (∫ d, L (M + 1) d ∂law[N, M + 1]) - ∫ d, L M d ∂law[N, M] := by
    simpa only [Φ, S, sub_self, Real.sqrt_zero, zero_mul, add_zero, Real.sqrt_one, one_mul]
      using integral_log_integral_exp_shcherbinaTirozziCavity_one (N := N) (M := M) (h := h)
        hκpos (fun _ => hum) (fun _ => hu0) fun _ => hgrow
  rw [hΦ1, hΦ0, sub_zero, abs_one, mul_one] at hdiff
  simpa only [Real.norm_eq_abs, abs_of_nonneg hD0, Real.sqrt_div hK, mul_div_assoc] using hdiff

end SpinGlasses
