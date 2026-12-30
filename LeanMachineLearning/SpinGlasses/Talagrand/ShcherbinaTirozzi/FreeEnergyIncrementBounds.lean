/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityLastSpinDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ExponentialNormMoment
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.PathOverlapConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSEquations

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.FreeEnergyIncrement
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityGibbs
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityGronwall
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityTails
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Quantitative comparison for the Shcherbina--Tirozzi free-energy increment

The auxiliary square-moment comparison and the full-model overlap estimates bound
the derivative of the log-partition path. The mean value theorem and the two
endpoint identities then give Talagrand's Lemma 3.3.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace NNReal Matrix SpinGlasses.DisorderNotation

namespace SpinGlasses

open scoped ConstraintOverlaps

/-- At the full-spin endpoint, the auxiliary centered overlap retains an order-one
second-moment bound of order `1 / (N + 1)`. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_overlap_sq_le_of_spin_path_one
    (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h v ρ q : ℝ) (u : ℝ → ℝ)
      {R : Type} [Fintype R] [DecidableEq R] (a b : R),
      κ₀ ≤ κ → |h| ≤ h₀ → M + 1 ≤ 10 * (N + 1) → v ∈ Icc 0 1 →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      ρ = ∫ d, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂((volume : Measure (ℝ^(N + 1))).tilted
        fun x => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 x) ∂law[N + 1, M + 1] →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ x, x i ∂((volume : Measure (ℝ^(N + 1))).tilted
        fun x => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 x)) ^ 2
          ∂law[N + 1, M + 1] →
      Integrable (fun w => ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q) ^ 2
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h 0 0 1 v q ρ u w)) auxLaw[N, M, 0] ∧
      ∫ w, ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q) ^ 2
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h 0 0 1 v q ρ u w) ∂auxLaw[N, M, 0]
          ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  obtain ⟨Km, hKm, hmom⟩ := exists_integral_shcherbinaTirozzi_overlaps_sub_sq_le κ₀ h₀ D hκ₀
  obtain ⟨Kc, hKc, haux⟩ := exists_integral_shcherbinaTirozziAuxCavity_overlap_sq_le
    κ₀ h₀ D Q 0 0 hκ₀
  refine ⟨Kc * (Km + 1), by positivity, ?_⟩
  intro N M κ h v ρ q u R _ _ a b hκ hh hM hv huc hu0 hgrow hu hu₂ hD hD₂ hρ hqd
  let P := law[N + 1, M + 1]
  let G (d : Dis[N + 1, M + 1]) := (volume : Measure (ℝ^(N + 1))).tilted
    fun x => -shcherbinaTirozziHamiltonian κ h (fun _ => u) d.1 d.2 x
  have hum := hu.continuous.measurable
  have hκpos := hκ₀.trans_le hκ
  obtain ⟨hq, hqρ, hρQ, -⟩ :=
    hphys N (M + 1) κ h D u hκ hh hM huc hu0 hgrow hu hu₂ hD hD₂ hρ hqd rfl rfl
  have hDlip := norm_sub_le_mul_norm_sub_of_norm_deriv_le hu₂ hD₂
  have hm := hmom (N + 1) (M + 1) κ h (fun _ => u) hκ hh hM (by omega) (fun _ => huc)
    (fun _ => hu0) (fun _ => hgrow) (fun _ => hu) (fun _ => hD) fun _ => hDlip
  simp only [Nat.cast_add_one, ← hρ] at hm
  let n : ℝ := (N : ℝ) + 1
  have hqe : (∫ d, ∫ p : ℝ^(N + 1) × ℝ^(N + 1), n⁻¹ * ⟪p.1, p.2⟫
      ∂((G d).prod (G d)) ∂P) = q :=
    (integral_congr_ae (ae_of_all _ (integral_mul_inner_shcherbinaTirozziGibbs hκpos (fun _ => hum)
      (fun _ => hu0) n⁻¹))).trans hqd.symm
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
    exact integral_pi_pair_eq_prod (fun _ => G d) (show (0 : Fin 2) ≠ 1 by decide)
      (fun x y => (n⁻¹ * ⟪x, y⟫ - q) ^ 2) (by fun_prop)

/-- On the auxiliary path, the average of a centered overlap times a bounded function is bounded
by the square moment of the overlap. -/
private theorem abs_integral_shcherbinaTirozziAuxCavity_overlap_mul_le
    {N M : ℕ} {κ h q ρ v : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0)
    {R : Type*} [Fintype R] (a b : R) (m : ℝ) {V : AuxDis[N, M] → (R → ℝ^(N + 1) × ℝ) → ℝ}
    {B T : ℝ} (hB : 0 ≤ B) (hV : ∀ w σ, |V w σ| ≤ B)
    (hT : Integrable (fun w => ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - m) ^ 2
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h 0 0 1 v q ρ u w)) auxLaw[N, M, 0] ∧
      ∫ w, ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - m) ^ 2
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h 0 0 1 v q ρ u w)
        ∂auxLaw[N, M, 0] ≤ T) :
    |∫ w, ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - m) * V w σ
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h 0 0 1 v q ρ u w)
        ∂auxLaw[N, M, 0]| ≤ B * Real.sqrt T := by
  obtain ⟨hprob, hexp, -⟩ := shcherbinaTirozziAuxCavity_state_properties (R_rep := R) (N := N)
    (M := M) (h := h) (t := 1) (v := v) (q := q) (ρ := ρ) (r := 0) (rBar := 0) (K₁ := 2 / κ) hκ
    (by simp) zero_le_one le_rfl hu hu0 (by rw [inv_div]; exact half_lt_self hκ)
  rw [NNReal.coe_zero] at hprob hexp
  have (w : AuxDis[N, M]) : IsProbabilityMeasure
      (shcherbinaTirozziAuxGibbs κ h 0 0 1 v q ρ u w) := hprob w
  refine abs_integral_integral_le_mul_sqrt_of_abs_le
    (U := fun _ σ => |((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - m|)
    (fun w => by simpa only [Nat.cast_ofNat] using
      memLp_overlap_of_exp_sq_norm (m_val := m) (div_pos two_pos hκ) (hexp w) a b 2)
    (by simpa only [sq_abs] using hT.1) hB (by simpa only [sq_abs] using hT.2) fun w σ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hV w σ) (abs_nonneg _)

/-- A common bound on the auxiliary square moments bounds the derivative at a fixed interior
point. The two overlap centers need only satisfy the covariance inequalities. -/
private theorem exists_hasDerivAt_log_integral_exp_shcherbinaTirozziCavity_abs_le
    {N M : ℕ} {κ h q ρ v D T : ℝ} (hκ : 0 < κ) (hq : 0 ≤ q) (hqρ : q ≤ ρ)
    (hv : v ∈ Ioo 0 1) {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0)
    (hu : Differentiable ℝ u) (hu₂ : Differentiable ℝ (deriv u))
    (hD : ∀ x, |deriv u x| ≤ D) (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D)
    {Φ : ℝ → ℝ} (hΦ : Φ = fun v =>
      ∫ w, Real.log (∫ p, Real.exp (u (shcherbinaTirozziAuxField 1 v q ρ w p))
        ∂(Measure.prod gibbs[κ, h, fun _ => u,
          ((fun j => w.1.2.1 j.castSucc, w.1.2.2) : Dis[N + 1, M])] (gaussianReal 0 1)))
        ∂auxLaw[N, M, 0])
    (hT : ∀ {R : Type} [Fintype R] [DecidableEq R] (a b : R),
      Integrable (fun w => ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q) ^ 2
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h 0 0 1 v q ρ u w)) auxLaw[N, M, 0] ∧
      ∫ w, ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q) ^ 2
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h 0 0 1 v q ρ u w)
        ∂auxLaw[N, M, 0] ≤ T) :
    ∃ d, HasDerivAt Φ d v ∧ |d| ≤ ((D + 2 * D ^ 2) / 2) * Real.sqrt T := by
  have hD0 := (abs_nonneg _).trans (hD 0)
  have hder := (hasDerivAt_and_continuousOn_log_integral_exp_shcherbinaTirozziCavity hκ 0 hq hqρ
    (fun _ => hu0) (fun _ => hu) (fun _ => hD) hu0 hu hu₂ hD hD₂ hΦ
    (G := fun v => shcherbinaTirozziAuxGibbs κ h 0 0 1 v q ρ u) (by
      simp only [shcherbinaTirozziAuxGibbs_def, shcherbinaTirozziCavityHamiltonian_one,
        funext_iff, implies_true])).2 v hv
  have h1 := abs_integral_shcherbinaTirozziAuxCavity_overlap_mul_le hκ hu.continuous.measurable hu0
    () () ρ (V := fun w σ => deriv (deriv u) (shcherbinaTirozziAuxField 1 v q ρ w (σ ())) +
      deriv u (shcherbinaTirozziAuxField 1 v q ρ w (σ ())) ^ 2) (B := D + D ^ 2) (by positivity)
    (fun w σ => abs_deriv_deriv_add_sq_deriv_le hD hD₂ _) (by simpa only [ite_true] using hT () ())
  have h2 := abs_integral_shcherbinaTirozziAuxCavity_overlap_mul_le hκ hu.continuous.measurable hu0
    (0 : Fin 2) 1 q (V := fun w σ => deriv u (shcherbinaTirozziAuxField 1 v q ρ w (σ 0)) *
      deriv u (shcherbinaTirozziAuxField 1 v q ρ w (σ 1))) (B := D ^ 2) (sq_nonneg _)
    (fun w σ => abs_mul_le_sq_of_abs_le (hD _) (hD _))
    (by simpa only [show (0 : Fin 2) ≠ 1 by decide, ite_false] using hT (0 : Fin 2) 1)
  have hunit (w : AuxDis[N, M]) := (measurePreserving_funUnique
    (shcherbinaTirozziAuxGibbs κ h 0 0 1 v q ρ u w) Unit).integral_comp
      (MeasurableEquiv.funUnique Unit _).measurableEmbedding fun p =>
        (((N : ℝ) + 1)⁻¹ * ‖p.1‖ ^ 2 - ρ) *
          (deriv (deriv u) (shcherbinaTirozziAuxField 1 v q ρ w p) +
            deriv u (shcherbinaTirozziAuxField 1 v q ρ w p) ^ 2)
  simp only [real_inner_self_eq_norm_sq] at h1
  replace h1 := (congrArg abs (integral_congr_ae (ae_of_all _ hunit))).symm.trans_le h1
  simp only [← mul_assoc] at h2
  refine ⟨_, hder, ?_⟩
  rw [abs_mul, abs_of_pos one_half_pos]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2))
    one_half_pos.le).trans_eq ?_
  ring

/-- **Talagrand, Lemma 3.3.5.** The quenched log-partition increment from adding a row differs
from its Gaussian smoothing at the full-model overlap centers by at most `K / √(N + 1)`. -/
theorem exists_abs_shcherbinaTirozzi_logPartition_succ_sub_le (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ) {ρ q : ℝ},
      κ₀ ≤ κ → |h| ≤ h₀ → M + 1 ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      ρ = ∫ d, ∫ σ, ((N : ℝ) + 1)⁻¹ * ‖σ‖ ^ 2 ∂gibbs[κ, h, fun _ => u, d] ∂law[N + 1, M + 1] →
      q = ∫ d, ((N : ℝ) + 1)⁻¹ * ∑ i, (∫ σ, σ i ∂gibbs[κ, h, fun _ => u, d]) ^ 2
        ∂law[N + 1, M + 1] →
      |((∫ d : Dis[N + 1, M + 1], logZ[κ, h, fun _ => u, d] ∂law[N + 1, M + 1]) -
          ∫ d : Dis[N + 1, M], logZ[κ, h, fun _ => u, d] ∂law[N + 1, M]) -
          ∫ z, Real.log (∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ))
            ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1)| ≤ K / Real.sqrt ((N : ℝ) + 1) := by
  obtain ⟨K, hK, haux⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_overlap_sq_le_of_spin_path_one κ₀ h₀ D hκ₀
  obtain ⟨Q, hQ, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  refine ⟨((|D| + 2 * D ^ 2) / 2) * Real.sqrt K, by positivity, ?_⟩
  intro N M κ h u ρ q hκ hh hM huc hu0 hgrow hu hu₂ hD hD₂ hρ hqd
  have hκpos := hκ₀.trans_le hκ
  have hum := hu.continuous.measurable
  have hD0 := (abs_nonneg _).trans (hD 0)
  obtain ⟨hq, hqρ, -, -⟩ := hphys N (M + 1) κ h D u hκ hh hM huc hu0 hgrow hu hu₂ hD hD₂
    hρ hqd rfl rfl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun v =>
      ∫ w, Real.log (∫ p, Real.exp (u (shcherbinaTirozziAuxField 1 v q ρ w p))
        ∂(Measure.prod gibbs[κ, h, fun _ => u,
          ((fun j => w.1.2.1 j.castSucc, w.1.2.2) : Dis[N + 1, M])] (gaussianReal 0 1)))
        ∂auxLaw[N, M, 0] := ⟨_, rfl⟩
  have hcont := (hasDerivAt_and_continuousOn_log_integral_exp_shcherbinaTirozziCavity hκpos 0 hq hqρ
    (fun _ => hu0) (fun _ => hu) (fun _ => hD) hu0 hu hu₂ hD hD₂ hΦ rfl).1
  have hpath (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) : ∃ d, HasDerivAt Φ d v ∧
      |d| ≤ ((D + 2 * D ^ 2) / 2) * Real.sqrt (K / ((N : ℝ) + 1)) :=
    exists_hasDerivAt_log_integral_exp_shcherbinaTirozziCavity_abs_le hκpos hq hqρ hv hu0 hu hu₂ hD
      hD₂ hΦ fun a b => haux N M κ h v ρ q u a b hκ hh hM (Ioo_subset_Icc_self hv) huc hu0 hgrow hu
        hu₂ hD hD₂ hρ hqd
  have hdiff := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo
    hcont hpath ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hΦ0 := (congrFun hΦ 0).trans (integral_log_integral_exp_shcherbinaTirozziCavity_zero
    (h := h) hκpos 0 q ρ (fun _ => hum) (fun _ => hu0) u)
  have hΦ1 := (congrFun hΦ 1).trans (integral_log_integral_exp_shcherbinaTirozziCavity_one
    (h := h) hκpos 0 q ρ (u := fun _ => u) (fun _ => hum) (fun _ => hu0) fun _ => hgrow)
  simp only [hΦ1, hΦ0, sub_zero, abs_one, mul_one] at hdiff
  simpa only [Real.norm_eq_abs, abs_of_nonneg hD0, Real.sqrt_div hK, mul_div_assoc] using hdiff

end SpinGlasses
