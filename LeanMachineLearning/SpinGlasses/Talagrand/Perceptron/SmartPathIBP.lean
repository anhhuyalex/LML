/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDisorderDerivative
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairBridge
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaDiffStein
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaDiffDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathBounds
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDifferentiation

/-!
# Gaussian integration by parts on the smart path

Talagrand Section 2.2, Proposition 2.2.3. This module contains the algebra and the integration by
parts of the pieces of the derivative (2.28). Proved: the last-field term `E'_Y`
(`integral_replicaDiff_smartPathEnergyDerivY`, Stein in `y ∼ 𝒩(0, v)`, giving `-v` times the
pair average of the last-spin kernel) and the auxiliary-spin term `E'_ξ`
(`replicaDiff_smartPathFieldEnergyDerivXi`, Stein in `ξ_k` inside the Gibbs measure). The
quenched-coupling term `E'_a` and the assembly over the constraints are in
`SmartPathAssembly.lean`.

* `smartPath_sqrt_scaling_prefactor_eq`, `smartPath_auxiliary_prefactor_eq_neg`: the prefactors
  that cancel the `√s` and `√(1 - s)` denominators of the energy derivative (2.27);
* `replicaPairCombination_lastSpinKernel`: the two-replica combination of the last-spin kernel
  (2.25) as half of the four-term covariance combination of the cavity method;
* `hasDerivAt_replicaDiff_lastSpin_lastField`, `integral_replicaDiff_smartPathEnergyDerivY`: the
  derivative in the last field of the last-spin replica difference and its Gaussian integration
  by parts, from the model-free `replicaDiffWith_replicaDiff_eq_two_mul_replicaPairAverage`
  (`ForMathlib/Probability/Gibbs/ReplicaPairBridge.lean`);
* `isStdGaussianCoord_smartPathBase_auxiliary`: `ξ_k` is a standard Gaussian coordinate of the base
  measure, which is the input of the general integration by parts
  `ProbabilityTheory.IsStdGaussianCoord.replicaDiff_tilted_mul_update`
  (`ForMathlib/Probability/Gibbs/ReplicaDiffStein.lean`);
* `lastSpin_mul_lastField_le`: the last-field energy `ε √(1 - t) y` is bounded above.

The objects of the path (`smartPathEnergy`, `smartPathBase`, ...) are in `SmartPathModel.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped BigOperators NNReal

namespace SpinGlasses

/-- Square-root scaling prefactor of the Gaussian integration by parts on the smart path:
`(1 / (2 * √(N + 1))) * (1 / √s) * √(s / (N + 1)) = 1 / (2 * (N + 1))` for `s > 0`. With `s = t`
this is the quenched-disorder prefactor, with `s = 1 - t` the auxiliary-spin one. -/
theorem smartPath_sqrt_scaling_prefactor_eq {N : ℕ} {s : ℝ} (hs : 0 < s) :
    (1 / (2 * Real.sqrt (N + 1 : ℕ))) * (1 / Real.sqrt s) *
      Real.sqrt (s / (N + 1 : ℕ)) =
    1 / (2 * (N + 1 : ℝ)) := by
  push_cast
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [Real.sqrt_div hs.le]
  have h1 : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have h2 : Real.sqrt ((N : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  have h3 := Real.mul_self_sqrt hN.le
  field_simp
  nlinarith [h3]

/-- Simplification of the auxiliary spin prefactor: the product
`(1 / (2 * √(N + 1))) * (- 1 / √(1 - t)) * √((1 - t) / (N + 1))` simplifies to
`- 1 / (2 * (N + 1))`, cancelling the `√(1 - t)` denominator. -/
theorem smartPath_auxiliary_prefactor_eq_neg {N : ℕ} {t : ℝ} (ht : t < 1) :
    (1 / (2 * Real.sqrt (N + 1 : ℕ))) * (- (1 / Real.sqrt (1 - t))) *
      Real.sqrt ((1 - t) / (N + 1 : ℕ)) =
    - (1 / (2 * (N + 1 : ℝ))) := by
  have := smartPath_sqrt_scaling_prefactor_eq (N := N) (sub_pos.2 ht)
  linear_combination -this

/-- For the last-spin interaction kernel `lastSpinKernel x y = ε_x ε_y` the diagonal is `1`
(`σ_{N+1}² = 1`) and the kernel is symmetric, so `replicaPairCombination` is half of the four-term
replica covariance combination, with no hypothesis on the replicas. Note: `[LinearOrder R]` is
only used to order the pairs `r < r'` without double counting. -/
theorem replicaPairCombination_lastSpinKernel {N M : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    (τ : Option (Option R) → SmartPathState N M) :
    replicaPairCombination (lastSpinKernel (N := N) (M := M)) τ =
      ((∑ r : R, ∑ r' : R, lastSpinKernel (τ (some (some r))) (τ (some (some r')))) -
          2 * (Fintype.card R : ℝ) *
            (∑ r : R, lastSpinKernel (τ (some (some r))) (τ (some none))) -
          (Fintype.card R : ℝ) * lastSpinKernel (τ (some none)) (τ (some none)) +
          (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
            lastSpinKernel (τ (some none)) (τ none)) / 2 :=
  replicaPairCombination_eq_half_replica_covariance_combination _ 1 lastSpinKernel_self
    lastSpinKernel_comm τ


/-- Derivative of the replica difference of the last spin in the last field `y`, in terms of
the two-fresh-replica average (the `E'_Y` Stein step of Proposition 2.2.3 for fixed `y`). -/
theorem hasDerivAt_replicaDiff_lastSpin_lastField {N M : ℕ}
    {μ : Measure (SmartPathState N M)} [IsFiniteMeasure μ] [NeZero μ] {R : Type*} [Fintype R]
    [LinearOrder R] {t : ℝ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ S, V S ≤ B) (ω₀ : (Fin M → Fin N → ℝ) × (Fin M → ℝ))
    (F : (R → SmartPathState N M) → ℝ) (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C)
    (y : ℝ) :
    HasDerivAt (fun r => replicaDiff (μ.tilted (smartPathFieldEnergy V t (ω₀, r)))
        F (fun x => ((x.1.2 : ℤ) : ℝ)))
      (2 * Real.sqrt (1 - t) * replicaPairAverage
        (μ.tilted (smartPathFieldEnergy V t (ω₀, y))) F lastSpinKernel) y := by
  set q := Real.sqrt (1 - t) with hq
  have hν (r : ℝ) : IsProbabilityMeasure
      (μ.tilted (smartPathFieldEnergy V t (ω₀, r))) :=
    isProbabilityMeasure_tilted_smartPathFieldEnergy hV hB (ω₀, r) t
  have hε : Measurable fun x : SmartPathState N M => ((x.1.2 : ℤ) : ℝ) := by fun_prop
  have hεb (x : SmartPathState N M) : |((x.1.2 : ℤ) : ℝ)| ≤ 1 := (abs_unit_intCast _).le
  have hE' : ∀ x : SmartPathState N M, |q * ((x.1.2 : ℤ) : ℝ)| ≤ q := fun x => by
    rw [abs_mul, abs_unit_intCast, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hbd := hasDerivAt_replicaDiff_tilted_replicaDiff
    (μ := μ) (E := fun r => smartPathFieldEnergy V t (ω₀, r))
    (E' := fun _ x => q * ((x.1.2 : ℤ) : ℝ)) (t := y) (s := Metric.ball y 1)
    (Metric.ball_mem_nhds y one_pos)
    (fun r _ => measurable_smartPathFieldEnergy_slice hV t (ω₀, r))
    (B := B + q * (|y| + 1)) (fun r hr x => by
      refine (smartPathFieldEnergy_le hB t (ω₀, r) x).trans ?_
      have : |r| ≤ |y| + 1 := by
        have := abs_sub_abs_le_abs_sub r y
        have h2 := Metric.mem_ball.1 hr
        rw [Real.dist_eq] at h2
        linarith
      have := mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg (1 - t))
      linarith)
    (b := fun _ => q) (integrable_const _) (fun r _ x => hE' x)
    (fun x r _ => hasDerivAt_smartPathFieldEnergy_lastField V t ω₀ x r) hF hFb hε hεb
  have := hν y
  have hbr := replicaDiffWith_replicaDiff_eq_two_mul_replicaPairAverage
    (μ.tilted (smartPathFieldEnergy V t (ω₀, y))) F hF hFb
    (fun x : SmartPathState N M => ((x.1.2 : ℤ) : ℝ)) hε hεb 1 q
    (fun x => by rw [← sq]; exact Int.cast_units_sq _)
  exact hbr ▸ hbd

/-- **The `E'_Y` term of Proposition 2.2.3 (Stein in the last field).** For the last field
`y ∼ 𝒩(0, v)` (`v = 0` allowed), the `y`-average of the replica difference of the energy
derivative `E'_Y` is `-v` times the `y`-average of the two-fresh-replica average of the last-spin
kernel `ε_x ε_y`, the other disorder `ω₀ = (g, a)` being fixed. -/
theorem integral_replicaDiff_smartPathEnergyDerivY {N M : ℕ}
    {μ : Measure (SmartPathState N M)} [IsFiniteMeasure μ] [NeZero μ] {R : Type*} [Fintype R]
    [LinearOrder R] {t : ℝ} (ht : t < 1) {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ S, V S ≤ B) (v : ℝ≥0) (ω₀ : (Fin M → Fin N → ℝ) × (Fin M → ℝ))
    (F : (R → SmartPathState N M) → ℝ) (hF : Measurable F) {C : ℝ} (hFb : ∀ σ, |F σ| ≤ C) :
    ∫ y, replicaDiff (μ.tilted (smartPathFieldEnergy V t (ω₀, y))) F
        (smartPathEnergyDerivY t (ω₀, y)) ∂(gaussianReal 0 v) =
      -(v : ℝ) * ∫ y, replicaPairAverage
        (μ.tilted (smartPathFieldEnergy V t (ω₀, y))) F lastSpinKernel
        ∂(gaussianReal 0 v) := by
  set q := Real.sqrt (1 - t) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 (sub_pos.2 ht)
  have hν (r : ℝ) : IsProbabilityMeasure
      (μ.tilted (smartPathFieldEnergy V t (ω₀, r))) :=
    isProbabilityMeasure_tilted_smartPathFieldEnergy hV hB (ω₀, r) t
  set Gf : ℝ → ℝ := fun y => replicaDiff
    (μ.tilted (smartPathFieldEnergy V t (ω₀, y))) F
    (fun x => ((x.1.2 : ℤ) : ℝ)) with hGf
  set PA : ℝ → ℝ := fun y => replicaPairAverage
    (μ.tilted (smartPathFieldEnergy V t (ω₀, y))) F lastSpinKernel with hPA
  have hderiv (y : ℝ) : HasDerivAt Gf (2 * q * PA y) y :=
    hasDerivAt_replicaDiff_lastSpin_lastField hV hB ω₀ F hF hFb y
  -- uniform bounds
  obtain ⟨K₀, hK₀⟩ := exists_abs_replicaPairCombination_le (R := R)
    (U := lastSpinKernel (N := N) (M := M)) ⟨1, abs_lastSpinKernel_le⟩
  have hPAb : ∃ K, ∀ y, |2 * q * PA y| ≤ K := by
    refine ⟨2 * q * (C * K₀), fun y => ?_⟩
    have := hν y
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (abs_replicaPairAverage_le _ F hFb hK₀) (by positivity)
  obtain ⟨K, hK⟩ := hPAb
  have hStein := integral_id_smul_gaussianReal_eq_of_norm_deriv_le v hderiv hK
  simp only [smul_eq_mul] at hStein
  have hpt (y : ℝ) : replicaDiff (μ.tilted (smartPathFieldEnergy V t (ω₀, y))) F
      (smartPathEnergyDerivY t (ω₀, y)) = (-(1 / (2 * q)) * y) * Gf y := by
    have hfun : smartPathEnergyDerivY t (ω₀, y) =
        fun x => (-(1 / (2 * q)) * y) * ((x.1.2 : ℤ) : ℝ) := by
      funext x
      simp only [smartPathEnergyDerivY, hq]
      ring
    rw [hfun]
    exact replicaDiff_const_mul _ F _ _
  simp_rw [hpt]
  have hmul : ∫ y, (-(1 / (2 * q)) * y) * Gf y ∂(gaussianReal 0 v) =
      -(1 / (2 * q)) * ∫ y, y * Gf y ∂(gaussianReal 0 v) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [hmul, hStein, integral_const_mul]
  field_simp

/-- The diagonal observable `∂_k∂_kV(S) + ∂_kV(S)^2` is bounded by `D₂ + D²`. -/
theorem abs_partial₂_add_sq_le {N M : ℕ} {V : (Fin M → ℝ) → ℝ}
    {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) (t : ℝ) (ω : SmartPathDisorder N M)
    (k : Fin M) (x : SmartPathState N M) :
    |V'' k (smartPathField t ω x) + V' k (smartPathField t ω x) ^ 2| ≤
      D₂ + D ^ 2 := by
  refine (abs_add_le _ _).trans (add_le_add (hV.abs_partial₂_le _ _) ?_)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hV.abs_partial_le _ _) 2

/-- The potential kernel `ε ε' ∂_kV(S) ∂_kV(S')` is bounded by `D²`. -/
theorem abs_smartPathFieldKernel_le {N M : ℕ} {V' : Fin M → (Fin M → ℝ) → ℝ} {D : ℝ}
    (hD : ∀ k S, |V' k S| ≤ D) (t : ℝ) (ω : SmartPathDisorder N M) (k : Fin M)
    (a b : SmartPathState N M) : |smartPathFieldKernel V' t ω k a b| ≤ D * D := by
  rw [smartPathFieldKernel_eq_mul, abs_mul]
  have h (x : SmartPathState N M) :
      |((x.1.2 : ℤ) : ℝ) * V' k (smartPathField t ω x)| ≤ D := by
    rw [abs_mul, abs_unit_intCast, one_mul]
    exact hD _ _
  exact mul_le_mul (h a) (h b) (abs_nonneg _) ((abs_nonneg _).trans (h a))

/-- The auxiliary variable `ξ_k` is a standard Gaussian coordinate of the base law. -/
theorem isStdGaussianCoord_smartPathBase_auxiliary {N M : ℕ} {ρ : Measure (PerceptronSpin N)}
    (k : Fin M) : IsStdGaussianCoord (smartBase[ρ, M]) (fun x => x.2 k)
      fun x τ => (x.1, update x.2 k τ) :=
  ((IsStdGaussianCoord.pi (μ := fun _ : Fin M => gaussianReal 0 1) (j := k)
    isStdGaussianCoord_gaussianReal).prod_right (P := ρ) :)

/-- The auxiliary variable `ξ_k` is integrable under the base law. -/
theorem integrable_auxiliary_smartPathBase {N M : ℕ} {ρ : Measure (PerceptronSpin N)}
    [IsFiniteMeasure ρ] (k : Fin M) :
    Integrable (fun x : SmartPathState N M => x.2 k) (smartBase[ρ, M]) :=
  (integrable_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k)
    IsGaussian.integrable_id).comp_snd ρ

/-- The energy of the last spin in its random field is bounded. -/
theorem lastSpin_mul_lastField_le {N M : ℕ} (t : ℝ) (ω : SmartPathDisorder N M)
    (x : SmartPathState N M) :
    ((x.1.2 : ℤ) : ℝ) * √(1 - t) * ω.2 ≤ |√(1 - t) * ω.2| := by
  rw [mul_assoc]
  exact (le_abs_self _).trans (by rw [abs_mul, abs_unit_intCast, one_mul])

/-- **The `E'_ξ` term of Proposition 2.2.3.** For a spin-only observable, the replica difference of
the auxiliary-spin part `E'_ξ` of the energy derivative is `-1/(2(N+1))` times the sum over the
constraints of the replica difference of `∂_k∂_kV + (∂_kV)^2` at the field: it is the exact
opposite of the diagonal contribution of the quenched-coupling term
(`integral_coupling_mul_replicaDiff`). -/
theorem replicaDiff_smartPathFieldEnergyDerivXi {N M : ℕ}
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] {R : Type*} [Fintype R]
    {t : ℝ}
    (ht : t < 1) {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ}
    {B D D₂ : ℝ} (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (ω : SmartPathDisorder N M) (f : (R → PerceptronSpin N) → ℝ) :
    replicaDiff ((smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω))
        (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
        (smartPathFieldEnergyDerivXi V' t ω) =
      -(1 / (2 * ((N : ℝ) + 1))) * ∑ k : Fin M, replicaDiff
        ((smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω))
        (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
        (fun x => V'' k (smartPathField t ω x) +
          V' k (smartPathField t ω x) ^ 2) := by
  classical
  obtain ⟨C, hfb⟩ := Finite.exists_le fun x ↦ |f x|
  have hF : Measurable fun σ : R → SmartPathState N M => f (fun r => (σ r).1) :=
    measurable_spin_only f
  have hstep (k : Fin M) := (isStdGaussianCoord_smartPathBase_auxiliary (N := N) (ρ := ρ) k)
    |>.replicaDiff_tilted_mul_update (integrable_auxiliary_smartPathBase k) (fun x => by simp)
      (hV.hasDerivAt_comp_update · k) (hV.hasDerivAt_partial_comp_update · k) hV.measurable
      (hV.measurable_partial k) (hV.measurable_partial₂ k) hV.le (hV.abs_partial_le k)
      (hV.abs_partial₂_le k) (e := fun x => ((x.1.2 : ℤ) : ℝ) * √(1 - t) * ω.2)
      (Y := smartPathField t ω) (X := fun _ => 1) (by fun_prop)
      (measurable_smartPathField_vec_slice t ω) (B' := |√(1 - t) * ω.2|)
      (lastSpin_mul_lastField_le t ω)
      (fun _ _ => rfl) (b := fun _ => √((1 - t) / (N + 1))) measurable_const measurable_const
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl)
      (fun x => ⟨_, fun τ => by rw [smartPathField_xi_eq]⟩) hF (fun _ => hfb _)
      (fun σ r τ => congrArg f (funext fun r' => by
        rcases eq_or_ne r' r with rfl | hr <;> simp [*]))
  have hpre := smartPath_auxiliary_prefactor_eq_neg (N := N) ht
  push_cast at hpre
  have hE : smartPathFieldEnergy V t ω =
      fun x => ((x.1.2 : ℤ) : ℝ) * √(1 - t) * ω.2 + V (smartPathField t ω x) := rfl
  simp only [one_mul, replicaDiff_const_mul, ← hE] at hstep
  have hint (k : Fin M) : Integrable (fun x : SmartPathState N M =>
      x.2 k * V' k (smartPathField t ω x))
      ((smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω)) :=
    (integrable_tilted_of_ae_le
      (measurable_smartPathFieldEnergy_slice hV.measurable t ω).aemeasurable
      (ae_of_all _ (smartPathFieldEnergy_le hV.le t ω))
      (integrable_auxiliary_smartPathBase k)).mul_bdd
      ((hV.measurable_partial k).comp
        (measurable_smartPathField_vec_slice t ω)).aestronglyMeasurable
      (ae_of_all _ fun x => hV.abs_partial_le k _)
  rw [smartPathFieldEnergyDerivXi_eq_sum V' t ω, replicaDiff_finset_sum _ _ hF.aestronglyMeasurable
    (fun _ => hfb _) Finset.univ _ (fun k _ => (hint k).const_mul _)]
  simp only [replicaDiff_const_mul, hstep, Finset.mul_sum, sq]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [← mul_assoc, hpre]

end SpinGlasses
