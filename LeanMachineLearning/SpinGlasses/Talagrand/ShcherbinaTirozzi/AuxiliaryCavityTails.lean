/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSqBound
public import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSuccAbove
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaExpMomentTail
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothingCurvature
public import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavity
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityGibbs
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityOverlapConcentration

/-!
# The Shcherbina--Tirozzi model: overlap tail bounds along `ν_{t,v}`

This file formalizes Eqs. (3.97)--(3.104) of Talagrand, *Spin Glasses: A Challenge for
Mathematicians*, Vol. I, Section 3.2.

Along the auxiliary cavity path `ν_{t,v}` (`t, v ∈ [0, 1]`), for spin-only observables the marginal
quenched Gibbs measure has the smoothed Hamiltonian (3.99), in which `M` constraints use `u` and
the isolated constraint uses the concave Gaussian smoothing `u_v(x) = log 𝔼_ξ exp u(x + c ξ)` with
`c = √(1 - v) √(ρ - q)`. Using the constraint-indexed last-spin tail bound (Lemma 3.2.6) and the
dimension-free exponential moment (`integral_exp_half_sq_norm_tilted_le_two_rpow`), we prove:
* Eq. (3.100): `ν_{t,v}(exp (σ_N² / K)) ≤ K` uniformly in `t, v ∈ [0, 1]`.
* Eqs. (3.101)--(3.102): `⟨exp (κ ‖σ‖² / 2)⟩_{t,v} ≤ exp (K (B^* + y² + z²))` and
  `ν_{t,v}(exp (‖σ‖² / K)) ≤ exp (L (N + 1))`.
* Eqs. (3.97), (3.98), (3.104): `exp (-4 (N + 1))` tail bounds and uniform 4th and 8th moment
  bounds for `R_{1,1} - ρ` and `R_{1,2} - q` under `ν_{t,v}`.
* Equivalence between the `(d_full, z)` representation of `AuxiliaryCavity.lean` and the `(d, w)`
  representation of `AuxiliaryCavityDerivative.lean`.

Eq. (3.105) and Lemma 3.2.9 (Eq. (3.106)) are in `AuxiliaryCavityGronwall.lean`.

## Main declarations

* `SpinGlasses.integral_shcherbinaTirozziAuxCavity_eq_shared`: equivalence of the `(d_full, z)` and
  `(d, w)` disorder representations of `ν_{t,v}`.
* `SpinGlasses.exists_integral_exp_sq_shcherbinaTirozziAuxCavity_last_le`: Eq. (3.100).
* `SpinGlasses.exists_integral_exp_sq_norm_shcherbinaTirozziAuxCavity_le_exp`: Eq. (3.102).
* `SpinGlasses.exists_shcherbinaTirozziAuxCavity_overlap_tails_and_moments`: Eqs. (3.97), (3.98),
  (3.104).
* `SpinGlasses.exists_shcherbinaTirozziAuxCavity_contracted_overlap_tails_and_moments`: the same
  bounds for spins under a map that does not increase the norm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function Module
open scoped NNReal Topology RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

section DisorderBridge

variable {N M : ℕ} {R : Type*} [Fintype R]

/-- Measure-preserving bijection between the `(d_full, z)` disorder of `AuxiliaryCavity.lean` and
the `(d, w)` disorder of `AuxiliaryCavityDerivative.lean`, where `w : Fin (N + 1) ⊕ Unit → ℝ`
groups the last constraint row `g (Fin.last M)` and the shared scalar `z`. -/
theorem measurePreserving_auxDisorder_to_shared (r : ℝ≥0) :
    let P_full := ((gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))).prod (gaussianReal 0 1)
    let P := (gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    MeasurePreserving
      (fun p : (ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) × ℝ =>
        ((p.1.1, (fun j => p.1.2.1 j.castSucc, p.1.2.2)),
          Sum.elim (p.1.2.1 (Fin.last M)) (fun _ : Unit => p.2)))
      P_full (P.prod γ) := by
  intro P_full P γ
  set γ_row := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
  set P_old := Measure.pi fun _ : Fin M => γ_row
  have hunit := (measurePreserving_funUnique (gaussianReal 0 1) Unit).symm
  have hsum := (measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : Fin (N + 1) ⊕ Unit => ℝ) (fun _ => gaussianReal 0 1)).comp
    ((MeasurePreserving.id γ_row).prod hunit)
  have hrows := measurePreserving_piSuccAbove_prod γ_row γ_row (Fin.last M)
  simp only [Fin.succAbove_last] at hrows
  have s1 := ((MeasurePreserving.id (gaussianReal 0 r)).prod hrows).prod
    (MeasurePreserving.id (gaussianReal 0 1))
  have s2 := ((measurePreserving_prodAssoc (gaussianReal 0 r) (P_old.prod γ_row) γ_row).symm).prod
    (MeasurePreserving.id (gaussianReal 0 1))
  have s_mid := (measurePreserving_prodAssoc P γ_row (gaussianReal 0 1)).comp (s2.comp s1)
  have s_end := ((MeasurePreserving.id P).prod hsum).comp s_mid
  convert s_end using 1
  ext p : 1
  refine Prod.ext ?_ ?_
  · simp [MeasurableEquiv.prodAssoc]
  · ext k
    cases k <;>
      simp [MeasurableEquiv.prodAssoc,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi_symm_apply]

/-- **Equivalence of the `(d_full, z)` and `(d, w)` representations of `ν_{t,v}`:** for any
observable `G_obs w σ` which is integrable on `P.prod γ` (in particular any observable covered by
`integrable_shcherbinaTirozziAuxCavity_shared`), the iterated integral `∫ d, ∫ w, ⟨G_obs⟩ ∂γ ∂P`
equals the single integral `∫ u, ⟨G_obs⟩ ∂P_full` of `AuxiliaryCavity.lean`. -/
theorem integral_shcherbinaTirozziAuxCavity_eq_shared {κ h : ℝ} (r : ℝ≥0) (rBar t v q ρ : ℝ)
    (u : ℝ → ℝ)
    (G_obs : (Fin (N + 1) ⊕ Unit → ℝ) → (R → ℝ^(N + 1) × ℝ) → ℝ)
    (hint : Integrable
      (fun p : (ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) ×
          (Fin (N + 1) ⊕ Unit → ℝ) =>
        ∫ σ : R → ℝ^(N + 1) × ℝ, G_obs p.2 σ
          ∂(Measure.pi fun _ : R =>
            ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun q₀ =>
              -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 (fun _ => u) p.1.2.1 p.1.2.2
                q₀.1 +
                u (Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
                    ((∑ i : Fin N, p.2 (Sum.inl i.castSucc) * q₀.1 i.castSucc) +
                      Real.sqrt t * (p.2 (Sum.inl (Fin.last N)) * q₀.1 (Fin.last N)))) +
                  Real.sqrt (1 - v) *
                    (Real.sqrt q * p.2 (Sum.inr ()) + Real.sqrt (ρ - q) * q₀.2))))
      (((gaussianReal 0 r).prod
        ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))).prod
        (Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1))) :
    let P_full := ((gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))).prod (gaussianReal 0 1)
    let P := (gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    ∫ d, ∫ w, ∫ σ : R → ℝ^(N + 1) × ℝ, G_obs w σ
        ∂(Measure.pi fun _ : R =>
          ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun q₀ =>
            -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 q₀.1 +
              u (Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
                  ((∑ i : Fin N, w (Sum.inl i.castSucc) * q₀.1 i.castSucc) +
                    Real.sqrt t * (w (Sum.inl (Fin.last N)) * q₀.1 (Fin.last N)))) +
                Real.sqrt (1 - v) *
                  (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * q₀.2))) ∂γ ∂P =
      ∫ p, ∫ σ : R → ℝ^(N + 1) × ℝ,
          G_obs (Sum.elim (p.1.2.1 (Fin.last M)) (fun _ : Unit => p.2)) σ
        ∂(Measure.pi fun _ : R =>
          ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun q₀ =>
            -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 (fun _ => u)
                (fun j => p.1.2.1 j.castSucc) p.1.2.2 q₀.1 +
              u (Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ *
                  ((∑ i : Fin N, p.1.2.1 (Fin.last M) i.castSucc * q₀.1 i.castSucc) +
                    Real.sqrt t * (p.1.2.1 (Fin.last M) (Fin.last N) * q₀.1 (Fin.last N)))) +
                Real.sqrt (1 - v) *
                  (Real.sqrt q * p.2 + Real.sqrt (ρ - q) * q₀.2))) ∂P_full := by
  intro P_full P γ
  rw [← integral_prod _ hint]
  have hmp := measurePreserving_auxDisorder_to_shared (N := N) (M := M) r
  exact (hmp.integral_comp_of_aestronglyMeasurable hint.aestronglyMeasurable).symm

end DisorderBridge

section TailAndMomentBounds

/-- Joint measurability of the auxiliary cavity exponent `E_old w.1 p.1 + u (S_v w p)`. -/
private theorem measurable_auxCavity_exponent {N M : ℕ} (κ h r rBar t v q ρ : ℝ) {u : ℝ → ℝ}
    (hum : Measurable u) :
    Measurable fun q₀ : AuxDis[N, M] × (ℝ^(N + 1) × ℝ) =>
      (-shcherbinaTirozziCavityHamiltonian κ h r rBar t q₀.1.1.1 (fun _ => u)
          (fun j => q₀.1.1.2.1 j.castSucc) q₀.1.1.2.2 q₀.2.1) +
        u (Real.sqrt v * cfield[N, t, q₀.1.1.2.1, Fin.last M, q₀.2.1] +
          Real.sqrt (1 - v) * (Real.sqrt q * q₀.1.2 + Real.sqrt (ρ - q) * q₀.2.2)) := by
  have hσ : ∀ i : Fin (N + 1), Measurable fun q₀ : AuxDis[N, M] × (ℝ^(N + 1) × ℝ) =>
      q₀.2.1 i := fun i =>
    ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).measurable).comp
      (measurable_fst.comp measurable_snd)
  have hg : ∀ (k : Fin (M + 1)) (i : Fin (N + 1)),
      Measurable fun q₀ : AuxDis[N, M] × (ℝ^(N + 1) × ℝ) => q₀.1.1.2.1 k i := fun k i =>
    (measurable_pi_apply i).comp ((measurable_pi_apply k).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))))
  have hg₀ : ∀ i : Fin (N + 1), Measurable fun q₀ : AuxDis[N, M] × (ℝ^(N + 1) × ℝ) =>
      q₀.1.1.2.2 i := fun i =>
    (measurable_pi_apply i).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have hy0 : Measurable fun q₀ : AuxDis[N, M] × (ℝ^(N + 1) × ℝ) => q₀.1.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hz : Measurable fun q₀ : AuxDis[N, M] × (ℝ^(N + 1) × ℝ) => q₀.1.2 :=
    measurable_snd.comp measurable_fst
  have hξ : Measurable fun q₀ : AuxDis[N, M] × (ℝ^(N + 1) × ℝ) => q₀.2.2 :=
    measurable_snd.comp measurable_snd
  have hf_k : ∀ k : Fin (M + 1), Measurable fun q₀ : AuxDis[N, M] × (ℝ^(N + 1) × ℝ) =>
      cfield[N, t, q₀.1.1.2.1, k, q₀.2.1] := fun k =>
    (((Finset.measurable_sum _ fun i _ => (hg k i.castSucc).mul (hσ i.castSucc)).add
      (((hg k (Fin.last N)).mul (hσ (Fin.last N))).const_mul _)).const_mul _)
  have hold : Measurable fun q₀ : AuxDis[N, M] × (ℝ^(N + 1) × ℝ) =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t q₀.1.1.1 (fun _ => u)
        (fun j => q₀.1.1.2.1 j.castSucc) q₀.1.1.2.2 q₀.2.1 := by
    have hsum := Finset.measurable_sum Finset.univ fun (j : Fin M) _ => hum.comp (hf_k j.castSucc)
    have hlin := (Finset.measurable_sum Finset.univ fun i _ => (hg₀ i).mul (hσ i)).const_mul h
    have hq_norm : Measurable fun q₀ : AuxDis[N, M] × (ℝ^(N + 1) × ℝ) => κ * ‖q₀.2.1‖ ^ 2 :=
      (((measurable_fst.comp measurable_snd).norm.pow_const 2).const_mul κ)
    have hy_term := (hσ (Fin.last N)).mul (hy0.const_mul (Real.sqrt (1 - t)))
    have hlast_sq := (((hσ (Fin.last N)).pow_const 2).const_mul ((1 - t) * (r - rBar))).div_const 2
    simp only [shcherbinaTirozziCavityHamiltonian]
    exact (((hq_norm.sub hsum).sub hlin).sub hy_term |>.add hlast_sq).neg
  exact hold.add (hum.comp (((hf_k (Fin.last M)).const_mul _).add
    (((hz.const_mul _).add (hξ.const_mul _)).const_mul _)))

/-- The one-replica auxiliary cavity state `G_aux w` is a probability measure with finite
exponential moment `exp (‖p.1‖² / K₁)` whenever `K₁⁻¹ < κ`, and its replica averages preserve
measurability. -/
theorem shcherbinaTirozziAuxCavity_state_properties {R_rep : Type*} [Fintype R_rep] {N M : ℕ}
    {κ h t v q ρ rBar K₁ : ℝ} {r : ℝ≥0} {u : ℝ → ℝ}
    (hκ0 : 0 < κ) (hrr : rBar ≤ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hum : Measurable u) (hu0 : ∀ x, u x ≤ 0) (ha : K₁⁻¹ < κ) :
    (∀ w : AuxDis[N, M], IsProbabilityMeasure (shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)) ∧
      (∀ w : AuxDis[N, M],
        Integrable (fun p : ℝ^(N + 1) × ℝ => Real.exp (‖p.1‖ ^ 2 / K₁))
          (shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)) ∧
      (∀ Y : (R_rep → ℝ^(N + 1) × ℝ) → ℝ, Measurable Y →
        Measurable fun w : AuxDis[N, M] => ∫ σ, Y σ
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)) := by
  let E_old (w : AuxDis[N, M]) (σ : ℝ^(N + 1)) : ℝ :=
    -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
      (fun j => w.1.2.1 j.castSucc) w.1.2.2 σ
  let S_v (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ) : ℝ := shcherbinaTirozziAuxField t v q ρ w p
  let G_aux (w : AuxDis[N, M]) := shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w
  have hEm : Measurable fun p : AuxDis[N, M] × (ℝ^(N + 1) × ℝ) =>
      E_old p.1 p.2.1 + u (S_v p.1 p.2) :=
    measurable_auxCavity_exponent κ h r rBar t v q ρ hum
  have hbasic : ∀ w : AuxDis[N, M], IsProbabilityMeasure (G_aux w) ∧
      Integrable (fun p : ℝ^(N + 1) × ℝ => Real.exp (‖p.1‖ ^ 2 / K₁)) (G_aux w) := by
    intro w
    have hconf := fun σ =>
      neg_shcherbinaTirozziCavityHamiltonian_le κ h w.1.1 hrr ht0 ht1 (fun _ => hu0)
      (fun j => w.1.2.1 j.castSucc) w.1.2.2 σ
    have hE₀m : Measurable (E_old w) :=
      (measurable_shcherbinaTirozziCavityHamiltonian_apply κ h r rBar t w.1.1 (fun _ => hum)
        (fun j => w.1.2.1 j.castSucc) w.1.2.2).neg
    have hSm : Measurable (S_v w) := by
      have hc : Continuous (S_v w) := by
        dsimp only [S_v, shcherbinaTirozziAuxField_def]
        fun_prop
      exact hc.measurable
    refine ⟨isProbabilityMeasure_tilted_prod_gaussianReal_of_confining volume hκ0 hE₀m hconf
      hum hu0 hSm, ?_⟩
    simp_rw [div_eq_inv_mul _ K₁]
    exact integrable_exp_mul_sq_norm_tilted_prod_gaussianReal_of_confining volume hκ0 ha hE₀m hconf
      hum hu0 hSm
  refine ⟨fun w => (hbasic w).1, fun w => (hbasic w).2, fun Y hY =>
    measurable_integral_pi_tilted
      (μ := (volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)) hEm (hY.comp measurable_snd)⟩

/-- **The auxiliary path as a cavity path with `M + 1` potentials** (Eq. (3.99)). For a spin
observable of one replica, `ν_{t,v}` with the shared Gaussian value `z` is the cavity Gibbs measure
in which the last constraint has the potential
`x ↦ log 𝔼 exp u(√v x + √(1 - v) (√q z + √(ρ - q) ξ))`.
All potentials are concave and nonpositive, have slope at most `D` and are bounded below. -/
theorem exists_potentials_integral_shcherbinaTirozziAuxGibbs_eq {N M : ℕ} {u : ℝ → ℝ} {D D₂ : ℝ}
    (huc : ConcaveOn ℝ Set.univ u) (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u)
    (hu2 : Differentiable ℝ (deriv u)) (hD : ∀ x, |deriv u x| ≤ D)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (q ρ z : ℝ) :
    ∃ U : Fin (M + 1) → ℝ → ℝ, (∀ k, ConcaveOn ℝ Set.univ (U k)) ∧ (∀ k x, U k x ≤ 0) ∧
      (∀ k, Differentiable ℝ (U k)) ∧ (∀ k x, |deriv (U k) x| ≤ D) ∧
      (∀ k x, -((|u 0| + D * (1 + Real.sqrt (ρ - q))) *
        (1 + if k = Fin.last M then Real.sqrt q * |z| else 0) + D * |x|) ≤ U k x) ∧
      ∀ {κ h r rBar t : ℝ}, 0 < κ → 0 ≤ (1 - t) * (r - rBar) → ∀ (d : CavDis[N, M + 1])
        {f : ℝ^(N + 1) → ℝ}, Measurable f →
        ∫ p, f p.1 ∂(shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u (d, z)) =
          ∫ σ, f σ ∂(volume.tilted fun σ =>
            -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 U d.2.1 d.2.2 σ) := by
  set c : ℝ := Real.sqrt (1 - v) * Real.sqrt (ρ - q) with hc
  set a : ℝ := Real.sqrt (1 - v) * Real.sqrt q * z with ha
  set w : ℝ → ℝ := fun y => Real.log (∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) with hw
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hsv : Real.sqrt (1 - v) ≤ 1 := Real.sqrt_le_one.2 (sub_le_self 1 hv0)
  obtain ⟨hwc, hw0, hwd, hwD, hwl⟩ :=
    concaveOn_and_bounds_log_integral_exp_comp_add_gaussianReal huc hu0 hu1 hu2 hD hD₂ c
  have hc1 : |c| ≤ Real.sqrt (ρ - q) := by
    rw [hc, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hsv
  have ha1 : |a| ≤ Real.sqrt q * |z| := by
    rw [ha, mul_assoc, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg q)]
    exact mul_le_of_le_one_left (by positivity) hsv
  have hlin (x : ℝ) : HasDerivAt (fun x => Real.sqrt v * x + a) (Real.sqrt v) x := by
    simpa using ((hasDerivAt_id x).const_mul (Real.sqrt v)).add_const a
  have hU (k : Fin (M + 1)) : ConcaveOn ℝ Set.univ
        ((Fin.snoc (fun _ => u) fun x => w (Real.sqrt v * x + a) : Fin (M + 1) → ℝ → ℝ) k) ∧
      (∀ x, (Fin.snoc (fun _ => u) fun x => w (Real.sqrt v * x + a) : Fin (M + 1) → ℝ → ℝ) k x
        ≤ 0) ∧
      Differentiable ℝ
        ((Fin.snoc (fun _ => u) fun x => w (Real.sqrt v * x + a) : Fin (M + 1) → ℝ → ℝ) k) ∧
      (∀ x, |deriv
        ((Fin.snoc (fun _ => u) fun x => w (Real.sqrt v * x + a) : Fin (M + 1) → ℝ → ℝ) k) x|
        ≤ D) ∧
      -((|u 0| + D * (1 + Real.sqrt (ρ - q))) *
        (1 + if k = Fin.last M then Real.sqrt q * |z| else 0)) ≤
        (Fin.snoc (fun _ => u) fun x => w (Real.sqrt v * x + a) : Fin (M + 1) → ℝ → ℝ) k 0 := by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [Fin.snoc_last, ite_true]
      refine ⟨⟨convex_univ, fun x _ y _ b₁ b₂ h₁ h₂ h₃ => ?_⟩, fun x => hw0 _,
        fun x => ((hwd _).hasDerivAt.comp x (hlin x)).differentiableAt, fun x => ?_, ?_⟩
      · refine (hwc.2 (Set.mem_univ (Real.sqrt v * x + a)) (Set.mem_univ (Real.sqrt v * y + a))
          h₁ h₂ h₃).trans_eq (congrArg w ?_)
        simp only [smul_eq_mul]
        linear_combination a * h₃
      · have h := (hwd (Real.sqrt v * x + a)).hasDerivAt.comp x (hlin x)
        rw [show deriv (fun x => w (Real.sqrt v * x + a)) x = _ from h.deriv, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.sqrt_le_one.2 hv1)).trans (hwD _)
      · rw [mul_zero, zero_add]
        refine le_trans ?_ (hwl a)
        rw [neg_mul]
        gcongr
    · simp only [Fin.snoc_castSucc, (Fin.castSucc_lt_last j).ne, ite_false, add_zero, mul_one]
      refine ⟨huc, hu0, hu1, hD, neg_le_of_abs_le (le_add_of_nonneg_right (by positivity))⟩
  refine ⟨_, fun k => (hU k).1, fun k => (hU k).2.1, fun k => (hU k).2.2.1,
    fun k => (hU k).2.2.2.1, fun k x => ?_, fun {κ h r rBar t} hκ hq d f hf => ?_⟩
  · obtain ⟨-, h0, h1, h2, h3⟩ := hU k
    have h4 := norm_le_norm_zero_add_of_norm_deriv_le h1 h2 x
    rw [Real.norm_of_nonpos (h0 x), Real.norm_of_nonpos (h0 0), Real.norm_eq_abs] at h4
    linarith only [h3, h4]
  · refine (integral_shcherbinaTirozziAuxCavity_eq_smoothed (y := d.1) (z := z) hκ hq
      hu1.continuous.measurable hu0 d.2.1 d.2.2 hf).trans ?_
    congr 2
    funext σ
    simp only [shcherbinaTirozziCavityHamiltonian_def, Fin.sum_univ_castSucc (n := M),
      Fin.snoc_castSucc, Fin.snoc_last, hw, ha, hc]
    ring

/-- **Eq. (3.100):** along the auxiliary cavity path `ν_{t,v}` (`t, v ∈ [0, 1]`), the exponential
moment of the squared last spin satisfies `ν_{t,v}(exp (σ_N² / K)) ≤ K` uniformly in `N, M, t, v,
q, ρ`, where `K` depends only on `κ₀, h₀, D` and an upper bound `R` on `r`. -/
theorem exists_integral_exp_sq_shcherbinaTirozziAuxCavity_last_le (κ₀ h₀ D R : ℝ)
    (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ 16 / κ₀ ≤ K ∧
      ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ) (D₂ : ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → 0 ≤ v → v ≤ 1 → rBar ≤ r → (r : ℝ) ≤ R →
      M ≤ 10 * (N + 1) → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D₂) →
      Integrable (fun w => ∫ p, Real.exp (p.1 (Fin.last N) ^ 2 / K)
        ∂(shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)) auxLaw[N, M, r] ∧
      ∫ w, ∫ p, Real.exp (p.1 (Fin.last N) ^ 2 / K)
        ∂(shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) ∂auxLaw[N, M, r] ≤ K := by
  obtain ⟨K, hK0, hKκ, hK⟩ :=
    exists_integral_exp_sq_shcherbinaTirozziCavity_last_le κ₀ h₀ D R hκ₀
  refine ⟨K, hK0, hKκ, fun N M κ h t v q ρ rBar r u D₂ hκ hh ht0 ht1 hv0 hv1 hrr hrR hM
    huc hu0 hu1 hu2 hD hD₂ => ?_⟩
  let F (w : AuxDis[N, M]) := ∫ p, Real.exp (p.1 (Fin.last N) ^ 2 / K)
    ∂(shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
  -- For each `z`, apply the last-spin bound with one potential per constraint.
  have hz_bd (z : ℝ) : Integrable (fun d => F (d, z)) cavLaw[N, M + 1, r] ∧
      ∫ d, F (d, z) ∂cavLaw[N, M + 1, r] ≤ K := by
    obtain ⟨U, hUc, hU0, hU1, hUD, -, hU⟩ := exists_potentials_integral_shcherbinaTirozziAuxGibbs_eq
      (N := N) (M := M) huc hu0 hu1 hu2 hD hD₂ hv0 hv1 q ρ z
    have hF : (fun d => F (d, z)) = _ := funext fun d => hU (h := h) (hκ₀.trans_le hκ)
      (mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hrr)) d
      (f := fun σ => Real.exp (σ (Fin.last N) ^ 2 / K)) (by fun_prop)
    rw [hF]
    exact hK N (M + 1) κ h t rBar r U hκ hh ht0 ht1 hrr hrR (by omega) hUc hU0 hU1 hUD
  have hFm : Measurable F :=
    measurable_integral_tilted
      (measurable_auxCavity_exponent κ h r rBar t v q ρ hu1.continuous.measurable)
      (by fun_prop : Measurable fun p : ℝ^(N + 1) × ℝ => Real.exp (p.1 (Fin.last N) ^ 2 / K))
  have hFi : Integrable F auxLaw[N, M, r] := by
    refine (integrable_prod_iff' hFm.aestronglyMeasurable).2
      ⟨ae_of_all _ fun z => (hz_bd z).1, ?_⟩
    refine Integrable.of_bound
      (hFm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) K
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (integral_congr_ae (ae_of_all _ fun d => ?_)).trans_le (hz_bd z).2
    exact Real.norm_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)
  refine ⟨hFi, ?_⟩
  change ∫ w, F w ∂auxLaw[N, M, r] ≤ K
  rw [integral_prod_symm _ hFi]
  refine (integral_mono hFi.integral_prod_right (integrable_const K)
    fun z => (hz_bd z).2).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- **Eq. (3.101) (exponential squared-norm bound along `ν_{t,v}` at fixed disorder):** for
`0 ≤ q ≤ ρ ≤ Q`, `rBar ≤ r`, `r - rBar ≤ R_diff`, `M ≤ 10 * (N + 1)`, `κ₀ ≤ κ`, and `|h| ≤ h₀`, the
average of `exp (κ ‖σ‖² / 2)` is at most
`exp (K₀ * ((N + 1) + √(∑_{k,i} g_{k,i}²) + ∑_i g₀_i² + y² + z²))`, with `K₀` depending only on
`κ₀, h₀, D, Q, R_diff`. -/
theorem exists_quenched_exp_half_sq_norm_shcherbinaTirozziAuxCavity_le_exp
    (κ₀ h₀ D Q R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ) (D₂ : ℝ)
      (w : AuxDis[N, M]),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      rBar ≤ r → r - rBar ≤ R_diff → M ≤ 10 * (N + 1) → ConcaveOn ℝ Set.univ u →
      (∀ x, u x ≤ 0) → Differentiable ℝ u → Differentiable ℝ (deriv u) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D₂) → -D ≤ u 0 →
      Integrable (fun p : ℝ^(N + 1) × ℝ => Real.exp (κ / 2 * ‖p.1‖ ^ 2))
          (shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) ∧
        ∫ p, Real.exp (κ / 2 * ‖p.1‖ ^ 2) ∂(shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) ≤
          Real.exp (K₀ * (((N : ℝ) + 1) + Real.sqrt (∑ k, ∑ i, w.1.2.1 k i ^ 2) +
            (∑ i, w.1.2.2 i ^ 2) + w.1.1 ^ 2 + w.2 ^ 2)) := by
  obtain ⟨K, hK, hb⟩ := exists_integral_exp_half_sq_norm_shcherbinaTirozziCavity_le_exp_sum
    κ₀ h₀ |D| R_diff hκ₀ (abs_nonneg D)
  set A : ℝ := |D| * (2 + Real.sqrt Q)
  refine ⟨K + A * (12 + |Q|), by positivity, fun N M κ h t v q ρ rBar r u D₂ w hκ hh ht0 ht1 hv0
    hv1 hq0 hqρ hρQ hrr hR hM huc hu0 hu1 hu2 hD hD₂ huD => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  obtain ⟨U, hUc, hU0, hU1, -, hUl, hU⟩ := exists_potentials_integral_shcherbinaTirozziAuxGibbs_eq
    (N := N) (M := M) huc hu0 hu1 hu2 hD hD₂ hv0 hv1 q ρ w.2
  have hi := (shcherbinaTirozziAuxCavity_state_properties (R_rep := Unit) (N := N) (M := M)
    (h := h) (v := v) (q := q) (ρ := ρ) (K₁ := 2 / κ) hκ0 hrr ht0 ht1 hu1.continuous.measurable hu0
    (by rw [inv_div]; exact half_lt_self hκ0)).2.1 w
  simp only [div_div_eq_mul_div, mul_comm _ κ] at hi
  refine ⟨by simpa only [div_mul_eq_mul_div] using hi, ?_⟩
  rw [hU hκ0 (mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hrr)) w.1
    (f := fun σ => Real.exp (κ / 2 * ‖σ‖ ^ 2)) (by fun_prop)]
  have hA : |u 0| + D * (1 + Real.sqrt (ρ - q)) ≤ A := by
    have h1 : |u 0| ≤ D := abs_le.2 ⟨huD, (hu0 0).trans hD0⟩
    have h2 : Real.sqrt (ρ - q) ≤ Real.sqrt Q :=
      Real.sqrt_le_sqrt ((sub_le_self ρ hq0).trans hρQ)
    dsimp only [A]
    rw [abs_of_nonneg hD0]
    linarith only [h1, mul_le_mul_of_nonneg_left h2 hD0]
  refine (hb N (M + 1) κ h r rBar t w.1.1 U _ w.1.2.1 w.1.2.2 hκ hh ht0 ht1 hrr hR (by omega)
    (fun k => (hU1 k).continuous.measurable) hU0
    (by simpa only [abs_of_nonneg hD0] using hUl)).2.trans (Real.exp_le_exp.2 ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have hqz : Real.sqrt q * |w.2| ≤ 1 + |Q| * w.2 ^ 2 := by
    have h1 := sq_nonneg (Real.sqrt q * |w.2| - 1)
    rw [sub_sq, mul_pow, Real.sq_sqrt hq0, sq_abs] at h1
    linarith only [h1, mul_le_mul_of_nonneg_right ((hqρ.trans hρQ).trans (le_abs_self Q))
      (sq_nonneg w.2), mul_nonneg (abs_nonneg Q) (sq_nonneg w.2)]
  have hM' : ((M + 1 : ℕ) : ℝ) ≤ 11 * ((N : ℝ) + 1) := by exact_mod_cast (by omega : M + 1 ≤ _)
  have hA0 : 0 ≤ A := by positivity
  have h1 := mul_le_mul hA (add_le_add hM' hqz) (by positivity) hA0
  have hT : 0 ≤ ∑ i, w.1.2.2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpos : 0 ≤ K * w.2 ^ 2 + A * ((12 + |Q|) * (Real.sqrt (∑ k, ∑ i, w.1.2.1 k i ^ 2) +
      (∑ i, w.1.2.2 i ^ 2) + w.1.1 ^ 2) + 12 * w.2 ^ 2 + |Q| * ((N : ℝ) + 1) + N) := by positivity
  linarith only [h1, hpos]

/-- **Eq. (3.102):** along `ν_{t,v}`, `ν_{t,v}(exp (‖σ‖² / K₁)) ≤ exp (L (N + 1))` uniformly in
`N, M, t, v` and in `0 ≤ q ≤ ρ ≤ Q`, `rBar ≤ r ≤ R`, `r - rBar ≤ R_diff`, with positive constants
`K₁, L` depending only on `κ₀, h₀, D, Q, R, R_diff`. -/
theorem exists_integral_exp_sq_norm_shcherbinaTirozziAuxCavity_le_exp
    (κ₀ h₀ D Q R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K₁ L : ℝ, 0 < K₁ ∧ 0 < L ∧ 8 / κ₀ ≤ K₁ ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0)
      (u : ℝ → ℝ) (D₂ : ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D₂) → -D ≤ u 0 →
      Integrable (fun w => ∫ p, Real.exp (‖p.1‖ ^ 2 / K₁)
        ∂(shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)) auxLaw[N, M, r] ∧
      ∫ w, ∫ p, Real.exp (‖p.1‖ ^ 2 / K₁) ∂(shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
        ∂auxLaw[N, M, r] ≤ Real.exp (L * (N + 1)) := by
  obtain ⟨K₀, hK₀_nn, hK₀⟩ :=
    exists_quenched_exp_half_sq_norm_shcherbinaTirozziAuxCavity_le_exp κ₀ h₀ D Q R_diff hκ₀
  set K₁ : ℝ := 8 * (K₀ + 1) * (|R| + 1) / κ₀ with hK₁
  have hK₁_pos : 0 < K₁ := by positivity
  have hone : 1 ≤ (K₀ + 1) * (|R| + 1) :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hK₀_nn]) (by linarith only [abs_nonneg R])
  refine ⟨K₁, 6, hK₁_pos, by norm_num, div_le_div_of_nonneg_right (by linarith only [hone]) hκ₀.le,
    fun N M κ h t v q ρ rBar r u D₂ hκ hh ht0 ht1 hv0 hv1 hq0 hqρ hρQ hrr hrR hR hM huc hu0 hu1 hu2
      hD hD₂ huD => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hum : Measurable u := hu1.continuous.measurable
  let G (w : AuxDis[N, M]) := shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w
  have hG : ∀ w, IsProbabilityMeasure (G w) := (shcherbinaTirozziAuxCavity_state_properties
    (R_rep := Unit) (N := N) (M := M) (K₁ := 2 / κ) hκ0 hrr ht0 ht1 hum hu0
    (by rw [inv_div]; exact half_lt_self hκ0)).1
  -- Jensen's inequality with the exponent `s = 2 / (κ K₁) ≤ 1`.
  set s : ℝ := 2 / (κ * K₁) with hs
  have hκK : 8 * ((K₀ + 1) * (|R| + 1)) ≤ κ * K₁ := by
    rw [hK₁, mul_div_assoc', le_div_iff₀ hκ₀, ← mul_assoc, mul_comm κ]
    exact mul_le_mul_of_nonneg_left hκ (by positivity)
  have hs1 : s ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hκK, hone])
  have hsK : s * K₀ ≤ (4 * (|R| + 1))⁻¹ := by
    rw [hs, div_mul_eq_mul_div, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    linarith only [hκK, abs_nonneg R]
  have hs4 : (4 * (|R| + 1))⁻¹ ≤ (1 / 4 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ four_pos (by linarith only [abs_nonneg R])
  have hpt (w : AuxDis[N, M]) : ∫ p, Real.exp (‖p.1‖ ^ 2 / K₁) ∂(G w) ≤
      (Real.exp ((4 * (|R| + 1))⁻¹ * w.1.1 ^ 2) *
        Real.exp ((((N + 1 : ℕ) : ℝ) + Real.sqrt (∑ k, ∑ i, w.1.2.1 k i ^ 2) +
          ∑ i, w.1.2.2 i ^ 2) / 4)) * Real.exp (1 / 4 * w.2 ^ 2) := by
    obtain ⟨hi, hle⟩ := hK₀ N M κ h t v q ρ rBar r u D₂ w hκ hh ht0 ht1 hv0 hv1 hq0 hqρ hρQ hrr hR
      hM huc hu0 hu1 hu2 hD hD₂ huD
    have hj := (integral_rpow_le_rpow_integral (μ := G w) (by positivity) hs1
      (ae_of_all _ fun _ => (Real.exp_pos _).le) hi).2
    have hpow (p : ℝ^(N + 1) × ℝ) :
        Real.exp (κ / 2 * ‖p.1‖ ^ 2) ^ s = Real.exp (‖p.1‖ ^ 2 / K₁) := by
      rw [← Real.exp_mul, hs]
      congr 1
      field_simp
    simp only [hpow] at hj
    refine (hj.trans (Real.rpow_le_rpow (integral_nonneg fun _ => (Real.exp_pos _).le) hle
      (by positivity))).trans ?_
    rw [← Real.exp_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add, Nat.cast_one]
    have hT : 0 ≤ ∑ i, w.1.2.2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right (hsK.trans hs4) (by positivity :
      0 ≤ ((N : ℝ) + 1) + Real.sqrt (∑ k, ∑ i, w.1.2.1 k i ^ 2) + ∑ i, w.1.2.2 i ^ 2)
    linarith only [h1, mul_le_mul_of_nonneg_right hsK (sq_nonneg w.1.1),
      mul_le_mul_of_nonneg_right (hsK.trans hs4) (sq_nonneg w.2)]
  -- The three disorder factors.
  have hy := integral_exp_mul_sq_gaussianReal_le_two (v := r) (l := (4 * (|R| + 1))⁻¹) (by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith only [hrR, le_abs_self R])
  have hz := integral_exp_mul_sq_gaussianReal_le_two (v := 1) (l := 1 / 4) (by norm_num)
  have hrad := integral_exp_shcherbinaTirozzi_radius_div_four_le (N := N + 1) (M := M + 1)
    (by omega)
  have hMaj := (hy.1.mul_prod hrad.1).mul_prod hz.1
  have hFi : Integrable (fun w => ∫ p, Real.exp (‖p.1‖ ^ 2 / K₁) ∂(G w)) auxLaw[N, M, r] :=
    hMaj.mono' (measurable_integral_tilted (measurable_auxCavity_exponent κ h r rBar t v q ρ hum)
      (by fun_prop : Measurable fun p : ℝ^(N + 1) × ℝ =>
        Real.exp (‖p.1‖ ^ 2 / K₁))).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le)]
      exact hpt w)
  refine ⟨hFi, (integral_mono hFi hMaj hpt).trans ?_⟩
  rw [integral_prod_mul (fun d : CavDis[N, M + 1] => Real.exp ((4 * (|R| + 1))⁻¹ * d.1 ^ 2) *
      Real.exp ((((N + 1 : ℕ) : ℝ) + Real.sqrt (∑ k, ∑ i, d.2.1 k i ^ 2) +
        ∑ i, d.2.2 i ^ 2) / 4)) (fun z : ℝ => Real.exp (1 / 4 * z ^ 2)),
    integral_prod_mul (fun y : ℝ => Real.exp ((4 * (|R| + 1))⁻¹ * y ^ 2))
      (fun d : Dis[N + 1, M + 1] => Real.exp ((((N + 1 : ℕ) : ℝ) +
        Real.sqrt (∑ k, ∑ i, d.1 k i ^ 2) + ∑ i, d.2 i ^ 2) / 4))]
  refine (mul_le_mul (mul_le_mul hy.2 hrad.2 (integral_nonneg fun _ => (Real.exp_pos _).le)
    two_pos.le) hz.2 (integral_nonneg fun _ => (Real.exp_pos _).le) (by positivity)).trans ?_
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le) h2e two_pos.le
    (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) N]

/-- The deviation of the overlap of the images of the spins `a, b` under `T` from `ρ` or `q`. -/
local notation "overlapDev[" N ", " T ", " q ", " ρ ", " a ", " b ", " σ "]" =>
  |((N : ℝ) + 1)⁻¹ * ⟪T (Prod.fst (σ a)), T (Prod.fst (σ b))⟫ - if a = b then ρ else q|

/-- **Eqs. (3.97), (3.98), (3.104) for contracted spins:** along `ν_{t,v}` there is a constant `K`,
depending only on `κ₀, h₀, D, Q, R, R_diff`, such that the following holds uniformly in
`N, M, t, v`, in `0 ≤ q ≤ ρ ≤ Q`, `rBar ≤ r ≤ R`, `r - rBar ≤ R_diff`, and in the measurable maps
`T` with `‖T x‖ ≤ ‖x‖`. For any two replicas `a, b`, let `Δ` be
`|(N + 1)⁻¹ ⟪T σ_a, T σ_b⟫ - (ρ if a = b else q)|`. Then
1. `Δ` has all moments for each fixed disorder;
2. `ν_{t,v}(1_{K ≤ Δ}) ≤ exp (-4 (N + 1))`;
3. `ν_{t,v}(Δ^4) ≤ K` and `ν_{t,v}(Δ^8) ≤ K`.

Here `-D ≤ u 0` is Eq. (3.6) at the origin, the only part of (3.6) used. -/
theorem exists_shcherbinaTirozziAuxCavity_contracted_overlap_tails_and_moments
    (κ₀ h₀ D Q R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R_rep : Type*} [Fintype R_rep] [DecidableEq R_rep]
      (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ) (D₂ : ℝ) (a b : R_rep)
      {T : ℝ^(N + 1) → ℝ^(N + 1)}, Measurable T → (∀ x, ‖T x‖ ≤ ‖x‖) →
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D₂) → -D ≤ u 0 →
      (∀ (w : AuxDis[N, M]) (n : ℕ), MemLp (fun σ => overlapDev[N, T, q, ρ, a, b, σ]) n
        (Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)) ∧
        Integrable (fun w => ∫ σ,
          {τ | K ≤ overlapDev[N, T, q, ρ, a, b, τ]}.indicator (fun _ => (1 : ℝ)) σ
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
          auxLaw[N, M, r] ∧
        ∫ w, ∫ σ, {τ | K ≤ overlapDev[N, T, q, ρ, a, b, τ]}.indicator (fun _ => (1 : ℝ)) σ
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r] ≤ Real.exp (-4 * ((N : ℝ) + 1)) ∧
        Integrable (fun w => ∫ σ, overlapDev[N, T, q, ρ, a, b, σ] ^ 4
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
          auxLaw[N, M, r] ∧
        ∫ w, ∫ σ, overlapDev[N, T, q, ρ, a, b, σ] ^ 4
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r] ≤ K ∧
        Integrable (fun w => ∫ σ, overlapDev[N, T, q, ρ, a, b, σ] ^ 8
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
          auxLaw[N, M, r] ∧
        ∫ w, ∫ σ, overlapDev[N, T, q, ρ, a, b, σ] ^ 8
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r] ≤ K := by
  obtain ⟨K₁, L, hK₁, hL, hK₁_ge₀, h3102⟩ :=
    exists_integral_exp_sq_norm_shcherbinaTirozziAuxCavity_le_exp κ₀ h₀ D Q R R_diff hκ₀
  let B : ℝ := 2 ^ 7 * (2 ^ 7 * K₁ ^ 8 * (8 ^ 8 + L ^ 8) + max Q 0 ^ 8)
  let K : ℝ := max (K₁ * (L + 5) + max Q 0 + 1) (1 + B)
  refine ⟨K, lt_max_of_lt_left (by positivity), fun {R_rep} _ _ N M κ h t v q ρ rBar r u D₂ a b T
    hTm hT hκ hh ht0 ht1 hv0 hv1 hq0 hqρ hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD => ?_⟩
  let G_aux (w : AuxDis[N, M]) := shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w
  have hQ : 0 ≤ Q := hq0.trans (hqρ.trans hρQ)
  obtain ⟨hprob, hsi, hν⟩ := shcherbinaTirozziAuxCavity_state_properties (R_rep := R_rep) (N := N)
    (M := M) (h := h) (hκ₀.trans_le hκ) hrr ht0 ht1 hu1.continuous.measurable hu0
    (inv_lt_of_div_le_of_one_lt hκ₀ hκ (by norm_num) hK₁_ge₀) (r := r) (v := v) (q := q) (ρ := ρ)
  have (w : AuxDis[N, M]) : IsProbabilityMeasure (G_aux w) := hprob w
  obtain ⟨hEi, hE⟩ := h3102 N M κ h t v q ρ rBar r u D₂ hκ hh ht0 ht1 hv0 hv1 hq0 hqρ
    hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD
  have htarget : |if a = b then ρ else q| ≤ Q := by
    split <;> rw [abs_of_nonneg (by linarith)] <;> linarith
  have hTf : Measurable fun p : ℝ^(N + 1) × ℝ => T p.1 := hTm.comp measurable_fst
  obtain ⟨htail, ⟨h4i, h4⟩, h8i, h8⟩ := integral_integral_pi_overlap_tail_and_pow_le_of_exp_moment
    auxLaw[N, M, r] G_aux hν hTf (s := fun p : ℝ^(N + 1) × ℝ => ‖p.1‖ ^ 2 / K₁) hK₁
    (fun p => by
      rw [mul_div_cancel₀ _ hK₁.ne']
      exact pow_le_pow_left₀ (norm_nonneg _) (hT p.1) 2)
    hsi hEi hL.le (le_add_of_nonneg_left (Nat.cast_nonneg N)) hE a b htarget
  obtain ⟨hSi, hS⟩ := htail K (lt_max_of_lt_left (by rw [max_eq_left hQ]; exact lt_add_one _))
  have hBK : 1 + 2 ^ 7 * (2 ^ 7 * K₁ ^ 8 * (8 ^ 8 + L ^ 8) + Q ^ 8) ≤ K :=
    le_max_of_le_right (by dsimp only [B]; rw [max_eq_left hQ])
  have hmem (w) (n : ℕ) : MemLp (fun σ => overlapDev[N, T, q, ρ, a, b, σ]) n
      (Measure.pi fun _ : R_rep => G_aux w) :=
    (memLp_bilin_sub_pi_of_integrable_exp_sq_norm (G_aux w) (((N : ℝ) + 1)⁻¹ • innerSL ℝ)
      measurable_fst.aestronglyMeasurable hK₁ (hsi w) hTf.aestronglyMeasurable
      hTf.aestronglyMeasurable (fun p => hT p.1) (fun p => hT p.1) _ a b n).abs
  exact ⟨hmem, hSi, hS, h4i, h4.trans hBK, h8i, h8.trans (by linarith)⟩

/-- **Eqs. (3.97), (3.98), (3.104):** along `ν_{t,v}` there is a constant `K`, depending only on
`κ₀, h₀, D, Q, R, R_diff`, such that uniformly in `N, M, t, v`, in `0 ≤ q ≤ ρ ≤ Q`,
`rBar ≤ r ≤ R`, `r - rBar ≤ R_diff`, and for any two replicas `a, b`, writing `Δ` for
`|R_{a,b} - (ρ if a = b else q)|`:
1. `ν_{t,v}(1_{K ≤ Δ}) ≤ exp (-4 (N + 1))`;
2. `ν_{t,v}(Δ^4) ≤ K` and `ν_{t,v}(Δ^8) ≤ K`.

Here `-D ≤ u 0` is Eq. (3.6) at the origin, the only part of (3.6) used. -/
theorem exists_shcherbinaTirozziAuxCavity_overlap_tails_and_moments
    (κ₀ h₀ D Q R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {R_rep : Type*} [Fintype R_rep] [DecidableEq R_rep]
      (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ) (D₂ : ℝ) (a b : R_rep),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D₂) → -D ≤ u 0 →
      Integrable (fun w => ∫ σ,
          {τ | K ≤ |((N : ℝ) + 1)⁻¹ * ⟪(τ a).1, (τ b).1⟫ - if a = b then ρ else q|}.indicator
            (fun _ => (1 : ℝ)) σ
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
          auxLaw[N, M, r] ∧
        ∫ w, ∫ σ,
          {τ | K ≤ |((N : ℝ) + 1)⁻¹ * ⟪(τ a).1, (τ b).1⟫ - if a = b then ρ else q|}.indicator
            (fun _ => (1 : ℝ)) σ
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r] ≤ Real.exp (-4 * ((N : ℝ) + 1)) ∧
        Integrable (fun w => ∫ σ,
          |((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q| ^ 4
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
          auxLaw[N, M, r] ∧
        ∫ w, ∫ σ, |((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q| ^ 4
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r] ≤ K ∧
        Integrable (fun w => ∫ σ,
          |((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q| ^ 8
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
          auxLaw[N, M, r] ∧
        ∫ w, ∫ σ, |((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q| ^ 8
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r] ≤ K := by
  obtain ⟨K, hK, h⟩ := exists_shcherbinaTirozziAuxCavity_contracted_overlap_tails_and_moments
    κ₀ h₀ D Q R R_diff hκ₀
  exact ⟨K, hK, fun N M κ h' t v q ρ rBar r u D₂ a b hκ hh ht0 ht1 hv0 hv1 hq0 hqρ hρQ hrr hrR
    hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD => (h N M κ h' t v q ρ rBar r u D₂ a b measurable_id
      (fun _ => le_rfl) hκ hh ht0 ht1 hv0 hv1 hq0 hqρ hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2
      hD hD₂ huD).2⟩

end TailAndMomentBounds

end SpinGlasses
