/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSqBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaExpMomentTail

import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityTails
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityGibbs

/-!
# The Shcherbina--Tirozzi model: moments of last spins along `ν_{t,v}`

Eq. (3.100) of Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, bounds an
exponential moment of the square of the last spin along the auxiliary cavity path
(`exists_integral_exp_sq_shcherbinaTirozziAuxCavity_last_le`). With the model-free bound
`MeasureTheory.integrable_and_integral_pi_prod_sq_le_of_exp_sq` it gives a uniform second moment
of a product of last spins.

## Main declarations

* `SpinGlasses.exists_integral_shcherbinaTirozziAuxCavity_prod_last_sq_le`: uniform second
  moment of a product of any finite number of last spins.
* `SpinGlasses.exists_integral_shcherbinaTirozziAuxCavity_prod_last_pow_four_le`: the same for the
  fourth moment.
* `SpinGlasses.exists_integral_shcherbinaTirozziAuxCavity_mul_prod_last_sq_le`: the fourth moment
  of an observable controls the second moment of its product with last spins.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal Topology RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- Under `ν_{t,s}`, the second moment of a product of last spins, read on any nonempty finite
family of replicas with repetitions allowed, is bounded in terms of the constant of Eq. (3.100)
and the number of factors only. -/
theorem integral_shcherbinaTirozziAuxCavity_prod_last_sq_le_of_exp_sq
    {R_big I : Type*} [Fintype R_big] [Fintype I] [Nonempty I] {N M : ℕ}
    {κ h t s q ρ rBar K_last : ℝ} {r : ℝ≥0} {u : ℝ → ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hrr : rBar ≤ r) (hum : Measurable u) (hu0 : ∀ x, u x ≤ 0)
    (hK_last_pos : 0 < K_last) (ha_last : K_last⁻¹ < κ)
    (a : I → R_big) :
    Integrable (fun w => ∫ p, Real.exp (p.1 (Fin.last N) ^ 2 / K_last)
        ∂(shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w))
      auxLaw[N, M, r] →
    ∫ w, ∫ p, Real.exp (p.1 (Fin.last N) ^ 2 / K_last)
        ∂(shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)
      ∂auxLaw[N, M, r] ≤ K_last →
    Integrable (fun w => ∫ σ, (∏ z, (σ (a z)).1 (Fin.last N)) ^ 2
        ∂(Measure.pi fun _ : R_big => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w))
        auxLaw[N, M, r] ∧
      ∫ w, ∫ σ, (∏ z, (σ (a z)).1 (Fin.last N)) ^ 2
        ∂(Measure.pi fun _ : R_big => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)
        ∂auxLaw[N, M, r] ≤
          (Fintype.card I).factorial * K_last ^ (Fintype.card I + 1) := by
  intro hlast_i hlast_le
  let G_aux (w : AuxDis[N, M]) := shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w
  have hκ0 : 0 < κ := (inv_pos.mpr hK_last_pos).trans ha_last
  have hstate := shcherbinaTirozziAuxCavity_state_properties (R_rep := R_big) (N := N) (M := M)
    (h := h) hκ0 hrr ht0 ht1 hum hu0 ha_last (r := r) (v := s) (q := q) (ρ := ρ)
  have (w : AuxDis[N, M]) : IsProbabilityMeasure (G_aux w) := hstate.1 w
  have hcoord : Measurable fun p : ℝ^(N + 1) × ℝ => p.1 (Fin.last N) := by
    fun_prop
  have hexp (w : AuxDis[N, M]) : Integrable (fun p : ℝ^(N + 1) × ℝ =>
      Real.exp (p.1 (Fin.last N) ^ 2 / K_last)) (G_aux w) := by
    refine (hstate.2.1 w).mono'
      ((hcoord.pow_const 2).div_const K_last).exp.aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    refine div_le_div_of_nonneg_right ?_ hK_last_pos.le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le p.1 (Fin.last N)) 2
  set m := Fintype.card I with hm
  let C : ℝ := (m - 1).factorial * K_last ^ m * m
  have hC : C = m.factorial * K_last ^ m := by
    dsimp only [C]
    rw [← Nat.mul_factorial_pred (n := m) Fintype.card_ne_zero, Nat.cast_mul]
    ring
  have hmom (w : AuxDis[N, M]) :
      ∫ σ : R_big → ℝ^(N + 1) × ℝ, (∏ z, (σ (a z)).1 (Fin.last N)) ^ 2
          ∂(Measure.pi fun _ : R_big => G_aux w) ≤
        C * ∫ p : ℝ^(N + 1) × ℝ, Real.exp (p.1 (Fin.last N) ^ 2 / K_last) ∂(G_aux w) := by
    have h := (integrable_and_integral_pi_prod_sq_le_of_exp_sq (fun _ : R_big => G_aux w) a
      (X := fun _ p => p.1 (Fin.last N)) (fun _ => hcoord) hK_last_pos fun _ => hexp w).2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hm] at h
    exact h.trans_eq (by dsimp only [C]; ring)
  have hprodm : Measurable fun σ : R_big → ℝ^(N + 1) × ℝ =>
      (∏ z, (σ (a z)).1 (Fin.last N)) ^ 2 :=
    (Finset.measurable_prod _ fun z _ => hcoord.comp (measurable_pi_apply (a z))).pow_const 2
  have hdom := hlast_i.const_mul C
  have hint : Integrable (fun w => ∫ σ : R_big → ℝ^(N + 1) × ℝ,
      (∏ z, (σ (a z)).1 (Fin.last N)) ^ 2 ∂(Measure.pi fun _ : R_big => G_aux w))
      auxLaw[N, M, r] :=
    hdom.mono' (hstate.2.2 _ hprodm).aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact hmom w)
  refine ⟨hint, (integral_mono hint hdom hmom).trans ?_⟩
  rw [integral_const_mul, pow_succ, ← mul_assoc, ← hC]
  exact mul_le_mul_of_nonneg_left hlast_le (by dsimp only [C]; positivity)

/-- The second moment of a product of last spins is uniformly bounded along the auxiliary
path. The constant depends on the number of factors, and the labels can repeat. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_prod_last_sq_le
    (I : Type*) [Fintype I] (κ₀ h₀ D R : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {J : Type*} [Fintype J]
      (N M : ℕ) (κ h t s q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ) (D₂ : ℝ) (a : I → J),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → rBar ≤ r →
      (r : ℝ) ≤ R → M ≤ 10 * (N + 1) → ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D₂) →
      (∀ w : AuxDis[N, M], MemLp (fun σ => ∏ z, (σ (a z)).1 (Fin.last N)) 2
        (Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)) ∧
      Integrable (fun w => ∫ σ, (∏ z, (σ (a z)).1 (Fin.last N)) ^ 2
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w))
        auxLaw[N, M, r] ∧
      ∫ w, ∫ σ, (∏ z, (σ (a z)).1 (Fin.last N)) ^ 2
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)
        ∂auxLaw[N, M, r] ≤ K := by
  obtain ⟨L, hL, hLκ, hlast⟩ :=
    exists_integral_exp_sq_shcherbinaTirozziAuxCavity_last_le κ₀ h₀ D R hκ₀
  let C : ℝ := (Fintype.card I).factorial * L ^ (Fintype.card I + 1)
  refine ⟨max 1 C, lt_max_of_lt_left one_pos, ?_⟩
  intro J _ N M κ h t s q ρ rBar r u D₂ a hκ hh ht hs hrr hrR hM hconc hu0 hu1 hu2 hDu hD₂
  let G (w : AuxDis[N, M]) := shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w
  let Y (σ : J → ℝ^(N + 1) × ℝ) := ∏ z, (σ (a z)).1 (Fin.last N)
  have hκpos := hκ₀.trans_le hκ
  have hL_lt : L⁻¹ < κ := inv_lt_of_div_le_of_one_lt hκ₀ hκ (by norm_num) hLκ
  have hstate := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := J) (N := N) (M := M) (h := h) (r := r) (v := s) (q := q) (ρ := ρ)
    hκpos hrr ht.1 ht.2 hu1.continuous.measurable hu0 hL_lt
  have (w : AuxDis[N, M]) : IsProbabilityMeasure (G w) := hstate.1 w
  have hYm : Measurable Y := Finset.measurable_prod _ fun z _ =>
    ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable.comp
      measurable_fst).comp (measurable_pi_apply (a z))
  have hsq : Integrable (fun w => ∫ σ, Y σ ^ 2 ∂(Measure.pi fun _ : J => G w)) auxLaw[N, M, r] ∧
      (∫ w, ∫ σ, Y σ ^ 2 ∂(Measure.pi fun _ : J => G w) ∂auxLaw[N, M, r]) ≤ max 1 C := by
    rcases isEmpty_or_nonempty I with hI | hI
    · have h1 (σ : J → ℝ^(N + 1) × ℝ) : Y σ ^ 2 = 1 := by
        simp only [Y, Finset.univ_eq_empty, Finset.prod_empty, one_pow]
      simp only [h1, integral_const, probReal_univ, one_smul]
      exact ⟨integrable_const _, le_max_left _ _⟩
    obtain ⟨hEi, hEb⟩ := hlast N M κ h t s q ρ rBar r u D₂ hκ hh ht.1 ht.2 hs.1 hs.2 hrr hrR
      hM hconc hu0 hu1 hu2 hDu hD₂
    have h := integral_shcherbinaTirozziAuxCavity_prod_last_sq_le_of_exp_sq (N := N) (M := M)
      (h := h) (s := s) (q := q) (ρ := ρ) ht.1 ht.2 hrr hu1.continuous.measurable hu0 hL hL_lt a
      hEi hEb
    exact ⟨h.1, h.2.trans (le_max_right _ _)⟩
  have hYi (w : AuxDis[N, M]) : Integrable (fun σ => Y σ ^ 2) (Measure.pi fun _ : J => G w) := by
    rcases isEmpty_or_nonempty I with hI | hI
    · have h1 (σ : J → ℝ^(N + 1) × ℝ) : Y σ ^ 2 = 1 := by
        simp only [Y, Finset.univ_eq_empty, Finset.prod_empty, one_pow]
      simp only [h1]
      exact integrable_const _
    have hcoord : Measurable fun p : ℝ^(N + 1) × ℝ => p.1 (Fin.last N) := by
      fun_prop
    have hexp : Integrable (fun p : ℝ^(N + 1) × ℝ =>
        Real.exp (p.1 (Fin.last N) ^ 2 / L)) (G w) := by
      refine (hstate.2.1 w).mono' ((hcoord.pow_const 2).div_const L).exp.aestronglyMeasurable
        (ae_of_all _ fun p => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      refine div_le_div_of_nonneg_right ?_ hL.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le p.1 (Fin.last N)) 2
    exact (integrable_and_integral_pi_prod_sq_le_of_exp_sq (fun _ : J => G w) a
      (X := fun _ p => p.1 (Fin.last N)) (fun _ => hcoord) hL fun _ => hexp).1
  exact ⟨fun w => (memLp_two_iff_integrable_sq hYm.aestronglyMeasurable).2 (hYi w), hsq⟩

/-- The fourth moment of a product of last spins is uniformly bounded along the auxiliary path. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_prod_last_pow_four_le
    (I : Type*) [Fintype I] (κ₀ h₀ D R : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {J : Type*} [Fintype J]
      (N M : ℕ) (κ h t s q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ) (D₂ : ℝ) (a : I → J),
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → rBar ≤ r →
      (r : ℝ) ≤ R → M ≤ 10 * (N + 1) → ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D₂) →
      (∀ w : AuxDis[N, M], MemLp (fun σ => ∏ z, (σ (a z)).1 (Fin.last N)) 4
        (Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)) ∧
      Integrable (fun w => ∫ σ, (∏ z, (σ (a z)).1 (Fin.last N)) ^ 4
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w))
        auxLaw[N, M, r] ∧
      ∫ w, ∫ σ, (∏ z, (σ (a z)).1 (Fin.last N)) ^ 4
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)
        ∂auxLaw[N, M, r] ≤ K := by
  obtain ⟨K, hK, h⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_prod_last_sq_le (I × Fin 2) κ₀ h₀ D R hκ₀
  refine ⟨K, hK, fun {J} _ N M κ h' t s q ρ rBar r u D₂ a hκ hh ht hs hrr hrR hM hconc hu0 hu1 hu2
    hDu hD₂ => ?_⟩
  obtain ⟨hLp, hi, hb⟩ := h N M κ h' t s q ρ rBar r u D₂ (fun z => a z.1) hκ hh ht hs hrr hrR hM
    hconc hu0 hu1 hu2 hDu hD₂
  have h4 (σ : J → ℝ^(N + 1) × ℝ) : (∏ z : I × Fin 2, (σ (a z.1)).1 (Fin.last N)) ^ 2 =
      (∏ z, (σ (a z)).1 (Fin.last N)) ^ 4 := by
    rw [Fintype.prod_prod_type]
    simp only [Fin.prod_univ_two, ← sq, Finset.prod_pow, ← pow_mul, Nat.reducePow]
  simp only [h4] at hi hb
  have hm : Measurable fun σ : J → ℝ^(N + 1) × ℝ => ∏ z, (σ (a z)).1 (Fin.last N) := by fun_prop
  refine ⟨fun w => (integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num)
    (by norm_num)).1 ?_, hi, hb⟩
  have hw := (hLp w).integrable_sq
  simp only [h4] at hw
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs,
    (show Even 4 by decide).pow_abs] using hw

/-- The second moment of an observable times a product of last spins is bounded by the square root
of the fourth moment of the observable along the auxiliary path. The labels can repeat. -/
theorem exists_integral_shcherbinaTirozziAuxCavity_mul_prod_last_sq_le
    (I : Type*) [Fintype I] (κ₀ h₀ D R : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {J : Type*} [Fintype J]
      (N M : ℕ) (κ h t s q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ) (D₂ : ℝ) (a : I → J)
      {F : (J → ℝ^(N + 1) × ℝ) → ℝ},
      κ₀ ≤ κ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → rBar ≤ r →
      (r : ℝ) ≤ R → M ≤ 10 * (N + 1) → ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D₂) →
      Measurable F →
      (∀ w : AuxDis[N, M], MemLp F 4
        (Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)) →
      Integrable (fun w => ∫ σ, F σ ^ 4
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w))
        auxLaw[N, M, r] →
      Integrable (fun w => ∫ σ, (F σ * ∏ z, (σ (a z)).1 (Fin.last N)) ^ 2
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w))
        auxLaw[N, M, r] ∧
      ∫ w, ∫ σ, (F σ * ∏ z, (σ (a z)).1 (Fin.last N)) ^ 2
        ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)
        ∂auxLaw[N, M, r] ≤
        K * √(∫ w, ∫ σ, F σ ^ 4
          ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)
          ∂auxLaw[N, M, r]) := by
  obtain ⟨K, hK, hY⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_prod_last_pow_four_le I κ₀ h₀ D R hκ₀
  refine ⟨√K, Real.sqrt_pos.2 hK, ?_⟩
  intro J _ N M κ h t s q ρ rBar r u D₂ a F hκ hh ht hs hrr hrR hM hconc hu0 hu1 hu2 hD₁ hD₂ hF
    hFLp hFi
  obtain ⟨hYLp, hYi, hYb⟩ := hY N M κ h t s q ρ rBar r u D₂ a hκ hh ht hs hrr hrR hM hconc hu0 hu1
    hu2 hD₁ hD₂
  have hκpos := hκ₀.trans_le hκ
  have hstate := shcherbinaTirozziAuxCavity_state_properties
    (R_rep := J) (N := N) (M := M) (h := h) (r := r) (v := s) (q := q) (ρ := ρ)
    hκpos hrr ht.1 ht.2 hu1.continuous.measurable hu0
    (show (κ⁻¹ + 1)⁻¹ < κ from inv_lt_of_inv_lt₀ hκpos (by linarith))
  have h4 (x : ℝ) : (x ^ 2) ^ 2 = x ^ 4 := by ring
  have hsq {f : (J → ℝ^(N + 1) × ℝ) → ℝ} {μ : Measure (J → ℝ^(N + 1) × ℝ)} (hf : MemLp f 4 μ) :
      MemLp (fun σ => f σ ^ 2) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).2 ?_
    simpa only [Pi.pow_apply, h4, Real.norm_eq_abs, (show Even 4 by decide).pow_abs]
      using hf.integrable_norm_pow (by decide)
  have hA := Real.sq_sqrt (show 0 ≤ ∫ w, ∫ σ, F σ ^ 4
    ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w) ∂auxLaw[N, M, r]
    from integral_nonneg fun _ => integral_nonneg fun _ => by positivity)
  have h := abs_integral_integral_mul_le_of_integral_sq_le
    (U := fun _ σ => F σ ^ 2) (V := fun _ σ => (∏ z, (σ (a z)).1 (Fin.last N)) ^ 2)
    (fun w => hsq (hFLp w)) (fun w => hsq (hYLp w))
    (hstate.2.2 _ ((hF.pow_const 2).mul (by fun_prop))).aestronglyMeasurable
    (by simpa only [h4] using hFi) (by simpa only [h4] using hYi) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg K)
    (by simpa only [h4] using hA.ge)
    (by simpa only [Real.sq_sqrt hK.le, h4] using hYb)
  simp only [mul_pow]
  exact ⟨h.1, (le_abs_self _).trans (h.2.trans_eq (mul_comm _ _))⟩

end SpinGlasses
