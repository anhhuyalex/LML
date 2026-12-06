/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ExpIteratedDeriv
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivDiv
import LeanMachineLearning.ForMathlib.Analysis.Normed.LipschitzGrowth
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.GibbsVariance
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.ConfinementScaling
import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds

public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavitySecondOrder
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityOverlapProductRate
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSAccuracy

/-!
# The Shcherbina--Tirozzi model: Theorem 3.2.14

The replica-symmetric equations hold with accuracy `K/(N+1)` (Talagrand, *Spin Glasses*, Vol. I,
Theorem 3.2.14, Eq. (3.118)). The proof compares the averages at the two ends of the auxiliary
path to second order (Eqs. (3.119) and (3.120)), turns this into estimates of the terms of
Proposition 3.2.1, and integrates the derivative along the cavity path. The estimates are proved
for confinement in a bounded range, where the variance gap is uniform, and then rescaled.

## Main declarations

* `SpinGlasses.exists_abs_sub_shcherbinaTirozziAuxCavity_prod_last_le`: Eq. (3.119).
* `SpinGlasses.exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le_div`: the replaced terms
  of Proposition 3.2.1 at rate `1/(N+1)`.
* `SpinGlasses.exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div`: Eq. (3.118), for
  any finite set of replicas.
* `SpinGlasses.exists_shcherbinaTirozzi_rsEquations_accuracy_div`: the replica-symmetric
  equations with accuracy `K/(N+1)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix NNReal Topology RealInnerProductSpace

namespace SpinGlasses

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

/-- The disorder `(y, g, g₀)` of the cavity system. -/
local notation "Dis[" N ", " M "]" => ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))

/-- The law of the cavity disorder, with `y ~ 𝒩(0, r)`. -/
local notation "cavLaw[" N ", " M ", " r "]" =>
  Measure.prod (gaussianReal 0 r)
    (Measure.prod (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))

local notation "cfield[" N ", " t ", " g ", " k ", " σ "]" =>
  (Real.sqrt (N + 1))⁻¹ * ((∑ i : Fin N, g k (Fin.castSucc i) * σ (Fin.castSucc i)) +
    Real.sqrt t * (g k (Fin.last N) * σ (Fin.last N)))

/-! ### The marked average at the two ends -/

/-- The ratios of the first two derivatives of the Boltzmann weight to the weight. -/
theorem iteratedDeriv_exp_comp_one_two_div {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u)) (x : ℝ) :
    iteratedDeriv 1 (fun y => Real.exp (u y)) x / Real.exp (u x) = deriv u x ∧
      iteratedDeriv 2 (fun y => Real.exp (u y)) x / Real.exp (u x) =
        deriv (deriv u) x + deriv u x ^ 2 := by
  have h1 : deriv (fun y => Real.exp (u y)) = fun y => Real.exp (u y) * deriv u y :=
    funext fun y => ((hu y).hasDerivAt.exp).deriv
  have h2 : deriv (deriv fun y => Real.exp (u y)) x =
      Real.exp (u x) * deriv u x * deriv u x + Real.exp (u x) * deriv (deriv u) x := by
    rw [h1]
    exact (((hu x).hasDerivAt.exp).mul (hu' x).hasDerivAt).deriv
  have he := (Real.exp_pos (u x)).ne'
  constructor
  · rw [iteratedDeriv_one, h1]
    exact mul_div_cancel_left₀ _ he
  · rw [iteratedDeriv_succ, iteratedDeriv_one, h2]
    field_simp
    ring

/-- At `v = 1` the auxiliary thermal variable drops out: the marked average is the average of the
cavity system with `M + 1` constraints, with the marks read on the last constraint. -/
theorem shcherbinaTirozziAuxCavityMarked_one {L : Type*} [Fintype L] {n : ℕ} {D : ℝ} {N M : ℕ}
    {κ h : ℝ} (hκ : 0 < κ) (r : ℝ≥0) {rBar : ℝ} (hrr : rBar ≤ r) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t ≤ 1) (q ρ : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu₀ : ∀ x, u x ≤ 0)
    (hDu : ∀ x, |deriv u x| ≤ D)
    (hud : ∀ j < n, Differentiable ℝ (iteratedDeriv j u))
    (huD : ∀ j, 1 ≤ j → j ≤ n → ∀ x, |iteratedDeriv j u x| ≤ D)
    {g : (L → ℝ^(N + 1)) → ℝ} (hg : Measurable g) {C_g : ℝ} {m : ℕ}
    (hgb : ∀ σ, |g σ| ≤ C_g * ∏ i, (1 + ‖σ i‖) ^ m) (e : L → ℕ) (he : ∀ i, e i ≤ n) :
    let U (x : ℝ) := Real.exp (u x)
    shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g e 1 =
      ∫ d, ∫ σ : L → ℝ^(N + 1), g σ *
          ∏ i, iteratedDeriv (e i) U cfield[N, t, d.2.1, Fin.last M, σ i] /
            U cfield[N, t, d.2.1, Fin.last M, σ i]
        ∂(Measure.pi fun _ : L => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 u d.2.1 d.2.2 x)
        ∂cavLaw[N, M + 1, r] := by
  intro U
  have hum : Measurable u := hu.continuous.measurable
  have hUm : Measurable U := Real.measurable_exp.comp hum
  obtain ⟨C_U, hC_U, hexp⟩ := exists_abs_iteratedDeriv_exp_comp_le_of_forall_abs_le n D
  obtain ⟨-, hUb⟩ := hexp u hud huD
  let ψ (i : L) (x : ℝ) := iteratedDeriv (e i) U x / U x
  have hψm (i : L) : Measurable (ψ i) := (hUm.iteratedDeriv (e i)).div hUm
  have hψb (i : L) (x : ℝ) : |ψ i x| ≤ C_U := by
    have hpos : 0 < U x := Real.exp_pos (u x)
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact hUb (e i) (he i) x
  let S (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
    Real.sqrt 1 * ((Real.sqrt (N + 1))⁻¹ *
      ((∑ i : Fin N, w (Sum.inl i.castSucc) * p.1 i.castSucc) +
        Real.sqrt t * (w (Sum.inl (Fin.last N)) * p.1 (Fin.last N)))) +
      Real.sqrt (1 - 1) * (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
  let G_obs (w : Fin (N + 1) ⊕ Unit → ℝ) (σ : L → ℝ^(N + 1) × ℝ) :=
    g (fun i => (σ i).1) * ∏ i, ψ i (S w (σ i))
  have hSm : Measurable fun p : (Fin (N + 1) ⊕ Unit → ℝ) × (ℝ^(N + 1) × ℝ) => S p.1 p.2 := by
    have hw (k : Fin (N + 1) ⊕ Unit) :
        Measurable fun p : (Fin (N + 1) ⊕ Unit → ℝ) × (ℝ^(N + 1) × ℝ) => p.1 k :=
      (measurable_pi_apply k).comp measurable_fst
    have hx (i : Fin (N + 1)) :
        Measurable fun p : (Fin (N + 1) ⊕ Unit → ℝ) × (ℝ^(N + 1) × ℝ) => p.2.1 i :=
      (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).measurable.comp
        measurable_snd.fst
    exact ((((Finset.measurable_sum _ fun i _ => (hw (Sum.inl i.castSucc)).mul
      (hx i.castSucc)).add (((hw (Sum.inl (Fin.last N))).mul (hx (Fin.last N))).const_mul
        _)).const_mul _).const_mul _).add
      ((((hw (Sum.inr ())).const_mul _).add
        (measurable_snd.snd.const_mul _)).const_mul _)
  have hGm : Measurable fun p : (Fin (N + 1) ⊕ Unit → ℝ) × (L → ℝ^(N + 1) × ℝ) =>
      G_obs p.1 p.2 := by
    refine (hg.comp (measurable_pi_iff.2 fun i => measurable_fst.comp
      ((measurable_pi_apply i).comp measurable_snd))).mul
      (Finset.measurable_prod _ fun i _ => (hψm i).comp ?_)
    exact hSm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hGb (w : Fin (N + 1) ⊕ Unit → ℝ) (σ : L → ℝ^(N + 1) × ℝ) :
      |G_obs w σ| ≤ |C_g| * C_U ^ Fintype.card L * ∏ i, (1 + ‖σ i‖) ^ m := by
    have hg' := abs_comp_le_prod_of_injective hgb (g := Prod.fst) norm_fst_le
      Function.injective_id σ
    have hp : |∏ i, ψ i (S w (σ i))| ≤ C_U ^ Fintype.card L :=
      Finset.univ.abs_prod_le_pow_card fun i _ => hψb i _
    dsimp only [G_obs]
    rw [abs_mul, mul_right_comm]
    exact mul_le_mul hg' hp (abs_nonneg _) ((abs_nonneg _).trans hg')
  have hint := integrable_shcherbinaTirozziAuxCavity_shared (N := N) (M := M) (h := h) hκ r hrr
    ht₀ ht₁ zero_le_one le_rfl q ρ hu hu₀ hDu (G_obs := G_obs) hGm hGb
  have hshared := integral_shcherbinaTirozziAuxCavity_eq_shared (N := N) (M := M) (h := h) r
    rBar t 1 q ρ u G_obs hint
  refine Eq.trans (Eq.trans ?_ hshared) ?_
  · rfl
  let G (d : Dis[N, M + 1]) :=
    ∫ σ : L → ℝ^(N + 1), g σ * ∏ i, ψ i cfield[N, t, d.2.1, Fin.last M, σ i]
      ∂(Measure.pi fun _ : L => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 u d.2.1 d.2.2 x)
  refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans
    ((integral_fun_fst (ν := gaussianReal 0 1) G).trans (by rw [probReal_univ, one_smul]))
  have hS1 (x : ℝ^(N + 1) × ℝ) :
      S (Sum.elim (p.1.2.1 (Fin.last M)) fun _ : Unit => p.2) x =
        cfield[N, t, p.1.2.1, Fin.last M, x.1] := by
    simp only [S, Sum.elim_inl, Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul,
      add_zero]
  have hE : (fun x : ℝ^(N + 1) × ℝ =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 u
          (fun j => p.1.2.1 j.castSucc) p.1.2.2 x.1 +
        u (Real.sqrt 1 * ((Real.sqrt (N + 1))⁻¹ *
            ((∑ i : Fin N, p.1.2.1 (Fin.last M) i.castSucc * x.1 i.castSucc) +
              Real.sqrt t * (p.1.2.1 (Fin.last M) (Fin.last N) * x.1 (Fin.last N)))) +
          Real.sqrt (1 - 1) * (Real.sqrt q * p.2 + Real.sqrt (ρ - q) * x.2))) =
      fun x => (-shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 u p.1.2.1 p.1.2.2 x.1) +
        (0 : ℝ → ℝ) x.2 := funext fun x => by
    simp only [Real.sqrt_one, one_mul, sub_self, Real.sqrt_zero, zero_mul, add_zero]
    rw [neg_shcherbinaTirozziCavityHamiltonian_succ]
    simp only [Pi.zero_apply, add_zero]
  have h := integral_pi_tilted_prod_add_mul (μ := (volume : Measure (ℝ^(N + 1))))
    (ν := gaussianReal 0 1) (ι := L)
    (fun x => -shcherbinaTirozziCavityHamiltonian κ h r rBar t p.1.1 u p.1.2.1 p.1.2.2 x)
    (0 : ℝ → ℝ)
    (fun a : L → ℝ^(N + 1) => g a * ∏ i, ψ i cfield[N, t, p.1.2.1, Fin.last M, a i])
    (fun _ => 1)
  dsimp only [G_obs, G]
  simp only [hS1, hE]
  simpa using h

/-- At `v = 0` with all orders zero, the thermal variables drop out of the marked average. -/
private theorem shcherbinaTirozziAuxCavityMarked_zero_of_factor {L : Type*} [Fintype L]
    {N M : ℕ} {κ h : ℝ} (r : ℝ≥0) {rBar t q ρ : ℝ} {u : ℝ → ℝ}
    (g : (L → ℝ^(N + 1)) → ℝ) (e : L → ℕ) (k : ℝ → ℝ)
    (hk : ∀ (E : ℝ^(N + 1) → ℝ) (z : ℝ),
      (∫ σ : L → ℝ^(N + 1) × ℝ, g (fun i => (σ i).1) *
          ∏ i, iteratedDeriv (e i) (fun x => Real.exp (u x))
              (Real.sqrt q * z + Real.sqrt (ρ - q) * (σ i).2) /
            Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * (σ i).2))
        ∂(Measure.pi fun _ : L => ((volume : Measure (ℝ^(N + 1))).prod
          (gaussianReal 0 1)).tilted fun p =>
            E p.1 + u (Real.sqrt q * z + Real.sqrt (ρ - q) * p.2))) =
      k z * ∫ a : L → ℝ^(N + 1), g a
        ∂(Measure.pi fun _ : L => (volume : Measure (ℝ^(N + 1))).tilted E))
    (hkm : Measurable k) :
    shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g e 0 =
      (∫ z, k z ∂(gaussianReal 0 1)) *
        ∫ d, ∫ a : L → ℝ^(N + 1), g a
          ∂(Measure.pi fun _ : L => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
            -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 u d.2.1 d.2.2 x)
          ∂((gaussianReal 0 r).prod
            ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))) := by
  have hz : (∫ w : Fin (N + 1) ⊕ Unit → ℝ, k (w (Sum.inr ()))
      ∂(Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1)) =
      ∫ z, k z ∂(gaussianReal 0 1) :=
    integral_comp_eval (μ := fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1)
      (i := Sum.inr ()) hkm.aestronglyMeasurable
  simp only [shcherbinaTirozziAuxCavityMarked, Real.sqrt_zero, zero_mul, zero_add, sub_zero,
    Real.sqrt_one, one_mul]
  have hk' (d : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)))
      (w : Fin (N + 1) ⊕ Unit → ℝ) :=
    hk (fun x => -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 u d.2.1 d.2.2 x)
      (w (Sum.inr ()))
  simp only [hk', integral_mul_const, hz, integral_const_mul]

/-- **Lemma 3.2.7 for marked averages.** At `v = 0`, two marks of order one on distinct replicas
produce the factor `r / α`, and one mark of order two the factor `r̄ / α`, compared with the
average without marks. -/
theorem shcherbinaTirozziAuxCavityMarked_zero_identities {L : Type*} [Fintype L]
    [DecidableEq L] {N M : ℕ} {κ h : ℝ} (r : ℝ≥0) (rBar t q ρ α : ℝ) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu' : Differentiable ℝ (deriv u)) (hu₀ : ∀ x, u x ≤ 0)
    (g : (L → ℝ^(N + 1)) → ℝ) :
    (∀ l₁ l₂ : L, l₁ ≠ l₂ →
      α * shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g
          (fun i => if i = l₁ ∨ i = l₂ then 1 else 0) 0 =
        shcherbinaTirozziR u α q (Real.sqrt (ρ - q)) *
          shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g (fun _ => 0) 0) ∧
      ∀ l : L,
        α * shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g
            (fun i => if i = l then 2 else 0) 0 =
          shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q)) *
            shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g (fun _ => 0) 0 := by
  have hum : Measurable u := hu.continuous.measurable
  set c := Real.sqrt (ρ - q) with hc
  let V (y : ℝ) := (∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) /
    ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)
  let W (y : ℝ) := (∫ ξ, (deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2) *
      Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) /
    ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)
  have hVm : Measurable fun z => V (Real.sqrt q * z) ^ 2 :=
    (measurable_integral_mul_exp_comp_add_div hum (measurable_deriv u)
      (a := fun z : ℝ => Real.sqrt q * z) (measurable_id.const_mul _) c).pow_const 2
  have hWm : Measurable fun z => W (Real.sqrt q * z) :=
    measurable_integral_mul_exp_comp_add_div hum
      ((measurable_deriv (deriv u)).add ((measurable_deriv u).pow_const 2))
      (a := fun z : ℝ => Real.sqrt q * z) (measurable_id.const_mul _) c
  have hone (x : ℝ) : Real.exp (u x) / Real.exp (u x) = 1 := div_self (Real.exp_pos _).ne'
  have hzero : shcherbinaTirozziAuxCavityMarked N M κ h r rBar t q ρ u g (fun _ => 0) 0 =
      ∫ d, ∫ a : L → ℝ^(N + 1), g a
        ∂(Measure.pi fun _ : L => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 u d.2.1 d.2.2 x)
        ∂((gaussianReal 0 r).prod
          ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))) := by
    rw [shcherbinaTirozziAuxCavityMarked_zero_of_factor (N := N) (M := M) r g (fun _ => 0)
      (fun _ => 1) (fun E z => by
        simp only [iteratedDeriv_zero, hone, Finset.prod_const_one, mul_one, one_mul]
        exact integral_pi_tilted_prod_gaussian_zero_observable hum hu₀ q _ z g)
      measurable_const]
    simp only [integral_const, probReal_univ, one_smul, one_mul]
  constructor
  · intro l₁ l₂ hne
    rw [hzero, shcherbinaTirozziAuxCavityMarked_zero_of_factor (N := N) (M := M) r g
      (fun i => if i = l₁ ∨ i = l₂ then 1 else 0) (fun z => V (Real.sqrt q * z) ^ 2)
      (fun E z => by
        have hprod (x : L → ℝ) : (∏ i, iteratedDeriv (if i = l₁ ∨ i = l₂ then 1 else 0)
              (fun x => Real.exp (u x)) (x i) / Real.exp (u (x i))) =
            deriv u (x l₁) * deriv u (x l₂) := by
          rw [Fintype.prod_eq_mul l₁ l₂ hne fun i hi => by
            rw [ite_eq_right (not_or.2 hi), iteratedDeriv_zero, hone]]
          simp only [true_or, or_true, ite_true,
            (iteratedDeriv_exp_comp_one_two_div hu hu' _).1]
        have h := integral_pi_tilted_prod_gaussian_zero_deriv_mul (μ := volume) (E := E) hum
          hu₀ q c z hne g
        refine (integral_congr_ae (ae_of_all _ fun σ => ?_)).trans h
        exact (congrArg (g (fun i => (σ i).1) * ·)
          (hprod fun i => Real.sqrt q * z + c * (σ i).2)).trans (mul_comm _ _)) hVm,
      ← mul_assoc]
    rfl
  · intro l
    rw [hzero, shcherbinaTirozziAuxCavityMarked_zero_of_factor (N := N) (M := M) r g
      (fun i => if i = l then 2 else 0) (fun z => W (Real.sqrt q * z))
      (fun E z => by
        have hprod (x : L → ℝ) : (∏ i, iteratedDeriv (if i = l then 2 else 0)
              (fun x => Real.exp (u x)) (x i) / Real.exp (u (x i))) =
            deriv (deriv u) (x l) + deriv u (x l) ^ 2 := by
          rw [Fintype.prod_eq_single l fun i hi => by
            rw [ite_eq_right hi, iteratedDeriv_zero, hone]]
          simp only [ite_true, (iteratedDeriv_exp_comp_one_two_div hu hu' _).2]
        have h := integral_pi_tilted_prod_gaussian_zero_deriv_two (μ := volume) (E := E) hum
          hu₀ q c z l g
        refine (integral_congr_ae (ae_of_all _ fun σ => ?_)).trans h
        exact (congrArg (g (fun i => (σ i).1) * ·)
          (hprod fun i => Real.sqrt q * z + c * (σ i).2)).trans (mul_comm _ _)) hWm,
      ← mul_assoc]
    rfl

/-! ### Equation (3.119) -/

/-- **Eq. (3.119).** For a product of last spins and marks of total order at most two, the
marked auxiliary average changes by order `1/(N+1)` between `v = 0` and `v = 1`, at the
replica-symmetric parameters and for confinement in a bounded range. -/
theorem exists_abs_sub_shcherbinaTirozziAuxCavity_prod_last_le
    (R I : Type) [Fintype R] [Fintype I] (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h t : ℝ) (u : ℝ → ℝ) (a : I → R) (d : R → ℕ),
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) → (∑ i, d i ≤ 2) →
      let P_full := (Measure.pi fun _ : Fin (M + 1) =>
        Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G_full (p : (Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziHamiltonian κ h u p.1 p.2 x
      let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
      let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂(G_full p)) ^ 2 ∂P_full
      let r := shcherbinaTirozziR u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u (((M : ℝ) + 1) / ((N : ℝ) + 1)) q (Real.sqrt (ρ - q))
      let J := shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u
        (fun σ => ∏ z, σ (a z) (Fin.last N)) d
      |J 1 - J 0| ≤ K / ((N : ℝ) + 1) := by
  classical
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  set B_r : ℝ := 10 * D ^ 2 with hB_r
  set B_diff : ℝ := 10 * (2 * D ^ 2 + D) with hB_diff
  obtain ⟨K_t, hK_t, htaylor⟩ :=
    exists_abs_sub_sub_shcherbinaTirozziAuxCavity_prod_last_le_of_confinement_le (R := R) I
      κ₀ κ₁ h₀ D B_r B_diff hκ₀
  obtain ⟨K_c, hK_c, hcmp⟩ :=
    exists_abs_sub_shcherbinaTirozziAuxCavity_prod_last_mul_overlap_le
      (R := Option (Option R)) I κ₀ h₀ D B_r B_diff hκ₀
  obtain ⟨K_A, hK_A, hover⟩ :=
    exists_abs_integral_shcherbinaTirozziCavity_prod_last_mul_overlap_sub_le
      (Option (Option R)) I κ₀ h₀ D hκ₀
  obtain ⟨K_P, hK_P, hmom⟩ :=
    exists_integral_shcherbinaTirozziCavity_prod_last_sq_le (I ⊕ Fin 2) κ₀ h₀ D B_r hκ₀
  obtain ⟨C_U, hC_U, hexp⟩ := exists_abs_iteratedDeriv_exp_comp_le_of_forall_abs_le 4 D
  set B_t : ℝ := K_c + K_A + Real.sqrt K_P with hB_t
  have hB_t0 : 0 ≤ B_t := by dsimp only [B_t]; positivity
  set ℓ : ℝ := (Fintype.card R : ℝ) with hℓ
  set C_prod : ℝ := C_U ^ Fintype.card (Option (Option R)) with hC_prod
  have hC_prod0 : 0 ≤ C_prod := pow_nonneg (zero_le_one.trans hC_U) _
  refine ⟨K_t + ℓ * (2 * ℓ + 1) * (C_prod * B_t), by positivity, ?_⟩
  intro N M κ h t u a d hκ hκ₁ hh ht hM hN hconc hu0 huD hud huDk hd P_full G_full ρ q r rBar J
  have hκpos := hκ₀.trans_le hκ
  set n : ℝ := (N : ℝ) + 1 with hn_def
  have hn : 0 < n := by dsimp only [n]; positivity
  have hu1 : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hu2 : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hud 1 (by omega)
  have hD1 : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huDk 1 le_rfl (by omega)
  have hD2 : ∀ x, |deriv (deriv u) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using huDk 2 (by omega) (by omega)
  have hum : Measurable u := hu1.continuous.measurable
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD1 huD
  have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := Nat.cast_add_one M
  have hp := hphys N (M + 1) κ h D u hκ hh hM hconc hu0 hgrow hu1 hu2 hD1 hD2
  rw [hcast] at hp
  obtain ⟨hq0, hqρ, hρQ, hr0, hrR, hrr, hdiff⟩ :
      0 ≤ q ∧ q ≤ ρ ∧ ρ ≤ Q ∧ 0 ≤ r ∧ r ≤ B_r ∧ rBar ≤ r ∧ r - rBar ≤ B_diff := hp
  have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
  have hrr' : rBar ≤ (r.toNNReal : ℝ) := by rwa [hr_coe]
  have hrR' : (r.toNNReal : ℝ) ≤ B_r := by rwa [hr_coe]
  have hdiff' : (r.toNNReal : ℝ) - rBar ≤ B_diff := by rwa [hr_coe]
  have hgap : 0 < ρ - q := by
    have h := inv_confinement_add_load_le_shcherbinaTirozzi_overlap_sub (N := N) (M := M + 1)
      (h := h) hκpos hM hu1 hu2 hu0 hD1 hD2
    have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD1 0)
    refine lt_of_lt_of_le (inv_pos.2 ?_) h
    exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hD0 (by positivity))
  let f (σ : R → ℝ^(N + 1)) := ∏ z, σ (a z) (Fin.last N)
  have hfm : Measurable f := Finset.measurable_prod _ fun z _ =>
    (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable.comp
      (measurable_pi_apply (a z))
  have hfb (σ : R → ℝ^(N + 1)) : |f σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ Fintype.card I :=
    abs_prod_last_le_prod_one_add_norm_pow σ a
  have hd2 (i : R) : d i ≤ 2 :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)).trans hd
  have hright := hasDerivWithinAt_zero_shcherbinaTirozziAuxCavityMarked (R := R) (n := 2)
    (D := D) (N := N) (M := M) (h := h) hκpos r.toNNReal hrr' ht.1 ht.2 hu0 hud huDk hfm hfb d
    hd2 hq0 hgap
  dsimp only at hright
  obtain ⟨-, hlim⟩ := hright
  set d₀ := (1 / 2 : ℝ) * ∑ b : Option (Option R), ∑ c : Option (Option R),
      replicaPairCoeff R b c *
        shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u
          (fun σ => f (σ ∘ some ∘ some) *
            (((N : ℝ) + 1)⁻¹ * ((∑ i : Fin N, σ b i.castSucc * σ c i.castSucc) +
              t * (σ b (Fin.last N) * σ c (Fin.last N))) - if b = c then ρ else q))
          (fun i => Option.elim' 0 (Option.elim' 0 d) i +
            (if i = b then 1 else 0) + (if i = c then 1 else 0)) 0 with hd₀
  have h120 := htaylor hκ hκ₁ hh r.toNNReal hrr' hrR' hdiff' ht hM hN hconc hu0 huD hud huDk a
    d hd d₀ hlim
  -- bound the derivative at zero
  have hterm (b c : Option (Option R)) :
      |shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u
        (fun σ => f (σ ∘ some ∘ some) *
          (((N : ℝ) + 1)⁻¹ * ((∑ i : Fin N, σ b i.castSucc * σ c i.castSucc) +
            t * (σ b (Fin.last N) * σ c (Fin.last N))) - if b = c then ρ else q))
        (fun i => Option.elim' 0 (Option.elim' 0 d) i +
          (if i = b then 1 else 0) + (if i = c then 1 else 0)) 0| ≤
        C_prod * (B_t / n) := by
    let a' (z : I) : (Option (Option R)) := some (some (a z))
    let m : ℝ := if b = c then ρ else q
    let X (σ : Option (Option R) → ℝ^(N + 1)) := ((N : ℝ) + 1)⁻¹ * ⟪σ b, σ c⟫ - m
    let Y (σ : Option (Option R) → ℝ^(N + 1)) := σ b (Fin.last N) * σ c (Fin.last N)
    let C (σ : Option (Option R) → ℝ^(N + 1)) :=
      ((N : ℝ) + 1)⁻¹ * ((∑ i : Fin N, σ b i.castSucc * σ c i.castSucc) +
        t * (σ b (Fin.last N) * σ c (Fin.last N))) - m
    let F (σ : Option (Option R) → ℝ^(N + 1)) := f (σ ∘ some ∘ some) * C σ
    have hC_eq (σ : Option (Option R) → ℝ^(N + 1)) : C σ = X σ - (1 - t) / n * Y σ := by
      have hi : ⟪σ b, σ c⟫ = (∑ k : Fin N, σ b k.castSucc * σ c k.castSucc) +
          σ b (Fin.last N) * σ c (Fin.last N) := by
        rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
        simp only [RCLike.inner_apply, conj_trivial, mul_comm]
      dsimp only [C, X, Y, n]
      rw [hi]
      ring
    have hmark := abs_integral_shcherbinaTirozziAuxCavity_zero_mul_prod_le (N := N) (M := M)
      (R := Option (Option R)) κ h r.toNNReal rBar t q ρ hum hu0
      (fun i x => iteratedDeriv (Option.elim' 0 (Option.elim' 0 d) i +
        (if i = b then 1 else 0) + (if i = c then 1 else 0)) (fun y => Real.exp (u y)) x /
          Real.exp (u x))
      (fun i => (((Real.measurable_exp.comp hum).iteratedDeriv _).div
        (Real.measurable_exp.comp hum)))
      (B := fun _ => C_U) (fun i x => by
        have hpos := Real.exp_pos (u x)
        rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        exact (hexp u hud huDk).2 _ (elim'_add_ite_add_ite_le hd2 b c i) x) F
    rw [Finset.prod_const, Finset.card_univ] at hmark
    have hzeroF := (shcherbinaTirozziAuxCavityMarked_zero_identities (N := N) (M := M)
      (κ := κ) (h := h) r.toNNReal rBar t q ρ 0 hu1 hu2 hu0 F).1
    -- the average without marks at zero is the old system average
    have hold : shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u F
          (fun _ => 0) 0 =
        ∫ d, ∫ σ : Option (Option R) → ℝ^(N + 1), F σ
          ∂(Measure.pi fun _ : Option (Option R) => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
            -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t d.1 u d.2.1 d.2.2 x)
          ∂((gaussianReal 0 r.toNNReal).prod
            ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))) := by
      have hone (x : ℝ) : Real.exp (u x) / Real.exp (u x) = 1 := div_self (Real.exp_pos _).ne'
      rw [shcherbinaTirozziAuxCavityMarked_zero_of_factor (N := N) (M := M) r.toNNReal F
        (fun _ => 0) (fun _ => 1) (fun E z => by
          simp only [iteratedDeriv_zero, hone, Finset.prod_const_one, mul_one, one_mul]
          exact integral_pi_tilted_prod_gaussian_zero_observable hum hu0 q _ z F)
        measurable_const]
      simp only [integral_const, probReal_univ, one_smul, one_mul]
    dsimp only at hmark
    rw [← hold] at hmark
    -- compare with the other end
    have h01 := hcmp hκ hh r.toNNReal hrr' hrR' hdiff' ht hM hN hconc hu0 huD hu1 hu2 hD1 hD2
      a' b c
    have h1 : |shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u F
        (fun _ => 0) 1| ≤ (K_A + Real.sqrt K_P) / n := by
      have hcoord (k : Option (Option R)) :
          Measurable fun σ : Option (Option R) → ℝ^(N + 1) => σ k (Fin.last N) := by
        fun_prop
      let Pa (σ : Option (Option R) → ℝ^(N + 1)) := ∏ z, σ (a' z) (Fin.last N)
      have hPam : Measurable Pa := Finset.measurable_prod _ fun z _ => hcoord (a' z)
      have hPab (σ : Option (Option R) → ℝ^(N + 1)) :
          |Pa σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ Fintype.card I :=
        abs_prod_last_le_prod_one_add_norm_pow σ a'
      have hY (σ : Option (Option R) → ℝ^(N + 1)) :
          Y σ = ∏ z : Fin 2, σ (![b, c] z) (Fin.last N) := by
        simp only [Y, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
      have hPY (σ : Option (Option R) → ℝ^(N + 1)) :
          Pa σ * Y σ = ∏ z : I ⊕ Fin 2, σ (Sum.elim a' ![b, c] z) (Fin.last N) := by
        rw [Fintype.prod_sum_type, hY]
        rfl
      have hPYm : Measurable fun σ => Pa σ * Y σ := hPam.mul ((hcoord b).mul (hcoord c))
      have hPYb (σ : Option (Option R) → ℝ^(N + 1)) :
          |Pa σ * Y σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ Fintype.card (I ⊕ Fin 2) := by
        rw [hPY]
        exact abs_prod_last_le_prod_one_add_norm_pow σ _
      have hCm : Measurable C := by
        exact (((Finset.measurable_sum _ fun i _ =>
          ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i.castSucc).measurable.comp
            (measurable_pi_apply b)).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i.castSucc).measurable.comp
            (measurable_pi_apply c))).add
          (((hcoord b).mul (hcoord c)).const_mul _)).const_mul _).sub_const _
      have hFm : Measurable F := hPam.mul hCm
      have hXm : Measurable X :=
        (((measurable_pi_apply b).inner (measurable_pi_apply c)).const_mul _).sub_const _
      have hXb (σ : Option (Option R) → ℝ^(N + 1)) :
          |X σ| ≤ (1 + |m|) * ∏ k, (1 + ‖σ k‖) ^ 2 := by
        have hk (k : Option (Option R)) : |‖σ k‖| ≤ 1 * ∏ l, (1 + ‖σ l‖) ^ 1 := by
          rw [abs_norm, one_mul]
          exact (show ‖σ k‖ ≤ (1 + ‖σ k‖) ^ 1 by simp).trans (one_add_norm_pow_le_prod σ 1 k)
        have h2 := abs_mul_le_mul_prod_one_add_norm_pow (hk b) (hk c)
        rw [one_mul, one_mul, abs_mul, abs_norm, abs_norm] at h2
        have h1 : 1 ≤ ∏ k, (1 + ‖σ k‖) ^ 2 :=
          Finset.one_le_prod₀ fun k _ => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
        have hinner : |((N : ℝ) + 1)⁻¹ * ⟪σ b, σ c⟫| ≤ ∏ k, (1 + ‖σ k‖) ^ 2 := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hn.le)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀
            (le_add_of_nonneg_left (Nat.cast_nonneg N)))).trans
              ((abs_real_inner_le_norm _ _).trans h2)
        refine (abs_sub _ _).trans ((add_le_add hinner
          (le_mul_of_one_le_right (abs_nonneg m) h1)).trans_eq ?_)
        ring
      have hFXb (σ : Option (Option R) → ℝ^(N + 1)) : |Pa σ * X σ| ≤
          1 * (1 + |m|) * ∏ k, (1 + ‖σ k‖) ^ (Fintype.card I + 2) :=
        abs_mul_le_mul_prod_one_add_norm_pow (hPab σ) (hXb σ)
      have hFb (σ : Option (Option R) → ℝ^(N + 1)) : |F σ| ≤ (1 * (1 + |m|) +
            |(1 - t) / n| * (1 * 1)) *
          ∏ k, (1 + ‖σ k‖) ^ (Fintype.card I + 2) := by
        have hF : F σ = Pa σ * X σ - (1 - t) / n * (Pa σ * Y σ) := by
          change Pa σ * C σ = _
          rw [hC_eq]
          ring
        have hY2 : |Y σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ 2 := by
          rw [hY]
          simpa only [Fintype.card_fin] using
            abs_prod_last_le_prod_one_add_norm_pow σ ![b, c]
        have h2 := abs_mul_le_mul_prod_one_add_norm_pow (hPab σ) hY2
        rw [hF, add_mul]
        refine (abs_sub _ _).trans (add_le_add (hFXb σ) ?_)
        rw [abs_mul, mul_assoc]
        simpa only [one_mul] using mul_le_mul_of_nonneg_left h2 (abs_nonneg ((1 - t) / n))
      have hone := shcherbinaTirozziAuxCavityMarked_one (n := 0) (D := D) (N := N) (M := M)
        (h := h) hκpos r.toNNReal hrr' ht.1 ht.2 q ρ hu1 hu0 hD1 (fun j hj => absurd hj
          (Nat.not_lt_zero j)) (fun j h1 h0 => absurd (h1.trans h0) (by omega)) hFm hFb
        (fun _ => 0) (fun _ => le_rfl)
      have hmarks (x : ℝ) : Real.exp (u x) / Real.exp (u x) = 1 := div_self (Real.exp_pos _).ne'
      simp only [iteratedDeriv_zero, hmarks, Finset.prod_const_one, mul_one] at hone
      rw [hone]
      let law := cavLaw[N, M + 1, r.toNNReal]
      let Gc (d : Dis[N, M + 1]) := Measure.pi fun _ : Option (Option R) =>
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t d.1 u d.2.1 d.2.2 x
      have hint (Φ : (Option (Option R) → ℝ^(N + 1)) → ℝ) (hΦ : Measurable Φ) {C₁ : ℝ} {k : ℕ}
          (hΦb : ∀ σ, |Φ σ| ≤ C₁ * ∏ l, (1 + ‖σ l‖) ^ k) :
          (∀ d, Integrable Φ (Gc d)) ∧ Integrable (fun d => ∫ σ, Φ σ ∂(Gc d)) law := by
        refine ⟨fun d => ?_, integrable_integral_pi_shcherbinaTirozziCavity (N := N)
          (M := M + 1) (R := Option (Option R)) (h := h) hκpos r.toNNReal hrr' (t := t) ht hu0
          hu1 hD1
          (f := fun _ => Φ) (fun _ σ => hΦb σ) (hΦ.comp measurable_snd)⟩
        exact integrable_pi_tilted_of_confining (μ := volume) hκpos
          (measurable_shcherbinaTirozziCavityHamiltonian_apply κ h r.toNNReal rBar t d.1 hum
            d.2.1 d.2.2).neg.aestronglyMeasurable
          (A := 0) (B := |h| * (∑ i, |d.2.2 i|) + |d.1|) (fun x => by
            rw [zero_add]
            exact neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr' ht.1 ht.2 hu0
              d.2.1 d.2.2 x)
          hΦ.aestronglyMeasurable (fun σ => (Real.norm_eq_abs _).trans_le (hΦb σ))
      have hPX := hint (fun σ => Pa σ * X σ) (hPam.mul hXm) hFXb
      have hPY' := hint _ hPYm hPYb
      have hsplit : (∫ d, ∫ σ, F σ ∂(Gc d) ∂law) =
          (∫ d, ∫ σ, Pa σ * X σ ∂(Gc d) ∂law) -
            (1 - t) / n * ∫ d, ∫ σ, Pa σ * Y σ ∂(Gc d) ∂law := by
        have h1 (d : Dis[N, M + 1]) : (∫ σ, F σ ∂(Gc d)) =
            (∫ σ, Pa σ * X σ ∂(Gc d)) - (1 - t) / n * ∫ σ, Pa σ * Y σ ∂(Gc d) := by
          rw [← integral_const_mul, ← integral_sub (hPX.1 d) ((hPY'.1 d).const_mul _)]
          refine integral_congr_ae (ae_of_all _ fun σ => ?_)
          change Pa σ * C σ = _
          rw [hC_eq]
          ring
        simp_rw [h1]
        rw [integral_sub hPX.2 (hPY'.2.const_mul _), integral_const_mul]
      change |∫ d, ∫ σ, F σ ∂(Gc d) ∂law| ≤ _
      rw [hsplit, add_div]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · exact hover N M κ h t u a' b c hκ hh ht hM hN hconc hu0 huD hud huDk
      -- the last site correction
      have hsq := hmom (J := Option (Option R)) N M κ h t rBar r.toNNReal u D
        (Sum.elim a' ![b, c]) hκ hh ht hrr' hrR' (by omega) hconc hu0 hu1 hu2 hD1 hD2
      simp only [← hPY] at hsq
      have hprob (d : Dis[N, M + 1]) : IsProbabilityMeasure (Gc d) := by
        have := isProbabilityMeasure_shcherbinaTirozziCavityGibbs (h := h) (y := d.1) hκpos hrr'
          ht.2 hum hu0 d.2.1 d.2.2
        dsimp only [Gc]
        infer_instance
      have hsqb (σ : Option (Option R) → ℝ^(N + 1)) :
          |(Pa σ * Y σ) ^ 2| ≤ 1 * 1 * ∏ l, (1 + ‖σ l‖) ^
            (Fintype.card (I ⊕ Fin 2) + Fintype.card (I ⊕ Fin 2)) := by
        rw [sq]
        exact abs_mul_le_mul_prod_one_add_norm_pow (hPYb σ) (hPYb σ)
      have h2 := hint (fun σ => (Pa σ * Y σ) ^ 2) (hPYm.pow_const 2) hsqb
      have h1' := hint (fun _ => (1 : ℝ)) measurable_const (C₁ := 1) (k := 0) (fun σ => by simp)
      have hLp (d) : MemLp (fun σ => Pa σ * Y σ) 2 (Gc d) :=
        (memLp_two_iff_integrable_sq hPYm.aestronglyMeasurable).2 (h2.1 d)
      have hCS := abs_integral_integral_mul_le_of_integral_sq_le (P := law)
        (U := fun _ σ => Pa σ * Y σ) (V := fun _ _ => (1 : ℝ)) (μ := Gc) hLp
        (fun _ => memLp_const _)
        (by simpa only [mul_one] using hPY'.2.aestronglyMeasurable) h2.2
        (by simpa only [one_pow] using h1'.2) (Real.sqrt_nonneg K_P) zero_le_one
        (hsq.trans_eq (Real.sq_sqrt hK_P.le).symm)
        (by simp only [one_pow, integral_const, probReal_univ, one_smul, le_refl])
      simp only [mul_one] at hCS
      have hcoef : |(1 - t) / n| ≤ n⁻¹ := by
        rw [abs_of_nonneg (div_nonneg (sub_nonneg.2 ht.2) hn.le), div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.2 hn.le) (sub_le_self _ ht.1)
      rw [abs_mul, show Real.sqrt K_P / n = n⁻¹ * Real.sqrt K_P from div_eq_inv_mul _ _]
      exact mul_le_mul hcoef hCS.2 (abs_nonneg _) (inv_nonneg.2 hn.le)
    have h0 : |shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u F
        (fun _ => 0) 0| ≤ B_t / n := by
      have htri := abs_sub_le (shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u
          F (fun _ => 0) 0)
        (shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u F (fun _ => 0) 1) 0
      rw [sub_zero, sub_zero, abs_sub_comm] at htri
      refine htri.trans ((add_le_add h01 h1).trans_eq ?_)
      rw [← add_div, hB_t, add_assoc]
    have hfinal := hmark.trans (mul_le_mul_of_nonneg_left h0 hC_prod0)
    simp only [shcherbinaTirozziAuxCavityMarked]
    exact hfinal
  have hd₀b : |d₀| ≤ ℓ * (2 * ℓ + 1) * (C_prod * (B_t / n)) := by
    rw [hd₀, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 : |∑ b : Option (Option R), ∑ c : Option (Option R), replicaPairCoeff R b c *
        shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u
          (fun σ => f (σ ∘ some ∘ some) *
            (((N : ℝ) + 1)⁻¹ * ((∑ i : Fin N, σ b i.castSucc * σ c i.castSucc) +
              t * (σ b (Fin.last N) * σ c (Fin.last N))) - if b = c then ρ else q))
          (fun i => Option.elim' 0 (Option.elim' 0 d) i +
            (if i = b then 1 else 0) + (if i = c then 1 else 0)) 0| ≤
        (∑ b : Option (Option R), ∑ c, |replicaPairCoeff R b c|) * (C_prod * (B_t / n)) := by
      simp_rw [Finset.sum_mul]
      refine Finset.abs_sum_le_sum_of_abs_le _ fun b _ =>
        Finset.abs_sum_le_sum_of_abs_le _ fun c _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hterm b c) (abs_nonneg _)
    rw [sum_sum_abs_replicaPairCoeff] at h1
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by rw [hℓ]; ring)
  have htri : |J 1 - J 0| ≤ |J 1 - J 0 - d₀| + |d₀| := by
    simpa only [sub_add_cancel] using abs_add_le (J 1 - J 0 - d₀) d₀
  refine htri.trans ((add_le_add h120 hd₀b).trans_eq ?_)
  ring

/-! ### The terms of Proposition 3.2.1 -/

/-- The two replaced terms of Proposition 3.2.1, for a product of last spins, with an error of
order `1/(N+1)`. -/
theorem exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le_div
    (R I : Type) [Fintype R] [Fintype I] (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h t : ℝ) (u : ℝ → ℝ) (a : I → R),
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → t ∈ Icc (0 : ℝ) 1 → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      let P_full := (Measure.pi fun _ : Fin (M + 1) =>
        Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G_full (p : (Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziHamiltonian κ h u p.1 p.2 x
      let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
      let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂(G_full p)) ^ 2 ∂P_full
      let α := ((M : ℝ) + 1) / ((N : ℝ) + 1)
      let r := shcherbinaTirozziR u α q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q))
      let G (d : Dis[N, M + 1]) := Measure.pi fun _ : R =>
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t d.1 u d.2.1 d.2.2 x
      let law := cavLaw[N, M + 1, r.toNNReal]
      let g (σ : R → ℝ^(N + 1)) := ∏ z, σ (a z) (Fin.last N)
      (∀ l : R,
        |α * (∫ d, ∫ σ, g σ * (deriv (deriv u) cfield[N, t, d.2.1, Fin.last M, σ l] +
              deriv u cfield[N, t, d.2.1, Fin.last M, σ l] ^ 2) ∂(G d) ∂law) -
          rBar * ∫ d, ∫ σ, g σ ∂(G d) ∂law| ≤ K / ((N : ℝ) + 1)) ∧
      ∀ l₁ l₂ : R, l₁ ≠ l₂ →
        |α * (∫ d, ∫ σ, g σ * (deriv u cfield[N, t, d.2.1, Fin.last M, σ l₁] *
              deriv u cfield[N, t, d.2.1, Fin.last M, σ l₂]) ∂(G d) ∂law) -
          r * ∫ d, ∫ σ, g σ ∂(G d) ∂law| ≤ K / ((N : ℝ) + 1) := by
  classical
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  set B_r : ℝ := 10 * D ^ 2 with hB_r
  set B_diff : ℝ := 10 * (2 * D ^ 2 + D) with hB_diff
  obtain ⟨K₁, hK₁, h119⟩ :=
    exists_abs_sub_shcherbinaTirozziAuxCavity_prod_last_le R I κ₀ κ₁ h₀ D hκ₀
  refine ⟨(10 + 2 * |B_r| + |B_diff|) * K₁, by positivity, ?_⟩
  intro N M κ h t u a hκ hκ₁ hh ht hM hN hconc hu0 huD hud huDk P_full G_full ρ q α r rBar G law
    g
  have hκpos := hκ₀.trans_le hκ
  have hn : 0 < (N : ℝ) + 1 := by positivity
  have hu1 : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hu2 : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hud 1 (by omega)
  have hD1 : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huDk 1 le_rfl (by omega)
  have hD2 : ∀ x, |deriv (deriv u) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using huDk 2 (by omega) (by omega)
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD1 huD
  have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := Nat.cast_add_one M
  have hp := hphys N (M + 1) κ h D u hκ hh hM hconc hu0 hgrow hu1 hu2 hD1 hD2
  rw [hcast] at hp
  obtain ⟨-, -, -, hr0, hrR, hrr, hdiff⟩ :
      0 ≤ q ∧ q ≤ ρ ∧ ρ ≤ Q ∧ 0 ≤ r ∧ r ≤ B_r ∧ rBar ≤ r ∧ r - rBar ≤ B_diff := hp
  have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
  have hrr' : rBar ≤ (r.toNNReal : ℝ) := by rwa [hr_coe]
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hα10 : α ≤ 10 := by
    dsimp only [α]
    rw [div_le_iff₀ hn]
    exact_mod_cast hM
  have hrabs : |r| ≤ |B_r| := by
    rw [abs_of_nonneg hr0]
    exact hrR.trans (le_abs_self _)
  have hrBarabs : |rBar| ≤ |B_r| + |B_diff| := by
    have h : rBar = r - (r - rBar) := by ring
    rw [h]
    refine (abs_sub _ _).trans (add_le_add hrabs ?_)
    rw [abs_of_nonneg (sub_nonneg.2 hrr)]
    exact hdiff.trans (le_abs_self _)
  have hgm : Measurable g := Finset.measurable_prod _ fun z _ =>
    (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).measurable.comp
      (measurable_pi_apply (a z))
  have hgb (σ : R → ℝ^(N + 1)) : |g σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ Fintype.card I :=
    abs_prod_last_le_prod_one_add_norm_pow σ a
  let J (e : R → ℕ) (v : ℝ) :=
    shcherbinaTirozziAuxCavityMarked N M κ h r.toNNReal rBar t q ρ u g e v
  have hstep (e : R → ℕ) (he : ∑ i, e i ≤ 2) : |J e 1 - J e 0| ≤ K₁ / ((N : ℝ) + 1) :=
    h119 N M κ h t u a e hκ hκ₁ hh ht hM hN hconc hu0 huD hud huDk he
  have h0 : |J (fun _ => 0) 1 - J (fun _ => 0) 0| ≤ K₁ / ((N : ℝ) + 1) := hstep _ (by simp)
  have hone (e : R → ℕ) (he : ∀ i, e i ≤ 2) :=
    shcherbinaTirozziAuxCavityMarked_one (n := 2) (D := D) (N := N) (M := M) (h := h) hκpos
      r.toNNReal hrr' ht.1 ht.2 q ρ hu1 hu0 hD1 (fun j hj => hud j (by omega))
      (fun j h1 hj => huDk j h1 (by omega)) hgm hgb e he
  have hmark1 (x : ℝ) : Real.exp (u x) / Real.exp (u x) = 1 := div_self (Real.exp_pos _).ne'
  have hJ0 : J (fun _ => 0) 1 = ∫ d, ∫ σ, g σ ∂(G d) ∂law := by
    have h := hone (fun _ => 0) (fun _ => Nat.zero_le _)
    simp only [iteratedDeriv_zero, hmark1, Finset.prod_const_one, mul_one] at h
    exact h
  have hid := shcherbinaTirozziAuxCavityMarked_zero_identities (N := N) (M := M) (κ := κ)
    (h := h) r.toNNReal rBar t q ρ α hu1 hu2 hu0 g
  -- combine the two ends
  have hcombine (e : R → ℕ) (he : ∑ i, e i ≤ 2) (c B : ℝ) (hc : |c| ≤ B)
      (hz : α * J e 0 = c * J (fun _ => 0) 0) :
      |α * J e 1 - c * J (fun _ => 0) 1| ≤ (10 + B) * (K₁ / ((N : ℝ) + 1)) := by
    have h : α * J e 1 - c * J (fun _ => 0) 1 =
        α * (J e 1 - J e 0) - c * (J (fun _ => 0) 1 - J (fun _ => 0) 0) := by
      linear_combination hz
    rw [h, add_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hα0]
      exact mul_le_mul hα10 (hstep e he) (abs_nonneg _) (by norm_num)
    · rw [abs_mul]
      exact mul_le_mul hc h0 (abs_nonneg _) ((abs_nonneg _).trans hc)
  have hKn : 0 ≤ K₁ / ((N : ℝ) + 1) := div_nonneg hK₁ hn.le
  have hfinal (B : ℝ) (hB : B ≤ 2 * |B_r| + |B_diff|) :
      (10 + B) * (K₁ / ((N : ℝ) + 1)) ≤
        (10 + 2 * |B_r| + |B_diff|) * K₁ / ((N : ℝ) + 1) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hKn
  constructor
  · intro l
    have he : ∑ i : R, (if i = l then 2 else 0) ≤ 2 := by simp
    have he' (i : R) : (if i = l then 2 else 0) ≤ 2 := by split <;> omega
    have hJ : J (fun i => if i = l then 2 else 0) 1 =
        ∫ d, ∫ σ, g σ * (deriv (deriv u) cfield[N, t, d.2.1, Fin.last M, σ l] +
          deriv u cfield[N, t, d.2.1, Fin.last M, σ l] ^ 2) ∂(G d) ∂law := by
      have h := hone _ he'
      have hprod (x : R → ℝ) : (∏ i, iteratedDeriv (if i = l then 2 else 0)
            (fun x => Real.exp (u x)) (x i) / Real.exp (u (x i))) =
          deriv (deriv u) (x l) + deriv u (x l) ^ 2 := by
        rw [Fintype.prod_eq_single l fun i hi => by
          rw [ite_eq_right hi, iteratedDeriv_zero, hmark1]]
        simp only [ite_true, (iteratedDeriv_exp_comp_one_two_div hu1 hu2 _).2]
      refine h.trans (integral_congr_ae (ae_of_all _ fun d =>
        integral_congr_ae (ae_of_all _ fun σ => ?_)))
      exact congrArg (g σ * ·) (hprod fun i => cfield[N, t, d.2.1, Fin.last M, σ i])
    rw [← hJ, ← hJ0]
    refine (hcombine _ he rBar _ hrBarabs ((hid.2 l))).trans (hfinal _ ?_)
    linarith [abs_nonneg B_r]
  · intro l₁ l₂ hne
    have he : ∑ i : R, (if i = l₁ ∨ i = l₂ then 1 else 0) ≤ 2 := by
      rw [Fintype.sum_eq_add l₁ l₂ hne fun i hi => ite_eq_right (not_or.2 hi)]
      simp
    have he' (i : R) : (if i = l₁ ∨ i = l₂ then 1 else 0) ≤ 2 := by split <;> omega
    have hJ : J (fun i => if i = l₁ ∨ i = l₂ then 1 else 0) 1 =
        ∫ d, ∫ σ, g σ * (deriv u cfield[N, t, d.2.1, Fin.last M, σ l₁] *
          deriv u cfield[N, t, d.2.1, Fin.last M, σ l₂]) ∂(G d) ∂law := by
      have h := hone _ he'
      have hprod (x : R → ℝ) : (∏ i, iteratedDeriv (if i = l₁ ∨ i = l₂ then 1 else 0)
            (fun x => Real.exp (u x)) (x i) / Real.exp (u (x i))) =
          deriv u (x l₁) * deriv u (x l₂) := by
        rw [Fintype.prod_eq_mul l₁ l₂ hne fun i hi => by
          rw [ite_eq_right (not_or.2 hi), iteratedDeriv_zero, hmark1]]
        simp only [true_or, or_true, ite_true, (iteratedDeriv_exp_comp_one_two_div hu1 hu2 _).1]
      refine h.trans (integral_congr_ae (ae_of_all _ fun d =>
        integral_congr_ae (ae_of_all _ fun σ => ?_)))
      exact congrArg (g σ * ·) (hprod fun i => cfield[N, t, d.2.1, Fin.last M, σ i])
    rw [← hJ, ← hJ0]
    refine (hcombine _ he r _ hrabs (hid.1 l₁ l₂ hne)).trans (hfinal _ ?_)
    linarith [abs_nonneg B_r, abs_nonneg B_diff]

/-! ### Theorem 3.2.14 -/

/-- The increment between `t = 0` and `t = 1` of the product of two last spins, read on any two
of finitely many replicas, is of order `1/(N+1)`. -/
private theorem exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div_of_eight_le
    (R : Type) [Fintype R] [LinearOrder R] (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ) (b : Fin 2 → R),
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → M + 1 ≤ 10 * (N + 1) → 8 ≤ N + 1 →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      let P_full := (Measure.pi fun _ : Fin (M + 1) =>
        Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G_full (p : (Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziHamiltonian κ h u p.1 p.2 x
      let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
      let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂(G_full p)) ^ 2 ∂P_full
      let α := ((M : ℝ) + 1) / ((N : ℝ) + 1)
      let r := shcherbinaTirozziR u α q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u α q (Real.sqrt (ρ - q))
      let φ (s : ℝ) := ∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
        ∂(Measure.pi fun _ : R => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 u d.2.1 d.2.2 x)
        ∂cavLaw[N, M + 1, r.toNNReal]
      |φ 1 - φ 0| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  obtain ⟨K₁, hK₁, hone⟩ :=
    exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le_div (Option R) (Fin 2 ⊕ Fin 2)
      κ₀ κ₁ h₀ D hκ₀
  obtain ⟨K₂, hK₂, htwo⟩ :=
    exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le_div (Option (Option R))
      (Fin 2 ⊕ Fin 2) κ₀ κ₁ h₀ D hκ₀
  set n₀ : ℝ := (Fintype.card R : ℝ) with hn₀
  set K : ℝ := (n₀ + 1) * K₁ + 3 * (n₀ + 1) ^ 2 * K₂ with hK
  refine ⟨K, by dsimp only [K, n₀]; positivity, ?_⟩
  intro N M κ h u b hκ hκ₁ hh hM hN hconc hu0 huD hud huDk P_full G_full ρ q α r rBar φ
  have hκpos := hκ₀.trans_le hκ
  have hu1 : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hu2 : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hud 1 (by omega)
  have hD1 : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huDk 1 le_rfl (by omega)
  have hD2 : ∀ x, |deriv (deriv u) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using huDk 2 (by omega) (by omega)
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD1 huD
  have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := Nat.cast_add_one M
  have hp := hphys N (M + 1) κ h D u hκ hh hM hconc hu0 hgrow hu1 hu2 hD1 hD2
  rw [hcast] at hp
  obtain ⟨-, -, -, hr0, -, hrr, -⟩ :
      0 ≤ q ∧ q ≤ ρ ∧ ρ ≤ Q ∧ 0 ≤ r ∧ r ≤ 10 * D ^ 2 ∧ rBar ≤ r ∧
        r - rBar ≤ 10 * (2 * D ^ 2 + D) := hp
  have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
  have hrr' : rBar ≤ (r.toNNReal : ℝ) := by rwa [hr_coe]
  let f (σ : R → ℝ^(N + 1)) := σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
  have hlast (k : R) : Measurable fun σ : R → ℝ^(N + 1) => σ k (Fin.last N) := by
    fun_prop
  have hfm : Measurable f := (hlast (b 0)).mul (hlast (b 1))
  have hf (σ : R → ℝ^(N + 1)) : f σ = ∏ z : Fin 2, σ (b z) (Fin.last N) := by
    simp only [f, Fin.prod_univ_two]
  have hfb (σ : R → ℝ^(N + 1)) : |f σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ Fintype.card (Fin 2) := by
    rw [hf]
    exact abs_prod_last_le_prod_one_add_norm_pow σ b
  have hn : 0 < (N : ℝ) + 1 := by positivity
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∃ d, HasDerivAt φ d t ∧ |d| ≤ K / ((N : ℝ) + 1) := by
    have hmain := exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_constraint_estimates
      (R_rep := R) (N := N) (M := M) (h := h) (E₁ := K₁ / ((N : ℝ) + 1))
      (E₂ := K₂ / ((N : ℝ) + 1)) hκpos hr0 hrr ht.1 ht.2 hu0 hu1 hu2 hD1 hD2 hfm hfb
    obtain ⟨d, hd, hdb⟩ := hmain
      (fun o => by
        have h := (hone N M κ h t u (Sum.elim (fun z => some (b z)) ![o, o]) hκ hκ₁ hh
          (Ioo_subset_Icc_self ht) hM hN hconc hu0 huD hud huDk).1 o
        have hg (σ : Option R → ℝ^(N + 1)) :
            (∏ z : Fin 2 ⊕ Fin 2, σ (Sum.elim (fun z => some (b z)) ![o, o] z) (Fin.last N)) =
              f (fun l => σ (some l)) * (σ o) (Fin.last N) ^ 2 := by
          simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, f, sq]
        simp only [hg] at h
        refine le_of_eq_of_le (congrArg abs (congrArg₂ (· - ·) (congrArg (α * ·) ?_) rfl)) h
        refine integral_congr_ae (ae_of_all _ fun d =>
          integral_congr_ae (ae_of_all _ fun σ => ?_))
        dsimp only
        ring)
      (fun x y hxy => by
        have h := (htwo N M κ h t u (Sum.elim (fun z => some (some (b z))) ![x, y]) hκ hκ₁ hh
          (Ioo_subset_Icc_self ht) hM hN hconc hu0 huD hud huDk).2 x y hxy
        have hg (σ : Option (Option R) → ℝ^(N + 1)) :
            (∏ z : Fin 2 ⊕ Fin 2,
                σ (Sum.elim (fun z => some (some (b z))) ![x, y] z) (Fin.last N)) =
              f (fun l => σ (some (some l))) *
                ((σ x) (Fin.last N) * (σ y) (Fin.last N)) := by
          simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, f]
        simp only [hg] at h
        refine le_of_eq_of_le (congrArg abs (congrArg₂ (· - ·) (congrArg (α * ·) ?_) rfl)) h
        refine integral_congr_ae (ae_of_all _ fun d =>
          integral_congr_ae (ae_of_all _ fun σ => ?_))
        dsimp only
        ring)
    refine ⟨d, hd, hdb.trans_eq ?_⟩
    rw [hK, hn₀]
    ring
  have hcont : ContinuousOn φ (Icc 0 1) :=
    continuousOn_integral_integral_pi_shcherbinaTirozziCavity (N := N) (M := M + 1) (R := R)
      (h := h) hκpos r.toNNReal hrr' hu0 hu1 hD1 hfm hfb
  have hmv := abs_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hcont hder
    (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rwa [sub_zero, abs_one, mul_one] at hmv

/-- The increment between `t = 0` and `t = 1` of a product of two last spins is of order
`1/(N+1)`, for confinement in a bounded range, any number of spins and any number of
constraints. -/
private theorem exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div_of_le
    (R : Type) [Fintype R] [LinearOrder R] (κ₀ κ₁ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ) (b : Fin 2 → R),
      κ₀ ≤ κ → κ ≤ κ₁ → |h| ≤ h₀ → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      let P_full := (Measure.pi fun _ : Fin M =>
        Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G_full (p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziHamiltonian κ h u p.1 p.2 x
      let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
      let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂(G_full p)) ^ 2 ∂P_full
      let r := shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q))
      let Gc (s : ℝ) (d : Dis[N, M]) := (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 u d.2.1 d.2.2 x
      let law := cavLaw[N, M, r.toNNReal]
      |(∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
            ∂(Measure.pi fun _ : R => Gc 1 d) ∂law) -
        ∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
            ∂(Measure.pi fun _ : R => Gc 0 d) ∂law| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨Q, -, hphys⟩ := exists_shcherbinaTirozzi_physical_parameter_bounds κ₀ h₀ D hκ₀
  obtain ⟨K₁, hK₁, h₁⟩ :=
    exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div_of_eight_le R κ₀ κ₁ h₀ D hκ₀
  obtain ⟨K_m, hK_m, hmom⟩ :=
    exists_integral_shcherbinaTirozziCavity_prod_last_sq_le (Fin 2) κ₀ h₀ D (10 * D ^ 2) hκ₀
  set K : ℝ := max K₁ (16 * (1 + K_m)) with hK
  have hK0 : 0 ≤ K := hK₁.trans (le_max_left _ _)
  refine ⟨K, hK0, ?_⟩
  intro N M κ h u b hκ hκ₁ hh hM hconc hu0 huD hud huDk P_full G_full ρ q r rBar Gc law
  have hκpos := hκ₀.trans_le hκ
  have hn : 0 < (N : ℝ) + 1 := by positivity
  have hu1 : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hu2 : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hud 1 (by omega)
  have hD1 : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huDk 1 le_rfl (by omega)
  have hD2 : ∀ x, |deriv (deriv u) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using huDk 2 (by omega) (by omega)
  have hum : Measurable u := hu1.continuous.measurable
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD1 huD
  obtain ⟨-, -, -, hr0, hrR, hrr, -⟩ :
      0 ≤ q ∧ q ≤ ρ ∧ ρ ≤ Q ∧ 0 ≤ r ∧ r ≤ 10 * D ^ 2 ∧ rBar ≤ r ∧
        r - rBar ≤ 10 * (2 * D ^ 2 + D) :=
    hphys N M κ h D u hκ hh hM hconc hu0 hgrow hu1 hu2 hD1 hD2
  have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
  have hrr' : rBar ≤ (r.toNNReal : ℝ) := by rwa [hr_coe]
  have hrR' : (r.toNNReal : ℝ) ≤ 10 * D ^ 2 := by rwa [hr_coe]
  rcases M with _ | M
  · have hr_zero : r = 0 := by dsimp only [r, shcherbinaTirozziR]; simp
    have hrBar_zero : rBar = 0 := by dsimp only [rBar, shcherbinaTirozziRBar]; simp
    rw [integral_apply_shcherbinaTirozziCavity_sub_eq_zero_of_no_constraint (N := N) κ h u
      (show r.toNNReal = 0 by rw [hr_zero, Real.toNNReal_zero]) hrBar_zero 1 0
      fun μ => ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
        ∂(Measure.pi fun _ : R => μ), abs_zero]
    exact div_nonneg hK0 hn.le
  have hprob (s : ℝ) (hs : s ≤ 1) (d : Dis[N, M + 1]) : IsProbabilityMeasure (Gc s d) :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκpos hrr' hs hum hu0 d.2.1 d.2.2
  have hlast : Measurable fun x : ℝ^(N + 1) => x (Fin.last N) := by
    fun_prop
  by_cases hN : 8 ≤ N + 1
  swap
  -- for fewer than eight spins both averages are bounded
  · have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        |∫ d, ∫ σ : R → ℝ^(N + 1), ∏ z, σ (b z) (Fin.last N)
          ∂(Measure.pi fun _ : R => Gc s d) ∂law| ≤ 1 + K_m := by
      let F (σ : R → ℝ^(N + 1)) := ∏ z, σ (b z) (Fin.last N)
      have hFm : Measurable F := Finset.measurable_prod _ fun z _ =>
        hlast.comp (measurable_pi_apply (b z))
      have hFb (σ : R → ℝ^(N + 1)) : |F σ| ≤ 1 * ∏ k, (1 + ‖σ k‖) ^ Fintype.card (Fin 2) :=
        abs_prod_last_le_prod_one_add_norm_pow σ b
      have hsqb (σ : R → ℝ^(N + 1)) : |F σ ^ 2| ≤ 1 * 1 * ∏ k, (1 + ‖σ k‖) ^
          (Fintype.card (Fin 2) + Fintype.card (Fin 2)) := by
        rw [sq]
        exact abs_mul_le_mul_prod_one_add_norm_pow (hFb σ) (hFb σ)
      have hint (Φ : (R → ℝ^(N + 1)) → ℝ) (hΦ : Measurable Φ) {C₁ : ℝ} {k : ℕ}
          (hΦb : ∀ σ, |Φ σ| ≤ C₁ * ∏ l, (1 + ‖σ l‖) ^ k) :
          (∀ d, Integrable Φ (Measure.pi fun _ : R => Gc s d)) ∧
            Integrable (fun d => ∫ σ, Φ σ ∂(Measure.pi fun _ : R => Gc s d)) law := by
        refine ⟨fun d => ?_, integrable_integral_pi_shcherbinaTirozziCavity (N := N)
          (M := M + 1) (R := R) (h := h) hκpos r.toNNReal hrr' (t := s) hs hu0 hu1 hD1
          (f := fun _ => Φ) (fun _ σ => hΦb σ) (hΦ.comp measurable_snd)⟩
        exact integrable_pi_tilted_of_confining (μ := volume) hκpos
          (measurable_shcherbinaTirozziCavityHamiltonian_apply κ h r.toNNReal rBar s d.1 hum
            d.2.1 d.2.2).neg.aestronglyMeasurable
          (A := 0) (B := |h| * (∑ i, |d.2.2 i|) + |d.1|) (fun x => by
            rw [zero_add]
            exact neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr' hs.1 hs.2 hu0
              d.2.1 d.2.2 x)
          hΦ.aestronglyMeasurable (fun σ => (Real.norm_eq_abs _).trans_le (hΦb σ))
      have hF := hint F hFm hFb
      have hF2 := hint (fun σ => F σ ^ 2) (hFm.pow_const 2) hsqb
      have h1 := hint (fun _ => (1 : ℝ)) measurable_const (C₁ := 1) (k := 0) (fun σ => by simp)
      have hm := hmom (J := R) N M κ h s rBar r.toNNReal u D b hκ hh hs hrr' hrR'
        (by omega) hconc hu0 hu1 hu2 hD1 hD2
      have habs (x : ℝ) : |x| ≤ 1 + x ^ 2 := by
        nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
      have hpt (d : Dis[N, M + 1]) : |∫ σ, F σ ∂(Measure.pi fun _ : R => Gc s d)| ≤
          1 + ∫ σ, F σ ^ 2 ∂(Measure.pi fun _ : R => Gc s d) := by
        have := hprob s hs.2 d
        refine (abs_integral_le_integral_abs).trans ?_
        refine (integral_mono (hF.1 d).abs ((h1.1 d).add (hF2.1 d)) fun σ => habs _).trans_eq ?_
        simp only [Pi.add_apply]
        rw [integral_add (h1.1 d) (hF2.1 d), integral_const, probReal_univ, one_smul]
      have hone : Integrable (fun _ : Dis[N, M + 1] => (1 : ℝ)) law := integrable_const _
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono hF.2.abs (hone.add hF2.2) hpt).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add hone hF2.2, integral_const, probReal_univ, one_smul]
      exact add_le_add le_rfl hm
    have hsmall : 2 * (1 + K_m) ≤ K / ((N : ℝ) + 1) := by
      rw [le_div_iff₀ hn]
      have hN8 : (N : ℝ) + 1 ≤ 8 := by exact_mod_cast (show N + 1 ≤ 8 by omega)
      refine le_trans ?_ (le_max_right K₁ _)
      nlinarith
    have h1 := hbound 1 ⟨zero_le_one, le_rfl⟩
    have h0 := hbound 0 ⟨le_rfl, zero_le_one⟩
    simp only [Fin.prod_univ_two] at h1 h0
    exact (abs_sub _ _).trans ((add_le_add h1 h0).trans ((two_mul _).symm.trans_le hsmall))
  · have hA := h₁ N M κ h u b hκ hκ₁ hh hM hN hconc hu0 huD hud huDk
    simp only [← Nat.cast_add_one M] at hA
    exact hA.trans (div_le_div_of_nonneg_right (le_max_left _ _) hn.le)

/-- Rescaling the spins by `√κ` produces a model with confinement one. Its hypotheses hold with
constants depending only on a lower bound for `κ`, and its replica-symmetric parameters are
the rescaled ones. -/
private theorem shcherbinaTirozzi_confinement_one_data {N M : ℕ} {κ₀ κ h₀ h D : ℝ}
    (hκ₀ : 0 < κ₀) (hκ : κ₀ ≤ κ) (hh : |h| ≤ h₀) {u : ℝ → ℝ} (hconc : ConcaveOn ℝ univ u)
    (hu0 : ∀ x, u x ≤ 0) (huD : -D ≤ u 0)
    (hud : ∀ j < 4, Differentiable ℝ (iteratedDeriv j u))
    (huDk : ∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) :
    let L := max 1 κ₀⁻¹
    let D' := |D| * L ^ 4
    let u' (y : ℝ) := u (y / Real.sqrt κ)
    let h' := h / Real.sqrt κ
    (|h'| ≤ h₀ * L ∧ ConcaveOn ℝ univ u' ∧ (∀ x, u' x ≤ 0) ∧ -D' ≤ u' 0 ∧
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u')) ∧
      ∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u' x| ≤ D') ∧
    let P := (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    let ρ (κ h : ℝ) (u : ℝ → ℝ) := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2
      ∂((volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziHamiltonian κ h u p.1 p.2 x) ∂P
    let q (κ h : ℝ) (u : ℝ → ℝ) := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k
      ∂((volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziHamiltonian κ h u p.1 p.2 x)) ^ 2 ∂P
    ρ 1 h' u' = κ * ρ κ h u ∧ q 1 h' u' = κ * q κ h u ∧
      ∀ α : ℝ,
        shcherbinaTirozziR u' α (q 1 h' u') (Real.sqrt (ρ 1 h' u' - q 1 h' u')) =
          shcherbinaTirozziR u α (q κ h u) (Real.sqrt (ρ κ h u - q κ h u)) / κ ∧
        shcherbinaTirozziRBar u' α (q 1 h' u') (Real.sqrt (ρ 1 h' u' - q 1 h' u')) =
          shcherbinaTirozziRBar u α (q κ h u) (Real.sqrt (ρ κ h u - q κ h u)) / κ := by
  intro L D' u' h'
  have hκpos := hκ₀.trans_le hκ
  set a := Real.sqrt κ with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hκpos
  have ha2 : a ^ 2 = κ := Real.sq_sqrt hκpos.le
  have hL1 : 1 ≤ L := le_max_left _ _
  have haL : a⁻¹ ≤ L := by
    refine (inv_anti₀ (Real.sqrt_pos.2 hκ₀) (Real.sqrt_le_sqrt hκ)).trans ?_
    rcases le_total 1 κ₀ with h1 | h1
    · exact (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 h1)).trans hL1
    · refine (inv_anti₀ hκ₀ ?_).trans (le_max_right _ _)
      exact (Real.le_sqrt hκ₀.le hκ₀.le).2 (by nlinarith)
  have hu' : u' = fun y => u (a⁻¹ * y) := funext fun y => by
    simp only [u', div_eq_inv_mul]
    rfl
  have hDD' : D ≤ D' := (le_abs_self D).trans
    (le_mul_of_one_le_right (abs_nonneg D) (one_le_pow₀ hL1))
  have hiter (j : ℕ) : iteratedDeriv j u' =
      fun y => a⁻¹ ^ j * iteratedDeriv j u (a⁻¹ * y) := by
    rw [hu', iteratedDeriv_comp_mul_left]
    rfl
  refine ⟨⟨?_, ?_, fun x => hu0 _, ?_, fun j hj => ?_, fun j h1 hj x => ?_⟩, ?_⟩
  · have h₀0 : 0 ≤ h₀ := (abs_nonneg h).trans hh
    dsimp only [h']
    rw [abs_div, abs_of_pos ha0, div_eq_mul_inv]
    exact mul_le_mul hh haL (inv_nonneg.2 ha0.le) h₀0
  · have h := hconc.comp_linearMap (a⁻¹ • LinearMap.id (R := ℝ) (M := ℝ))
    rw [Set.preimage_univ] at h
    rw [hu']
    exact h
  · simp only [u', zero_div]
    exact (neg_le_neg hDD').trans huD
  · rw [hiter]
    exact ((hud j hj).comp (differentiable_id.const_mul a⁻¹)).const_mul _
  · rw [hiter]
    dsimp only
    rw [abs_mul, abs_pow, abs_of_pos (inv_pos.2 ha0)]
    have hpow : a⁻¹ ^ j ≤ L ^ 4 :=
      (pow_le_pow_left₀ (inv_nonneg.2 ha0.le) haL j).trans (pow_le_pow_right₀ hL1 hj)
    refine (mul_le_mul hpow ((huDk j h1 hj _).trans (le_abs_self D)) (abs_nonneg _)
      (pow_nonneg (zero_le_one.trans hL1) 4)).trans_eq ?_
    exact mul_comm _ _
  intro P ρ q
  have hoverlap := shcherbinaTirozzi_overlaps_confinement_one (N := N + 1) (M := M) (κ := κ)
    (h := h) (u := u) hκpos P
  obtain ⟨hρ, hq⟩ :
      ρ 1 h' u' = κ * ρ κ h u ∧ q 1 h' u' = κ * q κ h u := by
    simpa only [Nat.cast_add, Nat.cast_one] using hoverlap
  refine ⟨hρ, hq, fun α => ?_⟩
  have hc : Real.sqrt (ρ 1 h' u' - q 1 h' u') = a * Real.sqrt (ρ κ h u - q κ h u) := by
    rw [hρ, hq, ← mul_sub, Real.sqrt_mul hκpos.le]
  rw [hc, hq, ← ha2, hu']
  have h1 := shcherbinaTirozziR_comp_inv_mul u α (q κ h u) (Real.sqrt (ρ κ h u - q κ h u))
    ha0.ne'
  have h2 := shcherbinaTirozziRBar_comp_inv_mul u α (q κ h u)
    (Real.sqrt (ρ κ h u - q κ h u)) ha0.ne'
  rw [inv_pow] at h1 h2
  rw [ha2] at h1 h2 ⊢
  exact ⟨h1.trans (inv_mul_eq_div _ _), h2.trans (inv_mul_eq_div _ _)⟩

/-- **Talagrand, Theorem 3.2.14, Eq. (3.118).** Along the cavity path at the replica-symmetric
parameters, the product of the last spins of two replicas (equal or distinct) changes by at
most `K/(N+1)` between `t = 0` and `t = 1`, where `K` depends only on the replica index set and
on `κ₀, h₀, D`. -/
theorem exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div
    (R : Type) [Fintype R] [LinearOrder R] (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ) (b : Fin 2 → R),
      κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      let P_full := (Measure.pi fun _ : Fin M =>
        Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G_full (p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziHamiltonian κ h u p.1 p.2 x
      let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
      let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂(G_full p)) ^ 2 ∂P_full
      let r := shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q))
      let Gc (s : ℝ) (d : Dis[N, M]) := (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 u d.2.1 d.2.2 x
      let law := cavLaw[N, M, r.toNNReal]
      |(∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
            ∂(Measure.pi fun _ : R => Gc 1 d) ∂law) -
        ∫ d, ∫ σ : R → ℝ^(N + 1), σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)
            ∂(Measure.pi fun _ : R => Gc 0 d) ∂law| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K, hK, hone⟩ := exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div_of_le R
    1 1 (h₀ * max 1 κ₀⁻¹) (|D| * max 1 κ₀⁻¹ ^ 4) one_pos
  refine ⟨K / κ₀, div_nonneg hK hκ₀.le, ?_⟩
  intro N M κ h u b hκ hh hM hconc hu0 huD hud huDk P_full G_full ρ q r rBar Gc law
  have hκpos := hκ₀.trans_le hκ
  obtain ⟨⟨hh', hconc', hu0', huD', hud', huDk'⟩, -, -, hparam⟩ :=
    shcherbinaTirozzi_confinement_one_data (N := N) (M := M) hκ₀ hκ hh hconc hu0 huD hud huDk
  have hinc := hone N M 1 (h / Real.sqrt κ) (fun y => u (y / Real.sqrt κ)) b le_rfl le_rfl hh'
    hM hconc' hu0' huD' hud' huDk'
  obtain ⟨hr', hrBar'⟩ := hparam ((M : ℝ) / ((N : ℝ) + 1))
  change _ = r / κ at hr'
  change _ = rBar / κ at hrBar'
  dsimp only at hinc
  rw [hr', hrBar'] at hinc
  have hnn : (r / κ).toNNReal = r.toNNReal / ⟨κ, hκpos.le⟩ := by
    rw [Real.toNNReal_div' hκpos.le]
    congr 1
    exact Real.toNNReal_of_nonneg hκpos.le
  rw [hnn] at hinc
  have hscale (t : ℝ) :=
    integral_integral_pi_shcherbinaTirozziCavityGibbs_confinement_one (N := N) (M := M) (h := h)
      (rBar := rBar) (t := t) hκpos r.toNNReal (u := u) P_full
      (fun σ : R → ℝ^(N + 1) => σ (b 0) (Fin.last N) * σ (b 1) (Fin.last N)) (fun σ => by
        simp only [PiLp.smul_apply, smul_eq_mul]
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hκpos.le])
  -- from the rescaled increment to the original one
  have hfinal {A B A' B' : ℝ} (hA : A' = κ * A) (hB : B' = κ * B)
      (h : |A' - B'| ≤ K / ((N : ℝ) + 1)) : |A - B| ≤ K / κ₀ / ((N : ℝ) + 1) := by
    rw [hA, hB, ← mul_sub, abs_mul, abs_of_pos hκpos] at h
    rw [div_right_comm, le_div_iff₀ hκ₀, mul_comm]
    exact (mul_le_mul_of_nonneg_right hκ (abs_nonneg _)).trans h
  exact hfinal (hscale 1) (hscale 0) hinc

/-- **The replica-symmetric equations with accuracy `K/(N+1)`** (the consequence of Talagrand,
Theorem 3.2.14): the quenched overlaps satisfy Eqs. (3.69), (3.76), (3.77) up to `K/(N+1)`. -/
theorem exists_shcherbinaTirozzi_rsEquations_accuracy_div (κ₀ h₀ D : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N M : ℕ) (κ h : ℝ) (u : ℝ → ℝ),
      κ₀ ≤ κ → |h| ≤ h₀ → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ univ u → (∀ x, u x ≤ 0) → -D ≤ u 0 →
      (∀ j < 4, Differentiable ℝ (iteratedDeriv j u)) →
      (∀ j, 1 ≤ j → j ≤ 4 → ∀ x, |iteratedDeriv j u x| ≤ D) →
      let P_full := (Measure.pi fun _ : Fin M =>
        Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
      let G_full (p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziHamiltonian κ h u p.1 p.2 x
      let ρ := ∫ p, ∫ x, ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 ∂(G_full p) ∂P_full
      let q := ∫ p, ((N : ℝ) + 1)⁻¹ * ∑ k, (∫ x, x k ∂(G_full p)) ^ 2 ∂P_full
      let r := shcherbinaTirozziR u (M / (N + 1)) q (Real.sqrt (ρ - q))
      let rBar := shcherbinaTirozziRBar u (M / (N + 1)) q (Real.sqrt (ρ - q))
      let a : ℝ := 2 * κ + r - rBar
      0 < a ∧ |ρ - (a⁻¹ + (r + h ^ 2) / a ^ 2)| ≤ K / ((N : ℝ) + 1) ∧
        |q - (r + h ^ 2) / a ^ 2| ≤ K / ((N : ℝ) + 1) := by
  obtain ⟨K₁, hK₁, h₁⟩ :=
    exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div (Fin 1) κ₀ h₀ D hκ₀
  obtain ⟨K₂, hK₂, h₂⟩ :=
    exists_abs_shcherbinaTirozziCavity_pair_one_sub_zero_le_div (Fin 2) κ₀ h₀ D hκ₀
  set K : ℝ := max K₁ K₂ with hK
  have hK0 : 0 ≤ K := hK₁.trans (le_max_left _ _)
  refine ⟨K, hK0, ?_⟩
  intro N M κ h u hκ hh hM hconc hu0 huD hud huDk P_full G_full ρ q r rBar a
  have hκpos := hκ₀.trans_le hκ
  have hn : 0 < (N : ℝ) + 1 := by positivity
  have hu1 : Differentiable ℝ u := by simpa only [iteratedDeriv_zero] using hud 0 (by omega)
  have hu2 : Differentiable ℝ (deriv u) := by
    simpa only [iteratedDeriv_one] using hud 1 (by omega)
  have hD1 : ∀ x, |deriv u x| ≤ D := by
    simpa only [iteratedDeriv_one] using huDk 1 le_rfl (by omega)
  have hD2 : ∀ x, |deriv (deriv u) x| ≤ D := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using huDk 2 (by omega) (by omega)
  have hgrow := neg_mul_one_add_abs_le_of_abs_deriv_le hu1 hD1 huD
  refine abs_sub_rsEquations_le_of_cavity_increment_le (N := N) (M := M) (κ := κ) (h := h)
    (D := D) (D₂ := D) (ε := K / ((N : ℝ) + 1)) hκpos hM hconc hu0 hgrow hu1 hu2 hD1 hD2
    (div_nonneg hK0 hn.le) fun _ _ _ => ?_
  have hA := h₁ N M κ h u ![0, 0] hκ hh hM hconc hu0 huD hud huDk
  have hB := h₂ N M κ h u ![0, 1] hκ hh hM hconc hu0 huD hud huDk
  refine ⟨?_, hB.trans (div_le_div_of_nonneg_right (le_max_right _ _) hn.le)⟩
  obtain ⟨hr0, -, hrr, -⟩ := shcherbinaTirozzi_rsParameters_bounds hconc hu0 hu1 hu2 hD1 hD2
    (show (0 : ℝ) ≤ M / (N + 1) by positivity) q (Real.sqrt (ρ - q))
  change 0 ≤ r at hr0
  change rBar ≤ r at hrr
  have hlast : Measurable fun x : ℝ^(N + 1) => x (Fin.last N) := by
    fun_prop
  let Gc (s : ℝ) (d : Dis[N, M]) := (volume : Measure (ℝ^(N + 1))).tilted fun x =>
    -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 u d.2.1 d.2.2 x
  -- the second moment of one last spin read as a one replica average
  have hsq (s : ℝ) (hs : s ≤ 1) :
      (∫ d, ∫ x : ℝ^(N + 1), x (Fin.last N) ^ 2 ∂(Gc s d) ∂cavLaw[N, M, r.toNNReal]) =
        ∫ d, ∫ σ : Fin 1 → ℝ^(N + 1), (σ 0) (Fin.last N) * (σ 0) (Fin.last N)
          ∂(Measure.pi fun _ : Fin 1 => Gc s d) ∂cavLaw[N, M, r.toNNReal] := by
    refine integral_congr_ae (ae_of_all _ fun d => ?_)
    have : IsProbabilityMeasure (Gc s d) :=
      isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκpos
        (by rwa [Real.coe_toNNReal r hr0]) hs hu1.continuous.measurable hu0 d.2.1 d.2.2
    simp only [← sq]
    exact (integral_pi_eval (Gc s d) (0 : Fin 1) (fun x : ℝ^(N + 1) => x (Fin.last N) ^ 2)
      (hlast.pow_const 2).aestronglyMeasurable).symm
  change |(∫ d, ∫ x : ℝ^(N + 1), x (Fin.last N) ^ 2 ∂(Gc 1 d) ∂cavLaw[N, M, r.toNNReal]) -
    ∫ d, ∫ x : ℝ^(N + 1), x (Fin.last N) ^ 2 ∂(Gc 0 d) ∂cavLaw[N, M, r.toNNReal]| ≤ _
  rw [hsq 1 le_rfl, hsq 0 zero_le_one]
  exact hA.trans (div_le_div_of_nonneg_right (le_max_left _ _) hn.le)

end SpinGlasses
