/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaDifferenceComparison
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityLastSpinDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSEquations

/-!
# The Shcherbina--Tirozzi model: Proposition 3.2.10 (assembly)

This file finishes the proof of **Talagrand, Proposition 3.2.10** (Eq. (3.107)): along the cavity
path `ν_t` on `ℝ^(N+1)` with `M + 1` constraints (`M + 1 ≤ 10 (N + 1)`) at the replica-symmetric
parameters `(r, r̄)` of Eq. (3.69) with `α = (M + 1) / (N + 1)` and `0 ≤ q ≤ ρ ≤ Q`, for
`f = ε₁²` (1 replica) or `f = ε₁ ε₂` (2 replicas),
```
|ν_t'(f)| ≤ K * (√(ν_t((R_{1,2} - q)²)) + √(ν_t((R_{1,1} - ρ)²)) + (N + 1)⁻¹)
```
where `K` depends only on `κ₀, h₀, D, Q, R, R_diff` (uniformly in `N, M, t`).

It uses the four-term cancellation of Proposition 3.2.1 (`CavityDerivative.lean`), the constraint
symmetry `integral_shcherbinaTirozziCavity_constraint_swap`, the endpoint comparison
`exists_abs_shcherbinaTirozziAuxCavity_one_sub_zero_le` (`CavityLastSpinDerivative.lean`), and
Lemma 3.2.7 (`AuxiliaryCavity.lean`).

## Main declarations

* `SpinGlasses.exists_hasDerivAt_shcherbinaTirozziCavity_sq_last_abs_le`: Proposition 3.2.10 for
  `f = ε₁²`.
* `SpinGlasses.exists_hasDerivAt_shcherbinaTirozziCavity_mul_last_abs_le`: Proposition 3.2.10 for
  `f = ε₁ ε₂`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal Topology RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

/-- **Four-term cancellation for a single observable `g` of `R_rep` replicas:**
for `l₁ ≠ l₂` in `R_rep`, if `|g|²` is bounded along `ν_{t,s}` by `A²`, then:
1. `|α ν_t(g * u'(S_last^{l₁}) * u'(S_last^{l₂})) - r_rs * ν_t(g)| ≤ K * A * E`
2. `|α ν_t(g * (u'' + u'²)(S_last^{l₁})) - rBar_rs * ν_t(g)| ≤ K * A * E`
where `E = √(ν_t((R_{1,2} - q)²)) + √(ν_t((R_{1,1} - ρ)²)) + (N + 1)⁻¹`,
`α = (M + 1) / (N + 1)`, and `r_rs, rBar_rs` are the RS parameters (3.69) at `α`. -/
theorem exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le
    {R_rep : Type} [Fintype R_rep]
    (κ₀ h₀ D Q R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      {g : (R_rep → ℝ^(N + 1)) → ℝ} {C : ℝ} {m : ℕ} {A : ℝ} (l₁ l₂ : R_rep),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      Differentiable ℝ (deriv (deriv u)) → Differentiable ℝ (deriv (deriv (deriv u))) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv u)) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D) → -D ≤ u 0 →
      Measurable g → (∀ σ, |g σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) → 0 ≤ A →
      let P_full := ((gaussianReal 0 r).prod
        ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
      let E_old : AuxDis[N, M] → ℝ^(N + 1) → ℝ := fun w σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
          (fun j => w.1.2.1 j.castSucc) w.1.2.2 σ
      let S_v (s : ℝ) : AuxDis[N, M] → ℝ^(N + 1) × ℝ → ℝ := fun w p =>
        Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
          Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
      let G_aux (s : ℝ) : AuxDis[N, M] → Measure (ℝ^(N + 1) × ℝ) := fun w =>
        ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
          fun p => E_old w p.1 + u (S_v s w p)
      let G_full (d : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) :
          Measure (ℝ^(N + 1)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 σ
      let α : ℝ := ((M : ℝ) + 1) / ((N : ℝ) + 1)
      let c : ℝ := Real.sqrt (ρ - q)
      let Z : ℝ → ℝ := fun y => ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)
      let V : ℝ → ℝ := fun y =>
        (∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z y
      let W : ℝ → ℝ := fun y => (∫ ξ, (deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2) *
        Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z y
      let r_rs : ℝ := α * ∫ z, V (Real.sqrt q * z) ^ 2 ∂(gaussianReal 0 1)
      let rBar_rs : ℝ := α * ∫ z, W (Real.sqrt q * z) ∂(gaussianReal 0 1)
      let Err : ℝ := Real.sqrt (∫ d, ∫ p : Fin 2 → ℝ^(N + 1),
            (((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫ - q) ^ 2
            ∂(Measure.pi fun _ : Fin 2 => G_full d) ∂P_full) +
          Real.sqrt (∫ d, ∫ x : ℝ^(N + 1),
            (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂(G_full d) ∂P_full) +
          ((N : ℝ) + 1)⁻¹
      (∀ s ∈ Ioo (0 : ℝ) 1,
        Integrable (fun w => ∫ σ : R_rep → ℝ^(N + 1) × ℝ, g (fun l => (σ l).1) ^ 2
          ∂(Measure.pi fun _ : R_rep => G_aux s w)) auxLaw[N, M, r] ∧
        ∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ, g (fun l => (σ l).1) ^ 2
          ∂(Measure.pi fun _ : R_rep => G_aux s w) ∂auxLaw[N, M, r] ≤ A ^ 2) →
      (l₁ ≠ l₂ →
        |α * (∫ d, ∫ σ : R_rep → ℝ^(N + 1),
            g σ * (deriv u cfield[N, t, d.2.1, Fin.last M, σ l₁] *
              deriv u cfield[N, t, d.2.1, Fin.last M, σ l₂])
            ∂(Measure.pi fun _ : R_rep => G_full d) ∂P_full) -
          r_rs * (∫ d, ∫ σ : R_rep → ℝ^(N + 1), g σ
            ∂(Measure.pi fun _ : R_rep => G_full d) ∂P_full)| ≤ K * A * Err) ∧
      |α * (∫ d, ∫ σ : R_rep → ℝ^(N + 1),
          g σ * (deriv (deriv u) cfield[N, t, d.2.1, Fin.last M, σ l₁] +
            deriv u cfield[N, t, d.2.1, Fin.last M, σ l₁] ^ 2)
          ∂(Measure.pi fun _ : R_rep => G_full d) ∂P_full) -
        rBar_rs * (∫ d, ∫ σ : R_rep → ℝ^(N + 1), g σ
          ∂(Measure.pi fun _ : R_rep => G_full d) ∂P_full)| ≤ K * A * Err := by
  classical
  obtain ⟨K₀, hK₀_pos, hcomp⟩ :=
    exists_abs_shcherbinaTirozziAuxCavity_one_sub_zero_le (R_rep := R_rep)
      κ₀ h₀ D Q R R_diff hκ₀
  set n : ℕ := Fintype.card R_rep
  set B₁ : ℝ := (1 + (1 + |D|) + |D| + |D| + |D| + |D|) ^ (n + 2)
  set B₂ : ℝ := (1 + (|D| + D ^ 2 + 1) + (|D| + 2 * D ^ 2) + (|D| + 2 * D ^ 2 + 2 * D ^ 2) +
    |D| + |D|) ^ (n + 2)
  set B₀ : ℝ := (1 + 1 + 0 + 0 + |D| + |D|) ^ (n + 2)
  set K : ℝ := K₀ * (11 * max B₁ B₂ + 11 * (|D| + D ^ 2) * B₀) + 1
  have hK_pos : 0 < K := by dsimp only [K, B₁, B₂, B₀]; positivity
  refine ⟨K, hK_pos, fun N M κ h t q ρ rBar r u g C m A l₁ l₂ hκ hh ht0 ht1 hq0 hqρ hρQ
    hrr hrR hrr_diff hM huc hu0 hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4 huD hg hgb hA => ?_⟩
  intro P_full E_old S_v G_aux G_full α c Z V W r_rs rBar_rs Err hg2_all
  have hum : Measurable u := hu1.continuous.measurable
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD1 0)
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hα11 : α ≤ 11 := by
    dsimp only [α]
    rw [div_le_iff₀ (by positivity)]
    have hM' : (M : ℝ) ≤ 10 * ((N : ℝ) + 1) := by exact_mod_cast hM
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hErr0 : 0 ≤ Err := by dsimp only [Err]; positivity
  -- Bounds on `|r_rs|` and `|rBar_rs|`
  obtain ⟨hr0, hrD, hrr_rs, hrBar_low⟩ :=
    shcherbinaTirozzi_rsParameters_bounds huc hu1 hu2 hD1 hD2 hα0 q c
  have habs_r : |r_rs| ≤ 11 * (|D| + D ^ 2) := by
    rw [abs_of_nonneg hr0]
    have h1 : r_rs ≤ 11 * D ^ 2 :=
      hrD.trans (mul_le_mul_of_nonneg_right hα11 (sq_nonneg D))
    linarith [abs_nonneg D]
  have habs_rBar : |rBar_rs| ≤ 11 * (|D| + D ^ 2) := by
    rw [abs_le]
    have h1 : rBar_rs ≤ 11 * D ^ 2 :=
      hrr_rs.trans (hrD.trans (mul_le_mul_of_nonneg_right hα11 (sq_nonneg D)))
    have h2 : -(11 * (D + D ^ 2)) ≤ rBar_rs :=
      (neg_le_neg (mul_le_mul_of_nonneg_right hα11 (by positivity))).trans hrBar_low
    have hD_le : D ≤ |D| := le_abs_self D
    constructor <;> linarith [abs_nonneg D]
  -- Step 1: Compare `ν_{t,1}(g) = ν_t(g)` with `ν_{t,0}(g) = ν_{t,~}(g)` via `ψ = 1`
  have hcmp0 := hcomp N M κ h t q ρ rBar r u (fun _ _ => (1 : ℝ)) (M₀ := 1) (M₁ := 0) (M₂ := 0)
    hκ hh ht0 ht1 hq0 hqρ hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD1 hD2 huD
    (fun _ => differentiable_const 1) (fun _ => by simp)
    (fun _ _ => by norm_num) (fun _ _ => by simp) (fun _ _ => by simp)
    hg hgb hA hg2_all
  simp only [Finset.prod_const_one, mul_one, abs_one, abs_zero] at hcmp0
  rw [integral_pi_shcherbinaTirozziAuxCavity_one κ h r rBar t q ρ u g,
    integral_shcherbinaTirozziAuxCavity_zero κ h r rBar t q ρ hum hu0 g] at hcmp0
  -- Helper: `ν_{t,1}(g * ∏ ψ_l(S_1^l))` equals `ν_t(g * ∏ ψ_l(S_last^l))`
  have hone_eq : ∀ ψ : R_rep → ℝ → ℝ,
      (∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ,
          g (fun l => (σ l).1) * ∏ l, ψ l (S_v 1 w (σ l))
          ∂(Measure.pi fun _ : R_rep => G_aux 1 w) ∂auxLaw[N, M, r]) =
      ∫ d, ∫ σ : R_rep → ℝ^(N + 1),
          g σ * ∏ l, ψ l cfield[N, t, d.2.1, Fin.last M, σ l]
          ∂(Measure.pi fun _ : R_rep => G_full d) ∂P_full := by
    intro ψ
    -- At `v = 1`, `S_v 1 w p = cfield[N, t, w.1.2.1, Fin.last M, p.1]` (independent of `p.2, w.2`)
    have hS1 : ∀ (w : AuxDis[N, M]) (p : ℝ^(N + 1) × ℝ),
        S_v 1 w p = cfield[N, t, w.1.2.1, Fin.last M, p.1] := fun w p => by
      dsimp only [S_v]; simp
    have hG1 : ∀ (w : AuxDis[N, M]),
        (fun p : ℝ^(N + 1) × ℝ => E_old w p.1 + u (S_v 1 w p)) =
        fun p => (-shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u) w.1.2.1
          w.1.2.2 p.1) +
          (0 : ℝ → ℝ) p.2 := fun w => funext fun p => by
      rw [hS1]; dsimp only [E_old]
      rw [neg_shcherbinaTirozziCavityHamiltonian_succ]
      simp only [Pi.zero_apply, add_zero]
    have hpt : ∀ w : AuxDis[N, M],
        (∫ σ : R_rep → ℝ^(N + 1) × ℝ, g (fun l => (σ l).1) * ∏ l, ψ l (S_v 1 w (σ l))
          ∂(Measure.pi fun _ : R_rep => G_aux 1 w)) =
        ∫ a : R_rep → ℝ^(N + 1), g a * ∏ l, ψ l cfield[N, t, w.1.2.1, Fin.last M, a l]
          ∂(Measure.pi fun _ : R_rep => G_full w.1) := fun w => by
      dsimp only [G_aux]
      rw [hG1]
      simp_rw [hS1]
      have h := integral_pi_tilted_prod_add_mul (μ := (volume : Measure (ℝ^(N + 1))))
        (ν := gaussianReal 0 1) (ι := R_rep)
        (fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u) w.1.2.1 w.1.2.2 σ)
        (0 : ℝ → ℝ)
        (fun a : R_rep → ℝ^(N + 1) => g a * ∏ l, ψ l cfield[N, t, w.1.2.1, Fin.last M, a l])
        (fun _ => 1)
      simpa using h
    refine Eq.trans (integral_congr_ae (ae_of_all _ hpt)) ?_
    refine Eq.trans (integral_fun_fst (ν := gaussianReal 0 1)
      (fun d : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) =>
        ∫ a : R_rep → ℝ^(N + 1), g a * ∏ l, ψ l cfield[N, t, d.2.1, Fin.last M, a l]
          ∂(Measure.pi fun _ : R_rep => G_full d))) ?_
    rw [probReal_univ, one_smul]
  constructor
  · -- Part 1: `u'(S^{l₁}) u'(S^{l₂})` with `l₁ ≠ l₂`
    intro hne
    set ψ₁ : R_rep → ℝ → ℝ := fun l x => if l = l₁ ∨ l = l₂ then deriv u x else 1
    have hψ₁d : ∀ l, Differentiable ℝ (ψ₁ l) := fun l => by
      dsimp only [ψ₁]; split_ifs
      · exact hu2
      · exact differentiable_const 1
    have hψ₁₂d : ∀ l, Differentiable ℝ (deriv (ψ₁ l)) := fun l => by
      dsimp only [ψ₁]; split_ifs
      · exact hu3
      · simp
    have hψ₁_0 : ∀ l x, |ψ₁ l x| ≤ 1 + |D| := fun l x => by
      dsimp only [ψ₁]; split_ifs
      · exact (hD1 x).trans ((le_abs_self D).trans (by linarith))
      · rw [abs_one]; linarith [abs_nonneg D]
    have hψ₁_1 : ∀ l x, |deriv (ψ₁ l) x| ≤ |D| := fun l x => by
      dsimp only [ψ₁]; split_ifs
      · exact (hD2 x).trans (le_abs_self D)
      · simp
    have hψ₁_2 : ∀ l x, |deriv (deriv (ψ₁ l)) x| ≤ |D| := fun l x => by
      dsimp only [ψ₁]; split_ifs
      · exact (hD3 x).trans (le_abs_self D)
      · simp
    have hprod₁ : ∀ (v : R_rep → ℝ),
        (∏ l : R_rep, ψ₁ l (v l)) = deriv u (v l₁) * deriv u (v l₂) := fun v => by
      have hsub : ({l₁, l₂} : Finset R_rep) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_sdiff hsub, Finset.prod_pair hne]
      have hrest : ∏ l ∈ Finset.univ \ ({l₁, l₂} : Finset R_rep), ψ₁ l (v l) = 1 :=
        Finset.prod_eq_one fun l hl => by
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hl
          dsimp only [ψ₁]; rw [ite_eq_right hl.2]
      rw [hrest, one_mul]
      dsimp only [ψ₁]; simp
    have hcmp1 := hcomp N M κ h t q ρ rBar r u ψ₁ (M₀ := 1 + |D|) (M₁ := |D|) (M₂ := |D|)
      hκ hh ht0 ht1 hq0 hqρ hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD1 hD2 huD
      hψ₁d hψ₁₂d hψ₁_0 hψ₁_1 hψ₁_2 hg hgb hA hg2_all
    rw [hone_eq ψ₁] at hcmp1
    simp_rw [hprod₁] at hcmp1
    -- Identify `α * ν_{t,0}` via Lemma 3.2.7 (Eq. (3.93))
    have h0_eq := integral_shcherbinaTirozziAuxCavity_zero_deriv_mul (N := N) (M := M)
      (R := R_rep) α κ h r rBar t q ρ hum hu0 hne g
    have h0_comm : (∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ,
          g (fun l => (σ l).1) * (deriv u (S_v 0 w (σ l₁)) * deriv u (S_v 0 w (σ l₂)))
          ∂(Measure.pi fun _ : R_rep => G_aux 0 w) ∂auxLaw[N, M, r]) =
        ∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ,
          (deriv u (S_v 0 w (σ l₁)) * deriv u (S_v 0 w (σ l₂))) * g (fun l => (σ l).1)
          ∂(Measure.pi fun _ : R_rep => G_aux 0 w) ∂auxLaw[N, M, r] :=
      integral_congr_ae (ae_of_all _ fun w => integral_congr_ae (ae_of_all _ fun σ => mul_comm _ _))
    rw [h0_comm] at hcmp1
    -- Combine via triangle inequality: `|α A₁ - r_rs G₁| ≤ α |A₁ - A₀| + |r_rs| |G₁ - G₀|`
    set A₁ : ℝ := ∫ d, ∫ σ : R_rep → ℝ^(N + 1),
      g σ * (deriv u cfield[N, t, d.2.1, Fin.last M, σ l₁] *
        deriv u cfield[N, t, d.2.1, Fin.last M, σ l₂])
      ∂(Measure.pi fun _ : R_rep => G_full d) ∂P_full
    set A₀ : ℝ := ∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ,
      (deriv u (S_v 0 w (σ l₁)) * deriv u (S_v 0 w (σ l₂))) * g (fun l => (σ l).1)
      ∂(Measure.pi fun _ : R_rep => G_aux 0 w) ∂auxLaw[N, M, r]
    set G₁ : ℝ := ∫ d, ∫ σ : R_rep → ℝ^(N + 1), g σ
      ∂(Measure.pi fun _ : R_rep => G_full d) ∂P_full
    set G₀ : ℝ := ∫ d₀, ∫ a : R_rep → ℝ^(N + 1), g a
      ∂(Measure.pi fun _ : R_rep => (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t d₀.1 (fun _ => u) d₀.2.1 d₀.2.2 σ)
      ∂((gaussianReal 0 r).prod
        ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
    have h0_id : α * A₀ = r_rs * G₀ := h0_eq
    have htri : |α * A₁ - r_rs * G₁| ≤ α * |A₁ - A₀| + |r_rs| * |G₁ - G₀| := by
      have hid : α * A₁ - r_rs * G₁ = α * (A₁ - A₀) + r_rs * (G₀ - G₁) := by linarith [h0_id]
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_sub_comm G₀ G₁]
    have hB1_eq : (1 + |(1 + |D|)| + |(|D|)| + |(|D|)| + |D| + |D|) ^ (n + 2) = B₁ := by
      simp only [abs_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + |D|), B₁]
    rw [hB1_eq] at hcmp1
    have h1 : α * |A₁ - A₀| ≤ 11 * (K₀ * A * B₁ * Err) :=
      mul_le_mul hα11 hcmp1 (abs_nonneg _) (by positivity)
    have h2 : |r_rs| * |G₁ - G₀| ≤ (11 * (|D| + D ^ 2)) * (K₀ * A * B₀ * Err) :=
      mul_le_mul habs_r hcmp0 (abs_nonneg _) (by positivity)
    have h3 : B₁ ≤ max B₁ B₂ := le_max_left _ _
    have h4 : K₀ * (11 * B₁ + 11 * (|D| + D ^ 2) * B₀) ≤ K := by
      dsimp only [K]
      have h11 : 11 * B₁ ≤ 11 * max B₁ B₂ := mul_le_mul_of_nonneg_left h3 (by norm_num)
      have hm := mul_le_mul_of_nonneg_left (add_le_add h11 (le_refl (11 * (|D| + D ^ 2) * B₀)))
        hK₀_pos.le
      linarith only [hm]
    calc |α * A₁ - r_rs * G₁|
        ≤ 11 * (K₀ * A * B₁ * Err) + (11 * (|D| + D ^ 2)) * (K₀ * A * B₀ * Err) :=
          htri.trans (add_le_add h1 h2)
      _ = K₀ * (11 * B₁ + 11 * (|D| + D ^ 2) * B₀) * A * Err := by ring
      _ ≤ K * A * Err :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hA) hErr0
  · -- Part 2: `(u'' + u'²)(S^{l₁})`
    set φ₂ : ℝ → ℝ := fun x => deriv (deriv u) x + deriv u x ^ 2
    have hφ₂d : Differentiable ℝ φ₂ := hu3.add (hu2.pow 2)
    have hφ₂_deriv : ∀ x, HasDerivAt φ₂
        (deriv (deriv (deriv u)) x + 2 * deriv u x * deriv (deriv u) x) x := fun x => by
      have h1 := (hu3 x).hasDerivAt
      have h2 := ((hu2 x).hasDerivAt).pow 2
      refine (h1.add h2).congr_deriv ?_
      ring
    have hφ₂_deriv_eq : deriv φ₂ = fun x =>
        deriv (deriv (deriv u)) x + 2 * deriv u x * deriv (deriv u) x :=
      funext fun x => (hφ₂_deriv x).deriv
    have hφ₂₂d : Differentiable ℝ (deriv φ₂) := by
      rw [hφ₂_deriv_eq]
      exact hu4.add ((hu2.const_mul 2).mul hu3)
    have hφ₂_deriv2 : ∀ x, HasDerivAt (deriv φ₂)
        (deriv (deriv (deriv (deriv u))) x +
          2 * (deriv (deriv u) x ^ 2 + deriv u x * deriv (deriv (deriv u)) x)) x := fun x => by
      rw [hφ₂_deriv_eq]
      have h1 := (hu4 x).hasDerivAt
      have h2 := (((hu2 x).hasDerivAt).const_mul 2).mul (hu3 x).hasDerivAt
      refine (h1.add h2).congr_deriv ?_
      ring
    have hφ₂_deriv2_eq : ∀ x, deriv (deriv φ₂) x =
        deriv (deriv (deriv (deriv u))) x +
          2 * (deriv (deriv u) x ^ 2 + deriv u x * deriv (deriv (deriv u)) x) :=
      fun x => (hφ₂_deriv2 x).deriv
    set ψ₂ : R_rep → ℝ → ℝ := fun l x => if l = l₁ then φ₂ x else 1
    have hψ₂d : ∀ l, Differentiable ℝ (ψ₂ l) := fun l => by
      dsimp only [ψ₂]; split_ifs
      · exact hφ₂d
      · exact differentiable_const 1
    have hψ₂₂d : ∀ l, Differentiable ℝ (deriv (ψ₂ l)) := fun l => by
      dsimp only [ψ₂]; split_ifs
      · exact hφ₂₂d
      · simp
    have hψ₂_0 : ∀ l x, |ψ₂ l x| ≤ |D| + D ^ 2 + 1 := fun l x => by
      dsimp only [ψ₂]; split_ifs
      · dsimp only [φ₂]
        have h1 : |deriv (deriv u) x| ≤ |D| := (hD2 x).trans (le_abs_self D)
        have h2 : |deriv u x ^ 2| ≤ D ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD1 x) 2
        linarith [abs_add_le (deriv (deriv u) x) (deriv u x ^ 2)]
      · rw [abs_one]; linarith [abs_nonneg D, sq_nonneg D]
    have hψ₂_1 : ∀ l x, |deriv (ψ₂ l) x| ≤ |D| + 2 * D ^ 2 := fun l x => by
      dsimp only [ψ₂]; split_ifs
      · rw [hφ₂_deriv_eq]
        have h1 : |deriv (deriv (deriv u)) x| ≤ |D| := (hD3 x).trans (le_abs_self D)
        have h2 : |2 * deriv u x * deriv (deriv u) x| ≤ 2 * D ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, sq, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hD1 x) (hD2 x) (abs_nonneg _) hD0)
            zero_le_two
        linarith [abs_add_le (deriv (deriv (deriv u)) x) (2 * deriv u x * deriv (deriv u) x)]
      · simp only [deriv_const', abs_zero]; positivity
    have hψ₂_2 : ∀ l x, |deriv (deriv (ψ₂ l)) x| ≤ |D| + 2 * D ^ 2 + 2 * D ^ 2 := fun l x => by
      dsimp only [ψ₂]; split_ifs
      · rw [hφ₂_deriv2_eq x]
        have h1 : |deriv (deriv (deriv (deriv u))) x| ≤ |D| := (hD4 x).trans (le_abs_self D)
        have h2 : |deriv (deriv u) x ^ 2| ≤ D ^ 2 := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD2 x) 2
        have h3 : |deriv u x * deriv (deriv (deriv u)) x| ≤ D ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul (hD1 x) (hD3 x) (abs_nonneg _) hD0
        have h4 := abs_add_le (deriv (deriv (deriv (deriv u))) x)
          (2 * (deriv (deriv u) x ^ 2 + deriv u x * deriv (deriv (deriv u)) x))
        rw [abs_mul (2 : ℝ), abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] at h4
        have h5 := abs_add_le (deriv (deriv u) x ^ 2) (deriv u x * deriv (deriv (deriv u)) x)
        linarith
      · simp only [deriv_const', abs_zero]; positivity
    have hprod₂ : ∀ (v : R_rep → ℝ), (∏ l : R_rep, ψ₂ l (v l)) = φ₂ (v l₁) := fun v => by
      have hsub : ({l₁} : Finset R_rep) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_sdiff hsub, Finset.prod_singleton]
      have hrest : ∏ l ∈ Finset.univ \ ({l₁} : Finset R_rep), ψ₂ l (v l) = 1 :=
        Finset.prod_eq_one fun l hl => by
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hl
          dsimp only [ψ₂]; rw [ite_eq_right hl.2]
      rw [hrest, one_mul]
      dsimp only [ψ₂]; simp
    have hcmp2 := hcomp N M κ h t q ρ rBar r u ψ₂
      (M₀ := |D| + D ^ 2 + 1) (M₁ := |D| + 2 * D ^ 2) (M₂ := |D| + 2 * D ^ 2 + 2 * D ^ 2)
      hκ hh ht0 ht1 hq0 hqρ hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD1 hD2 huD
      hψ₂d hψ₂₂d hψ₂_0 hψ₂_1 hψ₂_2 hg hgb hA hg2_all
    rw [hone_eq ψ₂] at hcmp2
    simp_rw [hprod₂] at hcmp2
    -- Identify `α * ν_{t,0}` via Lemma 3.2.7 (Eq. (3.94))
    have h0_eq := integral_shcherbinaTirozziAuxCavity_zero_deriv_two (N := N) (M := M)
      (R := R_rep) α κ h r rBar t q ρ hum hu0 l₁ g
    have h0_comm : (∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ,
          g (fun l => (σ l).1) * φ₂ (S_v 0 w (σ l₁))
          ∂(Measure.pi fun _ : R_rep => G_aux 0 w) ∂auxLaw[N, M, r]) =
        ∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ,
          φ₂ (S_v 0 w (σ l₁)) * g (fun l => (σ l).1)
          ∂(Measure.pi fun _ : R_rep => G_aux 0 w) ∂auxLaw[N, M, r] :=
      integral_congr_ae (ae_of_all _ fun w => integral_congr_ae (ae_of_all _ fun σ => mul_comm _ _))
    rw [h0_comm] at hcmp2
    set A₁ : ℝ := ∫ d, ∫ σ : R_rep → ℝ^(N + 1),
      g σ * φ₂ cfield[N, t, d.2.1, Fin.last M, σ l₁]
      ∂(Measure.pi fun _ : R_rep => G_full d) ∂P_full
    set A₀ : ℝ := ∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ,
      φ₂ (S_v 0 w (σ l₁)) * g (fun l => (σ l).1)
      ∂(Measure.pi fun _ : R_rep => G_aux 0 w) ∂auxLaw[N, M, r]
    set G₁ : ℝ := ∫ d, ∫ σ : R_rep → ℝ^(N + 1), g σ
      ∂(Measure.pi fun _ : R_rep => G_full d) ∂P_full
    set G₀ : ℝ := ∫ d₀, ∫ a : R_rep → ℝ^(N + 1), g a
      ∂(Measure.pi fun _ : R_rep => (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t d₀.1 (fun _ => u) d₀.2.1 d₀.2.2 σ)
      ∂((gaussianReal 0 r).prod
        ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
    have h0_id : α * A₀ = rBar_rs * G₀ := h0_eq
    have htri : |α * A₁ - rBar_rs * G₁| ≤ α * |A₁ - A₀| + |rBar_rs| * |G₁ - G₀| := by
      have hid : α * A₁ - rBar_rs * G₁ = α * (A₁ - A₀) + rBar_rs * (G₀ - G₁) := by linarith [h0_id]
      rw [hid]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hα0, abs_sub_comm G₀ G₁]
    have hB2_eq : (1 + |(|D| + D ^ 2 + 1)| + |(|D| + 2 * D ^ 2)| +
        |(|D| + 2 * D ^ 2 + 2 * D ^ 2)| + |D| + |D|) ^ (n + 2) = B₂ := by
      simp only [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |D| + D ^ 2 + 1),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ |D| + 2 * D ^ 2),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ |D| + 2 * D ^ 2 + 2 * D ^ 2), B₂]
    rw [hB2_eq] at hcmp2
    have h1 : α * |A₁ - A₀| ≤ 11 * (K₀ * A * B₂ * Err) :=
      mul_le_mul hα11 hcmp2 (abs_nonneg _) (by positivity)
    have h2 : |rBar_rs| * |G₁ - G₀| ≤ (11 * (|D| + D ^ 2)) * (K₀ * A * B₀ * Err) :=
      mul_le_mul habs_rBar hcmp0 (abs_nonneg _) (by positivity)
    have h3 : B₂ ≤ max B₁ B₂ := le_max_right _ _
    have h4 : K₀ * (11 * B₂ + 11 * (|D| + D ^ 2) * B₀) ≤ K := by
      dsimp only [K]
      have h11 : 11 * B₂ ≤ 11 * max B₁ B₂ := mul_le_mul_of_nonneg_left h3 (by norm_num)
      have hm := mul_le_mul_of_nonneg_left (add_le_add h11 (le_refl (11 * (|D| + D ^ 2) * B₀)))
        hK₀_pos.le
      linarith only [hm]
    calc |α * A₁ - rBar_rs * G₁|
        ≤ 11 * (K₀ * A * B₂ * Err) + (11 * (|D| + D ^ 2)) * (K₀ * A * B₀ * Err) :=
          htri.trans (add_le_add h1 h2)
      _ = K₀ * (11 * B₂ + 11 * (|D| + D ^ 2) * B₀) * A * Err := by ring
      _ ≤ K * A * Err :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hA) hErr0

/-- The terms of the replica differences along the cavity path are integrable: `f` times one factor
`W`, and `f` times a product of two factors `W` at two replicas, for a function `W` of the disorder
and one configuration that grows at most polynomially in the configuration. -/
private theorem integrable_cavity_replica_terms {R : Type*} [Fintype R] {N M : ℕ}
    {κ h rBar t D : ℝ} {r : ℝ≥0} (hκ : 0 < κ) (hrr : rBar ≤ r) (ht : t ∈ Set.Icc 0 1)
    {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u) (hD : ∀ x, |deriv u x| ≤ D)
    {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) {W : CavDis[N, M] → ℝ^(N + 1) → ℝ}
    (hW : Measurable (Function.uncurry W)) {L : ℝ} {k : ℕ}
    (hWb : ∀ d x, |W d x| ≤ L * (1 + ‖x‖) ^ k) :
    let G (d : CavDis[N, M]) : Measure (ℝ^(N + 1)) := volume.tilted fun σ =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 σ
    (∀ o : Option R, Integrable (fun d => ∫ σ : Option R → ℝ^(N + 1),
        f (fun l => σ (some l)) * W d (σ o) ∂(Measure.pi fun _ => G d)) cavLaw[N, M, r]) ∧
      (∀ (a b : Option (Option R)) d, Integrable (fun τ : Option (Option R) → ℝ^(N + 1) =>
        f (fun l => τ (some (some l))) * (W d (τ a) * W d (τ b))) (Measure.pi fun _ => G d)) ∧
      ∀ a b : Option (Option R), Integrable (fun d => ∫ τ : Option (Option R) → ℝ^(N + 1),
        f (fun l => τ (some (some l))) * (W d (τ a) * W d (τ b)) ∂(Measure.pi fun _ => G d))
          cavLaw[N, M, r] := by
  intro G
  have hWm {J : Type _} (o : J) :
      Measurable fun q : CavDis[N, M] × (J → ℝ^(N + 1)) => W q.1 (q.2 o) :=
    hW.comp (measurable_fst.prodMk ((measurable_pi_apply o).comp measurable_snd))
  have hfm {J : Type _} (e : R → J) :
      Measurable fun q : CavDis[N, M] × (J → ℝ^(N + 1)) => f fun l => q.2 (e l) :=
    hf.comp (Measurable.of_eval fun l => (measurable_pi_apply (e l)).comp measurable_snd)
  have hm2 (a b : Option (Option R)) :=
    (hfm fun l => some (some l)).mul ((hWm (J := Option (Option R)) a).mul (hWm b))
  have hb2 (a b : Option (Option R)) d (τ : Option (Option R) → ℝ^(N + 1)) :=
    abs_mul_le_mul_prod_one_add_norm_pow
      (abs_comp_some_le_prod (fun o => abs_comp_some_le_prod hfb o) τ)
      (abs_mul_le_mul_prod_one_add_norm_pow (abs_comp_eval_le_prod (hWb d) τ a)
        (abs_comp_eval_le_prod (hWb d) τ b))
  refine ⟨fun o => integrable_integral_pi_shcherbinaTirozziCavity hκ r hrr ht hu0 hu1 hD
    (fun d σ => abs_mul_le_mul_prod_one_add_norm_pow (abs_comp_some_le_prod hfb σ)
      (abs_comp_eval_le_prod (hWb d) σ o)) ((hfm some).mul (hWm o)), fun a b d => ?_,
    fun a b => integrable_integral_pi_shcherbinaTirozziCavity hκ r hrr ht hu0 hu1 hD
      (hb2 a b) (hm2 a b)⟩
  exact integrable_pi_tilted_of_confining (A := 0) hκ
    (measurable_shcherbinaTirozziCavityHamiltonian_apply κ h r rBar t d.1
      (fun _ => hu1.continuous.measurable) d.2.1 d.2.2).neg.aestronglyMeasurable
    (fun x => by
      rw [zero_add]
      exact neg_shcherbinaTirozziCavityHamiltonian_le κ h d.1 hrr ht.1 ht.2 (fun _ => hu0) d.2.1
        d.2.2 x)
    ((hm2 a b).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (hb2 a b d)

/-- The kernels `U = u'(S) ε` and `V = (u'' + u'²)(S) ε²` of Proposition 3.2.1 and the powers
`ε`, `ε²` of the last spin are measurable and grow at most quadratically. -/
private theorem cavity_kernels_measurable_and_abs_le {N M : ℕ} (t : ℝ) {D : ℝ} {u : ℝ → ℝ}
    (hD1 : ∀ x, |deriv u x| ≤ D) (hD2 : ∀ x, |deriv (deriv u) x| ≤ D) (k : Fin M) :
    (Measurable (Function.uncurry fun (d : CavDis[N, M]) (σ : ℝ^(N + 1)) =>
        deriv u cfield[N, t, d.2.1, k, σ] * σ (Fin.last N)) ∧
      ∀ (d : CavDis[N, M]) (σ : ℝ^(N + 1)),
        |deriv u cfield[N, t, d.2.1, k, σ] * σ (Fin.last N)| ≤ D * (1 + ‖σ‖) ^ 1) ∧
    (Measurable (Function.uncurry fun (d : CavDis[N, M]) (σ : ℝ^(N + 1)) =>
        (deriv (deriv u) cfield[N, t, d.2.1, k, σ] + deriv u cfield[N, t, d.2.1, k, σ] ^ 2) *
          σ (Fin.last N) ^ 2) ∧
      ∀ (d : CavDis[N, M]) (σ : ℝ^(N + 1)),
        |(deriv (deriv u) cfield[N, t, d.2.1, k, σ] + deriv u cfield[N, t, d.2.1, k, σ] ^ 2) *
          σ (Fin.last N) ^ 2| ≤ (D + D ^ 2) * (1 + ‖σ‖) ^ 2) ∧
    (∀ σ : ℝ^(N + 1), |σ (Fin.last N)| ≤ 1 * (1 + ‖σ‖) ^ 1) ∧
      ∀ σ : ℝ^(N + 1), |σ (Fin.last N) ^ 2| ≤ 1 * (1 + ‖σ‖) ^ 2 := by
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD1 0)
  have hε (σ : ℝ^(N + 1)) : |σ (Fin.last N)| ≤ 1 + ‖σ‖ :=
    (PiLp.norm_apply_le σ (Fin.last N)).trans (le_add_of_nonneg_left zero_le_one)
  have hε2 (σ : ℝ^(N + 1)) : |σ (Fin.last N) ^ 2| ≤ (1 + ‖σ‖) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hε σ) 2
  have hS := measurable_cavity_field (N := N) (M := M) t k
  have hεm : Measurable fun q : CavDis[N, M] × ℝ^(N + 1) => q.2 (Fin.last N) := by fun_prop
  refine ⟨⟨((measurable_deriv u).comp hS).mul hεm, fun d σ => ?_⟩,
    ⟨(((measurable_deriv (deriv u)).comp hS).add
      (((measurable_deriv u).comp hS).pow_const 2)).mul (hεm.pow_const 2), fun d σ => ?_⟩,
    fun σ => by simpa using hε σ, fun σ => by simpa using hε2 σ⟩
  · rw [abs_mul, pow_one]
    exact mul_le_mul (hD1 _) (hε σ) (abs_nonneg _) hD0
  · rw [abs_mul]
    exact mul_le_mul (abs_deriv_deriv_add_sq_deriv_le hD1 hD2 _) (hε2 σ) (abs_nonneg _)
      (by positivity)

/-- **Proposition 3.2.1 with one constraint.** By the symmetry between the `M + 1` constraints, the
sum over the constraints in the derivative of `ν_t(f)` is `M + 1` times the term of the last one:
`ν_t'(f) = (α 𝔼 D(V) - r̄ 𝔼 D(ε²)) / 2 + (α 𝔼 P(U ⊗ U) - r 𝔼 P(ε ⊗ ε))`, with
`α = (M + 1) / (N + 1)`, `D = replicaDiff G_t f`, `P = replicaPairAverage G_t f`. -/
private theorem hasDerivAt_shcherbinaTirozziCavity_last_constraint {R : Type*} [Fintype R]
    [LinearOrder R] {N M : ℕ} {κ h t rBar D : ℝ} {r : ℝ≥0} (hκ : 0 < κ) (hrr : rBar ≤ r)
    (ht0 : 0 < t) (ht1 : t < 1) {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u)
    (hu2 : Differentiable ℝ (deriv u)) (hD1 : ∀ x, |deriv u x| ≤ D)
    (hD2 : ∀ x, |deriv (deriv u) x| ≤ D) {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f)
    {C : ℝ} {m : ℕ} (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) :
    let G (s : ℝ) (d : CavDis[N, M + 1]) : Measure (ℝ^(N + 1)) := volume.tilted fun σ =>
      -shcherbinaTirozziCavityHamiltonian κ h r rBar s d.1 (fun _ => u) d.2.1 d.2.2 σ
    let U (d : CavDis[N, M + 1]) (σ : ℝ^(N + 1)) : ℝ :=
      deriv u cfield[N, t, d.2.1, Fin.last M, σ] * σ (Fin.last N)
    let V (d : CavDis[N, M + 1]) (σ : ℝ^(N + 1)) : ℝ :=
      (deriv (deriv u) cfield[N, t, d.2.1, Fin.last M, σ] +
        deriv u cfield[N, t, d.2.1, Fin.last M, σ] ^ 2) * σ (Fin.last N) ^ 2
    HasDerivAt (fun s => ∫ d, ∫ σ, f σ ∂(Measure.pi fun _ : R => G s d) ∂cavLaw[N, M + 1, r])
      ((((M : ℝ) + 1) / ((N : ℝ) + 1) *
            (∫ d, replicaDiff (G t d) f (V d) ∂cavLaw[N, M + 1, r]) -
          rBar * ∫ d, replicaDiff (G t d) f (fun σ => σ (Fin.last N) ^ 2)
            ∂cavLaw[N, M + 1, r]) / 2 +
        (((M : ℝ) + 1) / ((N : ℝ) + 1) *
            (∫ d, replicaPairAverage (G t d) f (fun a b => U d a * U d b) ∂cavLaw[N, M + 1, r]) -
          r * ∫ d, replicaPairAverage (G t d) f (fun a b => a (Fin.last N) * b (Fin.last N))
            ∂cavLaw[N, M + 1, r])) t := by
  intro G U V
  obtain ⟨hIV, hIU, hIPε, hIDε, hderiv⟩ :=
    hasDerivAt_integral_integral_pi_shcherbinaTirozziCavity (N := N) (M := M + 1) (R := R)
      (h := h) hκ r hrr hu0 hu1 hu2 hD1 hD2 ht0 ht1 hf hfb
  have hV (k : Fin (M + 1)) : ∫ d, replicaDiff (G t d) f (fun σ =>
        (deriv (deriv u) cfield[N, t, d.2.1, k, σ] + deriv u cfield[N, t, d.2.1, k, σ] ^ 2) *
          σ (Fin.last N) ^ 2) ∂cavLaw[N, M + 1, r] =
      ∫ d, replicaDiff (G t d) f (V d) ∂cavLaw[N, M + 1, r] := by
    have hi (k : Fin (M + 1)) := (integrable_cavity_replica_terms (h := h) hκ hrr
      ⟨ht0.le, ht1.le⟩ hu0 hu1 hD1 hf hfb
      (cavity_kernels_measurable_and_abs_le (N := N) t hD1 hD2 k).2.1.1
      (cavity_kernels_measurable_and_abs_le (N := N) t hD1 hD2 k).2.1.2).1
    have hs (o : Option R) := integral_shcherbinaTirozziCavity_constraint_swap
      (R_rep := Option R) κ h r rBar t u k fun row σ => f (fun l => σ (some l)) *
        ((deriv (deriv u) cfield[N, t, (fun _ : Fin 1 => row), 0, σ o] +
          deriv u cfield[N, t, (fun _ : Fin 1 => row), 0, σ o] ^ 2) * (σ o) (Fin.last N) ^ 2)
    refine (integral_replicaDiff_eq (hi k)).trans (Eq.trans ?_
      (integral_replicaDiff_eq (hi (Fin.last M))).symm)
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => hs (some i))
      (congrArg _ (hs none))
  have hU (k : Fin (M + 1)) : ∫ d, replicaPairAverage (G t d) f (fun a b =>
        (deriv u cfield[N, t, d.2.1, k, a] * a (Fin.last N)) *
          (deriv u cfield[N, t, d.2.1, k, b] * b (Fin.last N))) ∂cavLaw[N, M + 1, r] =
      ∫ d, replicaPairAverage (G t d) f (fun a b => U d a * U d b) ∂cavLaw[N, M + 1, r] :=
    integral_shcherbinaTirozziCavity_constraint_swap (R_rep := Option (Option R)) κ h r rBar t u k
      fun row τ => f (fun l => τ (some (some l))) * replicaPairCombination (fun a b =>
        (deriv u cfield[N, t, (fun _ : Fin 1 => row), 0, a] * a (Fin.last N)) *
          (deriv u cfield[N, t, (fun _ : Fin 1 => row), 0, b] * b (Fin.last N))) τ
  refine hderiv.congr_deriv ?_
  have hsum (k : Fin (M + 1)) := (integral_add ((hIV k).div_const 2) (hIU k)).trans
    (congrArg₂ (· + ·) ((integral_div 2 _).trans (congrArg (· / 2) (hV k))) (hU k))
  rw [Finset.sum_congr rfl fun k _ => hsum k,
    integral_add (hIPε.const_mul (r : ℝ)) ((hIDε.const_mul rBar).div_const 2), integral_div,
    integral_const_mul, integral_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, div_eq_mul_inv ((M : ℝ) + 1)]
  ring

/-- **Assembly of Proposition 3.2.1.** The derivative of `ν_t(f)` along the cavity path is small
as soon as, at time `t`, the two replaced averages are close: the diagonal terms
`α ν_t(f ε_o² (u'' + u'²)(S_o))` to `r̄ ν_t(f ε_o²)`, and the off-diagonal terms
`α ν_t(f ε_a ε_b u'(S_a) u'(S_b))` to `r ν_t(f ε_a ε_b)`. The numbers `r, r̄` are arbitrary
with `r̄ ≤ r`. -/
theorem exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_constraint_estimates
    {R_rep : Type} [Fintype R_rep] [LinearOrder R_rep] {N M : ℕ} {κ h t r rBar D E₁ E₂ : ℝ}
    (hκ0 : 0 < κ) (hr0 : 0 ≤ r) (hrr : rBar ≤ r) (ht0 : 0 < t) (ht1 : t < 1)
    {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0) (hu1 : Differentiable ℝ u)
    (hu2 : Differentiable ℝ (deriv u)) (hD1 : ∀ x, |deriv u x| ≤ D)
    (hD2 : ∀ x, |deriv (deriv u) x| ≤ D)
    {f : (R_rep → ℝ^(N + 1)) → ℝ} (hf : Measurable f) {C : ℝ} {m : ℕ}
    (hfb : ∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) :
    let α : ℝ := ((M : ℝ) + 1) / ((N : ℝ) + 1)
    let P_full := ((gaussianReal 0 r.toNNReal).prod
      ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
    let G_full (s : ℝ) (d : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) :
        Measure (ℝ^(N + 1)) :=
      (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 (fun _ => u) d.2.1 d.2.2 σ
    let U (d : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) (σ : ℝ^(N + 1)) :=
      deriv u cfield[N, t, d.2.1, Fin.last M, σ] * σ (Fin.last N)
    let V (d : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) (σ : ℝ^(N + 1)) :=
      (deriv (deriv u) cfield[N, t, d.2.1, Fin.last M, σ] +
        deriv u cfield[N, t, d.2.1, Fin.last M, σ] ^ 2) * σ (Fin.last N) ^ 2
    (∀ o : Option R_rep,
      |α * (∫ d, ∫ σ : Option R_rep → ℝ^(N + 1), f (fun l => σ (some l)) * V d (σ o)
          ∂(Measure.pi fun _ : Option R_rep => G_full t d) ∂P_full) -
        rBar * (∫ d, ∫ σ : Option R_rep → ℝ^(N + 1),
          f (fun l => σ (some l)) * (σ o) (Fin.last N) ^ 2
          ∂(Measure.pi fun _ : Option R_rep => G_full t d) ∂P_full)| ≤ E₁) →
    (∀ a b : Option (Option R_rep), a ≠ b →
      |α * (∫ d, ∫ τ : Option (Option R_rep) → ℝ^(N + 1),
          f (fun l => τ (some (some l))) * (U d (τ a) * U d (τ b))
          ∂(Measure.pi fun _ : Option (Option R_rep) => G_full t d) ∂P_full) -
        r * (∫ d, ∫ τ : Option (Option R_rep) → ℝ^(N + 1),
          f (fun l => τ (some (some l))) * ((τ a) (Fin.last N) * (τ b) (Fin.last N))
          ∂(Measure.pi fun _ : Option (Option R_rep) => G_full t d) ∂P_full)| ≤ E₂) →
    ∃ D_val : ℝ, HasDerivAt
        (fun s => ∫ d, ∫ σ : R_rep → ℝ^(N + 1), f σ
          ∂(Measure.pi fun _ : R_rep => G_full s d) ∂P_full) D_val t ∧
      |D_val| ≤ ((Fintype.card R_rep : ℝ) + 1) * E₁ +
        3 * ((Fintype.card R_rep : ℝ) + 1) ^ 2 * E₂ := by
  intro α P_full G_full U V hterm1 hterm2
  have hr : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
  have hrr' : rBar ≤ (r.toNNReal : ℝ) := hrr.trans_eq hr.symm
  have ht : t ∈ Set.Icc 0 1 := ⟨ht0.le, ht1.le⟩
  refine ⟨_, hasDerivAt_shcherbinaTirozziCavity_last_constraint hκ0 hrr' ht0 ht1 hu0 hu1 hu2
    hD1 hD2 hf hfb, ?_⟩
  obtain ⟨⟨hUm, hUb⟩, ⟨hVm, hVb⟩, hεb, hε2b⟩ :=
    cavity_kernels_measurable_and_abs_le (N := N) t hD1 hD2 (Fin.last M)
  have hUi := (integrable_cavity_replica_terms (h := h) hκ0 hrr' ht hu0 hu1 hD1 hf hfb hUm hUb).2
  have hVi := (integrable_cavity_replica_terms (h := h) hκ0 hrr' ht hu0 hu1 hD1 hf hfb hVm hVb).1
  have hεi := (integrable_cavity_replica_terms (M := M + 1) (h := h) hκ0 hrr' ht hu0 hu1 hD1 hf hfb
    (W := fun _ σ => σ (Fin.last N)) (by fun_prop) fun _ => hεb).2
  have hε2i := (integrable_cavity_replica_terms (M := M + 1) (h := h) hκ0 hrr' ht hu0 hu1 hD1 hf hfb
    (W := fun _ σ => σ (Fin.last N) ^ 2) (by fun_prop) fun _ => hε2b).1
  have hDiff := abs_mul_integral_replicaDiff_sub_le (P := P_full) (ν := G_full t) (F := f)
    (h := V) (h' := fun _ σ => σ (Fin.last N) ^ 2) α rBar hVi hε2i hterm1
  have hPair := abs_mul_integral_replicaPairAverage_sub_le (P := P_full) (ν := G_full t) (F := f)
    (U := fun d a b => U d a * U d b) (U' := fun _ a b => a (Fin.last N) * b (Fin.last N))
    α r.toNNReal hUi.1 hUi.2 hεi.1 hεi.2 fun a b hab =>
      (congrArg (fun x : ℝ => |α * _ - x * _|) hr).trans_le (hterm2 a b hab)
  have hE₁ : 0 ≤ E₁ := (abs_nonneg _).trans (hterm1 none)
  have hE₂ : 0 ≤ E₂ := (abs_nonneg _).trans (hterm2 (some none) none (by simp))
  have hn : (0 : ℝ) ≤ Fintype.card R_rep := Nat.cast_nonneg _
  refine (abs_add_le _ _).trans (add_le_add ?_ (hPair.trans ?_))
  · rw [abs_div, abs_two, div_le_iff₀ two_pos]
    exact hDiff.trans (by nlinarith only [hE₁, hn])
  · exact mul_le_mul_of_nonneg_right (by nlinarith only [hn]) hE₂

/-- **General Proposition 3.2.10 for any `f : (R_rep → ℝ^(N+1)) → ℝ`** whose products with
`ε_a ε_b` have bounded `L²` norm along `ν_{t,s}`: along the cavity path `ν_t` at the RS parameters
`(r, r̄)` of Eq. (3.69) with `α = (M + 1) / (N + 1)`,
`|ν_t'(f)| ≤ K * A * (√(ν_t((R_{1,2} - q)²)) + √(ν_t((R_{1,1} - ρ)²)) + (N + 1)⁻¹)`.

Specializing to `f = ε₁²` (`R_rep = Fin 1`) and `f = ε₁ ε₂` (`R_rep = Fin 2`) gives
Talagrand's Proposition 3.2.10 (Eq. (3.107)). -/
theorem exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_mul_last_sq_le
    {R_rep : Type} [Fintype R_rep] [LinearOrder R_rep]
    (κ₀ h₀ D Q R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ : ℝ) (u : ℝ → ℝ)
      {f : (R_rep → ℝ^(N + 1)) → ℝ} {C : ℝ} {m : ℕ} {A : ℝ},
      κ₀ ≤ κ → |h| ≤ h₀ → 0 < t → t < 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      M ≤ 10 * (N + 1) → ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) →
      Differentiable ℝ u → Differentiable ℝ (deriv u) →
      Differentiable ℝ (deriv (deriv u)) → Differentiable ℝ (deriv (deriv (deriv u))) →
      (∀ x, |deriv u x| ≤ D) → (∀ x, |deriv (deriv u) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv u)) x| ≤ D) →
      (∀ x, |deriv (deriv (deriv (deriv u))) x| ≤ D) → -D ≤ u 0 →
      Measurable f → (∀ σ, |f σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) → 0 ≤ A →
      let α : ℝ := ((M : ℝ) + 1) / ((N : ℝ) + 1)
      let c : ℝ := Real.sqrt (ρ - q)
      let Z : ℝ → ℝ := fun y => ∫ ξ, Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)
      let V : ℝ → ℝ := fun y =>
        (∫ ξ, deriv u (y + c * ξ) * Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z y
      let W : ℝ → ℝ := fun y => (∫ ξ, (deriv (deriv u) (y + c * ξ) + deriv u (y + c * ξ) ^ 2) *
        Real.exp (u (y + c * ξ)) ∂(gaussianReal 0 1)) / Z y
      let r : ℝ := α * ∫ z, V (Real.sqrt q * z) ^ 2 ∂(gaussianReal 0 1)
      let rBar : ℝ := α * ∫ z, W (Real.sqrt q * z) ∂(gaussianReal 0 1)
      r ≤ R → r - rBar ≤ R_diff →
      let P_full := ((gaussianReal 0 r.toNNReal).prod
        ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
      let E_old : AuxDis[N, M] → ℝ^(N + 1) → ℝ := fun w σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar t w.1.1 (fun _ => u)
          (fun j => w.1.2.1 j.castSucc) w.1.2.2 σ
      let S_v (s : ℝ) : AuxDis[N, M] → ℝ^(N + 1) × ℝ → ℝ := fun w p =>
        Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
          Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
      let G_aux (s : ℝ) : AuxDis[N, M] → Measure (ℝ^(N + 1) × ℝ) := fun w =>
        ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
          fun p => E_old w p.1 + u (S_v s w p)
      let G_full (s : ℝ) (d : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) :
          Measure (ℝ^(N + 1)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r.toNNReal rBar s d.1 (fun _ => u) d.2.1 d.2.2 σ
      (∀ (o : Option R_rep) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
        Integrable (fun w => ∫ σ : Option R_rep → ℝ^(N + 1) × ℝ,
            (f (fun l => (σ (some l)).1) * (σ o).1 (Fin.last N) ^ 2) ^ 2
            ∂(Measure.pi fun _ : Option R_rep => G_aux s w)) auxLaw[N, M, r.toNNReal] ∧
          ∫ w, ∫ σ : Option R_rep → ℝ^(N + 1) × ℝ,
            (f (fun l => (σ (some l)).1) * (σ o).1 (Fin.last N) ^ 2) ^ 2
            ∂(Measure.pi fun _ : Option R_rep => G_aux s w) ∂auxLaw[N, M, r.toNNReal] ≤ A ^ 2) →
      (∀ (a b : Option (Option R_rep)) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
        Integrable (fun w => ∫ σ : Option (Option R_rep) → ℝ^(N + 1) × ℝ,
            (f (fun l => (σ (some (some l))).1) *
              ((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N))) ^ 2
            ∂(Measure.pi fun _ : Option (Option R_rep) => G_aux s w)) auxLaw[N, M, r.toNNReal] ∧
          ∫ w, ∫ σ : Option (Option R_rep) → ℝ^(N + 1) × ℝ,
            (f (fun l => (σ (some (some l))).1) *
              ((σ a).1 (Fin.last N) * (σ b).1 (Fin.last N))) ^ 2
            ∂(Measure.pi fun _ : Option (Option R_rep) => G_aux s w)
            ∂auxLaw[N, M, r.toNNReal] ≤ A ^ 2) →
      ∃ D_val : ℝ, HasDerivAt
          (fun s => ∫ d, ∫ σ : R_rep → ℝ^(N + 1), f σ
            ∂(Measure.pi fun _ : R_rep => G_full s d) ∂P_full) D_val t ∧
        |D_val| ≤ K * A *
          (Real.sqrt (∫ d, ∫ p : Fin 2 → ℝ^(N + 1),
              (((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫ - q) ^ 2
              ∂(Measure.pi fun _ : Fin 2 => G_full t d) ∂P_full) +
            Real.sqrt (∫ d, ∫ x : ℝ^(N + 1),
              (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂(G_full t d) ∂P_full) +
            ((N : ℝ) + 1)⁻¹) := by
  obtain ⟨K₁, hK₁_pos, hcancel1⟩ :=
    exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le (R_rep := Option R_rep)
      κ₀ h₀ D Q R R_diff hκ₀
  obtain ⟨K₂, hK₂_pos, hcancel2⟩ :=
    exists_abs_shcherbinaTirozziCavity_constraint_sub_rs_le (R_rep := Option (Option R_rep))
      κ₀ h₀ D Q R R_diff hκ₀
  set n : ℕ := Fintype.card R_rep
  set K : ℝ := ((n : ℝ) + 1) * K₁ + (3 * ((n : ℝ) + 1) ^ 2) * K₂ + 1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK_pos, fun N M κ h t q ρ u f C m A hκ hh ht0 ht1 hq0 hqρ hρQ hM huc hu0 hu1 hu2
    hu3 hu4 hD1 hD2 hD3 hD4 huD hf hfb hA => ?_⟩
  intro α c Z V W r rBar hrR hrr_diff P_full E_old S_v G_aux G_full hA1 hA2
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  obtain ⟨hr0, -, hrr, -⟩ :=
    shcherbinaTirozzi_rsParameters_bounds huc hu1 hu2 hD1 hD2 hα0 q c
  have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
  have hrr' : rBar ≤ (r.toNNReal : ℝ) := by rw [hr_coe]; exact hrr
  have hrR' : (r.toNNReal : ℝ) ≤ R := by rw [hr_coe]; exact hrR
  have hrr_diff' : (r.toNNReal : ℝ) - rBar ≤ R_diff := by rw [hr_coe]; exact hrr_diff
  set U : Fin (M + 1) → CavDis[N, M + 1] → ℝ^(N + 1) → ℝ := fun k d σ =>
    deriv u cfield[N, t, d.2.1, k, σ] * σ (Fin.last N)
  set V_k : Fin (M + 1) → CavDis[N, M + 1] → ℝ^(N + 1) → ℝ := fun k d σ =>
    (deriv (deriv u) cfield[N, t, d.2.1, k, σ] + deriv u cfield[N, t, d.2.1, k, σ] ^ 2) *
      σ (Fin.last N) ^ 2
  have hε_m : Measurable fun x : ℝ^(N + 1) => x (Fin.last N) := by
    fun_prop
  have hε_b : ∀ x : ℝ^(N + 1), |x (Fin.last N)| ≤ 1 * (1 + ‖x‖) ^ 1 := fun x => by
    rw [one_mul, pow_one]
    exact (show |x (Fin.last N)| ≤ ‖x‖ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x (Fin.last N)).trans (by linarith)
  have hε2_b : ∀ x : ℝ^(N + 1), |x (Fin.last N) ^ 2| ≤ 1 * (1 + ‖x‖) ^ 2 := fun x => by
    rw [one_mul, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((show |x (Fin.last N)| ≤ ‖x‖ by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x (Fin.last N)).trans (by linarith))
      2
  set Err : ℝ := Real.sqrt (∫ d, ∫ p : Fin 2 → ℝ^(N + 1),
        (((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫ - q) ^ 2
        ∂(Measure.pi fun _ : Fin 2 => G_full t d) ∂P_full) +
      Real.sqrt (∫ d, ∫ x : ℝ^(N + 1),
        (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂(G_full t d) ∂P_full) +
      ((N : ℝ) + 1)⁻¹
  have hErr0 : 0 ≤ Err := by dsimp only [Err]; positivity
  -- Helper: single `Option R_rep` term bound via `hcancel1`
  have hterm1 : ∀ o : Option R_rep,
      |α * (∫ d, ∫ σ : Option R_rep → ℝ^(N + 1), f (fun l => σ (some l)) * V_k (Fin.last M) d (σ o)
          ∂(Measure.pi fun _ : Option R_rep => G_full t d) ∂P_full) -
        rBar * (∫ d, ∫ σ : Option R_rep → ℝ^(N + 1),
          f (fun l => σ (some l)) * (σ o) (Fin.last N) ^ 2
          ∂(Measure.pi fun _ : Option R_rep => G_full t d) ∂P_full)| ≤ K₁ * A * Err := by
    intro o
    set g₁ : (Option R_rep → ℝ^(N + 1)) → ℝ := fun σ =>
      f (fun l => σ (some l)) * (σ o) (Fin.last N) ^ 2
    have hg₁m : Measurable g₁ :=
      (hf.comp (Measurable.of_eval fun l => measurable_pi_apply (some l))).mul
        ((hε_m.comp (measurable_pi_apply o)).pow_const 2)
    have hg₁b : ∀ σ, |g₁ σ| ≤ C * ∏ l : Option R_rep, (1 + ‖σ l‖) ^ (m + 2) := fun σ => by
      dsimp only [g₁]
      have h1 := abs_comp_some_le_prod hfb σ
      have h2 := abs_comp_eval_le_prod hε2_b σ o
      simpa only [mul_one] using abs_mul_le_mul_prod_one_add_norm_pow h1 h2
    have hc1 := (hcancel1 N M κ h t q ρ rBar r.toNNReal u (g := g₁) o o hκ hh ht0.le ht1.le
      hq0 hqρ hρQ hrr' hrR' hrr_diff' hM huc hu0 hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4 huD
      hg₁m hg₁b hA (fun s hs => hA1 o s hs)).2
    refine le_of_eq_of_le (congrArg abs ?_) hc1
    congr 2
    refine integral_congr_ae (ae_of_all _ fun d => integral_congr_ae (ae_of_all _ fun σ => ?_))
    dsimp only [g₁, V_k]; ring
  -- Helper: single `Option (Option R_rep)` off-diagonal term bound via `hcancel2`
  have hterm2 : ∀ {a b : Option (Option R_rep)}, a ≠ b →
      |α * (∫ d, ∫ τ : Option (Option R_rep) → ℝ^(N + 1),
          f (fun l => τ (some (some l))) * (U (Fin.last M) d (τ a) * U (Fin.last M) d (τ b))
          ∂(Measure.pi fun _ : Option (Option R_rep) => G_full t d) ∂P_full) -
        r * (∫ d, ∫ τ : Option (Option R_rep) → ℝ^(N + 1),
          f (fun l => τ (some (some l))) * ((τ a) (Fin.last N) * (τ b) (Fin.last N))
          ∂(Measure.pi fun _ : Option (Option R_rep) => G_full t d) ∂P_full)| ≤ K₂ * A * Err := by
    intro a b hne
    set g₂ : (Option (Option R_rep) → ℝ^(N + 1)) → ℝ := fun τ =>
      f (fun l => τ (some (some l))) * ((τ a) (Fin.last N) * (τ b) (Fin.last N))
    have hg₂m : Measurable g₂ :=
      (hf.comp (Measurable.of_eval fun l => measurable_pi_apply (some (some l)))).mul
        ((hε_m.comp (measurable_pi_apply a)).mul (hε_m.comp (measurable_pi_apply b)))
    have hg₂b : ∀ τ, |g₂ τ| ≤ C * ∏ l : Option (Option R_rep), (1 + ‖τ l‖) ^ (m + 2) := fun τ => by
      dsimp only [g₂]
      have h1 : |f (fun l => τ (some (some l)))| ≤
          C * ∏ l : Option (Option R_rep), (1 + ‖τ l‖) ^ m :=
        abs_comp_some_le_prod (fun o => abs_comp_some_le_prod hfb o) τ
      have h2 := abs_comp_eval_le_prod hε_b τ a
      have h3 := abs_comp_eval_le_prod hε_b τ b
      have h23 := abs_mul_le_mul_prod_one_add_norm_pow h2 h3
      rw [mul_one] at h23
      simpa only [mul_one] using abs_mul_le_mul_prod_one_add_norm_pow h1 h23
    have hc2 := (hcancel2 N M κ h t q ρ rBar r.toNNReal u (g := g₂) a b hκ hh ht0.le ht1.le
      hq0 hqρ hρQ hrr' hrR' hrr_diff' hM huc hu0 hu1 hu2 hu3 hu4 hD1 hD2 hD3 hD4 huD
      hg₂m hg₂b hA (fun s hs => hA2 a b s hs)).1 hne
    refine le_of_eq_of_le (congrArg abs ?_) hc2
    congr 2
    refine integral_congr_ae (ae_of_all _ fun d => integral_congr_ae (ae_of_all _ fun τ => ?_))
    dsimp only [g₂, U]; ring
  have hmain := exists_hasDerivAt_shcherbinaTirozziCavity_abs_le_of_constraint_estimates
    (R_rep := R_rep) (N := N) (M := M) (h := h) (E₁ := K₁ * A * Err) (E₂ := K₂ * A * Err)
    hκ0 hr0 hrr ht0 ht1 hu0 hu1 hu2 hD1 hD2 hf hfb hterm1 (fun a b hab => hterm2 hab)
  obtain ⟨D_val, hderiv, hbound⟩ := hmain
  refine ⟨D_val, hderiv, hbound.trans ?_⟩
  have hK_le : ((n : ℝ) + 1) * K₁ + (3 * ((n : ℝ) + 1) ^ 2) * K₂ ≤ K := by dsimp only [K]; linarith
  calc _ = (((n : ℝ) + 1) * K₁ + (3 * ((n : ℝ) + 1) ^ 2) * K₂) * A * Err := by
        dsimp only [n]; ring
    _ ≤ K * A * Err := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_le hA) hErr0

end SpinGlasses
