/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.NestedSqAdd
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEstimates

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
public import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityGronwall
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityLastSpinMoments
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityDerivative

/-!
# The Shcherbina--Tirozzi model: Proposition 3.2.10 (cavity derivative of last-spin moments)

This file formalizes **Talagrand, Proposition 3.2.10** (Eqs. (3.107)--(3.110)) in Section 3.2 of
*Spin Glasses: A Challenge for Mathematicians*, Vol. I:

For a system on `ℝ^(N+1)` with `M + 1` constraints (`M + 1 ≤ 10 (N + 1)`), along the cavity path
`ν_t` at the replica-symmetric parameters `r = Ψ(q, ρ)`, `r̄ = Ψ̄(q, ρ)` of Eq. (3.69) (with
`α = (M + 1) / (N + 1)`), and for `f(σ) = ε₁²` or `f(σ) = ε₁ ε₂`,
```
|ν_t'(f)| ≤ K * (√(ν_t((R_{1,2} - q)²)) + √(ν_t((R_{1,1} - ρ)²)) + (N + 1)⁻¹)
```
where `K` depends only on `κ₀, h₀, D, Q, R, R_diff` (uniformly in `N, M, t`).

The proof follows Talagrand's Eq. (3.108)--(3.110):
1. Each of the four types of terms in Proposition 3.2.1 is compared with its `v = 0` decoupled
   counterpart via the auxiliary cavity path `ν_{t,v}`:
   - `ν_{t,1}(B_1 f) - ν_{t,0}(B_0 f)` is bounded by `sup_{v ∈ (0,1)} |d/dv ν_{t,v}(B_v f)|`
     via `norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo`.
   - Lemma 3.2.8 bounds the `v`-derivative by a sum of `ν_{t,v}(|g| |R^t_{a,b} - m_{ab}|)`.
   - Writing `R^t_{a,b} = R_{a,b} - (1 - t) ε_a ε_b / (N + 1)`, Cauchy-Schwarz with Eq. (3.100)
     controls both the `|R_{a,b} - m_{ab}|` part (via `√(ν_{t,v}((R_{a,b} - m_{ab})²))`) and the
     `(N + 1)⁻¹ |ε_a ε_b|` remainder.
   - Lemma 3.2.9 (Eq. (3.106)) and Eq. (3.104) transfer `ν_{t,v}((R_{a,b} - m_{ab})²)` back to
     `ν_t((R_{a,b} - m_{ab})²) + K exp(-(N + 1))`.
2. Combining the four comparisons in Proposition 3.2.1 cancels the `v = 0` leading terms by
   symmetry of the `M + 1` constraints and Lemma 3.2.7 (Eqs. (3.92)--(3.94)), leaving only the
   error `K (√(ν_t((R_{1,2} - q)²)) + √(ν_t((R_{1,1} - ρ)²)) + (N + 1)⁻¹)`.

## Main declarations

* `SpinGlasses.exists_integral_shcherbinaTirozziAuxCavity_overlap_sq_le`: the auxiliary `L²`
  overlap deviation is controlled by the one at `t`.
* `SpinGlasses.exists_integral_shcherbinaTirozziAuxCavity_truncated_overlap_sq_le`: the same for the
  overlap whose last term carries the factor `t`.
* `SpinGlasses.exists_abs_shcherbinaTirozziAuxCavity_one_sub_zero_le`: general `ν_{t,1}(B_1 g) -
  ν_{t,0}(B_0 g)` comparison bound (Eqs. (3.108)--(3.110)) for any observable `g` of polynomial
  growth with bounded `L²` norm along `ν_{t,v}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal Topology RealInnerProductSpace Real SpinGlasses.DisorderNotation

namespace SpinGlasses

section Helpers

/-- Pointwise bound on `|R^t_{a,b} - R_{a,b}|`: since `t ∈ [0, 1]`, the truncated overlap differs
from the full overlap by at most `(N + 1)⁻¹ * |ε_a * ε_b|`. -/
private lemma abs_truncated_overlap_sub_full_le {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x y : ℝ^(N + 1)) :
    |((N : ℝ) + 1)⁻¹ * ((∑ i : Fin N, x i.castSucc * y i.castSucc) +
        t * (x (Fin.last N) * y (Fin.last N))) -
      ((N : ℝ) + 1)⁻¹ * ⟪x, y⟫| ≤
      ((N : ℝ) + 1)⁻¹ * |x (Fin.last N) * y (Fin.last N)| := by
  have hinner : ⟪x, y⟫ = (∑ i : Fin N, x i.castSucc * y i.castSucc) +
      x (Fin.last N) * y (Fin.last N) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_castSucc (n := N)]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · ring
  rw [hinner, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : (∑ i : Fin N, x i.castSucc * y i.castSucc) + t * (x (Fin.last N) * y (Fin.last N)) -
      ((∑ i : Fin N, x i.castSucc * y i.castSucc) + x (Fin.last N) * y (Fin.last N)) =
      -(1 - t) * (x (Fin.last N) * y (Fin.last N)) := by ring
  rw [hsub, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.2 ht1)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

/-- Symmetry of the `M + 1` constraints in the cavity path: permuting the `M + 1` constraint rows
in the disorder leaves the quenched replica average of any spin observable invariant, and for a
single constraint index `k : Fin (M + 1)` turns the `k`-th constraint field into the last
constraint field `Fin.last M`. -/
theorem integral_shcherbinaTirozziCavity_constraint_swap {R_rep : Type*} [Fintype R_rep]
    {N M : ℕ} (κ h : ℝ) (r : ℝ≥0) (rBar t : ℝ) (u : ℝ → ℝ) (k : Fin (M + 1))
    (Φ : (Fin (N + 1) → ℝ) → (R_rep → ℝ^(N + 1)) → ℝ) :
    let P_full := (gaussianReal 0 r).prod
      ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
    ∫ d, ∫ σ : R_rep → ℝ^(N + 1), Φ (d.2.1 k) σ
        ∂(Measure.pi fun _ : R_rep => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 x) ∂P_full =
      ∫ d, ∫ σ : R_rep → ℝ^(N + 1), Φ (d.2.1 (Fin.last M)) σ
        ∂(Measure.pi fun _ : R_rep => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 x)
            ∂P_full := by
  intro P_full
  set perm : Equiv.Perm (Fin (M + 1)) := Equiv.swap k (Fin.last M)
  set γ_row : Measure (Fin (N + 1) → ℝ) := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
  set e_g : (Fin (M + 1) → Fin (N + 1) → ℝ) ≃ᵐ (Fin (M + 1) → Fin (N + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (M + 1) => Fin (N + 1) → ℝ) perm
  have he_g : MeasurePreserving e_g (Measure.pi fun _ : Fin (M + 1) => γ_row)
      (Measure.pi fun _ : Fin (M + 1) => γ_row) :=
    measurePreserving_piCongrLeft (fun _ : Fin (M + 1) => γ_row) perm
  set e_d := (MeasurableEquiv.refl ℝ).prodCongr
    (e_g.prodCongr (MeasurableEquiv.refl (Fin (N + 1) → ℝ)))
  have he_d : MeasurePreserving e_d P_full P_full :=
    (MeasurePreserving.id _).prod (he_g.prod (MeasurePreserving.id _))
  rw [← he_d.integral_comp e_d.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  have heg_apply : ∀ j : Fin (M + 1), e_g d.2.1 j = d.2.1 (perm.symm j) := fun j => by
    have := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin (M + 1) => Fin (N + 1) → ℝ) perm d.2.1 (perm.symm j)
    simpa [e_g] using this
  have hk_eq : e_g d.2.1 k = d.2.1 (Fin.last M) := by
    rw [heg_apply]
    simp [perm]
  have hH : ∀ x : ℝ^(N + 1),
      shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) (e_g d.2.1) d.2.2 x =
        shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 x :=
          fun x => by
    simp only [shcherbinaTirozziCavityHamiltonian]
    congr 4
    refine Fintype.sum_equiv perm.symm _ _ fun j => ?_
    rw [heg_apply]
  change (∫ σ : R_rep → ℝ^(N + 1), Φ (e_g d.2.1 k) σ
      ∂(Measure.pi fun _ : R_rep => (volume : Measure (ℝ^(N + 1))).tilted fun x =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) (e_g d.2.1) d.2.2 x)) = _
  simp_rw [hk_eq, hH]

/-- Under `ν_{t,v}`, the `L²` norm of `R_{a,b} - m_{ab}` is bounded by `K` times
`√(ν_t((R_{1,1} - ρ)²)) + (N+1)⁻¹` (if `a = b`) or `√(ν_t((R_{1,2} - q)²)) + (N+1)⁻¹`
(if `a ≠ b`), via Lemma 3.2.9 (Eq. (3.106)) and Eq. (3.104). -/
theorem exists_integral_shcherbinaTirozziAuxCavity_overlap_sq_le
    (κ₀ h₀ D Q R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      {R_big : Type} [Fintype R_big] [DecidableEq R_big] (a b : R_big),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      Integrable (fun w => ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q) ^ 2
          ∂(Measure.pi fun _ : R_big => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
          auxLaw[N, M, r] ∧
        ∫ w, ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q) ^ 2
          ∂(Measure.pi fun _ : R_big => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r] ≤
          K * ((if a = b then
              ∫ d, ∫ x, (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2
                ∂(cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d]) ∂cavLaw[N, M + 1, r]
            else
              ∫ d, ∫ p, (((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫ - q) ^ 2
                ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d])
                ∂cavLaw[N, M + 1, r]) + ((N : ℝ) + 1)⁻¹ ^ 2) := by
  obtain ⟨K, hK, hpow⟩ := exists_integral_shcherbinaTirozziAuxCavity_overlap_pow_le
    (R_rep := Fin 2) κ₀ h₀ D Q R R_diff Q hκ₀ (k := 1) (Or.inl rfl)
  refine ⟨K, hK, fun N M κ h t v q ρ rBar r u {R_big} _ _ a b hκ hh ht0 ht1 hv0 hv1 hq0 hqρ hρQ
    hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hum : Measurable u := hu1.continuous.measurable
  have (w : AuxDis[N, M]) :
      IsProbabilityMeasure (shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) :=
    (shcherbinaTirozziAuxCavity_state_properties (R_rep := Unit) (K₁ := κ⁻¹ + 1) hκ0 hrr ht0 ht1 hum
      hu0 (inv_lt_of_inv_lt₀ hκ0 (by linarith only))).1 w
  have (d : CavDis[N, M + 1]) : IsProbabilityMeasure cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d] :=
    isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ0 hrr ht1 (fun _ => hum) (fun _ => hu0) _ _
  -- The replicas `a, b` have the same joint law as the replicas `0, j` among two.
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, 0 = j ↔ a = b := by
    by_cases hab : a = b
    exacts [⟨0, by simp [hab]⟩, ⟨1, by simp [hab]⟩]
  set c : ℝ := if a = b then ρ else q with hc
  have hcQ : |c| ≤ Q := by
    rw [hc]
    split_ifs
    exacts [(abs_of_nonneg (hq0.trans hqρ)).trans_le hρQ, (abs_of_nonneg hq0).trans_le
      (hqρ.trans hρQ)]
  obtain ⟨hi, hle⟩ := hpow N M κ h t v q ρ rBar r u 0 j c hκ hh ht0 ht1 ⟨hv0, hv1⟩ hq0 hqρ hρQ hrr
    hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD hcQ
  have haux (w : AuxDis[N, M]) : ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ 0).1, (σ j).1⟫ - c) ^ (2 * 1)
        ∂(Measure.pi fun _ : Fin 2 => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) =
      ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - c) ^ 2
        ∂(Measure.pi fun _ : R_big => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) := by
    rw [integral_pi_comp_eval_pair_eq_ite _ a b
        (fun x y : ℝ^(N + 1) × ℝ => (((N : ℝ) + 1)⁻¹ * ⟪x.1, y.1⟫ - c) ^ 2)
        (by fun_prop) (by fun_prop),
      integral_pi_comp_eval_pair_eq_ite _ 0 j
        (fun x y : ℝ^(N + 1) × ℝ => (((N : ℝ) + 1)⁻¹ * ⟪x.1, y.1⟫ - c) ^ (2 * 1))
        (by fun_prop) (by fun_prop)]
    simp only [hj, mul_one]
  have hcav (d : CavDis[N, M + 1]) : ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪σ 0, σ j⟫ - c) ^ (2 * 1)
        ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d]) =
      if a = b then ∫ x, (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2
          ∂(cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d])
        else ∫ p, (((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫ - q) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d]) := by
    rw [integral_pi_comp_eval_pair_eq_ite _ 0 j
        (fun x y : ℝ^(N + 1) => (((N : ℝ) + 1)⁻¹ * ⟪x, y⟫ - c) ^ (2 * 1))
        (by fun_prop) (by fun_prop)]
    simp only [hj, mul_one, real_inner_self_eq_norm_sq, hc]
    split_ifs <;> rfl
  simp only [haux] at hi hle
  refine ⟨hi, hle.trans_eq ?_⟩
  simp only [hcav, mul_one]
  split_ifs <;> rfl

/-- The constants of `exists_integral_shcherbinaTirozziAuxCavity_truncated_overlap_sq_le`. -/
private lemma two_mul_add_le_sqrt_add_sq {p : Prop} [Decidable p] {x y z a b K₁ K₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hz : 0 ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a ≤ K₁ * ((if p then y else x) + z ^ 2)) (hb : b ≤ K₂) :
    2 * a + 2 * z ^ 2 * b ≤
      (Real.sqrt (2 * (K₁ + K₂)) * (Real.sqrt x + Real.sqrt y + z)) ^ 2 := by
  have h₀ : 0 ≤ if p then y else x := by split <;> assumption
  have h₁ : (if p then y else x) + z ^ 2 ≤ (Real.sqrt x + Real.sqrt y + z) ^ 2 := by
    have := mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)
    have := mul_nonneg (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)) hz
    split <;> linarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have := mul_nonneg hK₂ h₀
  have := mul_le_mul_of_nonneg_left hb (sq_nonneg z)
  linarith

/-- Along `ν_{t,v}`, the overlap whose last term carries the factor `t` is close in `L²` to `ρ` (for
`a = b`) or `q` (for `a ≠ b`). It differs from the overlap by at most `(N + 1)⁻¹ |ε_a ε_b|`, so the
bound follows from `exists_integral_shcherbinaTirozziAuxCavity_overlap_sq_le` and Eq. (3.100). -/
theorem exists_integral_shcherbinaTirozziAuxCavity_truncated_overlap_sq_le
    (κ₀ h₀ D Q R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t v q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      {J : Type} [Fintype J] [DecidableEq J] (a b : J),
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → v ∈ Icc (0 : ℝ) 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      (∀ w : AuxDis[N, M], MemLp
        (fun σ => |cavOverlap[N, t, (σ a).1, (σ b).1] - if a = b then ρ else q|) 2
        (Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)) ∧
        Integrable (fun w => ∫ σ, |cavOverlap[N, t, (σ a).1, (σ b).1] - if a = b then ρ else q| ^ 2
          ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w))
          auxLaw[N, M, r] ∧
        ∫ w, ∫ σ, |cavOverlap[N, t, (σ a).1, (σ b).1] - if a = b then ρ else q| ^ 2
          ∂(Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
          ∂auxLaw[N, M, r] ≤
          (K * cavError[N, M + 1, κ, h, r, rBar, t, u, q, ρ]) ^ 2 := by
  obtain ⟨K₁, hK₁, hR⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_overlap_sq_le κ₀ h₀ D Q R R_diff hκ₀
  obtain ⟨K₂, hK₂, hY⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_prod_last_sq_le (Fin 2) κ₀ h₀ D R hκ₀
  obtain ⟨K₃, -, hT⟩ :=
    exists_shcherbinaTirozziAuxCavity_contracted_overlap_tails_and_moments κ₀ h₀ D Q R R_diff hκ₀
  refine ⟨Real.sqrt (2 * (K₁ + K₂)), by positivity, fun N M κ h t v q ρ rBar r u J _ _ a b hκ hh ht0
    ht1 hv hq0 hqρ hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  obtain ⟨hRi, hRle⟩ := hR N M κ h t v q ρ rBar r u a b hκ hh ht0 ht1 hv.1 hv.2 hq0 hqρ hρQ hrr hrR
    hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD
  obtain ⟨hYm, hYi, hYle⟩ := hY N M κ h t v q ρ rBar r u D ![a, b] hκ hh ⟨ht0, ht1⟩ hv hrr hrR hM
    huc hu0 hu1 hu2 hD hD₂
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hYm hYi hYle
  obtain ⟨T, hTm, hTn, hTi⟩ := exists_contraction_inner_eq_truncated N ht0 ht1
  have hXm := (hT N M κ h t v q ρ rBar r u D a b hTm hTn hκ hh ht0 ht1 hv.1 hv.2 hq0 hqρ hρQ hrr
    hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD).1
  simp only [hTi] at hXm
  obtain ⟨hprob, hsi, hν⟩ := shcherbinaTirozziAuxCavity_state_properties (R_rep := J) (N := N)
    (M := M) (h := h) hκ0 hrr ht0 ht1 hu1.continuous.measurable hu0
    (show (κ⁻¹ + 1)⁻¹ < κ from inv_lt_of_inv_lt₀ hκ0 (by linarith)) (r := r) (v := v) (q := q)
    (ρ := ρ)
  have (w : AuxDis[N, M]) : IsProbabilityMeasure
      (shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) := hprob w
  obtain ⟨hXi, hXle⟩ := integral_integral_norm_sq_le_of_norm_le_add (P := auxLaw[N, M, r])
    (μ := fun w => Measure.pi fun _ : J => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
      (X := fun _ σ => |cavOverlap[N, t, (σ a).1, (σ b).1] - if a = b then ρ else q|)
    (hν _ (Measurable.pow_const (Measurable.norm (by fun_prop)) 2)).aestronglyMeasurable
    (fun w σ => (abs_abs _).trans_le ((abs_sub_le _ (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫) _).trans
      ((add_comm _ _).trans_le (add_le_add_right
        (abs_truncated_overlap_sub_full_le ht0 ht1 (σ a).1 (σ b).1) _))))
    (fun w => by simpa only [sq_abs] using (memLp_overlap_of_exp_sq_norm (by positivity) (hsi w) a b
      2 (m_val := if a = b then ρ else q)).integrable_sq)
    (fun w => (hYm w).integrable_sq) hRi hYi
  simp only [Real.norm_eq_abs, sq_abs] at hXi hXle
  refine ⟨fun w => hXm w 2, by simpa only [sq_abs] using hXi,
    (by simpa only [sq_abs] using hXle : _ ≤ _).trans ?_⟩
  exact two_mul_add_le_sqrt_add_sq hK₁.le hK₂.le (by positivity)
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _) hRle hYle

/-- **Core comparison step of Proposition 3.2.10 (Eqs. (3.108)--(3.110)):** for any finite replica
index type `R_rep`, bounded `C²` factors `ψ : R_rep → ℝ → ℝ`, and measurable spin observable `g`
of polynomial growth whose `L²` norm along `ν_{t,v}` is uniformly bounded by `A ≥ 0`, the endpoint
difference `|ν_{t,1}(g ∏ ψ_l(S_1^l)) - ν_{t,0}(g ∏ ψ_l(S_0^l))|` is bounded by
`K * A * (1 + |M₀| + |M₁| + |M₂| + |D| + |D|)^{|R_rep| + 2} *
  (√(ν_t((R_{1,2} - q)²)) + √(ν_t((R_{1,1} - ρ)²)) + (N + 1)⁻¹)`,
where `K > 0` depends only on `|R_rep|`, `κ₀, h₀, D, Q, R, R_diff`. -/
theorem exists_abs_shcherbinaTirozziAuxCavity_one_sub_zero_le
    {R_rep : Type} [Fintype R_rep]
    (κ₀ h₀ D Q R R_diff : ℝ) (hκ₀ : 0 < κ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N M : ℕ) (κ h t q ρ rBar : ℝ) (r : ℝ≥0) (u : ℝ → ℝ)
      (ψ : R_rep → ℝ → ℝ) {M₀ M₁ M₂ : ℝ} {g : (R_rep → ℝ^(N + 1)) → ℝ} {C : ℝ} {m : ℕ} {A : ℝ},
      κ₀ ≤ κ → |h| ≤ h₀ → 0 ≤ t → t ≤ 1 → 0 ≤ q → q ≤ ρ → ρ ≤ Q →
      rBar ≤ r → (r : ℝ) ≤ R → (r : ℝ) - rBar ≤ R_diff → M ≤ 10 * (N + 1) →
      ConcaveOn ℝ Set.univ u → (∀ x, u x ≤ 0) → Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, |deriv u x| ≤ D) →
      (∀ x, |deriv (deriv u) x| ≤ D) → -D ≤ u 0 →
      (∀ l, Differentiable ℝ (ψ l)) → (∀ l, Differentiable ℝ (deriv (ψ l))) →
      (∀ l x, |ψ l x| ≤ M₀) → (∀ l x, |deriv (ψ l) x| ≤ M₁) →
      (∀ l x, |deriv (deriv (ψ l)) x| ≤ M₂) →
      Measurable g → (∀ σ, |g σ| ≤ C * ∏ l, (1 + ‖σ l‖) ^ m) → 0 ≤ A →
      (∀ s ∈ Ioo (0 : ℝ) 1,
        Integrable (fun w => ∫ σ : R_rep → ℝ^(N + 1) × ℝ, g (fun l => (σ l).1) ^ 2
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w))
          auxLaw[N, M, r] ∧
        ∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ, g (fun l => (σ l).1) ^ 2
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)
          ∂auxLaw[N, M, r] ≤ A ^ 2) →
      |(∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ,
          g (fun l => (σ l).1) * ∏ l, ψ l (shcherbinaTirozziAuxField t 1 q ρ w (σ l))
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t 1 q ρ u w)
          ∂auxLaw[N, M, r]) -
        (∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ,
          g (fun l => (σ l).1) * ∏ l, ψ l (shcherbinaTirozziAuxField t 0 q ρ w (σ l))
          ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t 0 q ρ u w)
          ∂auxLaw[N, M, r])| ≤
        K * A * (1 + |M₀| + |M₁| + |M₂| + |D| + |D|) ^ (Fintype.card R_rep + 2) *
          cavError[N, M + 1, κ, h, r, rBar, t, u, q, ρ] := by
  classical
  obtain ⟨K, hK, hX⟩ :=
    exists_integral_shcherbinaTirozziAuxCavity_truncated_overlap_sq_le κ₀ h₀ D Q R R_diff hκ₀
  let n : ℝ := Fintype.card R_rep
  refine ⟨(n + 1) ^ 2 * (n + 2) ^ 2 * K, by positivity, fun N M κ h t q ρ rBar r u ψ M₀ M₁ M₂ g C m
    A hκ hh ht0 ht1 hq0 hqρ hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD hψd hψ₂d hM₀ hM₁
    hM₂ hg hgb hA hg2 => ?_⟩
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  set Err := cavError[N, M + 1, κ, h, r, rBar, t, u, q, ρ]
  have hErr : 0 ≤ Err := by positivity
  have hderiv (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : ∃ d, HasDerivAt (fun v =>
      ∫ w, ∫ σ : R_rep → ℝ^(N + 1) × ℝ, g (fun l => (σ l).1) *
        ∏ l, ψ l (shcherbinaTirozziAuxField t v q ρ w (σ l))
        ∂(Measure.pi fun _ : R_rep => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
        ∂auxLaw[N, M, r]) d s ∧
      |d| ≤ (n + 1) ^ 2 * (1 + |M₀| + |M₁| + |M₂| + |D| + |D|) ^ (Fintype.card R_rep + 2) *
        ((n + 2) ^ 2 * (A * (K * Err))) := by
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨hprob, hsi, hν⟩ := shcherbinaTirozziAuxCavity_state_properties
      (R_rep := Option (Option R_rep)) (N := N) (M := M) (h := h) hκ0 hrr ht0 ht1
      hu1.continuous.measurable hu0 (show (κ⁻¹ + 1)⁻¹ < κ from inv_lt_of_inv_lt₀ hκ0 (by linarith))
      (r := r) (v := s) (q := q) (ρ := ρ)
    have (w : AuxDis[N, M]) : IsProbabilityMeasure
      (shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w) := hprob w
    have hF (w) := memLp_two_and_integral_pi_abs_comp_injective
      (shcherbinaTirozziAuxGibbs κ h r rBar t s q ρ u w)
      ((Option.some_injective _).comp (Option.some_injective R_rep)) measurable_fst
      (by positivity : 0 < κ⁻¹ + 1) (hsi w) hg hgb
    refine exists_hasDerivAt_integral_shcherbinaTirozziAuxCavity_abs_le (N := N) (M := M) (h := h)
      hκ0 r hrr ht0 ht1 hq0 hqρ hu1 hu2 hu0 hD hD₂ hψd hψ₂d hM₀ hM₁ hM₂ hg hgb hs
      (c := A * (K * Err)) fun a b => ?_
    -- Cauchy--Schwarz for one pair of replicas
    obtain ⟨hX2, hXi, hXle⟩ := hX N M κ h t s q ρ rBar r u a b hκ hh ht0 ht1 hs' hq0 hqρ hρQ hrr
      hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD
    refine (le_abs_self _).trans (abs_integral_integral_mul_le_of_integral_sq_le
      (U := fun _ (σ : Option (Option R_rep) → ℝ^(N + 1) × ℝ) =>
        |g fun l => (σ (some (some l))).1|) (fun w => (hF w).1) hX2
      (hν _ ((measurable_and_abs_mul_truncated_overlap_le ht0 ht1 hg hgb a b
        (if a = b then ρ else q)).1.comp (measurable_pi_iff.2 fun l =>
          measurable_fst.comp (measurable_pi_apply l)))).aestronglyMeasurable
      ((hg2 s hs).1.congr (ae_of_all _ fun w => (hF w).2.2.symm)) hXi hA (by positivity)
      ((integral_congr_ae (ae_of_all _ fun w => (hF w).2.2)).trans_le (hg2 s hs).2) hXle).2
  have hcont := continuousOn_integral_shcherbinaTirozziAuxCavity (N := N) (M := M) (h := h) hκ0 r
    hrr ht0 ht1 q ρ hu1 hu0 hD (fun l => (hψd l).continuous) hM₀ hg hgb
  have h := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hcont hderiv
    (x := 0) (y := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  rw [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at h
  have hcomm (a b c d e x : ℝ) : a * b * (c * (d * (e * x))) = a * c * e * d * b * x := by ring
  exact h.trans_eq (hcomm _ _ _ _ _ _)

end Helpers

end SpinGlasses
