/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExpSqBound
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

/-- A centered overlap is in every `Lⁿ` under a finite family of replicas if the spin norm has
a quadratic exponential moment. -/
lemma memLp_overlap_of_exp_sq_norm {R_big : Type*} [Fintype R_big] {N : ℕ}
    {G : Measure (ℝ^(N + 1) × ℝ)} [IsProbabilityMeasure G] {K₁ m_val : ℝ} (hK₁ : 0 < K₁)
    (hexp : Integrable (fun p : ℝ^(N + 1) × ℝ => Real.exp (‖p.1‖ ^ 2 / K₁)) G) (a b : R_big)
    (n : ℕ) :
    MemLp (fun σ : R_big → ℝ^(N + 1) × ℝ =>
        |((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - m_val|) n
      (Measure.pi fun _ : R_big => G) := by
  have hX : AEStronglyMeasurable (fun p : ℝ^(N + 1) × ℝ => p.1) G :=
    measurable_fst.aestronglyMeasurable
  exact (memLp_bilin_sub_pi_of_integrable_exp_sq_norm G (((N : ℝ) + 1)⁻¹ • innerSL ℝ)
    hX hK₁ hexp hX hX (fun _ => le_rfl) (fun _ => le_rfl) m_val a b n).abs

/-- Elementary polynomial growth bound for `((N + 1)⁻¹ ‖σ 0‖² - ρ)²` on `Fin 1 → ℝ^(N+1)`. -/
private lemma selfOverlap_sub_sq_poly_bound {N : ℕ} {ρ Q : ℝ} (hρ0 : 0 ≤ ρ) (hρQ : ρ ≤ Q)
    (σ : Fin 1 → ℝ^(N + 1)) :
    |(((N : ℝ) + 1)⁻¹ * ‖σ 0‖ ^ 2 - ρ) ^ 2| ≤
      (1 + Q) ^ 2 * ∏ l : Fin 1, (1 + ‖σ l‖) ^ 4 := by
  rw [abs_of_nonneg (sq_nonneg _), Fin.prod_univ_one]
  have hinv : ((N : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg N))
  have h1 : |((N : ℝ) + 1)⁻¹ * ‖σ 0‖ ^ 2 - ρ| ≤ (1 + Q) * (1 + ‖σ 0‖) ^ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg hρ0]
    have h2 : ((N : ℝ) + 1)⁻¹ * ‖σ 0‖ ^ 2 ≤ (1 + ‖σ 0‖) ^ 2 :=
      (mul_le_of_le_one_left (sq_nonneg _) hinv).trans (by nlinarith [norm_nonneg (σ 0)])
    have h3 : (1 : ℝ) ≤ (1 + ‖σ 0‖) ^ 2 := by nlinarith [norm_nonneg (σ 0)]
    nlinarith [hρQ]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, ← pow_mul] at hsq
  exact hsq

/-- Elementary polynomial growth bound for `((N + 1)⁻¹ ⟪σ 0, σ 1⟫ - q)²` on `Fin 2 → ℝ^(N+1)`. -/
private lemma overlap_sub_sq_poly_bound {N : ℕ} {q Q : ℝ} (hq0 : 0 ≤ q) (hqQ : q ≤ Q)
    (σ : Fin 2 → ℝ^(N + 1)) :
    |(((N : ℝ) + 1)⁻¹ * ⟪σ 0, σ 1⟫ - q) ^ 2| ≤
      (1 + Q) ^ 2 * ∏ l : Fin 2, (1 + ‖σ l‖) ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), Fin.prod_univ_two]
  have hinv : ((N : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg N))
  have h1 : |((N : ℝ) + 1)⁻¹ * ⟪σ 0, σ 1⟫ - q| ≤
      (1 + Q) * ((1 + ‖σ 0‖) * (1 + ‖σ 1‖)) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hq0]
    have h2 : ((N : ℝ) + 1)⁻¹ * |⟪σ 0, σ 1⟫| ≤ (1 + ‖σ 0‖) * (1 + ‖σ 1‖) :=
      (mul_le_of_le_one_left (abs_nonneg _) hinv).trans
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul (by linarith) (by linarith)
          (norm_nonneg _) (by positivity)))
    have h3 : (1 : ℝ) ≤ (1 + ‖σ 0‖) * (1 + ‖σ 1‖) :=
      one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg (σ 0)])
        (by linarith [norm_nonneg (σ 1)])
    nlinarith [hqQ]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, mul_pow] at hsq
  exact hsq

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
      let P_full := ((gaussianReal 0 r).prod
        ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)))
      let E_old : AuxDis[N, M] → ℝ^(N + 1) → ℝ := fun w σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
          (fun j => w.1.2.1 j.castSucc) w.1.2.2 σ
      let S_v : AuxDis[N, M] → ℝ^(N + 1) × ℝ → ℝ := fun w p =>
        Real.sqrt v * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
          Real.sqrt (1 - v) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)
      let G_aux : AuxDis[N, M] → Measure (ℝ^(N + 1) × ℝ) := fun w =>
        ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
          fun p => E_old w p.1 + u (S_v w p)
      let G_full (d : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))) :
          Measure (ℝ^(N + 1)) :=
        (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u) d.2.1 d.2.2 σ
      Integrable (fun w => ∫ σ : R_big → ℝ^(N + 1) × ℝ,
          (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q) ^ 2
          ∂(Measure.pi fun _ : R_big => G_aux w)) auxLaw[N, M, r] ∧
        ∫ w, ∫ σ : R_big → ℝ^(N + 1) × ℝ,
          (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q) ^ 2
          ∂(Measure.pi fun _ : R_big => G_aux w) ∂auxLaw[N, M, r] ≤
          K * ((if a = b then
              ∫ d, ∫ x : ℝ^(N + 1), (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂(G_full d) ∂P_full
            else
              ∫ d, ∫ p : Fin 2 → ℝ^(N + 1),
                (((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫ - q) ^ 2
                ∂(Measure.pi fun _ : Fin 2 => G_full d) ∂P_full) +
            ((N : ℝ) + 1)⁻¹ ^ 2) := by
  obtain ⟨K_mom, hK_mom_pos, h3104⟩ :=
    exists_shcherbinaTirozziAuxCavity_overlap_tails_and_moments κ₀ h₀ D Q R R_diff hκ₀
  obtain ⟨K_gr1, hK_gr1_pos, hgr1⟩ :=
    exists_shcherbinaTirozziAuxCavity_le_add_exp (R_rep := Fin 1) κ₀ h₀ D Q R R_diff hκ₀
  obtain ⟨K_gr2, hK_gr2_pos, hgr2⟩ :=
    exists_shcherbinaTirozziAuxCavity_le_add_exp (R_rep := Fin 2) κ₀ h₀ D Q R R_diff hκ₀
  obtain ⟨K₁, -, hK₁_pos, -, hK₁_ge₀, -⟩ :=
    exists_integral_exp_sq_norm_shcherbinaTirozziAuxCavity_le_exp κ₀ h₀ D Q R R_diff hκ₀
  set K : ℝ := max K_gr1 K_gr2 * max 1 (2 * Real.sqrt K_mom)
  have hK_pos : 0 < K := mul_pos (lt_of_lt_of_le hK_gr1_pos (le_max_left _ _))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨K, hK_pos, fun N M κ h t v q ρ rBar r u {R_big} _ _ a b hκ hh ht0 ht1 hv0 hv1 hq0 hqρ
    hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD => ?_⟩
  intro P_full E_old S_v G_aux G_full
  have hκ0 : 0 < κ := hκ₀.trans_le hκ
  have hum : Measurable u := hu1.continuous.measurable
  have ha_inv : K₁⁻¹ < κ :=
    inv_lt_of_div_le_of_one_lt hκ₀ hκ (by norm_num) hK₁_ge₀
  have hstate := shcherbinaTirozziAuxCavity_state_properties (R_rep := R_big) (N := N) (M := M)
    (h := h) hκ0 hrr ht0 ht1 hum hu0 ha_inv (r := r) (v := v) (q := q) (ρ := ρ)
  have : ∀ w, IsProbabilityMeasure (G_aux w) := fun w => hstate.1 w
  -- Integrability of `Dev²` from `Dev⁴` (via `x² ≤ 1 + x⁴`)
  obtain ⟨-, -, h4i, h4le, -, -⟩ := h3104 (R_rep := R_big) N M κ h t v q ρ rBar r u D a b
    hκ hh ht0 ht1 hv0 hv1 hq0 hqρ hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD
  have h2m : Measurable fun σ : R_big → ℝ^(N + 1) × ℝ =>
      (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q) ^ 2 := by
    have ha : Measurable fun σ : R_big → ℝ^(N + 1) × ℝ => (σ a).1 :=
      measurable_fst.comp (measurable_pi_apply a)
    have hb : Measurable fun σ : R_big → ℝ^(N + 1) × ℝ => (σ b).1 :=
      measurable_fst.comp (measurable_pi_apply b)
    exact (((ha.inner hb).const_mul _).sub measurable_const).pow_const 2
  have h2i : Integrable (fun w => ∫ σ : R_big → ℝ^(N + 1) × ℝ,
      (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q) ^ 2
      ∂(Measure.pi fun _ : R_big => G_aux w)) auxLaw[N, M, r] := by
    refine ((integrable_const (1 : ℝ)).add h4i).mono' (hstate.2.2 _ h2m).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _), Pi.add_apply]
    have h4w := ((memLp_overlap_of_exp_sq_norm (G := G_aux w) hK₁_pos (hstate.2.1 w) a b 4
      (m_val := if a = b then ρ else q)).integrable_norm_pow (by norm_num)).congr
      (ae_of_all _ fun σ => by simp only [Real.norm_eq_abs, abs_abs]; rfl)
    have h2w : Integrable (fun σ : R_big → ℝ^(N + 1) × ℝ =>
        (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q) ^ 2)
        (Measure.pi fun _ : R_big => G_aux w) := by
      have h := (memLp_overlap_of_exp_sq_norm (G := G_aux w) hK₁_pos (hstate.2.1 w) a b 2
        (m_val := if a = b then ρ else q)).integrable_sq
      simpa only [sq_abs] using h
    calc ∫ σ, (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q) ^ 2
            ∂(Measure.pi fun _ : R_big => G_aux w)
        ≤ ∫ σ, (1 + |((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q| ^ 4)
            ∂(Measure.pi fun _ : R_big => G_aux w) := by
          refine integral_mono h2w ((integrable_const 1).add h4w) fun σ => ?_
          set x : ℝ := |((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q|
          rw [← sq_abs]
          nlinarith [sq_nonneg (x ^ 2 - 1)]
      _ = 1 + ∫ σ, |((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - if a = b then ρ else q| ^ 4
            ∂(Measure.pi fun _ : R_big => G_aux w) := by
          rw [integral_add (integrable_const 1) h4w, integral_const, probReal_univ, one_smul]
  refine ⟨h2i, ?_⟩
  -- Marginalize from `R_big` to `Fin 1` (`a = b`) or `Fin 2` (`a ≠ b`), then apply Lemma 3.2.9
  have hexp_le : Real.exp (-((N : ℝ) + 1)) ≤ 2 * ((N : ℝ) + 1)⁻¹ ^ 2 := by
    simpa [Nat.factorial_two, div_eq_mul_inv] using
      TauCeti.exp_neg_le_factorial_div_pow (y := (N : ℝ) + 1) (by positivity) 2
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    set f₁ : (Fin 1 → ℝ^(N + 1)) → ℝ := fun σ => (((N : ℝ) + 1)⁻¹ * ‖σ 0‖ ^ 2 - ρ) ^ 2
    have hf₁m : Measurable f₁ := by
      have h0 : Measurable fun σ : Fin 1 → ℝ^(N + 1) => σ 0 := measurable_pi_apply 0
      exact (((h0.norm.pow_const 2).const_mul _).sub measurable_const).pow_const 2
    have hf₁0 : ∀ σ, 0 ≤ f₁ σ := fun _ => sq_nonneg _
    have hf₁b : ∀ σ, |f₁ σ| ≤ (1 + Q) ^ 2 * ∏ l : Fin 1, (1 + ‖σ l‖) ^ 4 :=
      selfOverlap_sub_sq_poly_bound (hq0.trans hqρ) hρQ
    -- Apply Lemma 3.2.9 to `f₁` with `A = √K_mom` (before `clear_value G_aux`)
    have hF2_all : ∀ s ∈ Icc (0 : ℝ) 1,
        ∫ w, ∫ σ : Fin 1 → ℝ^(N + 1) × ℝ, f₁ (fun l => (σ l).1) ^ 2
          ∂(Measure.pi fun _ : Fin 1 =>
            ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
              E_old w p.1 + u (Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
                Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)))
          ∂auxLaw[N, M, r] ≤ Real.sqrt K_mom ^ 2 := by
      intro s hs
      rw [Real.sq_sqrt hK_mom_pos.le]
      have h4 := (h3104 (R_rep := Fin 1) N M κ h t s q ρ rBar r u D 0 0 hκ hh ht0 ht1 hs.1 hs.2
        hq0 hqρ hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂ huD).2.2.2.1
      refine le_of_eq_of_le ?_ h4
      refine integral_congr_ae (ae_of_all _ fun w => integral_congr_ae (ae_of_all _ fun σ => ?_))
      dsimp only [f₁]
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, ← pow_mul,
        show 2 * 2 = 4 by rfl,
        show |((N : ℝ) + 1)⁻¹ * ‖(σ 0).1‖ ^ 2 - ρ| ^ 4 =
          (((N : ℝ) + 1)⁻¹ * ‖(σ 0).1‖ ^ 2 - ρ) ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    have hgr := hgr1 N M κ h t q ρ rBar r u hκ hh ht0 ht1 hq0 hqρ hρQ hrr hrR hrr_diff hM
      huc hu0 hu1 hu2 hD hD₂ huD hf₁m hf₁0 hf₁b (Real.sqrt_nonneg _) ⟨hv0, hv1⟩ hF2_all
    change ∫ w, ∫ σ : Fin 1 → ℝ^(N + 1) × ℝ, f₁ (fun l => (σ l).1)
        ∂(Measure.pi fun _ : Fin 1 => G_aux w) ∂auxLaw[N, M, r] ≤
      K_gr1 * ((∫ d, ∫ a : Fin 1 → ℝ^(N + 1), f₁ a ∂(Measure.pi fun _ : Fin 1 => G_full d)
        ∂P_full) + Real.exp (-((N : ℝ) + 1)) * Real.sqrt K_mom) at hgr
    have hprob_full : ∀ d, IsProbabilityMeasure (G_full d) := fun d =>
        isProbabilityMeasure_shcherbinaTirozziCavityGibbs hκ0 hrr ht1 (fun _ => hum) (fun _ => hu0)
          _ _
    clear_value G_aux G_full
    clear E_old S_v hstate h3104 hgr1 hgr2 hF2_all
    -- Rewrite LHS via `integral_pi_comp_injective`
    have hm1 : Measurable fun σ : Fin 1 → ℝ^(N + 1) × ℝ =>
        (((N : ℝ) + 1)⁻¹ * ‖(σ 0).1‖ ^ 2 - ρ) ^ 2 :=
      ((((measurable_fst.comp (measurable_pi_apply (0 : Fin 1))).norm.pow_const 2).const_mul
        _).sub measurable_const).pow_const 2
    have hinj : Function.Injective (fun _ : Fin 1 => a) := fun i j _ => Subsingleton.elim i j
    have hlhs : (∫ w, ∫ σ : R_big → ℝ^(N + 1) × ℝ,
          (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ a).1⟫ - ρ) ^ 2
          ∂(Measure.pi fun _ : R_big => G_aux w) ∂auxLaw[N, M, r]) =
        ∫ w, ∫ σ : Fin 1 → ℝ^(N + 1) × ℝ, f₁ (fun l => (σ l).1)
          ∂(Measure.pi fun _ : Fin 1 => G_aux w) ∂auxLaw[N, M, r] := by
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      have hcomp := integral_pi_comp_injective (G_aux w) hinj
        (fun σ : Fin 1 → ℝ^(N + 1) × ℝ => (((N : ℝ) + 1)⁻¹ * ‖(σ 0).1‖ ^ 2 - ρ) ^ 2)
        hm1.aestronglyMeasurable
      refine Eq.trans (integral_congr_ae (ae_of_all _ fun σ => ?_)) hcomp
      dsimp only
      rw [real_inner_self_eq_norm_sq]
    rw [hlhs]
    -- Simplify `Fin 1` integral at `t` back to single-replica integral
    have h1eq : (∫ d, ∫ a : Fin 1 → ℝ^(N + 1), f₁ a ∂(Measure.pi fun _ : Fin 1 => G_full d)
          ∂P_full) =
        ∫ d, ∫ x : ℝ^(N + 1), (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂(G_full d) ∂P_full := by
      refine integral_congr_ae (ae_of_all _ fun d => ?_)
      have := hprob_full d
      exact integral_pi_eval (G_full d) (0 : Fin 1)
        (fun x : ℝ^(N + 1) => (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2)
        ((((continuous_norm.measurable.pow_const 2).const_mul _).sub
          measurable_const).pow_const 2).aestronglyMeasurable
    rw [h1eq] at hgr
    refine hgr.trans ?_
    have h1 : Real.exp (-((N : ℝ) + 1)) * Real.sqrt K_mom ≤
        (2 * Real.sqrt K_mom) * ((N : ℝ) + 1)⁻¹ ^ 2 := by
      calc Real.exp (-((N : ℝ) + 1)) * Real.sqrt K_mom
          ≤ (2 * ((N : ℝ) + 1)⁻¹ ^ 2) * Real.sqrt K_mom :=
            mul_le_mul_of_nonneg_right hexp_le (Real.sqrt_nonneg _)
        _ = (2 * Real.sqrt K_mom) * ((N : ℝ) + 1)⁻¹ ^ 2 := by ring
    set I₁ := ∫ d, ∫ x : ℝ^(N + 1), (((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 - ρ) ^ 2 ∂(G_full d) ∂P_full
    have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    have h2 : I₁ + Real.exp (-((N : ℝ) + 1)) * Real.sqrt K_mom ≤
        max 1 (2 * Real.sqrt K_mom) * (I₁ + ((N : ℝ) + 1)⁻¹ ^ 2) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left hI₁ (le_max_left _ _))
        (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    calc K_gr1 * (I₁ + Real.exp (-((N : ℝ) + 1)) * Real.sqrt K_mom)
        ≤ max K_gr1 K_gr2 * (max 1 (2 * Real.sqrt K_mom) * (I₁ + ((N : ℝ) + 1)⁻¹ ^ 2)) :=
          mul_le_mul (le_max_left _ _) h2 (by positivity)
            (le_trans hK_gr1_pos.le (le_max_left _ _))
      _ = K * (I₁ + ((N : ℝ) + 1)⁻¹ ^ 2) := by dsimp only [K]; ring
  · simp only [hab, ↓reduceIte]
    set f₂ : (Fin 2 → ℝ^(N + 1)) → ℝ := fun σ => (((N : ℝ) + 1)⁻¹ * ⟪σ 0, σ 1⟫ - q) ^ 2
    have hf₂m : Measurable f₂ := by
      have h0 : Measurable fun σ : Fin 2 → ℝ^(N + 1) => σ 0 := measurable_pi_apply 0
      have h1 : Measurable fun σ : Fin 2 → ℝ^(N + 1) => σ 1 := measurable_pi_apply 1
      exact (((h0.inner h1).const_mul _).sub measurable_const).pow_const 2
    have hf₂0 : ∀ σ, 0 ≤ f₂ σ := fun _ => sq_nonneg _
    have hf₂b : ∀ σ, |f₂ σ| ≤ (1 + Q) ^ 2 * ∏ l : Fin 2, (1 + ‖σ l‖) ^ 2 :=
      overlap_sub_sq_poly_bound hq0 (hqρ.trans hρQ)
    have hF2_all : ∀ s ∈ Icc (0 : ℝ) 1,
        ∫ w, ∫ σ : Fin 2 → ℝ^(N + 1) × ℝ, f₂ (fun l => (σ l).1) ^ 2
          ∂(Measure.pi fun _ : Fin 2 =>
            ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
              E_old w p.1 + u (Real.sqrt s * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
                Real.sqrt (1 - s) * (Real.sqrt q * w.2 + Real.sqrt (ρ - q) * p.2)))
          ∂auxLaw[N, M, r] ≤ Real.sqrt K_mom ^ 2 := by
      intro s hs
      rw [Real.sq_sqrt hK_mom_pos.le]
      have h4 := (h3104 (R_rep := Fin 2) N M κ h t s q ρ rBar r u D (0 : Fin 2) (1 : Fin 2)
        hκ hh ht0 ht1 hs.1 hs.2 hq0 hqρ hρQ hrr hrR hrr_diff hM huc hu0 hu1 hu2 hD hD₂
        huD).2.2.2.1
      refine le_of_eq_of_le ?_ h4
      refine integral_congr_ae (ae_of_all _ fun w => integral_congr_ae (ae_of_all _ fun σ => ?_))
      have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
      dsimp only [f₂]
      rw [ite_eq_right h01, ← pow_mul, show 2 * 2 = 4 by rfl,
        show |((N : ℝ) + 1)⁻¹ * ⟪(σ 0).1, (σ 1).1⟫ - q| ^ 4 =
          (((N : ℝ) + 1)⁻¹ * ⟪(σ 0).1, (σ 1).1⟫ - q) ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    have hgr := hgr2 N M κ h t q ρ rBar r u hκ hh ht0 ht1 hq0 hqρ hρQ hrr hrR hrr_diff hM
      huc hu0 hu1 hu2 hD hD₂ huD hf₂m hf₂0 hf₂b (Real.sqrt_nonneg _) ⟨hv0, hv1⟩ hF2_all
    change ∫ w, ∫ σ : Fin 2 → ℝ^(N + 1) × ℝ, f₂ (fun l => (σ l).1)
        ∂(Measure.pi fun _ : Fin 2 => G_aux w) ∂auxLaw[N, M, r] ≤
      K_gr2 * ((∫ d, ∫ a : Fin 2 → ℝ^(N + 1), f₂ a ∂(Measure.pi fun _ : Fin 2 => G_full d)
        ∂P_full) + Real.exp (-((N : ℝ) + 1)) * Real.sqrt K_mom) at hgr
    clear_value G_aux G_full
    clear E_old S_v hstate h3104 hgr1 hgr2 hF2_all
    have hlhs : (∫ w, ∫ σ : R_big → ℝ^(N + 1) × ℝ,
          (((N : ℝ) + 1)⁻¹ * ⟪(σ a).1, (σ b).1⟫ - q) ^ 2
          ∂(Measure.pi fun _ : R_big => G_aux w) ∂auxLaw[N, M, r]) =
        ∫ w, ∫ σ : Fin 2 → ℝ^(N + 1) × ℝ, f₂ (fun l => (σ l).1)
          ∂(Measure.pi fun _ : Fin 2 => G_aux w) ∂auxLaw[N, M, r] := by
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      set ρ_inj : Fin 2 → R_big := fun i => if i = 0 then a else b
      have hinj : Function.Injective ρ_inj := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exfalso; exact hab (by simpa [ρ_inj] using hij)
        · exfalso; exact hab (by simpa [ρ_inj] using hij.symm)
        · rfl
      have hm2 : Measurable fun σ : Fin 2 → ℝ^(N + 1) × ℝ =>
          (((N : ℝ) + 1)⁻¹ * ⟪(σ 0).1, (σ 1).1⟫ - q) ^ 2 :=
        (((((measurable_fst.comp (measurable_pi_apply (0 : Fin 2))).inner
          (measurable_fst.comp (measurable_pi_apply (1 : Fin 2)))).const_mul _).sub
          measurable_const).pow_const 2)
      have hcomp := integral_pi_comp_injective (G_aux w) hinj
        (fun σ : Fin 2 → ℝ^(N + 1) × ℝ => (((N : ℝ) + 1)⁻¹ * ⟪(σ 0).1, (σ 1).1⟫ - q) ^ 2)
        hm2.aestronglyMeasurable
      refine Eq.trans ?_ hcomp
      exact integral_congr_ae (ae_of_all _ fun σ => by simp [ρ_inj])
    rw [hlhs]
    refine hgr.trans ?_
    have h1 : Real.exp (-((N : ℝ) + 1)) * Real.sqrt K_mom ≤
        (2 * Real.sqrt K_mom) * ((N : ℝ) + 1)⁻¹ ^ 2 := by
      calc Real.exp (-((N : ℝ) + 1)) * Real.sqrt K_mom
          ≤ (2 * ((N : ℝ) + 1)⁻¹ ^ 2) * Real.sqrt K_mom :=
            mul_le_mul_of_nonneg_right hexp_le (Real.sqrt_nonneg _)
        _ = (2 * Real.sqrt K_mom) * ((N : ℝ) + 1)⁻¹ ^ 2 := by ring
    set I₂ := ∫ d, ∫ p : Fin 2 → ℝ^(N + 1), (((N : ℝ) + 1)⁻¹ * ⟪p 0, p 1⟫ - q) ^ 2
      ∂(Measure.pi fun _ : Fin 2 => G_full d) ∂P_full
    have hI₂ : 0 ≤ I₂ := integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    have h2 : I₂ + Real.exp (-((N : ℝ) + 1)) * Real.sqrt K_mom ≤
        max 1 (2 * Real.sqrt K_mom) * (I₂ + ((N : ℝ) + 1)⁻¹ ^ 2) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left hI₂ (le_max_left _ _))
        (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    calc K_gr2 * (I₂ + Real.exp (-((N : ℝ) + 1)) * Real.sqrt K_mom)
        ≤ max K_gr1 K_gr2 * (max 1 (2 * Real.sqrt K_mom) * (I₂ + ((N : ℝ) + 1)⁻¹ ^ 2)) :=
          mul_le_mul (le_max_right _ _) h2 (by positivity)
            (le_trans hK_gr1_pos.le (le_max_left _ _))
      _ = K * (I₂ + ((N : ℝ) + 1)⁻¹ ^ 2) := by dsimp only [K]; ring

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
