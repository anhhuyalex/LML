/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingHamiltonian
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ReplicaSymmetricVariational
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.OverlapConcentration
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.TiltedRotationBound
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.TrigSquareParam
public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivBounds
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionSqrtPath
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaAverageContinuity
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance

/-!
# Discrete cavity increment and second-proof interpolation (Talagrand Section 2.4)

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.4, Eqs. (2.90)--(2.93)
and the summation step of the second proof of Theorem 2.4.2.

For `N + 1` spins and `M` constraints, write `μ_M(g₀)` for the `M`-constraint quenched Gibbs measure
on `Fin (N + 1) → ℤˣ` and `S_M(τ) = (√(N + 1))⁻¹ ∑ᵢ g_{M, i} τᵢ` for the fresh constraint field.

## Main declarations

* `SpinGlasses.perceptron_pressure_succ_sub_eq`: Eq. (2.90), exact discrete cavity increment
  `p_{N+1, M+1}(u) - p_{N+1, M}(u) = (N + 1)⁻¹ 𝔼 log ⟨exp u(S_M)⟩`.
* `SpinGlasses.hasDerivAt_second_proof_interpolation`: Eq. (2.91), exact derivative and Gaussian IBP
  identity for `φ(v) = 𝔼 log 𝔼_ξ ⟨exp u(√v S_M + √(1 - v) θ)⟩` on `v ∈ (0, 1)`.
* `SpinGlasses.exists_hasDerivAt_second_proof_deriv_abs_le`: unconditional second-derivative bound
  `|φ''(v)| ≤ K_sec(D) * ν((R_{1, 2} - q)²)` on `v ∈ (0, 1)` under (2.7) and `q ∈ [0, 1]`.
* `SpinGlasses.exists_abs_perceptron_pressure_succ_sub_add_le`: unconditional discrete increment
  Taylor bound combining (2.90)--(2.92) without the Chapter 9 centered-overlap input.
* `SpinGlasses.abs_perceptron_pressure_succ_sub_le_of_centered_overlap`: conditional Eq. (2.93)
  under the explicit Chapter 9 centered-overlap hypothesis `|ν(R_{1, 2} - q)| ≤ K_bias / (N + 1)`.
* `SpinGlasses.abs_perceptron_pressure_sub_rs_le_of_centered_overlap`: conditional summation step
  completing the second proof of Theorem 2.4.2 at rate `(α / (N + 1)) * (C + (D² / 2) * K_bias)`
  under the explicit Chapter 9 centered-overlap hypothesis.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

section SecondProofIncrement

/-- **Talagrand Section 2.4, Eq. (2.90) (discrete cavity increment of the perceptron pressure):**
`p_{N+1, M+1}(u) - p_{N+1, M}(u) = (N + 1)⁻¹ 𝔼 log ⟨exp u(S_M)⟩`, where `⟨·⟩` is the `M`-constraint
quenched Gibbs measure on `Fin (N + 1) → ℤˣ` and `S_M(τ) = (√(N + 1))⁻¹ ∑ᵢ g_{M, i} τᵢ` is the
fresh constraint field. -/
theorem perceptron_pressure_succ_sub_eq
    {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u) (hi : Integrable u (gaussianReal 0 1)) :
    let γ : Measure ℝ := gaussianReal 0 1
    let P_M := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ
    let P_M1 := Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => γ
    let γ_row := Measure.pi fun _ : Fin (N + 1) => γ
    let μ_M (g₀ : Fin M → Fin (N + 1) → ℝ) :=
      (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
        (fun τ => ∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g₀ k i * ((τ i : ℤ) : ℝ)))
    let p_M1 : ℝ := ((N : ℝ) + 1)⁻¹ * ∫ g : Fin (M + 1) → Fin (N + 1) → ℝ,
      Real.log (∑ τ : Fin (N + 1) → ℤˣ,
        Real.exp (∑ k : Fin (M + 1),
          u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ)))) ∂P_M1
    let p_M : ℝ := ((N : ℝ) + 1)⁻¹ * ∫ g₀ : Fin M → Fin (N + 1) → ℝ,
      Real.log (∑ τ : Fin (N + 1) → ℤˣ,
        Real.exp (∑ k : Fin M,
          u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g₀ k i * ((τ i : ℤ) : ℝ)))) ∂P_M
    p_M1 - p_M =
      ((N : ℝ) + 1)⁻¹ * ∫ p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ),
        Real.log (∫ τ : Fin (N + 1) → ℤˣ,
          Real.exp (u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, p.2 i * ((τ i : ℤ) : ℝ)))
          ∂(μ_M p.1)) ∂(P_M.prod γ_row) := by
  intro γ P_M P_M1 γ_row μ_M p_M1 p_M
  let H (g : Fin (N + 1) → ℝ) (τ : Fin (N + 1) → ℤˣ) : ℝ :=
    (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g i * ((τ i : ℤ) : ℝ)
  have hH_m (τ : Fin (N + 1) → ℤˣ) : Measurable fun g => H g τ := by dsimp only [H]; fun_prop
  have hH_i (τ : Fin (N + 1) → ℤˣ) : Integrable (fun g => u (H g τ)) γ_row := by
    have hm : Measure.map (fun g => H g τ) γ_row = gaussianReal 0 1 :=
      map_normalized_constraint_field_eq_gaussianReal (Nat.succ_pos N) τ
    have hm_i : Integrable u (Measure.map (fun g => H g τ) γ_row) := by rwa [hm]
    exact hm_i.comp_measurable (hH_m τ)
  let pEnergy (p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))
      (τ : Fin (N + 1) → ℤˣ) : ℝ := ∑ k : Fin M, u (H (p.1 k) τ)
  let Z_M (g₀ : Fin M → Fin (N + 1) → ℝ) : ℝ :=
    ∑ τ : Fin (N + 1) → ℤˣ, Real.exp (∑ k : Fin M, u (H (g₀ k) τ))
  let R_inc (p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) : ℝ :=
    ∫ τ : Fin (N + 1) → ℤˣ, Real.exp (u (H p.2 τ)) ∂(μ_M p.1)
  have hlog_add (p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :
      Real.log (∑ τ : Fin (N + 1) → ℤˣ, Real.exp (pEnergy p τ + u (H p.2 τ))) =
        Real.log (Z_M p.1) + Real.log (R_inc p) :=
    log_sum_exp_add_eq_log_sum_exp_add_log_integral_exp (pEnergy p) (fun τ => u (H p.2 τ))
  have hE_m (τ : Fin (N + 1) → ℤˣ) : Measurable fun p => pEnergy p τ :=
    Finset.measurable_sum _ fun k _ => ((hu.comp (hH_m τ)).comp
      ((measurable_pi_apply k).comp measurable_fst))
  have hE1_m (τ : Fin (N + 1) → ℤˣ) :
      Measurable fun p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) =>
        pEnergy p τ + u (H p.2 τ) :=
    (hE_m τ).add ((hu.comp (hH_m τ)).comp measurable_snd)
  have hFM1_m : Measurable fun p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) =>
      Real.log (∑ τ, Real.exp (pEnergy p τ + u (H p.2 τ))) := by
    simpa only [one_mul] using measurable_log_sum_exp hE1_m 1
  have hp_M1_eq :
      (∫ g : Fin (M + 1) → Fin (N + 1) → ℝ,
        Real.log (∑ τ : Fin (N + 1) → ℤˣ,
          Real.exp (∑ k : Fin (M + 1), u (H (g k) τ))) ∂P_M1) =
      ∫ p, (Real.log (Z_M p.1) + Real.log (R_inc p)) ∂(P_M.prod γ_row) := by
    have hmp := measurePreserving_finSuccProd γ_row M
    have hcomp := hmp.integral_comp_of_aestronglyMeasurable
      (g := fun p => Real.log (∑ τ, Real.exp (pEnergy p τ + u (H p.2 τ))))
      hFM1_m.aestronglyMeasurable
    refine (integral_congr_ae (ae_of_all _ fun g => ?_)).trans
      (hcomp.trans (integral_congr_ae (ae_of_all _ hlog_add)))
    dsimp only [Function.comp_apply, pEnergy]
    congr 1; refine Finset.sum_congr rfl fun τ _ => congrArg Real.exp ?_
    rw [Fin.sum_univ_castSucc]
    simp [MeasurableEquiv.finSuccProd_apply]
  have hE_i (τ : Fin (N + 1) → ℤˣ) :
      Integrable (fun p => pEnergy p τ) (P_M.prod γ_row) :=
    (integrable_sum_comp_eval fun _ => hH_i τ).comp_fst γ_row
  have hZM_int : Integrable (fun p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) =>
      Real.log (Z_M p.1)) (P_M.prod γ_row) :=
    integrable_log_sum_exp hE_i
  have hR_int : Integrable (fun p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) =>
      Real.log (R_inc p)) (P_M.prod γ_row) := by
    have hNew := integrable_log_sum_exp (μ := P_M.prod γ_row)
      (H := fun p τ => pEnergy p τ + u (H p.2 τ))
      (fun τ => (hE_i τ).add ((hH_i τ).comp_snd P_M))
    exact (hNew.sub hZM_int).congr (ae_of_all _ fun p => by
      simp only [Pi.sub_apply]; linarith [hlog_add p])
  have hZM_fst :
      (∫ p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ), Real.log (Z_M p.1)
        ∂(P_M.prod γ_row)) =
      ∫ g₀ : Fin M → Fin (N + 1) → ℝ, Real.log (Z_M g₀) ∂P_M :=
    integral_prod_fun_fst_of_isProbabilityMeasure P_M γ_row (fun g₀ => Real.log (Z_M g₀))
  dsimp only [p_M1, p_M]
  change ((N : ℝ) + 1)⁻¹ * (∫ g : Fin (M + 1) → Fin (N + 1) → ℝ,
        Real.log (∑ τ, Real.exp (∑ k, u (H (g k) τ))) ∂P_M1) -
      ((N : ℝ) + 1)⁻¹ * (∫ g₀ : Fin M → Fin (N + 1) → ℝ, Real.log (Z_M g₀) ∂P_M) =
    ((N : ℝ) + 1)⁻¹ * ∫ p, Real.log (R_inc p) ∂(P_M.prod γ_row)
  rw [hp_M1_eq, integral_add hZM_int hR_int, hZM_fst]
  ring

variable {N M : ℕ} {u : ℝ → ℝ}

/-- The Gibbs measure of `M` constraints on `N + 1` spins, for the disorder `g₀`. -/
local notation "G[" g₀ "]" => Measure.tilted (Measure.count : Measure (Fin (N + 1) → ℤˣ))
  fun τ => ∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g₀ k i * ((τ i : ℤ) : ℝ))

/-- The field of the new constraint. -/
local notation "A[" ω ", " x "]" =>
  (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, Prod.snd (Prod.fst ω) i * ((Prod.fst x i : ℤ) : ℝ)

/-- The scalar field which replaces the field of the new constraint. -/
local notation "C[" q ", " ω ", " x "]" =>
  Real.sqrt q * Prod.snd ω + Real.sqrt (1 - q) * Prod.snd x

/-- The linear combination of the two fields with the coefficients `a` and `b`. -/
local notation "S[" q ", " a ", " b ", " ω ", " x "]" => a * A[ω, x] + b * C[q, ω, x]

/-- The disorder: `M` old constraints, the new constraint and the scalar `z`. -/
local notation "Ωₑ" => ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) × ℝ

/-- The state: a spin configuration and the scalar `ξ`. -/
local notation "Xₑ" => (Fin (N + 1) → ℤˣ) × ℝ

/-- The state with the scalar `ξ` as a vector with one entry. -/
local notation "Tₑ" => (Fin (N + 1) → ℤˣ) × (Unit → ℝ)

/-- The standard Gaussian law of a vector. -/
local notation "γ[" K "]" => Measure.pi fun _ : K => gaussianReal 0 1

/-- The Gibbs measure of the extended state for the field with the coefficients `a` and `b`. -/
local notation "ν[" q ", " a ", " b ", " ω "]" => Measure.tilted
  (Measure.prod G[Prod.fst (Prod.fst ω)] (gaussianReal 0 1)) fun x : Xₑ => u S[q, a, b, ω, x]

omit u in
/-- The field of the new constraint is measurable in the disorder and the state. -/
private theorem measurable_newField : Measurable fun p : Ωₑ × Xₑ => A[p.1, p.2] := by
  have h (i : Fin (N + 1)) : Measurable fun p : Ωₑ × Xₑ => ((p.2.1 i : ℤ) : ℝ) :=
    measurable_units_cast.comp (by fun_prop)
  fun_prop

omit u in
/-- The combined field is measurable in the disorder and the state. -/
private theorem measurable_interpolatedField (q a b : ℝ) :
    Measurable fun p : Ωₑ × Xₑ => S[q, a, b, p.1, p.2] := by
  have h := measurable_newField (N := N) (M := M)
  fun_prop

/-- The energy of the `M` constraints is measurable in the disorder and the spins. -/
private theorem measurable_energy (hu : Measurable u) :
    Measurable fun p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℤˣ) =>
      ∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, p.1 k i * ((p.2 i : ℤ) : ℝ)) := by
  have h (i : Fin (N + 1)) : Measurable
      fun p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℤˣ) => ((p.2 i : ℤ) : ℝ) :=
    measurable_units_cast.comp (by fun_prop)
  fun_prop

/-- Averages for a tilted extension of the Gibbs measure are averages for one tilt of a measure
which does not depend on the disorder. -/
private theorem gibbs_prod_tilted_eq (g₀ : Fin M → Fin (N + 1) → ℝ) (V : Xₑ → ℝ) :
    (G[g₀].prod (gaussianReal 0 1)).tilted V =
      ((Measure.count : Measure (Fin (N + 1) → ℤˣ)).prod (gaussianReal 0 1)).tilted fun x =>
        (∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g₀ k i * ((x.1 i : ℤ) : ℝ))) + V x := by
  have h : Integrable (fun τ => Real.exp (∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ *
      ∑ i, g₀ k i * ((τ i : ℤ) : ℝ)))) (Measure.count : Measure (Fin (N + 1) → ℤˣ)) := .of_finite
  rw [← tilted_prod_comp_fst, tilted_tilted (h.comp_fst _)]
  rfl

/-- Averages of one replica are measurable in the disorder. -/
private theorem measurable_integral_gibbs (hu : Measurable u)
    {V F : Ωₑ → Xₑ → ℝ} (hV : Measurable fun p : Ωₑ × Xₑ => V p.1 p.2)
    (hF : Measurable fun p : Ωₑ × Xₑ => F p.1 p.2) :
    Measurable fun ω : Ωₑ => ∫ x, F ω x ∂(G[ω.1.1].prod (gaussianReal 0 1)).tilted (V ω) := by
  simp only [gibbs_prod_tilted_eq]
  exact measurable_integral_tilted_dep (((measurable_energy hu).comp
    (f := fun p : Ωₑ × Xₑ => (p.1.1.1, p.2.1)) (by fun_prop)).add hV) hF

/-- Replica averages are measurable in the disorder. -/
private theorem measurable_integral_pi_gibbs {R : Type*} [Fintype R] (hu : Measurable u)
    {V : Ωₑ → Xₑ → ℝ} (hV : Measurable fun p : Ωₑ × Xₑ => V p.1 p.2) {F : Ωₑ → (R → Xₑ) → ℝ}
    (hF : Measurable fun p : Ωₑ × (R → Xₑ) => F p.1 p.2) :
    Measurable fun ω : Ωₑ => ∫ σ, F ω σ
      ∂(Measure.pi fun _ : R => (G[ω.1.1].prod (gaussianReal 0 1)).tilted (V ω)) := by
  simp only [gibbs_prod_tilted_eq]
  exact measurable_integral_pi_tilted (((measurable_energy hu).comp
    (f := fun p : Ωₑ × Xₑ => (p.1.1.1, p.2.1)) (by fun_prop)).add hV) hF

/-- The mean log-partition function of the interpolation is measurable at each disorder. -/
private theorem measurable_log_integral_exp_interpolatedField (hu : Measurable u) (q v : ℝ) :
    Measurable fun ω : Ωₑ =>
      Real.log (∫ x, Real.exp (u S[q, √v, √(1 - v), ω, x]) ∂G[ω.1.1].prod (gaussianReal 0 1)) := by
  have h := measurable_integral_gibbs (N := N) (M := M) hu (V := fun _ _ => 0) measurable_const
    (F := fun ω x => Real.exp (u S[q, √v, √(1 - v), ω, x]))
    (hu.comp (measurable_interpolatedField q _ _)).exp
  have h0 (ω : Ωₑ) : (G[ω.1.1].prod (gaussianReal 0 1)).tilted (fun _ => (0 : ℝ)) =
      G[ω.1.1].prod (gaussianReal 0 1) := by
    have : IsProbabilityMeasure G[ω.1.1] := isProbabilityMeasure_tilted Integrable.of_finite
    simp
  simp only [h0] at h
  exact h.log

/-- The law of the disorder. -/
local notation "Pₑ" => Measure.prod (Measure.prod (Measure.pi fun _ : Fin M =>
  Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) (Measure.pi fun _ : Fin (N + 1) =>
    gaussianReal 0 1)) (gaussianReal 0 1)

/-- The interpolation is continuous on `[0, 1]`. -/
private theorem continuousOn_interpolation (hu : Continuous u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (q : ℝ) : ContinuousOn (fun v => ∫ ω : Ωₑ, Real.log
      (∫ x, Real.exp (u S[q, √v, √(1 - v), ω, x]) ∂G[ω.1.1].prod (gaussianReal 0 1)) ∂Pₑ)
      (Icc 0 1) := by
  have (g₀ : Fin M → Fin (N + 1) → ℝ) : IsProbabilityMeasure G[g₀] :=
    isProbabilityMeasure_tilted Integrable.of_finite
  exact continuousOn_integral_log_integral_exp_sqrt_path
    (ρ := fun ω : Ωₑ => G[ω.1.1].prod (gaussianReal 0 1)) hu (fun x => le_of_abs_le (hB x))
    (fun ω => (measurable_newField (M := M)).comp measurable_prodMk_left) (fun ω => by fun_prop)
    (fun v _ => (measurable_log_integral_exp_interpolatedField
      hu.measurable q v).aestronglyMeasurable) (integrable_const B)
    fun v _ => ae_of_all _ fun ω => abs_log_integral_exp_le_of_ae_abs_le
      ((hu.measurable.comp (measurable_interpolatedField q _ _)).comp
        measurable_prodMk_left).aemeasurable (ae_of_all _ fun _ => hB _)

/-- The centered overlap of two spin configurations. -/
local notation "R[" q ", " τ ", " τ' "]" =>
  ((N : ℝ) + 1)⁻¹ * (∑ i, ((τ i : ℤ) : ℝ) * ((τ' i : ℤ) : ℝ)) - q

/-- The integrand of the derivative of the interpolation. -/
local notation "D[" q ", " a ", " b ", " ω ", " σ "]" =>
  R[q, Prod.fst (σ (0 : Fin 2)), Prod.fst (σ (1 : Fin 2))] *
    deriv u S[q, a, b, ω, σ (0 : Fin 2)] * deriv u S[q, a, b, ω, σ (1 : Fin 2)]

/-- The two-replica average `𝔼 ⟨(R - q) u'(S¹) u'(S²)⟩` has a bounded measurable integrand. -/
private theorem measurable_and_abs_le_pairAverage (hu : Measurable u) {B D₁ : ℝ}
    (hB : ∀ x, u x ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    (Measurable fun p : Ωₑ × (Fin 2 → Xₑ) => D[q, a, b, p.1, p.2]) ∧
      (∀ (ω : Ωₑ) (σ : Fin 2 → Xₑ), ‖D[q, a, b, ω, σ]‖ ≤ 2 * D₁ * D₁) ∧
      (Measurable fun ω : Ωₑ => ∫ σ : Fin 2 → Xₑ, D[q, a, b, ω, σ]
        ∂(Measure.pi fun _ : Fin 2 => ν[q, a, b, ω])) ∧
      ∀ ω : Ωₑ, ‖∫ σ : Fin 2 → Xₑ, D[q, a, b, ω, σ]
        ∂(Measure.pi fun _ : Fin 2 => ν[q, a, b, ω])‖ ≤ 2 * D₁ * D₁ := by
  have hS := measurable_interpolatedField (N := N) (M := M) q a b
  have hR : Measurable fun p : Ωₑ × (Fin 2 → Xₑ) => R[q, (p.2 0).1, (p.2 1).1] := by
    have h (j : Fin 2) (i : Fin (N + 1)) :
        Measurable fun p : Ωₑ × (Fin 2 → Xₑ) => (((p.2 j).1 i : ℤ) : ℝ) :=
      measurable_units_cast.comp (by fun_prop)
    fun_prop
  have hSj (j : Fin 2) : Measurable fun p : Ωₑ × (Fin 2 → Xₑ) => S[q, a, b, p.1, p.2 j] :=
    hS.comp (f := fun p : Ωₑ × (Fin 2 → Xₑ) => (p.1, p.2 j)) (by fun_prop)
  have hD : Measurable fun p : Ωₑ × (Fin 2 → Xₑ) => D[q, a, b, p.1, p.2] :=
    (hR.mul ((measurable_deriv u).comp (hSj 0))).mul ((measurable_deriv u).comp (hSj 1))
  have hDb (ω : Ωₑ) (σ : Fin 2 → Xₑ) : ‖D[q, a, b, ω, σ]‖ ≤ 2 * D₁ * D₁ :=
    abs_mul_le_mul_of_abs_le (abs_mul_le_mul_of_abs_le
      (abs_spin_overlap_sub_le_two hq (σ 0).1 (σ 1).1) (hD₁ _)) (hD₁ _)
  refine ⟨hD, hDb, measurable_integral_pi_gibbs hu (hu.comp hS) hD, fun ω => ?_⟩
  have : IsProbabilityMeasure G[ω.1.1] := isProbabilityMeasure_tilted Integrable.of_finite
  have : IsProbabilityMeasure ν[q, a, b, ω] := isProbabilityMeasure_tilted_of_ae_le
    (hu.comp (hS.comp measurable_prodMk_left)).aemeasurable (ae_of_all _ fun _ => hB _)
  exact abs_integral_le_of_forall_abs_le _ (hDb ω)

/-- The derivative of the interpolation is continuous on `[0, 1]`. -/
private theorem continuousOn_interpolation_deriv (hu : Continuous u) (hu' : Continuous (deriv u))
    {B D₁ : ℝ} (hB : ∀ x, u x ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun v => ∫ ω : Ωₑ, ∫ σ : Fin 2 → Xₑ, D[q, √v, √(1 - v), ω, σ]
      ∂(Measure.pi fun _ : Fin 2 => ν[q, √v, √(1 - v), ω]) ∂Pₑ) (Icc 0 1) := by
  have (g₀ : Fin M → Fin (N + 1) → ℝ) : IsProbabilityMeasure G[g₀] :=
    isProbabilityMeasure_tilted Integrable.of_finite
  have h (v : ℝ) := measurable_and_abs_le_pairAverage (N := N) (M := M) hu.measurable hB hD₁ hq
    (√v) (√(1 - v))
  refine continuousOn_of_dominated (fun v _ => (h v).2.2.1.aestronglyMeasurable)
    (fun v _ => ae_of_all _ (h v).2.2.2) (integrable_const (2 * D₁ * D₁)) (ae_of_all _ fun ω => ?_)
  exact continuousOn_integral_pi_tilted_of_le
    (fun v _ => (hu.measurable.comp ((measurable_interpolatedField q _ _).comp
      measurable_prodMk_left)).aemeasurable)
    (fun x => Continuous.continuousOn (by fun_prop)) (fun v _ x => hB _)
    (fun v _ => ((h v).1.comp measurable_prodMk_left).aestronglyMeasurable)
    (fun σ => Continuous.continuousOn (by fun_prop)) fun v _ => (h v).2.1 ω

/-- The coordinates `(g, z)` of the disorder and `ξ` of the state as vectors. -/
private theorem integral_vector_coordinates {ρ : Type*} [Fintype ρ]
    {V : (Fin (N + 1) ⊕ Unit → ℝ) → Tₑ → ℝ} {V' : Ωₑ → Xₑ → ℝ}
    (hV : ∀ ω x, V (Sum.elim ω.1.2 fun _ => ω.2) (x.1, fun _ => x.2) = V' ω x)
    {F : (Fin (N + 1) ⊕ Unit → ℝ) → (ρ → Tₑ) → ℝ} {F' : Ωₑ → (ρ → Xₑ) → ℝ}
    (hF : ∀ ω σ, F (Sum.elim ω.1.2 fun _ => ω.2) (fun r => ((σ r).1, fun _ => (σ r).2)) = F' ω σ)
    (hi : Integrable (fun ω : Ωₑ => ∫ σ, F' ω σ ∂(Measure.pi fun _ : ρ =>
      (G[ω.1.1].prod (gaussianReal 0 1)).tilted (V' ω))) Pₑ) :
    Integrable (fun g₀ : Fin M → Fin (N + 1) → ℝ => ∫ w, ∫ σ, F w σ ∂(Measure.pi fun _ : ρ =>
        (G[g₀].prod (γ[Unit])).tilted (V w)) ∂γ[Fin (N + 1) ⊕ Unit])
      (Measure.pi fun _ : Fin M => γ[Fin (N + 1)]) ∧
    ∫ ω : Ωₑ, ∫ σ, F' ω σ ∂(Measure.pi fun _ : ρ =>
      (G[ω.1.1].prod (gaussianReal 0 1)).tilted (V' ω)) ∂Pₑ =
    ∫ g₀ : Fin M → Fin (N + 1) → ℝ, ∫ w, ∫ σ, F w σ ∂(Measure.pi fun _ : ρ =>
        (G[g₀].prod (γ[Unit])).tilted (V w)) ∂γ[Fin (N + 1) ⊕ Unit]
      ∂(Measure.pi fun _ : Fin M => γ[Fin (N + 1)]) := by
  have (g₀ : Fin M → Fin (N + 1) → ℝ) : IsProbabilityMeasure G[g₀] :=
    isProbabilityMeasure_tilted Integrable.of_finite
  let e : Xₑ ≃ᵐ Tₑ := (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.funUnique Unit ℝ).symm
  let s : Ωₑ ≃ᵐ (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) ⊕ Unit → ℝ) :=
    MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr
      (((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.funUnique Unit ℝ).symm).trans
        (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin (N + 1) ⊕ Unit => ℝ).symm))
  have hunit := (measurePreserving_funUnique (gaussianReal 0 1) Unit).symm
  have hs : MeasurePreserving s Pₑ ((Measure.pi fun _ : Fin M => γ[Fin (N + 1)]).prod
      γ[Fin (N + 1) ⊕ Unit]) :=
    ((MeasurePreserving.id _).prod ((measurePreserving_sumPiEquivProdPi_symm
      (X := fun _ : Fin (N + 1) ⊕ Unit => ℝ) fun _ => gaussianReal 0 1).comp
        ((MeasurePreserving.id _).prod hunit))).comp (measurePreserving_prodAssoc _ _ _)
  have hs' (ω : Ωₑ) : s ω = (ω.1.1, Sum.elim ω.1.2 fun _ => ω.2) :=
    Prod.ext rfl (funext fun i => by rcases i with i | _ <;> rfl)
  let I (p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) ⊕ Unit → ℝ)) : ℝ :=
    ∫ σ, F p.2 σ ∂(Measure.pi fun _ : ρ => (G[p.1].prod (γ[Unit])).tilted (V p.2))
  have hpt (ω : Ωₑ) : I (s ω) = ∫ σ, F' ω σ ∂(Measure.pi fun _ : ρ =>
      (G[ω.1.1].prod (gaussianReal 0 1)).tilted (V' ω)) := by
    have h : (G[ω.1.1].prod (γ[Unit])).tilted (V (Sum.elim ω.1.2 fun _ => ω.2)) =
        ((G[ω.1.1].prod (gaussianReal 0 1)).tilted (V' ω)).map e := by
      rw [map_tilted_measurableEquiv e ((MeasurePreserving.id _).prod hunit)]
      exact congrArg _ (funext fun y => hV ω (e.symm y))
    simp only [I, hs', h]
    rw [integral_pi_map_equiv _ e]
    exact integral_congr_ae (ae_of_all _ fun σ => hF ω σ)
  have hI : Integrable I ((Measure.pi fun _ : Fin M => γ[Fin (N + 1)]).prod
      γ[Fin (N + 1) ⊕ Unit]) := (hs.integrable_comp_emb s.measurableEmbedding).1
    (hi.congr (ae_of_all _ fun ω => (hpt ω).symm))
  exact ⟨hI.integral_prod_left, ((integral_congr_ae (ae_of_all _ fun ω => (hpt ω).symm)).trans
    (hs.integral_comp' I)).trans (integral_prod I hI)⟩

/-- At `v = 0` only the scalar field is left, so that the replicas of the spins and of the
scalar fields separate. -/
private theorem interpolation_deriv_zero (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B) (q : ℝ) :
    ∫ ω : Ωₑ, ∫ σ : Fin 2 → Xₑ, D[q, √0, √(1 - 0), ω, σ]
      ∂(Measure.pi fun _ : Fin 2 => ν[q, √0, √(1 - 0), ω]) ∂Pₑ =
    perceptronRhat u q * ∫ g₀ : Fin M → Fin (N + 1) → ℝ, ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ,
      (R[q, τ 0, τ 1]) ∂(Measure.pi fun _ : Fin 2 => G[g₀])
      ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  have (g₀ : Fin M → Fin (N + 1) → ℝ) : IsProbabilityMeasure G[g₀] :=
    isProbabilityMeasure_tilted Integrable.of_finite
  have hpt (ω : Ωₑ) : ∫ σ : Fin 2 → Xₑ, D[q, √0, √(1 - 0), ω, σ]
        ∂(Measure.pi fun _ : Fin 2 => ν[q, √0, √(1 - 0), ω]) =
      (∫ τ : Fin 2 → Fin (N + 1) → ℤˣ, (R[q, τ 0, τ 1]) ∂(Measure.pi fun _ : Fin 2 => G[ω.1.1])) *
        (∫ ξ, deriv u (√q * ω.2 + √(1 - q) * ξ)
          ∂(gaussianReal 0 1).tilted fun ξ => u (√q * ω.2 + √(1 - q) * ξ)) ^ 2 := by
    have hp : IsProbabilityMeasure
        ((gaussianReal 0 1).tilted fun ξ => u (√q * ω.2 + √(1 - q) * ξ)) :=
      isProbabilityMeasure_tilted (integrable_exp_comp_sqrt_mul_add_sqrt_one_sub_mul hu hB q ω.2)
    have hθ : Measurable fun ξ : ℝ => deriv u (√q * ω.2 + √(1 - q) * ξ) :=
      (measurable_deriv u).comp (by fun_prop)
    have h := integral_pi_tilted_prod_add_mul (μ := G[ω.1.1]) (ν := gaussianReal 0 1)
      (ι := Fin 2) (fun _ => 0) (fun ξ => u (√q * ω.2 + √(1 - q) * ξ))
      (fun τ => R[q, τ 0, τ 1])
      (fun η => deriv u (√q * ω.2 + √(1 - q) * η 0) * deriv u (√q * ω.2 + √(1 - q) * η 1))
    rw [integral_pi_mul_of_ne _ (by decide : (0 : Fin 2) ≠ 1) hθ hθ, ← sq] at h
    simpa [mul_assoc] using h
  simp only [hpt]
  rw [integral_prod_mul (fun p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ) =>
      ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ, (R[q, τ 0, τ 1]) ∂(Measure.pi fun _ : Fin 2 => G[p.1]))
    fun z => (∫ ξ, deriv u (√q * z + √(1 - q) * ξ)
      ∂(gaussianReal 0 1).tilted fun ξ => u (√q * z + √(1 - q) * ξ)) ^ 2,
    integral_prod_fun_fst_of_isProbabilityMeasure _ _ fun g₀ : Fin M → Fin (N + 1) → ℝ =>
      ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ, (R[q, τ 0, τ 1]) ∂(Measure.pi fun _ : Fin 2 => G[g₀]),
    ← perceptronRhat_eq_integral_sq_integral_tilted, mul_comm]

/-- The Gibbs average of the two fields has a bound which does not depend on the tilt. -/
private theorem integral_abs_fields_tilted_le (q : ℝ) (ω : Ωₑ) {e : Xₑ → ℝ} (he : Measurable e)
    {B : ℝ} (heb : ∀ x, |e x| ≤ B) :
    Integrable (fun x : Xₑ => A[ω, x]) (G[ω.1.1].prod (gaussianReal 0 1)) ∧
    Integrable (fun x : Xₑ => C[q, ω, x]) (G[ω.1.1].prod (gaussianReal 0 1)) ∧
    ∫ x, (|A[ω, x]| + |C[q, ω, x]|) ∂(G[ω.1.1].prod (gaussianReal 0 1)).tilted e ≤
      Real.exp (2 * B) * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, |ω.1.2 i| + √q * |ω.2| +
        √(1 - q) * ∫ ξ, |ξ| ∂gaussianReal 0 1) := by
  have : IsProbabilityMeasure G[ω.1.1] := isProbabilityMeasure_tilted Integrable.of_finite
  have hA : Integrable (fun x : Xₑ => A[ω, x]) (G[ω.1.1].prod (gaussianReal 0 1)) :=
    (Integrable.of_finite (f := fun τ : Fin (N + 1) → ℤˣ =>
      (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.2 i * ((τ i : ℤ) : ℝ))).comp_fst _
  have hξ : Integrable (fun x : Xₑ => |x.2|) (G[ω.1.1].prod (gaussianReal 0 1)) :=
    IsGaussian.integrable_id.abs.comp_snd _
  have hC : Integrable (fun x : Xₑ => C[q, ω, x]) (G[ω.1.1].prod (gaussianReal 0 1)) :=
    (integrable_const _).add (IsGaussian.integrable_id.comp_snd _ |>.const_mul _)
  refine ⟨hA, hC, ?_⟩
  set b : ℝ := (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, |ω.1.2 i| + √q * |ω.2| with hb
  have hbd (x : Xₑ) : |A[ω, x]| + |C[q, ω, x]| ≤ b + √(1 - q) * |x.2| := by
    have h1 : |A[ω, x]| ≤ (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, |ω.1.2 i| := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (by positivity)
      exact Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_unit_intCast, mul_one]
    have h2 := abs_add_le (√q * ω.2) (√(1 - q) * x.2)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)] at h2
    linarith only [h1, h2, hb]
  have h := abs_integral_tilted_le_exp_mul_integral_abs he.aemeasurable (ae_of_all _ heb)
    (hA.abs.add hC.abs)
  rw [probReal_univ, div_one] at h
  refine ((le_abs_self _).trans h).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine (integral_mono (hA.abs.add hC.abs).abs ((integrable_const b).add
    (hξ.const_mul (√(1 - q)))) fun x => (abs_of_nonneg (add_nonneg (abs_nonneg _)
      (abs_nonneg _))).trans_le (hbd x)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hξ.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  exact congrArg _ (congrArg _ (integral_prod_fun_snd_of_isProbabilityMeasure _ _ fun ξ => |ξ|))

/-- **Differentiation of the interpolation under the expectation.** -/
private theorem hasDerivAt_interpolation {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    (q : ℝ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun ω : Ωₑ => ∫ x, (A[ω, x] / (2 * √v) - C[q, ω, x] / (2 * √(1 - v))) *
      deriv u S[q, √v, √(1 - v), ω, x] ∂ν[q, √v, √(1 - v), ω]) Pₑ ∧
    HasDerivAt (fun v => ∫ ω : Ωₑ, Real.log
        (∫ x, Real.exp (u S[q, √v, √(1 - v), ω, x]) ∂G[ω.1.1].prod (gaussianReal 0 1)) ∂Pₑ)
      (∫ ω : Ωₑ, ∫ x, (A[ω, x] / (2 * √v) - C[q, ω, x] / (2 * √(1 - v))) *
        deriv u S[q, √v, √(1 - v), ω, x] ∂ν[q, √v, √(1 - v), ω] ∂Pₑ) v := by
  have (g₀ : Fin M → Fin (N + 1) → ℝ) : IsProbabilityMeasure G[g₀] :=
    isProbabilityMeasure_tilted Integrable.of_finite
  have hA := measurable_newField (N := N) (M := M)
  have hS (v : ℝ) := measurable_interpolatedField (N := N) (M := M) q (√v) (√(1 - v))
  have hSs (v : ℝ) (ω : Ωₑ) : Measurable fun x : Xₑ => u S[q, √v, √(1 - v), ω, x] :=
    (hu.measurable.comp (hS v)).comp measurable_prodMk_left
  have hAs (ω : Ωₑ) : Measurable fun x : Xₑ => A[ω, x] := hA.comp measurable_prodMk_left
  have hL (s : ℝ) := measurable_log_integral_exp_interpolatedField (N := N) (M := M)
    hu.measurable q s
  have hbd (s : ℝ) (ω : Ωₑ) := integral_abs_fields_tilted_le (u := u) q ω (hSs s ω)
    fun _ => hu.abs_le _
  -- the bound is integrable in the disorder
  have hb : Integrable (fun ω : Ωₑ => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, |ω.1.2 i| +
      √q * |ω.2| + √(1 - q) * ∫ ξ, |ξ| ∂gaussianReal 0 1) Pₑ :=
    ((((integrable_finsetSum _ fun i _ => integrable_abs_eval_pi_gaussianReal 0 1 i).const_mul
      _).comp_snd _).comp_fst _ |>.add
        ((IsGaussian.integrable_id.abs.const_mul (√q)).comp_snd _)).add (integrable_const _)
  exact integrable_and_hasDerivAt_integral_log_integral_exp_sqrt_path
    (ρ := fun ω : Ωₑ => G[ω.1.1].prod (gaussianReal 0 1)) (A := fun ω x => A[ω, x])
    (C := fun ω x => C[q, ω, x]) hu.differentiable
    (fun x => le_of_abs_le (hu.abs_le x)) hu.abs_deriv_le hAs
    (fun ω => by fun_prop) (fun ω => (hbd v ω).1) (fun ω => (hbd v ω).2.1)
    (hb.const_mul (Real.exp (2 * B))) (fun s _ ω => (hbd s ω).2.2) hv
    (fun s _ => (hL s).aestronglyMeasurable)
    (Integrable.of_bound (hL v).aestronglyMeasurable B (ae_of_all _ fun ω =>
      abs_log_integral_exp_le_of_ae_abs_le (hSs v ω).aemeasurable
        (ae_of_all _ fun _ => hu.abs_le _)))
    (measurable_integral_gibbs hu.measurable (hu.measurable.comp (hS v))
      (((hA.div_const _).sub (Measurable.div_const (by fun_prop) _)).mul
        ((measurable_deriv u).comp (hS v)))).aestronglyMeasurable

/-- The field in the vector coordinates. -/
private theorem sumElim_dotProduct_vector_coordinates (a b c r z ξ : ℝ) (g : Fin (N + 1) → ℝ)
    (τ : Fin (N + 1) → ℤˣ) :
    Sum.elim (fun i => a * r * ((τ i : ℤ) : ℝ)) (fun _ : Unit => b) ⬝ᵥ
        Sum.elim g (fun _ : Unit => z) + (fun _ : Unit => c) ⬝ᵥ (fun _ : Unit => ξ) =
      a * (r * ∑ i, g i * ((τ i : ℤ) : ℝ)) + (b * z + c * ξ) := by
  have h : (fun i => a * r * ((τ i : ℤ) : ℝ)) ⬝ᵥ g = a * (r * ∑ i, g i * ((τ i : ℤ) : ℝ)) := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [sumElim_dotProduct_sumElim, h]
  simp [dotProduct, add_assoc]

/-- The two replicas of the pair average may be labelled by `Option Unit`. This is the form in which
integration by parts gives them. -/
private theorem integral_option_unit_eq_fin_two {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (a b : ℝ) (ω : Ωₑ) :
    ∫ σ : Option Unit → Xₑ, R[q, (σ (some ())).1, (σ none).1] *
        deriv u S[q, a, b, ω, σ (some ())] * deriv u S[q, a, b, ω, σ none]
        ∂(Measure.pi fun _ : Option Unit => ν[q, a, b, ω]) =
      ∫ σ : Fin 2 → Xₑ, D[q, a, b, ω, σ] ∂(Measure.pi fun _ : Fin 2 => ν[q, a, b, ω]) := by
  have hB (x : ℝ) : u x ≤ B := le_of_abs_le (hu.abs_le x)
  have : IsProbabilityMeasure G[ω.1.1] := isProbabilityMeasure_tilted Integrable.of_finite
  have : IsProbabilityMeasure ν[q, a, b, ω] := isProbabilityMeasure_tilted_of_ae_le
    (hu.measurable.comp ((measurable_interpolatedField q a b).comp
      measurable_prodMk_left)).aemeasurable (ae_of_all _ fun _ => hB _)
  let i₂ (o : Option Unit) : Fin 2 := o.elim 1 fun _ => 0
  have hi₂ : Function.Injective i₂ := by decide
  have hD := (measurable_and_abs_le_pairAverage (N := N) (M := M) hu.measurable hB
    hu.abs_deriv_le hq a b).1
  exact (integral_pi_comp_injective ν[q, a, b, ω] hi₂
    (fun σ : Option Unit → Xₑ => R[q, (σ (some ())).1, (σ none).1] *
      deriv u S[q, a, b, ω, σ (some ())] * deriv u S[q, a, b, ω, σ none])
    ((hD.comp (f := fun σ : Option Unit → Xₑ => (ω, fun j => σ (![some (), none] j)))
      (by fun_prop)).aestronglyMeasurable)).symm

/-- Integration by parts in the derivative of the interpolation, if the field is `αs ⬝ w + αa ⬝ y`
and its derivative is `Ws ⬝ w + Wa ⬝ y` in the vector coordinates `w` of the disorder and `y` of
the state. -/
private theorem integral_interpolation_deriv_eq_of_coordinates {B D₁ D₂ : ℝ}
    (hu : SmartPathPotential₂ u B D₁ D₂) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {v : ℝ}
    (hv : v ∈ Ioo (0 : ℝ) 1) {αs Ws : (Fin (N + 1) → ℤˣ) → Fin (N + 1) ⊕ Unit → ℝ}
    {αa Wa : Unit → ℝ}
    (hα : ∀ (ω : Ωₑ) (x : Xₑ), αs x.1 ⬝ᵥ (Sum.elim ω.1.2 fun _ => ω.2) + αa ⬝ᵥ (fun _ => x.2) =
      S[q, √v, √(1 - v), ω, x])
    (hW : ∀ (ω : Ωₑ) (x : Xₑ), Ws x.1 ⬝ᵥ (Sum.elim ω.1.2 fun _ => ω.2) + Wa ⬝ᵥ (fun _ => x.2) =
      A[ω, x] / (2 * √v) - C[q, ω, x] / (2 * √(1 - v)))
    (hcov : ∀ τ τ', Ws τ ⬝ᵥ αs τ' = 1 / 2 * R[q, τ, τ'])
    (hdiag : ∀ τ, Ws τ ⬝ᵥ αs τ + Wa ⬝ᵥ αa = 0) :
    ∫ ω : Ωₑ, ∫ x, (A[ω, x] / (2 * √v) - C[q, ω, x] / (2 * √(1 - v))) *
        deriv u S[q, √v, √(1 - v), ω, x] ∂ν[q, √v, √(1 - v), ω] ∂Pₑ =
      -(1 / 2) * ∫ ω : Ωₑ, ∫ σ : Fin 2 → Xₑ, D[q, √v, √(1 - v), ω, σ]
        ∂(Measure.pi fun _ : Fin 2 => ν[q, √v, √(1 - v), ω]) ∂Pₑ := by
  have (g₀ : Fin M → Fin (N + 1) → ℝ) : IsProbabilityMeasure G[g₀] :=
    isProbabilityMeasure_tilted Integrable.of_finite
  have hS := measurable_interpolatedField (N := N) (M := M) q (√v) (√(1 - v))
  have hone (ω : Ωₑ) := integral_pi_eval ν[q, √v, √(1 - v), ω] () (fun x =>
    (A[ω, x] / (2 * √v) - C[q, ω, x] / (2 * √(1 - v))) * deriv u S[q, √v, √(1 - v), ω, x])
    ((((measurable_newField.comp measurable_prodMk_left).div_const _).sub
      (Measurable.div_const (by fun_prop) _)).mul ((measurable_deriv u).comp
        (hS.comp measurable_prodMk_left))).aestronglyMeasurable
  obtain ⟨-, -, hDi, hDb⟩ := measurable_and_abs_le_pairAverage (N := N) (M := M) hu.measurable
    (fun x => le_of_abs_le (hu.abs_le x)) hu.abs_deriv_le hq (√v) (√(1 - v))
  have htwo (ω : Ωₑ) := integral_option_unit_eq_fin_two (M := M) hu hq (√v) (√(1 - v)) ω
  have h1 := integral_vector_coordinates (M := M) (u := u) (ρ := Unit)
    (V := fun w y => u (αs y.1 ⬝ᵥ w + αa ⬝ᵥ y.2)) (V' := fun ω x => u S[q, √v, √(1 - v), ω, x])
    (fun ω x => congrArg u (hα ω x)) (F := fun w σ => 1 * (Ws (σ ()).1 ⬝ᵥ w + Wa ⬝ᵥ (σ ()).2) *
      ∏ r, deriv u (αs (σ r).1 ⬝ᵥ w + αa ⬝ᵥ (σ r).2))
    (F' := fun ω σ => (A[ω, σ ()] / (2 * √v) - C[q, ω, σ ()] / (2 * √(1 - v))) *
      deriv u S[q, √v, √(1 - v), ω, σ ()])
    (fun ω σ => by
      rw [hW ω (σ ()), one_mul, Fintype.prod_unique]
      exact congrArg _ (congrArg _ (hα ω (σ ()))))
    ((hasDerivAt_interpolation hu q hv).1.congr (ae_of_all _ fun ω => (hone ω).symm))
  have h2 := integral_vector_coordinates (M := M) (u := u) (ρ := Option Unit)
    (V := fun w y => u (αs y.1 ⬝ᵥ w + αa ⬝ᵥ y.2)) (V' := fun ω x => u S[q, √v, √(1 - v), ω, x])
    (fun ω x => congrArg u (hα ω x)) (F := fun w σ => R[q, (σ (some ())).1, (σ none).1] *
      deriv u (αs (σ (some ())).1 ⬝ᵥ w + αa ⬝ᵥ (σ (some ())).2) *
        deriv u (αs (σ none).1 ⬝ᵥ w + αa ⬝ᵥ (σ none).2))
    (F' := fun ω σ => R[q, (σ (some ())).1, (σ none).1] *
      deriv u S[q, √v, √(1 - v), ω, σ (some ())] * deriv u S[q, √v, √(1 - v), ω, σ none])
    (fun ω σ => by rw [hα ω (σ (some ())), hα ω (σ none)])
    ((Integrable.of_bound hDi.aestronglyMeasurable _ (ae_of_all _ hDb)).congr
      (ae_of_all _ fun ω => (htwo ω).symm))
  rw [← integral_congr_ae (ae_of_all _ hone), h1.2]
  refine Eq.trans ?_ (congrArg (-(1 / 2) * ·) (h2.2.symm.trans
    (integral_congr_ae (ae_of_all _ htwo))))
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun g₀ => stein_tilted_unit_replica_deriv G[g₀] id
    measurable_id αs Ws (fun _ => αa) (fun _ => Wa) hu (fun τ τ' => R[q, τ, τ'])
    hcov hdiag)

/-- **Integration by parts in the derivative of the interpolation.** The variances of the two fields
agree, so that only the term with two replicas is left. -/
private theorem integral_interpolation_deriv_eq {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∫ ω : Ωₑ, ∫ x, (A[ω, x] / (2 * √v) - C[q, ω, x] / (2 * √(1 - v))) *
        deriv u S[q, √v, √(1 - v), ω, x] ∂ν[q, √v, √(1 - v), ω] ∂Pₑ =
      -(1 / 2) * ∫ ω : Ωₑ, ∫ σ : Fin 2 → Xₑ, D[q, √v, √(1 - v), ω, σ]
        ∂(Measure.pi fun _ : Fin 2 => ν[q, √v, √(1 - v), ω]) ∂Pₑ :=
  integral_interpolation_deriv_eq_of_coordinates hu hq hv
    (αs := fun τ => Sum.elim (fun i => √v * (√(N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
      fun _ => √(1 - v) * √q)
    (Ws := fun τ => Sum.elim (fun i => (1 / (2 * √v)) * (√(N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))
      fun _ => -(1 / (2 * √(1 - v))) * √q)
    (αa := fun _ => √(1 - v) * √(1 - q)) (Wa := fun _ => -(1 / (2 * √(1 - v))) * √(1 - q))
    (fun _ _ => (sumElim_dotProduct_vector_coordinates _ _ _ _ _ _ _ _).trans (by ring))
    (fun _ _ => (sumElim_dotProduct_vector_coordinates _ _ _ _ _ _ _ _).trans (by ring))
    (interp_stein_cov_shared hv hq.1) (interp_stein_cov_diag hv hq)

/-- Orthogonality and variance dot-product identities for the second-proof cavity rotation:
`X_sh τ = Sum.elim (i ↦ (√(N+1))⁻¹ τ_i) 0`, `Y_sh = Sum.elim 0 √q`, `X_aux = 0`,
`Y_aux = fun _ => √(1 - q)`. -/
private lemma secondProof_rotation_dotProducts {N : ℕ} {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    let X_sh (τ : Fin (N + 1) → ℤˣ) : (Fin (N + 1) ⊕ Unit) → ℝ :=
      Sum.elim (fun i => (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ)) 0
    let Y_sh : (Fin (N + 1) ⊕ Unit) → ℝ := Sum.elim 0 (fun _ => Real.sqrt q)
    let X_aux : Unit → ℝ := 0
    let Y_aux : Unit → ℝ := fun _ => Real.sqrt (1 - q)
    (∀ τ : Fin (N + 1) → ℤˣ, X_sh τ ⬝ᵥ Y_sh = 0) ∧
    (X_aux ⬝ᵥ Y_aux = 0) ∧
    (∀ τ : Fin (N + 1) → ℤˣ, X_sh τ ⬝ᵥ X_sh τ + X_aux ⬝ᵥ X_aux = 1) ∧
    (Y_sh ⬝ᵥ Y_sh + Y_aux ⬝ᵥ Y_aux = 1) ∧
    (∀ τ₁ τ₂ : Fin (N + 1) → ℤˣ,
      Y_sh ⬝ᵥ Y_sh - X_sh τ₁ ⬝ᵥ X_sh τ₂ =
        q - ((N : ℝ) + 1)⁻¹ * ∑ i, ((τ₁ i : ℤ) : ℝ) * ((τ₂ i : ℤ) : ℝ)) := by
  intro X_sh Y_sh X_aux Y_aux
  have h1q : 0 ≤ 1 - q := sub_nonneg.2 hq.2
  have hL_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsq_inv : ((Real.sqrt (N + 1 : ℕ))⁻¹) ^ 2 = ((N : ℝ) + 1)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ; simp [X_sh, Y_sh, dotProduct]
  · simp [X_aux, Y_aux, dotProduct]
  · intro τ
    simp only [X_sh, X_aux, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    have hsum : (∑ i : Fin (N + 1),
        (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ) *
          ((Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ))) =
        ((Real.sqrt (N + 1 : ℕ))⁻¹) ^ 2 * ((N : ℝ) + 1) := by
      have hterm (i : Fin (N + 1)) :
          (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ) *
            ((Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ)) =
          ((Real.sqrt (N + 1 : ℕ))⁻¹) ^ 2 := by
        have hsq : (((τ i : ℤ) : ℝ)) ^ 2 = 1 := Int.units_cast_sq _
        linear_combination (((Real.sqrt (N + 1 : ℕ))⁻¹) ^ 2) * hsq
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsum, hsq_inv, inv_mul_cancel₀ hL_pos.ne']
  · have hy : Y_sh ⬝ᵥ Y_sh = q := by
      simp [Y_sh, dotProduct, ← sq, Real.sq_sqrt hq.1]
    have hya : Y_aux ⬝ᵥ Y_aux = 1 - q := by
      simp [Y_aux, dotProduct, ← sq, Real.sq_sqrt h1q]
    rw [hy, hya]; ring
  · intro τ₁ τ₂
    have hy : Y_sh ⬝ᵥ Y_sh = q := by
      simp [Y_sh, dotProduct, ← sq, Real.sq_sqrt hq.1]
    have hx : X_sh τ₁ ⬝ᵥ X_sh τ₂ =
        ((N : ℝ) + 1)⁻¹ * ∑ i, ((τ₁ i : ℤ) : ℝ) * ((τ₂ i : ℤ) : ℝ) := by
      simp only [X_sh, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      rw [← hsq_inv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hy, hx]

/-- **The rotation derivative of the two-replica average.** For the field with the coefficients
`cos s` and `sin s` the derivative in the angle is `sin s cos s * z`, and `|z|` is at most a
constant times `𝔼 ⟨(R - q)²⟩`: one factor `R - q` is in the observable, the other one is the
difference of the covariances of the two fields. -/
private theorem exists_hasDerivAt_rotation_abs_le {B D₁ D₂ D₃ : ℝ}
    (hu : SmartPathPotential₂ u B D₁ D₂) (hu₃ : Differentiable ℝ (deriv (deriv u)))
    (hD₃ : ∀ x, |deriv (deriv (deriv u)) x| ≤ D₃) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (s₀ : ℝ) :
    ∃ z, HasDerivAt (fun s => ∫ ω : Ωₑ, ∫ σ : Fin 2 → Xₑ, D[q, Real.cos s, Real.sin s, ω, σ]
        ∂(Measure.pi fun _ : Fin 2 => ν[q, Real.cos s, Real.sin s, ω]) ∂Pₑ)
        (Real.sin s₀ * Real.cos s₀ * z) s₀ ∧
      |z| ≤ 9 * (1 + D₁) ^ 2 * (D₁ + (D₂ + D₁ * D₁)) ^ 2 * Real.exp (8 * B) *
        ∫ g₀ : Fin M → Fin (N + 1) → ℝ, ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ, (R[q, τ 0, τ 1]) ^ 2
          ∂(Measure.pi fun _ : Fin 2 => G[g₀]) ∂(Measure.pi fun _ : Fin M => γ[Fin (N + 1)]) := by
  have (g₀ : Fin M → Fin (N + 1) → ℝ) : IsProbabilityMeasure G[g₀] :=
    isProbabilityMeasure_tilted Integrable.of_finite
  obtain ⟨horth, horth', hvarX, hvarY, hcov⟩ := secondProof_rotation_dotProducts (N := N) hq
  let Xs (τ : Fin (N + 1) → ℤˣ) : Fin (N + 1) ⊕ Unit → ℝ :=
    Sum.elim (fun i => (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ i : ℤ) : ℝ)) 0
  let Ys : Fin (N + 1) ⊕ Unit → ℝ := Sum.elim 0 fun _ => √q
  let Ya : Unit → ℝ := fun _ => √(1 - q)
  let f (a : Fin 2 → Fin (N + 1) → ℤˣ) : ℝ := R[q, a 0, a 1]
  have hS (s : ℝ) (ω : Ωₑ) (x : Xₑ) : Real.cos s * (Xs x.1 ⬝ᵥ (Sum.elim ω.1.2 fun _ => ω.2) +
      (0 : Unit → ℝ) ⬝ᵥ (fun _ => x.2)) + Real.sin s * (Ys ⬝ᵥ (Sum.elim ω.1.2 fun _ => ω.2) +
        Ya ⬝ᵥ (fun _ => x.2)) = S[q, Real.cos s, Real.sin s, ω, x] := by
    simp [Xs, Ys, Ya, dotProduct, Finset.mul_sum, mul_assoc, mul_comm]
  have hT (s : ℝ) := integral_vector_coordinates (M := M) (u := u) (ρ := Fin 2)
    (V := fun w y => u (Real.cos s * (Xs y.1 ⬝ᵥ w + (0 : Unit → ℝ) ⬝ᵥ y.2) +
      Real.sin s * (Ys ⬝ᵥ w + Ya ⬝ᵥ y.2)))
    (V' := fun ω x => u S[q, Real.cos s, Real.sin s, ω, x]) (fun ω x => congrArg u (hS s ω x))
    (F := fun w σ => f (fun r => (σ r).1) * ∏ r, deriv u (Real.cos s * (Xs (σ r).1 ⬝ᵥ w +
      (0 : Unit → ℝ) ⬝ᵥ (σ r).2) + Real.sin s * (Ys ⬝ᵥ w + Ya ⬝ᵥ (σ r).2)))
    (F' := fun ω σ => D[q, Real.cos s, Real.sin s, ω, σ])
    (fun ω σ => by rw [Fin.prod_univ_two, hS s ω (σ 0), hS s ω (σ 1), ← mul_assoc])
    (by
      obtain ⟨-, -, hm, hb⟩ := measurable_and_abs_le_pairAverage (N := N) (M := M) hu.measurable
        (fun x => le_of_abs_le (hu.abs_le x)) hu.abs_deriv_le hq (Real.cos s) (Real.sin s)
      exact Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb))
  have hi (φ : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) : Integrable (fun g₀ : Fin M → Fin (N + 1) → ℝ =>
      ∫ a, φ a ∂(Measure.pi fun _ : Fin 2 => G[g₀])) (Measure.pi fun _ : Fin M =>
        γ[Fin (N + 1)]) := by
    obtain ⟨K, hK⟩ := exists_abs_le_of_finite φ
    exact integrable_integral_pi_tilted (measurable_energy hu.measurable)
      ((measurable_of_finite φ).comp measurable_snd) fun _ => hK
  have hC (g₀ : Fin M → Fin (N + 1) → ℝ) : ∫ a : Fin 2 → Fin (N + 1) → ℤˣ,
      (Ys ⬝ᵥ Ys - Xs (a 0) ⬝ᵥ Xs (a 1)) ^ 2 ∂(Measure.pi fun _ : Fin 2 => G[g₀]) =
        ∫ a, f a ^ 2 ∂(Measure.pi fun _ : Fin 2 => G[g₀]) :=
    integral_congr_ae (ae_of_all _ fun a => by
      simp only [f, Xs, Ys, hcov, ← neg_sub q, neg_sq])
  obtain ⟨z, hz, hzb⟩ := exists_hasDerivAt_integral_integral_gaussian_tilted_rotation_abs_le
    (Measure.pi fun _ : Fin M => γ[Fin (N + 1)]) (fun g₀ => G[g₀]) id measurable_id Xs (fun _ => Ys)
    (fun _ => 0) (fun _ => Ya) (fun m _ => horth m) (fun _ _ => horth')
    (fun m => (hvarX m).trans hvarY.symm) hu.differentiable hu.differentiable_deriv hu.abs_le
    hu.abs_deriv_le hu.abs_deriv₂_le (fun _ : Fin 2 => deriv u) (fun _ => hu.differentiable_deriv)
    (fun _ => hu₃) (fun _ => hu.abs_deriv_le) (fun _ => hu.abs_deriv₂_le) (fun _ => hD₃)
    (f := fun _ => f) (ae_of_all _ fun _ => MemLp.of_discrete) (hi fun a => |f a|)
    (hi fun a => f a ^ 2) (hi _) (fun s => (hT s).1.aestronglyMeasurable) s₀
  refine ⟨z, hz.congr_of_eventuallyEq (.of_forall fun s => (hT s).2), hzb.trans_eq ?_⟩
  simp only [id, hC, Finset.prod_const, Finset.card_univ, Fintype.card_fin, f]
  norm_num

/-- **Talagrand Section 2.4, Eq. (2.91) (first derivative and Gaussian IBP of the second proof's
cavity interpolation `φ(v)`):**
For `v ∈ (0, 1)`, `q ∈ [0, 1]`, and `u` satisfying `SmartPathPotential₂`, define
`φ(v) = 𝔼 log ∫_ξ ⟨exp u(√v S_M(τ) + √(1 - v)(√q z + √(1 - q) ξ))⟩ dγ(ξ)`, where the outer
expectation is over `(g₀, g_M, z)` and `⟨·⟩` is the `M`-constraint quenched Gibbs measure `μ_M g₀`.
Then `φ` is differentiable at `v` with derivative
$$-\frac{1}{2}\,\mathbb{E}\left[
  \int_{(\Sigma_{N+1} \times \mathbb{R})^2}
    (R_{1, 2} - q)\,u'(S_v^1)\,u'(S_v^2)\,
    \mathrm{d}\bigl((\mu_M(g_0) \otimes \gamma).\mathrm{tilted}(u \circ S_v)\bigr)^{\otimes 2}
\right].$$ -/
theorem hasDerivAt_second_proof_interpolation
    {N M : ℕ} {u : ℝ → ℝ} {B D₁ D₂ : ℝ} (hu : SmartPathPotential₂ u B D₁ D₂)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    let γ : Measure ℝ := gaussianReal 0 1
    let P_M := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ
    let P_ext := (P_M.prod (Measure.pi fun _ : Fin (N + 1) => γ)).prod γ
    let μ_M (g₀ : Fin M → Fin (N + 1) → ℝ) :=
      (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
        (fun τ => ∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g₀ k i * ((τ i : ℤ) : ℝ)))
    let S_v (v' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) × ℝ)
        (x : (Fin (N + 1) → ℤˣ) × ℝ) : ℝ :=
      Real.sqrt v' * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.2 i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - v') * (Real.sqrt q * ω.2 + Real.sqrt (1 - q) * x.2)
    HasDerivAt
      (fun v' => ∫ ω, Real.log (∫ x, Real.exp (u (S_v v' ω x)) ∂((μ_M ω.1.1).prod γ)) ∂P_ext)
      (-(1 / 2) * ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × ℝ,
        ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
          deriv u (S_v v ω (σ 0)) * deriv u (S_v v ω (σ 1))
        ∂(Measure.pi fun _ : Fin 2 => ((μ_M ω.1.1).prod γ).tilted (fun x => u (S_v v ω x)))
        ∂P_ext) v := by
  exact (hasDerivAt_interpolation (N := N) (M := M) hu q hv).2.congr_deriv
    (integral_interpolation_deriv_eq hu hq hv)

/-- **Second-derivative bound for `φ(v)` on `(0, 1)` in the second proof of Theorem 2.4.2:**
Under (2.7) and `q ∈ [0, 1]`, the derivative `φ'(v)` of `hasDerivAt_second_proof_interpolation`
(Eq. (2.91)) is differentiable at every `v ∈ (0, 1)` with
`|φ''(v)| ≤ K(D) * ν((R_{1, 2} - q)²)`, where `K(D) ≥ 0` depends only on `D`. -/
theorem exists_hasDerivAt_second_proof_deriv_abs_le (D : ℝ) :
    ∃ K_sec : ℝ, 0 ≤ K_sec ∧
      ∀ (N M : ℕ) {q v : ℝ}, q ∈ Icc (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        let γ : Measure ℝ := gaussianReal 0 1
        let P_M := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ
        let P_ext := (P_M.prod (Measure.pi fun _ : Fin (N + 1) => γ)).prod γ
        let μ_M (g₀ : Fin M → Fin (N + 1) → ℝ) :=
          (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
            (fun τ => ∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g₀ k i * ((τ i : ℤ) : ℝ)))
        let S_v (v' : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) × ℝ)
            (x : (Fin (N + 1) → ℤˣ) × ℝ) : ℝ :=
          Real.sqrt v' * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.2 i * ((x.1 i : ℤ) : ℝ)) +
            Real.sqrt (1 - v') * (Real.sqrt q * ω.2 + Real.sqrt (1 - q) * x.2)
        ∃ d₂,
          HasDerivAt
            (fun v' => -(1 / 2) * ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × ℝ,
              ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
                deriv u (S_v v' ω (σ 0)) * deriv u (S_v v' ω (σ 1))
              ∂(Measure.pi fun _ : Fin 2 => ((μ_M ω.1.1).prod γ).tilted (fun x => u (S_v v' ω x)))
              ∂P_ext)
            d₂ v ∧
          |d₂| ≤ K_sec *
            ∫ g₀, ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ,
              ((((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ)) - q) ^ 2
              ∂(Measure.pi fun _ : Fin 2 => μ_M g₀) ∂P_M := by
  refine ⟨1 / 4 * (9 * (1 + |D|) ^ 2 * (|D| + (|D| + |D| * |D|)) ^ 2 * Real.exp (8 * |D|)),
    by positivity, ?_⟩
  intro N M q v hq hv u hd hb γ P_M P_ext μ_M S_v
  obtain ⟨hu, hu₃, hD₃⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hD : |D| = D := abs_of_nonneg ((abs_nonneg _).trans (hu.abs_le 0))
  obtain ⟨z, hz, hzb⟩ := exists_hasDerivAt_rotation_abs_le (N := N) (M := M) hu hu₃ hD₃ hq
    (Real.arccos √v)
  refine ⟨_, ((hz.comp_arccos_sqrt_of_sin_cos hv.1 hv.2).const_mul
    (-(1 / 2 : ℝ))).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [isOpen_Ioo.mem_nhds hv] with v' hv'
    have hcos : Real.cos (Real.arccos √v') = √v' :=
      Real.cos_arccos (by linarith [Real.sqrt_nonneg v']) (Real.sqrt_le_one.2 hv'.2.le)
    have hsin : Real.sin (Real.arccos √v') = √(1 - v') := by
      rw [Real.sin_arccos, Real.sq_sqrt hv'.1.le]
    simp only [hcos, hsin]
    rfl
  · rw [hD, show -(1 / 2) * (-z / 2) = 1 / 4 * z by ring, abs_mul, abs_of_pos (by norm_num),
      mul_assoc (1 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hzb (by norm_num)

/-- **Continuity and endpoint values of `φ(v)` and `φ'(v)` on `[0, 1]`:**
Under `u` continuous with `|u| ≤ B`, `u'` continuous with `|u'| ≤ D₁`, and `q ∈ [0, 1]`,
1. `φ` is continuous on `[0, 1]`;
2. `φ'` is continuous on `[0, 1]`;
3. `φ(1) = ∫ p, log ∫ τ, exp u(S_M(τ)) d(μ_M p.1) d(P_M × γ_row)`
   (`= (N + 1) (p_{N+1, M+1} - p_{N+1, M})`);
4. `φ(0) = 𝔼_z log 𝔼_ξ exp u(√q z + √(1 - q) ξ)`;
5. `φ'(0) = -(1 / 2) * perceptronRhat u q * ν(R_{1, 2} - q)`. -/
lemma secondProof_continuity_and_endpoints
    {N M : ℕ} {u : ℝ → ℝ} (hu : Continuous u) (hu' : Continuous (deriv u))
    {B D₁ : ℝ} (hB : ∀ x, |u x| ≤ B) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    let γ : Measure ℝ := gaussianReal 0 1
    let P_M := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ
    let γ_row := Measure.pi fun _ : Fin (N + 1) => γ
    let P_ext := (P_M.prod γ_row).prod γ
    let μ_M (g₀ : Fin M → Fin (N + 1) → ℝ) :=
      (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
        (fun τ => ∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g₀ k i * ((τ i : ℤ) : ℝ)))
    let S_v (v : ℝ) (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) × ℝ)
        (x : (Fin (N + 1) → ℤˣ) × ℝ) : ℝ :=
      Real.sqrt v * ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.2 i * ((x.1 i : ℤ) : ℝ)) +
        Real.sqrt (1 - v) * (Real.sqrt q * ω.2 + Real.sqrt (1 - q) * x.2)
    let φ (v : ℝ) : ℝ :=
      ∫ ω, Real.log (∫ x, Real.exp (u (S_v v ω x)) ∂((μ_M ω.1.1).prod γ)) ∂P_ext
    let φ' (v : ℝ) : ℝ :=
      -(1 / 2) * ∫ ω, ∫ σ : Fin 2 → (Fin (N + 1) → ℤˣ) × ℝ,
        ((((N : ℝ) + 1)⁻¹ * ∑ i, (((σ 0).1 i : ℤ) : ℝ) * (((σ 1).1 i : ℤ) : ℝ)) - q) *
          deriv u (S_v v ω (σ 0)) * deriv u (S_v v ω (σ 1))
        ∂(Measure.pi fun _ : Fin 2 => ((μ_M ω.1.1).prod γ).tilted (fun x => u (S_v v ω x)))
        ∂P_ext
    ContinuousOn φ (Icc 0 1) ∧
    ContinuousOn φ' (Icc 0 1) ∧
    φ 1 = (∫ p : (Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ),
      Real.log (∫ τ : Fin (N + 1) → ℤˣ,
        Real.exp (u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, p.2 i * ((τ i : ℤ) : ℝ)))
        ∂(μ_M p.1)) ∂(P_M.prod γ_row)) ∧
    φ 0 = (∫ z : ℝ, Real.log (∫ ξ : ℝ,
      Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂γ) ∂γ) ∧
    φ' 0 = -(1 / 2) * perceptronRhat u q *
      ∫ g₀, ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ)) - q)
        ∂(Measure.pi fun _ : Fin 2 => μ_M g₀) ∂P_M := by
  intro γ P_M γ_row P_ext μ_M S_v φ φ'
  have (g₀ : Fin M → Fin (N + 1) → ℝ) : IsProbabilityMeasure (μ_M g₀) :=
    isProbabilityMeasure_tilted Integrable.of_finite
  have hB_le (x) : u x ≤ B := le_of_abs_le (hB x)
  refine ⟨continuousOn_interpolation hu hB q, continuousOn_const.mul
    (continuousOn_interpolation_deriv hu hu' hB_le hD₁ hq), ?_, ?_,
    (congrArg _ (interpolation_deriv_zero hu.measurable hB_le q)).trans (mul_assoc _ _ _).symm⟩
  · have hpt (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) × ℝ) :
        ∫ x, Real.exp (u (S_v 1 ω x)) ∂((μ_M ω.1.1).prod γ) = ∫ τ, Real.exp
          (u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, ω.1.2 i * ((τ i : ℤ) : ℝ))) ∂μ_M ω.1.1 := by
      rw [← integral_prod_fun_fst_of_isProbabilityMeasure (μ_M ω.1.1) γ]
      simp [S_v]
    simp only [φ, hpt]
    exact integral_prod_fun_fst_of_isProbabilityMeasure (P_M.prod γ_row) γ fun p => Real.log
      (∫ τ, Real.exp (u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, p.2 i * ((τ i : ℤ) : ℝ))) ∂μ_M p.1)
  · have hpt (ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) × ℝ) :
        ∫ x, Real.exp (u (S_v 0 ω x)) ∂((μ_M ω.1.1).prod γ) =
          ∫ ξ, Real.exp (u (√q * ω.2 + √(1 - q) * ξ)) ∂γ := by
      rw [← integral_prod_fun_snd_of_isProbabilityMeasure (μ_M ω.1.1) γ]
      simp [S_v]
    simp only [φ, hpt]
    exact integral_prod_fun_snd_of_isProbabilityMeasure (P_M.prod γ_row) γ fun z => Real.log
      (∫ ξ, Real.exp (u (√q * z + √(1 - q) * ξ)) ∂γ)

/-- The Taylor bound for the interpolation, in terms of the pressures. -/
private theorem abs_increment_le {L p₁ p₀ J I r B K Q : ℝ} (hL : 0 < L) (h : p₁ - p₀ = L⁻¹ * J)
    (hT : ‖J - I - -(1 / 2) * r * B‖ ≤ K * Q / 2) :
    |p₁ - p₀ - L⁻¹ * I + r / (2 * L) * B| ≤ K / (2 * L) * Q := by
  have h1 : p₁ - p₀ - L⁻¹ * I + r / (2 * L) * B = L⁻¹ * (J - I - -(1 / 2) * r * B) := by
    rw [h]
    field_simp
    ring
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hL)]
  exact (mul_le_mul_of_nonneg_left hT (inv_pos.2 hL).le).trans_eq (by field_simp)

/-- **Unconditional discrete pressure increment bound (combining Eqs. (2.90)–(2.92) without the
Chapter 9 centered-overlap input):**
Under (2.7) and `q ∈ [0, 1]`,
$$\left|p_{N+1, M+1}(u) - p_{N+1, M}(u) -
    \frac{1}{N + 1}\,\mathbb{E}\log\mathbb{E}_\xi \exp u(\sqrt{q}\,z + \sqrt{1 - q}\,\xi) +
    \frac{\widehat{r}(q)}{2 (N + 1)}\,\nu(R_{1, 2} - q)\right|
  \le \frac{K_{\mathrm{sec}}(D)}{2 (N + 1)}\,\nu\bigl((R_{1, 2} - q)^2\bigr).$$
Neither the fixed-point equations (2.68) nor the Chapter 9 centered-overlap estimate is assumed. -/
theorem exists_abs_perceptron_pressure_succ_sub_add_le (D : ℝ) :
    ∃ K_sec : ℝ, 0 ≤ K_sec ∧
      ∀ (N M : ℕ) {q : ℝ}, q ∈ Icc (0 : ℝ) 1 →
        ∀ {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        let γ : Measure ℝ := gaussianReal 0 1
        let P_M := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ
        let P_M1 := Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => γ
        let μ_M (g₀ : Fin M → Fin (N + 1) → ℝ) :=
          (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
            (fun τ => ∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g₀ k i * ((τ i : ℤ) : ℝ)))
        let p_M1 : ℝ := ((N : ℝ) + 1)⁻¹ * ∫ g : Fin (M + 1) → Fin (N + 1) → ℝ,
          Real.log (∑ τ : Fin (N + 1) → ℤˣ,
            Real.exp (∑ k : Fin (M + 1),
              u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ)))) ∂P_M1
        let p_M : ℝ := ((N : ℝ) + 1)⁻¹ * ∫ g₀ : Fin M → Fin (N + 1) → ℝ,
          Real.log (∑ τ : Fin (N + 1) → ℤˣ,
            Real.exp (∑ k : Fin M,
              u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g₀ k i * ((τ i : ℤ) : ℝ)))) ∂P_M
        |p_M1 - p_M -
            ((N : ℝ) + 1)⁻¹ * (∫ z : ℝ, Real.log (∫ ξ : ℝ,
              Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂γ) ∂γ) +
            (perceptronRhat u q / (2 * ((N : ℝ) + 1))) *
              ∫ g₀, ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ,
                ((((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ)) - q)
                ∂(Measure.pi fun _ : Fin 2 => μ_M g₀) ∂P_M| ≤
          (K_sec / (2 * ((N : ℝ) + 1))) *
            ∫ g₀, ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ,
              ((((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ)) - q) ^ 2
              ∂(Measure.pi fun _ : Fin 2 => μ_M g₀) ∂P_M := by
  obtain ⟨K_sec, hKsec0, h_sec⟩ := exists_hasDerivAt_second_proof_deriv_abs_le D
  refine ⟨K_sec, hKsec0, ?_⟩
  intro N M q hq u hd hb γ P_M P_M1 μ_M p_M1 p_M
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hui : Integrable u γ :=
    Integrable.of_bound hu.measurable.aestronglyMeasurable |D|
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact (hu.abs_le x).trans (le_abs_self D))
  have h290 := perceptron_pressure_succ_sub_eq (N := N) (M := M) hu.measurable hui
  dsimp only at h290
  obtain ⟨hφ_c, hφ'_c, hφ1, hφ0, hφ'0⟩ :=
    secondProof_continuity_and_endpoints (N := N) (M := M)
      hu.differentiable.continuous hu.differentiable_deriv.continuous
      hu.abs_le hu.abs_deriv_le hq
  dsimp only at hφ1 hφ0 hφ'0
  have htay := norm_sub_sub_deriv_zero_le_half_of_Ioo hφ_c hφ'_c
    (fun v hv => hasDerivAt_second_proof_interpolation (N := N) (M := M) hu hq hv)
    (fun v hv => h_sec N M hq hv hd hb)
  rw [hφ1, hφ0, hφ'0] at htay
  exact abs_increment_le (by positivity) h290 htay

/-- **Conditional Eq. (2.93) (discrete increment rate `O((N + 1)⁻²)` under the Chapter 9
centered-overlap hypothesis):**
Given `D`, there exist `K, C ≥ 0` such that under (2.7), `(M / (N + 1)) * K ≤ 1`, `(q, r)` solving
(2.68) at load `M / (N + 1)`, and the explicit Chapter 9 centered-overlap hypothesis
`|ν(R_{1, 2} - q)| ≤ K_bias / (N + 1)` (`K_bias ≥ 0`),
$$\left|p_{N+1, M+1}(u) - p_{N+1, M}(u) -
    \frac{1}{N + 1}\,\mathbb{E}\log\mathbb{E}_\xi \exp u(\sqrt{q}\,z + \sqrt{1 - q}\,\xi)\right|
  \le \frac{C + (D^2 / 2)\,K_{\mathrm{bias}}}{(N + 1)^2}.$$
Note: the centered-overlap bound `|ν(R_{1, 2} - q)| ≤ K_bias / (N + 1)` is deferred by Talagrand to
Chapter 9 and is therefore taken as an explicit hypothesis of Eq. (2.93) alone. -/
theorem abs_perceptron_pressure_succ_sub_le_of_centered_overlap (D : ℝ) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧
      ∀ (N M : ℕ) {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∀ {K_bias : ℝ},
        (let γ : Measure ℝ := gaussianReal 0 1
          let P_M := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ
          let μ_M (g₀ : Fin M → Fin (N + 1) → ℝ) :=
            (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
              (fun τ => ∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g₀ k i * ((τ i : ℤ) : ℝ)))
          |∫ g₀, ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ,
              ((((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ)) - q)
              ∂(Measure.pi fun _ : Fin 2 => μ_M g₀) ∂P_M| ≤
            K_bias / ((N : ℝ) + 1)) →
        let γ : Measure ℝ := gaussianReal 0 1
        let P_M := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ
        let P_M1 := Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => γ
        let p_M1 : ℝ := ((N : ℝ) + 1)⁻¹ * ∫ g : Fin (M + 1) → Fin (N + 1) → ℝ,
          Real.log (∑ τ : Fin (N + 1) → ℤˣ,
            Real.exp (∑ k : Fin (M + 1),
              u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ)))) ∂P_M1
        let p_M : ℝ := ((N : ℝ) + 1)⁻¹ * ∫ g₀ : Fin M → Fin (N + 1) → ℝ,
          Real.log (∑ τ : Fin (N + 1) → ℤˣ,
            Real.exp (∑ k : Fin M,
              u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g₀ k i * ((τ i : ℤ) : ℝ)))) ∂P_M
        |p_M1 - p_M -
            ((N : ℝ) + 1)⁻¹ * (∫ z : ℝ, Real.log (∫ ξ : ℝ,
              Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂γ) ∂γ)| ≤
          (C + (D ^ 2 / 2) * K_bias) / ((N : ℝ) + 1) ^ 2 := by
  obtain ⟨K_sec, hKsec0, h_inc⟩ := exists_abs_perceptron_pressure_succ_sub_add_le D
  obtain ⟨K_ov, L_ov, hKov0, hLov0, h_ov⟩ := integral_perceptron_overlap_sub_sq_le D
  refine ⟨K_ov, (K_sec / 2) * L_ov, hKov0, by positivity, ?_⟩
  intro N M u hd hb hα q r hq hr K_bias hbias γ P_M P_M1 p_M1 p_M
  obtain ⟨hu, -, -⟩ := smartPathPotential_two_of_iteratedDeriv hd hb
  have hq_mem : q ∈ Icc (0 : ℝ) 1 := by rw [hq]; exact integral_tanh_sq_sqrt_mem_Icc r
  have hrhat_mem : perceptronRhat u q ∈ Icc (0 : ℝ) (|D| ^ 2) :=
    rhat_mem_Icc hu.abs_deriv_le_abs q
      (fun z => integrable_exp_comp_sqrt_mul_add_sqrt_one_sub_mul hu.measurable hu.le_abs q z)
  have hrhat_le : perceptronRhat u q ≤ D ^ 2 := by simpa only [sq_abs] using hrhat_mem.2
  have h1 := h_inc N M hq_mem hd hb
  have h2 := h_ov N M hd hb hα hq hr
  dsimp only at h1 h2 hbias
  let μ_M (g₀ : Fin M → Fin (N + 1) → ℝ) :=
    (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
      (fun τ => ∑ k : Fin M, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g₀ k i * ((τ i : ℤ) : ℝ)))
  let B_ov : ℝ := ∫ g₀, ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ,
    ((((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ)) - q)
    ∂(Measure.pi fun _ : Fin 2 => μ_M g₀) ∂P_M
  let Q_ov : ℝ := ∫ g₀, ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ,
    ((((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ)) - q) ^ 2
    ∂(Measure.pi fun _ : Fin 2 => μ_M g₀) ∂P_M
  let Δ : ℝ := p_M1 - p_M -
    ((N : ℝ) + 1)⁻¹ * (∫ z : ℝ, Real.log (∫ ξ : ℝ,
      Real.exp (u (Real.sqrt q * z + Real.sqrt (1 - q) * ξ)) ∂γ) ∂γ)
  have h_tri : |Δ| ≤ |Δ + (perceptronRhat u q / (2 * ((N : ℝ) + 1))) * B_ov| +
      |(perceptronRhat u q / (2 * ((N : ℝ) + 1))) * B_ov| := by
    simpa only [add_sub_cancel_right] using
      abs_sub (Δ + (perceptronRhat u q / (2 * ((N : ℝ) + 1))) * B_ov)
        ((perceptronRhat u q / (2 * ((N : ℝ) + 1))) * B_ov)
  have h_part1 : |Δ + (perceptronRhat u q / (2 * ((N : ℝ) + 1))) * B_ov| ≤
      ((K_sec / 2) * L_ov) / ((N : ℝ) + 1) ^ 2 := by
    calc |Δ + (perceptronRhat u q / (2 * ((N : ℝ) + 1))) * B_ov|
        ≤ (K_sec / (2 * ((N : ℝ) + 1))) * Q_ov := h1
      _ ≤ (K_sec / (2 * ((N : ℝ) + 1))) * (L_ov / ((N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((K_sec / 2) * L_ov) / ((N : ℝ) + 1) ^ 2 := by field_simp
  have h_part2 : |(perceptronRhat u q / (2 * ((N : ℝ) + 1))) * B_ov| ≤
      ((D ^ 2 / 2) * K_bias) / ((N : ℝ) + 1) ^ 2 := by
    rw [abs_mul, abs_div, abs_of_nonneg hrhat_mem.1, abs_of_pos (by positivity)]
    calc (perceptronRhat u q / (2 * ((N : ℝ) + 1))) * |B_ov|
        ≤ (D ^ 2 / (2 * ((N : ℝ) + 1))) * (K_bias / ((N : ℝ) + 1)) :=
          mul_le_mul (div_le_div_of_nonneg_right hrhat_le (by positivity)) hbias
            (abs_nonneg _) (by positivity)
      _ = ((D ^ 2 / 2) * K_bias) / ((N : ℝ) + 1) ^ 2 := by field_simp
  calc |Δ| ≤ ((K_sec / 2) * L_ov) / ((N : ℝ) + 1) ^ 2 +
          ((D ^ 2 / 2) * K_bias) / ((N : ℝ) + 1) ^ 2 :=
        h_tri.trans (add_le_add h_part1 h_part2)
    _ = ((K_sec / 2) * L_ov + (D ^ 2 / 2) * K_bias) / ((N : ℝ) + 1) ^ 2 :=
        (add_div _ _ _).symm

/-- Without constraints the pressure is `log 2`. -/
private theorem perceptron_pressure_no_constraint (u : ℝ → ℝ) (N : ℕ) :
    ((N : ℝ) + 1)⁻¹ * ∫ g : Fin 0 → Fin (N + 1) → ℝ, Real.log (∑ τ : Fin (N + 1) → ℤˣ,
      Real.exp (∑ k : Fin 0, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))))
      ∂(Measure.pi fun _ : Fin 0 => γ[Fin (N + 1)]) = Real.log 2 := by
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Real.exp_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Nat.cast_pow, Nat.cast_two, Real.log_pow, integral_const, probReal_univ, one_smul]
  push_cast
  field_simp

/-- **Summation step completing the second proof of Theorem 2.4.2 (conditional on the Chapter 9
centered-overlap hypothesis):**
Combining Eq. (2.93) (`abs_perceptron_pressure_succ_sub_le_of_centered_overlap`) with the `F''`
Taylor bound (`exists_branch_taylor_perceptronRSFunctional_le`) and summing over `m < M` via
`p_{N+1, 0}(u) = log 2 = F(0, 0, 0)` yields the sharper `O(α / (N + 1))` rate claimed at the end
of Talagrand's second proof:
$$|p_{N+1, M}(u) - F(\alpha, r, q)| \le
  \frac{M}{(N + 1)^2}\,\bigl(C + \tfrac{1}{2}\,D^4 + \tfrac{1}{2}\,D^2 K_{\mathrm{bias}}\bigr)
  = \frac{\alpha}{N + 1}\,\bigl(C + \tfrac{1}{2}\,D^4 + \tfrac{1}{2}\,D^2 K_{\mathrm{bias}}\bigr).$$
Notice that the unconditional Theorem 2.4.2 (`abs_perceptron_pressure_sub_rs_free_energy_le`) does
not need `hbias`; this conditional theorem formalizes the final deduction of the second proof from
the Chapter 9 input `hbias`. -/
theorem abs_perceptron_pressure_sub_rs_le_of_centered_overlap (D : ℝ) :
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧
      ∀ (N M : ℕ) {u : ℝ → ℝ},
        (∀ j < 3, Differentiable ℝ (iteratedDeriv j u)) →
        (∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) →
        (M : ℝ) / ((N : ℝ) + 1) * K ≤ 1 →
        ∀ {q r : ℝ},
        q = ∫ z : ℝ, Real.tanh (z * Real.sqrt r) ^ 2 ∂gaussianReal 0 1 →
        r = ((M : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u q →
        ∀ {K_bias : ℝ}, 0 ≤ K_bias →
        (∀ (m : ℕ), m < M →
          ∀ {qm rm : ℝ},
            qm = (∫ z : ℝ, Real.tanh (z * Real.sqrt rm) ^ 2 ∂gaussianReal 0 1) →
            rm = ((m : ℝ) / ((N : ℝ) + 1)) * perceptronRhat u qm →
            let γ : Measure ℝ := gaussianReal 0 1
            let P_m := Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin (N + 1) => γ
            let μ_m (g₀ : Fin m → Fin (N + 1) → ℝ) :=
              (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted fun τ =>
                ∑ k : Fin m, u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g₀ k i * ((τ i : ℤ) : ℝ))
            |∫ g₀, ∫ τ : Fin 2 → Fin (N + 1) → ℤˣ,
                ((((N : ℝ) + 1)⁻¹ * ∑ i, ((τ 0 i : ℤ) : ℝ) * ((τ 1 i : ℤ) : ℝ)) - qm)
                ∂(Measure.pi fun _ : Fin 2 => μ_m g₀) ∂P_m| ≤
              K_bias / ((N : ℝ) + 1)) →
        let γ : Measure ℝ := gaussianReal 0 1
        let P_M := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ
        let α : ℝ := (M : ℝ) / ((N : ℝ) + 1)
        let p_M : ℝ := ((N : ℝ) + 1)⁻¹ * ∫ g : Fin M → Fin (N + 1) → ℝ,
          Real.log (∑ τ : Fin (N + 1) → ℤˣ,
            Real.exp (∑ k : Fin M,
              u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ)))) ∂P_M
        |p_M - perceptronRSFunctional u α r q| ≤
          (α / ((N : ℝ) + 1)) * (C + (D ^ 2 / 2) * K_bias) := by
  obtain ⟨K_inc, C_inc, hKinc0, hCinc0, h_inc⟩ :=
    abs_perceptron_pressure_succ_sub_le_of_centered_overlap D
  obtain ⟨K_br, hKbr_pos, h_br⟩ := exists_branch_taylor_perceptronRSFunctional_le D
  obtain ⟨K_uniq, hKuniq0, h_uniq⟩ := exists_unique_rs_fixed_point D
  let K : ℝ := max (max K_inc K_br) (max K_uniq 1)
  let C : ℝ := C_inc + D ^ 4 / 2
  refine ⟨K, C, by positivity, by positivity, ?_⟩
  intro N M u hd hb hα q r hq hr K_bias hKbias0 hbias γ P_M α p_M
  obtain ⟨q_br, r_br, hspec_br, -, htay_br⟩ := h_br hd hb
  have hL_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hK_ge_br : K_br ≤ K := (le_max_right K_inc K_br).trans (le_max_left _ _)
  have hK_ge_inc : K_inc ≤ K := (le_max_left K_inc K_br).trans (le_max_left _ _)
  have hK_ge_uniq : K_uniq ≤ K := (le_max_left K_uniq 1).trans (le_max_right _ _)
  let p_seq (m : ℕ) : ℝ := ((N : ℝ) + 1)⁻¹ * ∫ g : Fin m → Fin (N + 1) → ℝ,
    Real.log (∑ τ : Fin (N + 1) → ℤˣ,
      Real.exp (∑ k : Fin m,
        u ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))))
    ∂(Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin (N + 1) => γ)
  let F_seq (m : ℕ) : ℝ :=
    perceptronRSFunctional u ((m : ℝ) / ((N : ℝ) + 1))
      (r_br ((m : ℝ) / ((N : ℝ) + 1))) (q_br ((m : ℝ) / ((N : ℝ) + 1)))
  -- Base case `m = 0`: `p_seq 0 = log 2` and `F_seq 0 = log 2`.
  have hp0_eq : p_seq 0 = Real.log 2 := perceptron_pressure_no_constraint u N
  have hF0_eq : F_seq 0 = Real.log 2 := by
    dsimp only [F_seq]
    rw [Nat.cast_zero, zero_div]
    have hspec0 := hspec_br 0 le_rfl (by simp)
    have hr0 : r_br 0 = 0 := by rw [hspec0.2, zero_mul]
    have hq0 : q_br 0 = 0 := by rw [hspec0.1, hr0, Real.sqrt_zero]; simp
    rw [hr0, hq0, perceptronRSFunctional_eq_log_two_add]
    simp [Real.sqrt_zero]
  -- Uniqueness at `m = M` identifies `(q, r)` with `(q_br α, r_br α)`:
  have huniq_M := h_uniq hd hb hα0 ((mul_le_mul_of_nonneg_left hK_ge_uniq hα0).trans hα)
  have hqr_eq : (q, r) = (q_br α, r_br α) := by
    obtain ⟨p₀, hp₀, huniq⟩ := huniq_M
    have h1 : (q, r) = p₀ := huniq (q, r) ⟨hq, hr⟩
    have h2 : (q_br α, r_br α) = p₀ :=
      huniq (q_br α, r_br α) (hspec_br α hα0 ((mul_le_mul_of_nonneg_left hK_ge_br hα0).trans hα))
    exact h1.trans h2.symm
  have hFM_eq : F_seq M = perceptronRSFunctional u α r q := by
    have hq_eq : q = q_br α := congrArg Prod.fst hqr_eq
    have hr_eq : r = r_br α := congrArg Prod.snd hqr_eq
    dsimp only [F_seq, α] at hq_eq hr_eq ⊢
    rw [← hq_eq, ← hr_eq]
  -- Step bound for each `m < M`:
  have hstep (m : ℕ) (hm : m < M) :
      |(p_seq (m + 1) - F_seq (m + 1)) - (p_seq m - F_seq m)| ≤
        (C + (D ^ 2 / 2) * K_bias) / ((N : ℝ) + 1) ^ 2 := by
    let am : ℝ := (m : ℝ) / ((N : ℝ) + 1)
    let bm : ℝ := ((m + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)
    have ham0 : 0 ≤ am := by dsimp only [am]; positivity
    have hbm0 : 0 ≤ bm := by dsimp only [bm]; positivity
    have hbm_le_α : bm ≤ α := by
      dsimp only [bm, α]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hm) hL_pos.le
    have ham_le_α : am ≤ α := by
      dsimp only [am, α]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hm.le) hL_pos.le
    have hamK_br : am * K_br ≤ 1 :=
      (mul_le_mul ham_le_α hK_ge_br (by positivity) hα0).trans hα
    have hbmK_br : bm * K_br ≤ 1 :=
      (mul_le_mul hbm_le_α hK_ge_br (by positivity) hα0).trans hα
    have hamK_inc : am * K_inc ≤ 1 :=
      (mul_le_mul ham_le_α hK_ge_inc (by positivity) hα0).trans hα
    obtain ⟨hqm, hrm⟩ := hspec_br am ham0 hamK_br
    have hbias_m := hbias m hm hqm hrm
    have hp_step := h_inc N m hd hb hamK_inc hqm hrm hbias_m
    have hF_step := htay_br am bm ham0 hamK_br hbm0 hbmK_br
    have hbm_sub_am : bm - am = ((N : ℝ) + 1)⁻¹ := by
      dsimp only [bm, am]; push_cast; field_simp; ring
    rw [hbm_sub_am] at hF_step
    let I_m : ℝ := ((N : ℝ) + 1)⁻¹ * ∫ z : ℝ, Real.log (∫ ξ : ℝ,
      Real.exp (u (Real.sqrt (q_br am) * z + Real.sqrt (1 - q_br am) * ξ)) ∂γ) ∂γ
    have hrew : (p_seq (m + 1) - F_seq (m + 1)) - (p_seq m - F_seq m) =
        (p_seq (m + 1) - p_seq m - I_m) - (F_seq (m + 1) - F_seq m - I_m) := by ring
    rw [hrew]
    refine (abs_sub _ _).trans ?_
    calc |p_seq (m + 1) - p_seq m - I_m| + |F_seq (m + 1) - F_seq m - I_m|
        ≤ (C_inc + (D ^ 2 / 2) * K_bias) / ((N : ℝ) + 1) ^ 2 +
            (D ^ 4 / 2) * (((N : ℝ) + 1)⁻¹) ^ 2 :=
          add_le_add hp_step hF_step
      _ = (C + (D ^ 2 / 2) * K_bias) / ((N : ℝ) + 1) ^ 2 := by
          dsimp only [C]; rw [inv_pow]; field_simp; ring
  -- Telescope over `m ∈ Finset.range M`:
  let δ (m : ℕ) : ℝ := p_seq m - F_seq m
  have hδ0 : δ 0 = 0 := by dsimp only [δ]; rw [hp0_eq, hF0_eq, sub_self]
  have htel : δ M - δ 0 = ∑ m ∈ Finset.range M, (δ (m + 1) - δ m) :=
    (Finset.sum_range_sub δ M).symm
  rw [hδ0, sub_zero] at htel
  have hδM : δ M = p_M - perceptronRSFunctional u α r q := by
    dsimp only [δ, p_seq, p_M, P_M]; rw [hFM_eq]
  rw [← hδM, htel]
  calc |∑ m ∈ Finset.range M, (δ (m + 1) - δ m)|
      ≤ ∑ m ∈ Finset.range M, |δ (m + 1) - δ m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.range M, (C + (D ^ 2 / 2) * K_bias) / ((N : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum fun m hm => hstep m (Finset.mem_range.1 hm)
    _ = (M : ℝ) * ((C + (D ^ 2 / 2) * K_bias) / ((N : ℝ) + 1) ^ 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (α / ((N : ℝ) + 1)) * (C + (D ^ 2 / 2) * K_bias) := by
        dsimp only [α]; field_simp

end SecondProofIncrement

end SpinGlasses
