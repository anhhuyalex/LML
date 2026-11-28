/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSnoc
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogSmoothing

public import LeanMachineLearning.ForMathlib.Probability.GibbsLogPartitionConfined
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityTails
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityDerivative

/-!
# Adding a constraint to the Shcherbina--Tirozzi partition function

Confinement gives integrability of the quenched log partition function. The change after adding
one constraint can then be written as an average of the logarithm of a Gibbs expectation.
The log-partition path has a Gaussian endpoint and a fresh-row endpoint. Its replica averages
can be written in the disorder coordinates used for the auxiliary cavity bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal

namespace SpinGlasses

local notation "Dis[" N ", " M "]" =>
  ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ))

local notation "law[" N ", " M "]" =>
  Measure.prod
    (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)

local notation "ℝ^" n:arg => EuclideanSpace ℝ (Fin n)

/-- The two confinement coefficients for the original model have polynomial moments.
This supplies the domination for the quenched log normalizer and the cavity path. -/
private theorem exists_shcherbinaTirozziHamiltonian_confinement_moments {N M : ℕ} (κ h : ℝ)
    {D : ℝ} {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0) (hu : Differentiable ℝ u)
    (hD : ∀ x, |deriv u x| ≤ D) :
    ∃ B c : Dis[N, M] → ℝ, Measurable B ∧ Measurable c ∧
      (∀ d, 0 ≤ B d) ∧ (∀ d, 0 ≤ c d) ∧
      (∀ k : ℕ, Integrable (fun d => (1 + B d + c d) ^ k) law[N, M]) ∧
      (∀ d σ, -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ ≤
        B d * ‖σ‖ - κ * ‖σ‖ ^ 2) ∧
      ∀ d σ, ‖σ‖ ≤ 1 → -c d ≤ -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ := by
  let B (d : Dis[N, M]) : ℝ := |h| * ∑ i, |d.2 i|
  let c (d : Dis[N, M]) : ℝ := |κ| + B d + ∑ k, (|u 0| + D * ∑ i, |d.1 k i|)
  have hB_m : Measurable B := by fun_prop
  have hc_m : Measurable c := by fun_prop
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  have hB (d : Dis[N, M]) : 0 ≤ B d := by dsimp [B]; positivity
  have hc (d : Dis[N, M]) : 0 ≤ c d := by dsimp [c, B]; positivity
  refine ⟨B, c, hB_m, hc_m, hB, hc, ?_, ?_, ?_⟩
  · intro k
    let P : Measure Dis[N, M] := law[N, M]
    let P' := (gaussianReal 0 0).prod P
    have hp : MeasurePreserving Prod.snd P' P := measurePreserving_snd
    have hm : Measurable (fun d : Dis[N, M] => (1 + B d + c d) ^ k) :=
      ((measurable_const.add hB_m).add hc_m).pow_const k
    refine (hp.integrable_comp hm.aestronglyMeasurable).1 ?_
    let C : ℝ := 1 + |κ| + (2 * |h| + 2) + (M * |u 0| + D)
    refine integrable_of_abs_le_cavity_disorder_pow (N := N) (M := M) 0
      (hm.comp measurable_snd) (d := k) (K := C ^ k) fun d => ?_
    have hbd := one_add_cavity_confinement_le (N := N) (M := M)
      κ h (r := 0) (rBar := 0) le_rfl u hD0 d
    have hle : 1 + B d.2 + c d.2 ≤
        C * (1 + |d.1| + (∑ k, ∑ i, |d.2.1 k i|) + ∑ i, |d.2.2 i|) := by
      simp only [sub_self, zero_div, add_zero] at hbd
      dsimp only [B, c]
      linarith [abs_nonneg d.1]
    change |(1 + B d.2 + c d.2) ^ k| ≤ _
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 + B d.2 + c d.2) ^ k), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hle k
  · intro d σ
    simpa only [B, shcherbinaTirozziCavityHamiltonian_one, abs_zero, add_zero] using
      neg_shcherbinaTirozziCavityHamiltonian_le κ h 0 (r := 0) (rBar := 0) (t := 1)
        le_rfl zero_le_one le_rfl hu0 d.1 d.2 σ
  · intro d σ hσ
    simpa only [c, B, shcherbinaTirozziCavityHamiltonian_one, abs_zero, add_zero, sub_self,
      zero_div] using le_neg_shcherbinaTirozziCavityHamiltonian_of_norm_le_one
        κ h 0 (r := 0) (rBar := 0) (t := 1) le_rfl zero_le_one le_rfl hu hD d.1 d.2 hσ

/-- Integrability of the quenched logarithm of the partition function in (3.131). -/
theorem integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian {N M : ℕ} {κ h D : ℝ}
    (hκ : 0 < κ) {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0) (hu : Differentiable ℝ u)
    (hD : ∀ x, |deriv u x| ≤ D) :
    Integrable (fun d : Dis[N, M] =>
      Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)))
      law[N, M] := by
  obtain ⟨B, c, hBm, hcm, hB, hc, hmom, hupp, hlow⟩ :=
    exists_shcherbinaTirozziHamiltonian_confinement_moments (N := N) (M := M) κ h hu0 hu hD
  refine integrable_log_integral_exp_of_confining volume hκ ?_ ?_
    (measurable_shcherbinaTirozziHamiltonian κ h hu.continuous.measurable).neg hupp hlow
  · exact (hmom 2).mono' (hBm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun d => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hB d) (by linarith [hc d]) 2)
  · exact (hmom 1).mono' hcm.aestronglyMeasurable (ae_of_all _ fun d => by
      rw [pow_one, Real.norm_of_nonneg (hc d)]
      linarith [hB d])


/-- Adding one constraint changes the log partition function by the log of its old Gibbs
average, before averaging over the disorder. -/
theorem log_integral_exp_neg_shcherbinaTirozziHamiltonian_succ_sub {N M : ℕ} {κ h : ℝ}
    (hκ : 0 < κ) {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0)
    (g : Fin (M + 1) → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) :
    let e₀ : ℝ^(N + 1) → ℝ := fun σ =>
      -shcherbinaTirozziHamiltonian κ h u (fun j => g j.castSucc) g₀ σ
    let A : ℝ^(N + 1) → ℝ := fun σ =>
      u ((Real.sqrt (N + 1))⁻¹ * ∑ i, g (Fin.last M) i * σ i)
    Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ)) -
        Real.log (∫ σ, Real.exp (e₀ σ)) =
      Real.log (∫ σ, Real.exp (A σ) ∂((volume : Measure (ℝ^(N + 1))).tilted e₀)) := by
  intro e₀ A
  have he (σ : ℝ^(N + 1)) : -shcherbinaTirozziHamiltonian κ h u g g₀ σ = e₀ σ + A σ := by
    dsimp only [A]
    rw [Fin.sum_univ_castSucc (fun i => g (Fin.last M) i * σ i)]
    simpa only [shcherbinaTirozziCavityHamiltonian_one, e₀, Real.sqrt_one, one_mul] using
      neg_shcherbinaTirozziCavityHamiltonian_succ κ h 0 0 1 0 u g g₀ σ
  have h₀ : 0 < ∫ σ, Real.exp (e₀ σ) :=
    integral_exp_pos (integrable_exp_neg_shcherbinaTirozziHamiltonian hκ hu hu0 _ _)
  have h₁ : 0 < ∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ) :=
    integral_exp_pos (integrable_exp_neg_shcherbinaTirozziHamiltonian hκ hu hu0 g g₀)
  rw [integral_tilted_eq_div]
  have hZ : (∫ σ, Real.exp (A σ) * Real.exp (e₀ σ)) =
      ∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u g g₀ σ) := by
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    change Real.exp (A σ) * Real.exp (e₀ σ) = _
    rw [mul_comm, ← Real.exp_add, ← he]
  rw [hZ, Real.log_div h₁.ne' h₀.ne']

/-- The unnormalized quenched free-energy increment after adding a single fresh Gaussian
constraint. Divide the equality by the number of spins for (3.131). -/
theorem integral_log_integral_exp_neg_shcherbinaTirozziHamiltonian_succ_sub {N M : ℕ}
    {κ h D : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0)
    (hu : Differentiable ℝ u) (hD : ∀ x, |deriv u x| ≤ D) :
    let L (m : ℕ) (d : Dis[N, m]) :=
      Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ))
    let G (d : Dis[N, M + 1]) := (volume : Measure (ℝ^(N + 1))).tilted
      (fun σ => -shcherbinaTirozziHamiltonian κ h u (fun j => d.1 j.castSucc) d.2 σ)
    (∫ d, L (M + 1) d ∂law[N, M + 1]) - (∫ d, L M d ∂law[N, M]) =
      ∫ d : Dis[N, M + 1],
        Real.log (∫ σ, Real.exp (u ((Real.sqrt (N + 1))⁻¹ *
          ∑ i, d.1 (Fin.last M) i * σ i)) ∂(G d)) ∂law[N, M + 1] := by
  intro L G
  let old : Dis[N, M + 1] → Dis[N, M] := fun d => ((fun j => d.1 j.castSucc), d.2)
  have hmp : MeasurePreserving old law[N, M + 1] law[N, M] :=
    (measurePreserving_pi_comp_injective
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) (Fin.castSucc_injective M)).prod
      (MeasurePreserving.id _)
  have hi : ∀ m : ℕ, Integrable (L m) law[N, m] := fun _ =>
    integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian hκ hu0 hu hD
  rw [← hmp.integral_comp_of_aestronglyMeasurable (hi M).aestronglyMeasurable]
  have hold : Integrable (fun d => L M (old d)) law[N, M + 1] :=
    hmp.integrable_comp_of_integrable (hi M)
  rw [← integral_sub (hi (M + 1)) hold]
  refine integral_congr_ae (ae_of_all _ fun d => ?_)
  exact log_integral_exp_neg_shcherbinaTirozziHamiltonian_succ_sub hκ
    hu.continuous.measurable hu0 d.1 d.2


/-- Along the fresh-constraint Gaussian path, the derivative of the quenched log normalizer
has the two overlap deviations as its coefficients. The centers may be any `0 ≤ q ≤ ρ`. -/
theorem hasDerivAt_and_continuousOn_log_integral_exp_shcherbinaTirozziCavity
    {N M : ℕ} {κ h q ρ D D₂ : ℝ} (hκ : 0 < κ) (hq : 0 ≤ q) (hqρ : q ≤ ρ)
    {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0) (hu : Differentiable ℝ u)
    (hu₂ : Differentiable ℝ (deriv u)) (hD : ∀ x, |deriv u x| ≤ D)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) :
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let E₀ (d : Dis[N, M]) (σ : ℝ^(N + 1)) :=
      -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ
    let S (v : ℝ) (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ * ∑ i, w (Sum.inl i) * p.1 i) +
        Real.sqrt (1 - v) * (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    let P (d : Dis[N, M]) := ((volume : Measure (ℝ^(N + 1))).tilted (E₀ d)).prod (gaussianReal 0 1)
    let Φ (v : ℝ) := ∫ d, ∫ w, Real.log (∫ p, Real.exp (u (S v w p)) ∂(P d)) ∂γ ∂law[N, M]
    let G (v : ℝ) (d : Dis[N, M]) (w : Fin (N + 1) ⊕ Unit → ℝ) :=
      ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted
        fun p => E₀ d p.1 + u (S v w p)
    ContinuousOn Φ (Icc 0 1) ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ ((1 / 2) *
        ((∫ d, ∫ w, ∫ p, (((N : ℝ) + 1)⁻¹ * ‖p.1‖ ^ 2 - ρ) *
          (deriv (deriv u) (S v w p) + deriv u (S v w p) ^ 2)
          ∂(G v d w) ∂γ ∂law[N, M]) -
        (∫ d, ∫ w, ∫ σ : Fin 2 → ℝ^(N + 1) × ℝ,
          (((N : ℝ) + 1)⁻¹ * (∑ i, (σ 0).1 i * (σ 1).1 i) - q) *
          deriv u (S v w (σ 0)) * deriv u (S v w (σ 1))
          ∂(Measure.pi fun _ : Fin 2 => G v d w) ∂γ ∂law[N, M]))) v := by
  intro γ E₀ S P Φ G
  obtain ⟨B, c, -, -, hB, -, hmom, hconf, hlow⟩ :=
    exists_shcherbinaTirozziHamiltonian_confinement_moments (N := N) (M := M) κ h hu0 hu hD
  obtain ⟨X, Y, hX, hY, horth, hYY, hXX, hXm, hXb⟩ :=
    exists_auxCavity_field_coefficients N (t := 1) zero_le_one le_rfl q
  have hem : Measurable (fun p : Dis[N, M] × ℝ^(N + 1) => E₀ p.1 p.2) :=
    (measurable_shcherbinaTirozziHamiltonian κ h hu.continuous.measurable).neg
  have hS (v : ℝ) (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + Real.sqrt (ρ - q) * p.2)
        = S v w p := by
    rw [hX, hY]
    simp only [S, Real.sqrt_one, one_mul, Fin.sum_univ_castSucc
      (fun i : Fin (N + 1) => w (Sum.inl i) * p.1 i)]
  have hYY' : Y ⬝ᵥ Y = q := hYY.trans (Real.mul_self_sqrt hq)
  have hXX' (x y : ℝ^(N + 1)) : X x ⬝ᵥ X y =
      ((N : ℝ) + 1)⁻¹ * ∑ i, x i * y i := by
    rw [hXX, Fin.sum_univ_castSucc (fun i => x i * y i), one_mul]
  have hdiag (x : ℝ^(N + 1)) :
      X x ⬝ᵥ X x - (Y ⬝ᵥ Y + Real.sqrt (ρ - q) ^ 2) =
        ((N : ℝ) + 1)⁻¹ * ‖x‖ ^ 2 - ρ := by
    rw [hXX', hYY', Real.sq_sqrt (sub_nonneg.2 hqρ), EuclideanSpace.real_norm_sq_eq]
    simp only [pow_two, add_sub_cancel]
  have h := hasDerivAt_and_continuousOn_log_integral_exp_tilted_prod_gaussianReal_sqrt
    (volume : Measure (ℝ^(N + 1))) hκ hB hmom hem hconf hlow X Y hXm hXb horth
    (Real.sqrt (ρ - q)) hu hu₂ hu0 hD hD₂
  simp only [hS, hdiag] at h
  simpa only [hXX', hYY', Φ, P, G, γ] using h


/-- At the Gaussian endpoint the spin variable drops out of the inner integral. -/
theorem integral_log_integral_exp_shcherbinaTirozziCavity_zero {N M : ℕ} {κ h q ρ : ℝ}
    (hκ : 0 < κ) {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0) :
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let G (d : Dis[N, M]) := ((volume : Measure (ℝ^(N + 1))).tilted
      fun σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)
    (∫ d, ∫ w : Fin (N + 1) ⊕ Unit → ℝ, Real.log (∫ p : ℝ^(N + 1) × ℝ,
      Real.exp (u (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2))
      ∂((G d).prod (gaussianReal 0 1))) ∂γ ∂law[N, M]) =
      ∫ z, Real.log (∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ))
        ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) := by
  intro γ G
  let f : ℝ → ℝ := fun z =>
    Real.log (∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1))
  have hm : Measurable f := by
    refine Real.measurable_log.comp ?_
    simpa only [one_mul] using measurable_integral_mul_exp_comp_add_gaussianReal hu
      (f := fun _ => (1 : ℝ)) measurable_const
      (by fun_prop : Measurable fun z : ℝ => Real.sqrt q * z) (Real.sqrt (ρ - q))
  have hpt (d : Dis[N, M]) (w : Fin (N + 1) ⊕ Unit → ℝ) :
      Real.log (∫ p : ℝ^(N + 1) × ℝ,
        Real.exp (u (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2))
        ∂((G d).prod (gaussianReal 0 1))) = f (w (Sum.inr ())) := by
    have : IsProbabilityMeasure (G d) := isProbabilityMeasure_shcherbinaTirozziGibbs hκ hu hu0 _ _
    exact congrArg Real.log
      (integral_prod_fun_snd_of_isProbabilityMeasure (G d) (gaussianReal 0 1)
        (fun ξ => Real.exp (u (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * ξ))))
  simp_rw [hpt]
  change (∫ _ : Dis[N, M], (∫ w, f (w (Sum.inr ())) ∂γ) ∂law[N, M]) =
    ∫ z, f z ∂(gaussianReal 0 1)
  rw [integral_pi_eval (gaussianReal 0 1) (Sum.inr () : Fin (N + 1) ⊕ Unit)
    f hm.aestronglyMeasurable]
  simp

/-- A conditional log integral is unchanged when independent coordinates that do not enter
its integrand are removed. -/
private theorem integral_pi_comp_injective_log_integral_exp_prod_fst {I J A U : Type*}
    [Fintype I] [Fintype J] [MeasurableSpace A] [MeasurableSpace U]
    (μ : Measure A) [SFinite μ] (ν : Measure U) [IsProbabilityMeasure ν] {i : I → J}
    (hi : Function.Injective i) {F : (I → U) → A → ℝ}
    (hF : Measurable fun q : (I → U) × A => F q.1 q.2) :
    (∫ w : J → U, Real.log (∫ p : A × U, Real.exp (F (w ∘ i) p.1) ∂(μ.prod ν))
      ∂(Measure.pi fun _ : J => ν)) =
      ∫ g : I → U, Real.log (∫ x, Real.exp (F g x) ∂μ) ∂(Measure.pi fun _ : I => ν) := by
  have hm : Measurable (fun g : I → U => Real.log (∫ x, Real.exp (F g x) ∂μ)) :=
    Real.measurable_log.comp hF.exp.stronglyMeasurable.integral_prod_right'.measurable
  calc
    _ = ∫ w : J → U, Real.log (∫ x, Real.exp (F (w ∘ i) x) ∂μ)
          ∂(Measure.pi fun _ : J => ν) := by
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      exact congrArg Real.log (integral_prod_fun_fst_of_isProbabilityMeasure μ ν
        (fun x => Real.exp (F (w ∘ i) x)))
    _ = _ := (measurePreserving_pi_comp_injective ν hi).integral_comp_of_aestronglyMeasurable
      hm.aestronglyMeasurable

/-- Average a pointwise difference after a measure-preserving split into old and new data. -/
private theorem integral_integral_eq_sub_of_measurePreserving {A B Ω : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Ω]
    {P : Measure A} [SFinite P] {ν : Measure B} [IsProbabilityMeasure ν] {Q : Measure Ω}
    {e : Ω → A × B} (he : MeasurePreserving e Q (P.prod ν))
    (he_emb : MeasurableEmbedding e) {f : A × B → ℝ}
    {L : Ω → ℝ} {L₀ : A → ℝ} (hL : Integrable L Q) (hL₀ : Integrable L₀ P)
    (h : ∀ d, f (e d) = L d - L₀ (e d).1) :
    (∫ a, ∫ b, f (a, b) ∂ν ∂P) = (∫ d, L d ∂Q) - ∫ a, L₀ a ∂P := by
  have hmp : MeasurePreserving (Prod.fst ∘ e) Q P := measurePreserving_fst.comp he
  have hOld := hmp.integrable_comp_of_integrable hL₀
  have hi : Integrable (f ∘ e) Q := (hL.sub hOld).congr (ae_of_all _ fun d => (h d).symm)
  have hFi := (he.integrable_comp_emb he_emb).1 hi
  calc
    _ = ∫ p, f p ∂(P.prod ν) := (integral_prod _ hFi).symm
    _ = ∫ d, f (e d) ∂Q := (he.integral_comp_of_aestronglyMeasurable hFi.aestronglyMeasurable).symm
    _ = ∫ d, L d - L₀ (e d).1 ∂Q := integral_congr_ae (ae_of_all _ h)
    _ = _ := by
      have hsub := integral_sub hL hOld
      exact hsub.trans (congrArg ((∫ d, L d ∂Q) - ·)
        (hmp.integral_comp_of_aestronglyMeasurable hL₀.aestronglyMeasurable))

/-- Split the independent last row from the quenched increment. -/
private theorem integral_integral_log_exp_shcherbinaTirozziGibbs_eq_increment
    {N M : ℕ} {κ h D : ℝ} (hκ : 0 < κ) {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0)
    (hu : Differentiable ℝ u) (hD : ∀ x, |deriv u x| ≤ D) :
    let γrow := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
    let L (m : ℕ) (d : Dis[N, m]) :=
      Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ))
    let G (d : Dis[N, M]) := ((volume : Measure (ℝ^(N + 1))).tilted
      fun σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)
    (∫ d, ∫ g, Real.log (∫ σ, Real.exp (u ((Real.sqrt (N + 1))⁻¹ *
      ∑ i, g i * σ i)) ∂(G d)) ∂γrow ∂law[N, M]) =
      (∫ d, L (M + 1) d ∂law[N, M + 1]) - (∫ d, L M d ∂law[N, M]) := by
  intro γrow L G
  let P : Measure Dis[N, M] := law[N, M]
  let Q : Measure Dis[N, M + 1] := law[N, M + 1]
  let f (d : Dis[N, M]) (g : Fin (N + 1) → ℝ) :=
    Real.log (∫ σ, Real.exp (u ((Real.sqrt (N + 1))⁻¹ * ∑ i, g i * σ i)) ∂(G d))
  let convertRows (d : Dis[N, M + 1]) : Dis[N, M] × (Fin (N + 1) → ℝ) :=
    ((fun j => d.1 j.castSucc, d.2), d.1 (Fin.last M))
  have hmp : MeasurePreserving convertRows Q (P.prod γrow) :=
    measurePreserving_finSuccProd_prod γrow γrow M
  have hemb : MeasurableEmbedding convertRows := by
    let X := Fin (N + 1) → ℝ
    let A := Fin M → X
    let regroup : (A × X) × X ≃ᵐ A × X × X := MeasurableEquiv.prodAssoc
    let swap : A × X × X ≃ᵐ A × X × X :=
      (MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm
    let e := ((MeasurableEquiv.finSuccProd X M).prodCongr (MeasurableEquiv.refl X)).trans
      (regroup.trans (swap.trans regroup.symm))
    convert e.measurableEmbedding using 1
    funext p
    change convertRows p =
      (((MeasurableEquiv.finSuccProd X M p.1).1, p.2), (MeasurableEquiv.finSuccProd X M p.1).2)
    rw [MeasurableEquiv.finSuccProd_apply]
  have hinc (d : Dis[N, M + 1]) : f (convertRows d).1 (convertRows d).2 =
      L (M + 1) d - L M (convertRows d).1 :=
    (log_integral_exp_neg_shcherbinaTirozziHamiltonian_succ_sub hκ
      hu.continuous.measurable hu0 d.1 d.2).symm
  have hi : ∀ m, Integrable (L m) law[N, m] := fun m =>
    integrable_log_integral_exp_neg_shcherbinaTirozziHamiltonian hκ hu0 hu hD
  exact integral_integral_eq_sub_of_measurePreserving (f := fun p => f p.1 p.2)
    (L := L (M + 1)) (L₀ := L M) hmp hemb (hi (M + 1)) (hi M) hinc

/-- At the fresh-row endpoint the log average is the exact quenched increment. -/
theorem integral_log_integral_exp_shcherbinaTirozziCavity_one {N M : ℕ} {κ h D : ℝ}
    (hκ : 0 < κ) {u : ℝ → ℝ} (hu0 : ∀ x, u x ≤ 0) (hu : Differentiable ℝ u)
    (hD : ∀ x, |deriv u x| ≤ D) :
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let L (m : ℕ) (d : Dis[N, m]) :=
      Real.log (∫ σ, Real.exp (-shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ))
    let G (d : Dis[N, M]) := ((volume : Measure (ℝ^(N + 1))).tilted
      fun σ => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 σ)
    (∫ d, ∫ w : Fin (N + 1) ⊕ Unit → ℝ, Real.log (∫ p : ℝ^(N + 1) × ℝ,
      Real.exp (u ((Real.sqrt (N + 1))⁻¹ * ∑ i, w (Sum.inl i) * p.1 i))
      ∂((G d).prod (gaussianReal 0 1))) ∂γ ∂law[N, M]) =
      (∫ d, L (M + 1) d ∂law[N, M + 1]) - (∫ d, L M d ∂law[N, M]) := by
  intro γ L G
  let μ := gaussianReal 0 1
  let γrow := Measure.pi fun _ : Fin (N + 1) => μ
  let f (d : Dis[N, M]) (g : Fin (N + 1) → ℝ) :=
    Real.log (∫ σ, Real.exp (u ((Real.sqrt (N + 1))⁻¹ * ∑ i, g i * σ i)) ∂(G d))
  have hval (d : Dis[N, M]) :
      (∫ w : Fin (N + 1) ⊕ Unit → ℝ, Real.log (∫ p : ℝ^(N + 1) × ℝ,
        Real.exp (u ((Real.sqrt (N + 1))⁻¹ * ∑ i, w (Sum.inl i) * p.1 i))
        ∂((G d).prod μ)) ∂γ) = ∫ g, f d g ∂γrow := by
    have : IsProbabilityMeasure (G d) :=
      isProbabilityMeasure_shcherbinaTirozziGibbs hκ hu.continuous.measurable hu0 _ _
    exact integral_pi_comp_injective_log_integral_exp_prod_fst (G d) μ
      (i := Sum.inl) Sum.inl_injective
      (F := fun g σ => u ((Real.sqrt (N + 1))⁻¹ * ∑ i, g i * σ i))
      (hu.continuous.measurable.comp (by fun_prop))
  calc
    _ = ∫ d, ∫ g, f d g ∂γrow ∂law[N, M] := integral_congr_ae (ae_of_all _ hval)
    _ = _ := integral_integral_log_exp_shcherbinaTirozziGibbs_eq_increment
      (N := N) (M := M) hκ hu0 hu hD

/-- Omit the extra scalar in the old disorder at the full-spin endpoint. -/
private theorem measurePreserving_auxDisorder_to_old_disorder {N M : ℕ} (r : ℝ≥0) :
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let P₀ : Measure Dis[N, M] := law[N, M]
    let P₁ : Measure Dis[N, M + 1] := law[N, M + 1]
    MeasurePreserving
      (fun p : (ℝ × Dis[N, M + 1]) × ℝ =>
        (((fun j => p.1.2.1 j.castSucc), p.1.2.2),
          Sum.elim (p.1.2.1 (Fin.last M)) (fun _ : Unit => p.2)))
      (((gaussianReal 0 r).prod P₁).prod (gaussianReal 0 1)) (P₀.prod γ) := by
  intro γ P₀ P₁
  have hkeep : MeasurePreserving (Prod.snd : ℝ × Dis[N, M] → Dis[N, M])
      ((gaussianReal 0 r).prod P₀) P₀ := measurePreserving_snd
  exact (hkeep.prod (MeasurePreserving.id γ)).comp
    (measurePreserving_auxDisorder_to_shared (N := N) (M := M) r)

/-- At the full-spin endpoint, the joint replica average in the log path can be taken in the
disorder coordinates of the auxiliary cavity estimates. -/
theorem integral_pi_shcherbinaTirozziCavity_eq_auxiliary {N M : ℕ} {κ h D : ℝ}
    (hκ : 0 < κ) {v : ℝ} (hv : v ∈ Icc 0 1) (q ρ : ℝ)
    {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    (hD : ∀ x, |deriv u x| ≤ D) {R : Type*} [Fintype R]
    {F : (Fin (N + 1) ⊕ Unit → ℝ) → (R → ℝ^(N + 1) × ℝ) → ℝ}
    (hFm : Measurable fun p : (Fin (N + 1) ⊕ Unit → ℝ) ×
      (R → ℝ^(N + 1) × ℝ) => F p.1 p.2)
    {C : ℝ} {m : ℕ} (hFb : ∀ w a, |F w a| ≤ C * ∏ i, (1 + ‖a i‖) ^ m) :
    let γ := Measure.pi fun _ : Fin (N + 1) ⊕ Unit => gaussianReal 0 1
    let γ₁ := gaussianReal 0 1
    let S (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :=
      Real.sqrt v * ((Real.sqrt (N + 1))⁻¹ * ∑ i, w (Sum.inl i) * p.1 i) +
        Real.sqrt (1 - v) * (Real.sqrt q * w (Sum.inr ()) + Real.sqrt (ρ - q) * p.2)
    let G (d : Dis[N, M]) (w : Fin (N + 1) ⊕ Unit → ℝ) :=
      ((volume : Measure (ℝ^(N + 1))).prod γ₁).tilted
        fun p => -shcherbinaTirozziHamiltonian κ h u d.1 d.2 p.1 + u (S w p)
    let old (d : Dis[N, M + 1]) : Dis[N, M] := ((fun j => d.1 j.castSucc), d.2)
    let fresh (d : Dis[N, M + 1]) (z : ℝ) : Fin (N + 1) ⊕ Unit → ℝ :=
      Sum.elim (d.1 (Fin.last M)) (fun _ => z)
    (∫ d, ∫ w, ∫ a : R → ℝ^(N + 1) × ℝ, F w a
      ∂(Measure.pi fun _ : R => G d w) ∂γ ∂law[N, M]) =
      ∫ p : (ℝ × Dis[N, M + 1]) × ℝ, ∫ a : R → ℝ^(N + 1) × ℝ, F (fresh p.1.2 p.2) a
      ∂(Measure.pi fun _ : R => G (old p.1.2) (fresh p.1.2 p.2))
        ∂(((gaussianReal 0 0).prod law[N, M + 1]).prod γ₁) := by
  intro γ γ₁ S G old fresh
  let f (p : Dis[N, M] × (Fin (N + 1) ⊕ Unit → ℝ)) :=
    ∫ a : R → ℝ^(N + 1) × ℝ, F p.2 a ∂(Measure.pi fun _ : R => G p.1 p.2)
  obtain ⟨B, c, -, -, hB, -, hmom, hconf, hlow⟩ :=
    exists_shcherbinaTirozziHamiltonian_confinement_moments (N := N) (M := M) κ h hu0 hu hD
  obtain ⟨X, Y, hX, hY, -, -, -, hXm, hXb⟩ :=
    exists_auxCavity_field_coefficients N (t := 1) zero_le_one le_rfl q
  have hE : Measurable fun p : Dis[N, M] × ℝ^(N + 1) =>
      -shcherbinaTirozziHamiltonian κ h u p.1.1 p.1.2 p.2 :=
    (measurable_shcherbinaTirozziHamiltonian κ h hu.continuous.measurable).neg
  have hS (w : Fin (N + 1) ⊕ Unit → ℝ) (p : ℝ^(N + 1) × ℝ) :
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + Real.sqrt (ρ - q) * p.2)
        = S w p := by
    rw [hX, hY]
    simp only [S, Real.sqrt_one, one_mul, Fin.sum_univ_castSucc
      (fun i : Fin (N + 1) => w (Sum.inl i) * p.1 i)]
  have hi : Integrable f ((law[N, M]).prod γ) := by
    have h := integrable_prod_pi_tilted_prod_gaussianReal_sqrt
      (volume : Measure (ℝ^(N + 1))) law[N, M] hκ hB hmom hE hconf hlow X Y hXm hXb
      (Real.sqrt (ρ - q)) hu hu0 hD hv.1 hv.2 hFm hFb
    simpa only [hS] using h
  have hmp := measurePreserving_auxDisorder_to_old_disorder (N := N) (M := M) 0
  exact (integral_prod _ hi).symm.trans
    (hmp.integral_comp_of_aestronglyMeasurable hi.aestronglyMeasurable).symm

end SpinGlasses
