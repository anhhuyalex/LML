/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.CavityDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.RSEquations
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.AuxiliaryCavityGibbs
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import LeanMachineLearning.SpinGlasses.Talagrand.ShcherbinaTirozzi.LastSpinTail

/-!
# The Shcherbina--Tirozzi model: the auxiliary cavity path `ν_{t,v}` (Talagrand Section 3.2)

For a system on `ℝ^(N+1)` with `M` old constraints and one isolated constraint (so `M + 1` total
constraints, corresponding to Talagrand's `M - 1` and `M`), write `⟨·⟩_{t,∼}` for the cavity Gibbs
measure of the `M` old constraints (Eq. (3.88)). Attach an independent standard Gaussian `z` to the
quenched disorder and independent standard Gaussians `(ξ^ℓ)` to the replicas, and set
`θ^ℓ = √q z + √(ρ - q) ξ^ℓ` (Eq. (3.89)), `S_v^ℓ = √v S_{last,t}(σ^ℓ) + √(1 - v) θ^ℓ` (Eq. (3.90)).

Rather than introducing a separate definition for `ν_{t,v}` (Eq. (3.91)), we realize the quenched
measure at fixed disorder and `z` as the replica product of the tilted measure
`((G_{t,∼} × 𝒩(0,1)).tilted (fun p => u (S_v p)))` (whose equivalence with the ratio (3.91) is
`MeasureTheory.integral_pi_tilted_add_eq_div`), and for spin-only observables of one replica as the
Gibbs measure of the smoothed Hamiltonian (3.99).

## Main declarations

* `SpinGlasses.integral_pi_shcherbinaTirozziAuxCavity_one`: `ν_{t,1}(f) = ν_t(f)`.
* `SpinGlasses.integral_pi_shcherbinaTirozziAuxCavity_eq_div`: equivalence with the ratio (3.91).
* `SpinGlasses.integral_shcherbinaTirozziAuxCavity_zero`,
  `SpinGlasses.integral_shcherbinaTirozziAuxCavity_zero_deriv_mul`,
  `SpinGlasses.integral_shcherbinaTirozziAuxCavity_zero_deriv_two`: Lemma 3.2.7
  (Eqs. (3.92)--(3.94)),
  proved first for an arbitrary σ-finite old measure and specialized to `ν_{t,0}`.
* `SpinGlasses.integral_shcherbinaTirozziAuxCavity_zero_mul`: at `v = 0` the spins and the
  auxiliary variables separate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology RealInnerProductSpace SpinGlasses.DisorderNotation

namespace SpinGlasses

section GeneralEndpoint

variable {Ω α R : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R]

/-- **General `v = 0` decoupling (model-free core of Lemma 3.2.7, Eq. (3.92)):** for any σ-finite
old measure `μ`, when the perturbation `u (√q z + c ξ)` depends only on `z` and the replica's
fresh Gaussian `ξ`, the extended replica average of an old-configuration observable `f` equals its
`μ`-Gibbs average. -/
theorem integral_pi_tilted_prod_gaussian_zero_observable {μ : Measure α} [SigmaFinite μ]
    {E : α → ℝ} {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0) (q c z : ℝ)
    (f : (R → α) → ℝ) :
    ∫ σ : R → α × ℝ, f (fun l => (σ l).1)
        ∂(Measure.pi fun _ : R => (μ.prod (gaussianReal 0 1)).tilted
          fun p : α × ℝ => E p.1 + u (Real.sqrt q * z + c * p.2)) =
      ∫ a : R → α, f a ∂(Measure.pi fun _ : R => μ.tilted E) := by
  have hZ : Integrable (fun ξ : ℝ => Real.exp (u (Real.sqrt q * z + c * ξ))) (gaussianReal 0 1) :=
    integrable_exp_comp_add_gaussianReal hu hu0 (Real.sqrt q * z) c
  have : IsProbabilityMeasure ((gaussianReal 0 1).tilted
      fun ξ : ℝ => u (Real.sqrt q * z + c * ξ)) := isProbabilityMeasure_tilted hZ
  exact integral_pi_tilted_prod_add_comp_fst E (fun ξ : ℝ => u (Real.sqrt q * z + c * ξ)) f

/-- **Integrating out the fresh Gaussians (model-free core of the smoothed Hamiltonian (3.99)):**
if the perturbation is `u (s x + c ξ)` with `u ≤ 0` and `ξ ~ 𝒩(0, 1)` fresh for each replica, the
replica average of an observable of the old configurations is its average under the energy
`E x + log 𝔼_ξ exp u (s x + c ξ)`. -/
theorem integral_pi_tilted_prod_gaussianReal_eq_smoothed {μ : Measure α} [SigmaFinite μ]
    {E s : α → ℝ} {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0) (hs : Measurable s)
    (hE : Integrable (fun x => Real.exp (E x)) μ) (c : ℝ) {f : (R → α) → ℝ} (hf : Measurable f) :
    ∫ σ : R → α × ℝ, f (fun l => (σ l).1)
        ∂(Measure.pi fun _ : R => (μ.prod (gaussianReal 0 1)).tilted
          fun p : α × ℝ => E p.1 + u (s p.1 + c * p.2)) =
      ∫ a : R → α, f a ∂(Measure.pi fun _ : R => μ.tilted fun x =>
        E x + Real.log (∫ ξ, Real.exp (u (s x + c * ξ)) ∂(gaussianReal 0 1))) := by
  have hEi : Integrable (fun p : α × ℝ => Real.exp (E p.1 + u (s p.1 + c * p.2)))
      (μ.prod (gaussianReal 0 1)) :=
    hE.exp_comp_fst_add_of_le
      (hu.comp ((hs.comp measurable_fst).add (measurable_snd.const_mul c))).aemeasurable
      fun _ => hu0 _
  have hfib : ∀ x : α,
      Real.log (∫ ξ, Real.exp (E x + u (s x + c * ξ)) ∂(gaussianReal 0 1)) =
        E x + Real.log (∫ ξ, Real.exp (u (s x + c * ξ)) ∂(gaussianReal 0 1)) := fun x => by
    simp_rw [Real.exp_add]
    rw [integral_const_mul, Real.log_mul (Real.exp_pos _).ne'
      (integral_exp_comp_add_gaussianReal_pos hu hu0 _ _).ne', Real.log_exp]
  rw [integral_pi_tilted_prod_fst hEi hf]
  simp_rw [hfib]

/-- **General `v = 0` decoupling for a pair of derivatives (model-free core of Eq. (3.93)):** for
distinct replicas `l₁ ≠ l₂`, the extended replica average of `u'(θ^{l₁}) u'(θ^{l₂}) f` at `v = 0`
is `⟨f⟩_E` times `(𝔼_ξ [u'(θ) e^{u(θ)}] / 𝔼_ξ [e^{u(θ)}])²`. -/
theorem integral_pi_tilted_prod_gaussian_zero_deriv_mul {μ : Measure α} [SigmaFinite μ]
    {E : α → ℝ} {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0) (q c z : ℝ)
    {l₁ l₂ : R} (hne : l₁ ≠ l₂) (f : (R → α) → ℝ) :
    ∫ σ : R → α × ℝ,
        (deriv u (Real.sqrt q * z + c * (σ l₁).2) * deriv u (Real.sqrt q * z + c * (σ l₂).2)) *
          f (fun l => (σ l).1)
        ∂(Measure.pi fun _ : R => (μ.prod (gaussianReal 0 1)).tilted
          fun p : α × ℝ => E p.1 + u (Real.sqrt q * z + c * p.2)) =
      ((∫ ξ, deriv u (Real.sqrt q * z + c * ξ) * Real.exp (u (Real.sqrt q * z + c * ξ))
          ∂(gaussianReal 0 1)) /
        ∫ ξ, Real.exp (u (Real.sqrt q * z + c * ξ)) ∂(gaussianReal 0 1)) ^ 2 *
      ∫ a : R → α, f a ∂(Measure.pi fun _ : R => μ.tilted E) := by
  have hZ : Integrable (fun ξ : ℝ => Real.exp (u (Real.sqrt q * z + c * ξ))) (gaussianReal 0 1) :=
    integrable_exp_comp_add_gaussianReal hu hu0 (Real.sqrt q * z) c
  have : IsProbabilityMeasure ((gaussianReal 0 1).tilted
      fun ξ : ℝ => u (Real.sqrt q * z + c * ξ)) := isProbabilityMeasure_tilted hZ
  rw [integral_pi_tilted_prod_add_snd_mul_snd_mul E (fun ξ : ℝ => u (Real.sqrt q * z + c * ξ))
    hne (fun ξ => deriv u (Real.sqrt q * z + c * ξ))
    (fun ξ => deriv u (Real.sqrt q * z + c * ξ)) f, integral_tilted_eq_div, ← sq]

/-- **General `v = 0` decoupling for `u'' + u'²` (model-free core of Eq. (3.94)):** for any replica
`l₁ : R`, the extended replica average of `(u''(θ^{l₁}) + u'(θ^{l₁})²) f` at `v = 0` is `⟨f⟩_E`
times `𝔼_ξ [(u''(θ) + u'(θ)²) e^{u(θ)}] / 𝔼_ξ [e^{u(θ)}]`. -/
theorem integral_pi_tilted_prod_gaussian_zero_deriv_two {μ : Measure α} [SigmaFinite μ]
    {E : α → ℝ} {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0) (q c z : ℝ)
    (l₁ : R) (f : (R → α) → ℝ) :
    ∫ σ : R → α × ℝ,
        (deriv (deriv u) (Real.sqrt q * z + c * (σ l₁).2) +
          deriv u (Real.sqrt q * z + c * (σ l₁).2) ^ 2) * f (fun l => (σ l).1)
        ∂(Measure.pi fun _ : R => (μ.prod (gaussianReal 0 1)).tilted
          fun p : α × ℝ => E p.1 + u (Real.sqrt q * z + c * p.2)) =
      ((∫ ξ, (deriv (deriv u) (Real.sqrt q * z + c * ξ) +
          deriv u (Real.sqrt q * z + c * ξ) ^ 2) * Real.exp (u (Real.sqrt q * z + c * ξ))
          ∂(gaussianReal 0 1)) /
        ∫ ξ, Real.exp (u (Real.sqrt q * z + c * ξ)) ∂(gaussianReal 0 1)) *
      ∫ a : R → α, f a ∂(Measure.pi fun _ : R => μ.tilted E) := by
  have hZ : Integrable (fun ξ : ℝ => Real.exp (u (Real.sqrt q * z + c * ξ))) (gaussianReal 0 1) :=
    integrable_exp_comp_add_gaussianReal hu hu0 (Real.sqrt q * z) c
  have : IsProbabilityMeasure ((gaussianReal 0 1).tilted
      fun ξ : ℝ => u (Real.sqrt q * z + c * ξ)) := isProbabilityMeasure_tilted hZ
  have hψm : Measurable fun ξ : ℝ =>
      deriv (deriv u) (Real.sqrt q * z + c * ξ) + deriv u (Real.sqrt q * z + c * ξ) ^ 2 :=
    ((measurable_deriv (deriv u)).add ((measurable_deriv u).pow_const 2)).comp
      (measurable_const.add (measurable_const.mul measurable_id))
  rw [integral_pi_tilted_prod_add_snd_mul E (fun ξ : ℝ => u (Real.sqrt q * z + c * ξ)) l₁
    hψm.aestronglyMeasurable f, integral_tilted_eq_div]

end GeneralEndpoint

section ModelEndpoint

variable {N M : ℕ} {R : Type*} [Fintype R]

/-- Dropping the last constraint: integrating a function of the old disorder against the law with
`M + 1` constraints gives its integral against the law with `M` constraints (no measurability is
needed). -/
private theorem integral_comp_castSucc_disorder (r : ℝ≥0)
    (G : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) → ℝ) :
    ∫ d : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)),
        G (d.1, (fun j => d.2.1 j.castSucc, d.2.2))
        ∂((gaussianReal 0 r).prod
          ((Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0
              1).prod
            (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))) =
      ∫ d₀, G d₀
        ∂((gaussianReal 0 r).prod
          ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))) := by
  set γ : Measure (Fin (N + 1) → ℝ) := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
  set Pold : Measure (Fin M → Fin (N + 1) → ℝ) := Measure.pi fun _ : Fin M => γ
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => Fin (N + 1) → ℝ) (Fin.last M)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin (M + 1) => γ) (γ.prod Pold) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => γ) (Fin.last M)
  -- move the last row to the front
  have h1 := (measurePreserving_prodAssoc γ Pold γ).comp (he.prod (MeasurePreserving.id γ))
  have h2 := (MeasurePreserving.id (gaussianReal 0 r)).prod h1
  have h3 := (measurePreserving_prodAssoc (gaussianReal 0 r) γ (Pold.prod γ)).symm
    MeasurableEquiv.prodAssoc
  have h4 := (Measure.measurePreserving_swap (μ := gaussianReal 0 r) (ν := γ)).prod
    (MeasurePreserving.id (Pold.prod γ))
  have h5 := measurePreserving_prodAssoc γ (gaussianReal 0 r) (Pold.prod γ)
  have h := (h5.comp (h4.comp (h3.comp h2)))
  have hemb : MeasurableEmbedding fun d : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) ×
      (Fin (N + 1) → ℝ)) => ((e d.2.1).1, (d.1, ((e d.2.1).2, d.2.2))) :=
    (((MeasurableEquiv.refl ℝ).prodCongr ((e.prodCongr (MeasurableEquiv.refl _)).trans
      MeasurableEquiv.prodAssoc)).trans (MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans
          MeasurableEquiv.prodAssoc))).measurableEmbedding
  have h' : MeasurePreserving (fun d : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) ×
      (Fin (N + 1) → ℝ)) => ((e d.2.1).1, (d.1, ((e d.2.1).2, d.2.2))))
      ((gaussianReal 0 r).prod ((Measure.pi fun _ : Fin (M + 1) => γ).prod γ))
      (γ.prod ((gaussianReal 0 r).prod (Pold.prod γ))) := h
  have hint := h'.integral_comp hemb fun q => G q.2
  rw [integral_fun_snd, probReal_univ, one_smul] at hint
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun d => ?_)) hint
  have hrows : (e d.2.1).2 = fun j => d.2.1 j.castSucc :=
    funext fun j => congrArg d.2.1 (Fin.succAbove_last_apply j)
  simp only [hrows]

/-- Splitting the cavity Hamiltonian with `M + 1` constraints into the `M` old constraints
`Fin.castSucc j` and the last constraint `Fin.last M`. -/
theorem neg_shcherbinaTirozziCavityHamiltonian_succ (κ h r rBar t y : ℝ) (u : ℝ → ℝ)
    (g : Fin (M + 1) → Fin (N + 1) → ℝ) (g₀ : Fin (N + 1) → ℝ) (σ : ℝ^(N + 1)) :
    -shcherbinaTirozziCavityHamiltonian κ h r rBar t y (fun _ => u) g g₀ σ =
      -shcherbinaTirozziCavityHamiltonian κ h r rBar t y (fun _ => u) (fun j => g j.castSucc) g₀ σ +
        u cfield[N, t, g, Fin.last M, σ] := by
  simp only [shcherbinaTirozziCavityHamiltonian, Fin.sum_univ_castSucc (f := fun k => u _)]
  ring

/-- **Equivalence with the ratio formula (3.91):** for `κ > 0`, `u ≤ 0` measurable, and
`(1 - t) (r - r̄) ≥ 0`, the replica average on the auxiliary path equals the ratio
`⟨Y exp (∑_ℓ u(S_v^ℓ))⟩_{t,∼} / ⟨𝔼_ξ exp u(S_v^1)⟩_{t,∼}^{|R|}` of Eq. (3.91). -/
theorem integral_pi_shcherbinaTirozziAuxCavity_eq_div {κ h r rBar t : ℝ} (v q ρ : ℝ) (hκ : 0 < κ)
    (hq_t : 0 ≤ (1 - t) * (r - rBar)) {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0)
    (w : AuxDis[N, M]) (Y : (R → ℝ^(N + 1) × ℝ) → ℝ) :
    ∫ σ, Y σ ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) =
      (∫ σ, Y σ * Real.exp (∑ l, u (shcherbinaTirozziAuxField t v q ρ w (σ l)))
          ∂(Measure.pi fun _ : R =>
            cavGibbs[N, M, κ, h, r, rBar, t, u,
              (w.1.1, (fun j => w.1.2.1 j.castSucc, w.1.2.2))].prod (gaussianReal 0 1))) /
        (∫ σ, (∫ ξ, Real.exp (u (shcherbinaTirozziAuxField t v q ρ w (σ, ξ))) ∂(gaussianReal 0 1))
          ∂cavGibbs[N, M, κ, h, r, rBar, t, u, (w.1.1, (fun j => w.1.2.1 j.castSucc, w.1.2.2))]) ^
            Fintype.card R := by
  let E (σ : ℝ^(N + 1)) := -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
    (fun j => w.1.2.1 j.castSucc) w.1.2.2 σ
  have hE : Integrable (fun σ => Real.exp (E σ)) (volume : Measure (ℝ^(N + 1))) :=
    integrable_exp_neg_shcherbinaTirozziCavityHamiltonian hκ hq_t (fun _ => hu) (fun _ => hu0) _ _
  have hdiv := integral_pi_tilted_add_eq_div
    (μ := (volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)) (ι := R)
    (E := fun p => E p.1) (V := fun p => u (shcherbinaTirozziAuxField t v q ρ w p))
    (hE.comp_fst (gaussianReal 0 1)) Y
  rw [tilted_prod_comp_fst (volume : Measure (ℝ^(N + 1))) (gaussianReal 0 1) E] at hdiv
  refine hdiv.trans ?_
  congr 2
  have hm : Measurable (shcherbinaTirozziAuxField t v q ρ w) := by
    simp only [funext (shcherbinaTirozziAuxField_def t v q ρ w)]
    fun_prop
  have : IsProbabilityMeasure (volume.tilted E) := isProbabilityMeasure_tilted hE
  exact integral_prod _ (Integrable.of_bound (hu.comp hm).exp.aestronglyMeasurable 1
    (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (hu0 _)))

/-- At `v = 1` the auxiliary path is the cavity path with the additional constraint, also for an
observable that depends on the disorder. -/
theorem integral_pi_shcherbinaTirozziAuxCavity_one_disorder (κ h : ℝ) (r : ℝ≥0) (rBar t q ρ : ℝ)
    (u : ℝ → ℝ) (F : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) →
      (R → ℝ^(N + 1)) → ℝ) :
    ∫ w, ∫ σ, F w.1 (fun l => (σ l).1)
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t 1 q ρ u w)
        ∂auxLaw[N, M, r] =
      ∫ d, ∫ a, F d a ∂(Measure.pi fun _ : R => cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d])
        ∂cavLaw[N, M + 1, r] := by
  have hpt : ∀ w : AuxDis[N, M], ∫ σ, F w.1 (fun l => (σ l).1)
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t 1 q ρ u w) =
      ∫ a, F w.1 a ∂(Measure.pi fun _ : R => cavGibbs[N, M + 1, κ, h, r, rBar, t, u, w.1]) := by
    intro w
    have heq : shcherbinaTirozziAuxGibbs κ h r rBar t 1 q ρ u w =
        ((volume : Measure (ℝ^(N + 1))).prod (gaussianReal 0 1)).tilted fun p =>
          -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u) w.1.2.1 w.1.2.2 p.1 +
            (0 : ℝ → ℝ) p.2 := by
      rw [shcherbinaTirozziAuxGibbs_def]
      congr 1
      funext p
      rw [neg_shcherbinaTirozziCavityHamiltonian_succ, shcherbinaTirozziAuxField_one]
      simp
    rw [heq]
    simpa using integral_pi_tilted_prod_add_mul (μ := (volume : Measure (ℝ^(N + 1))))
      (ν := gaussianReal 0 1) (ι := R)
      (fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u) w.1.2.1 w.1.2.2 σ)
      (0 : ℝ → ℝ) (F w.1) (fun _ => 1)
  refine (integral_congr_ae (ae_of_all _ hpt)).trans ((integral_fun_fst
    (μ := cavLaw[N, M + 1, r]) (ν := gaussianReal 0 1) fun d => ∫ a, F d a
      ∂(Measure.pi fun _ : R => cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d])).trans ?_)
  rw [probReal_univ, one_smul]

/-- **At `v = 1`, `ν_{t,1}(f) = ν_t(f)`:** for an observable `f` of the spins only, at `v = 1` the
auxiliary coordinates `(z, ξ^ℓ)` drop out and the expectation equals the full cavity average with
`M + 1` constraints. -/
theorem integral_pi_shcherbinaTirozziAuxCavity_one (κ h : ℝ) (r : ℝ≥0) (rBar t q ρ : ℝ)
    (u : ℝ → ℝ) (f : (R → ℝ^(N + 1)) → ℝ) :
    ∫ w, ∫ σ, f (fun l => (σ l).1)
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t 1 q ρ u w)
        ∂auxLaw[N, M, r] =
      ∫ d, ∫ a, f a ∂(Measure.pi fun _ : R => cavGibbs[N, M + 1, κ, h, r, rBar, t, u, d])
        ∂cavLaw[N, M + 1, r] :=
  integral_pi_shcherbinaTirozziAuxCavity_one_disorder κ h r rBar t q ρ u fun _ => f

/-- **Talagrand, Lemma 3.2.7, Eq. (3.92):** at `v = 0`, `ν_{t,0}(f) = 𝔼 ⟨f⟩_{t,∼}` for any spin
observable `f` (integrability is not even needed: the `z` and `ξ` integrals factor out with mass
`1`). -/
theorem integral_shcherbinaTirozziAuxCavity_zero (κ h : ℝ) (r : ℝ≥0) (rBar t q ρ : ℝ)
    {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0) (f : (R → ℝ^(N + 1)) → ℝ) :
    ∫ w, ∫ σ, f (fun l => (σ l).1)
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t 0 q ρ u w)
        ∂auxLaw[N, M, r] =
      ∫ d, ∫ a, f a ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r, rBar, t, u, d])
        ∂cavLaw[N, M, r] := by
  let G (d : CavDis[N, M]) := ∫ a, f a
    ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r, rBar, t, u, d])
  have hpt : ∀ w : AuxDis[N, M], ∫ σ, f (fun l => (σ l).1)
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t 0 q ρ u w) =
      G (w.1.1, (fun j => w.1.2.1 j.castSucc, w.1.2.2)) := fun w => by
    simp only [shcherbinaTirozziAuxGibbs_def, shcherbinaTirozziAuxField_zero]
    exact integral_pi_tilted_prod_gaussian_zero_observable (μ := volume)
      (E := fun σ => -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
        (fun j => w.1.2.1 j.castSucc) w.1.2.2 σ) hu hu0 q (Real.sqrt (ρ - q)) w.2 f
  refine (integral_congr_ae (ae_of_all _ hpt)).trans ((integral_fun_fst
    (μ := cavLaw[N, M + 1, r]) (ν := gaussianReal 0 1)
    fun d => G (d.1, (fun j => d.2.1 j.castSucc, d.2.2))).trans ?_)
  rw [probReal_univ, one_smul]
  exact integral_comp_castSucc_disorder (N := N) (M := M) r G

/-- At `v = 0`, a weight of the auxiliary coordinates whose one-disorder average factors as
`⟨f⟩ * k z` contributes the factor `∫ k` to `ν_{t,0}`. -/
private theorem integral_auxLaw_eq_integral_mul_of_factor (r : ℝ≥0)
    (G : ℝ × ((Fin M → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) → ℝ) (k : ℝ → ℝ)
    (J : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) → ℝ → ℝ)
    (hJ : ∀ d z, J d z = G (d.1, (fun j => d.2.1 j.castSucc, d.2.2)) * k z) :
    ∫ w : AuxDis[N, M], J w.1 w.2 ∂auxLaw[N, M, r] =
      (∫ z, k z ∂(gaussianReal 0 1)) *
        ∫ d₀, G d₀
          ∂((gaussianReal 0 r).prod
            ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
              (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))) := by
  simp_rw [hJ]
  rw [integral_prod_mul (fun d : ℝ × ((Fin (M + 1) → Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) =>
      G (d.1, (fun j => d.2.1 j.castSucc, d.2.2))) k,
    integral_comp_castSucc_disorder (N := N) (M := M) r G, mul_comm]

/-- **Factorization at `v = 0`.** The spins and the auxiliary Gaussian variables separate: the
average of a spin observable times a function of the fields `S_0^l` is the product of the average
over the system without the isolated constraint and a Gaussian average. -/
theorem integral_shcherbinaTirozziAuxCavity_zero_mul (κ h : ℝ) (r : ℝ≥0) (rBar t q ρ : ℝ)
    (u : ℝ → ℝ) (f : (R → ℝ^(N + 1)) → ℝ) (ψ : (R → ℝ) → ℝ) :
    ∫ w, ∫ σ, f (fun l => (σ l).1) * ψ (fun l => shcherbinaTirozziAuxField t 0 q ρ w (σ l))
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t 0 q ρ u w)
        ∂auxLaw[N, M, r] =
      (∫ z, ∫ ξ : R → ℝ, ψ (fun l => Real.sqrt q * z + Real.sqrt (ρ - q) * ξ l)
          ∂(Measure.pi fun _ : R =>
            (gaussianReal 0 1).tilted fun x => u (Real.sqrt q * z + Real.sqrt (ρ - q) * x))
          ∂(gaussianReal 0 1)) *
        ∫ d, ∫ a, f a ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r, rBar, t, u, d])
          ∂cavLaw[N, M, r] := by
  refine integral_auxLaw_eq_integral_mul_of_factor (N := N) (M := M) r
    (fun d => ∫ a, f a ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r, rBar, t, u, d])) _
    (fun d z => ∫ σ, f (fun l => (σ l).1) *
        ψ (fun l => shcherbinaTirozziAuxField t 0 q ρ (d, z) (σ l))
      ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t 0 q ρ u (d, z)))
    fun d z => ?_
  simp only [shcherbinaTirozziAuxGibbs_def, shcherbinaTirozziAuxField_zero]
  exact integral_pi_tilted_prod_add_mul (μ := (volume : Measure (ℝ^(N + 1))))
    (fun σ => -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u)
      (fun j => d.2.1 j.castSucc) d.2.2 σ)
    (fun x : ℝ => u (Real.sqrt q * z + Real.sqrt (ρ - q) * x)) f
    fun ξ => ψ (fun l => Real.sqrt q * z + Real.sqrt (ρ - q) * ξ l)

/-- At `v = 0`, factors of the fields `S_0^l` that are at most `B l` change the average of a spin
observable at most by the factor `∏_l B l`. -/
theorem abs_integral_shcherbinaTirozziAuxCavity_zero_mul_prod_le (κ h : ℝ) (r : ℝ≥0)
    (rBar t q ρ : ℝ) {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0) {ψ : R → ℝ → ℝ}
    {B : R → ℝ} (hψ : ∀ l x, |ψ l x| ≤ B l) (f : (R → ℝ^(N + 1)) → ℝ) :
    |∫ w, ∫ σ, f (fun l => (σ l).1) * ∏ l, ψ l (shcherbinaTirozziAuxField t 0 q ρ w (σ l))
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t 0 q ρ u w)
        ∂auxLaw[N, M, r]| ≤
      (∏ l, B l) *
        |∫ d, ∫ a, f a ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r, rBar, t, u, d])
          ∂cavLaw[N, M, r]| := by
  rw [integral_shcherbinaTirozziAuxCavity_zero_mul κ h r rBar t q ρ u f fun x => ∏ l, ψ l (x l),
    abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hle (z : ℝ) : ‖∫ ξ : R → ℝ, ∏ l, ψ l (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ l)
      ∂(Measure.pi fun _ : R => (gaussianReal 0 1).tilted fun x =>
        u (Real.sqrt q * z + Real.sqrt (ρ - q) * x))‖ ≤ ∏ l, B l := by
    have : IsProbabilityMeasure ((gaussianReal 0 1).tilted fun x =>
        u (Real.sqrt q * z + Real.sqrt (ρ - q) * x)) :=
      isProbabilityMeasure_tilted (integrable_exp_comp_add_gaussianReal hu hu0 _ _)
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun ξ => ?_)).trans_eq
      (by rw [probReal_univ, mul_one])
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => hψ l _
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ hle)).trans_eq
    (by rw [probReal_univ, mul_one])

/-- **Talagrand, Lemma 3.2.7, Eq. (3.93):** for distinct replicas `l₁ ≠ l₂`, at `v = 0`,
`α ν_{t,0}(u'(S_0^{l₁}) u'(S_0^{l₂}) f) = r 𝔼 ⟨f⟩_{t,∼}` where
`r = α 𝔼_z [(𝔼_ξ u'(θ) e^{u(θ)} / 𝔼_ξ e^{u(θ)})²]`. -/
theorem integral_shcherbinaTirozziAuxCavity_zero_deriv_mul (α κ h : ℝ) (r : ℝ≥0)
    (rBar t q ρ : ℝ) {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0)
    {l₁ l₂ : R} (hne : l₁ ≠ l₂) (f : (R → ℝ^(N + 1)) → ℝ) :
    α * (∫ w, ∫ σ, (deriv u (shcherbinaTirozziAuxField t 0 q ρ w (σ l₁)) *
            deriv u (shcherbinaTirozziAuxField t 0 q ρ w (σ l₂))) * f (fun l => (σ l).1)
          ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t 0 q ρ u w)
          ∂auxLaw[N, M, r]) =
      (α * ∫ z, ((∫ ξ, deriv u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ) *
              Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)) /
            ∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)) ^ 2
          ∂(gaussianReal 0 1)) *
        ∫ d, ∫ a, f a ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r, rBar, t, u, d])
          ∂cavLaw[N, M, r] := by
  rw [mul_assoc]
  congr 1
  refine integral_auxLaw_eq_integral_mul_of_factor (N := N) (M := M) r
    (fun d => ∫ a, f a ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r, rBar, t, u, d])) _
    (fun d z => ∫ σ, (deriv u (shcherbinaTirozziAuxField t 0 q ρ (d, z) (σ l₁)) *
        deriv u (shcherbinaTirozziAuxField t 0 q ρ (d, z) (σ l₂))) * f (fun l => (σ l).1)
      ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t 0 q ρ u (d, z)))
    fun d z => ?_
  simp only [shcherbinaTirozziAuxGibbs_def, shcherbinaTirozziAuxField_zero]
  exact (integral_pi_tilted_prod_gaussian_zero_deriv_mul (μ := volume)
    (E := fun σ => -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u)
      (fun j => d.2.1 j.castSucc) d.2.2 σ) hu hu0 q (Real.sqrt (ρ - q)) z hne f).trans
    (mul_comm _ _)

/-- **Talagrand, Lemma 3.2.7, Eq. (3.94):** for any replica `l₁`, at `v = 0`,
`α ν_{t,0}((u''(S_0^{l₁}) + u'(S_0^{l₁})²) f) = r̄ 𝔼 ⟨f⟩_{t,∼}` where
`r̄ = α 𝔼_z [𝔼_ξ (u''(θ) + u'(θ)²) e^{u(θ)} / 𝔼_ξ e^{u(θ)}]`. -/
theorem integral_shcherbinaTirozziAuxCavity_zero_deriv_two (α κ h : ℝ) (r : ℝ≥0)
    (rBar t q ρ : ℝ) {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0)
    (l₁ : R) (f : (R → ℝ^(N + 1)) → ℝ) :
    α * (∫ w, ∫ σ, (deriv (deriv u) (shcherbinaTirozziAuxField t 0 q ρ w (σ l₁)) +
            deriv u (shcherbinaTirozziAuxField t 0 q ρ w (σ l₁)) ^ 2) * f (fun l => (σ l).1)
          ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t 0 q ρ u w)
          ∂auxLaw[N, M, r]) =
      (α * ∫ z, (∫ ξ, (deriv (deriv u) (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ) +
                deriv u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ) ^ 2) *
              Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)) /
            ∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)
          ∂(gaussianReal 0 1)) *
        ∫ d, ∫ a, f a ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r, rBar, t, u, d])
          ∂cavLaw[N, M, r] := by
  rw [mul_assoc]
  congr 1
  refine integral_auxLaw_eq_integral_mul_of_factor (N := N) (M := M) r
    (fun d => ∫ a, f a ∂(Measure.pi fun _ : R => cavGibbs[N, M, κ, h, r, rBar, t, u, d])) _
    (fun d z => ∫ σ, (deriv (deriv u) (shcherbinaTirozziAuxField t 0 q ρ (d, z) (σ l₁)) +
        deriv u (shcherbinaTirozziAuxField t 0 q ρ (d, z) (σ l₁)) ^ 2) * f (fun l => (σ l).1)
      ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t 0 q ρ u (d, z)))
    fun d z => ?_
  simp only [shcherbinaTirozziAuxGibbs_def, shcherbinaTirozziAuxField_zero]
  exact (integral_pi_tilted_prod_gaussian_zero_deriv_two (μ := volume)
    (E := fun σ => -shcherbinaTirozziCavityHamiltonian κ h r rBar t d.1 (fun _ => u)
      (fun j => d.2.1 j.castSucc) d.2.2 σ) hu hu0 q (Real.sqrt (ρ - q)) z l₁ f).trans
    (mul_comm _ _)

/-- **Smoothed marginal representation (Eq. (3.99)):** on the auxiliary path, the average of a
measurable spin observable of `R` replicas is its average for the system in which the isolated
constraint has the energy `log 𝔼_ξ exp u(√v S_last + √(1 - v) √q z + √(1 - v) √(ρ - q) ξ)`. -/
theorem integral_pi_shcherbinaTirozziAuxCavity_eq_smoothed {κ h r rBar t : ℝ} (v q ρ : ℝ)
    (hκ : 0 < κ) (hq_t : 0 ≤ (1 - t) * (r - rBar)) {u : ℝ → ℝ} (hu : Measurable u)
    (hu0 : ∀ x, u x ≤ 0) (w : AuxDis[N, M]) {f : (R → ℝ^(N + 1)) → ℝ} (hf : Measurable f) :
    ∫ σ, f (fun l => (σ l).1)
        ∂(Measure.pi fun _ : R => shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) =
      ∫ a, f a ∂(Measure.pi fun _ : R => (volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
          (fun j => w.1.2.1 j.castSucc) w.1.2.2 σ +
        Real.log (∫ ξ, Real.exp (u (Real.sqrt v * cfield[N, t, w.1.2.1, Fin.last M, σ] +
          Real.sqrt (1 - v) * Real.sqrt q * w.2 + Real.sqrt (1 - v) * Real.sqrt (ρ - q) * ξ))
            ∂(gaussianReal 0 1))) := by
  have hs : Measurable fun σ : ℝ^(N + 1) => Real.sqrt v * cfield[N, t, w.1.2.1, Fin.last M, σ] +
      Real.sqrt (1 - v) * Real.sqrt q * w.2 := Continuous.measurable (by fun_prop)
  have hS (p : ℝ^(N + 1) × ℝ) : shcherbinaTirozziAuxField t v q ρ w p =
      (Real.sqrt v * cfield[N, t, w.1.2.1, Fin.last M, p.1] +
        Real.sqrt (1 - v) * Real.sqrt q * w.2) +
          (Real.sqrt (1 - v) * Real.sqrt (ρ - q)) * p.2 := by
    rw [shcherbinaTirozziAuxField_def]
    ring
  simp only [shcherbinaTirozziAuxGibbs_def, hS]
  exact integral_pi_tilted_prod_gaussianReal_eq_smoothed hu hu0 hs
    (integrable_exp_neg_shcherbinaTirozziCavityHamiltonian hκ hq_t (fun _ => hu) (fun _ => hu0)
      _ w.1.2.2) _ hf

/-- **One-replica form of `integral_pi_shcherbinaTirozziAuxCavity_eq_smoothed`.** -/
theorem integral_shcherbinaTirozziAuxCavity_eq_smoothed {κ h r rBar t : ℝ} (v q ρ : ℝ)
    (hκ : 0 < κ) (hq_t : 0 ≤ (1 - t) * (r - rBar)) {u : ℝ → ℝ} (hu : Measurable u)
    (hu0 : ∀ x, u x ≤ 0) (w : AuxDis[N, M]) {f : ℝ^(N + 1) → ℝ} (hf : Measurable f) :
    ∫ p, f p.1 ∂(shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w) =
      ∫ σ, f σ ∂((volume : Measure (ℝ^(N + 1))).tilted fun σ =>
        -shcherbinaTirozziCavityHamiltonian κ h r rBar t w.1.1 (fun _ => u)
          (fun j => w.1.2.1 j.castSucc) w.1.2.2 σ +
        Real.log (∫ ξ, Real.exp (u (Real.sqrt v * cfield[N, t, w.1.2.1, Fin.last M, σ] +
          Real.sqrt (1 - v) * Real.sqrt q * w.2 + Real.sqrt (1 - v) * Real.sqrt (ρ - q) * ξ))
            ∂(gaussianReal 0 1))) := by
  have h1 := (measurePreserving_funUnique (shcherbinaTirozziAuxGibbs κ h r rBar t v q ρ u w)
    Unit).integral_comp (MeasurableEquiv.funUnique Unit _).measurableEmbedding fun p => f p.1
  refine h1.symm.trans ((integral_pi_shcherbinaTirozziAuxCavity_eq_smoothed (R := Unit) v q ρ hκ
    hq_t hu hu0 w (f := fun a => f (a ())) (hf.comp (measurable_pi_apply ()))).trans ?_)
  exact (measurePreserving_funUnique _ Unit).integral_comp
    (MeasurableEquiv.funUnique Unit _).measurableEmbedding f

end ModelEndpoint

end SpinGlasses
