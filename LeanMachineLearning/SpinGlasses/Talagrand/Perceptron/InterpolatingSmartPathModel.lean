/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.JointReplicaLaw
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaAverageContinuity
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingOverlap
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityTimeCovariance
public import TauCeti.Data.Finset.Option
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# The `(s, t)`-smart path for the `s`-interpolating Hamiltonian: definitions and averages

Talagrand Volume I, Section 2.4. This generalizes the smart path of Sections 2.2 and 2.3
(`SmartPathModel.lean`) to the `s`-interpolating Hamiltonian (2.76) for any `s ∈ [0, 1]`.

At parameters `(s, t, q, r)`:
* Quenched disorder: `ω = ((((g_old, a), z), z'_old), (y, z'_last))`, where
  `g_old : Fin M → Fin N → ℝ`, `a : Fin M → ℝ`, `z : Fin M → ℝ`, `z'_old : Fin N → ℝ` are i.i.d.
  standard Gaussians, `y ~ 𝒩(0, v)` (`v = (s * r).toNNReal`), and `z'_last ~ 𝒩(0, 1)`.
* Replica configuration: `(σ, ξ) ∈ PerceptronSpin N × (Fin M → Fin 2 → ℝ)`, where for each
  constraint `k`, `ξ k 0` is the Section 2.2 smart-path auxiliary Gaussian and `ξ k 1` is the
  Section 2.4 auxiliary Gaussian ("new spin").

## Main declarations

* `interpSPAvg`: the average `ν_{s,t}` of a function of the spins over the disorder and the
  replicas, with its linearity and monotonicity;
* `exists_isProbabilityMeasure_interpSPAvg_eq`: this average is the integral for one probability
  measure on the spins of the replicas;
* `continuousOn_interpSPAvg`: the average is continuous in `t ∈ [0, 1]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

universe uR

/-- Type of quenched disorders for the `(s, t)`-interpolating smart path on `N` old spins + `1`
last spin and `M` constraints: `(((g_old, a), z), z'_old)` paired with `(y, z'_last)`. -/
abbrev InterpSPDisorder (N M : ℕ) :=
  (((Fin M → Fin N → ℝ) × (Fin M → ℝ)) × (Fin M → ℝ)) × ((Fin N → ℝ) × (ℝ × ℝ))

/-- Type of per-replica states for the `(s, t)`-interpolating smart path. -/
abbrev InterpSPState (N M : ℕ) :=
  PerceptronSpin N × (Fin M → Fin 2 → ℝ)

/-- Base measure on `InterpSPState N M`: counting measure on `PerceptronSpin N` times standard
Gaussian measure on `Fin M → Fin 2 → ℝ`. -/
noncomputable def interpSPBase (N M : ℕ) : Measure (InterpSPState N M) :=
  (Measure.count : Measure (PerceptronSpin N)).prod
    (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin 2 => gaussianReal 0 1)

/-- The defining formula of `interpSPBase`, for rewriting. -/
theorem interpSPBase_def (N M : ℕ) :
    interpSPBase N M =
      (Measure.count : Measure (PerceptronSpin N)).prod
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin 2 => gaussianReal 0 1) := rfl

instance (N M : ℕ) : IsFiniteMeasure (interpSPBase N M) := by
  simp only [interpSPBase_def]; infer_instance

instance (N M : ℕ) : NeZero (interpSPBase N M) := by
  simp only [interpSPBase_def]
  have : NeZero (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin 2 => gaussianReal 0 1) :=
    inferInstance
  infer_instance

/-- Quenched disorder measure on `InterpSPDisorder N M` with last-field variance `v : ℝ≥0`. -/
noncomputable def interpSPDisorder (N M : ℕ) (v : ℝ≥0) : Measure (InterpSPDisorder N M) :=
  (((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
    (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
    (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
    ((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
      ((gaussianReal 0 v).prod (gaussianReal 0 1)))

/-- The defining formula of `interpSPDisorder`, for rewriting. -/
theorem interpSPDisorder_def (N M : ℕ) (v : ℝ≥0) :
    interpSPDisorder N M v =
      (((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
      ((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
        ((gaussianReal 0 v).prod (gaussianReal 0 1))) := rfl

instance (N M : ℕ) (v : ℝ≥0) : IsProbabilityMeasure (interpSPDisorder N M v) := by
  simp only [interpSPDisorder_def]; infer_instance

/-- Constraint field `S_{k, s, t}` of the `(s, t)`-interpolating smart path. -/
noncomputable def interpSPField {N M : ℕ} (s t q : ℝ)
    (ω : InterpSPDisorder N M) (x : InterpSPState N M) (k : Fin M) : ℝ :=
  Real.sqrt s * (smartPathFieldNoAux t (ω.1.1, ω.2.2.1) (x.1, 0) k +
      Real.sqrt ((1 - t) / (N + 1)) * x.2 k 0) +
    Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k 1)

/-- The defining formula of `interpSPField`, for rewriting. -/
theorem interpSPField_def {N M : ℕ} (s t q : ℝ) (ω : InterpSPDisorder N M) (x : InterpSPState N M)
    (k : Fin M) :
    interpSPField s t q ω x k =
      Real.sqrt s * (smartPathFieldNoAux t (ω.1.1, ω.2.2.1) (x.1, 0) k +
        Real.sqrt ((1 - t) / (N + 1)) * x.2 k 0) +
      Real.sqrt (1 - s) * (Real.sqrt q * ω.1.2 k + Real.sqrt (1 - q) * x.2 k 1) := rfl

/-- Energy `E_{s, t}` of the `(s, t)`-interpolating smart path. -/
noncomputable def interpSPEnergy {N M : ℕ} (u : ℝ → ℝ) (s t q r : ℝ)
    (ω : InterpSPDisorder N M) (x : InterpSPState N M) : ℝ :=
  (∑ k : Fin M, u (interpSPField s t q ω x k)) +
    (∑ i : Fin N, ((x.1.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2.1 i * Real.sqrt r) +
    ((x.1.2 : ℤ) : ℝ) * (Real.sqrt (1 - t) * ω.2.2.1 + Real.sqrt (1 - s) * ω.2.2.2 * Real.sqrt r)

/-- The defining formula of `interpSPEnergy`, for rewriting. -/
theorem interpSPEnergy_def {N M : ℕ} (u : ℝ → ℝ) (s t q r : ℝ) (ω : InterpSPDisorder N M)
    (x : InterpSPState N M) :
    interpSPEnergy u s t q r ω x =
      (∑ k : Fin M, u (interpSPField s t q ω x k)) +
      (∑ i : Fin N, ((x.1.1 i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2.1 i * Real.sqrt r) +
      ((x.1.2 : ℤ) : ℝ) * (Real.sqrt (1 - t) * ω.2.2.1 + Real.sqrt (1 - s) * ω.2.2.2 * Real.sqrt r)
        := rfl

/-- The constraint field is jointly measurable in the disorder and the state. -/
theorem measurable_interpSPField {N M : ℕ} (s t q : ℝ) (k : Fin M) :
    Measurable fun p : InterpSPDisorder N M × InterpSPState N M =>
      interpSPField s t q p.1 p.2 k := by
  simp only [interpSPField, smartPathFieldNoAux_eq]
  fun_prop

/-- The energy is jointly measurable in the disorder and the state. -/
theorem measurable_interpSPEnergy {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u)
    (s t q r : ℝ) :
    Measurable fun p : InterpSPDisorder N M × InterpSPState N M =>
      interpSPEnergy u s t q r p.1 p.2 := by
  simp only [interpSPEnergy_def]
  refine ((Finset.measurable_sum _ fun k _ =>
    hu.comp (measurable_interpSPField s t q k)).add ?_).add ?_
  · fun_prop
  · fun_prop

/-- The energy at a fixed disorder is measurable in the state. -/
theorem measurable_interpSPEnergy_slice {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u)
    (s t q r : ℝ) (ω : InterpSPDisorder N M) :
    Measurable (interpSPEnergy u s t q r ω) :=
  Measurable.of_uncurry_left (measurable_interpSPEnergy hu s t q r)

/-- An upper bound of the energy that does not depend on the state. -/
theorem interpSPEnergy_le {N M : ℕ} {u : ℝ → ℝ} {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s t q r : ℝ) (ω : InterpSPDisorder N M) (x : InterpSPState N M) :
    interpSPEnergy u s t q r ω x ≤
      M * B + (∑ i : Fin N, |Real.sqrt (1 - s) * ω.2.1 i * Real.sqrt r|) +
        (|Real.sqrt (1 - t)| * |ω.2.2.1| + |Real.sqrt (1 - s) * ω.2.2.2 * Real.sqrt r|) := by
  simp only [interpSPEnergy_def]
  refine add_le_add (add_le_add ((Finset.sum_le_sum fun _ _ => hB _).trans_eq (by simp)) ?_) ?_
  · refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
    simp only [abs_mul, abs_unit_intCast, one_mul, le_refl]
  · refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_unit_intCast, one_mul]
    exact (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) le_rfl)

/-- The Boltzmann weight is integrable for each disorder. -/
theorem integrable_exp_interpSPEnergy {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u)
    {B : ℝ} (hB : ∀ x, u x ≤ B) (s t q r : ℝ) (ω : InterpSPDisorder N M) :
    Integrable (fun x => Real.exp (interpSPEnergy u s t q r ω x)) (interpSPBase N M) :=
  integrable_exp_of_ae_le (measurable_interpSPEnergy_slice hu s t q r ω).aemeasurable
    (ae_of_all _ (interpSPEnergy_le hB s t q r ω))

/-- The Gibbs measure is a probability measure for each disorder. -/
theorem isProbabilityMeasure_tilted_interpSPEnergy {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u)
    {B : ℝ} (hB : ∀ x, u x ≤ B) (s t q r : ℝ) (ω : InterpSPDisorder N M) :
    IsProbabilityMeasure ((interpSPBase N M).tilted (interpSPEnergy u s t q r ω)) :=
  isProbabilityMeasure_tilted (integrable_exp_interpSPEnergy hu hB s t q r ω)


namespace InterpolatingNotation

/-- The Gibbs measure of the `(s, t)`-interpolating smart path at the disorder `ω`. -/
scoped notation "μₜ[" N ", " M ", " u ", " s ", " t ", " q ", " r "](" ω ")" =>
  Measure.tilted (interpSPBase N M) (interpSPEnergy u s t q r ω)

end InterpolatingNotation

open scoped InterpolatingNotation

/-! ### The average `ν_{s,t}` of a function of the spins -/

/-- The quenched average `ν_{s,t}(G)` of a spin observable `G` of the replicas `R`, with variance
`v` of the last-spin field. -/
noncomputable def interpSPAvg {N : ℕ} {R : Type uR} [Fintype R] (u : ℝ → ℝ) (M : ℕ) (s q r : ℝ)
    (v : ℝ≥0) (t : ℝ) (G : (R → PerceptronSpin N) → ℝ) : ℝ :=
  ∫ ω, ∫ x : R → InterpSPState N M, G (fun l => (x l).1)
    ∂(Measure.pi fun _ : R => μₜ[N, M, u, s, t, q, r](ω)) ∂(interpSPDisorder N M v)

/-- The defining formula of `interpSPAvg`, for rewriting. -/
theorem interpSPAvg_def {N : ℕ} {R : Type uR} [Fintype R] (u : ℝ → ℝ) (M : ℕ) (s q r : ℝ)
    (v : ℝ≥0) (t : ℝ) (G : (R → PerceptronSpin N) → ℝ) :
    interpSPAvg u M s q r v t G =
      ∫ ω, ∫ x : R → InterpSPState N M, G (fun l => (x l).1)
        ∂(Measure.pi fun _ : R => μₜ[N, M, u, s, t, q, r](ω)) ∂(interpSPDisorder N M v) := rfl

/-- **The law of the spins under disorder and replicas:** one probability measure on the spins of
the replicas represents `ν_{s,t}(G)` for all functions `G` of the spins. Linearity, monotonicity and
the Cauchy-Schwarz inequality for these averages are then the ones of an integral. -/
theorem exists_isProbabilityMeasure_interpSPAvg_eq {N M : ℕ} {R : Type uR} [Fintype R]
    {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B) (s t q r : ℝ) (v : ℝ≥0) :
    ∃ ν : Measure (R → PerceptronSpin N), IsProbabilityMeasure ν ∧
      ∀ G : (R → PerceptronSpin N) → ℝ, interpSPAvg u M s q r v t G = ∫ σ, G σ ∂ν := by
  obtain ⟨Q, hQ, h⟩ := exists_forall_integral_integral_pi_tilted_eq (ι := R) (μ := interpSPBase N M)
    (measurable_interpSPEnergy (N := N) (M := M) hu s t q r) (interpSPDisorder N M v)
  have hS : Measurable fun (p : InterpSPDisorder N M × (R → InterpSPState N M)) (l : R) =>
      (p.2 l).1 := by fun_prop
  have hG (G : (R → PerceptronSpin N) → ℝ) :
      interpSPAvg u M s q r v t G = ∫ σ, G σ ∂(Q.map fun p l => (p.2 l).1) := by
    obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |G x|
    rw [integral_map hS.aemeasurable (measurable_of_finite G).aestronglyMeasurable]
    exact h (G := fun _ x => G fun l => (x l).1)
      ((measurable_of_finite G).comp hS).stronglyMeasurable fun _ _ => hC _
  have := Measure.isFiniteMeasure_map Q fun p : InterpSPDisorder N M × (R → InterpSPState N M) =>
    fun l => (p.2 l).1
  refine ⟨_, ⟨?_⟩, hG⟩
  have hω (ω : InterpSPDisorder N M) := isProbabilityMeasure_tilted_interpSPEnergy hu hB s t q r ω
  have h1 := hG fun _ => 1
  simp only [interpSPAvg_def, integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  rwa [eq_comm, measureReal_def, ENNReal.toReal_eq_one_iff] at h1

theorem interpSPAvg_nonneg {N M : ℕ} {R : Type uR} [Fintype R] (u : ℝ → ℝ) (s q r : ℝ) (v : ℝ≥0)
    (t : ℝ) {G : (R → PerceptronSpin N) → ℝ} (hG : ∀ a, 0 ≤ G a) :
    0 ≤ interpSPAvg u M s q r v t G :=
  integral_nonneg fun _ => integral_nonneg fun _ => hG _

theorem interpSPAvg_mono {N M : ℕ} {R : Type uR} [Fintype R] {u : ℝ → ℝ} (hu : Measurable u)
    {B : ℝ} (hB : ∀ x, u x ≤ B) (s q r : ℝ) (v : ℝ≥0) (t : ℝ)
    {G₁ G₂ : (R → PerceptronSpin N) → ℝ} (hle : ∀ a, G₁ a ≤ G₂ a) :
    interpSPAvg u M s q r v t G₁ ≤ interpSPAvg u M s q r v t G₂ := by
  obtain ⟨ν, _, hν⟩ := exists_isProbabilityMeasure_interpSPAvg_eq (N := N) (M := M)
    (R := R) hu hB s t q r v
  rw [hν, hν]
  exact integral_mono .of_finite .of_finite hle

theorem interpSPAvg_add {N M : ℕ} {R : Type uR} [Fintype R] {u : ℝ → ℝ} (hu : Measurable u)
    {B : ℝ} (hB : ∀ x, u x ≤ B) (s q r : ℝ) (v : ℝ≥0) (t : ℝ)
    (G H : (R → PerceptronSpin N) → ℝ) :
    interpSPAvg u M s q r v t (fun a => G a + H a) =
      interpSPAvg u M s q r v t G + interpSPAvg u M s q r v t H := by
  obtain ⟨ν, _, hν⟩ := exists_isProbabilityMeasure_interpSPAvg_eq (N := N) (M := M)
    (R := R) hu hB s t q r v
  rw [hν, hν, hν]
  exact integral_add .of_finite .of_finite

theorem interpSPAvg_const_mul {N M : ℕ} {R : Type uR} [Fintype R] (u : ℝ → ℝ) (s q r : ℝ)
    (v : ℝ≥0) (t c : ℝ) (G : (R → PerceptronSpin N) → ℝ) :
    interpSPAvg u M s q r v t (fun a => c * G a) = c * interpSPAvg u M s q r v t G := by
  simp only [interpSPAvg_def, integral_const_mul]

theorem interpSPAvg_neg {N M : ℕ} {R : Type uR} [Fintype R] (u : ℝ → ℝ) (s q r : ℝ) (v : ℝ≥0)
    (t : ℝ) (G : (R → PerceptronSpin N) → ℝ) :
    interpSPAvg u M s q r v t (fun a => -G a) = -interpSPAvg u M s q r v t G := by
  simpa only [neg_one_mul] using interpSPAvg_const_mul u s q r v t (-1) G

theorem abs_interpSPAvg_le {N M : ℕ} {R : Type uR} [Fintype R] {u : ℝ → ℝ} (hu : Measurable u)
    {B : ℝ} (hB : ∀ x, u x ≤ B) (s q r : ℝ) (v : ℝ≥0) (t : ℝ)
    {G H : (R → PerceptronSpin N) → ℝ} (h : ∀ a, |G a| ≤ H a) :
    |interpSPAvg u M s q r v t G| ≤ interpSPAvg u M s q r v t H := by
  refine abs_le.2 ⟨?_, interpSPAvg_mono hu hB s q r v t fun a => (le_abs_self _).trans (h a)⟩
  rw [← neg_le, ← interpSPAvg_neg]
  exact interpSPAvg_mono hu hB s q r v t fun a => (neg_le_abs _).trans (h a)

/-- Continuity of `t ↦ ν_{s,t}(f)` on `[0, 1]`. -/
theorem continuousOn_interpSPAvg {N M : ℕ} {R : Type uR} [Fintype R]
    {u : ℝ → ℝ} (hu : Continuous u) {B : ℝ} (hB : ∀ x, |u x| ≤ B)
    (s q r : ℝ) (v : ℝ≥0) (f : (R → PerceptronSpin N) → ℝ) :
    ContinuousOn (fun t => interpSPAvg u M s q r v t f)
      (Icc (0 : ℝ) 1) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |f x|
  have hB' x : u x ≤ B := le_of_abs_le (hB x)
  have hf : Measurable fun x : R → InterpSPState N M => f fun l => (x l).1 :=
    (measurable_of_finite f).comp (by fun_prop)
  refine continuousOn_of_dominated (bound := fun _ => C) (fun t _ =>
      (measurable_integral_pi_tilted (measurable_interpSPEnergy hu.measurable s t q r)
        (hf.comp measurable_snd)).aestronglyMeasurable)
    (fun t _ => ae_of_all _ fun ω => ?_) (integrable_const _) (ae_of_all _ fun ω => ?_)
  · have := isProbabilityMeasure_tilted_interpSPEnergy hu.measurable hB' s t q r ω
    exact abs_integral_le_of_forall_abs_le _ fun _ => hC _
  · refine continuousOn_integral_pi_tilted_of_le
      (fun t _ => (measurable_interpSPEnergy_slice hu.measurable s t q r ω).aemeasurable)
      (fun x => Continuous.continuousOn ?_) (C := M * B +
        (∑ i : Fin N, |Real.sqrt (1 - s) * ω.2.1 i * Real.sqrt r|) +
        (1 * |ω.2.2.1| + |Real.sqrt (1 - s) * ω.2.2.2 * Real.sqrt r|))
      (fun t ht x => (interpSPEnergy_le hB' s t q r ω x).trans ?_)
      (fun _ _ => hf.aestronglyMeasurable) (fun _ => continuousOn_const) fun _ _ _ => hC _
    · simp only [interpSPEnergy_def, interpSPField_def, smartPathFieldNoAux_eq]
      fun_prop
    · gcongr
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
      linarith [ht.1]

end SpinGlasses
