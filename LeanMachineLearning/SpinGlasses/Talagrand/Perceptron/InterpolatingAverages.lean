/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingSmartPath

/-!
# Quenched replica averages along the `(s, t)`-smart path

Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 2.5 compares the average
`ν_s` of the interpolating Hamiltonian (2.76) (`SpinGlasses.interpFieldAvg`) with the average
`ν_{s,t}` of the `(s, t)`-smart path. This file names the latter and records its linearity,
monotonicity and terminal identity `ν_{s,1} = ν_s`.

## Main definitions

* `SpinGlasses.interpSPAvg`: the average `ν_{s,t}`.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Sections 2.4 and 2.5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace SpinGlasses

variable {M : ℕ} {R : Type*} [Fintype R]

/-! ### The average `ν_{s,t}` of the `(s, t)`-smart path -/

variable {N : ℕ}

/-- The quenched average `ν_{s,t}(G)` of a spin observable of the replicas `R`, with variance `v`
of the last-spin field. -/
noncomputable def interpSPAvg (u : ℝ → ℝ) (M : ℕ) (s q r : ℝ) (v : ℝ≥0) (t : ℝ)
    (G : (R → PerceptronSpin N) → ℝ) : ℝ :=
  ∫ ω, ∫ x : R → InterpSPState N M, G (fun l => (x l).1)
    ∂(Measure.pi fun _ : R => (interpSPBase N M).tilted (interpSPEnergy u s t q r ω))
    ∂(interpSPDisorder N M v)

/-- The defining formula of `interpSPAvg`, for rewriting. -/
theorem interpSPAvg_def (u : ℝ → ℝ) (M : ℕ) (s q r : ℝ) (v : ℝ≥0) (t : ℝ)
    (G : (R → PerceptronSpin N) → ℝ) :
    interpSPAvg u M s q r v t G =
      ∫ ω, ∫ x : R → InterpSPState N M, G (fun l => (x l).1)
        ∂(Measure.pi fun _ : R => (interpSPBase N M).tilted (interpSPEnergy u s t q r ω))
        ∂(interpSPDisorder N M v) := (rfl)

private lemma integrable_interpSPAvg {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ}
    (hB : ∀ x, u x ≤ B) (s q r : ℝ) (v : ℝ≥0) (t : ℝ) (G : (R → PerceptronSpin N) → ℝ) :
    Integrable (fun ω : InterpSPDisorder N M => ∫ x : R → InterpSPState N M, G (fun l => (x l).1)
        ∂(Measure.pi fun _ : R => (interpSPBase N M).tilted (interpSPEnergy u s t q r ω)))
      (interpSPDisorder N M v) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite G
  have hμ (ω : InterpSPDisorder N M) :=
    isProbabilityMeasure_tilted_interpSPEnergy (N := N) (M := M) hu hB s t q r ω
  have hm_E : Measurable fun p : InterpSPDisorder N M × InterpSPState N M =>
      interpSPEnergy u s t q r p.1 p.2 := by
    simp only [interpSPEnergy_def, interpSPField_def, smartPathFieldNoAux_eq]
    refine ((Finset.measurable_sum _ fun j _ => hu.comp (by fun_prop)).add ?_).add ?_
    · fun_prop
    · fun_prop
  have hGm : Measurable fun p : InterpSPDisorder N M × (R → InterpSPState N M) =>
      G (fun l => (p.2 l).1) :=
    (measurable_of_finite G).comp (measurable_pi_iff.2 fun l =>
      measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd))
  have hm := measurable_integral_pi_tilted (μ := interpSPBase N M) hm_E
    (G := fun _ x => G fun l => (x l).1) hGm
  exact Integrable.of_bound hm.aestronglyMeasurable |C| (ae_of_all _ fun _ => by
    rw [Real.norm_eq_abs]
    exact abs_integral_le_of_forall_abs_le _ fun _ => (hC _).trans (le_abs_self _))

theorem interpSPAvg_nonneg (u : ℝ → ℝ) (s q r : ℝ) (v : ℝ≥0) (t : ℝ)
    {G : (R → PerceptronSpin N) → ℝ} (hG : ∀ a, 0 ≤ G a) : 0 ≤ interpSPAvg u M s q r v t G := by
  rw [interpSPAvg_def]
  exact integral_nonneg fun _ => integral_nonneg fun _ => hG _

theorem interpSPAvg_mono {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s q r : ℝ) (v : ℝ≥0) (t : ℝ) {G₁ G₂ : (R → PerceptronSpin N) → ℝ}
    (hle : ∀ a, G₁ a ≤ G₂ a) :
    interpSPAvg u M s q r v t G₁ ≤ interpSPAvg u M s q r v t G₂ :=
  integral_interpSP_mono hu hB s t q r v hle

theorem interpSPAvg_add {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s q r : ℝ) (v : ℝ≥0) (t : ℝ) (G H : (R → PerceptronSpin N) → ℝ) :
    interpSPAvg u M s q r v t (fun a => G a + H a) =
      interpSPAvg u M s q r v t G + interpSPAvg u M s q r v t H := by
  simp only [interpSPAvg_def]
  have hin (F : (R → PerceptronSpin N) → ℝ) (ω : InterpSPDisorder N M) :
      Integrable (fun x : R → InterpSPState N M => F (fun l => (x l).1))
        (Measure.pi fun _ : R => (interpSPBase N M).tilted (interpSPEnergy u s t q r ω)) := by
    have := isProbabilityMeasure_tilted_interpSPEnergy hu hB s t q r ω
    obtain ⟨C, hC⟩ := exists_abs_le_of_finite F
    exact Integrable.of_bound
      ((measurable_of_finite F).comp (measurable_pi_iff.2 fun l =>
        measurable_fst.comp (measurable_pi_apply l))).aestronglyMeasurable
      C (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact hC _)
  simp only [fun ω => integral_add (hin G ω) (hin H ω)]
  exact integral_add (integrable_interpSPAvg hu hB s q r v t G)
    (integrable_interpSPAvg hu hB s q r v t H)

theorem interpSPAvg_const_mul (u : ℝ → ℝ) (s q r : ℝ) (v : ℝ≥0) (t c : ℝ)
    (G : (R → PerceptronSpin N) → ℝ) :
    interpSPAvg u M s q r v t (fun a => c * G a) = c * interpSPAvg u M s q r v t G := by
  simp only [interpSPAvg_def, integral_const_mul]

theorem interpSPAvg_neg (u : ℝ → ℝ) (s q r : ℝ) (v : ℝ≥0) (t : ℝ)
    (G : (R → PerceptronSpin N) → ℝ) :
    interpSPAvg u M s q r v t (fun a => -G a) = -interpSPAvg u M s q r v t G := by
  simpa only [neg_one_mul] using interpSPAvg_const_mul u s q r v t (-1) G

theorem abs_interpSPAvg_le {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s q r : ℝ) (v : ℝ≥0) (t : ℝ) {G H : (R → PerceptronSpin N) → ℝ} (h : ∀ a, |G a| ≤ H a) :
    |interpSPAvg u M s q r v t G| ≤ interpSPAvg u M s q r v t H := by
  refine abs_le.2 ⟨?_, interpSPAvg_mono hu hB s q r v t fun a => (le_abs_self _).trans (h a)⟩
  rw [← neg_le, ← interpSPAvg_neg]
  exact interpSPAvg_mono hu hB s q r v t fun a => (neg_le_abs _).trans (h a)

/-- **Terminal identity `ν_{s,1} = ν_s`** on spin observables. -/
theorem interpSPAvg_one {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s q r : ℝ) (v : ℝ≥0) (F : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    interpSPAvg u M s q r v 1
        (fun a => F fun l => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (a l).1 (a l).2) =
      interpFieldAvg u M s q r F :=
  integral_interpSP_one_eq hu hB s q r v F

end SpinGlasses
