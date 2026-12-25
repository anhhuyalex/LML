/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.AEStronglyMeasurableDeriv
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedSmul
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.GibbsAverages
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The perceptron smart path: the named objects

Talagrand Section 2.2, (2.15)--(2.16) and (2.27)--(2.28). A configuration is a pair of a spin
`σ = (old spins, last spin)` and the auxiliary Gaussian vector `ξ`; the quenched disorder is
`ω = ((g, a), y)` (old rows, last disorder coordinates, last field). These objects occur in every
statement about the path, so they are defined once here:

* the types `PerceptronSpin`, `SmartPathState`, `SmartPathDisorder`;
* the field `smartPathField`, the energy `smartPathEnergy` and the three pieces of its derivative
  `smartPathEnergyDerivA`, `smartPathEnergyDerivXi`, `smartPathEnergyDerivY`;
* the path without auxiliary spins `smartPathFieldNoAux`, `smartPathEnergyNoAux`;
* the laws `smartPathBase` and `smartPathDisorder`;
* the potential hypotheses `SmartPathPotential` and `SmartPathPotential₂`;
* the two interaction kernels of Proposition 2.2.3.

The Gibbs measure is not given a name: it is `(smartPathBase N M).tilted (smartPathEnergy u s ω)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace SpinGlasses

/-- The cast `ℤˣ → ℝ` of a spin is measurable. -/
@[fun_prop]
theorem measurable_units_cast : Measurable (fun ε : ℤˣ => ((ε : ℤ) : ℝ)) :=
  measurable_of_countable _

/-! ### Types -/

/-- Old spins and the last spin. -/
abbrev PerceptronSpin (N : ℕ) := (Fin N → ℤˣ) × ℤˣ

/-- The smart-path configuration: spins and the auxiliary Gaussian coordinates `ξ`. -/
abbrev SmartPathState (N M : ℕ) := PerceptronSpin N × (Fin M → ℝ)

/-- Quenched disorder `((g, a), y)`. -/
abbrev SmartPathDisorder (N M : ℕ) := ((Fin M → Fin N → ℝ) × (Fin M → ℝ)) × ℝ

/-! ### Fields, energies and the energy derivative -/

/-- The smart-path field without auxiliary spins (Talagrand (2.14)). -/
noncomputable def smartPathFieldNoAux {N M : ℕ} (s : ℝ) (ω : SmartPathDisorder N M)
    (x : SmartPathState N M) (k : Fin M) : ℝ :=
  (Real.sqrt (N + 1 : ℕ))⁻¹ * (∑ i, ω.1.1 k i * ((x.1.1 i : ℤ) : ℝ)) +
    Real.sqrt (s / (N + 1)) * ω.1.2 k * ((x.1.2 : ℤ) : ℝ)

/-- The smart-path field `S_{k,s}` of (2.15): the field without auxiliary spins plus the
auxiliary term `√((1 - s) / (N + 1)) ξ_k`. -/
noncomputable def smartPathField {N M : ℕ} (s : ℝ) (ω : SmartPathDisorder N M)
    (x : SmartPathState N M) (k : Fin M) : ℝ :=
  smartPathFieldNoAux s ω x k + Real.sqrt ((1 - s) / (N + 1)) * x.2 k

/-- The smart-path energy `-H_{N,M,s}` of (2.16). -/
noncomputable def smartPathEnergy {N M : ℕ} (u : ℝ → ℝ) (s : ℝ) (ω : SmartPathDisorder N M)
    (x : SmartPathState N M) : ℝ :=
  ((x.1.2 : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 + ∑ k, u (smartPathField s ω x k)

/-- The smart-path energy for a general function `V` of the field vector `(S_{k,s})_k`:
`ε √(1 - s) y + V(S_{·,s})`. Chapter 2 has `V(S) = ∑_k u(S_k)` (`smartPathEnergy`,
`smartPathEnergy_eq_smartPathFieldEnergy`); the V-statistics model of Chapter 5 (5.11) has
`V(S) = N⁻¹ ∑_{k₁ < k₂} u(S_{k₁}, S_{k₂})`. -/
noncomputable def smartPathFieldEnergy {N M : ℕ} (V : (Fin M → ℝ) → ℝ) (s : ℝ)
    (ω : SmartPathDisorder N M) (x : SmartPathState N M) : ℝ :=
  ((x.1.2 : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 + V fun k => smartPathField s ω x k

/-- The energy of the path without auxiliary spins (Talagrand (2.14)). -/
noncomputable def smartPathEnergyNoAux {N M : ℕ} (u : ℝ → ℝ) (s : ℝ)
    (ω : SmartPathDisorder N M) (x : SmartPathState N M) : ℝ :=
  ((x.1.2 : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 + ∑ k, u (smartPathFieldNoAux s ω x k)

/-- The quenched-disorder (`a`) component of the derivative (2.27) of the energy. -/
noncomputable def smartPathEnergyDerivA {N M : ℕ} (u : ℝ → ℝ) (s : ℝ)
    (ω : SmartPathDisorder N M) (x : SmartPathState N M) : ℝ :=
  ∑ k, deriv u (smartPathField s ω x k) * ((1 / (2 * Real.sqrt (N + 1 : ℕ))) *
    (ω.1.2 k * ((x.1.2 : ℤ) : ℝ) / Real.sqrt s))

/-- The auxiliary-coordinate (`ξ`) component of the derivative (2.27) of the energy. -/
noncomputable def smartPathEnergyDerivXi {N M : ℕ} (u : ℝ → ℝ) (s : ℝ)
    (ω : SmartPathDisorder N M) (x : SmartPathState N M) : ℝ :=
  ∑ k, deriv u (smartPathField s ω x k) * ((1 / (2 * Real.sqrt (N + 1 : ℕ))) *
    (- x.2 k / Real.sqrt (1 - s)))

/-- The last-field (`Y`) component of the derivative (2.27) of the energy. -/
noncomputable def smartPathEnergyDerivY {N M : ℕ} (s : ℝ) (ω : SmartPathDisorder N M)
    (x : SmartPathState N M) : ℝ :=
  -((x.1.2 : ℤ) : ℝ) * ω.2 / (2 * Real.sqrt (1 - s))

/-! ### Equation lemmas

These state the defining formulas once, so that proofs rewrite with a named lemma instead of
unfolding the definitions. -/

section Equations

variable {N M : ℕ}

theorem smartPathFieldNoAux_eq (s : ℝ) (ω : SmartPathDisorder N M) (x : SmartPathState N M)
    (k : Fin M) : smartPathFieldNoAux s ω x k =
      (Real.sqrt (N + 1 : ℕ))⁻¹ * (∑ i, ω.1.1 k i * ((x.1.1 i : ℤ) : ℝ)) +
        Real.sqrt (s / (N + 1)) * ω.1.2 k * ((x.1.2 : ℤ) : ℝ) := rfl

theorem smartPathField_eq (s : ℝ) (ω : SmartPathDisorder N M) (x : SmartPathState N M)
    (k : Fin M) : smartPathField s ω x k =
      smartPathFieldNoAux s ω x k + Real.sqrt ((1 - s) / (N + 1)) * x.2 k := rfl

theorem smartPathEnergy_eq (u : ℝ → ℝ) (s : ℝ) (ω : SmartPathDisorder N M)
    (x : SmartPathState N M) : smartPathEnergy u s ω x =
      ((x.1.2 : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 + ∑ k, u (smartPathField s ω x k) := rfl

theorem smartPathFieldEnergy_eq (V : (Fin M → ℝ) → ℝ) (s : ℝ) (ω : SmartPathDisorder N M)
    (x : SmartPathState N M) : smartPathFieldEnergy V s ω x =
      ((x.1.2 : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 + V (fun k => smartPathField s ω x k) := rfl

/-- The Chapter 2 energy is the general field energy of `V(S) = ∑_k u(S_k)`. -/
theorem smartPathEnergy_eq_smartPathFieldEnergy (u : ℝ → ℝ) :
    smartPathEnergy (N := N) (M := M) u = smartPathFieldEnergy fun S => ∑ k, u (S k) := rfl

theorem smartPathEnergyNoAux_eq (u : ℝ → ℝ) (s : ℝ) (ω : SmartPathDisorder N M)
    (x : SmartPathState N M) : smartPathEnergyNoAux u s ω x =
      ((x.1.2 : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 + ∑ k, u (smartPathFieldNoAux s ω x k) := rfl

theorem smartPathEnergyDerivA_def (u : ℝ → ℝ) (s : ℝ) (ω : SmartPathDisorder N M)
    (x : SmartPathState N M) :
    smartPathEnergyDerivA u s ω x = ∑ k, deriv u (smartPathField s ω x k) *
      ((1 / (2 * Real.sqrt (N + 1 : ℕ))) * (ω.1.2 k * ((x.1.2 : ℤ) : ℝ) / Real.sqrt s)) := rfl

theorem smartPathEnergyDerivXi_def (u : ℝ → ℝ) (s : ℝ) (ω : SmartPathDisorder N M)
    (x : SmartPathState N M) :
    smartPathEnergyDerivXi u s ω x = ∑ k, deriv u (smartPathField s ω x k) *
      ((1 / (2 * Real.sqrt (N + 1 : ℕ))) * (- x.2 k / Real.sqrt (1 - s))) := rfl

theorem smartPathEnergyDerivY_def (s : ℝ) (ω : SmartPathDisorder N M) (x : SmartPathState N M) :
    smartPathEnergyDerivY s ω x = -((x.1.2 : ℤ) : ℝ) * ω.2 / (2 * Real.sqrt (1 - s)) := rfl

end Equations

/-! ### General field energies (Talagrand Chapter 5)

For the energy `ε √(1 - s) y + V(S_{·,s})` of `smartPathFieldEnergy V`, the derivative of the
energy involves the partial derivatives `V' k = ∂_k V`, and the integrations by parts involve the
second partials `V'' k = ∂_k ∂_k V`. The perceptron energy `∑_k u(S_k)` is the case
`V' k S = u'(S_k)`, `V'' k S = u''(S_k)` (`SmartPathPotential₂.toField`), and the perceptron
objects below are the general ones at these partials, by definition. -/

/-- The quenched-disorder (`a`) component of the energy derivative for a general field energy:
`∑_k ∂_kV(S_s) · a_k ε / (2 √(N+1) √s)`. -/
noncomputable def smartPathFieldEnergyDerivA {N M : ℕ} (V' : Fin M → (Fin M → ℝ) → ℝ) (s : ℝ)
    (ω : SmartPathDisorder N M) (x : SmartPathState N M) : ℝ :=
  ∑ k, V' k (smartPathField s ω x) * ((1 / (2 * Real.sqrt (N + 1 : ℕ))) *
    (ω.1.2 k * ((x.1.2 : ℤ) : ℝ) / Real.sqrt s))

/-- The auxiliary-coordinate (`ξ`) component of the energy derivative for a general field energy:
`∑_k ∂_kV(S_s) · (-ξ_k) / (2 √(N+1) √(1-s))`. -/
noncomputable def smartPathFieldEnergyDerivXi {N M : ℕ} (V' : Fin M → (Fin M → ℝ) → ℝ) (s : ℝ)
    (ω : SmartPathDisorder N M) (x : SmartPathState N M) : ℝ :=
  ∑ k, V' k (smartPathField s ω x) * ((1 / (2 * Real.sqrt (N + 1 : ℕ))) *
    (- x.2 k / Real.sqrt (1 - s)))

/-- Cross-replica interaction kernel for a general field energy, (5.15):
`ε_x ε_y ∂_kV(S_t(x)) ∂_kV(S_t(y))`. -/
noncomputable def smartPathFieldKernel {N M : ℕ} (V' : Fin M → (Fin M → ℝ) → ℝ) (t : ℝ)
    (ω : SmartPathDisorder N M) (k : Fin M) (x y : SmartPathState N M) : ℝ :=
  ((x.1.2 : ℤ) : ℝ) * ((y.1.2 : ℤ) : ℝ) * V' k (smartPathField t ω x) *
    V' k (smartPathField t ω y)

section FieldEquations

variable {N M : ℕ}

theorem smartPathFieldEnergyDerivA_def (V' : Fin M → (Fin M → ℝ) → ℝ) (s : ℝ)
    (ω : SmartPathDisorder N M) (x : SmartPathState N M) :
    smartPathFieldEnergyDerivA V' s ω x = ∑ k, V' k (smartPathField s ω x) *
      ((1 / (2 * Real.sqrt (N + 1 : ℕ))) * (ω.1.2 k * ((x.1.2 : ℤ) : ℝ) / Real.sqrt s)) := rfl

theorem smartPathFieldEnergyDerivXi_def (V' : Fin M → (Fin M → ℝ) → ℝ) (s : ℝ)
    (ω : SmartPathDisorder N M) (x : SmartPathState N M) :
    smartPathFieldEnergyDerivXi V' s ω x = ∑ k, V' k (smartPathField s ω x) *
      ((1 / (2 * Real.sqrt (N + 1 : ℕ))) * (- x.2 k / Real.sqrt (1 - s))) := rfl

theorem smartPathFieldKernel_eq (V' : Fin M → (Fin M → ℝ) → ℝ) (t : ℝ)
    (ω : SmartPathDisorder N M) (k : Fin M) (x y : SmartPathState N M) :
    smartPathFieldKernel V' t ω k x y = ((x.1.2 : ℤ) : ℝ) * ((y.1.2 : ℤ) : ℝ) *
      V' k (smartPathField t ω x) * V' k (smartPathField t ω y) := rfl

/-- The perceptron `a`-part is the general one at the partials `u'(S_k)`. -/
theorem smartPathEnergyDerivA_eq_field (u : ℝ → ℝ) :
    smartPathEnergyDerivA (N := N) (M := M) u =
      smartPathFieldEnergyDerivA fun k S => deriv u (S k) := rfl

/-- The perceptron `ξ`-part is the general one at the partials `u'(S_k)`. -/
theorem smartPathEnergyDerivXi_eq_field (u : ℝ → ℝ) :
    smartPathEnergyDerivXi (N := N) (M := M) u =
      smartPathFieldEnergyDerivXi fun k S => deriv u (S k) := rfl

end FieldEquations

/-! ### Measurability -/

section Measurability

variable {N M : ℕ}

@[fun_prop]
theorem measurable_smartPathFieldNoAux (s : ℝ) (k : Fin M) :
    Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      smartPathFieldNoAux s p.1 p.2 k := by
  simp only [smartPathFieldNoAux_eq]
  fun_prop

@[fun_prop]
theorem measurable_smartPathField (s : ℝ) (k : Fin M) :
    Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      smartPathField s p.1 p.2 k := by
  simp only [smartPathField_eq, smartPathFieldNoAux_eq]
  fun_prop

@[fun_prop]
theorem measurable_smartPathEnergy {u : ℝ → ℝ} (hu : Measurable u) (s : ℝ) :
    Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      smartPathEnergy u s p.1 p.2 := by
  simp only [smartPathEnergy_eq, smartPathField_eq, smartPathFieldNoAux_eq]
  fun_prop

@[fun_prop]
theorem measurable_smartPathFieldEnergy {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) (s : ℝ) :
    Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      smartPathFieldEnergy V s p.1 p.2 := by
  simp only [smartPathFieldEnergy_eq]
  exact (by fun_prop : Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
    ((p.2.1.2 : ℤ) : ℝ) * Real.sqrt (1 - s) * p.1.2).add
    (hV.comp (Measurable.of_eval fun k => measurable_smartPathField s k))

@[fun_prop]
theorem measurable_smartPathEnergyNoAux {u : ℝ → ℝ} (hu : Measurable u) (s : ℝ) :
    Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      smartPathEnergyNoAux u s p.1 p.2 := by
  simp only [smartPathEnergyNoAux_eq, smartPathFieldNoAux_eq]
  fun_prop

/-- The field vector is jointly measurable in the disorder and the configuration. -/
theorem measurable_smartPathField_vec (s : ℝ) :
    Measurable fun p : SmartPathDisorder N M × SmartPathState N M => smartPathField s p.1 p.2 :=
  Measurable.of_eval fun k => measurable_smartPathField s k

theorem measurable_smartPathFieldEnergyDerivA {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV' : ∀ k, Measurable (V' k)) (s : ℝ) :
    Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      smartPathFieldEnergyDerivA V' s p.1 p.2 := by
  simp only [smartPathFieldEnergyDerivA_def]
  exact Finset.measurable_sum _ fun k _ =>
    ((hV' k).comp (measurable_smartPathField_vec s)).mul (by fun_prop)

theorem measurable_smartPathFieldEnergyDerivXi {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV' : ∀ k, Measurable (V' k)) (s : ℝ) :
    Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      smartPathFieldEnergyDerivXi V' s p.1 p.2 := by
  simp only [smartPathFieldEnergyDerivXi_def]
  exact Finset.measurable_sum _ fun k _ =>
    ((hV' k).comp (measurable_smartPathField_vec s)).mul (by fun_prop)

@[fun_prop]
theorem measurable_smartPathEnergyDerivA (u : ℝ → ℝ) (s : ℝ) :
    Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      smartPathEnergyDerivA u s p.1 p.2 :=
  measurable_smartPathFieldEnergyDerivA
    (fun k => (measurable_deriv u).comp (measurable_pi_apply k)) s

@[fun_prop]
theorem measurable_smartPathEnergyDerivXi (u : ℝ → ℝ) (s : ℝ) :
    Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      smartPathEnergyDerivXi u s p.1 p.2 :=
  measurable_smartPathFieldEnergyDerivXi
    (fun k => (measurable_deriv u).comp (measurable_pi_apply k)) s

@[fun_prop]
theorem measurable_smartPathEnergyDerivY (s : ℝ) :
    Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      smartPathEnergyDerivY s p.1 p.2 := by
  simp only [smartPathEnergyDerivY_def]
  fun_prop

/-- The energy for a fixed disorder is measurable in the configuration. -/
theorem measurable_smartPathEnergy_slice {u : ℝ → ℝ} (hu : Measurable u) (s : ℝ)
    (ω : SmartPathDisorder N M) :
    Measurable (smartPathEnergy u s ω) := by fun_prop

theorem measurable_smartPathFieldEnergy_slice {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) (s : ℝ)
    (ω : SmartPathDisorder N M) :
    Measurable (smartPathFieldEnergy V s ω) := by fun_prop

/-- The energy derivative `E'_a + E'_ξ + E'_Y` is jointly measurable in the disorder and the
configuration. -/
theorem measurable_smartPathEnergyDeriv (u : ℝ → ℝ) (s : ℝ) :
    Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      smartPathEnergyDerivA u s p.1 p.2 + smartPathEnergyDerivXi u s p.1 p.2 +
        smartPathEnergyDerivY s p.1 p.2 :=
  ((measurable_smartPathEnergyDerivA u s).add (measurable_smartPathEnergyDerivXi u s)).add
    (measurable_smartPathEnergyDerivY s)

@[fun_prop]
theorem measurable_smartPathEnergyDerivA_slice (u : ℝ → ℝ) (s : ℝ) (ω : SmartPathDisorder N M) :
    Measurable (smartPathEnergyDerivA u s ω) :=
  Measurable.of_uncurry_left (f := smartPathEnergyDerivA u s) (measurable_smartPathEnergyDerivA u s)

@[fun_prop]
theorem measurable_smartPathEnergyDerivXi_slice (u : ℝ → ℝ) (s : ℝ) (ω : SmartPathDisorder N M) :
    Measurable (smartPathEnergyDerivXi u s ω) :=
  Measurable.of_uncurry_left (f := smartPathEnergyDerivXi u s)
    (measurable_smartPathEnergyDerivXi u s)

@[fun_prop]
theorem measurable_smartPathEnergyDerivY_slice (s : ℝ) (ω : SmartPathDisorder N M) :
    Measurable (smartPathEnergyDerivY s ω) :=
  Measurable.of_uncurry_left (f := smartPathEnergyDerivY s) (measurable_smartPathEnergyDerivY s)

/-- The energy derivative for a fixed disorder is measurable in the configuration. -/
theorem measurable_smartPathEnergyDeriv_slice (u : ℝ → ℝ) (s : ℝ) (ω : SmartPathDisorder N M) :
    Measurable fun x : SmartPathState N M => smartPathEnergyDerivA u s ω x +
      smartPathEnergyDerivXi u s ω x + smartPathEnergyDerivY s ω x :=
  ((measurable_smartPathEnergyDerivA_slice u s ω).add
    (measurable_smartPathEnergyDerivXi_slice u s ω)).add
    (measurable_smartPathEnergyDerivY_slice s ω)

/-- The energy derivative `E'_a + E'_ξ + E'_Y` of a field energy with measurable partials, for a
fixed disorder, is measurable in the configuration. -/
theorem measurable_smartPathFieldEnergyDeriv_slice {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV' : ∀ k, Measurable (V' k)) (s : ℝ) (ω : SmartPathDisorder N M) :
    Measurable fun x : SmartPathState N M => smartPathFieldEnergyDerivA V' s ω x +
      smartPathFieldEnergyDerivXi V' s ω x + smartPathEnergyDerivY s ω x :=
  ((Measurable.of_uncurry_left (f := smartPathFieldEnergyDerivA V' s)
    (measurable_smartPathFieldEnergyDerivA hV' s)).add
    (Measurable.of_uncurry_left (f := smartPathFieldEnergyDerivXi V' s)
      (measurable_smartPathFieldEnergyDerivXi hV' s))).add
    (measurable_smartPathEnergyDerivY_slice s ω)

theorem measurable_smartPathFieldEnergyDeriv {V' : Fin M → (Fin M → ℝ) → ℝ}
    (hV' : ∀ k, Measurable (V' k)) (s : ℝ) :
    Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      smartPathFieldEnergyDerivA V' s p.1 p.2 + smartPathFieldEnergyDerivXi V' s p.1 p.2 +
        smartPathEnergyDerivY s p.1 p.2 :=
  ((measurable_smartPathFieldEnergyDerivA hV' s).add
    (measurable_smartPathFieldEnergyDerivXi hV' s)).add (measurable_smartPathEnergyDerivY s)

end Measurability

/-! ### Laws -/

/-- Counting measure on spins times standard Gaussian auxiliary coordinates. -/
noncomputable def smartPathBase (N M : ℕ) : Measure (SmartPathState N M) :=
  (Measure.count : Measure (PerceptronSpin N)).prod
    (Measure.pi fun _ : Fin M => gaussianReal 0 1)

theorem smartPathBase_eq (N M : ℕ) : smartPathBase N M =
    (Measure.count : Measure (PerceptronSpin N)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1) := rfl

instance (N M : ℕ) : IsFiniteMeasure (smartPathBase N M) := by
  rw [smartPathBase_eq]; infer_instance

instance (N M : ℕ) : NeZero (smartPathBase N M) := by
  rw [smartPathBase_eq]; infer_instance

/-! #### The spin law as a parameter

The Gibbs measures of the smart path only use that the spin part of the base law is a finite
nonzero measure `ρ` (the counting measure in Chapter 2): the generalized statements are written
for `ρ.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)`, of which `smartPathBase N M` is the
case `ρ = count` (`smartPathBase_eq`). A spin law `ρ` with density `exp (∑ σ_i b_i)` with respect
to counting measure absorbs an external field `b` (Section 5.5, (5.87)), by `tilted_tilted`. -/

/-- The smart-path base law with the spin law `ρ`: `ρ ⊗ γ^M` (`smartPathBase N M` is the case of
the counting measure).  This is a global (not `scoped`) notation: in a `namespace SpinGlasses`
file that opens a nested namespace (such as `InterpTimeNotation`), a scoped notation of
`SpinGlasses` is activated twice and every use becomes ambiguous. -/
notation "smartBase[" ρ ", " M "]" =>
  Measure.prod ρ (Measure.pi fun _ : Fin M => gaussianReal 0 1)

section SpinLaw

variable {N M : ℕ} (ρ : Measure (PerceptronSpin N)) [IsFiniteMeasure ρ] [NeZero ρ]

/-- A finite nonzero spin law times the Gaussian law is its total mass times the base law with the
normalized spin law.  For `ρ` the counting measure, `smartPathBase N M` is `2^{N+1}` times the
base law with the uniform spin law. -/
theorem prod_spin_gaussian_eq_smul :
    ρ.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1) =
      (ρ Set.univ) •
        (((ρ Set.univ)⁻¹ • ρ).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
  have hρ : ρ Set.univ ≠ 0 := by simpa using NeZero.ne ρ
  rw [Measure.prod_smul_left, smul_smul, ENNReal.mul_inv_cancel hρ (measure_ne_top _ _), one_smul]

/-- The Gibbs measure does not depend on the scale of the spin law.  In particular
`smartPathBase N M` and the base law with the uniform spin law give the same Gibbs measure. -/
theorem prod_spin_gaussian_tilted_eq (E : SmartPathState N M → ℝ) :
    (ρ.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted E =
      (((ρ Set.univ)⁻¹ • ρ).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted E := by
  rw [prod_spin_gaussian_eq_smul ρ, Measure.tilted_smul_measure _ _ (by simpa using NeZero.ne ρ)
    (measure_ne_top _ _)]

end SpinLaw

/-- Quenched disorder law: old rows `Pold`, standard Gaussian `a`, and `y ∼ 𝒩(0, v)`. -/
noncomputable def smartPathDisorder {N M : ℕ} (Pold : Measure (Fin M → Fin N → ℝ))
    (v : ℝ≥0) : Measure (SmartPathDisorder N M) :=
  (Pold.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod (gaussianReal 0 v)

theorem smartPathDisorder_eq {N M : ℕ} (Pold : Measure (Fin M → Fin N → ℝ)) (v : ℝ≥0) :
    smartPathDisorder Pold v =
      (Pold.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod (gaussianReal 0 v) := rfl

/-- The smart-path quenched disorder law is finite when the old-row law `Pold` is. -/
instance {N M : ℕ} (Pold : Measure (Fin M → Fin N → ℝ)) [IsFiniteMeasure Pold] (v : ℝ≥0) :
    IsFiniteMeasure (smartPathDisorder Pold v) := by
  rw [smartPathDisorder_eq]; infer_instance

/-- The smart-path quenched disorder law is a probability measure when the old-row law `Pold` is:
it is the product of `Pold`, the standard Gaussian on the new row and `𝒩(0, v)`. -/
instance {N M : ℕ} (Pold : Measure (Fin M → Fin N → ℝ)) [IsProbabilityMeasure Pold] (v : ℝ≥0) :
    IsProbabilityMeasure (smartPathDisorder Pold v) := by
  rw [smartPathDisorder_eq]; infer_instance

/-! ### Potential hypotheses -/

/-- The potential hypotheses of (2.7) used by the smart-path derivative: differentiable,
`|u| ≤ B`, `|u'| ≤ D`. -/
structure SmartPathPotential (u : ℝ → ℝ) (B D : ℝ) : Prop where
  differentiable : Differentiable ℝ u
  abs_le : ∀ z, |u z| ≤ B
  abs_deriv_le : ∀ z, |deriv u z| ≤ D

namespace SmartPathPotential

variable {u : ℝ → ℝ} {B D : ℝ}

theorem continuous (h : SmartPathPotential u B D) : Continuous u := h.differentiable.continuous

theorem measurable (h : SmartPathPotential u B D) : Measurable u := h.continuous.measurable

theorem le (h : SmartPathPotential u B D) (z : ℝ) : u z ≤ B := le_of_abs_le (h.abs_le z)

theorem B_nonneg (h : SmartPathPotential u B D) : 0 ≤ B := (abs_nonneg _).trans (h.abs_le 0)

theorem D_nonneg (h : SmartPathPotential u B D) : 0 ≤ D :=
  (abs_nonneg _).trans (h.abs_deriv_le 0)

theorem le_abs (h : SmartPathPotential u B D) (z : ℝ) : u z ≤ |B| :=
  (h.le z).trans (le_abs_self B)

theorem abs_deriv_le_abs (h : SmartPathPotential u B D) (z : ℝ) : |deriv u z| ≤ |D| :=
  (h.abs_deriv_le z).trans (le_abs_self D)

end SmartPathPotential

/-- Extension of `SmartPathPotential` requiring `deriv u` to be differentiable with
its derivative `u''` bounded by `D₂`. -/
structure SmartPathPotential₂ (u : ℝ → ℝ) (B D D₂ : ℝ) : Prop extends
    SmartPathPotential u B D where
  differentiable_deriv : Differentiable ℝ (deriv u)
  abs_deriv₂_le : ∀ z, |deriv (deriv u) z| ≤ D₂

namespace SmartPathPotential₂

/-- Derivative of `t ↦ u'(t) * exp (u t)` under `SmartPathPotential₂`:
equals `(u''(x) + u'(x) * u'(x)) * exp (u x)`. -/
theorem hasDerivAt_deriv_mul_exp {u : ℝ → ℝ} {B D D₂ : ℝ} (hu : SmartPathPotential₂ u B D D₂)
    (x : ℝ) :
    HasDerivAt (fun t => deriv u t * Real.exp (u t))
      ((deriv (deriv u) x + deriv u x * deriv u x) * Real.exp (u x)) x := by
  have h1 : HasDerivAt (deriv u) (deriv (deriv u) x) x := (hu.differentiable_deriv x).hasDerivAt
  have h2 : HasDerivAt (fun t => Real.exp (u t)) (Real.exp (u x) * deriv u x) x :=
    (hu.differentiable x).hasDerivAt.exp
  exact (h1.mul h2).congr_deriv (by ring)

end SmartPathPotential₂

/-- Unpack Talagrand's chapter assumption (2.7) into `SmartPathPotential₂ u D D D` together with
differentiability of `u''` and the uniform bound `|u'''| ≤ D`. -/
theorem smartPathPotential_two_of_iteratedDeriv {u : ℝ → ℝ} {D : ℝ}
    (hd : ∀ j < 3, Differentiable ℝ (iteratedDeriv j u))
    (hb : ∀ j ≤ 3, ∀ x, |iteratedDeriv j u x| ≤ D) :
    SmartPathPotential₂ u D D D ∧
      Differentiable ℝ (deriv (deriv u)) ∧
      (∀ x, |deriv (deriv (deriv u)) x| ≤ D) := by
  have h0 : Differentiable ℝ u := by simpa using hd 0 (by omega)
  have h1 : Differentiable ℝ (deriv u) := by simpa [iteratedDeriv_one] using hd 1 (by omega)
  have h2 : Differentiable ℝ (deriv (deriv u)) := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd 2 (by omega)
  have hb0 : ∀ x, |u x| ≤ D := fun x => by simpa using hb 0 (by omega) x
  have hb1 : ∀ x, |deriv u x| ≤ D := fun x => by
    simpa [iteratedDeriv_one] using hb 1 (by omega) x
  have hb2 : ∀ x, |deriv (deriv u) x| ≤ D := fun x => by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hb 2 (by omega) x
  have hb3 : ∀ x, |deriv (deriv (deriv u)) x| ≤ D := fun x => by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hb 3 le_rfl x
  exact ⟨⟨⟨h0, hb0, hb1⟩, h1, hb2⟩, h2, hb3⟩

/-- The partial derivatives `V' k` of a function with Fréchet derivative `∑ k, V' k S • dS_k` are
measurable: `V' k S = fderiv ℝ V S (Pi.single k 1)`. -/
theorem measurable_partial_of_hasFDerivAt {ι : Type*} [Fintype ι]
    {V : (ι → ℝ) → ℝ} {V' : ι → (ι → ℝ) → ℝ}
    (hV : ∀ S, HasFDerivAt V
      (∑ k, V' k S • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k) S)
    (k : ι) : Measurable (V' k) := by
  classical
  have h : V' k = fun S => fderiv ℝ V S (Pi.single k 1) := by
    funext S
    rw [(hV S).fderiv]
    simp [Pi.single_apply]
  rw [h]
  exact measurable_fderiv_apply_const ℝ V _

/-- **Hypotheses on a general field energy** `V : ℝ^M → ℝ` for the smart-path derivative:
`V` has the Fréchet derivative `∑_k V' k S · dS_k`, the partial `V' k` has the partial derivative
`V'' k` in the coordinate `k`, and `V ≤ B`, `|V' k| ≤ D`, `|V'' k| ≤ D₂`. The partials `V' k` are
then measurable (`SmartPathFieldPotential.measurable_partial`), and so are the second partials
(`SmartPathFieldPotential.measurable_partial₂`, a limit of difference quotients). -/
structure SmartPathFieldPotential {M : ℕ} (V : (Fin M → ℝ) → ℝ)
    (V' V'' : Fin M → (Fin M → ℝ) → ℝ) (B D D₂ : ℝ) : Prop where
  hasFDerivAt : ∀ S, HasFDerivAt V
    (∑ k, V' k S • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k) S
  hasDerivAt_partial : ∀ k S,
    HasDerivAt (fun r => V' k (Function.update S k r)) (V'' k S) (S k)
  abs_le : ∀ S, |V S| ≤ B
  abs_partial_le : ∀ k S, |V' k S| ≤ D
  abs_partial₂_le : ∀ k S, |V'' k S| ≤ D₂

namespace SmartPathFieldPotential

variable {M : ℕ} {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}

theorem continuous (h : SmartPathFieldPotential V V' V'' B D D₂) : Continuous V :=
  continuous_iff_continuousAt.2 fun S => (h.hasFDerivAt S).continuousAt

theorem measurable (h : SmartPathFieldPotential V V' V'' B D D₂) : Measurable V :=
  h.continuous.measurable

/-- The partials `V' k` are measurable: they are `fderiv ℝ V · (Pi.single k 1)`. -/
theorem measurable_partial (h : SmartPathFieldPotential V V' V'' B D D₂) (k : Fin M) :
    Measurable (V' k) :=
  measurable_partial_of_hasFDerivAt h.hasFDerivAt k

/-- The second partials `V'' k` are measurable: `V'' k S` is the derivative at `0` of
`r ↦ V' k (update S k (S k + r))`, a limit of difference quotients of measurable functions. -/
theorem measurable_partial₂ (h : SmartPathFieldPotential V V' V'' B D D₂) (k : Fin M) :
    Measurable (V'' k) := by
  refine (MeasureTheory.stronglyMeasurable_of_hasDerivAt_param
    (G := fun (S : Fin M → ℝ) (r : ℝ) => V' k (Function.update S k (S k + r))) (x := 0)
    (fun S => HasDerivAt.comp_const_add (S k) 0
      (by simpa using h.hasDerivAt_partial k S)) fun s => ?_).measurable
  refine (h.measurable_partial k).stronglyMeasurable.comp_measurable ?_
  exact measurable_pi_iff.2 fun j => by
    by_cases hj : j = k
    · subst hj; simpa using (by fun_prop : Measurable fun S : Fin M → ℝ => S j + s)
    · simpa [Function.update_of_ne hj] using measurable_pi_apply j

theorem le (h : SmartPathFieldPotential V V' V'' B D D₂) (S : Fin M → ℝ) : V S ≤ B :=
  le_of_abs_le (h.abs_le S)

/-- The partial derivative of `V` in the coordinate `k`, at any point of the coordinate line. -/
theorem hasDerivAt_comp_update (h : SmartPathFieldPotential V V' V'' B D D₂) (S : Fin M → ℝ)
    (k : Fin M) (r : ℝ) :
    HasDerivAt (fun r => V (Function.update S k r)) (V' k (Function.update S k r)) r := by
  refine ((h.hasFDerivAt _).comp_hasDerivAt r (hasDerivAt_update S k r)).congr_deriv ?_
  simp [Pi.single_apply]

/-- The second partial in the coordinate `k`, at any point of the coordinate line. -/
theorem hasDerivAt_partial_comp_update (h : SmartPathFieldPotential V V' V'' B D D₂)
    (S : Fin M → ℝ) (k : Fin M) (r : ℝ) :
    HasDerivAt (fun r => V' k (Function.update S k r)) (V'' k (Function.update S k r)) r := by
  have := h.hasDerivAt_partial k (Function.update S k r)
  simpa only [Function.update_idem, Function.update_self] using this

theorem D_nonneg (h : SmartPathFieldPotential V V' V'' B D D₂) (k : Fin M) : 0 ≤ D :=
  (abs_nonneg _).trans (h.abs_partial_le k 0)

theorem D₂_nonneg (h : SmartPathFieldPotential V V' V'' B D D₂) (k : Fin M) : 0 ≤ D₂ :=
  (abs_nonneg _).trans (h.abs_partial₂_le k 0)

end SmartPathFieldPotential

/-- The Fréchet derivative of `S ↦ ∑_k u(S_k)` for a differentiable `u` is
`∑_k u'(S_k) · dS_k`. -/
theorem hasFDerivAt_sum_comp_apply {M : ℕ} {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (S : Fin M → ℝ) :
    HasFDerivAt (fun S : Fin M → ℝ => ∑ k, u (S k))
      (∑ k, deriv u (S k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k) S :=
  HasFDerivAt.fun_sum fun k _ => (hu (S k)).hasDerivAt.comp_hasFDerivAt S
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M => ℝ) k).hasFDerivAt

/-- `|∑_k u(S_k)| ≤ M B` for `|u| ≤ B`. -/
theorem abs_sum_comp_apply_le {M : ℕ} {u : ℝ → ℝ} {B : ℝ} (hB : ∀ z, |u z| ≤ B)
    (S : Fin M → ℝ) : |∑ k, u (S k)| ≤ M * B := by
  simpa using Finset.abs_sum_le_card_mul_of_abs_le _ fun k => hB (S k)

theorem SmartPathPotential.measurable_sum_comp_apply {M : ℕ} {u : ℝ → ℝ} {B D : ℝ}
    (hu : SmartPathPotential u B D) : Measurable fun S : Fin M → ℝ => ∑ k, u (S k) :=
  Finset.measurable_sum _ fun k _ => hu.measurable.comp (measurable_pi_apply k)

theorem SmartPathPotential.sum_comp_apply_le {M : ℕ} {u : ℝ → ℝ} {B D : ℝ}
    (hu : SmartPathPotential u B D) (S : Fin M → ℝ) : ∑ k, u (S k) ≤ M * B :=
  le_of_abs_le (abs_sum_comp_apply_le hu.abs_le S)

/-- The perceptron potential `∑_k u(S_k)` satisfies the general field-energy hypotheses, with
partials `u'(S_k)`, second partials `u''(S_k)` and the bound `M B`. -/
theorem SmartPathPotential₂.toField {M : ℕ} {u : ℝ → ℝ} {B D D₂ : ℝ}
    (hu : SmartPathPotential₂ u B D D₂) :
    SmartPathFieldPotential (fun S : Fin M → ℝ => ∑ k, u (S k)) (fun k S => deriv u (S k))
      (fun k S => deriv (deriv u) (S k)) (M * B) D D₂ where
  hasFDerivAt := hasFDerivAt_sum_comp_apply hu.differentiable
  hasDerivAt_partial k S := by
    simpa only [Function.update_self] using (hu.differentiable_deriv (S k)).hasDerivAt
  abs_le := abs_sum_comp_apply_le hu.abs_le
  abs_partial_le k S := hu.abs_deriv_le _
  abs_partial₂_le k S := hu.abs_deriv₂_le _

/-! ### Interaction kernels of Proposition 2.2.3 -/

/-- Cross-replica interaction kernel of potential derivatives, (2.24):
`ε_x ε_y u'(S_{k,t}(x)) u'(S_{k,t}(y))`. -/
noncomputable def smartPathPotentialKernel {N M : ℕ} (u : ℝ → ℝ) (t : ℝ)
    (ω : SmartPathDisorder N M) (k : Fin M) (x y : SmartPathState N M) : ℝ :=
  ((x.1.2 : ℤ) : ℝ) * ((y.1.2 : ℤ) : ℝ) * deriv u (smartPathField t ω x k) *
    deriv u (smartPathField t ω y k)

/-- Last-spin interaction kernel, (2.25): `ε_x ε_y`. -/
def lastSpinKernel {N M : ℕ} (x y : SmartPathState N M) : ℝ :=
  ((x.1.2 : ℤ) : ℝ) * ((y.1.2 : ℤ) : ℝ)

theorem lastSpinKernel_eq {N M : ℕ} (x y : SmartPathState N M) :
    lastSpinKernel x y = ((x.1.2 : ℤ) : ℝ) * ((y.1.2 : ℤ) : ℝ) := rfl

theorem smartPathPotentialKernel_eq {N M : ℕ} (u : ℝ → ℝ) (t : ℝ) (ω : SmartPathDisorder N M)
    (k : Fin M) (x y : SmartPathState N M) : smartPathPotentialKernel u t ω k x y =
      ((x.1.2 : ℤ) : ℝ) * ((y.1.2 : ℤ) : ℝ) * deriv u (smartPathField t ω x k) *
        deriv u (smartPathField t ω y k) := rfl

/-- The perceptron kernel is the general one at the partials `u'(S_k)`. -/
theorem smartPathPotentialKernel_eq_field {N M : ℕ} (u : ℝ → ℝ) :
    smartPathPotentialKernel (N := N) (M := M) u =
      smartPathFieldKernel fun k S => deriv u (S k) := rfl

theorem lastSpinKernel_self {N M : ℕ} (x : SmartPathState N M) : lastSpinKernel x x = 1 := by
  rw [lastSpinKernel_eq]
  rw [← sq]
  exact Int.units_cast_sq _

theorem lastSpinKernel_comm {N M : ℕ} (x y : SmartPathState N M) :
    lastSpinKernel x y = lastSpinKernel y x := by
  simp only [lastSpinKernel_eq]
  ring

/-! ### Basic API -/

section API

variable {N M : ℕ}

/-- The `ξ`-part of the energy derivative of a field energy as a sum over constraints of
`ξ_k ∂_kV(S)`. -/
theorem smartPathFieldEnergyDerivXi_eq_sum (V' : Fin M → (Fin M → ℝ) → ℝ) (s : ℝ)
    (ω : SmartPathDisorder N M) :
    smartPathFieldEnergyDerivXi V' s ω = fun x => ∑ k : Fin M,
      ((1 / (2 * Real.sqrt (N + 1 : ℕ))) * (-(1 / Real.sqrt (1 - s)))) *
        (x.2 k * V' k (smartPathField s ω x)) := by
  funext x
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The `a`-part of the energy derivative of a field energy as a sum over constraints of
`ε ∂_kV(S)`. -/
theorem smartPathFieldEnergyDerivA_eq_sum (V' : Fin M → (Fin M → ℝ) → ℝ) (s : ℝ)
    (ω : SmartPathDisorder N M) :
    smartPathFieldEnergyDerivA V' s ω = fun x => ∑ k : Fin M,
      ((1 / (2 * Real.sqrt (N + 1 : ℕ))) * (ω.1.2 k / Real.sqrt s)) *
        (((x.1.2 : ℤ) : ℝ) * V' k (smartPathField s ω x)) := by
  funext x
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The `a`-part of the energy derivative as a sum over constraints of `ε u'(S_k)`. -/
theorem smartPathEnergyDerivA_eq_sum (u : ℝ → ℝ) (s : ℝ) (ω : SmartPathDisorder N M) :
    smartPathEnergyDerivA u s ω = fun x => ∑ k : Fin M,
      ((1 / (2 * Real.sqrt (N + 1 : ℕ))) * (ω.1.2 k / Real.sqrt s)) *
        (((x.1.2 : ℤ) : ℝ) * deriv u (smartPathField s ω x k)) :=
  smartPathFieldEnergyDerivA_eq_sum (fun k S => deriv u (S k)) s ω

/-- The `ξ`-part of the energy derivative as a sum over constraints of `ξ_k u'(S_k)`. -/
theorem smartPathEnergyDerivXi_eq_sum (u : ℝ → ℝ) (s : ℝ) (ω : SmartPathDisorder N M) :
    smartPathEnergyDerivXi u s ω = fun x => ∑ k : Fin M,
      ((1 / (2 * Real.sqrt (N + 1 : ℕ))) * (-(1 / Real.sqrt (1 - s)))) *
        (x.2 k * deriv u (smartPathField s ω x k)) :=
  smartPathFieldEnergyDerivXi_eq_sum (fun k S => deriv u (S k)) s ω

/-- The `y`-part of the energy derivative is a multiple of the last spin. -/
theorem smartPathEnergyDerivY_eq_mul (s : ℝ) (ω : SmartPathDisorder N M) :
    smartPathEnergyDerivY s ω =
      fun x => (-(1 / (2 * Real.sqrt (1 - s))) * ω.2) * ((x.1.2 : ℤ) : ℝ) := by
  funext x
  simp only [smartPathEnergyDerivY_def]
  ring

/-- The field at a fixed disorder is measurable in the configuration. -/
@[fun_prop]
theorem measurable_smartPathField_slice (s : ℝ) (ω : SmartPathDisorder N M) (k : Fin M) :
    Measurable fun x : SmartPathState N M => smartPathField s ω x k :=
  Measurable.of_uncurry_left (f := fun ω x => smartPathField s ω x k)
    (measurable_smartPathField s k)

/-- The field vector at a fixed disorder is measurable in the configuration. -/
@[fun_prop]
theorem measurable_smartPathField_vec_slice (s : ℝ) (ω : SmartPathDisorder N M) :
    Measurable fun x : SmartPathState N M => smartPathField s ω x :=
  measurable_pi_iff.2 fun k => measurable_smartPathField_slice s ω k

theorem smartPathFieldKernel_eq_mul (V' : Fin M → (Fin M → ℝ) → ℝ) (t : ℝ)
    (ω : SmartPathDisorder N M) (k : Fin M) (x y : SmartPathState N M) :
    smartPathFieldKernel V' t ω k x y =
      (((x.1.2 : ℤ) : ℝ) * V' k (smartPathField t ω x)) *
        (((y.1.2 : ℤ) : ℝ) * V' k (smartPathField t ω y)) := by
  rw [smartPathFieldKernel_eq]
  ring

theorem smartPathPotentialKernel_eq_mul (u : ℝ → ℝ) (t : ℝ) (ω : SmartPathDisorder N M)
    (k : Fin M) (x y : SmartPathState N M) :
    smartPathPotentialKernel u t ω k x y =
      (((x.1.2 : ℤ) : ℝ) * deriv u (smartPathField t ω x k)) *
        (((y.1.2 : ℤ) : ℝ) * deriv u (smartPathField t ω y k)) :=
  smartPathFieldKernel_eq_mul (fun k S => deriv u (S k)) t ω k x y

@[fun_prop]
theorem measurable_lastSpinKernel :
    Measurable fun p : SmartPathState N M × SmartPathState N M => lastSpinKernel p.1 p.2 := by
  simp only [lastSpinKernel_eq]
  fun_prop

theorem abs_lastSpinKernel_le (x y : SmartPathState N M) : |lastSpinKernel x y| ≤ 1 := by
  simp only [lastSpinKernel_eq, abs_mul, abs_unit_intCast, mul_one, le_refl]

end API

end SpinGlasses
