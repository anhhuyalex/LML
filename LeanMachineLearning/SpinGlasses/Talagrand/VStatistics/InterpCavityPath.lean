/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdBound
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityPath
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import TauCeti.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaComparison

/-!
# Section 5.5, free energy: the cavity of the interpolating system

Talagrand, *Spin Glasses* Vol. I, Section 5.5, end of the proof of Theorem 5.5.8 ("one then extends
(5.83) to the interpolating system"), with Section 5.3, (5.31)--(5.33) and Lemma 5.3.3.
Convention: the repository's `N + 1` is the book's `N`.

In the interpolating system the field of every constraint is `√s S_{k,t} + √(1-s) θ_k`, with
`θ_k = √q z_k + √(1-q) ξ̂_k`. Write `s = cos² φ`. The cavity argument removes a set `J` of three
constraints; the book rotates the fields of `J` towards a *second* independent pair
`θ'_k = √q z'_k + √(1-q) ξ̂'_k`: `F̃_k = cos χ F_k + sin χ θ'_k`. The `θ`-part of `F̃_k` is
`cos χ sin φ θ_k + sin χ θ'_k`, a multiple of a single standard pair `θ̃_k` (an orthogonal rotation
of `(θ_k, θ'_k)`, the same for all `k`), so the energy *and* every observable of the fields only see
`F̃_k = cos ψ S_{k,t} + sin ψ θ_k` with `cos ψ = cos χ cos φ`; the base law and the quenched law
are invariant under this rotation. Hence no second Gaussian pair is needed: the cavity of the
interpolating system is the single family of field vectors `cavityFieldVecBg` with the angle `ψ` on
`J` and the *background angle* `φ` off `J`, with `ψ` running from `φ` (the interpolating system
itself) to `π / 2` (the decoupled fields `θ_k`).

* `cavityFieldVecBg`, `cavityFieldEnergyBg`: the field vector and the energy of this family; with
  `φ = 0` they are `cavityFieldVec` and `cavityFieldEnergy` (`cavityFieldVec_eq_bg`);
* `cavityFieldVecBg_self`: at `ψ = φ` the set `J` is irrelevant (the interpolating system);
* `cavityFieldEnergy_le`, `integral_integral_pi_tilted_cavityFieldEnergy_le_exp_mul`,
  `integral_integral_pi_tilted_cavity_pairFieldEnergy_le_exp_mul`: Lemma 5.3.3 for the cavity of
  Section 5.3 (`φ = 0`, `ρ = count`) and for the V-statistics energy;
* `integral_integral_pi_tilted_cavityFieldEnergyBg_le_exp_mul`: **Lemma 5.3.3** for the
  interpolating system, for any finite nonzero spin law `ρ` (the external field of (5.87) is the
  spin law `ρ_b`), and for two field energies that differ by at most `δ` when the removed fields
  change (this covers both the angle change and the comparison with the deleted system).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace SpinGlasses

variable {N M : ℕ}

/-- **The field vector of the interpolating cavity.** The field of the constraint `k` is
`cos α_k S_{k,t} + sin α_k (√q z_k + √(1-q) ξ̂_k)`, with the angle `α_k = ψ` for `k ∈ J` (the
removed constraints) and `α_k = φ` for `k ∉ J` (the background angle, `cos² φ = s` in the
interpolating system). For `φ = 0` this is `cavityFieldVec`. -/
noncomputable def cavityFieldVecBg (J : Finset (Fin M)) (t q φ ψ : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) (k : Fin M) : ℝ :=
  Real.cos (if k ∈ J then ψ else φ) * smartPathField t ω x.1 k +
    Real.sin (if k ∈ J then ψ else φ) * (Real.sqrt q * z k + Real.sqrt (1 - q) * x.2 k)

/-- **The energy of the interpolating cavity:** the smart-path energy `ε √(1 - t) y + V(Y)` of the
field vector `Y = cavityFieldVecBg`. The external field of (5.87) is carried by the spin law of the
base measure, not by the energy. -/
noncomputable def cavityFieldEnergyBg (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M)) (t q φ ψ : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) : ℝ :=
  ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 + V (cavityFieldVecBg J t q φ ψ ω z x)

/-- Unfolding lemma: the coordinate `k` of `cavityFieldVecBg` (by `rfl`). -/
theorem cavityFieldVecBg_def (J : Finset (Fin M)) (t q φ ψ : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) (k : Fin M) :
    cavityFieldVecBg J t q φ ψ ω z x k =
      Real.cos (if k ∈ J then ψ else φ) * smartPathField t ω x.1 k +
        Real.sin (if k ∈ J then ψ else φ) * (Real.sqrt q * z k + Real.sqrt (1 - q) * x.2 k) :=
  rfl

/-- Unfolding lemma for `cavityFieldEnergyBg` (by `rfl`). -/
theorem cavityFieldEnergyBg_def (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M)) (t q φ ψ : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldEnergyBg V J t q φ ψ ω z x =
      ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * ω.2 +
        V (cavityFieldVecBg J t q φ ψ ω z x) := rfl

/-- On a removed constraint the field has the angle `ψ`. -/
theorem cavityFieldVecBg_of_mem {J : Finset (Fin M)} {k : Fin M} (hk : k ∈ J) (t q φ ψ : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldVecBg J t q φ ψ ω z x k = Real.cos ψ * smartPathField t ω x.1 k +
      Real.sin ψ * (Real.sqrt q * z k + Real.sqrt (1 - q) * x.2 k) := by
  simp [cavityFieldVecBg_def, hk]

/-- Off the removed constraints the field does not depend on `ψ`: it has the background angle. -/
theorem cavityFieldVecBg_of_notMem {J : Finset (Fin M)} {k : Fin M} (hk : k ∉ J) (t q φ ψ : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldVecBg J t q φ ψ ω z x k = Real.cos φ * smartPathField t ω x.1 k +
      Real.sin φ * (Real.sqrt q * z k + Real.sqrt (1 - q) * x.2 k) := by
  simp [cavityFieldVecBg_def, hk]

/-- At the angle `ψ = φ` the removed set is irrelevant: this is the interpolating system itself. -/
theorem cavityFieldVecBg_self (J J' : Finset (Fin M)) (t q φ : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldVecBg J t q φ φ ω z x = cavityFieldVecBg J' t q φ φ ω z x := by
  funext k
  simp only [cavityFieldVecBg_def, ite_self]

/-- Without the background angle (`φ = 0`) the family is the cavity of Section 5.3. -/
theorem cavityFieldVec_eq_bg (J : Finset (Fin M)) (t q s : ℝ) (ω : SmartPathDisorder N M)
    (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldVec J t q s ω z x = cavityFieldVecBg J t q 0 s ω z x := by
  funext k
  simp only [cavityFieldVec_def, cavityFieldVecBg_def]
  split_ifs <;> simp

/-- Without the background angle (`φ = 0`) the energy is the cavity energy of Section 5.3. -/
theorem cavityFieldEnergy_eq_bg (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M)) (t q s : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldEnergy V J t q s ω z x = cavityFieldEnergyBg V J t q 0 s ω z x := by
  rw [cavityFieldEnergy_def, cavityFieldEnergyBg_def, cavityFieldVec_eq_bg]

/-- At the angle `π / 2` the removed fields are the fresh coordinates
`θ_j = √q z_j + √(1-q) ξ̂_j`. -/
theorem cavityFieldVecBg_pi_div_two {J : Finset (Fin M)} {k : Fin M} (hk : k ∈ J)
    (t q φ : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldVecBg J t q φ (Real.pi / 2) ω z x k =
      Real.sqrt q * z k + Real.sqrt (1 - q) * x.2 k := by
  rw [cavityFieldVecBg_of_mem hk]
  simp

/-- The field vector of the interpolating cavity is jointly measurable in the quenched variable
`(ω, z)` and the extended state `(x, ξ̂)`. -/
theorem measurable_cavityFieldVecBg (J : Finset (Fin M)) (t q φ ψ : ℝ) :
    Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) => cavityFieldVecBg J t q φ ψ p.1.1 p.1.2 p.2 := by
  refine measurable_pi_iff.2 fun k => ?_
  simp only [cavityFieldVecBg_def, smartPathField_eq, smartPathFieldNoAux_eq]
  split_ifs <;> fun_prop

/-- The field vectors are measurable along measurable families of disorders and states (proved
coordinatewise: composing `measurable_cavityFieldVecBg` with a pairing times out). -/
theorem measurable_cavityFieldVecBg_comp {β : Type*} [MeasurableSpace β] (J : Finset (Fin M))
    (t q φ ψ : ℝ) {ω : β → SmartPathDisorder N M} {z : β → Fin M → ℝ}
    {x : β → SmartPathState N M × (Fin M → ℝ)} (hω : Measurable ω) (hz : Measurable z)
    (hx : Measurable x) : Measurable fun b => cavityFieldVecBg J t q φ ψ (ω b) (z b) (x b) := by
  refine measurable_pi_iff.2 fun k => ?_
  simp only [cavityFieldVecBg_def, smartPathField_eq, smartPathFieldNoAux_eq]
  split_ifs <;> fun_prop

/-- The energy of the interpolating cavity is jointly measurable in the quenched variable
`(ω, z)` and the extended state `(x, ξ̂)`, for a measurable field energy `V`. -/
theorem measurable_cavityFieldEnergyBg {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    (J : Finset (Fin M)) (t q φ ψ : ℝ) :
    Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) => cavityFieldEnergyBg V J t q φ ψ p.1.1 p.1.2 p.2 := by
  simp only [cavityFieldEnergyBg_def]
  refine Measurable.add ?_ (hV.comp (measurable_cavityFieldVecBg J t q φ ψ))
  have hε : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => ((p.2.1.1.2 : ℤ) : ℝ) := by fun_prop
  exact (hε.mul_const _).mul ((measurable_snd.comp measurable_fst).comp measurable_fst)

/-- The field vector of the cavity with a background angle is measurable in the state, at fixed
disorder. -/
theorem measurable_cavityFieldVecBg_slice (J : Finset (Fin M)) (t q φ s : ℝ)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) :
    Measurable fun x : SmartPathState N M × (Fin M → ℝ) =>
      cavityFieldVecBg J t q φ s p.1 p.2 x := by
  refine measurable_pi_iff.2 fun k => ?_
  simp only [cavityFieldVecBg_def, smartPathField_eq, smartPathFieldNoAux_eq]
  split_ifs <;> fun_prop

/-- The field vector of the cavity of Section 5.3 is measurable in the state, at fixed disorder. -/
theorem measurable_cavityFieldVec_slice (J : Finset (Fin M)) (t q s : ℝ)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) :
    Measurable fun x : SmartPathState N M × (Fin M → ℝ) => cavityFieldVec J t q s p.1 p.2 x := by
  simpa only [cavityFieldVec_eq_bg] using measurable_cavityFieldVecBg_slice J t q 0 s p

/-- The cavity energy with a background angle is measurable in the state, at fixed disorder. -/
theorem measurable_cavityFieldEnergyBg_slice {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    (J : Finset (Fin M)) (t q φ s : ℝ) (p : SmartPathDisorder N M × (Fin M → ℝ)) :
    Measurable fun x : SmartPathState N M × (Fin M → ℝ) =>
      cavityFieldEnergyBg V J t q φ s p.1 p.2 x := by
  simp only [cavityFieldEnergyBg_def]
  exact (by fun_prop : Measurable fun x : SmartPathState N M × (Fin M → ℝ) =>
    ((x.1.1.2 : ℤ) : ℝ) * Real.sqrt (1 - t) * p.1.2).add
      (hV.comp (measurable_cavityFieldVecBg_slice J t q φ s p))

/-- The interpolating cavity energy is bounded above, uniformly in the configuration. -/
theorem cavityFieldEnergyBg_le {V : (Fin M → ℝ) → ℝ} {B : ℝ} (hB : ∀ S, V S ≤ B)
    (J : Finset (Fin M)) (t q φ ψ : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldEnergyBg V J t q φ ψ ω z x ≤ Real.sqrt (1 - t) * |ω.2| + B := by
  rw [cavityFieldEnergyBg_def]
  refine add_le_add ?_ (hB _)
  exact Int.units_cast_mul_mul_le _ (Real.sqrt_nonneg _) _

/-- Changing the removed fields (and the field energy by at most `δ` under such changes) changes
the interpolating cavity energy by at most `δ`: the fields off `J` do not depend on the angle
`ψ`. -/
theorem abs_cavityFieldEnergyBg_sub_le {V₀ V₁ : (Fin M → ℝ) → ℝ} {J : Finset (Fin M)} {δ : ℝ}
    (hV : ∀ S S' : Fin M → ℝ, (∀ k ∉ J, S k = S' k) → |V₁ S - V₀ S'| ≤ δ)
    (t q φ ψ₀ ψ₁ : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) :
    |cavityFieldEnergyBg V₁ J t q φ ψ₁ ω z x - cavityFieldEnergyBg V₀ J t q φ ψ₀ ω z x| ≤ δ := by
  rw [cavityFieldEnergyBg_def, cavityFieldEnergyBg_def, add_sub_add_left_eq_sub]
  exact hV _ _ fun k hk => by rw [cavityFieldVecBg_of_notMem hk, cavityFieldVecBg_of_notMem hk]

/-- **Lemma 5.3.3 for the interpolating system.** Let `ρ` be a finite nonzero spin law (the
external field of (5.87) is a spin law `ρ_b`), `V₀`, `V₁` measurable field energies, `V₀` bounded
above, that differ by at most `δ` when the fields off `J` agree (this covers `V₀ = V₁` with a
change of the angle on `J`, and `V₀` the deleted energy). For every bounded nonnegative observable
`G` of the extended replicas, which may depend on the quenched variables `(ω, z)`, and all angles
`φ`, `ψ₀`, `ψ₁`, the average under `(ψ₁, V₁)` is at most `exp (2 n δ)` times that under
`(ψ₀, V₀)`. -/
theorem integral_integral_pi_tilted_cavityFieldEnergyBg_le_exp_mul {R : Type*} [Fintype R]
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ]
    {V₀ V₁ : (Fin M → ℝ) → ℝ} (hV₀m : Measurable V₀) (hV₁m : Measurable V₁) {B₀ : ℝ}
    (hB₀ : ∀ S, V₀ S ≤ B₀) {J : Finset (Fin M)} {δ : ℝ}
    (hV : ∀ S S' : Fin M → ℝ, (∀ k ∉ J, S k = S' k) → |V₁ S - V₀ S'| ≤ δ)
    (t q φ ψ₀ ψ₁ : ℝ) {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))}
    [IsProbabilityMeasure P]
    {G : SmartPathDisorder N M × (Fin M → ℝ) → (R → SmartPathState N M × (Fin M → ℝ)) → ℝ}
    (hG : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) => G p.1 p.2)
    {K : ℝ} (hG0 : ∀ ω σ, 0 ≤ G ω σ) (hGb : ∀ ω σ, G ω σ ≤ K) :
    ∫ ω, ∫ σ, G ω σ ∂(Measure.pi fun _ : R => ((smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg V₁ J t q φ ψ₁ ω.1 ω.2)) ∂P ≤
      Real.exp (2 * Fintype.card R * δ) *
        ∫ ω, ∫ σ, G ω σ ∂(Measure.pi fun _ : R => ((smartBase[ρ, M]).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergyBg V₀ J t q φ ψ₀ ω.1 ω.2)) ∂P := by
  have : NeZero ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    Measure.prod.instNeZero
  exact integral_integral_pi_tilted_le_exp_mul_of_abs_sub_le (ι := R)
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E₀ := fun ω : SmartPathDisorder N M × (Fin M → ℝ) =>
      cavityFieldEnergyBg V₀ J t q φ ψ₀ ω.1 ω.2)
    (E₁ := fun ω : SmartPathDisorder N M × (Fin M → ℝ) =>
      cavityFieldEnergyBg V₁ J t q φ ψ₁ ω.1 ω.2)
    (measurable_cavityFieldEnergyBg hV₀m J t q φ ψ₀)
    (measurable_cavityFieldEnergyBg hV₁m J t q φ ψ₁)
    (B := fun ω : SmartPathDisorder N M × (Fin M → ℝ) =>
      Real.sqrt (1 - t) * |ω.1.2| + B₀)
    (fun ω a => cavityFieldEnergyBg_le hB₀ J t q φ ψ₀ ω.1 ω.2 a)
    (fun ω a => abs_cavityFieldEnergyBg_sub_le hV t q φ ψ₀ ψ₁ ω.1 ω.2 a) (P := P) hG hG0 hGb

/-! ### The case `φ = 0`: Lemma 5.3.3 for the cavity of Section 5.3 -/

/-- The cavity energy is bounded above, uniformly in the configuration. -/
theorem cavityFieldEnergy_le {V : (Fin M → ℝ) → ℝ} {B : ℝ} (hB : ∀ S, V S ≤ B)
    (J : Finset (Fin M)) (t q s : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldEnergy V J t q s ω z x ≤ Real.sqrt (1 - t) * |ω.2| + B := by
  rw [cavityFieldEnergy_eq_bg]
  exact cavityFieldEnergyBg_le hB J t q 0 s ω z x

/-- **Lemma 5.3.3.** If `V` changes by at most `δ` when the fields of the removed constraints
change, then for every bounded nonnegative observable `G` of the extended replicas (which may
depend on the disorder and on `z`) and every angle `s`, the average under the interpolating system
at `s` is at most `exp (2 n δ)` times the average at `s = 0`. With
`integral_pi_tilted_cavityFieldEnergy_zero`, an observable of the smart-path states has
`ν_{t,s}(G) ≤ e^{2nδ} ν_t(G)`. This is the case `φ = 0`, `ρ = count`, `V₀ = V₁ = V` of
`integral_integral_pi_tilted_cavityFieldEnergyBg_le_exp_mul`. -/
theorem integral_integral_pi_tilted_cavityFieldEnergy_le_exp_mul {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) {J : Finset (Fin M)}
    {δ : ℝ} (hV : ∀ S S' : Fin M → ℝ, (∀ k ∉ J, S k = S' k) → |V S - V S'| ≤ δ) (t q s : ℝ)
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    {G : SmartPathDisorder N M × (Fin M → ℝ) → (R → SmartPathState N M × (Fin M → ℝ)) → ℝ}
    (hG : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) => G p.1 p.2)
    {K : ℝ} (hG0 : ∀ ω σ, 0 ≤ G ω σ) (hGb : ∀ ω σ, G ω σ ≤ K) :
    ∫ ω, ∫ σ, G ω σ ∂(Measure.pi fun _ : R => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s ω.1 ω.2)) ∂P ≤
      Real.exp (2 * Fintype.card R * δ) *
        ∫ ω, ∫ σ, G ω σ ∂(Measure.pi fun _ : R => ((smartPathBase N M).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergy V J t q 0 ω.1 ω.2)) ∂P := by
  have e (s' : ℝ) (ω : SmartPathDisorder N M × (Fin M → ℝ)) :
      cavityFieldEnergy V J t q s' ω.1 ω.2 = cavityFieldEnergyBg V J t q 0 s' ω.1 ω.2 :=
    funext (cavityFieldEnergy_eq_bg V J t q s' ω.1 ω.2)
  simp only [e]
  exact integral_integral_pi_tilted_cavityFieldEnergyBg_le_exp_mul (ρ := Measure.count) hVm hVm hB
    hV t q 0 0 s (P := P) hG hG0 hGb

/-- **Lemma 5.3.3 for the V-statistics energy, book form.** For a two-body potential bounded by
`D`, a set `J` of removed constraints, any coefficient `c`, a probability law of the old rows and a
nonnegative function `f` of the spins of `n` replicas, the average of `f` under the interpolating
system at every angle `s` is at most `exp (4 n |c| |J| M D)` times its smart-path average `ν_t(f)`.
With `c = 1/N` and `|J| = 3` the factor is `e^{12 n α D} ≤ L^n` for `αD ≤ 1`. -/
theorem integral_integral_pi_tilted_cavity_pairFieldEnergy_le_exp_mul {R : Type*} [Fintype R]
    {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D) (c : ℝ) (J : Finset (Fin M))
    (t q s : ℝ) (v : ℝ≥0) {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) :
    ∫ ω, ∫ σ, f (fun r => (σ r).1.1) ∂(Measure.pi fun _ : R => ((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy (pairFieldEnergy c u) J t q s ω.1 ω.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ≤
      Real.exp (2 * Fintype.card R * (2 * |c| * J.card * M * D)) *
        ∫ ω, ∫ σ, f (fun r => (σ r).1) ∂(Measure.pi fun _ : R =>
          (smartPathBase N M).tilted (smartPathFieldEnergy (pairFieldEnergy c u) t ω))
          ∂smartPathDisorder Pold v := by
  obtain ⟨K, hK⟩ := Finite.exists_le fun x ↦ |f x|
  have hG : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) => f (fun r => (p.2 r).1.1) :=
    (measurable_of_finite f).comp (by fun_prop)
  have h := integral_integral_pi_tilted_cavityFieldEnergy_le_exp_mul (hu.toField c).measurable
    (fun S => (hu.toField (M := M) c).le S)
    (fun S S' hSS' => abs_pairFieldEnergy_sub_le hu.abs_le J hSS') t q s
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (G := fun _ σ => f fun r => (σ r).1.1) hG
    (fun _ σ => hf0 _) (fun _ σ => (le_abs_self _).trans (hK _))
  refine h.trans_eq ?_
  congr 1
  simp only [integral_pi_tilted_cavityFieldEnergy_zero (R := R) _ J t q _ _
    (fun a : R → SmartPathState N M => f fun r => (a r).1)]
  rw [integral_fun_fst (fun ω : SmartPathDisorder N M => ∫ a, f (fun r => (a r).1)
    ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted
      (smartPathFieldEnergy (pairFieldEnergy c u) t ω)))]
  simp

end SpinGlasses
