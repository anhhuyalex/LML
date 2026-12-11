/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityCovariance

/-!
# Gaussian coordinates of the cavity field and their coordinate lines

Talagrand, Section 5.3, Lemma 5.3.2 (the identity behind (5.35)). The field of the cavity
interpolation `S_{k,t} = ∑_j cavityCoef_j(σ) G_{k,j} + √((1-t)/(N+1)) ξ_k` and
`θ_k = √q z_k + √(1-q) ξ̂_k` is split into standard Gaussian coordinates
(`ProbabilityTheory.IsStdGaussianCoord`):

* the quenched coordinates `G_{k,j}` (row entries and coupling, `quenchedCoord[k, j, p]`) and `z_k`,
  which move the disorder along the lines `quenchedLine[k, j, p, τ]`;
* the base coordinates `ξ_k`, `ξ̂_k` of the one-replica law.

This file collects the Gaussian coordinates shared by the integration by parts of
`CavityFieldIBP` (observables of the spins and of the fields) and of `CavityIBP` (observables of
the spins only): the lines along which each coordinate moves the field vector
(`cavityFieldVecBg_cavityQuenchedUpdate`, `cavityFieldVecBg_update_z`,
`cavityFieldVecBg_update_xi`, `cavityFieldVecBg_update_xiHat`), the coordinates are standard
Gaussian (`isStdGaussianCoord_*`), measurability and integrability, bounds for the coefficients
`cavityCoef`, and the decomposition `mul_cavityFieldDeriv_eq` of the energy speed.

The field vector is the one with a background angle `φ` off the removed constraints `J`
(`cavityFieldVecBg`) and the base law has any finite nonzero spin law `ρ` (`smartBase[ρ, M]`); the
fields off `J` never move along these lines, so nothing depends on `φ`. The cavity of
Section 5.3 is the case `φ = 0`, `ρ = count`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Filter Finset
open scoped NNReal Topology

namespace SpinGlasses

variable {N M : ℕ}

/-! ### Gaussian coordinates of the cavity disorder and the lines they move along -/

namespace CavityCoordinateNotation

/-- The quenched Gaussian coordinates of the field `S_{k,t}`, indexed like `cavityCoef`: the row
entries `g_{k,i}` (`j = inl i`) and the coupling `a_k` (`j = inr ()`) of the disorder `p`. -/
scoped notation "quenchedCoord[" k ", " j ", " p "]" =>
  Sum.elim (fun i => (p).1.1.1 k i) (fun _ => (p).1.1.2 k) j

/-- The line through the disorder `p` along the quenched coordinate `quenchedCoord[k, j, p]`: the
coordinate is replaced by `τ`. -/
scoped notation "quenchedLine[" k ", " j ", " p ", " τ "]" =>
  Sum.elim (fun i => (((update (p).1.1.1 k (update ((p).1.1.1 k) i τ), (p).1.1.2), (p).1.2), (p).2))
    (fun _ => ((((p).1.1.1, update (p).1.1.2 k τ), (p).1.2), (p).2)) j

end CavityCoordinateNotation

open scoped CavityCoordinateNotation

/-- The line `quenchedLine[k, j, p, ·]` passes through `p` at the value of the coordinate
`quenchedCoord[k, j, p]`. -/
theorem cavityQuenchedUpdate_self (k : Fin M) (j : Fin N ⊕ Unit)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) :
    quenchedLine[k, j, p, quenchedCoord[k, j, p]] = p := by
  rcases j with i | u <;> simp

/-- Moving a quenched coordinate leaves the variable `y` of the disorder and the coordinates `z`
unchanged. -/
theorem cavityQuenchedUpdate_snd_fst (k : Fin M) (j : Fin N ⊕ Unit)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) (τ : ℝ) :
    (quenchedLine[k, j, p, τ]).1.2 = p.1.2 ∧ (quenchedLine[k, j, p, τ]).2 = p.2 := by
  rcases j with i | u <;> simp

/-- Along `quenchedCoord[k, j, p]`, the field `S_{k,t}` is affine with slope
`cavityCoef N t σ j`, and the other fields do not move. -/
theorem smartPathField_cavityQuenchedUpdate (t : ℝ) (k : Fin M) (j : Fin N ⊕ Unit)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) (τ : ℝ) (x : SmartPathState N M) :
    smartPathField t (quenchedLine[k, j, p, τ]).1 x =
      update (smartPathField t p.1 x) k
        (smartPathField t (quenchedLine[k, j, p, 0]).1 x k + cavityCoef N t x.1 j * τ) := by
  funext k'
  rcases eq_or_ne k' k with rfl | hk
  · rw [update_self]
    rcases j with i | u
    · simp only [Sum.elim_inl, smartPathField_eq, smartPathFieldNoAux_eq,
        update_self, cavityCoef]
      have hu : ∀ i', update (p.1.1.1 k') i τ i' =
          update (p.1.1.1 k') i 0 i' + if i' = i then τ else 0 :=
        fun i' => by by_cases h : i' = i <;> simp [h]
      simp only [hu, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · simp only [Sum.elim_inr, smartPathField_eq, smartPathFieldNoAux_eq,
        update_self, cavityCoef]
      ring
  · rw [update_of_ne hk]
    rcases j with i | u <;>
      simp only [Sum.elim_inl, Sum.elim_inr, smartPathField_eq,
        smartPathFieldNoAux_eq, update_of_ne hk]

/-- Along `quenchedCoord[k, j, p]` with `k ∈ J`, the cavity field vector moves in its
coordinate `k` only, with slope `cos s · cavityCoef N t σ j`. -/
theorem cavityFieldVecBg_cavityQuenchedUpdate {J : Finset (Fin M)} {k : Fin M} (hk : k ∈ J)
    (t q φ s : ℝ) (j : Fin N ⊕ Unit) (p : SmartPathDisorder N M × (Fin M → ℝ)) (τ : ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldVecBg J t q φ s (quenchedLine[k, j, p, τ]).1 (quenchedLine[k, j, p, τ]).2 x =
      update (cavityFieldVecBg J t q φ s p.1 p.2 x) k
        (cavityFieldVecBg J t q φ s (quenchedLine[k, j, p, 0]).1
            (quenchedLine[k, j, p, 0]).2 x k +
          Real.cos s * cavityCoef N t x.1.1 j * τ) := by
  have hS := smartPathField_cavityQuenchedUpdate t k j p τ x.1
  have hz := (cavityQuenchedUpdate_snd_fst k j p τ).2
  have hz0 := (cavityQuenchedUpdate_snd_fst k j p 0).2
  funext k'
  rcases eq_or_ne k' k with rfl | hk'
  · simp only [update_self, cavityFieldVecBg_def, hk, ite_true, hz, hz0, hS]
    ring
  · simp only [update_of_ne hk', cavityFieldVecBg_def, hz, hS]

/-- Along `z_k` with `k ∈ J`, the cavity field vector moves in its coordinate `k` only, with
slope `sin s · √q`. -/
theorem cavityFieldVecBg_update_z {J : Finset (Fin M)} {k : Fin M} (hk : k ∈ J) (t q φ s : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (τ : ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldVecBg J t q φ s ω (update z k τ) x =
      update (cavityFieldVecBg J t q φ s ω z x) k
        (cavityFieldVecBg J t q φ s ω (update z k 0) x k + Real.sin s * Real.sqrt q * τ) := by
  funext k'
  rcases eq_or_ne k' k with rfl | hk'
  · simp only [update_self, cavityFieldVecBg_def, hk, ite_true]
    ring
  · simp only [update_of_ne hk', cavityFieldVecBg_def]

/-- Along `ξ̂_k` with `k ∈ J`, the cavity field vector moves in its coordinate `k` only, with
slope `sin s · √(1 - q)`. -/
theorem cavityFieldVecBg_update_xiHat {J : Finset (Fin M)} {k : Fin M} (hk : k ∈ J) (t q φ s : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (a : SmartPathState N M) (ξ : Fin M → ℝ)
    (τ : ℝ) :
    cavityFieldVecBg J t q φ s ω z (a, update ξ k τ) =
      update (cavityFieldVecBg J t q φ s ω z (a, ξ)) k
        (cavityFieldVecBg J t q φ s ω z (a, update ξ k 0) k +
          Real.sin s * Real.sqrt (1 - q) * τ) := by
  funext k'
  rcases eq_or_ne k' k with rfl | hk'
  · simp only [update_self, cavityFieldVecBg_def, hk, ite_true]
    ring
  · simp only [update_of_ne hk', cavityFieldVecBg_def]

/-- Along `ξ_k` with `k ∈ J`, the cavity field vector moves in its coordinate `k` only, with
slope `cos s · √((1 - t)/(N + 1))`. -/
theorem cavityFieldVecBg_update_xi {J : Finset (Fin M)} {k : Fin M} (hk : k ∈ J) (t q φ s : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (σ : PerceptronSpin N) (ξ ξ' : Fin M → ℝ)
    (τ : ℝ) :
    cavityFieldVecBg J t q φ s ω z ((σ, update ξ k τ), ξ') =
      update (cavityFieldVecBg J t q φ s ω z ((σ, ξ), ξ')) k
        (cavityFieldVecBg J t q φ s ω z ((σ, update ξ k 0), ξ') k +
          Real.cos s * Real.sqrt ((1 - t) / (N + 1)) * τ) := by
  funext k'
  rcases eq_or_ne k' k with rfl | hk'
  · simp only [update_self, cavityFieldVecBg_def, hk, ite_true]
    rw [smartPathField_xi_self t ω k' σ ξ τ]
    ring
  · simp only [update_of_ne hk', cavityFieldVecBg_def, smartPathField_xi_of_ne t ω hk']

/-- **The quenched coordinates are standard Gaussian.** If the entry `(k, i)` of the old rows is a
standard Gaussian coordinate of their law, so is `quenchedCoord[k, inl i, p]` for the cavity
disorder; the coupling `a_k` always is. -/
theorem isStdGaussianCoord_cavityQuenchedCoord {Pold : Measure (Fin M → Fin N → ℝ)}
    [IsFiniteMeasure Pold] (v : ℝ≥0) {k : Fin M}
    (hPold : ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ))) (j : Fin N ⊕ Unit) :
    IsStdGaussianCoord ((smartPathDisorder Pold v).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (fun p => quenchedCoord[k, j, p]) (fun p τ => quenchedLine[k, j, p, τ]) := by
  rw [smartPathDisorder_eq]
  rcases j with i | u
  · exact ((((hPold i).prod_left (Q := Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod_left
      (Q := gaussianReal 0 v)).prod_left (Q := Measure.pi fun _ : Fin M => gaussianReal 0 1) :)
  · exact ((((IsStdGaussianCoord.pi (μ := fun _ : Fin M => gaussianReal 0 1) (j := k)
      isStdGaussianCoord_gaussianReal).prod_right (P := Pold)).prod_left
      (Q := gaussianReal 0 v)).prod_left (Q := Measure.pi fun _ : Fin M => gaussianReal 0 1) :)

/-- The shared Gaussian `z_k` is a standard Gaussian coordinate of the cavity disorder. -/
theorem isStdGaussianCoord_cavity_z (Pold : Measure (Fin M → Fin N → ℝ)) [IsFiniteMeasure Pold]
    (v : ℝ≥0) (k : Fin M) :
    IsStdGaussianCoord ((smartPathDisorder Pold v).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (fun p => p.2 k) (fun p τ => (p.1, update p.2 k τ)) := by
  rw [smartPathDisorder_eq]
  exact ((IsStdGaussianCoord.pi (μ := fun _ : Fin M => gaussianReal 0 1) (j := k)
    isStdGaussianCoord_gaussianReal).prod_right (P := (Pold.prod (Measure.pi fun _ : Fin M =>
      gaussianReal 0 1)).prod (gaussianReal 0 v)) :)

/-- The rows of independent standard Gaussians have standard Gaussian entries. -/
theorem isStdGaussianCoord_gaussianRows (k : Fin M) (i : Fin N) :
    IsStdGaussianCoord (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (fun g => g k i) (fun g τ => update g k (update (g k) i τ)) :=
  ((IsStdGaussianCoord.pi (μ := fun _ : Fin N => gaussianReal 0 1) (j := i)
    isStdGaussianCoord_gaussianReal).pi
    (μ := fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) (j := k) :)

/-! ### One coordinate at a time: the cavity instances -/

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

/-- The Gibbs measure of the cavity with a background angle and the spin law `ρ` is a probability
measure. -/
theorem isProbabilityMeasure_tilted_cavityFieldEnergyBg {ρ : Measure (PerceptronSpin N)}
    [IsFiniteMeasure ρ] [NeZero ρ] {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ}
    (hB : ∀ S, V S ≤ B) (J : Finset (Fin M)) (t q φ s : ℝ)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) :
    IsProbabilityMeasure (((smartBase[ρ, M]).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg V J t q φ s p.1 p.2)) := by
  have : NeZero ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    Measure.prod.instNeZero _ _
  exact isProbabilityMeasure_tilted_of_ae_le
    (measurable_cavityFieldEnergyBg_slice hVm J t q φ s p).aemeasurable
    (ae_of_all _ fun x => cavityFieldEnergyBg_le hB J t q φ s p.1 p.2 x)

/-- The cavity Gibbs measure is a probability measure. -/
theorem isProbabilityMeasure_tilted_cavityFieldEnergy {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V)
    {B : ℝ} (hB : ∀ S, V S ≤ B) (J : Finset (Fin M)) (t q s : ℝ)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) :
    IsProbabilityMeasure (((smartPathBase N M).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergy V J t q s p.1 p.2)) := by
  have e : cavityFieldEnergy V J t q s p.1 p.2 = cavityFieldEnergyBg V J t q 0 s p.1 p.2 :=
    funext fun x => cavityFieldEnergy_eq_bg V J t q s p.1 p.2 x
  rw [e]
  exact isProbabilityMeasure_tilted_cavityFieldEnergyBg (ρ := Measure.count) hVm hB J t q 0 s p

/-! ### Splitting the energy speed into its Gaussian coordinates -/

/-- Every coefficient `cavityCoef_j(σ)` is bounded by `1/√(N+1) + √(t/(N+1))`. -/
theorem abs_cavityCoef_le (t : ℝ) (σ : PerceptronSpin N) (j : Fin N ⊕ Unit) :
    |cavityCoef N t σ j| ≤ (Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1)) := by
  have h1 : 0 ≤ (Real.sqrt (N + 1 : ℕ))⁻¹ := by positivity
  have h2 : 0 ≤ Real.sqrt (t / (N + 1)) := Real.sqrt_nonneg _
  rcases j with i | u
  · simp only [cavityCoef, Sum.elim_inl, abs_mul, abs_units_cast_eq_one, mul_one, abs_of_nonneg h1]
    linarith
  · simp only [cavityCoef, Sum.elim_inr, abs_mul, abs_units_cast_eq_one, mul_one, abs_of_nonneg h2]
    linarith

/-- The coefficient `cavityCoef_j(σ)` is measurable in the state. -/
theorem measurable_cavityCoef (t : ℝ) (j : Fin N ⊕ Unit) :
    Measurable fun x : SmartPathState N M × (Fin M → ℝ) => cavityCoef N t x.1.1 j :=
  (measurable_of_countable fun σ : PerceptronSpin N => cavityCoef N t σ j).comp
    (measurable_fst.comp measurable_fst)

/-- The overlap `cavityCoef(σ) · cavityCoef(τ)` is bounded by `(N+1)` times the square of the
bound of `abs_cavityCoef_le`. -/
theorem abs_cavityCoef_dotProduct_le (t : ℝ) (σ τ : PerceptronSpin N) :
    |cavityCoef N t σ ⬝ᵥ cavityCoef N t τ| ≤
      (N + 1) * (((Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1))) *
        ((Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1)))) := by
  rw [dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ =>
    ((Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1))) *
      ((Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1)))) fun j _ => ?_).trans
    (le_of_eq ?_))
  · rw [abs_mul]
    exact mul_le_mul (abs_cavityCoef_le t σ j) (abs_cavityCoef_le t τ j) (abs_nonneg _)
      (by positivity)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit, nsmul_eq_mul]
    push_cast
    ring

/-- The overlap `cavityCoef(x) · cavityCoef(y)` is jointly measurable in two states. -/
theorem measurable_cavityCoef_dotProduct (t : ℝ) :
    Measurable (uncurry fun x y : SmartPathState N M × (Fin M → ℝ) =>
      cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    ((measurable_cavityCoef t j).comp measurable_fst).mul
      ((measurable_cavityCoef t j).comp measurable_snd)

/-- **The speed of one interpolated field, coordinate by coordinate.** For `k ∈ J`,
`∂_kV(S̃) · dS̃_k/ds = ∑_j g_{k,j} (−sin s · cavityCoef_j ∂_kV) + z_k cos s √q ∂_kV
+ ξ_k (−sin s √((1-t)/(N+1))) ∂_kV + ξ̂_k cos s √(1-q) ∂_kV`. -/
theorem mul_cavityFieldDeriv_eq {J : Finset (Fin M)} {k : Fin M} (hk : k ∈ J) (t q s w : ℝ)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) (x : SmartPathState N M × (Fin M → ℝ)) :
    w * cavityFieldDeriv J t q s p.1 p.2 x k =
      (∑ j, quenchedCoord[k, j, p] * (-Real.sin s * (cavityCoef N t x.1.1 j * w))) +
        p.2 k * (Real.cos s * (Real.sqrt q * w)) +
        x.1.2 k * (-Real.sin s * Real.sqrt ((1 - t) / (N + 1)) * w) +
        x.2 k * (Real.cos s * Real.sqrt (1 - q) * w) := by
  have hsum : ∑ j, quenchedCoord[k, j, p] * (-Real.sin s * (cavityCoef N t x.1.1 j * w)) =
      -Real.sin s * w * (cavityCoef N t x.1.1 ⬝ᵥ Sum.elim (p.1.1.1 k) (fun _ => p.1.1.2 k)) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rcases j with i | u <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> ring
  rw [hsum, cavityFieldDeriv_def, ite_eq_left hk, smartPathField_eq_dotProduct]
  ring

/-- The auxiliary coordinate `ξ_k` of the cavity base law (any spin law `ρ`) is a standard
Gaussian coordinate. -/
theorem isStdGaussianCoord_cavityBase_xi {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    (k : Fin M) :
    IsStdGaussianCoord ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (fun x => x.1.2 k) (fun x τ => ((x.1.1, update x.1.2 k τ), x.2)) := by
  have h : IsStdGaussianCoord (smartBase[ρ, M]) (fun x => x.2 k)
      (fun x τ => (x.1, update x.2 k τ)) :=
    (IsStdGaussianCoord.pi (μ := fun _ : Fin M => gaussianReal 0 1) (j := k)
      isStdGaussianCoord_gaussianReal).prod_right (P := ρ)
  exact (h.prod_left (Q := Measure.pi fun _ : Fin M => gaussianReal 0 1) :)

/-- The new auxiliary coordinate `ξ̂_k` of the cavity base law (any spin law `ρ`) is a standard
Gaussian coordinate. -/
theorem isStdGaussianCoord_cavityBase_xiHat {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    (k : Fin M) :
    IsStdGaussianCoord ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (fun x => x.2 k) (fun x τ => (x.1, update x.2 k τ)) :=
  ((IsStdGaussianCoord.pi (μ := fun _ : Fin M => gaussianReal 0 1) (j := k)
    isStdGaussianCoord_gaussianReal).prod_right (P := smartBase[ρ, M]) :)

/-- The auxiliary coordinate `ξ_k` is integrable under the cavity base law with the spin law `ρ`. -/
theorem integrable_cavityBase_xi {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    (k : Fin M) :
    Integrable (fun x : SmartPathState N M × (Fin M → ℝ) => x.1.2 k)
      ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
  ((integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k) (f := fun x : ℝ => x)
    (by simpa using integrable_pow_gaussianReal 0 1 1)).comp_snd ρ).comp_fst _

/-- The new auxiliary coordinate `ξ̂_k` is integrable under the cavity base law with the spin law
`ρ`. -/
theorem integrable_cavityBase_xiHat {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    (k : Fin M) :
    Integrable (fun x : SmartPathState N M × (Fin M → ℝ) => x.2 k)
      ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
  (integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k) (f := fun x : ℝ => x)
    (by simpa using integrable_pow_gaussianReal 0 1 1)).comp_snd _

/-- The quenched coordinates `g_{k,j}` are integrable under the disorder law. -/
theorem integrable_cavityQuenchedCoord {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (v : ℝ≥0) {k : Fin M} (hPold : ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold)
    (j : Fin N ⊕ Unit) :
    Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) => quenchedCoord[k, j, p])
      ((smartPathDisorder Pold v).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
  have hγ : Integrable (fun ξ : Fin M → ℝ => ξ k) (Measure.pi fun _ : Fin M => gaussianReal 0 1) :=
    integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k) (f := fun x : ℝ => x)
      (by simpa using integrable_pow_gaussianReal 0 1 1)
  rw [smartPathDisorder_eq]
  rcases j with i | u
  · exact (((hPold i).comp_fst (Measure.pi fun _ : Fin M => gaussianReal 0 1)).comp_fst
      (gaussianReal 0 v)).comp_fst (Measure.pi fun _ : Fin M => gaussianReal 0 1)
  · exact (((hγ.comp_snd Pold).comp_fst (gaussianReal 0 v))).comp_fst
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)

end SpinGlasses
