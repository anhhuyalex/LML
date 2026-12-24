/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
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
`cavityCoef`, and the decomposition `cavityFieldDeriv_eq_sum_coordinates` of the field speed.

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
    Measure.prod.instNeZero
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
  · simp only [cavityCoef, Sum.elim_inl, abs_mul, abs_unit_intCast, mul_one,
      abs_of_nonneg h1]
    linarith
  · simp only [cavityCoef, Sum.elim_inr, abs_mul, abs_unit_intCast, mul_one,
      abs_of_nonneg h2]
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
  · exact abs_mul_le_mul_of_abs_le (abs_cavityCoef_le t σ j) (abs_cavityCoef_le t τ j)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit, nsmul_eq_mul]
    push_cast
    ring

/-- The overlap `cavityCoef(x) · cavityCoef(y)` is jointly measurable in two states. -/
theorem measurable_cavityCoef_dotProduct (t : ℝ) :
    Measurable (uncurry fun x y : SmartPathState N M × (Fin M → ℝ) =>
      cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) :=
  ((measurable_pi_iff.2 (measurable_cavityCoef t)).comp measurable_fst).dotProduct
    ((measurable_pi_iff.2 (measurable_cavityCoef t)).comp measurable_snd)

/-- The slopes and speeds of the cavity field along its Gaussian coordinates have a common bound:
they are the factors `cavityCoef_j`, `√q`, `√((1 - t)/(N + 1))`, `√(1 - q)` times `± sin s` or
`cos s`. -/
theorem exists_abs_cavitySlope_le (N : ℕ) (t q s : ℝ) :
    ∃ B : ℝ, ((∀ j σ, |Real.cos s * cavityCoef N t σ j| ≤ B) ∧ |Real.cos s * √q| ≤ B ∧
        |Real.cos s * √((1 - t) / (N + 1))| ≤ B ∧ |Real.cos s * √(1 - q)| ≤ B) ∧
      (|Real.sin s * √q| ≤ B ∧ |Real.sin s * √(1 - q)| ≤ B) ∧
      (∀ j σ, |-Real.sin s * cavityCoef N t σ j| ≤ B) ∧
        |-Real.sin s * √((1 - t) / (N + 1))| ≤ B := by
  have hc (x : ℝ) : |Real.cos s * x| ≤ |x| :=
    (abs_mul _ x).trans_le (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one s))
  have hs (x : ℝ) : |Real.sin s * x| ≤ |x| :=
    (abs_mul _ x).trans_le (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one s))
  have hn (x : ℝ) : |-Real.sin s * x| ≤ |x| := by rw [neg_mul, abs_neg]; exact hs x
  have h : 0 ≤ (√(N + 1 : ℕ))⁻¹ + √(t / (N + 1)) := by positivity
  have hB {x : ℝ} (hx : x = (√(N + 1 : ℕ))⁻¹ + √(t / (N + 1)) ∨ x = |√q| ∨
      x = |√((1 - t) / (N + 1))| ∨ x = |√(1 - q)|) : x ≤ (√(N + 1 : ℕ))⁻¹ + √(t / (N + 1)) +
        |√q| + |√((1 - t) / (N + 1))| + |√(1 - q)| := by
    have h₁ := abs_nonneg √q
    have h₂ := abs_nonneg √((1 - t) / (N + 1))
    have h₃ := abs_nonneg √(1 - q)
    rcases hx with rfl | rfl | rfl | rfl <;> linarith only [h, h₁, h₂, h₃]
  exact ⟨_, ⟨fun j σ => (hc _).trans ((abs_cavityCoef_le t σ j).trans (hB (by simp))),
    (hc _).trans (hB (by simp)), (hc _).trans (hB (by simp)), (hc _).trans (hB (by simp))⟩,
    ⟨(hs _).trans (hB (by simp)), (hs _).trans (hB (by simp))⟩,
    fun j σ => (hn _).trans ((abs_cavityCoef_le t σ j).trans (hB (by simp))),
    (hn _).trans (hB (by simp))⟩

/-- **The covariance of the cavity field and its speed.** The quenched coordinates `g_{k,j}`, `z_k`
give the kernel `sin s cos s (q - R^t)` between two replicas. -/
theorem sum_cavitySlope_mul_cavitySpeed {q : ℝ} (hq : 0 ≤ q) (t s : ℝ) (σ τ : PerceptronSpin N) :
    ∑ j, Real.cos s * cavityCoef N t σ j * (-Real.sin s * cavityCoef N t τ j) +
        Real.sin s * √q * (Real.cos s * √q) =
      Real.sin s * Real.cos s * (q - cavityCoef N t σ ⬝ᵥ cavityCoef N t τ) := by
  have h : ∑ j, Real.cos s * cavityCoef N t σ j * (-Real.sin s * cavityCoef N t τ j) =
      -(Real.sin s * Real.cos s) * (cavityCoef N t σ ⬝ᵥ cavityCoef N t τ) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  linear_combination h + (Real.sin s * Real.cos s) * Real.sq_sqrt hq

/-- **The cavity field and its speed are uncorrelated at one state.** The variance of the field is
the same at all angles: the part `sin s cos s (q - R^t(σ, σ))` of the quenched coordinates cancels
the part of the base coordinates `ξ_k`, `ξ̂_k`. -/
theorem cavitySlope_mul_cavitySpeed_self {t q : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ≤ 1)
    (s : ℝ) (σ : PerceptronSpin N) :
    Real.sin s * Real.cos s * (q - cavityCoef N t σ ⬝ᵥ cavityCoef N t σ) +
      (Real.cos s * √((1 - t) / (N + 1)) * (-Real.sin s * √((1 - t) / (N + 1))) +
        Real.sin s * √(1 - q) * (Real.cos s * √(1 - q))) = 0 := by
  linear_combination (-(Real.sin s * Real.cos s)) * cavityCoef_dotProduct_self_add ht σ +
    (Real.sin s * Real.cos s) * Real.sq_sqrt (sub_nonneg.2 hq)

/-- The shared Gaussian `z_k` is integrable under the cavity disorder law. -/
theorem integrable_cavity_z (Pold : Measure (Fin M → Fin N → ℝ)) [IsFiniteMeasure Pold] (v : ℝ≥0)
    (k : Fin M) :
    Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) => p.2 k)
      ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
  (integrable_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k)
    IsGaussian.integrable_id).comp_snd _

/-- **The speed of one cavity field in its Gaussian coordinates.** For `k ∈ J`,
`dS̃_k/ds = ∑_j (−sin s · cavityCoef_j) g_{k,j} + cos s √q z_k − sin s √((1-t)/(N+1)) ξ_k
+ cos s √(1-q) ξ̂_k`, written as the sum over the quenched coordinates (`g_{k,j}`, `z_k`) and the
sum over the base coordinates (`ξ_k`, `ξ̂_k`). -/
theorem cavityFieldDeriv_eq_sum_coordinates {J : Finset (Fin M)} {k : Fin M} (hk : k ∈ J)
    (t q s : ℝ) (p : SmartPathDisorder N M × (Fin M → ℝ)) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldDeriv J t q s p.1 p.2 x k =
      ∑ i, Sum.elim (fun j (σ : PerceptronSpin N) => -Real.sin s * cavityCoef N t σ j)
          (fun (_ : Unit) _ => Real.cos s * √q) i x.1.1 *
        Sum.elim (fun j (p : SmartPathDisorder N M × (Fin M → ℝ)) => quenchedCoord[k, j, p])
          (fun (_ : Unit) p => p.2 k) i p +
      ∑ l, Sum.elim (fun (_ : Unit) (_ : PerceptronSpin N) => -Real.sin s * √((1 - t) / (N + 1)))
          (fun (_ : Unit) _ => Real.cos s * √(1 - q)) l x.1.1 *
        Sum.elim (fun (_ : Unit) (x : SmartPathState N M × (Fin M → ℝ)) => x.1.2 k)
          (fun (_ : Unit) x => x.2 k) l x := by
  have hsum : ∑ j, -Real.sin s * cavityCoef N t x.1.1 j * quenchedCoord[k, j, p] =
      -Real.sin s * (cavityCoef N t x.1.1 ⬝ᵥ Sum.elim (p.1.1.1 k) (fun _ => p.1.1.2 k)) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  rw [Fintype.sum_sum_type (α₁ := Fin N ⊕ Unit), Fintype.sum_sum_type (α₁ := Unit)]
  simp only [Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
  rw [hsum, cavityFieldDeriv_def, ite_eq_left hk, smartPathField_eq_dotProduct]
  ring

/-- The auxiliary coordinate `ξ_k` of the cavity base law (any spin law `ρ`) is a standard
Gaussian coordinate. -/
theorem isStdGaussianCoord_cavityBase_xi {ρ : Measure (PerceptronSpin N)}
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
theorem isStdGaussianCoord_cavityBase_xiHat {ρ : Measure (PerceptronSpin N)}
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
  ((integrable_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k)
    IsGaussian.integrable_id).comp_snd ρ).comp_fst _

/-- The new auxiliary coordinate `ξ̂_k` is integrable under the cavity base law with the spin law
`ρ`. -/
theorem integrable_cavityBase_xiHat {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    (k : Fin M) :
    Integrable (fun x : SmartPathState N M × (Fin M → ℝ) => x.2 k)
      ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
  (integrable_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k)
    IsGaussian.integrable_id).comp_snd _

/-- The quenched coordinates `g_{k,j}` are integrable under the disorder law. -/
theorem integrable_cavityQuenchedCoord {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (v : ℝ≥0) {k : Fin M} (hPold : ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold)
    (j : Fin N ⊕ Unit) :
    Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) => quenchedCoord[k, j, p])
      ((smartPathDisorder Pold v).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
  have hγ : Integrable (fun ξ : Fin M → ℝ => ξ k) (Measure.pi fun _ : Fin M => gaussianReal 0 1) :=
    integrable_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k) IsGaussian.integrable_id
  rw [smartPathDisorder_eq]
  rcases j with i | u
  · exact (((hPold i).comp_fst (Measure.pi fun _ : Fin M => gaussianReal 0 1)).comp_fst
      (gaussianReal 0 v)).comp_fst (Measure.pi fun _ : Fin M => gaussianReal 0 1)
  · exact (((hγ.comp_snd Pold).comp_fst (gaussianReal 0 v))).comp_fst
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)

end SpinGlasses
