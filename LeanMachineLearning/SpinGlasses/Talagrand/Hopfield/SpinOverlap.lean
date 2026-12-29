/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedTransfer
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.MagnetizationOverlap
import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AveragedOverlaps
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPartition
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurvatureConcentration
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LoadCondition
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PatternConcentration

/-!
# Overlap moments under the spin Gibbs measure (Talagrand, Proposition 4.6.1)

Talagrand, *Spin Glasses*, Section 4.6, Proposition 4.6.1, (4.169)–(4.171). The magnetization Gibbs
measure `G'` is the image of the spin Gibbs measure `count.tilted (-H)` under `σ ↦ m(σ)`, so the
moment bounds (4.157)–(4.162) of Section 4.5 hold verbatim for `ν(f) = E ⟨f(m(σ))⟩`.

* `hopfieldMagnetizationGibbs_eq_map_spin`: `G' = (count.tilted (-H)).map m`.
* `hopfieldMagnetizationGibbs_map_eq_map_spin`: the same for the images of the rows under a linear
  map `A`, with the magnetization `A (m(σ))`.
* `integral_hopfieldMagnetizationGibbs_eq_spin`, `integral_prod_hopfieldMagnetizationGibbs_eq_spin`:
  the corresponding identities for integrals of measurable functions, one and two replicas.
* `exists_const_integral_spinGibbs_overlap_sub_pow_le`: Proposition 4.6.1, with the centred
  coordinate bound (4.158) at every column (used in Section 4.6 at the pivot column).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

universe u v w

section Bridge

variable {ι κ : Type*} [Fintype ι]

/-- **The magnetization for the images of the rows under a linear map** `A` is the image of the
magnetization. -/
theorem map_hopfieldMagnetization {F 𝓕 : Type*} [AddCommGroup F] [Module ℝ F]
    [FunLike 𝓕 (EuclideanSpace ℝ κ) F] [LinearMapClass 𝓕 ℝ (EuclideanSpace ℝ κ) F] (A : 𝓕)
    (η : ι → κ → ℤˣ) (σ : ι → ℤˣ) :
    A (hopfieldMagnetization η σ) = (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
      A (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ) := by
  simp only [hopfieldMagnetization_def, map_smul, map_sum]

/-- **`G'` for the images of the rows under a linear map** `A` is the image of the spin Gibbs
measure for these rows under `σ ↦ A (m(σ))`. -/
theorem hopfieldMagnetizationGibbs_map_eq_map_spin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (A : EuclideanSpace ℝ κ →L[ℝ] E) (β : ℝ)
    (h : ι → ℝ) (η : ι → κ → ℤˣ) :
    hopfieldMagnetizationGibbs β h (fun i => A (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ))) =
    hopfieldRowGibbs[ι, β, h, fun i => A (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ))].map
      fun σ => A (hopfieldMagnetization η σ) := by
  simp only [hopfieldMagnetizationGibbs_def, map_hopfieldMagnetization]

/-- **Integrals under `G'` are spin Gibbs averages of functions of the magnetization**, for any
strongly measurable `g` with values in a normed space. The rows are the images `A (η i)` of the
rows of the pattern matrix under a linear map, with the magnetization `A (m(σ))`. -/
theorem integral_hopfieldMagnetizationGibbs_map_eq_spin {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : EuclideanSpace ℝ κ →L[ℝ] E) (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ)
    {g : E → F} (hg : StronglyMeasurable g) :
    ∫ z, g z ∂hopfieldMagnetizationGibbs β h
        (fun i => A (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ))) =
    ∫ σ, g (A (hopfieldMagnetization η σ))
      ∂hopfieldRowGibbs[ι, β, h, fun i => A (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ))] := by
  rw [hopfieldMagnetizationGibbs_map_eq_map_spin,
    integral_map (measurable_of_finite _).aemeasurable hg.aestronglyMeasurable]

/-- **Integrals under `G' ⊗ G'` are spin Gibbs averages over two replicas**, for any strongly
measurable `g` with values in a normed space, as in
`integral_hopfieldMagnetizationGibbs_map_eq_spin`. -/
theorem integral_prod_hopfieldMagnetizationGibbs_map_eq_spin {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : EuclideanSpace ℝ κ →L[ℝ] E) (β : ℝ) (h : ι → ℝ)
    (η : ι → κ → ℤˣ) {g : E × E → F} (hg : StronglyMeasurable g) :
    ∫ p, g p ∂(hopfieldMagnetizationGibbs β h
        (fun i => A (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ)))).prod
      (hopfieldMagnetizationGibbs β h (fun i => A (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ)))) =
    ∫ s, g (A (hopfieldMagnetization η s.1), A (hopfieldMagnetization η s.2))
      ∂hopfieldRowGibbs[ι, β, h, fun i => A (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ))].prod
        hopfieldRowGibbs[ι, β, h, fun i => A (WithLp.toLp 2 fun k => ((η i k : ℤ) : ℝ))] := by
  rw [hopfieldMagnetizationGibbs_map_eq_map_spin,
    Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _),
    integral_map (measurable_of_finite _).aemeasurable hg.aestronglyMeasurable]
  rfl

variable [Fintype κ]

/-- **`G'` is the image of the spin Gibbs measure (Talagrand, Section 4.6).** For sign patterns
`η i k` and `N > 0` sites, the magnetization Gibbs measure of the rows `η i` is the image of the
Gibbs measure `count.tilted (-H)` of the Hopfield Hamiltonian under `σ ↦ m(σ)`. -/
theorem hopfieldMagnetizationGibbs_eq_map_spin (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ)
    (hN : 0 < Fintype.card ι) :
    hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ)) =
    (Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β h η σ).map
      (hopfieldMagnetization η) := by
  rw [tilted_neg_hopfieldHamiltonian_eq_rowGibbs β h η hN]
  simpa only [ContinuousLinearMap.id_apply] using
    hopfieldMagnetizationGibbs_map_eq_map_spin (.id ℝ (EuclideanSpace ℝ κ)) β h η

/-- Integrals under `G'` for the rows of the pattern matrix are averages for the Hopfield
Hamiltonian. -/
theorem integral_hopfieldMagnetizationGibbs_eq_spin {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ)
    (hN : 0 < Fintype.card ι) {g : EuclideanSpace ℝ κ → F} (hg : StronglyMeasurable g) :
    ∫ z, g z ∂hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ)) =
    ∫ σ, g (hopfieldMagnetization η σ)
      ∂(Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β h η σ) := by
  rw [tilted_neg_hopfieldHamiltonian_eq_rowGibbs β h η hN]
  simpa only [ContinuousLinearMap.id_apply] using
    integral_hopfieldMagnetizationGibbs_map_eq_spin (.id ℝ (EuclideanSpace ℝ κ)) β h η hg

/-- Integrals under `G' ⊗ G'` for the rows of the pattern matrix are averages over two replicas for
the Hopfield Hamiltonian. -/
theorem integral_prod_hopfieldMagnetizationGibbs_eq_spin {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ)
    (hN : 0 < Fintype.card ι) {g : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → F}
    (hg : StronglyMeasurable g) :
    ∫ p, g p ∂(hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
      (hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ))) =
    ∫ s, g (hopfieldMagnetization η s.1, hopfieldMagnetization η s.2)
      ∂(Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β h η σ).prod
        (Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β h η σ) := by
  rw [tilted_neg_hopfieldHamiltonian_eq_rowGibbs β h η hN]
  simpa only [ContinuousLinearMap.id_apply] using
    integral_prod_hopfieldMagnetizationGibbs_map_eq_spin (.id ℝ (EuclideanSpace ℝ κ)) β h η hg

end Bridge

/-- **Talagrand, Proposition 4.6.1 (4.169)–(4.171).** With `L` and `K` from Proposition 4.5.11:
for `β > 1`, `h > 0`, the positive root `m = tanh (β m + h)`, the pivot pattern array,
`N ≥ 1`, `M ≤ m⁴ N / (L β)` and `1 ≤ k ≤ N`, writing `ν(f) = E ⟨f⟩` for the spin Gibbs
measure `count.tilted (-H)` and `m_j(σ)` for the magnetization,
`ν((∑_{j ≠ k₀} m_j² - ρ)^(2k)) ≤ √(K k / N)^k` with `ρ = ν(∑_{j ≠ k₀} m_j²)` (4.169),
`ν((m_j - ν(m_j))^(2k)) ≤ √(K k / N)^k` for every column `j` ((4.158) restated),
`ν((∑_{j ≠ k₀} m_j(σ¹) m_j(σ²) - r)^(2k)) ≤ √(K k / N)^k` with `r` its mean, over two replicas
(4.170), and `ν(m_j^(2k)) ≤ √(K k / N)^k` for `j ≠ k₀` (4.171). -/
theorem exists_const_integral_spinGibbs_overlap_sub_pow_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} [MeasurableSpace Ω]
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, IsPivotSignArray k₀ ζ P →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      ∫ ω, ∫ σ, (∑ j ∈ Finset.univ.filter (· ≠ k₀), hopfieldMagnetization (fun i l => ζ (i, l) ω) σ
          j ^ 2 -
          hopfieldMeanNoiseSq[P, β, fun _ => h, ζ; k₀]) ^ (2 * k) ∂hopfieldGibbs[β, fun _ => h,
              fun i l => ζ (i, l) ω] ∂P ≤
        √(K * k / Fintype.card ι) ^ k ∧
      (∀ j : κ, ∫ ω, ∫ σ, (hopfieldMagnetization (fun i l => ζ (i, l) ω) σ j -
          hopfieldMeanMagnetization[P, β, fun _ => h, ζ; j]) ^ (2 * k) ∂hopfieldGibbs[β, fun _ => h,
              fun i l => ζ (i, l) ω] ∂P ≤
        √(K * k / Fintype.card ι) ^ k) ∧
      ∫ ω, ∫ s, (∑ j ∈ Finset.univ.filter (· ≠ k₀),
            hopfieldMagnetization (fun i l => ζ (i, l) ω) s.1 j * hopfieldMagnetization (fun i l =>
                ζ (i, l) ω) s.2 j -
          hopfieldMeanNoiseOverlap[P, β, fun _ => h, ζ; k₀]) ^ (2 * k)
          ∂(hopfieldGibbs[β, fun _ => h, fun i l => ζ (i, l) ω]).prod
            hopfieldGibbs[β, fun _ => h, fun i l => ζ (i, l) ω] ∂P ≤ √(K * k / Fintype.card ι) ^ k ∧
      (∀ j : κ, j ≠ k₀ → ∫ ω, ∫ σ, hopfieldMagnetization (fun i l => ζ (i, l) ω) σ j ^ (2 * k)
          ∂hopfieldGibbs[β, fun _ => h, fun i l => ζ (i, l) ω] ∂P ≤ √(K * k / Fintype.card ι) ^ k)
              := by
  obtain ⟨L₁, hL₁, h1⟩ := exists_const_integral_magnetizationGibbs_overlap_sub_pow_le.{u, v, w}
  obtain ⟨L₂, hL₂, h2⟩ := exists_const_integral_magnetizationGibbs_coord_pow_le.{u, v, w}
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₁, hK₁, h1'⟩ := h1 hβ hh hm hroot
  obtain ⟨K₂, hK₂, h2'⟩ := h2 hβ hh hm hroot
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hζ hN hload k hk hkN
  let G : Ω → Measure (ι → ℤˣ) := fun ω => hopfieldGibbs[β, fun _ => h, fun i l => ζ (i, l) ω]
  let mag (ω : Ω) : (ι → ℤˣ) → EuclideanSpace ℝ κ := hopfieldMagnetization fun i l => ζ (i, l) ω
  have hLβ (L' : ℝ) (h1L : 1 ≤ L') (h2L : L' ≤ max L₁ L₂) :
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L' * β) * Fintype.card ι :=
    hopfield_load_mono (one_pos.trans_le h1L) h2L (one_pos.trans hβ) (Nat.cast_nonneg _) hload
  have hK : ∀ K' ≤ max K₁ K₂, √(K' * k / Fintype.card ι) ^ k ≤
      √(max K₁ K₂ * k / Fintype.card ι) ^ k := fun K' hle => by gcongr
  -- one-replica and two-replica transfer of integrals from `G'` to the spins
  have t1 : ∀ ω {g : EuclideanSpace ℝ κ → ℝ}, Measurable g →
      ∫ z, g z ∂hopfieldMagnetizationGibbs β (fun _ => h) patternRows[ζ, ω] =
      ∫ σ, g (mag ω σ) ∂G ω := fun ω g hg =>
    integral_hopfieldMagnetizationGibbs_eq_spin β _ (fun i l => ζ (i, l) ω) hN hg.stronglyMeasurable
  have t2 : ∀ ω {g : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ}, Measurable g →
      ∫ p, g p ∂(hopfieldMagnetizationGibbs β (fun _ => h) patternRows[ζ, ω]).prod
        (hopfieldMagnetizationGibbs β (fun _ => h) patternRows[ζ, ω]) =
      ∫ s, g (mag ω s.1, mag ω s.2) ∂(G ω).prod (G ω) := fun ω g hg =>
    integral_prod_hopfieldMagnetizationGibbs_eq_spin β _ (fun i l => ζ (i, l) ω) hN
      hg.stronglyMeasurable
  obtain ⟨hU, hZ, hV⟩ := h1' k₀ hζ hN (hLβ L₁ hL₁ (le_max_left _ _)) k hk hkN
  refine ⟨?_, fun j => ?_, ?_, fun j hj => ?_⟩ -- (4.169), (4.158), (4.170) and (4.171)
  · exact (integral_integral_sub_pow_eq_of_forall_integral_eq mag (fun ω g hg => t1 ω hg)
      (φ := fun y : EuclideanSpace ℝ κ => ∑ j ∈ Finset.univ.filter (· ≠ k₀), y j ^ 2)
      (by fun_prop) (2 * k)).trans_le (hU.trans (hK K₁ (le_max_left _ _)))
  · exact (integral_integral_sub_pow_eq_of_forall_integral_eq mag (fun ω g hg => t1 ω hg)
      (φ := fun y : EuclideanSpace ℝ κ => y j) (by fun_prop) (2 * k)).trans_le
      ((hZ j).trans (hK K₁ (le_max_left _ _)))
  · exact (integral_integral_sub_pow_eq_of_forall_integral_eq (G := fun ω => (G ω).prod (G ω))
      (fun ω s => (mag ω s.1, mag ω s.2)) (fun ω g hg => t2 ω hg)
      (φ := fun q : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ =>
        ∑ j ∈ Finset.univ.filter (· ≠ k₀), q.1 j * q.2 j) (by fun_prop) (2 * k)).trans_le
      (hV.trans (hK K₁ (le_max_left _ _)))
  · have hC := h2' k₀ hζ hN (hLβ L₂ hL₂ (le_max_right _ _)) k hk hkN j hj
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => (t1 ω
      (g := fun y : EuclideanSpace ℝ κ => y j ^ (2 * k)) (by fun_prop)).symm)))
      (hC.trans (hK K₂ (le_max_right _ _)))


section ParameterSigns

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [Fintype κ]

omit [Fintype κ] in
/-- **Signs of the overlap parameters, for any random probability measure on the spins.** Let `G`
be a function of the pattern array with probability measures on the spins as values. With `ν` the
average over the disorder and over independent replicas under `G`, the numbers
`r = ν(∑_{k ∈ s} m_k(σ¹) m_k(σ²))`, `ρ = ν(∑_{k ∈ s} m_k(σ)²)` and `q = ν(N⁻¹ ∑_i σ¹_i σ²_i)`
satisfy `0 ≤ r ≤ ρ ≤ |s|` and `|q| ≤ 1`. Only measurability of the free entries is used. -/
theorem integral_integral_overlap_parameters_le [Finite κ] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1) (hm : ∀ q : {p : ι × κ // p.2 ≠ k₀}, AEMeasurable (ζ q.val) P)
    (G : (ι × κ → ℤˣ) → Measure (ι → ℤˣ)) [∀ a, IsProbabilityMeasure (G a)] (s : Finset κ) :
    0 ≤ ∫ ω, ∫ x, ∑ k ∈ s, hopfieldMagnetization (fun i l => ζ (i, l) ω) x.1 k *
        hopfieldMagnetization (fun i l => ζ (i, l) ω) x.2 k
        ∂(G fun p => ζ p ω).prod (G fun p => ζ p ω) ∂P ∧
      ∫ ω, ∫ x, ∑ k ∈ s, hopfieldMagnetization (fun i l => ζ (i, l) ω) x.1 k *
        hopfieldMagnetization (fun i l => ζ (i, l) ω) x.2 k
        ∂(G fun p => ζ p ω).prod (G fun p => ζ p ω) ∂P ≤
        ∫ ω, ∫ σ, ∑ k ∈ s, hopfieldMagnetization (fun i l => ζ (i, l) ω) σ k ^ 2
          ∂(G fun p => ζ p ω) ∂P ∧
      ∫ ω, ∫ σ, ∑ k ∈ s, hopfieldMagnetization (fun i l => ζ (i, l) ω) σ k ^ 2
          ∂(G fun p => ζ p ω) ∂P ≤ s.card ∧
      |∫ ω, ∫ x, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
        ∂(G fun p => ζ p ω).prod (G fun p => ζ p ω) ∂P| ≤ 1 := by
  have := Fintype.ofFinite κ
  have hb := fun ω => integral_prod_sum_mul_nonneg_and_le_of_memLp (G fun p => ζ p ω) s
    (fun k σ => hopfieldMagnetization (fun l k => ζ (l, k) ω) σ k) fun _ _ => .of_discrete
  refine ⟨integral_nonneg fun ω => (hb ω).1, integral_mono
    (integrable_comp_pivot_array k₀ hpiv hm fun a => ∫ x, ∑ k ∈ s,
      hopfieldMagnetization (fun l k => a (l, k)) x.1 k *
        hopfieldMagnetization (fun l k => a (l, k)) x.2 k ∂(G a).prod (G a))
    (integrable_comp_pivot_array k₀ hpiv hm fun a => ∫ σ, ∑ k ∈ s,
      hopfieldMagnetization (fun l k => a (l, k)) σ k ^ 2 ∂G a) fun ω => (hb ω).2,
    (le_abs_self _).trans (abs_integral_le_of_forall_abs_le _ fun ω =>
      abs_integral_le_of_forall_abs_le _ fun σ => ?_),
    abs_integral_le_of_forall_abs_le _ fun ω => abs_integral_le_of_forall_abs_le _ fun x =>
      abs_inv_mul_units_dotProduct_le_one le_rfl x.1 x.2⟩
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => ?_).trans_eq (by simp)
  exact (sq_le_one_iff_abs_le_one _).2 (abs_hopfieldMagnetization_apply_le_one _ σ k)

/-- **Signs of the parameters of Section 4.6.** With `ν` the disorder average of the Gibbs
average, the parameters `r = ν(∑_{k ∈ s} m_k(σ¹) m_k(σ²))`, `ρ = ν(∑_{k ∈ s} m_k(σ)²)` and
`q = ν(N⁻¹ ∑_i σ¹_i σ²_i)` satisfy `0 ≤ r ≤ ρ` and `|q| ≤ 1`. Talagrand uses `0 ≤ r ≤ ρ`
implicitly for the square roots in (4.180); here `s` is any set of patterns (the book's
`2 ≤ k ≤ M`). Only measurability of the free entries is used. -/
theorem hopfieldGibbs_overlap_parameters_le (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1) (hm : ∀ q : {p : ι × κ // p.2 ≠ k₀}, AEMeasurable (ζ q.val) P)
    (β h : ℝ) (s : Finset κ) :
    0 ≤ ∫ ω, ∫ x, ∑ k ∈ s, hopfieldMagnetization (fun i l => ζ (i, l) ω) x.1 k *
        hopfieldMagnetization (fun i l => ζ (i, l) ω) x.2 k
        ∂(hopfieldGibbs[β, fun _ => h, fun i l => ζ (i, l) ω]).prod
          hopfieldGibbs[β, fun _ => h, fun i l => ζ (i, l) ω] ∂P ∧
      ∫ ω, ∫ x, ∑ k ∈ s, hopfieldMagnetization (fun i l => ζ (i, l) ω) x.1 k *
        hopfieldMagnetization (fun i l => ζ (i, l) ω) x.2 k
        ∂(hopfieldGibbs[β, fun _ => h, fun i l => ζ (i, l) ω]).prod
          hopfieldGibbs[β, fun _ => h, fun i l => ζ (i, l) ω] ∂P ≤
        ∫ ω, ∫ σ, ∑ k ∈ s, hopfieldMagnetization (fun i l => ζ (i, l) ω) σ k ^ 2
          ∂hopfieldGibbs[β, fun _ => h, fun i l => ζ (i, l) ω] ∂P ∧
      |hopfieldMeanOverlap[P, β, fun _ => h, ζ; (Fintype.card ι : ℝ)]| ≤ 1 := by
  have hprob (a : ι × κ → ℤˣ) :
      IsProbabilityMeasure hopfieldGibbs[β, fun _ => h, fun i l => a (i, l)] :=
    isProbabilityMeasure_tilted .of_finite
  obtain ⟨h1, h2, -, h3⟩ := integral_integral_overlap_parameters_le k₀ hpiv hm
    (fun a => hopfieldGibbs[β, fun _ => h, fun i l => a (i, l)]) s
  exact ⟨h1, h2, h3⟩

/-- The mean magnetization along one pattern is at most one in absolute value. -/
theorem abs_hopfieldMeanMagnetization_le_one (ζ : ι × κ → Ω → ℤˣ) (β : ℝ) (h : ι → ℝ) (k : κ) :
    |hopfieldMeanMagnetization[P, β, h, ζ; k]| ≤ 1 := by
  have hprob : ∀ η : ι → κ → ℤˣ, IsProbabilityMeasure hopfieldGibbs[β, h, η] := fun η =>
    isProbabilityMeasure_tilted .of_finite
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun ω => ?_)).trans_eq (by simp)
  exact (norm_integral_le_of_norm_le_const (C := 1)
    (.of_forall fun σ => abs_hopfieldMagnetization_apply_le_one _ σ k)).trans_eq (by simp)

omit [IsProbabilityMeasure P] in
/-- The mean of `∑_{k ≠ k₀} m_k²` is at most the mean of `max_σ ‖m(σ)‖²`. -/
theorem hopfieldMeanNoiseSq_le_integral_iSup [DecidableEq κ] (ζ : ι × κ → Ω → ℤˣ) (β : ℝ)
    (h : ι → ℝ) (k₀ : κ) (hi : Integrable (fun ω => ⨆ σ : ι → ℤˣ,
      ‖hopfieldMagnetization (fun i l => ζ (i, l) ω) σ‖ ^ 2) P) :
    hopfieldMeanNoiseSq[P, β, h, ζ; k₀] ≤
      ∫ ω, ⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization (fun i l => ζ (i, l) ω) σ‖ ^ 2 ∂P := by
  have hprob : ∀ η : ι → κ → ℤˣ, IsProbabilityMeasure hopfieldGibbs[β, h, η] := fun η =>
    isProbabilityMeasure_tilted .of_finite
  refine integral_mono_of_nonneg (.of_forall fun ω => integral_nonneg fun σ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) hi (.of_forall fun ω => ?_)
  refine (integral_mono .of_finite (integrable_const _) fun σ => ?_).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])
  exact (sum_filter_ne_sq_le_norm_sq k₀ _).trans (le_ciSup
    (f := fun σ => ‖hopfieldMagnetization (fun i l => ζ (i, l) ω) σ‖ ^ 2)
      (Set.finite_range _).bddAbove σ)

end ParameterSigns

end SpinGlasses
