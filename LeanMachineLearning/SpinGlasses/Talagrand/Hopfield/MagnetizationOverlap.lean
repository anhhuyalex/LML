/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Group.ConvolutionJensen
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPressureLaw
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SmoothedTwoReplica

/-!
# Overlap moments under the magnetization Gibbs measure (Talagrand, Proposition 4.5.11)

Talagrand, *Spin Glasses*, Section 4.5, Proposition 4.5.11, (4.157)–(4.159). The smoothed Gibbs
measure is `Ḡ = G' ∗ γ`, with `G'` the law of the magnetization `m(σ)` under the Gibbs measure and
`γ` the centred Gaussian of covariance `(β N)⁻¹ Id`. The noise `γ` moves the means of `z_j`,
`U_{1,1}` and `U_{1,2}` only by constants, so by Jensen's inequality in `γ` the centred moments
under `G'` are at most those under `Ḡ` (Proposition 4.5.10).

* `integral_integral_magnetizationGibbs_sub_pow_le`,
  `integral_integral_magnetizationGibbs_prod_sub_pow_le`: the comparison
  `E ⟨(g - E ⟨g⟩')^(2k)⟩' ≤ E ⟨(g - E ⟨g⟩⁻)^(2k)⟩⁻` for one replica and for two
  (`Ḡ ⊗ Ḡ = (G' ⊗ G') ∗ (γ ⊗ γ)`), from
  `MeasureTheory.integral_integral_sub_pow_le_integral_integral_conv`.
* `integrable_and_integral_coord_add_map_smul_stdGaussian`,
  `integrable_and_integral_offPivotSq_add_map_smul_stdGaussian`,
  `integrable_and_integral_overlap_add_prod_map_smul_stdGaussian`: the means of `z_j`, `U_{1,1}`,
  `U_{1,2}` under the noise.
* `exists_const_integral_magnetizationGibbs_overlap_sub_pow_le`: (4.157)–(4.159).
* `hopfieldMagnetizationGibbs_map_linearIsometryEquiv`: `G'` of isometric rows is the image of `G'`.
* `integral_integral_coord_magnetizationGibbs_eq_zero`: `E ⟨z_j⟩' = 0` for `j ≠ k₀`, by flipping
  the signs of column `j` (`integral_comp_arrayColumnEquiv_eq_of_pivot`).
* `exists_const_integral_magnetizationGibbs_coord_pow_le`: Proposition 4.5.12 (4.162).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w

section Noise

variable {κ : Type*} [Fintype κ] [Nonempty κ] (c : ℝ)

/-- The coordinates of the scaled Gaussian noise are integrable, centred and square-integrable. -/
theorem integrable_and_integral_coord_map_smul_stdGaussian (j : κ) :
    Integrable (fun y : EuclideanSpace ℝ κ => y j) ((stdGaussian _).map (c • ·)) ∧
      ∫ y : EuclideanSpace ℝ κ, y j ∂(stdGaussian _).map (c • ·) = 0 ∧
      Integrable (fun y : EuclideanSpace ℝ κ => y j ^ 2) ((stdGaussian _).map (c • ·)) := by
  obtain ⟨h1, h0⟩ := integrable_and_integral_strongDual_map_smul_stdGaussian c
    (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ κ))
  refine ⟨by simpa using h1, by simpa using h0, ?_⟩
  refine (integral_norm_pow_map_smul_stdGaussian_le c 1).1.mono' (by fun_prop)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_one]
  have h := PiLp.norm_apply_le y j
  rw [Real.norm_eq_abs] at h
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- **The noise does not move `z_j`:** `∫ (x + y)_j dγ(y) = x_j`. -/
theorem integrable_and_integral_coord_add_map_smul_stdGaussian (j : κ) (x : EuclideanSpace ℝ κ) :
    Integrable (fun y => (x + y) j) ((stdGaussian _).map (c • ·)) ∧
      ∫ y, (x + y) j ∂(stdGaussian _).map (c • ·) = x j + 0 := by
  obtain ⟨h1, h0, -⟩ := integrable_and_integral_coord_map_smul_stdGaussian c j
  simp only [PiLp.add_apply]
  refine ⟨(integrable_const _).add h1, ?_⟩
  rw [integral_add (integrable_const _) h1, h0]
  simp

/-- **The noise moves `U_{1,1}` by a constant:**
`∫ U_{1,1}(x + y) dγ(y) = U_{1,1}(x) + ∑_{j ≠ k₀} ∫ y_j² dγ`. -/
theorem integrable_and_integral_offPivotSq_add_map_smul_stdGaussian [DecidableEq κ] (k₀ : κ)
    (x : EuclideanSpace ℝ κ) :
    Integrable (fun y => ∑ j ∈ Finset.univ.filter (· ≠ k₀), (x + y) j ^ 2)
        ((stdGaussian _).map (c • ·)) ∧
      ∫ y, ∑ j ∈ Finset.univ.filter (· ≠ k₀), (x + y) j ^ 2 ∂(stdGaussian _).map (c • ·) =
        ∑ j ∈ Finset.univ.filter (· ≠ k₀), x j ^ 2 +
          ∑ j ∈ Finset.univ.filter (· ≠ k₀),
            ∫ y : EuclideanSpace ℝ κ, y j ^ 2 ∂(stdGaussian _).map (c • ·) := by
  have hj : ∀ j, (fun y : EuclideanSpace ℝ κ => (x + y) j ^ 2) =
      fun y => x j ^ 2 + (2 * x j * y j + y j ^ 2) := fun j => funext fun y => by
    simp only [PiLp.add_apply]; ring
  have hI : ∀ j, Integrable (fun y : EuclideanSpace ℝ κ => 2 * x j * y j + y j ^ 2)
      ((stdGaussian _).map (c • ·)) := fun j => by
    obtain ⟨h1, -, h2⟩ := integrable_and_integral_coord_map_smul_stdGaussian c j
    exact (h1.const_mul _).add h2
  have hij : ∀ j, Integrable (fun y : EuclideanSpace ℝ κ => (x + y) j ^ 2)
      ((stdGaussian _).map (c • ·)) := fun j => by
    rw [hj]
    exact (integrable_const _).add (hI j)
  have hint : ∀ j, ∫ y : EuclideanSpace ℝ κ, (x + y) j ^ 2 ∂(stdGaussian _).map (c • ·) =
      x j ^ 2 + ∫ y : EuclideanSpace ℝ κ, y j ^ 2 ∂(stdGaussian _).map (c • ·) := fun j => by
    obtain ⟨h1, h0, h2⟩ := integrable_and_integral_coord_map_smul_stdGaussian c j
    have h1' : Integrable (fun y : EuclideanSpace ℝ κ => 2 * x j * y j)
        ((stdGaussian _).map (c • ·)) := h1.const_mul _
    rw [hj, integral_add (integrable_const _) (hI j), integral_add h1' h2, integral_const_mul, h0]
    simp
  refine ⟨integrable_finsetSum _ fun j _ => hij j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hij j]
  simp_rw [hint]
  rw [Finset.sum_add_distrib]

/-- **The noise does not move `U_{1,2}`:** for two independent noises,
`∫ U_{1,2}(x + y) d(γ ⊗ γ)(y) = U_{1,2}(x)`. -/
theorem integrable_and_integral_overlap_add_prod_map_smul_stdGaussian [DecidableEq κ] (k₀ : κ)
    (x : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) :
    Integrable (fun y => ∑ j ∈ Finset.univ.filter (· ≠ k₀), (x + y).1 j * (x + y).2 j)
        (((stdGaussian _).map (c • ·)).prod ((stdGaussian _).map (c • ·))) ∧
      ∫ y, ∑ j ∈ Finset.univ.filter (· ≠ k₀), (x + y).1 j * (x + y).2 j
          ∂((stdGaussian _).map (c • ·)).prod ((stdGaussian _).map (c • ·)) =
        ∑ j ∈ Finset.univ.filter (· ≠ k₀), x.1 j * x.2 j + 0 := by
  set γ : Measure (EuclideanSpace ℝ κ) := (stdGaussian _).map (c • ·)
  have hj : ∀ j, (fun y : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ => (x + y).1 j * (x + y).2 j) =
      fun y => x.1 j * x.2 j + (x.1 j * y.2 j + (x.2 j * y.1 j + y.1 j * y.2 j)) :=
    fun j => funext fun y => by simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring
  have hI : ∀ j, Integrable (fun y : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ =>
      x.1 j * y.2 j + (x.2 j * y.1 j + y.1 j * y.2 j)) (γ.prod γ) := fun j => by
    obtain ⟨h1, -, -⟩ := integrable_and_integral_coord_map_smul_stdGaussian c j
    exact ((h1.comp_snd γ).const_mul _).add (((h1.comp_fst γ).const_mul _).add (h1.mul_prod h1))
  have hij : ∀ j, Integrable (fun y : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ =>
      (x + y).1 j * (x + y).2 j) (γ.prod γ) := fun j => by
    rw [hj]; exact (integrable_const _).add (hI j)
  have hint : ∀ j, ∫ y, (x + y).1 j * (x + y).2 j ∂γ.prod γ = x.1 j * x.2 j := fun j => by
    obtain ⟨h1, h0, -⟩ := integrable_and_integral_coord_map_smul_stdGaussian c j
    have a1 : Integrable (fun y : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ => x.1 j * y.2 j)
        (γ.prod γ) := (h1.comp_snd γ).const_mul _
    have a2 : Integrable (fun y : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ => x.2 j * y.1 j)
        (γ.prod γ) := (h1.comp_fst γ).const_mul _
    have a3 : Integrable (fun y : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ => y.1 j * y.2 j)
        (γ.prod γ) := h1.mul_prod h1
    have a23 : Integrable (fun y : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ =>
        x.2 j * y.1 j + y.1 j * y.2 j) (γ.prod γ) := a2.add a3
    have i1 : ∫ y, x.1 j * y.2 j ∂γ.prod γ = 0 := by
      rw [integral_const_mul, integral_fun_snd (fun y : EuclideanSpace ℝ κ => y j), h0]; simp
    have i2 : ∫ y, x.2 j * y.1 j ∂γ.prod γ = 0 := by
      rw [integral_const_mul, integral_fun_fst (fun y : EuclideanSpace ℝ κ => y j), h0]; simp
    have i3 : ∫ y, y.1 j * y.2 j ∂γ.prod γ = 0 := by
      rw [integral_prod_mul (fun y : EuclideanSpace ℝ κ => y j) (fun y : EuclideanSpace ℝ κ => y j),
        h0]
      simp
    rw [hj, integral_add (integrable_const _) (hI j), integral_add a1 a23, integral_add a2 a3, i1,
      i2, i3]
    simp
  refine ⟨integrable_finsetSum _ fun j _ => hij j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hij j]
  simp_rw [hint]
  simp

end Noise

/-- **Proposition 4.5.11, one replica: the comparison of `G'` with `Ḡ`.** For the pivot pattern
array, `β > 0`, a continuous `g` with `|g z| ≤ c₀ (1 + ‖z‖²)` whose mean the noise `γ` moves by a
constant `C` (`∫ g (x + y) dγ(y) = g x + C`), and every `k`,
`E ⟨(g - E ⟨g⟩')^(2k)⟩' ≤ E ⟨(g - E ⟨g⟩⁻)^(2k)⟩⁻`. -/
theorem integral_integral_magnetizationGibbs_sub_pow_le {Ω ι κ : Type*} [Fintype ι] [Fintype κ]
    {_ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    {β : ℝ} (hβ : 0 < β) (h : ι → ℝ) {g : EuclideanSpace ℝ κ → ℝ} (hgc : Continuous g) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hg : ∀ z, |g z| ≤ c₀ * (1 + ‖z‖ ^ 2)) {C : ℝ}
    (hgi : ∀ x, Integrable (fun y => g (x + y))
      ((stdGaussian (EuclideanSpace ℝ κ)).map fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y))
    (hmean : ∀ x, ∫ y, g (x + y) ∂(stdGaussian (EuclideanSpace ℝ κ)).map
      (fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y) = g x + C) (k : ℕ) :
    ∫ ω, ∫ x, (g x - ∫ ω', ∫ y, g y ∂hopfieldMagnetizationGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∂P) ^
        (2 * k) ∂hopfieldMagnetizationGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∂P ≤
      ∫ ω, ∫ z, (g z - ∫ ω', ∫ y, g y ∂hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∂P) ^
        (2 * k) ∂hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∂P := by
  have : Nonempty κ := ⟨k₀⟩
  have hfin : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  set γ : Measure (EuclideanSpace ℝ κ) := (stdGaussian (EuclideanSpace ℝ κ)).map
    (fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y) with hγ
  have e : ∀ η : ι → EuclideanSpace ℝ κ,
      hopfieldSmoothedGibbs β h η = hopfieldMagnetizationGibbs β h η ∗ γ :=
    fun η => hopfieldSmoothedGibbs_def β h η
  have hg1 : ∀ η : ι → EuclideanSpace ℝ κ, Integrable g (hopfieldMagnetizationGibbs β h η ∗ γ) :=
    fun η => by
      rw [← e]
      exact integrable_hopfieldSmoothedGibbs_of_abs_le _ hβ hN h hgc.aestronglyMeasurable 1
        fun z => by simpa using hg z
  have hgk : ∀ (η : ι → EuclideanSpace ℝ κ) (a : ℝ),
      Integrable (fun z => (g z - a) ^ (2 * k)) (hopfieldMagnetizationGibbs β h η ∗ γ) :=
    fun η a => by
      rw [← e]
      exact integrable_sub_pow_hopfieldSmoothedGibbs _ hβ hN h hgc hc₀ hg a _
  simp only [e]
  exact integral_integral_sub_pow_le_integral_integral_conv
    (fun ω => hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))) γ hgi
    hmean (fun ω => hg1 _) (hfin fun b => ∫ z, g z ∂(hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∗ γ)) k
    (fun ω => hgk _ _)
    (hfin fun b => ∫ z, (g z - ∫ ω', ∫ y, g y ∂(hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∗ γ) ∂P) ^
      (2 * k) ∂(hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∗ γ))

/-- **Proposition 4.5.11, two replicas: the comparison of `G' ⊗ G'` with `Ḡ ⊗ Ḡ`.** For the pivot
pattern array, `β > 0`, a continuous `g` on pairs with `|g p| ≤ c₀ (1 + ‖p‖²)` (sup norm) whose
mean the noise `γ ⊗ γ` moves by a constant `C`, and every `k`,
`E ⟨(g - E ⟨g⟩')^(2k)⟩' ≤ E ⟨(g - E ⟨g⟩⁻)^(2k)⟩⁻`, the averages being over two replicas. -/
theorem integral_integral_magnetizationGibbs_prod_sub_pow_le {Ω ι κ : Type*} [Fintype ι]
    [Fintype κ] {_ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (k₀ : κ)
    {ζ : ι × κ → Ω → ℤˣ} (hN : 0 < Fintype.card ι) (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    {β : ℝ} (hβ : 0 < β) (h : ι → ℝ) {g : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ}
    (hgc : Continuous g) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hg : ∀ p, |g p| ≤ c₀ * (1 + ‖p‖ ^ 2)) {C : ℝ}
    (hgi : ∀ x, Integrable (fun y => g (x + y))
      (((stdGaussian (EuclideanSpace ℝ κ)).map
        fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y).prod
      ((stdGaussian (EuclideanSpace ℝ κ)).map fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y)))
    (hmean : ∀ x, ∫ y, g (x + y) ∂((stdGaussian (EuclideanSpace ℝ κ)).map
        fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y).prod
      ((stdGaussian (EuclideanSpace ℝ κ)).map fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y) =
        g x + C) (k : ℕ) :
    ∫ ω, ∫ x, (g x - ∫ ω', ∫ y, g y ∂(hopfieldMagnetizationGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
        (hopfieldMagnetizationGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ))) ∂P) ^
        (2 * k) ∂(hopfieldMagnetizationGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
        (hopfieldMagnetizationGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))) ∂P ≤
      ∫ ω, ∫ z, (g z - ∫ ω', ∫ y, g y ∂(hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
        (hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ))) ∂P) ^
        (2 * k) ∂(hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
        (hopfieldSmoothedGibbs β h
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))) ∂P := by
  have : Nonempty κ := ⟨k₀⟩
  have hfin : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  set γ : Measure (EuclideanSpace ℝ κ) := (stdGaussian (EuclideanSpace ℝ κ)).map
    (fun y => (Real.sqrt (β * Fintype.card ι))⁻¹ • y) with hγ
  have e : ∀ η : ι → EuclideanSpace ℝ κ,
      (hopfieldSmoothedGibbs β h η).prod (hopfieldSmoothedGibbs β h η) =
        ((hopfieldMagnetizationGibbs β h η).prod (hopfieldMagnetizationGibbs β h η)) ∗
          (γ.prod γ) := fun η => by
    rw [hopfieldSmoothedGibbs_def, Measure.conv_prod_conv]
  have hg1 : ∀ η : ι → EuclideanSpace ℝ κ, Integrable g
      (((hopfieldMagnetizationGibbs β h η).prod (hopfieldMagnetizationGibbs β h η)) ∗
        (γ.prod γ)) := fun η => by
    rw [← e]
    simpa using integrable_sub_pow_prod_hopfieldSmoothedGibbs η hβ hN h hgc hc₀ hg 0 1
  have hgk : ∀ (η : ι → EuclideanSpace ℝ κ) (a : ℝ), Integrable (fun z => (g z - a) ^ (2 * k))
      (((hopfieldMagnetizationGibbs β h η).prod (hopfieldMagnetizationGibbs β h η)) ∗
        (γ.prod γ)) := fun η a => by
    rw [← e]
    exact integrable_sub_pow_prod_hopfieldSmoothedGibbs _ hβ hN h hgc hc₀ hg a _
  simp only [e]
  exact integral_integral_sub_pow_le_integral_integral_conv
    (fun ω => (hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
      (hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))))
    (γ.prod γ) hgi hmean (fun ω => hg1 _)
    (hfin fun b => ∫ z, g z ∂((hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
      (hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ))) ∗
        (γ.prod γ))) k
    (fun ω => hgk _ _)
    (hfin fun b => ∫ z, (g z - ∫ ω', ∫ y, g y ∂((hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
      (hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ))) ∗
        (γ.prod γ)) ∂P) ^ (2 * k) ∂((hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
      (hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun l => ((b (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ))) ∗
        (γ.prod γ)))

/-- **Talagrand, Proposition 4.5.11 (4.157)–(4.159).** There is `L ≥ 1` such that for `β > 1`,
`h > 0` and the positive root `m = tanh (β m + h)` there is `K` with the following property. Let
the pivot column `k₀` be `1` and the other pattern entries independent uniform signs (measurable),
`N ≥ 1` and `M ≤ m⁴ N / (L β)`, and let `G'` be the law of the magnetization `m(σ)` under the Gibbs
measure. For `1 ≤ k ≤ N`,
`E ⟨(U_{1,1} - E ⟨U_{1,1}⟩')^(2k)⟩' ≤ √(K k / N)^k` (4.157),
`E ⟨(z_j - E ⟨z_j⟩')^(2k)⟩' ≤ √(K k / N)^k` for every `j` (4.158), and
`E ⟨(U_{1,2} - E ⟨U_{1,2}⟩')^(2k)⟩' ≤ √(K k / N)^k` (4.159), where the last
average is over two replicas, `G' ⊗ G'`. -/
theorem exists_const_integral_magnetizationGibbs_overlap_sub_pow_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} {_ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ p, Measurable (ζ p)) → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      let G : Ω → Measure (EuclideanSpace ℝ κ) := fun ω => hopfieldMagnetizationGibbs β (fun _ => h)
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))
      ∫ ω, ∫ z, (∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2 -
          ∫ ω', ∫ y, ∑ j ∈ Finset.univ.filter (· ≠ k₀), y j ^ 2 ∂G ω' ∂P) ^ (2 * k) ∂G ω ∂P ≤
        √(K * k / Fintype.card ι) ^ k ∧
      (∀ j : κ, ∫ ω, ∫ z, (z j - ∫ ω', ∫ y, y j ∂G ω' ∂P) ^ (2 * k) ∂G ω ∂P ≤
        √(K * k / Fintype.card ι) ^ k) ∧
      ∫ ω, ∫ p, (∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j -
          ∫ ω', ∫ q, ∑ j ∈ Finset.univ.filter (· ≠ k₀), q.1 j * q.2 j ∂(G ω').prod (G ω') ∂P) ^
          (2 * k) ∂(G ω).prod (G ω) ∂P ≤
        √(K * k / Fintype.card ι) ^ k := by
  obtain ⟨L₁, hL₁, h1⟩ := exists_const_integral_smoothedGibbs_overlap_sub_pow_le.{u, v, w}
  obtain ⟨L₂, hL₂, h2⟩ := exists_const_integral_smoothedGibbs_prod_overlap_sub_pow_le.{u, v, w}
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₁, hK₁, h1'⟩ := h1 hβ hh hm hroot
  obtain ⟨K₂, hK₂, h2'⟩ := h2 hβ hh hm hroot
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hmeas hpiv hind hlaw hN hload k hk hkN G
  have : Nonempty κ := ⟨k₀⟩
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hLβ : ∀ L', 1 ≤ L' → L' ≤ max L₁ L₂ →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L' * β) * Fintype.card ι := fun L' h1L h2L => by
    refine hload.trans ?_
    gcongr
  have hK : ∀ K', K' ≤ max K₁ K₂ → 0 < K' →
      √(K' * k / Fintype.card ι) ^ k ≤ √(max K₁ K₂ * k / Fintype.card ι) ^ k := fun K' hle hK' => by
    gcongr
  have hS := h1' k₀ hmeas hpiv hind hlaw hN (hLβ L₁ hL₁ (le_max_left _ _)) k hk hkN
  have hT := h2' k₀ hmeas hpiv hind hlaw hN (hLβ L₂ hL₂ (le_max_right _ _)) k hk hkN
  dsimp only at hS hT
  obtain ⟨hU, hZ⟩ := hS
  set c : ℝ := (Real.sqrt (β * Fintype.card ι))⁻¹
  refine ⟨?_, fun j => ?_, ?_⟩
  · -- (4.157)
    refine (integral_integral_magnetizationGibbs_sub_pow_le k₀ hN hpiv hlaw hβ0 (fun _ => h)
      (g := fun z => ∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2) (by fun_prop) zero_le_one
      (fun z => ?_)
      (fun x => (integrable_and_integral_offPivotSq_add_map_smul_stdGaussian c k₀ x).1)
      (fun x => (integrable_and_integral_offPivotSq_add_map_smul_stdGaussian c k₀ x).2) k).trans
      (hU.trans (hK K₁ (le_max_left _ _) hK₁))
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)]
    exact (sum_filter_ne_sq_le_norm_sq k₀ z).trans (by nlinarith [norm_nonneg z])
  · -- (4.158)
    refine (integral_integral_magnetizationGibbs_sub_pow_le k₀ hN hpiv hlaw hβ0 (fun _ => h)
      (g := fun z => z j) (by fun_prop) zero_le_one (fun z => ?_)
      (fun x => (integrable_and_integral_coord_add_map_smul_stdGaussian c j x).1)
      (fun x => (integrable_and_integral_coord_add_map_smul_stdGaussian c j x).2) k).trans
      ((hZ j).trans (hK K₁ (le_max_left _ _) hK₁))
    refine (PiLp.norm_apply_le z j).trans ?_
    nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]
  · -- (4.159)
    refine (integral_integral_magnetizationGibbs_prod_sub_pow_le k₀ hN hpiv hlaw hβ0 (fun _ => h)
      (g := fun p => ∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j) (by fun_prop) zero_le_one
      (fun p => ?_)
      (fun x => (integrable_and_integral_overlap_add_prod_map_smul_stdGaussian c k₀ x).1)
      (fun x => (integrable_and_integral_overlap_add_prod_map_smul_stdGaussian c k₀ x).2) k).trans
      (hT.trans (hK K₂ (le_max_right _ _) hK₂))
    refine (abs_sum_filter_ne_mul_le k₀ p.1 p.2).trans ?_
    have a1 := norm_fst_le p
    have a2 := norm_snd_le p
    nlinarith [norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p]

/-- **`G'` of isometric rows.** For a linear isometry equivalence `L`,
`G'(L η) = L_* G'(η)`: the magnetization of the rows `L (η i)` is `L` of the magnetization, and the
Gibbs weight only sees its norm. -/
theorem hopfieldMagnetizationGibbs_map_linearIsometryEquiv {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : E ≃ₗᵢ[ℝ] E) (β : ℝ) (h : ι → ℝ) (η : ι → E) :
    hopfieldMagnetizationGibbs β h (fun i => L (η i)) =
      (hopfieldMagnetizationGibbs β h η).map L := by
  have hm : ∀ σ : ι → ℤˣ, (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • L (η i) =
      L ((Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • η i) := fun σ => by
    simp [map_sum, map_smul]
  simp only [hopfieldMagnetizationGibbs_def, hm, LinearIsometryEquiv.norm_map]
  rw [Measure.map_map L.continuous.measurable (measurable_of_finite _)]
  rfl

/-- **Sign symmetry: `E ⟨z_j⟩' = 0` off the pivot.** For the pivot pattern array (measurable
entries), any `β` and field `h`, and a column `j ≠ k₀`, flipping the signs of column `j` preserves
the law of the array and reflects `G'` in the coordinate `z_j`, so `E ⟨z_j⟩' = 0`. -/
theorem integral_integral_coord_magnetizationGibbs_eq_zero {Ω ι κ : Type*} [Fintype ι]
    [Fintype κ] {_ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hmeas : ∀ p, Measurable (ζ p))
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P)
    (β : ℝ) (h : ι → ℝ) {j : κ} (hj : j ≠ k₀) :
    ∫ ω, ∫ z, z j ∂hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∂P = 0 := by
  classical
  let s : κ → ℤˣ := fun l => if l = j then -1 else 1
  have hs : s k₀ = 1 := by simp [s, Ne.symm hj]
  let R : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ := LinearIsometryEquiv.piLpCongrRight 2
    fun l => if l = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have hRj : ∀ z : EuclideanSpace ℝ κ, R z j = -z j := fun z => by
    simp [R, LinearIsometryEquiv.piLpCongrRight_apply]
  have hrows : ∀ a : ι × κ → ℤˣ, (fun i => (WithLp.toLp 2 fun l =>
      ((arrayColumnEquiv (Equiv.refl κ) s a (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ)) =
      fun i => R (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ) := fun a => by
    funext i
    apply WithLp.ofLp_injective
    funext l
    by_cases hl : l = j
    · subst hl
      simp [R, s, arrayColumnEquiv_apply, LinearIsometryEquiv.piLpCongrRight_apply]
    · simp [R, s, hl, arrayColumnEquiv_apply, LinearIsometryEquiv.piLpCongrRight_apply]
  let Φ : (ι × κ → ℤˣ) → ℝ := fun a => ∫ z, z j ∂hopfieldMagnetizationGibbs β h
    (fun i => (WithLp.toLp 2 fun l => ((a (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ))
  have hflip : ∀ a, Φ (arrayColumnEquiv (Equiv.refl κ) s a) = -Φ a := fun a => by
    simp only [Φ]
    rw [hrows, hopfieldMagnetizationGibbs_map_linearIsometryEquiv,
      integral_map R.continuous.measurable.aemeasurable (by fun_prop)]
    simp only [hRj, integral_neg]
  have key := integral_comp_arrayColumnEquiv_eq_of_pivot k₀ hmeas hpiv hind hlaw (Equiv.refl κ) s
    rfl hs Φ
  simp only [hflip, integral_neg] at key
  change ∫ ω, Φ (fun p => ζ p ω) ∂P = 0
  linarith

/-- **Talagrand, Proposition 4.5.12 (4.162).** With `L` and `K` from Proposition 4.5.11: for
`β > 1`, `h > 0`, the positive root `m = tanh (β m + h)`, the pivot pattern array (measurable
entries), `N ≥ 1`, `M ≤ m⁴ N / (L β)`, `1 ≤ k ≤ N` and every column `j ≠ k₀`,
`E ⟨z_j^(2k)⟩' ≤ √(K k / N)^k`. -/
theorem exists_const_integral_magnetizationGibbs_coord_pow_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} {_ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ p, Measurable (ζ p)) → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι → ∀ j : κ, j ≠ k₀ →
      ∫ ω, ∫ z, z j ^ (2 * k) ∂hopfieldMagnetizationGibbs β (fun _ => h)
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∂P ≤
        √(K * k / Fintype.card ι) ^ k := by
  obtain ⟨L, hL, hprop⟩ := exists_const_integral_magnetizationGibbs_overlap_sub_pow_le.{u, v, w}
  refine ⟨L, hL, fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K, hK, hK'⟩ := hprop hβ hh hm hroot
  refine ⟨K, hK, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hmeas hpiv hind hlaw hN hload k hk hkN j hj
  have h1 := hK' k₀ hmeas hpiv hind hlaw hN hload k hk hkN
  dsimp only at h1
  have h2 := h1.2.1 j
  rw [integral_integral_coord_magnetizationGibbs_eq_zero k₀ hmeas hpiv hind hlaw β _ hj] at h2
  simpa only [sub_zero] using h2

end SpinGlasses
