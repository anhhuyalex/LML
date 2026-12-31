/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.SignTiltIntegrationByParts
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SiteSymmetry
import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SpinOverlap
public import TauCeti.MeasureTheory.Integral.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PivotSignArray
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPartition
import LeanMachineLearning.ForMathlib.Data.Int.Order.Units

/-!
# Integration by parts in one entry of the pattern matrix of the Hopfield model

Fix a site `i₀` and a pattern `k`. As a function of the entry `u = η_{i₀,k}`, the energy of the
Hopfield model is affine, with slope `β σ_{i₀} n_k(σ)`, where
`n_k(σ) = m_k(σ) - η_{i₀,k} σ_{i₀} / N` is the magnetization along the pattern `k` without the site
`i₀`. If the pattern `k` is multiplied by `s`, then the slope is `β s² σ_{i₀} n_k(σ)`. If the entry
`u` is a uniform sign, independent of the other entries, integration by parts in `u` holds with an
error of the order of `𝔼 ⟨n_k⁴⟩`. This is stated for every random measure whose energy is affine in
the entry with such a slope.

## Main results

* `SpinGlasses.integral_integral_update_comp_pivot_array`: resampling one free entry of the pattern
  matrix does not change the expectation.
* `SpinGlasses.exists_hopfieldRowGibbs_update_eq_tilted`: the energy of the Hopfield model is affine
  in the entry.
* `SpinGlasses.abs_integral_entry_mul_integral_pi_sub_le`: integration by parts for any number of
  replicas.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Section 4.6.
-/

public section

open MeasureTheory ProbabilityTheory Function
open Submodule (orthogonalScaling)

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι]

omit [Fintype ι] in
/-- **Resampling one free entry.** Let the column `k₀` of the array `ζ` be identically one and let
the other entries be independent uniform signs. If `k ≠ k₀`, then replacing the entry `(i, k)` by a
fresh uniform sign does not change the expectation of a function of the array. -/
theorem integral_integral_update_comp_pivot_array {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Finite ι] [Finite κ] [DecidableEq ι] [DecidableEq κ] {k₀ : κ}
    {ζ : ι × κ → Ω → ℤˣ}
    (hζ : IsPivotSignArray k₀ ζ P)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : (ι × κ → ℤˣ) → F) (i : ι) {k : κ}
    (hk : k ≠ k₀) :
    ∫ ω, ∫ u, G (update (fun p => ζ p ω) (i, k) u) ∂uniformOn (Set.univ : Set ℤˣ) ∂P =
      ∫ ω, G (fun p => ζ p ω) ∂P := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  let Φ : ({p : ι × κ // p.2 ≠ k₀} → ℤˣ) → ι × κ → ℤˣ :=
    fun y p => if hp : p.2 = k₀ then 1 else y ⟨p, hp⟩
  have hΦ : ∀ ω, (fun p => ζ p ω) = Φ fun q => ζ q.val ω := fun ω => by
    funext ⟨j, l⟩
    by_cases hl : l = k₀
    · subst hl; simp [Φ, hζ.apply_pivot]
    · simp [Φ, hl]
  have hup : ∀ y (u : ℤˣ), update (Φ y) (i, k) u = Φ (update y ⟨(i, k), hk⟩ u) := fun y u => by
    funext p
    by_cases hp : p = (i, k)
    · subst hp; simp [Φ, hk]
    · by_cases hl : p.2 = k₀
      · simp [Φ, hl, hp]
      · simp [Φ, hl, hp, update_of_ne]
  have hL := hζ.iIndepFun.hasLaw_pi hζ.hasLaw
  calc _ = ∫ ω, (fun y => ∫ u, G (Φ (update y ⟨(i, k), hk⟩ u)) ∂uniformOn (Set.univ : Set ℤˣ))
          (fun q => ζ q.val ω) ∂P := by simp only [hΦ, hup]
    _ = ∫ y, ∫ u, G (Φ (update y ⟨(i, k), hk⟩ u)) ∂uniformOn (Set.univ : Set ℤˣ)
          ∂Measure.pi fun _ : {p : ι × κ // p.2 ≠ k₀} => uniformOn (Set.univ : Set ℤˣ) :=
        hL.integral_comp (f := fun y => ∫ u, G (Φ (update y ⟨(i, k), hk⟩ u))
          ∂uniformOn (Set.univ : Set ℤˣ)) .of_discrete
    _ = ∫ y, G (Φ y)
          ∂Measure.pi fun _ : {p : ι × κ // p.2 ≠ k₀} => uniformOn (Set.univ : Set ℤˣ) :=
        TauCeti.integral_integral_update_pi (h := fun y => G (Φ y))
          (fun _ => uniformOn (Set.univ : Set ℤˣ)) _ .of_finite
    _ = ∫ ω, (fun y => G (Φ y)) (fun q => ζ q.val ω) ∂P :=
        (hL.integral_comp (f := fun y => G (Φ y)) .of_discrete).symm
    _ = _ := by simp only [hΦ]

/-- The magnetization `n_k(σ)` along the pattern `k` without the site `i₀`. -/
scoped notation "cavityMag[" ι "; " a ", " i₀ ", " k "; " σ "]" =>
  hopfieldMagnetization (fun i j => a (i, j)) σ k -
    ((a (i₀, k) : ℤ) : ℝ) * ((σ i₀ : ℤ) : ℝ) / Fintype.card ι

/-- Without the site `i₀`, the magnetization is `N⁻¹ ∑_{i ≠ i₀} η_{i,k} σ_i`. -/
theorem hopfieldMagnetization_sub_entry_eq [DecidableEq ι] (a : ι × κ → ℤˣ) (i₀ : ι) (k : κ)
    (σ : ι → ℤˣ) :
    cavityMag[ι; a, i₀, k; σ] = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i ∈ Finset.univ.filter (· ≠ i₀), ((a (i, k) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) := by
  rw [hopfieldMagnetization_eq_add_site _ σ k i₀, add_sub_cancel_right]

/-- The magnetization without the site `i₀` does not depend on the entry `(i₀, k)`. -/
theorem hopfieldMagnetization_sub_entry_update [DecidableEq ι] [DecidableEq κ] (a : ι × κ → ℤˣ)
    (i₀ : ι) (k : κ) (u : ℤˣ) (σ : ι → ℤˣ) :
    cavityMag[ι; update a (i₀, k) u, i₀, k; σ] = cavityMag[ι; a, i₀, k; σ] := by
  rw [hopfieldMagnetization_sub_entry_eq, hopfieldMagnetization_sub_entry_eq]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [update_of_ne fun h => (Finset.mem_filter.1 hi).2 (Prod.ext_iff.1 h).1]

/-- The magnetization without the site `i₀` is at most one in absolute value. -/
theorem abs_hopfieldMagnetization_sub_entry_le_one (a : ι × κ → ℤˣ) (i₀ : ι) (k : κ)
    (σ : ι → ℤˣ) : |cavityMag[ι; a, i₀, k; σ]| ≤ 1 := by
  classical
  rw [hopfieldMagnetization_sub_entry_eq, abs_mul, abs_of_nonneg (by positivity)]
  have h : |∑ i ∈ Finset.univ.filter (· ≠ i₀), ((a (i, k) : ℤ) : ℝ) * ((σ i : ℤ) : ℝ)| ≤
      Fintype.card ι := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul, abs_unit_intCast, mul_one, Finset.sum_const, nsmul_eq_mul]
    exact_mod_cast Finset.card_le_univ _
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans inv_mul_le_one

/-- **The square of a magnetization is affine in an entry of the pattern.** After the entry
`(i₀, k)` is changed to the sign `u`, the square of `m_k` is `n_k² + N⁻² + 2 u σ_{i₀} n_k / N`. -/
theorem hopfieldMagnetization_update_sq [DecidableEq ι] [DecidableEq κ] (a : ι × κ → ℤˣ) (i₀ : ι)
    (k : κ) (u : ℤˣ) (σ : ι → ℤˣ) :
    hopfieldMagnetization (fun i j => update a (i₀, k) u (i, j)) σ k ^ 2 =
      cavityMag[ι; a, i₀, k; σ] ^ 2 + (Fintype.card ι : ℝ)⁻¹ ^ 2 +
        ((u : ℤ) : ℝ) * (2 * (Fintype.card ι : ℝ)⁻¹ * ((σ i₀ : ℤ) : ℝ) *
          cavityMag[ι; a, i₀, k; σ]) := by
  have hn := hopfieldMagnetization_sub_entry_update a i₀ k u σ
  rw [update_self] at hn
  have h1 : hopfieldMagnetization (fun i j => update a (i₀, k) u (i, j)) σ k =
      cavityMag[ι; a, i₀, k; σ] + ((u : ℤ) : ℝ) * ((σ i₀ : ℤ) : ℝ) * (Fintype.card ι : ℝ)⁻¹ := by
    rw [← hn]; ring
  rw [h1]
  linear_combination (Fintype.card ι : ℝ)⁻¹ ^ 2 * (((σ i₀ : ℤ) : ℝ) ^ 2 *
    Int.cast_units_sq (R := ℝ) u + Int.cast_units_sq (R := ℝ) (σ i₀))

/-- Changing an entry of the pattern `k` does not change the magnetization along the pattern
`j ≠ k`. -/
theorem hopfieldMagnetization_update_of_ne [DecidableEq ι] [DecidableEq κ] (a : ι × κ → ℤˣ)
    (i₀ : ι) {j k : κ} (hj : j ≠ k) (u : ℤˣ) (σ : ι → ℤˣ) :
    hopfieldMagnetization (fun i l => update a (i₀, k) u (i, l)) σ j =
      hopfieldMagnetization (fun i l => a (i, l)) σ j := by
  simp only [hopfieldMagnetization_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [update_of_ne fun h => hj (Prod.ext_iff.1 h).2]

variable [Fintype κ]

/-- **The Gibbs measure as a function of one entry of the pattern matrix.** Let the coordinates of
the rows other than `k₀` be multiplied by `s`, and let `k ≠ k₀`. As a function of the entry
`u = a (i₀, k)`, the energy is affine with the slope `β s² σ_{i₀} n_k(σ)`. -/
theorem exists_hopfieldRowGibbs_update_eq_tilted [DecidableEq ι] [DecidableEq κ] (β : ℝ)
    (h : ι → ℝ) (s : ℝ) {k₀ k : κ} (hk : k ≠ k₀) (i₀ : ι) (a : ι × κ → ℤˣ) :
    ∃ V : (ι → ℤˣ) → ℝ, ∀ u : ℤˣ,
      hopfieldRowGibbs[ι, β, h, fun i => orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s
        (WithLp.toLp 2 fun l => ((update a (i₀, k) u (i, l) : ℤ) : ℝ) : EuclideanSpace ℝ κ)] =
      Measure.count.tilted fun σ => V σ + ((u : ℤ) : ℝ) *
        (β * s ^ 2 * ((σ i₀ : ℤ) : ℝ) * cavityMag[ι; a, i₀, k; σ]) := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨i₀⟩).ne'
  refine ⟨fun σ => β * Fintype.card ι / 2 * (s ^ 2 * (cavityMag[ι; a, i₀, k; σ] ^ 2 +
      (Fintype.card ι : ℝ)⁻¹ ^ 2 + ∑ j ∈ Finset.univ.erase k,
        hopfieldMagnetization (fun i j => a (i, j)) σ j ^ 2) +
      (1 - s ^ 2) * hopfieldMagnetization (fun i j => a (i, j)) σ k₀ ^ 2) +
    ∑ i, h i * ((σ i : ℤ) : ℝ), fun u => congrArg _ (funext fun σ => ?_)⟩
  have hsum : ‖hopfieldMagnetization (fun i l => update a (i₀, k) u (i, l)) σ‖ ^ 2 =
      hopfieldMagnetization (fun i l => update a (i₀, k) u (i, l)) σ k ^ 2 +
        ∑ j ∈ Finset.univ.erase k, hopfieldMagnetization (fun i l => a (i, l)) σ j ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
    rw [hopfieldMagnetization_update_of_ne a i₀ (Finset.ne_of_mem_erase hj)]
  rw [hopfieldMagnetization_update_sq] at hsum
  rw [← map_hopfieldMagnetization (orthogonalScaling (ℝ ∙ EuclideanSpace.single k₀ (1 : ℝ)) s)
      (fun i l => update a (i₀, k) u (i, l)) σ,
    Submodule.norm_sq_orthogonalScaling_single, hopfieldMagnetization_update_of_ne a i₀ hk.symm,
    hsum]
  field_simp
  ring

section IntegrationByParts

variable [DecidableEq ι] [DecidableEq κ] {R : Type*} [Fintype R] {Q : Measure (ι × κ → ℤˣ)}
  [IsFiniteMeasure Q] {G : (ι × κ → ℤˣ) → Measure (ι → ℤˣ)}

omit [Fintype κ] in
/-- **Integration by parts in one entry of the pattern matrix.** Let `Q` be a law of the pattern
matrix `a` which is invariant under resampling the entry `(i₀, k)` as a uniform sign `u`. Let `G a`
be a random measure on the configurations, such that the energy of `G a` is affine in this entry
with the slope `β σ_{i₀} n_k(σ)`. Let `Ψ_a(σ¹, …, σⁿ)` be a function of `n = |R|` replicas which
does not depend on this entry of `a` and satisfies `|Ψ_a| ≤ ∑_r |n_k(σ^r)|`. Then
`𝔼 η_{i₀,k} ⟨Ψ⟩` differs from `𝔼 ⟨Ψ (∑_r β σ^r_{i₀} n_k(σ^r) - n ⟨β σ_{i₀} n_k⟩)⟩` by at most
`7 (n + 1)⁷ |β|³ exp (4 |β|) 𝔼 ⟨n_k⁴⟩`. The Hopfield Hamiltonian does not occur. The hypothesis
`hG` holds for it by `exists_hopfieldRowGibbs_update_eq_tilted`. -/
theorem abs_integral_entry_mul_integral_pi_sub_le [Finite κ] (i₀ : ι) (k : κ)
    (hQ : ∀ G : (ι × κ → ℤˣ) → ℝ,
      ∫ a, ∫ u, G (update a (i₀, k) u) ∂uniformOn (Set.univ : Set ℤˣ) ∂Q = ∫ a, G a ∂Q)
    {β : ℝ} (hG : ∀ a, ∃ V : (ι → ℤˣ) → ℝ, ∀ u : ℤˣ, G (update a (i₀, k) u) =
      Measure.count.tilted fun σ => V σ + ((u : ℤ) : ℝ) *
        (β * ((σ i₀ : ℤ) : ℝ) * cavityMag[ι; a, i₀, k; σ])) {Ψ : (ι × κ → ℤˣ) → (R → ι → ℤˣ) → ℝ}
    (hΨu : ∀ a u τ, Ψ (update a (i₀, k) u) τ = Ψ a τ)
    (hΨ : ∀ a τ, |Ψ a τ| ≤ ∑ r, |cavityMag[ι; a, i₀, k; τ r]|) :
    |∫ a, ((a (i₀, k) : ℤ) : ℝ) *
          ∫ τ, Ψ a τ ∂(Measure.pi fun _ : R => G a) ∂Q -
        ∫ a, ∫ τ, Ψ a τ * (∑ r, β * ((τ r i₀ : ℤ) : ℝ) * cavityMag[ι; a, i₀, k; τ r] -
            Fintype.card R * ∫ σ, β * ((σ i₀ : ℤ) : ℝ) * cavityMag[ι; a, i₀, k; σ]
              ∂G a)
          ∂(Measure.pi fun _ : R => G a) ∂Q| ≤
      7 * (Fintype.card R + 1) ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) *
        ∫ a, ∫ σ, cavityMag[ι; a, i₀, k; σ] ^ 4 ∂G a ∂Q := by
  have red : ∀ (A B C : (ι × κ → ℤˣ) → ℝ) (c : ℝ),
      (∀ a, |∫ u, A (update a (i₀, k) u) ∂uniformOn (Set.univ : Set ℤˣ) -
        ∫ u, B (update a (i₀, k) u) ∂uniformOn (Set.univ : Set ℤˣ)| ≤
        c * ∫ u, C (update a (i₀, k) u) ∂uniformOn (Set.univ : Set ℤˣ)) →
      |∫ a, A a ∂Q - ∫ a, B a ∂Q| ≤ c * ∫ a, C a ∂Q := fun A B C c hc => by
    have h := abs_integral_le_integral_abs.trans
      (integral_mono (μ := Q) .of_finite .of_finite hc)
    rw [integral_sub .of_finite .of_finite, integral_const_mul] at h
    simpa only [hQ A, hQ B, hQ C] using h
  refine red _ _ _ _ fun a => ?_
  obtain ⟨V, hV⟩ := hG a
  simp only [hV, hopfieldMagnetization_sub_entry_update, hΨu]
  simp only [update_self]
  have key := abs_integral_units_mul_integral_pi_count_tilted_sub_le (R := R)
    V (U := fun σ => β * ((σ i₀ : ℤ) : ℝ) * cavityMag[ι; a, i₀, k; σ])
    (g := fun σ => |cavityMag[ι; a, i₀, k; σ]|) (Ψ := Ψ a) (b := |β|) (B := |β|)
    (fun _ => abs_nonneg _) (abs_nonneg _) (fun σ => ?_) (fun σ => ?_) (hΨ a)
  · simpa only [Even.pow_abs (by decide : Even 4), Real.norm_eq_abs] using key
  · rw [abs_mul, abs_mul, abs_unit_intCast, mul_one]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_hopfieldMagnetization_sub_entry_le_one a i₀ k σ)
  · rw [abs_mul, abs_mul, abs_unit_intCast, mul_one]

end IntegrationByParts

end SpinGlasses
