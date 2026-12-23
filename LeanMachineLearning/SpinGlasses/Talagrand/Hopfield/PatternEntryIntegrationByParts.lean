/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SignTiltIntegrationByParts
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.AveragedOverlaps
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.SiteSymmetry
public import TauCeti.MeasureTheory.Integral.Pi

/-!
# Integration by parts in one entry of the pattern matrix of the Hopfield model

Fix a site `i₀` and a pattern `k`. As a function of the entry `u = η_{i₀,k}`, the energy of the
Hopfield model is affine, with slope `β σ_{i₀} n_k(σ)`, where
`n_k(σ) = m_k(σ) - η_{i₀,k} σ_{i₀} / N` is the magnetization along the pattern `k` without the site
`i₀`. If the entry `u` is a uniform sign, independent of the other entries, integration by parts in
`u` holds with an error of the order of `𝔼 ⟨n_k⁴⟩`.

## Main results

* `SpinGlasses.integral_integral_update_comp_pivot_array`: resampling one free entry of the pattern
  matrix does not change the expectation.
* `SpinGlasses.neg_hopfieldHamiltonian_eq_add_mul_of_entry`: the energy is affine in the entry.
* `SpinGlasses.abs_integral_entry_mul_integral_hopfieldGibbs_sub_le`: integration by parts for any
  number of replicas.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume I, Section 4.6.
-/

public section

open MeasureTheory ProbabilityTheory Function

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι]

omit [Fintype ι] in
/-- **Resampling one free entry.** Let the column `k₀` of the array `ζ` be identically one and let
the other entries be independent uniform signs. If `k ≠ k₀`, then replacing the entry `(i, k)` by a
fresh uniform sign does not change the expectation of a function of the array. -/
theorem integral_integral_update_comp_pivot_array {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Finite ι] [Finite κ] [DecidableEq ι] [DecidableEq κ] {k₀ : κ}
    {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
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
    · subst hl; simp [Φ, hpiv]
    · simp [Φ, hl]
  have hup : ∀ y (u : ℤˣ), update (Φ y) (i, k) u = Φ (update y ⟨(i, k), hk⟩ u) := fun y u => by
    funext p
    by_cases hp : p = (i, k)
    · subst hp; simp [Φ, hk]
    · by_cases hl : p.2 = k₀
      · simp [Φ, hl, hp]
      · simp [Φ, hl, hp, update_of_ne]
  have hL := hind.hasLaw_pi hlaw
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

variable [Fintype κ]

/-- **The Hopfield energy is affine in an entry of the pattern matrix.** Changing the entry
`(i₀, k)` of `a` to the sign `u` adds `(u - a (i₀, k)) β σ_{i₀} n_k(σ)` to the energy. -/
theorem neg_hopfieldHamiltonian_eq_add_mul_of_entry [DecidableEq ι] [DecidableEq κ] (β : ℝ)
    (h : ι → ℝ) (a : ι × κ → ℤˣ) (i₀ : ι) (k : κ) (u : ℤˣ) (σ : ι → ℤˣ) :
    -hopfieldHamiltonian β h (fun i j => update a (i₀, k) u (i, j)) σ =
      -hopfieldHamiltonian β h (fun i j => a (i, j)) σ -
          ((a (i₀, k) : ℤ) : ℝ) * (β * ((σ i₀ : ℤ) : ℝ) * cavityMag[ι; a, i₀, k; σ]) +
        ((u : ℤ) : ℝ) * (β * ((σ i₀ : ℤ) : ℝ) * cavityMag[ι; a, i₀, k; σ]) := by
  have hN : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  have hN' : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hother : ∀ j ≠ k, hopfieldMagnetization (fun i j => update a (i₀, k) u (i, j)) σ j =
      hopfieldMagnetization (fun i j => a (i, j)) σ j := fun j hj => by
    simp only [hopfieldMagnetization_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [update_of_ne fun h => hj (Prod.ext_iff.1 h).2]
  have hsum := fun b : ι × κ → ℤˣ => Finset.add_sum_erase Finset.univ
    (fun j => hopfieldMagnetization (fun i j => b (i, j)) σ j ^ 2) (Finset.mem_univ k)
  have heq : ∑ j ∈ Finset.univ.erase k,
      hopfieldMagnetization (fun i j => update a (i₀, k) u (i, j)) σ j ^ 2 =
      ∑ j ∈ Finset.univ.erase k, hopfieldMagnetization (fun i j => a (i, j)) σ j ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [hother j (Finset.ne_of_mem_erase hj)]
  have hn := hopfieldMagnetization_sub_entry_update a i₀ k u σ
  rw [update_self] at hn
  have h1 : hopfieldMagnetization (fun i j => update a (i₀, k) u (i, j)) σ k =
      cavityMag[ι; a, i₀, k; σ] + ((u : ℤ) : ℝ) * ((σ i₀ : ℤ) : ℝ) / Fintype.card ι := by
    rw [← hn]; ring
  have h2 : hopfieldMagnetization (fun i j => a (i, j)) σ k =
      cavityMag[ι; a, i₀, k; σ] + ((a (i₀, k) : ℤ) : ℝ) * ((σ i₀ : ℤ) : ℝ) / Fintype.card ι :=
          by ring
  rw [neg_hopfieldHamiltonian_eq_magnetization _ _ _ _ hN,
    neg_hopfieldHamiltonian_eq_magnetization _ _ _ _ hN, ← hopfieldMagnetization_def,
    ← hopfieldMagnetization_def, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    ← hsum, ← hsum, heq, h1, h2]
  set n := cavityMag[ι; a, i₀, k; σ]
  have e1 := Int.units_cast_sq (R := ℝ) u
  have e2 := Int.units_cast_sq (R := ℝ) (a (i₀, k))
  field_simp
  linear_combination β * ((σ i₀ : ℤ) : ℝ) ^ 2 * (e1 - e2)

section IntegrationByParts

variable [DecidableEq ι] [DecidableEq κ] {R : Type*} [Fintype R] {Q : Measure (ι × κ → ℤˣ)}
  [IsProbabilityMeasure Q]

/-- **Integration by parts in one entry of the pattern matrix.** Let `Q` be a law of the pattern
matrix which is invariant under resampling the entry `(i₀, k)` as a uniform sign. Let
`Ψ_a(σ¹, …, σⁿ)` be a function of `n = |R|` replicas which does not depend on this entry of `a` and
satisfies `|Ψ_a| ≤ ∑_r |n_k(σ^r)|`. Then `𝔼 η_{i₀,k} ⟨Ψ⟩` differs from
`𝔼 ⟨Ψ (∑_r β σ^r_{i₀} n_k(σ^r) - n ⟨β σ_{i₀} n_k⟩)⟩` by at most
`7 (n + 1)⁷ |β|³ exp (4 |β|) 𝔼 ⟨n_k⁴⟩`. -/
theorem abs_integral_entry_mul_integral_hopfieldGibbs_sub_le (i₀ : ι) (k : κ)
    (hQ : ∀ G : (ι × κ → ℤˣ) → ℝ,
      ∫ a, ∫ u, G (update a (i₀, k) u) ∂uniformOn (Set.univ : Set ℤˣ) ∂Q = ∫ a, G a ∂Q)
    (β : ℝ) (h : ι → ℝ) {Ψ : (ι × κ → ℤˣ) → (R → ι → ℤˣ) → ℝ}
    (hΨu : ∀ a u τ, Ψ (update a (i₀, k) u) τ = Ψ a τ)
    (hΨ : ∀ a τ, |Ψ a τ| ≤ ∑ r, |cavityMag[ι; a, i₀, k; τ r]|) :
    |∫ a, ((a (i₀, k) : ℤ) : ℝ) *
          ∫ τ, Ψ a τ ∂(Measure.pi fun _ : R => hopfieldGibbs[β, h, fun i j => a (i, j)]) ∂Q -
        ∫ a, ∫ τ, Ψ a τ * (∑ r, β * ((τ r i₀ : ℤ) : ℝ) * cavityMag[ι; a, i₀, k; τ r] -
            Fintype.card R * ∫ σ, β * ((σ i₀ : ℤ) : ℝ) * cavityMag[ι; a, i₀, k; σ]
              ∂hopfieldGibbs[β, h, fun i j => a (i, j)])
          ∂(Measure.pi fun _ : R => hopfieldGibbs[β, h, fun i j => a (i, j)]) ∂Q| ≤
      7 * (Fintype.card R + 1) ^ 7 * |β| ^ 3 * Real.exp (4 * |β|) *
        ∫ a, ∫ σ, cavityMag[ι; a, i₀, k; σ] ^ 4 ∂hopfieldGibbs[β, h, fun i j => a (i, j)] ∂Q := by
  have red : ∀ (A B C : (ι × κ → ℤˣ) → ℝ) (c : ℝ),
      (∀ a, |∫ u, A (update a (i₀, k) u) ∂uniformOn (Set.univ : Set ℤˣ) -
        ∫ u, B (update a (i₀, k) u) ∂uniformOn (Set.univ : Set ℤˣ)| ≤
        c * ∫ u, C (update a (i₀, k) u) ∂uniformOn (Set.univ : Set ℤˣ)) →
      |∫ a, A a ∂Q - ∫ a, B a ∂Q| ≤ c * ∫ a, C a ∂Q := fun A B C c hc => by
    rw [← hQ A, ← hQ B, ← hQ C, ← integral_sub .of_finite .of_finite, ← integral_const_mul]
    exact abs_integral_le_integral_abs.trans (integral_mono .of_finite .of_finite hc)
  refine red _ _ _ _ fun a => ?_
  have hE : ∀ u : ℤˣ, (fun σ => -hopfieldHamiltonian β h
      (fun i j => update a (i₀, k) u (i, j)) σ) = _ := fun u =>
    funext fun σ => neg_hopfieldHamiltonian_eq_add_mul_of_entry β h a i₀ k u σ
  simp only [hE, hopfieldMagnetization_sub_entry_update, hΨu]
  simp only [update_self]
  have key := abs_integral_units_mul_integral_pi_count_tilted_sub_le (R := R)
    (fun σ => -hopfieldHamiltonian β h (fun i j => a (i, j)) σ -
      ((a (i₀, k) : ℤ) : ℝ) * (β * ((σ i₀ : ℤ) : ℝ) * cavityMag[ι; a, i₀, k; σ]))
    (U := fun σ => β * ((σ i₀ : ℤ) : ℝ) * cavityMag[ι; a, i₀, k; σ])
    (g := fun σ => |cavityMag[ι; a, i₀, k; σ]|) (Ψ := Ψ a) (b := |β|) (B := |β|)
    (fun _ => abs_nonneg _) (abs_nonneg _) (fun σ => ?_) (fun σ => ?_) (hΨ a)
  · simpa only [Even.pow_abs (by decide : Even 4), Real.norm_eq_abs] using key
  · rw [abs_mul, abs_mul, abs_unit_intCast, mul_one]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_hopfieldMagnetization_sub_entry_le_one a i₀ k σ)
  · rw [abs_mul, abs_mul, abs_unit_intCast, mul_one]

end IntegrationByParts

end SpinGlasses
