/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityModel
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldEnergyNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityPath

/-!
# The interpolation of Proposition 5.5.1

Talagrand, *Spin Glasses* Vol. I, Section 5.5, proof of Proposition 5.5.1, (5.71)--(5.76): the
interpolating field energy, the observable of (5.36) and their elementary properties.

* `SpinGlasses.interpFieldEnergy`: the energy `(1 - s)(V_{Jᶜ} + ∑_{j ∈ J} γ(Y_j)) + s V` whose
  exponential is `𝓔(s)` of (5.71) times the deleted weight. It is linear in `s`, so the existing
  cavity API accepts it, and the speed `E_s'` does not depend on `s`;
* `SpinGlasses.pairTripleWeight`: the product `B_v` of (5.36);
* `SpinGlasses.interpFieldEnergy_sub_zero`: the speed `𝓔'(s)` is `s (∑_{j ∈ J} A(Y_j) + C)`,
  the algebra behind (5.75)--(5.76);
* `SpinGlasses.measurable_interpFieldEnergy`: measurability;
* `SpinGlasses.abs_interpFieldEnergy_le`, `SpinGlasses.abs_interpFieldEnergy_sub_le`: the
  envelope and the bound `δ` on the difference of the endpoint energies (the `exp(±Ln)` bound on
  `𝓔(s)` via Lemma 5.3.3);
* `SpinGlasses.cavityFieldEnergy_interpFieldEnergy_zero`: at `s = 0` and the angle `π / 2` the
  energy splits into the deleted smart-path energy and `∑_{j ∈ J} γ(θ_j)` (5.73);
* `SpinGlasses.abs_sq_mul_mul_le`: `α² |B₀| ≤ 1` when `α D ≤ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-! ### (i) The interpolating tilt (5.71) and the observable `B_v` of (5.36) -/

/-- **The interpolating field energy of (5.71).** For `s ∈ [0, 1]`,
`(1 - s) (VK[c, u, Jᶜ] + ∑_{j ∈ J} γ(Y_j)) + s · pairFieldEnergy c u`: at `s = 1` the full
V-statistics energy, at `s = 0` the deleted energy plus the decoupled `γ`-tilt. Evaluated on the
interpolated field vector at angle `π / 2` it is the exponent of `𝓔(s)` of (5.71) times the
deleted weight. -/
noncomputable def interpFieldEnergy {M : ℕ} (c : ℝ) (u : ℝ → ℝ → ℝ) (γ : ℝ → ℝ)
    (J : Finset (Fin M)) (s : ℝ) (Y : Fin M → ℝ) : ℝ :=
  (1 - s) * (c / 2 * ∑ k₁ ∈ Jᶜ, ∑ k₂ ∈ (Jᶜ).erase k₁, u (Y k₁) (Y k₂) + ∑ j ∈ J, γ (Y j)) +
    s * pairFieldEnergy c u Y

/-- **The product `B_v` of (5.36)** at the interpolated fields `S̃_{j,v}^ℓ` of the replica state
`σ`: `w(S̃^{r₁}_{k₀}, S̃^{r₁}_{k₁}) w(S̃^{r₂}_{k₀}, S̃^{r₂}_{k₂})`. -/
noncomputable def pairTripleWeight {N M : ℕ} {R : Type*} (w : ℝ → ℝ → ℝ) (J : Finset (Fin M))
    (t q s : ℝ) (k₀ k₁ k₂ : Fin M) (r₁ r₂ : R) (p : SmartPathDisorder N M × (Fin M → ℝ))
    (σ : R → SmartPathState N M × (Fin M → ℝ)) : ℝ :=
  w (cavityFieldVec J t q s p.1 p.2 (σ r₁) k₀) (cavityFieldVec J t q s p.1 p.2 (σ r₁) k₁) *
    w (cavityFieldVec J t q s p.1 p.2 (σ r₂) k₀) (cavityFieldVec J t q s p.1 p.2 (σ r₂) k₂)

section Interp

variable {M : ℕ} {c : ℝ} {u : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {J : Finset (Fin M)}

/-- At `s = 1` the interpolating energy is the full V-statistics energy: `ψ(1)` of (5.72). -/
theorem interpFieldEnergy_one : interpFieldEnergy c u γ J 1 = pairFieldEnergy c u := by
  funext Y
  simp [interpFieldEnergy]

/-- At `s = 0` the interpolating energy is the deleted energy plus the decoupled tilt `∑ γ(Y_j)`:
the exponent of `exp(∑ γ(θ_j^ℓ))` of `𝓔(0)`. -/
theorem interpFieldEnergy_zero (Y : Fin M → ℝ) :
    interpFieldEnergy c u γ J 0 Y =
      c / 2 * ∑ k₁ ∈ Jᶜ, ∑ k₂ ∈ (Jᶜ).erase k₁, u (Y k₁) (Y k₂) + ∑ j ∈ J, γ (Y j) := by
  simp [interpFieldEnergy]

/-- Unfolding of `interpFieldEnergy` (the definition is applied to a field vector `Y`). -/
theorem interpFieldEnergy_def (s : ℝ) (Y : Fin M → ℝ) :
    interpFieldEnergy c u γ J s Y =
      (1 - s) * (c / 2 * ∑ k₁ ∈ Jᶜ, ∑ k₂ ∈ (Jᶜ).erase k₁, u (Y k₁) (Y k₂) +
        ∑ j ∈ J, γ (Y j)) + s * pairFieldEnergy c u Y := rfl

/-- The full two-body sum splits into the deleted block, the two mixed blocks and the removed
block `J × J`. -/
theorem pairFieldEnergy_eq_deleted_add (hsymm : ∀ x y, u x y = u y x) (Y : Fin M → ℝ) :
    pairFieldEnergy c u Y =
      c / 2 * ∑ k₁ ∈ Jᶜ, ∑ k₂ ∈ (Jᶜ).erase k₁, u (Y k₁) (Y k₂) +
        (c * ∑ j ∈ J, ∑ k ∈ Jᶜ, u (Y k) (Y j) +
          c / 2 * ∑ j₁ ∈ J, ∑ j₂ ∈ J.erase j₁, u (Y j₁) (Y j₂)) := by
  have h := pairFieldSum_union_add c hsymm (disjoint_compl_left (a := J)) Y
  have hJ : Jᶜ ∪ J = Finset.univ := (Finset.union_comm _ _).trans (Finset.union_compl J)
  rw [hJ, Finset.sum_comm (s := Jᶜ) (t := J)] at h
  rw [pairFieldEnergy_def, h]
  ring

/-- **`𝓔'(s)` of (5.75)--(5.76), algebra.** For symmetric `u`, the speed of the interpolating
energy is `∑_{j ∈ J} A(Y_j) + C` with `A(y) = c ∑_{k ∈ Jᶜ} u(Y_k, y) - γ(y)` (5.51) and
`C = (c/2) ∑_{j ≠ j' ∈ J} u(Y_j, Y_{j'})`, the book's `|C| ≤ K/N` term. The two mixed blocks of
the pair sum over `univ = Jᶜ ⊔ J` are equal by symmetry. -/
theorem interpFieldEnergy_sub_zero (hsymm : ∀ x y, u x y = u y x) (s : ℝ) (Y : Fin M → ℝ) :
    interpFieldEnergy c u γ J s Y - interpFieldEnergy c u γ J 0 Y =
      s * (∑ j ∈ J, Aemp[c, u, γ, Jᶜ, Y j, Y] +
        c / 2 * ∑ j₁ ∈ J, ∑ j₂ ∈ J.erase j₁, u (Y j₁) (Y j₂)) := by
  rw [interpFieldEnergy_def, interpFieldEnergy_zero,
    pairFieldEnergy_eq_deleted_add hsymm (J := J) Y]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The interpolating energy is measurable. -/
theorem measurable_interpFieldEnergy (hu : Measurable (uncurry u)) (hγ : Measurable γ) (s : ℝ) :
    Measurable (interpFieldEnergy c u γ J s) := by
  have hcoord (k : Fin M) : Measurable fun Y : Fin M → ℝ => Y k := measurable_pi_apply k
  have hpair (K : Finset (Fin M)) : Measurable fun Y : Fin M → ℝ =>
      c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (Y k₁) (Y k₂) :=
    measurable_pairFieldSum hu c K hcoord
  have hdel := hpair Jᶜ
  have hγs : Measurable fun Y : Fin M → ℝ => ∑ j ∈ J, γ (Y j) :=
    Finset.measurable_sum J fun j _ => hγ.comp (hcoord j)
  have hfull : Measurable (pairFieldEnergy c u : (Fin M → ℝ) → ℝ) := hpair Finset.univ
  exact ((hdel.add hγs).const_mul (1 - s)).add (hfull.const_mul s)

/-- The interpolating energy is bounded, uniformly in `s ∈ [0, 1]` (for the envelope of the
dominated differentiation): `|c| M² D / 2 + |J| B`. -/
theorem abs_interpFieldEnergy_le {D B : ℝ} (hu : ∀ x y, |u x y| ≤ D) (hγ : ∀ y, |γ y| ≤ B)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (Y : Fin M → ℝ) :
    |interpFieldEnergy c u γ J s Y| ≤ |c| / 2 * (M : ℝ) ^ 2 * D + J.card * B := by
  obtain ⟨hs0, hs1⟩ := hs
  have hB : 0 ≤ B := (abs_nonneg _).trans (hγ 0)
  have hG : |∑ j ∈ J, γ (Y j)| ≤ J.card * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ B fun j _ => hγ _).trans_eq ?_
    rw [nsmul_eq_mul]
  have hA : |c / 2 * ∑ k₁ ∈ Jᶜ, ∑ k₂ ∈ (Jᶜ).erase k₁, u (Y k₁) (Y k₂)| ≤
      |c| / 2 * (M : ℝ) ^ 2 * D := by
    refine (abs_pairFieldSum_le hu Jᶜ Y).trans ?_
    have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
    have hcard : ((Jᶜ).card : ℝ) ≤ M := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)
    gcongr
  have hP : |pairFieldEnergy c u Y| ≤ |c| / 2 * (M : ℝ) ^ 2 * D := by
    have := abs_pairFieldSum_le (c := c) hu Finset.univ Y
    simpa [pairFieldEnergy_def] using this
  rw [interpFieldEnergy_def]
  have hG0 : 0 ≤ (J.card : ℝ) * B := by positivity
  calc |(1 - s) * (c / 2 * ∑ k₁ ∈ Jᶜ, ∑ k₂ ∈ (Jᶜ).erase k₁, u (Y k₁) (Y k₂) +
          ∑ j ∈ J, γ (Y j)) + s * pairFieldEnergy c u Y|
      ≤ (1 - s) * (|c| / 2 * (M : ℝ) ^ 2 * D + J.card * B) +
          s * (|c| / 2 * (M : ℝ) ^ 2 * D) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - s)]
          exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hA hG))
            (by linarith)
        · rw [abs_mul, abs_of_nonneg hs0]
          exact mul_le_mul_of_nonneg_left hP hs0
    _ ≤ |c| / 2 * (M : ℝ) ^ 2 * D + J.card * B := by nlinarith

/-- **The endpoint energies differ by at most `δ`** (the `exp(±Ln)` bound on `𝓔(s)` of the
proof, via Lemma 5.3.3): `|V_1 - V_0| ≤ |c| |J| M D + |J| B`, from
`abs_pairFieldSum_sub_of_subset` (`K₀ = Jᶜ`, `K₁ = univ`) and `|γ| ≤ B`. -/
theorem abs_interpFieldEnergy_sub_le {D B : ℝ} (hu : ∀ x y, |u x y| ≤ D) (hγ : ∀ y, |γ y| ≤ B)
    (Y : Fin M → ℝ) :
    |interpFieldEnergy c u γ J 1 Y - interpFieldEnergy c u γ J 0 Y| ≤
      |c| * J.card * M * D + J.card * B := by
  have hG : |∑ j ∈ J, γ (Y j)| ≤ J.card * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ B fun j _ => hγ _).trans_eq ?_
    rw [nsmul_eq_mul]
  have hP := abs_pairFieldSum_sub_of_subset (c := c) hu (Finset.subset_univ (Jᶜ)) Y
  have hcard : (Finset.univ \ Jᶜ).card = J.card := by simp
  rw [hcard, Finset.card_univ, Fintype.card_fin] at hP
  rw [interpFieldEnergy_one, interpFieldEnergy_zero, pairFieldEnergy_def]
  calc _ = |(c / 2 * ∑ k₁, ∑ k₂ ∈ Finset.univ.erase k₁, u (Y k₁) (Y k₂) -
          c / 2 * ∑ k₁ ∈ Jᶜ, ∑ k₂ ∈ (Jᶜ).erase k₁, u (Y k₁) (Y k₂)) -
          ∑ j ∈ J, γ (Y j)| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hP hG)

end Interp

section Endpoint

variable {N M : ℕ}

/-- **The energy of `𝓔(0)` in the cavity API.** At the angle `π / 2` the removed fields are
`θ_j = √q z_j + √(1 - q) ξ̂_j`, and the cavity energy of `interpFieldEnergy … 0` splits into the
smart-path energy of the deleted system plus `∑_{j ∈ J} γ(θ_j)`. -/
theorem cavityFieldEnergy_interpFieldEnergy_zero {c : ℝ} {u : ℝ → ℝ → ℝ} {γ : ℝ → ℝ}
    {J : Finset (Fin M)} (t q : ℝ) (ω : SmartPathDisorder N M) (z : Fin M → ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldEnergy (interpFieldEnergy c u γ J 0) J t q (Real.pi / 2) ω z x =
      smartPathFieldEnergy (VK[c, u, Jᶜ]) t ω x.1 +
        ∑ j ∈ J, γ (√q * z j + √(1 - q) * x.2 j) := by
  have hY : ∀ k ∈ Jᶜ, cavityFieldVec J t q (Real.pi / 2) ω z x k = smartPathField t ω x.1 k :=
    fun k hk => cavityFieldVec_of_notMem (Finset.mem_compl.1 hk) t q _ ω z x
  have hY0 : ∀ j ∈ J, cavityFieldVec J t q (Real.pi / 2) ω z x j =
      √q * z j + √(1 - q) * x.2 j := fun j hj => by
    rw [cavityFieldVec_def]; simp [hj]
  rw [cavityFieldEnergy_def, smartPathFieldEnergy, interpFieldEnergy_zero, add_assoc]
  congr 2
  · exact congrArg (c / 2 * ·) (Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl
      fun k₂ hk₂ => by rw [hY k₁ hk₁, hY k₂ (Finset.mem_of_mem_erase hk₂)])
  · exact Finset.sum_congr rfl fun j hj => by rw [hY0 j hj]

end Endpoint

/-- The weight `α² B₀` is at most `1` in absolute value when `α D ≤ 1`: `|w| ≤ D` twice. -/
theorem abs_sq_mul_mul_le {X Y 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {w : X → Y → 𝕜} {D α : 𝕜} (hw : ∀ x y, |w x y| ≤ D) (hαD : α * D ≤ 1) (hα : 0 ≤ α)
    (x : X) (y : Y) (x' : X) (y' : Y) : |α ^ 2 * (w x y * w x' y')| ≤ 1 := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hw x y)
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ α ^ 2)]
  calc α ^ 2 * (|w x y| * |w x' y'|) ≤ α ^ 2 * (D * D) := by
        gcongr <;> exact hw _ _
    _ = (α * D) ^ 2 := by ring
    _ ≤ 1 := pow_le_one₀ (by positivity) hαD

end SpinGlasses
