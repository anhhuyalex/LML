/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.QuarticSignProd
public import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDecoupledEndpoint
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaMarginal
public import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDomination
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint

/-!
# Decoupled endpoint for an arbitrary set of replicas, and sign monomials

Talagrand's Lemma 1.6.2 (`sk_cavity_decoupled_endpoint`) for `Fin n` replicas, restated for any
finite set `R` of replicas, and its consequence for the products of four last spins that occur in
the algebra of Section 1.8: for `x ≠ y` and `a ≠ b`,
`ε_x ε_y ε_a ε_b` has decoupled average `𝔼 tanh^{4 - 2 c} Y`, where `c` counts the coincidences
among `x, y, a, b`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **Lemma 1.6.2 for an arbitrary finite set of replicas.** -/
theorem sk_cavity_decoupled_endpoint_replicas (N : ℕ) (β q h : ℝ) {R : Type*} [Fintype R]
    (I : Finset R) (F : (R → Fin N → ℤˣ) → ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : R → Fin (N + 1) → ℤˣ,
          F (fun r i => σ r i.castSucc) * ∏ r ∈ I, ((σ r (Fin.last N) : ℤˣ) : ℝ)
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) =
    (∫ z, Real.tanh (β * z * Real.sqrt q + h) ^ I.card ∂(gaussianReal 0 1)) *
      ∫ g', ∫ ρ : R → Fin N → ℤˣ, F ρ
        ∂(Measure.pi fun _ : R => Measure.count.tilted
          (fun r : Fin N → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
            h * ∑ i : Fin N, (r i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  intro B E
  let e : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  have key := sk_cavity_decoupled_endpoint N (Fintype.card R) β q h (I.map e.toEmbedding)
    (fun ρ => F fun r => ρ (e r))
  simp only [Finset.card_map] at key
  have hL : ∀ (g' : FinPairs N → ℝ) (ω : (Fin N → ℝ) × ℝ),
      ∫ σ : R → Fin (N + 1) → ℤˣ,
          F (fun r i => σ r i.castSucc) * ∏ r ∈ I, ((σ r (Fin.last N) : ℤˣ) : ℝ)
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E (π / 2) g' ω)) =
        ∫ σ : Fin (Fintype.card R) → Fin (N + 1) → ℤˣ,
          F (fun r i => σ (e r) i.castSucc) *
            ∏ r ∈ I.map e.toEmbedding, ((σ r (Fin.last N) : ℤˣ) : ℝ)
          ∂(Measure.pi fun _ : Fin (Fintype.card R) =>
            Measure.count.tilted (E (π / 2) g' ω)) := fun g' ω => by
    rw [integral_pi_comp_equiv (μ := Measure.count.tilted (E (π / 2) g' ω)) e]
    simp only [Finset.prod_map, Equiv.coe_toEmbedding]
  have hR : ∀ g' : FinPairs N → ℝ,
      ∫ ρ : R → Fin N → ℤˣ, F ρ ∂(Measure.pi fun _ : R => Measure.count.tilted
          (fun r : Fin N → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
            h * ∑ i : Fin N, (r i : ℝ))) =
        ∫ ρ : Fin (Fintype.card R) → Fin N → ℤˣ, F (fun r => ρ (e r))
          ∂(Measure.pi fun _ : Fin (Fintype.card R) => Measure.count.tilted
          (fun r : Fin N → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
            h * ∑ i : Fin N, (r i : ℝ))) := fun g' =>
    integral_pi_comp_equiv e F
  simp_rw [hL, hR]
  exact key

/-- **Decoupled average of a product of four last spins.**  For distinct `x ≠ y` and `a ≠ b`,
`ε_x ε_y ε_a ε_b` has the decoupled average `𝔼 tanh^{4 - 2 c} Y`, where `c` is the number of
coincidences among `x, y, a, b`, times the average of the old-spin observable. -/
theorem sk_cavity_decoupled_endpoint_quartic (N : ℕ) (β q h : ℝ) {R : Type*} [Fintype R]
    [DecidableEq R] {x y a b : R} (hxy : x ≠ y) (hab : a ≠ b)
    (F : (R → Fin N → ℤˣ) → ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : R → Fin (N + 1) → ℤˣ,
          F (fun r i => σ r i.castSucc) *
            (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) *
              ((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ))
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) =
    (∫ z, Real.tanh (β * z * Real.sqrt q + h) ^
        (4 - 2 * ((if x = a then 1 else 0) + (if x = b then 1 else 0) +
          (if y = a then 1 else 0) + (if y = b then 1 else 0))) ∂(gaussianReal 0 1)) *
      ∫ g', ∫ ρ : R → Fin N → ℤˣ, F ρ
        ∂(Measure.pi fun _ : R => Measure.count.tilted
          (fun r : Fin N → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
            h * ∑ i : Fin N, (r i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  intro B E
  obtain ⟨I, hcard, hprod⟩ := exists_finset_prod_eq_quartic (A := ℝ) hxy hab
  have hpt : ∀ σ : R → Fin (N + 1) → ℤˣ,
      F (fun r i => σ r i.castSucc) *
        (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) *
          ((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ)) =
      F (fun r i => σ r i.castSucc) * ∏ r ∈ I, ((σ r (Fin.last N) : ℤˣ) : ℝ) := fun σ => by
    rw [hprod (fun r => ((σ r (Fin.last N) : ℤˣ) : ℝ)) fun r => ?_]
    exact Int.units_cast_sq _
  simp_rw [hpt]
  have hI : I.card = 4 - 2 * ((if x = a then 1 else 0) + (if x = b then 1 else 0) +
      (if y = a then 1 else 0) + (if y = b then 1 else 0)) := by omega
  rw [← hI]
  exact sk_cavity_decoupled_endpoint_replicas N β q h I F

/-- Number of coincidences between two replica pairs `{x, y}` and `{a, b}`. -/
def skCavityCoincidences {R : Type*} [DecidableEq R] (x y a b : R) : ℕ :=
  (if x = a then 1 else 0) + (if x = b then 1 else 0) +
    (if y = a then 1 else 0) + (if y = b then 1 else 0)

/-- The defining formula of `skCavityCoincidences`, for rewriting. -/
theorem skCavityCoincidences_def {R : Type*} [DecidableEq R] (x y a b : R) :
    skCavityCoincidences x y a b =
      (if x = a then 1 else 0) + (if x = b then 1 else 0) +
      (if y = a then 1 else 0) + (if y = b then 1 else 0) := rfl

/-- For a pair `a ≠ b` of distinct replicas, any `x` and `y` have at most two coincidences with
`a, b`: each of `x`, `y` equals at most one of them. -/
theorem sk_cavity_coincidences_le_two {R : Type*} [DecidableEq R] {x y a b : R} (hab : a ≠ b) :
    skCavityCoincidences x y a b ≤ 2 := by
  dsimp [skCavityCoincidences]
  have hxa : (if x = a then 1 else 0) + (if x = b then 1 else 0) ≤ 1 := by
    by_cases h : x = a <;> by_cases h' : x = b <;> simp [h, h', hab, hab.symm]
  have hya : (if y = a then 1 else 0) + (if y = b then 1 else 0) ≤ 1 := by
    by_cases h : y = a <;> by_cases h' : y = b <;> simp [h, h', hab, hab.symm]
  omega

/-- The unscaled coefficient `b(c)` of Lemma 1.8.2 before multiplying by `β²`.
`1 - q²` for `c = 2`, `q - q²` for `c = 1`, `q̂ - q²` for `c = 0`. -/
def skCavityBUnscaled (q qhat : ℝ) (c : ℕ) : ℝ :=
  if c = 2 then 1 - q ^ 2
  else if c = 1 then q - q ^ 2
  else qhat - q ^ 2

/-- The defining formula of `skCavityBUnscaled`, for rewriting. -/
theorem skCavityBUnscaled_def (q qhat : ℝ) (c : ℕ) :
    skCavityBUnscaled q qhat c =
      if c = 2 then 1 - q ^ 2
    else if c = 1 then q - q ^ 2
    else qhat - q ^ 2 := rfl

/-- The unscaled coefficients `b(c)` of Lemma 1.8.2 are bounded by `1` when `q, q̂ ∈ [0, 1]`. -/
theorem abs_skCavityBUnscaled_le {q qhat : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hqhat : qhat ∈ Set.Icc (0 : ℝ) 1) (c : ℕ) : |skCavityBUnscaled q qhat c| ≤ 1 := by
  obtain ⟨hq0, hq1⟩ := hq
  obtain ⟨hh0, hh1⟩ := hqhat
  simp only [skCavityBUnscaled_def]
  split_ifs
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith

/-- Scaled coefficient `b(c) = β² b_unscaled(c)`. -/
def skCavityBCoef (β q qhat : ℝ) (c : ℕ) : ℝ :=
  β ^ 2 * skCavityBUnscaled q qhat c

/-- The defining formula of `skCavityBCoef`, for rewriting. -/
theorem skCavityBCoef_def (β q qhat : ℝ) (c : ℕ) :
    skCavityBCoef β q qhat c =
      β ^ 2 * skCavityBUnscaled q qhat c := rfl

/-- The unscaled coefficient `skCavityBUnscaled` matches the difference of decoupled moments
`𝔼 tanh^{4 - 2c} Y - q²` for any `c ≤ 2`. -/
theorem sk_cavity_b_unscaled_eq (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (qhat : ℝ)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    (c : ℕ) (hc : c ≤ 2) :
    (∫ z : ℝ, Real.tanh (β * z * Real.sqrt q + h) ^ (4 - 2 * c) ∂(gaussianReal 0 1)) - q ^ 2 =
      skCavityBUnscaled q qhat c := by
  dsimp [skCavityBUnscaled]
  interval_cases c
  · have h0 : 4 - 2 * 0 = 4 := by norm_num
    rw [h0, integral_tanh_pow_mul_z_sqrt_eq, hqhat]
    simp
  · have h1 : 4 - 2 * 1 = 2 := by norm_num
    rw [h1, integral_tanh_pow_mul_z_sqrt_eq, hfix]
    simp
  · have h2 : 4 - 2 * 2 = 0 := by norm_num
    rw [h2]
    simp only [pow_zero, integral_const, probReal_univ, one_smul]
    simp

/-- **Decoupled average of a pair covariance monomial.**  For distinct `x ≠ y` and `a ≠ b`,
the decoupled average of `f⁻ (ε_x ε_y - q) ε_a ε_b` is `sk_cavity_b_unscaled q q̂ c` times the
average of `f⁻` at the decoupled endpoint, where `c` is the number of coincidences between
`{x, y}` and `{a, b}`. -/
theorem sk_cavity_decoupled_endpoint_pair_cov (N : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (qhat : ℝ)
    (hqhat : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1) = qhat)
    {R : Type*} [Fintype R] [DecidableEq R] {x y a b : R} (hxy : x ≠ y) (hab : a ≠ b)
    (F : (R → Fin N → ℤˣ) → ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : R → Fin (N + 1) → ℤˣ,
          F (fun r i => σ r i.castSucc) *
            ((((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q) *
              (((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ)))
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) =
    skCavityBUnscaled q qhat (skCavityCoincidences x y a b) *
      ∫ g', ∫ ρ : R → Fin N → ℤˣ, F ρ
        ∂(Measure.pi fun _ : R => Measure.count.tilted
          (fun r : Fin N → ℤˣ =>
            (Real.sqrt (N + 1))⁻¹ * β *
              (∑ p : FinPairs N, g' p * (r p.val.1 : ℝ) * (r p.val.2 : ℝ)) +
            h * ∑ i : Fin N, (r i : ℝ)))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) := by
  intro B E
  have hEm (a : Fin (N + 1) → ℤˣ) :
      Measurable (fun x : (FinPairs N → ℝ) × ((Fin N → ℝ) × ℝ) => E (π / 2) x.1 x.2 a) := by
    dsimp [E, B]
    fun_prop
  have hpt (σ : R → Fin (N + 1) → ℤˣ) : F (fun r i => σ r i.castSucc) *
      ((((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q) *
        (((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ))) =
      F (fun r i => σ r i.castSucc) *
        (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) *
          ((σ a (Fin.last N) : ℤˣ) : ℝ) * ((σ b (Fin.last N) : ℤˣ) : ℝ)) -
      q * (F (fun r i => σ r i.castSucc) *
        ∏ r ∈ ({a, b} : Finset R), ((σ r (Fin.last N) : ℤˣ) : ℝ)) := by
    rw [prod_pair hab]
    ring
  have h₁ := sk_cavity_decoupled_endpoint_quartic N β q h hxy hab F
  have h₂ := sk_cavity_decoupled_endpoint_replicas N β q h ({a, b} : Finset R) F
  rw [card_pair hab, integral_tanh_pow_mul_z_sqrt_eq, hfix] at h₂
  simp only [hpt]
  refine (integral_nested_gibbs_sub_mul _ _ (E (π / 2)) hEm q _ _).trans ?_
  rw [h₁, h₂, ← sk_cavity_b_unscaled_eq β q h hfix qhat hqhat _ (sk_cavity_coincidences_le_two hab),
    skCavityCoincidences_def]
  ring

/-- **The decoupled average of a centered pair monomial vanishes:** for `x ≠ y`,
`ν₀(F (ε_xε_y - q)) = 0` when `𝔼 tanh² Y = q` (the first term of Eq. (1.216)). -/
theorem sk_cavity_decoupled_pair_zero (N : ℕ) (β q h : ℝ)
    (hfix : ∫ z : ℝ, Real.tanh (β * z * Real.sqrt q + h) ^ 2 ∂(gaussianReal 0 1) = q)
    {R : Type*} [Fintype R] {x y : R} (hxy : x ≠ y)
    (F : (R → Fin N → ℤˣ) → ℝ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    (∫ g', ∫ ω : (Fin N → ℝ) × ℝ,
        ∫ σ : R → Fin (N + 1) → ℤˣ,
          F (fun r i => σ r i.castSucc) *
            (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q)
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1)) = 0 := by
  classical
  intro B E
  have hEm (a : Fin (N + 1) → ℤˣ) :
      Measurable (fun x : (FinPairs N → ℝ) × ((Fin N → ℝ) × ℝ) => E (π / 2) x.1 x.2 a) := by
    dsimp [E, B]
    fun_prop
  have hpt (σ : R → Fin (N + 1) → ℤˣ) : F (fun r i => σ r i.castSucc) *
      (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q) =
      F (fun r i => σ r i.castSucc) * ∏ r ∈ ({x, y} : Finset R), ((σ r (Fin.last N) : ℤˣ) : ℝ) -
        q * (F (fun r i => σ r i.castSucc) *
          ∏ r ∈ (∅ : Finset R), ((σ r (Fin.last N) : ℤˣ) : ℝ)) := by
    rw [prod_pair hxy, prod_empty]
    ring
  have h₁ := sk_cavity_decoupled_endpoint_replicas N β q h ({x, y} : Finset R) F
  have h₀ := sk_cavity_decoupled_endpoint_replicas N β q h (∅ : Finset R) F
  rw [card_pair hxy, hfix] at h₁
  simp only [hpt]
  refine (integral_nested_gibbs_sub_mul _ _ (E (π / 2)) hEm q _ _).trans ?_
  rw [h₁, h₀]
  simp

end SpinGlasses
