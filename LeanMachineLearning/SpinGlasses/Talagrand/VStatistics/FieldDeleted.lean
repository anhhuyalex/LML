/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry

/-!
# The deleted systems in the proof of Theorem 5.4.3

Talagrand, *Spin Glasses* Vol. I, Section 5.4, proof of Theorem 5.4.3, (5.52) and the comparison
(5.38) of Lemma 5.3.3 between the systems with `K` and `K* = K \ {k₀}` active constraints. The
observable `A_*(y)² = (N⁻¹ ∑_{k∈K*} u(S_k, y) - γ(y))²` depends on the disorder through the fields,
which the spin-only comparison lemmas of `CavityModel` do not cover; here the observable may depend
on the disorder, through `integral_integral_tilted_le_exp_mul_of_abs_sub_le`.

* `SpinGlasses.sq_empiricalField_deleted_le_two_mul`: `E⟨A_*²⟩_* ≤ 2 E⟨A_*²⟩_{t,~}` when `αD ≤ 1/4`;
* `SpinGlasses.sq_empiricalField_deleted_le_add`: `E⟨A_*²⟩ ≤ E⟨A²⟩ + 5 D c` in the same system.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal

namespace SpinGlasses

/-! ### Notation (file-local)

See `FieldFixedPointSymmetry` for the meaning of these notations. -/

local notation "VK[" c ", " u ", " K "]" =>
  fun S : Fin _ → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ Finset.erase K k₁, u (S k₁) (S k₂)

local notation "Aemp[" c ", " u ", " γ ", " J ", " y ", " S "]" =>
  c * ∑ k ∈ J, u (S k) y - γ y

local macro "𝔼⟨" F:term "⟩[" ω:ident ", " x:ident "; " V:term ", " t:term ", " P:term "]" : term =>
  `(∫ $ω:ident, ∫ $x:ident, $F ∂((smartPathBase _ _).tilted (smartPathFieldEnergy $V $t $ω)) ∂$P)

section Model

variable {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}

/-- `E⟨A_*(y)²⟩_* ≤ 2 E⟨A_*(y)²⟩_{t,~}`: Lemma 5.3.3 for the deleted system, the observable
depending on the fields. Needs `αD ≤ 1/4` so that `exp (2 αD) ≤ 2`. -/
theorem sq_empiricalField_deleted_le_two_mul (hu : PairPotential u w w₁ D) {K : Finset (Fin M)}
    {k₀ : Fin M} (hk₀ : k₀ ∈ K) {c α : ℝ} (hc : c = 1 / ((N : ℝ) + 1)) (hα : α = c * K.card)
    (hαD : α * D ≤ 1 / 4) {γ : ℝ → ℝ} (hγb : ∀ y, |γ y| ≤ α * D)
    {P : Measure (SmartPathDisorder N M)} [IsProbabilityMeasure P] (t y : ℝ) :
    𝔼⟨Aemp[c, u, γ, K.erase k₀, y, smartPathField t ω x] ^ 2⟩[ω, x; VK[c, u, K.erase k₀], t, P] ≤
      2 * 𝔼⟨Aemp[c, u, γ, K.erase k₀, y, smartPathField t ω x] ^ 2⟩[ω, x; VK[c, u, K], t, P] := by
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hD := hu.D_nonneg
  have hV := hu.toFieldOn (M := M) c K
  have hV' := hu.toFieldOn (M := M) c (K.erase k₀)
  have hKe : c * (K.erase k₀).card ≤ α :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_erase_le)) hc0).trans hα.ge
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = max (|c| * (K.card : ℝ) ^ 2 * D / 2)
      (|c| * ((K.erase k₀).card : ℝ) ^ 2 * D / 2) := ⟨_, rfl⟩
  have hB₀ : ∀ S : Fin M → ℝ, (VK[c, u, K] : (Fin M → ℝ) → ℝ) S ≤ b := fun S =>
    (hV.le S).trans (hb ▸ le_max_left _ _)
  have hB₁ : ∀ S : Fin M → ℝ, (VK[c, u, K.erase k₀] : (Fin M → ℝ) → ℝ) S ≤ b := fun S =>
    (hV'.le S).trans (hb ▸ le_max_right _ _)
  have hcard : (K \ K.erase k₀).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.erase_subset k₀ K), Finset.card_erase_of_mem hk₀]
    have := Finset.card_pos.2 ⟨k₀, hk₀⟩
    omega
  have hδ : ∀ S : Fin M → ℝ, |(VK[c, u, K.erase k₀] : (Fin M → ℝ) → ℝ) S -
      (VK[c, u, K] : (Fin M → ℝ) → ℝ) S| ≤ α * D := fun S => by
    rw [abs_sub_comm]
    refine (abs_pairFieldSum_sub_of_subset (c := c) hu.abs_le (Finset.erase_subset k₀ K) S).trans ?_
    rw [hcard, abs_of_nonneg hc0, hα]
    simp
  have hexp : Real.exp (2 * (α * D)) ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
    have h2 : Real.exp (2 * (α * D)) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.2 (by linarith)
    refine h2.trans (h.le.trans_eq (by norm_num))
  have hmain := integral_integral_tilted_le_exp_mul_of_abs_sub_le (μ := smartPathBase N M)
    (E₀ := fun ω x => smartPathFieldEnergy (VK[c, u, K]) t ω x)
    (E₁ := fun ω x => smartPathFieldEnergy (VK[c, u, K.erase k₀]) t ω x)
    (measurable_smartPathFieldEnergy hV.measurable t)
    (measurable_smartPathFieldEnergy hV'.measurable t)
    (B := fun ω => b + Real.sqrt (1 - t) * |ω.2|) (fun ω x => smartPathFieldEnergy_le hB₀ t ω x)
    (fun ω x => smartPathFieldEnergy_le hB₁ t ω x) (C := α * D)
    (fun ω x => by
      rw [smartPathFieldEnergy_eq, smartPathFieldEnergy_eq, add_sub_add_left_eq_sub]
      exact hδ _)
    (P := P) (G := fun ω x => (Aemp[c, u, γ, K.erase k₀, y, smartPathField t ω x]) ^ 2)
    ((measurable_empiricalField (N := N) hu.measurable_uncurry c γ y t (K.erase k₀)).pow_const 2)
    (M := (2 * (α * D)) ^ 2) (fun ω x => sq_nonneg _) (fun ω x => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_empiricalField_le hu.abs_le hc0 hKe hγb _ y) 2)
  exact hmain.trans (mul_le_mul_of_nonneg_right hexp
    (integral_nonneg fun ω => integral_nonneg fun x => sq_nonneg _))

/-- `E⟨A_*(y)²⟩ ≤ E⟨A(y)²⟩ + 5 D c` in the same system (`A_* = A - c u(S_{k₀}, y)`, (5.52)). -/
theorem sq_empiricalField_deleted_le_add (hu : PairPotential u w w₁ D) {K : Finset (Fin M)}
    {k₀ : Fin M} (hk₀ : k₀ ∈ K) {c α : ℝ} (hc : c = 1 / ((N : ℝ) + 1)) (hα : α = c * K.card)
    (hαD : α * D ≤ 1) {γ : ℝ → ℝ} (hγb : ∀ y, |γ y| ≤ α * D)
    {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B)
    {P : Measure (SmartPathDisorder N M)} [IsProbabilityMeasure P] (t y : ℝ) :
    𝔼⟨Aemp[c, u, γ, K.erase k₀, y, smartPathField t ω x] ^ 2⟩[ω, x; V, t, P] ≤
      𝔼⟨Aemp[c, u, γ, K, y, smartPathField t ω x] ^ 2⟩[ω, x; V, t, P] + 5 * D * c := by
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hD := hu.D_nonneg
  have hKe : c * (K.erase k₀).card ≤ α :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_erase_le)) hc0).trans hα.ge
  have hcα : c ≤ α := by
    rw [hα]
    exact le_mul_of_one_le_right hc0 (by exact_mod_cast Finset.card_pos.2 ⟨k₀, hk₀⟩)
  have hcD : c * D ≤ 1 := (mul_le_mul_of_nonneg_right hcα hD).trans hαD
  have hprob : ∀ ω, IsProbabilityMeasure
      ((smartPathBase N M).tilted (smartPathFieldEnergy V t ω)) := fun ω =>
    isProbabilityMeasure_tilted_smartPathFieldEnergy hVm hB ω t
  have hEm := measurable_smartPathFieldEnergy (N := N) hVm t
  have hAb (J : Finset (Fin M)) (hJ : c * J.card ≤ α) (ω : SmartPathDisorder N M)
      (x : SmartPathState N M) :
      |Aemp[c, u, γ, J, y, smartPathField t ω x]| ≤ 2 * (α * D) :=
    abs_empiricalField_le hu.abs_le hc0 hJ hγb _ y
  have hsq (J : Finset (Fin M)) (hJ : c * J.card ≤ α) (ω : SmartPathDisorder N M)
      (x : SmartPathState N M) :
      |Aemp[c, u, γ, J, y, smartPathField t ω x] ^ 2| ≤ (2 * (α * D)) ^ 2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hAb J hJ ω x) 2
  refine integral_integral_tilted_le_add hEm hprob
    ((measurable_empiricalField (N := N) hu.measurable_uncurry c γ y t (K.erase k₀)).pow_const 2)
    ((measurable_empiricalField (N := N) hu.measurable_uncurry c γ y t K).pow_const 2)
    (hsq _ hKe) (hsq K hα.ge) (fun ω x => ?_)
  have hsplit : Aemp[c, u, γ, K, y, smartPathField t ω x] =
      Aemp[c, u, γ, K.erase k₀, y, smartPathField t ω x] +
        c * u (smartPathField t ω x k₀) y := by
    rw [← Finset.add_sum_erase K _ hk₀]; ring
  have hA := hAb K hα.ge ω x
  have hb : |c * u (smartPathField t ω x k₀) y| ≤ c * D := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left (hu.abs_le _ _) hc0
  generalize Aemp[c, u, γ, K.erase k₀, y, smartPathField t ω x] = a at hsplit
  generalize Aemp[c, u, γ, K, y, smartPathField t ω x] = A at hsplit hA
  generalize c * u (smartPathField t ω x k₀) y = b at hsplit hb
  have hcD0 : 0 ≤ c * D := mul_nonneg hc0 hD
  have h1 : |A * b| ≤ 2 * (c * D) := by
    rw [abs_mul]
    refine (mul_le_mul hA hb (abs_nonneg _) (by positivity)).trans ?_
    nlinarith
  have h2 : b ^ 2 ≤ c * D := by
    rw [← sq_abs]
    nlinarith [abs_nonneg b]
  have ha : a = A - b := by linarith
  subst ha
  nlinarith [le_abs_self (A * b), neg_le_abs (A * b)]

end Model

end SpinGlasses
