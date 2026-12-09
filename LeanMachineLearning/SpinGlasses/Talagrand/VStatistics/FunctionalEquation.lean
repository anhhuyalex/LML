/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.Absorption
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityEndpoint
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldDeleted
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldEnergyNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointEndpoint

/-!
# Theorem 5.4.3: the empirical field concentrates around the fixed point

Talagrand, *Spin Glasses* Vol. I, Section 5.4, Theorem 5.4.3 (5.50). For the constraints `K` active
at density `α = |K| / N` and the fixed point `γ` of Lemma 5.4.2 at density `α`, the empirical field
`A(y) = N⁻¹ ∑_{k ∈ K} u(S_k, y) - γ(y)` satisfies
`E⟨A(y)²⟩_{t,~} ≤ L (αD)² E⟨(R₁₂ - q)²⟩_{t,~} + K_D / N`.

The proof assembles the steps proved elsewhere:

* (a), (5.52)--(5.53), `FieldFixedPointSymmetry`: symmetry over the active constraints reduces the
  second moment to the cavity term `E⟨(α u(S_{k₀}, y) - γ(y)) A_*(y)⟩`;
* the deleted system, `FieldDeleted`: `A_*` is compared with `A`;
* (b)+(c), `CavityEndpoint`: the first interpolation moves this term to the decoupled endpoint;
* (d), `FieldFixedPointEndpoint`: the endpoint is small, by the fixed point equation;
* (e), `ciSup_le_of_le_sqrt_add_mul_ciSup`: the supremum over `y` is absorbed, (5.63)--(5.66).

The theorem is stated for the density `α = |K| / (N + 1)` of the active constraints. The change to
the density `M / N` of all the constraints is a corollary through
`abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- **Theorem 5.4.3 (5.50).** There are universal constants `c₀, L` such that, for a two-body
potential `u` with the bound `D`, there is a constant `K_D` with the following property. For any
set `K` of active constraints (the book's `M - 3`), density `α = |K| / N` (the repository's
`N + 1` is the book's `N`), `c₀ α D ≤ 1` (5.49), any `t, q ∈ [0, 1]`, and `γ` the fixed point of
Lemma 5.4.2 at density `α`, for all `y`
`E⟨(N⁻¹ ∑_{k∈K} u(S_{k,t}, y) - γ(y))²⟩_{t,~} ≤ L (αD)² E⟨(R₁₂ - q)²⟩_{t,~} + K_D / N`.
The averages are for the energy `N⁻¹ ∑_{k₁<k₂ ∈ K} u(S_{k₁,t}, S_{k₂,t})`; the constraints outside
`K` are present in the state and the disorder but inactive. -/
theorem exists_integral_integral_sq_empiricalField_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (_hu : PairPotential u w w₁ D)
      (_hsymm : ∀ x y, u x y = u y x), ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {K : Finset (Fin M)}
      {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
      (_hexch : ∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) →
        Pold.map (fun g l => g (π l)) = Pold)
      (_hstd : ∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ)))
      (_hint : ∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) (v : ℝ≥0) {α : ℝ}
      (_hα : α = K.card / ((N : ℝ) + 1)) (_hαD : c₀ * (α * D) ≤ 1) {t q : ℝ}
      (_ht : t ∈ Set.Icc (0 : ℝ) 1) (_hq : q ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ → ℝ}
      (_hγm : Measurable γ)
      (_hγfix : ∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) (y : ℝ),
      𝔼⟨Aemp[(1 / ((N : ℝ) + 1)), u, γ, K, y, smartPathField t ω x] ^ 2⟩[ω, x; 
        VK[(1 / ((N : ℝ) + 1)), u, K], t, smartPathDisorder Pold v] ≤
        L * (α * D) ^ 2 * 𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[(1 / ((N : ℝ) + 1)), u, K], t,
          smartPathDisorder Pold v] + Kc / ((N : ℝ) + 1) := by
  obtain ⟨Cb, hCb0, hCb⟩ := exists_abs_sub_cavity_endpoint_le
  obtain ⟨Cd, hCd0, hCd⟩ := exists_abs_cavity_endpoint_le
  refine ⟨max 4 (32 * Cd), 3 * Cb ^ 2, lt_max_of_lt_left (by norm_num), by positivity,
    fun {u w w₁ D} hu hsymm => ⟨2 * (12 * D + 2 * Cb), ?_, ?_⟩⟩
  · have := hu.D_nonneg
    positivity
  intro N M K Pold _ hexch hstd hint v α hα hαD t q ht hq γ hγm hγfix y
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hc]
  have hα' : α = c * K.card := by rw [hα, hc]; ring
  have hc0 : 0 < c := by rw [hc]; positivity
  have hα0 : 0 ≤ α := by rw [hα']; positivity
  have hD : 0 ≤ D := hu.D_nonneg
  have hp0 : 0 ≤ α * D := mul_nonneg hα0 hD
  have hp4 : α * D ≤ 1 / 4 := by nlinarith [le_max_left 4 (32 * Cd)]
  have hp1 : α * D ≤ 1 := by linarith
  have hsmall : 16 * (2 * Cd * (α * D)) ≤ 1 := by nlinarith [le_max_right 4 (32 * Cd)]
  have hγb : ∀ y, |γ y| ≤ α * D := fun y => by
    rw [hγfix y]; exact abs_tiltedFieldOperator_le hα0 hu.abs_le _ y
  have hKc : 2 * (12 * D + 2 * Cb) / ((N : ℝ) + 1) = 2 * (12 * D + 2 * Cb) * c := by
    rw [hc]; ring
  have hr0 : 0 ≤ 𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[c, u, K], t, smartPathDisorder Pold v] :=
    integral_nonneg fun ω => integral_nonneg fun τ => sq_nonneg _
  rw [hKc]
  rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · have hα1 : α = 0 := by rw [hα']; simp
    have hγ0 : ∀ y, γ y = 0 := fun y => abs_nonpos_iff.1 (by simpa [hα1] using hγb y)
    calc _ ≤ (0 : ℝ) := le_of_eq (by simp [hγ0])
      _ ≤ _ := add_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hr0)
        (mul_nonneg (by positivity) hc0.le)
  have : IsProbabilityMeasure (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  have hV := hu.toFieldOn (M := M) c K
  have hVm : Measurable (VK[c, u, K] : (Fin M → ℝ) → ℝ) := hV.measurable
  have hB : ∀ S : Fin M → ℝ, (VK[c, u, K] : (Fin M → ℝ) → ℝ) S ≤ |c| * (K.card : ℝ) ^ 2 * D / 2 :=
    fun S => hV.le S
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, ∀ y', a y' =
      𝔼⟨Aemp[c, u, γ, K, y', smartPathField t ω x] ^ 2⟩[ω, x; VK[c, u, K], t,
        smartPathDisorder Pold v] := ⟨_, fun _ => rfl⟩
  have hsq' := fun y' => integral_integral_tilted_sq_le hVm hB
    (P := smartPathDisorder Pold v) (F := fun ω x => Aemp[c, u, γ, K, y', smartPathField t ω x])
    (C := 2 * (α * D)) (fun ω x => abs_empiricalField_le hu.abs_le hc0.le hα'.ge hγb _ y') t
  have ha0 : ∀ y', 0 ≤ a y' := fun y' => by rw [ha]; exact (hsq' y').1
  have hab : BddAbove (Set.range a) :=
    ⟨(2 * (α * D)) ^ 2, by rintro _ ⟨y', rfl⟩; rw [ha]; exact (hsq' y').2⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ⨆ y', a y' := ⟨_, rfl⟩
  have hle : ∀ y', a y' ≤ S := fun y' => hS ▸ le_ciSup hab y'
  obtain ⟨r, hr⟩ : ∃ r, r = 𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[c, u, K], t, smartPathDisorder Pold v] :=
    ⟨_, rfl⟩
  rw [← hr] at hr0 ⊢
  have hκ : 0 ≤ (12 * D + 2 * Cb) * c := by positivity
  have hmain : ∀ x', a x' ≤ (12 * D + 2 * Cb) * c +
      Cb * (α * D) * √(a x' + (12 * D + 2 * Cb) * c) * √r +
      (2 * Cd) * (α * D) * (a x' + (⨆ y', a y') + (12 * D + 2 * Cb) * c) := by
    intro x'
    rw [← hS]
    have e1 := sq_empiricalField_le_cavity_term hu hk₀ hexch v hc hα' hγb t x'
    have e2 := abs_le.1 (hCb hu hk₀ (hstd k₀ hk₀) hint v hc hα' hp1 hγb ht hq x')
    rw [← hr] at e2
    have eA := fun y' => sq_empiricalField_deleted_le_two_mul hu hk₀ hc hα' hp4 hγb
      (P := smartPathDisorder Pold v) t y'
    have eB := fun y' => sq_empiricalField_deleted_le_add hu hk₀ hc hα' hp1 hγb hVm hB
      (P := smartPathDisorder Pold v) t y'
    have e3 := abs_le.1 (hCd hu hsymm hk₀ v hc hα' hp1 hγm hγfix t x'
      (Sb := 2 * (S + 5 * D * c)) fun y' => by
        have := eA y'
        have := eB y'
        have := ha y'
        have := hle y'
        linarith)
    have hsq : √(𝔼⟨Aemp[c, u, γ, K.erase k₀, x', smartPathField t ω x] ^ 2⟩[ω, x; VK[c, u, K], t,
        smartPathDisorder Pold v]) ≤ √(a x' + (12 * D + 2 * Cb) * c) :=
      Real.sqrt_le_sqrt (by
        have := eB x'
        have := ha x'
        linarith [mul_nonneg hD hc0.le, mul_nonneg hCb0 hc0.le])
    have eA' := eA x'
    have eB' := eB x'
    have ha' := ha x'
    have hc2 : 0 ≤ D * c := mul_nonneg hD hc0.le
    have hp2 : (α * D) * (α * D) ≤ 1 := by nlinarith
    have hCbp : 0 ≤ Cb * (α * D) := mul_nonneg hCb0 hp0
    have hCdp : 0 ≤ Cd * (α * D) := mul_nonneg hCd0 hp0
    have hk1 : Cb * (α * D) * (c * (2 * (α * D))) ≤ 2 * Cb * c := by
      have : Cb * c * ((α * D) * (α * D)) ≤ Cb * c * 1 :=
        mul_le_mul_of_nonneg_left hp2 (mul_nonneg hCb0 hc0.le)
      nlinarith
    have hk2 : 2 * (α * D) * (c * D) ≤ 2 * D * c := by nlinarith
    have hk3 : Cb * (α * D) * (√(𝔼⟨Aemp[c, u, γ, K.erase k₀, x', smartPathField t ω x] ^ 2⟩[ω, x; 
          VK[c, u, K], t, smartPathDisorder Pold v]) * √r) ≤
        Cb * (α * D) * (√(a x' + (12 * D + 2 * Cb) * c) * √r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)) hCbp
    have hk4 : Cd * (α * D) * (𝔼⟨Aemp[c, u, γ, K.erase k₀, x', smartPathField t ω x] ^ 2⟩[ω, x; 
          VK[c, u, K.erase k₀], t, smartPathDisorder Pold v] + 2 * (S + 5 * D * c)) ≤
        Cd * (α * D) * (2 * (a x' + S + (12 * D + 2 * Cb) * c)) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hCb0 hc0.le]) hCdp
    have e2' := e2.2
    have e3' := e3.2
    linarith
  have hfin := ciSup_le_of_le_sqrt_add_mul_ciSup ha0 hab hκ hr0 hsmall hmain
  have hS2 : S ≤ 2 * ((12 * D + 2 * Cb) * c) + 3 * (Cb * (α * D)) ^ 2 * r := by
    rw [hS]; exact hfin
  have h5 := (hle y).trans hS2
  rw [ha] at h5
  exact h5.trans (le_of_eq (by ring))

end SpinGlasses
