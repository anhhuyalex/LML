/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointContinuity
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FunctionalEquation

/-!
# Theorem 5.4.3 at the density of all the constraints

Talagrand, *Spin Glasses* Vol. I, Section 5.4, Theorem 5.4.3 (5.50), as printed in the book. The
book fixes `α = M / N`, takes `γ` the fixed point of Lemma 5.4.2 at this density, and bounds
`E⟨(N⁻¹ ∑_{k ≤ M-3} u(S_{k,t}, x) - γ(x))²⟩_{t,~}`, where the sum has `M - 3` terms and the Gibbs
average is that of the system with `M - 3` constraints. The proved theorems
`exists_integral_integral_sq_empiricalFieldBg_le` and
`exists_integral_integral_sq_empiricalField_le` of `FunctionalEquation` are centered at the
density `(M - 3) / N` of the active constraints (the density `|K| / N` of the sum). This file
states the book's version, with `γ` at the density `M / N` of all the constraints. The two fixed
points are within `2 D |α - α'| ≤ 6 D / N` of each other
(`abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density`), so the empirical field changes
by `O(1 / N)` and its second moment by `O(1 / N)`
(`integral_integral_sq_empiricalFieldBg_le_add_of_abs_sub_le`), which the constant `K_D / N`
absorbs. In the repository `N + 1` is the book's `N`.

The active set `K` enters only through `M ≤ |K| + 3` (and `|K| ≤ M`, automatic); the book's case is
`|K| = M - 3`. No hypothesis beyond the book is added: in particular there is no `3 ≤ M`.

* `SpinGlasses.integral_integral_sq_empiricalFieldBg_le_add_of_abs_sub_le`: the transfer of the
  second moment between two functions `γ, γ'` that are uniformly close;
* `SpinGlasses.exists_integral_integral_sq_empiricalFieldBg_le_density`: Theorem 5.4.3 (5.50) at
  the density `M / N`, extended deleted system;
* `SpinGlasses.exists_integral_integral_sq_empiricalField_le_density`: the same, smart path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

variable {N M : ℕ} {u : ℝ → ℝ → ℝ} {D : ℝ}

/-- Two fixed-point candidates `γ, γ'` within `δ` of each other change the second moment of the
empirical field by at most `(2 α D + 2 α' D) δ`. -/
theorem integral_integral_sq_empiricalFieldBg_le_add_of_abs_sub_le (hum : Measurable (uncurry u))
    (hu : ∀ x y, |u x y| ≤ D) {K : Finset (Fin M)} {c α α' : ℝ} (hc : 0 ≤ c)
    (hα : c * K.card ≤ α) (hα' : c * K.card ≤ α') {γ γ' : ℝ → ℝ}
    (hγb : ∀ y, |γ y| ≤ α * D) (hγ'b : ∀ y, |γ' y| ≤ α' * D) {δ : ℝ}
    (hδ : ∀ y, |γ y - γ' y| ≤ δ) {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    [NeZero ρ] {V : (Fin M → ℝ) → ℝ} (hVm : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B)
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    (t q φ y : ℝ) :
    𝔼Bg⟨Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ, V, ∅,
        t, q, φ, φ, P] ≤
      𝔼Bg⟨Aemp[c, u, γ', K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ, V, ∅,
        t, q, φ, φ, P] + (2 * (α * D) + 2 * (α' * D)) * δ := by
  have hprob : ∀ p : SmartPathDisorder N M × (Fin M → ℝ), IsProbabilityMeasure
      (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg V ∅ t q φ φ p.1 p.2)) := fun p =>
    isProbabilityMeasure_tilted_cavityFieldEnergyBg hVm hB ∅ t q φ φ p
  exact integral_integral_tilted_sq_le_add_of_abs_sub_le
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (measurable_cavityFieldEnergyBg (N := N) hVm ∅ t q φ φ) hprob (P := P)
    (measurable_empiricalField hum c γ y K ∅ t q φ φ)
    (measurable_empiricalField hum c γ' y K ∅ t q φ φ)
    (fun p a => abs_empiricalField_le hu hc hα hγb _ y)
    (fun p a => abs_empiricalField_le hu hc hα' hγ'b _ y)
    (fun p a => by
      have : Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] -
          Aemp[c, u, γ', K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] = γ' y - γ y := by ring
      rw [this, abs_sub_comm]
      exact hδ y)


/-- **Theorem 5.4.3 (5.50) at the density of all the constraints, extended deleted system.**
There are universal constants `c₀, L` such that, for a two-body potential `u` with the bound `D`,
there is a constant `K_D` with the following property. Let `K` be the set of active constraints
(the book's `M - 3`; only `M ≤ |K| + 3` is used), `α = M / N` the density of all the constraints
(the repository's `N + 1` is the book's `N`), `c₀ α D ≤ 1` (5.49), and `γ` the fixed point of
Lemma 5.4.2 at the density `α`. Then for all `y`, for the extended deleted system with energy
`N⁻¹ ∑_{k₁<k₂ ∈ K} u(Y_{k₁}, Y_{k₂})`,
`E⟨(N⁻¹ ∑_{k∈K} u(Y_k, y) - γ(y))²⟩ ≤ L (αD)² E⟨(R₁₂ - q)²⟩ + K_D / N`.
This is `exists_integral_integral_sq_empiricalFieldBg_le`, centered at the density `|K| / N` of
the active constraints, together with the comparison of the two fixed points
(`abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density`): their densities differ by at
most `3 / N`, which moves the second moment by `O(1 / N)`
(`integral_integral_sq_empiricalFieldBg_le_add_of_abs_sub_le`). -/
theorem exists_integral_integral_sq_empiricalFieldBg_le_density :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      (∀ x y, u x y = u y x) → ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {K : Finset (Fin M)}
      {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → Pold.map (fun g l => g (π l)) = Pold) →
      (∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {α : ℝ},
      α = M / ((N : ℝ) + 1) → M ≤ K.card + 3 → c₀ * (α * D) ≤ 1 →
      ∀ {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t q φ : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) → ∀ y : ℝ,
      𝔼νBg⟨Aemp[(1 / ((N : ℝ) + 1)), u, γ, K, y,
          cavityFieldVecBg (∅ : Finset (Fin M)) t q φ φ p.1 p.2 (σ 0)] ^ 2⟩[p, σ; ρ, Fin 1,
        VK[(1 / ((N : ℝ) + 1)), u, K], ∅, t, q, φ, φ,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] ≤
        L * (α * D) ^ 2 * 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
          fun z => bgEff[M, VK[(1 / ((N : ℝ) + 1)), u, K], q, φ, z], t,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] +
        Kc / ((N : ℝ) + 1) := by
  obtain ⟨c₀, L, hc₀, hL, H⟩ := exists_integral_integral_sq_empiricalFieldBg_le
  refine ⟨max c₀ (4 * Real.exp 4), L, lt_max_of_lt_left hc₀, hL, fun {u w w₁ D} hu hsymm => ?_⟩
  obtain ⟨Kc, hKc, H'⟩ := H hu hsymm
  have hD : 0 ≤ D := hu.D_nonneg
  refine ⟨Kc + 24 * D, by positivity, fun {N M K Pold _} hexch hstd hint v {α} hα hM hαD
    {ρ _ _} {t q φ} ht hq {γ} hγm hγfix y => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hc]
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨α', hα'⟩ : ∃ α' : ℝ, α' = K.card / ((N : ℝ) + 1) := ⟨_, rfl⟩
  have hα'c : α' = c * K.card := by rw [hα', hc]; ring
  have hαc : α = c * M := by rw [hα, hc]; ring
  have hKM : K.card ≤ M := by simpa using Finset.card_le_univ K
  have hMK : (M : ℝ) ≤ K.card + 3 := by exact_mod_cast hM
  have hα'0 : 0 ≤ α' := by rw [hα'c]; positivity
  have hα0 : 0 ≤ α := by rw [hαc]; positivity
  have hα'α : α' ≤ α := by
    rw [hα'c, hαc]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hKM) hc0.le
  have hαα' : α - α' ≤ 3 * c := by
    rw [hα'c, hαc]; nlinarith
  have hp0 : 0 ≤ α * D := mul_nonneg hα0 hD
  have h4 : 4 * Real.exp 4 * α * D ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (le_max_right c₀ (4 * Real.exp 4)) hp0
    linarith
  have hp1 : α * D ≤ 1 := by
    nlinarith [Real.add_one_le_exp 4]
  have h4' : 4 * Real.exp 4 * α' * D ≤ 1 := by
    have : 4 * Real.exp 4 * α' * D ≤ 4 * Real.exp 4 * α * D := by gcongr
    linarith
  have hc₀α' : c₀ * (α' * D) ≤ 1 := by
    have h1 : c₀ * (α' * D) ≤ max c₀ (4 * Real.exp 4) * (α * D) :=
      mul_le_mul (le_max_left _ _) (by gcongr) (mul_nonneg hα'0 hD) (le_trans hc₀.le
        (le_max_left _ _))
    linarith
  -- the fixed point at the density of the active constraints
  obtain ⟨g, hg1, hgfix, -⟩ := exists_tiltedFieldOperator_fixedPoint (μ := gaussianReal 0 1)
    (ν := gaussianReal 0 1) (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (by fun_prop)
    hu.abs_le hu.measurable_fst hu.continuous_snd hα'0 h4'
  have hγb : ∀ y, |γ y| ≤ α * D := fun y => by
    rw [hγfix y]; exact abs_tiltedFieldOperator_le hα0 hu.abs_le _ y
  have hgb : ∀ y, |g y| ≤ α' * D := fun y => by
    rw [hgfix y]; exact abs_tiltedFieldOperator_le hα'0 hu.abs_le _ y
  have hdist : ∀ y, |γ y - g y| ≤ 6 * D * c := fun y => by
    have h := abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density
      (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (by fun_prop) hu.abs_le
      hu.measurable_fst hα'0 h4' (β := α) (γ := ⇑g) (γ' := γ) g.continuous.measurable hγm
      (fun t => (g.norm_coe_le_norm t).trans hg1) (fun t => (hγb t).trans hp1) hgfix hγfix y
    rw [abs_sub_comm]
    refine h.trans ?_
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hV := hu.toFieldOn (M := M) c K
  have hB : ∀ S : Fin M → ℝ, (VK[c, u, K] : (Fin M → ℝ) → ℝ) S ≤ |c| * (K.card : ℝ) ^ 2 * D / 2 :=
    fun S => hV.le S
  have hone := integral_integral_nuBg_fin_one ρ (VK[c, u, K]) (t := t) (q := q) (φ := φ)
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
  have hKα : c * K.card ≤ α := by
    rw [hαc]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hKM) hc0.le
  have h5 := H' hexch hstd hint v hα' hc₀α' (ρ := ρ) (t := t) (q := q) (φ := φ) ht hq
    g.continuous.measurable hgfix y
  rw [← hc] at h5
  have h6 := integral_integral_sq_empiricalFieldBg_le_add_of_abs_sub_le hu.measurable_uncurry
    hu.abs_le hc0.le hKα hα'c.ge hγb hgb hdist (ρ := ρ) hV.measurable hB
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    t q φ y
  rw [hone ∅ φ (fun p a => Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2)]
  rw [hone ∅ φ (fun p a => Aemp[c, u, g, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2)] at h5
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
      fun z => bgEff[M, VK[c, u, K], q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by
    rw [hr]; exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  rw [← hr] at h5 ⊢
  have hKc' : (Kc + 24 * D) / ((N : ℝ) + 1) = (Kc + 24 * D) * c := by rw [hc]; ring
  have hKc'' : Kc / ((N : ℝ) + 1) = Kc * c := by rw [hc]; ring
  rw [hKc'']  at h5
  rw [hKc']
  generalize 𝔼Bg⟨Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ,
    VK[c, u, K], ∅, t, q, φ, φ, (smartPathDisorder Pold v).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)] = X at h6 ⊢
  have hα'D : α' * D ≤ α * D := mul_le_mul_of_nonneg_right hα'α hD
  have hA : L * (α' * D) ^ 2 * r ≤ L * (α * D) ^ 2 * r := by
    have : (α' * D) ^ 2 ≤ (α * D) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hα'0 hD) hα'D 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hL) hr0
  have hB : (2 * (α * D) + 2 * (α' * D)) * (6 * D * c) ≤ 24 * D * c := by
    have h1 : 0 ≤ D * c := mul_nonneg hD hc0.le
    have h2 : 2 * (α * D) + 2 * (α' * D) ≤ 4 := by linarith
    nlinarith
  linarith

/-- **Theorem 5.4.3 (5.50) at the density of all the constraints, smart path.** The case `φ = 0`,
`ρ` the counting measure of `exists_integral_integral_sq_empiricalFieldBg_le_density`: there are
universal constants `c₀, L` such that, for a two-body potential `u` with the bound `D`, there is a
constant `K_D` with the following property. Let `K` be the set of active constraints (the book's
`M - 3`; only `M ≤ |K| + 3` is used), `α = M / N` the density of all the constraints (the
repository's `N + 1` is the book's `N`), `c₀ α D ≤ 1` (5.49), `t, q ∈ [0, 1]`, and `γ` the fixed
point of Lemma 5.4.2 at the density `α`. Then for all `y`
`E⟨(N⁻¹ ∑_{k∈K} u(S_{k,t}, y) - γ(y))²⟩_{t,~} ≤ L (αD)² E⟨(R₁₂ - q)²⟩_{t,~} + K_D / N`,
the averages being those of the energy `N⁻¹ ∑_{k₁<k₂ ∈ K} u(S_{k₁,t}, S_{k₂,t})`. -/
theorem exists_integral_integral_sq_empiricalField_le_density :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      (∀ x y, u x y = u y x) → ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {K : Finset (Fin M)}
      {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → Pold.map (fun g l => g (π l)) = Pold) →
      (∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {α : ℝ},
      α = M / ((N : ℝ) + 1) → M ≤ K.card + 3 → c₀ * (α * D) ≤ 1 → ∀ {t q : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) → ∀ y : ℝ,
      𝔼⟨Aemp[(1 / ((N : ℝ) + 1)), u, γ, K, y, smartPathField t ω x] ^ 2⟩[ω, x;
        VK[(1 / ((N : ℝ) + 1)), u, K], t, smartPathDisorder Pold v] ≤
        L * (α * D) ^ 2 * 𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[(1 / ((N : ℝ) + 1)), u, K], t,
          smartPathDisorder Pold v] + Kc / ((N : ℝ) + 1) := by
  obtain ⟨c₀, L, hc₀, hL, H⟩ := exists_integral_integral_sq_empiricalFieldBg_le_density
  refine ⟨c₀, L, hc₀, hL, fun {u w w₁ D} hu hsymm => ?_⟩
  obtain ⟨Kc, hKc, H'⟩ := H hu hsymm
  refine ⟨Kc, hKc, fun {N M K Pold _} hexch hstd hint v {α} hα hM hαD {t q} ht hq {γ} hγm hγfix y =>
    ?_⟩
  have h := H' hexch hstd hint v hα hM hαD (ρ := Measure.count) (t := t) (q := q) (φ := 0) ht hq
    hγm hγfix y
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hc] at h ⊢
  have hL' : 𝔼⟨Aemp[c, u, γ, K, y, smartPathField t ω x] ^ 2⟩[ω, x; VK[c, u, K], t,
        smartPathDisorder Pold v] =
      𝔼νBg⟨Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q 0 0 p.1 p.2 (σ 0)] ^ 2⟩[p, σ;
        Measure.count, Fin 1, VK[c, u, K], ∅, t, q, 0, 0,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] :=
    integral_integral_smartPath_eq_bg_count (VK[c, u, K]) t q
      (fun S => Aemp[c, u, γ, K, y, S] ^ 2) (smartPathDisorder Pold v)
  have hR : 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; Measure.count, Fin 2,
        fun z => bgEff[M, VK[c, u, K], q, 0, z], t,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[c, u, K], t, smartPathDisorder Pold v] :=
    integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle (ρ := Measure.count)
      (VK[c, u, K]) q t (fun ω τ => R₁₂[N, τ, q] ^ 2) (smartPathDisorder Pold v)
  rw [hL']
  exact h.trans_eq (congrArg (fun x => L * (α * D) ^ 2 * x + Kc / ((N : ℝ) + 1)) hR)

end SpinGlasses
