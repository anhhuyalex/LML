/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.Absorption
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityEndpoint
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldDeleted
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldEnergyNotation
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointEndpoint
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.GaussianCoord
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPoint
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry

/-!
# Theorem 5.4.3: the empirical field concentrates around the fixed point

Talagrand, *Spin Glasses* Vol. I, Section 5.4, Theorem 5.4.3 (5.50). For the constraints `K` active
at density `α = |K| / N` and the fixed point `γ` of Lemma 5.4.2 at density `α`, the empirical field
`A(y) = N⁻¹ ∑_{k ∈ K} u(S_k, y) - γ(y)` satisfies
`E⟨A(y)²⟩_{t,~} ≤ L (αD)² E⟨(R₁₂ - q)²⟩_{t,~} + K_D / N`.

The theorem is proved for the *extended deleted system*: the fields are
`Y_k = cos φ S_{k,t} + sin φ θ_k`, `θ_k = √q z_k + √(1 - q) ξ̂_k`, for any real background angle `φ`
and any finite nonzero spin law `ρ`, with constants independent of `φ` and `ρ`
(`exists_integral_integral_sq_empiricalFieldBg_le`). The statement for the smart path
(`exists_integral_integral_sq_empiricalField_le`) is its case `φ = 0`, `ρ` the counting measure.

The proof assembles the steps proved elsewhere, all for the extended system:

* (a), (5.52)--(5.53), `FieldFixedPointSymmetry`: symmetry over the active constraints reduces the
  second moment to the cavity term `E⟨(α u(Y_{k₀}, y) - γ(y)) A_*(y)⟩`;
* the deleted system, `FieldDeleted`: `A_*` is compared with `A`;
* (b)+(c), `CavityEndpoint`: the first interpolation moves this term to the decoupled endpoint;
* (d), `FieldFixedPointEndpoint`: the endpoint is small, by the fixed point equation;
* `exists_sq_empiricalFieldBg_le_sqrt_add_mul`: these steps give (5.63) for one `y`;
* (e), `ciSup_le_of_le_sqrt_add_mul_ciSup`: the supremum over `y` is absorbed, (5.63)--(5.66).

The theorem is stated for the density `α = |K| / (N + 1)` of the active constraints. The change to
the density `M / N` of all the constraints is a corollary through
`abs_sub_le_two_mul_of_tiltedFieldOperator_fixedPoint_density`.

* `SpinGlasses.exists_integral_integral_sq_empiricalFieldBg_le`: Theorem 5.4.3, extended system;
* `SpinGlasses.exists_integral_integral_sq_empiricalField_le`: Theorem 5.4.3, smart path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.FieldEnergyNotation

namespace SpinGlasses

/-- **The smart path is the extended system at `φ = 0` with the counting measure.** The expected
smart-path Gibbs average of an observable `F` of the fields `S_{k,t}` is the one-replica average
over the extended Gibbs law of the cavity without removed constraints, background angle `0` and
spin law the counting measure: the extra layer `ξ̂` of the extended state does not enter the energy
(`cavityFieldEnergy_eq_bg`). -/
theorem integral_integral_smartPath_eq_bg_count {N M : ℕ} (V : (Fin M → ℝ) → ℝ) (t q : ℝ)
    (F : (Fin M → ℝ) → ℝ) (P : Measure (SmartPathDisorder N M)) [IsProbabilityMeasure P] :
    𝔼⟨F (smartPathField t ω x)⟩[ω, x; V, t, P] =
      𝔼νBg⟨F (cavityFieldVecBg ∅ t q 0 0 p.1 p.2 (σ 0))⟩[p, σ; Measure.count, Fin 1, V, ∅,
        t, q, 0, 0, P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] :=
  (integral_integral_smartPath_eq_cavityBg V t q F P).trans
    (integral_integral_nuBg_fin_one Measure.count V ∅ t q 0 0
      (fun p a => F (cavityFieldVecBg ∅ t q 0 0 p.1 p.2 a)) _).symm

/-- **From the extended system to the smart path.** A bound for the second moment of an observable
`F` of the fields and the overlap in the extended deleted system (`φ = 0`, `ρ` the counting
measure) gives the same bound for the smart path:
`E⟨F(S_{·,t})⟩_{t,~} ≤ A E⟨(R₁₂ - q)²⟩_{t,~} + b`. -/
theorem integral_integral_smartPath_le_of_bg_le {N M : ℕ} (V : (Fin M → ℝ) → ℝ) (t q : ℝ)
    (F : (Fin M → ℝ) → ℝ) (P : Measure (SmartPathDisorder N M)) [IsProbabilityMeasure P]
    {A b : ℝ}
    (h : 𝔼νBg⟨F (cavityFieldVecBg ∅ t q 0 0 p.1 p.2 (σ 0))⟩[p, σ; Measure.count, Fin 1, V, ∅,
        t, q, 0, 0, P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] ≤
      A * 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; Measure.count, Fin 2,
        fun z => bgEff[M, V, q, 0, z], t, P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] +
        b) :
    𝔼⟨F (smartPathField t ω x)⟩[ω, x; V, t, P] ≤
      A * 𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; V, t, P] + b := by
  rw [integral_integral_smartPath_eq_bg_count V t q F P]
  exact h.trans_eq (congrArg (fun x => A * x + b)
    (integral_integral_pi_tilted_smartPathFieldEnergy_zero_angle (ρ := Measure.count) V q t
      (fun ω τ => R₁₂[N, τ, q] ^ 2) P))

/-- **The arithmetic of (5.63).** The symmetry step `hA`, the first interpolation `hT`, the two
comparisons `hE₂`, `hE₁` of the deleted system and the endpoint bound `hT'` give a bound of the
second moment `A` by `√(A + κ)` and by `A + S`, with the error `κ = (12 D + 2 C₁) c`. -/
theorem le_sqrt_add_mul_of_cavity_steps {A S E₁ E₂ T T' r c p D C₁ C₂ : ℝ} (hc : 0 ≤ c)
    (hD : 0 ≤ D) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hA : A ≤ T + 2 * p * (c * D)) (hT : |T - T'| ≤ C₁ * p * (√E₁ * √r + c * (2 * p)))
    (hE₂ : E₂ ≤ 2 * E₁) (hE₁ : E₁ ≤ A + 5 * D * c)
    (hT' : |T'| ≤ C₂ * p * (E₂ + 2 * (S + 5 * D * c))) :
    A ≤ (12 * D + 2 * C₁) * c + C₁ * p * √(A + (12 * D + 2 * C₁) * c) * √r +
      2 * C₂ * p * (A + S + (12 * D + 2 * C₁) * c) := by
  have hDc : 0 ≤ D * c := mul_nonneg hD hc
  have hCc : 0 ≤ C₁ * c := mul_nonneg hC₁ hc
  have h1 : p * (D * c) ≤ D * c := mul_le_of_le_one_left hDc hp1
  have h2 : p * (p * (C₁ * c)) ≤ C₁ * c :=
    (mul_le_of_le_one_left (mul_nonneg hp0 hCc) hp1).trans (mul_le_of_le_one_left hCc hp1)
  have h3 : C₁ * p * (√E₁ * √r) ≤ C₁ * p * (√(A + (12 * D + 2 * C₁) * c) * √r) := by
    gcongr
    linarith only [hE₁, hDc, hCc]
  have h4 : C₂ * p * (E₂ + 2 * (S + 5 * D * c)) ≤
      C₂ * p * (2 * (A + S + (12 * D + 2 * C₁) * c)) := by
    gcongr
    linarith only [hE₁, hE₂, hDc, hCc]
  linarith only [hA, (abs_le.1 hT).2, (abs_le.1 hT').2, h1, h2, h3, h4, hDc]

/-- **One step of the absorption, (5.63).** There are universal constants `C₁, C₂` such that, under
the hypotheses of Theorem 5.4.3 and `α D ≤ 1/4`, the second moment
`a(y) = E⟨(N⁻¹ ∑_{k∈K} u(Y_k, y) - γ(y))²⟩` in the extended deleted system satisfies, for every
upper bound `S` of `a` and `κ = (12 D + 2 C₁) c`, `c = 1 / N`,
`a(y) ≤ κ + C₁ α D √(a(y) + κ) √E⟨(R₁₂ - q)²⟩ + 2 C₂ α D (a(y) + S + κ)`. -/
theorem exists_sq_empiricalFieldBg_le_sqrt_add_mul :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotential u w w₁ D → (∀ x y, u x y = u y x) → ∀ {K : Finset (Fin M)}, K.Nonempty →
      ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → Pold.map (fun g l => g (π l)) = Pold) →
      (∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {c α : ℝ},
      c = 1 / ((N : ℝ) + 1) → α = c * K.card → α * D ≤ 1 / 4 →
      ∀ {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t q φ : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) → ∀ {S : ℝ},
      (∀ y, 𝔼Bg⟨Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ,
        VK[c, u, K], ∅, t, q, φ, φ,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] ≤ S) →
      ∀ y, 𝔼Bg⟨Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ,
          VK[c, u, K], ∅, t, q, φ, φ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] ≤
        (12 * D + 2 * C₁) * c + C₁ * (α * D) *
          √(𝔼Bg⟨Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ,
            VK[c, u, K], ∅, t, q, φ, φ,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] +
            (12 * D + 2 * C₁) * c) *
          √(𝔼νBg⟨Rov[N, (fun r => (σ r).1.1), q] ^ 2⟩[p, σ; ρ, Fin 2, VK[c, u, K], ∅, t, q, φ, φ,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) +
        2 * C₂ * (α * D) *
          (𝔼Bg⟨Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ,
            VK[c, u, K], ∅, t, q, φ, φ,
            (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] + S +
            (12 * D + 2 * C₁) * c) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_abs_sub_cavity_endpoint_le
  obtain ⟨C₂, hC₂, h₂⟩ := exists_abs_cavity_endpoint_le
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro N M u w w₁ D hu hsymm K hK Pold _ hexch hstd hint v c α hc hα hαD ρ _ _ t q φ ht hq γ hγfix
    S hS y
  obtain ⟨k₀, hk₀⟩ := hK
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hp1 : α * D ≤ 1 := hαD.trans (by norm_num)
  have hγb : ∀ y, |γ y| ≤ α * D := fun y => by
    rw [hγfix y]; exact abs_tiltedFieldOperator_le hα0 hu.abs_le _ y
  have hV := hu.toFieldOn (M := M) c K
  have h2 (y : ℝ) := sq_empiricalField_deleted_le_two_mul hu hk₀ hc hα hαD hγb (ρ := ρ)
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) t q φ y
  have h5 (y : ℝ) := sq_empiricalField_deleted_le_add hu hk₀ hc hα hp1 hγb hV.measurable hV.le
    (ρ := ρ) (P := (smartPathDisorder Pold v).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)) t q φ y
  exact le_sqrt_add_mul_of_cavity_steps hc0 hu.D_nonneg hC₁ hC₂ (mul_nonneg hα0 hu.D_nonneg) hp1
    (sq_empiricalField_le_cavity_term hu hk₀ hexch v hc hα hγb (ρ := ρ) t q φ y)
    (h₁ hu hk₀ (hstd k₀ hk₀) hint v hc hα hp1 hγb (ρ := ρ) ht hq φ y) (h2 y) (h5 y)
    (h₂ hu hsymm hk₀ (Pold := Pold) v hc hα hp1 hγfix (ρ := ρ) t φ y fun y' =>
      (h2 y').trans (mul_le_mul_of_nonneg_left ((h5 y').trans (add_le_add_left (hS y') _))
        zero_le_two))

/-- **Theorem 5.4.3 (5.50) for the extended deleted system.** There are universal constants
`c₀, L` such that, for a two-body potential `u` with the bound `D`, there is a constant `K_D` with
the following property. For any set `K` of active constraints (the book's `M - 3`), density
`α = |K| / N` (the repository's `N + 1` is the book's `N`), `c₀ α D ≤ 1` (5.49), any finite
nonzero spin law `ρ`, any `t, q ∈ [0, 1]`, any background angle `φ`, and `γ` the fixed point of
Lemma 5.4.2 at density `α`, for all `y` the average over the extended Gibbs law of the deleted
system (energy `N⁻¹ ∑_{k₁<k₂ ∈ K} u(Y_{k₁}, Y_{k₂})`, fields `Y_k = cos φ S_{k,t} + sin φ θ_k`)
satisfies
`E⟨(N⁻¹ ∑_{k∈K} u(Y_k, y) - γ(y))²⟩ ≤ L (αD)² E⟨(R₁₂ - q)²⟩ + K_D / N`,
where the overlap is that of the smart-path Gibbs law of the effective energy of the fields (the
spin marginal of the extended system). The constraints outside `K` are present in the state and the
disorder but inactive. Book hypotheses: exchangeable rows, standard Gaussian coordinates of the
active rows, `c₀ α D ≤ 1`, the fixed point equation and the symmetry of `u`; the measurability
of `γ` is the one technical hypothesis. -/
theorem exists_integral_integral_sq_empiricalFieldBg_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      (∀ x y, u x y = u y x) → ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {K : Finset (Fin M)}
      {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → Pold.map (fun g l => g (π l)) = Pold) →
      (∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * (α * D) ≤ 1 →
      ∀ {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t q φ : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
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
  obtain ⟨Cb, Cd, hCb0, hCd0, hstep⟩ := exists_sq_empiricalFieldBg_le_sqrt_add_mul
  refine ⟨max 4 (32 * Cd), 3 * Cb ^ 2, lt_max_of_lt_left (by norm_num), by positivity,
    fun {u w w₁ D} hu hsymm => ⟨2 * (12 * D + 2 * Cb), ?_, ?_⟩⟩
  · exact mul_nonneg zero_le_two (by linarith only [hu.D_nonneg, hCb0])
  intro N M K Pold _ hexch hstd hint v α hα hαD ρ _ _ t q φ ht hq γ hγfix y
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hc]
  have hα' : α = c * K.card := by rw [hα, hc]; ring
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hα0 : 0 ≤ α := by rw [hα']; positivity
  have hD : 0 ≤ D := hu.D_nonneg
  have hp0 : 0 ≤ α * D := mul_nonneg hα0 hD
  have hγb : ∀ y, |γ y| ≤ α * D := fun y => by
    rw [hγfix y]; exact abs_tiltedFieldOperator_le hα0 hu.abs_le _ y
  have hV := hu.toFieldOn (M := M) c K
  -- the one-replica average is the average of the extended Gibbs law, and the overlap is that of
  -- the effective smart-path system
  rw [integral_integral_nuBg_fin_one ρ (VK[c, u, K]) ∅ t q φ φ
    fun p a => Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2,
    ← integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin hV.measurable hV.le ∅ t q φ
      _ fun τ : Fin 2 → PerceptronSpin N => (Rov[N, τ, q]) ^ 2]
  have hr0 : 0 ≤ 𝔼νBg⟨Rov[N, (fun r => (σ r).1.1), q] ^ 2⟩[p, σ; ρ, Fin 2, VK[c, u, K], ∅, t, q, φ,
      φ, (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] :=
    integral_nonneg fun p => integral_nonneg fun σ => sq_nonneg _
  have hKc : 2 * (12 * D + 2 * Cb) / ((N : ℝ) + 1) = 2 * ((12 * D + 2 * Cb) * c) := by
    rw [hc]; ring
  rcases K.eq_empty_or_nonempty with rfl | hK
  · have hα1 : α = 0 := by rw [hα']; simp
    have hγ0 : ∀ y, γ y = 0 := fun y => abs_nonpos_iff.1 (by simpa [hα1] using hγb y)
    refine le_trans (le_of_eq (by simp [hγ0])) (add_nonneg (mul_nonneg (by positivity) hr0) ?_)
    rw [hKc]
    positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, ∀ y, a y =
      𝔼Bg⟨Aemp[c, u, γ, K, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ, VK[c, u, K], ∅,
        t, q, φ, φ, (smartPathDisorder Pold v).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := ⟨_, fun _ => rfl⟩
  have hsq (y : ℝ) : 0 ≤ a y ∧ a y ≤ (2 * (α * D)) ^ 2 := by
    rw [ha]
    exact integral_integral_sq_le_of_abs_le fun p a =>
      abs_empiricalField_le hu.abs_le hc0 hα'.ge hγb _ y
  have hab : BddAbove (Set.range a) := ⟨_, Set.forall_mem_range.2 fun y => (hsq y).2⟩
  have hone := hstep hu hsymm hK hexch hstd hint v hc hα'
    (by linarith only [hαD, mul_le_mul_of_nonneg_right (le_max_left 4 (32 * Cd)) hp0]) (ρ := ρ)
    (φ := φ) ht hq hγfix (S := ⨆ y, a y) fun y => (ha y).symm.trans_le (le_ciSup hab y)
  simp only [← ha] at hone ⊢
  rw [hKc]
  exact (le_ciSup hab y).trans ((ciSup_le_of_le_sqrt_add_mul_ciSup (fun y => (hsq y).1) hab
    (by positivity) hr0
    (by linarith only [hαD, mul_le_mul_of_nonneg_right (le_max_right 4 (32 * Cd)) hp0])
    hone).trans_eq (by ring))

/-- **Theorem 5.4.3 (5.50) for the smart path.** The case `φ = 0`, `ρ` the counting measure of
`exists_integral_integral_sq_empiricalFieldBg_le`: there are universal constants `c₀, L` such that,
for a two-body potential `u` with the bound `D`, there is a constant `K_D` with the following
property. For any set `K` of active constraints (the book's `M - 3`), density `α = |K| / N` (the
repository's `N + 1` is the book's `N`), `c₀ α D ≤ 1` (5.49), any `t, q ∈ [0, 1]`, and `γ` the
fixed point of Lemma 5.4.2 at density `α`, for all `y`
`E⟨(N⁻¹ ∑_{k∈K} u(S_{k,t}, y) - γ(y))²⟩_{t,~} ≤ L (αD)² E⟨(R₁₂ - q)²⟩_{t,~} + K_D / N`.
The averages are for the energy `N⁻¹ ∑_{k₁<k₂ ∈ K} u(S_{k₁,t}, S_{k₂,t})`; the constraints outside
`K` are present in the state and the disorder but inactive. -/
theorem exists_integral_integral_sq_empiricalField_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      (∀ x y, u x y = u y x) → ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {K : Finset (Fin M)}
      {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold],
      (∀ π : Equiv.Perm (Fin M), (∀ k ∈ K, π k ∈ K) → Pold.map (fun g l => g (π l)) = Pold) →
      (∀ k ∈ K, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
        (fun g τ => update g k (update (g k) i τ))) →
      (∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold) → ∀ (v : ℝ≥0) {α : ℝ},
      α = K.card / ((N : ℝ) + 1) → c₀ * (α * D) ≤ 1 → ∀ {t q : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) → ∀ y : ℝ,
      𝔼⟨Aemp[(1 / ((N : ℝ) + 1)), u, γ, K, y, smartPathField t ω x] ^ 2⟩[ω, x;
        VK[(1 / ((N : ℝ) + 1)), u, K], t, smartPathDisorder Pold v] ≤
        L * (α * D) ^ 2 * 𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[(1 / ((N : ℝ) + 1)), u, K], t,
          smartPathDisorder Pold v] + Kc / ((N : ℝ) + 1) := by
  obtain ⟨c₀, L, hc₀, hL, H⟩ := exists_integral_integral_sq_empiricalFieldBg_le
  refine ⟨c₀, L, hc₀, hL, fun {u w w₁ D} hu hsymm => ?_⟩
  obtain ⟨Kc, hKc, H'⟩ := H hu hsymm
  refine ⟨Kc, hKc, fun {N M K Pold _} hexch hstd hint v {α} hα hαD {t q} ht hq {γ} hγfix y =>
    ?_⟩
  have h := H' hexch hstd hint v hα hαD (ρ := Measure.count) (t := t) (q := q) (φ := 0) ht hq
    hγfix y
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hc] at h ⊢
  exact integral_integral_smartPath_le_of_bg_le (VK[c, u, K]) t q
    (fun S => Aemp[c, u, γ, K, y, S] ^ 2) (smartPathDisorder Pold v) h

end SpinGlasses
