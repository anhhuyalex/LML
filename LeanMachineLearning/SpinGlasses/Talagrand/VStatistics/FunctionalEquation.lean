/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiUnique
public import LeanMachineLearning.ForMathlib.Order.ConditionallyCompleteLattice.Absorption
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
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
        t, q, 0, 0, P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := by
  have hE : ∀ p : SmartPathDisorder N M × (Fin M → ℝ),
      cavityFieldEnergyBg V ∅ t q 0 0 p.1 p.2 = cavityFieldEnergy V ∅ t q 0 p.1 p.2 := fun p =>
    funext fun x => (cavityFieldEnergy_eq_bg _ _ t q 0 p.1 p.2 x).symm
  have hF : ∀ (p : SmartPathDisorder N M × (Fin M → ℝ)) (a : SmartPathState N M × (Fin M → ℝ)),
      cavityFieldVecBg (∅ : Finset (Fin M)) t q 0 0 p.1 p.2 a = smartPathField t p.1 a.1 :=
    fun p a => funext fun k =>
    (congrFun (cavityFieldVec_eq_bg ∅ t q 0 p.1 p.2 a).symm k).trans
      (congrFun (cavityFieldVec_zero ∅ t q p.1 p.2 a) k)
  have h0 := integral_integral_pi_tilted_cavityFieldEnergy_zero_eq (R := Fin 1) V
    ∅ t q (P := P) (fun ω a => F (smartPathField t ω (a 0)))
  refine (integral_congr_ae (ae_of_all _ fun ω => (integral_pi_unique _
    (fun x : SmartPathState N M => F (smartPathField t ω x))).symm)).trans
    (h0.symm.trans ?_)
  simp only [hE, hF]
  rfl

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

/-- **One replica.** The quenched average over the one-replica product of the extended Gibbs laws
of `cavityFieldEnergyBg` is the quenched average over the extended Gibbs law itself. -/
theorem integral_integral_nuBg_fin_one {N M : ℕ} (ρ : Measure (PerceptronSpin N))
    (V : (Fin M → ℝ) → ℝ) (J : Finset (Fin M)) (t q φ ψ : ℝ)
    (G : SmartPathDisorder N M × (Fin M → ℝ) → SmartPathState N M × (Fin M → ℝ) → ℝ)
    (P : Measure (SmartPathDisorder N M × (Fin M → ℝ))) :
    𝔼νBg⟨G p (σ 0)⟩[p, σ; ρ, Fin 1, V, J, t, q, φ, ψ, P] =
      𝔼Bg⟨G p a⟩[p, a; ρ, V, J, t, q, φ, ψ, P] :=
  integral_congr_ae (ae_of_all _ fun p => integral_pi_unique _ (G p))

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
  obtain ⟨Cb, hCb0, hCb⟩ := exists_abs_sub_cavity_endpoint_le
  obtain ⟨Cd, hCd0, hCd⟩ := exists_abs_cavity_endpoint_le
  refine ⟨max 4 (32 * Cd), 3 * Cb ^ 2, lt_max_of_lt_left (by norm_num), by positivity,
    fun {u w w₁ D} hu hsymm => ⟨2 * (12 * D + 2 * Cb), ?_, ?_⟩⟩
  · have := hu.D_nonneg
    positivity
  intro N M K Pold _ hexch hstd hint v α hα hαD ρ _ _ t q φ ht hq γ hγm hγfix y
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
  have hV := hu.toFieldOn (M := M) c K
  have hVm : Measurable (VK[c, u, K] : (Fin M → ℝ) → ℝ) := hV.measurable
  have hB : ∀ S : Fin M → ℝ, (VK[c, u, K] : (Fin M → ℝ) → ℝ) S ≤ |c| * (K.card : ℝ) ^ 2 * D / 2 :=
    fun S => hV.le S
  -- the one-replica average is the average of the extended Gibbs law
  have hone := integral_integral_nuBg_fin_one ρ (VK[c, u, K]) (t := t) (q := q) (φ := φ)
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
  -- the overlap of the extended replicas is the overlap of the effective smart-path system
  have hov : 𝔼νBg⟨Rov[N, (fun r => (σ r).1.1), q] ^ 2⟩[p, σ; ρ, Fin 2, VK[c, u, K], ∅, t, q, φ, φ,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
        fun z => bgEff[M, VK[c, u, K], q, φ, z], t,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] :=
    integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin hVm hB ∅ t q φ _
      fun τ : Fin 2 → PerceptronSpin N => (Rov[N, τ, q]) ^ 2
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
      fun z => bgEff[M, VK[c, u, K], q, φ, z], t,
      (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by
    rw [hr]; exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  rw [hKc, ← hr]
  refine le_trans (le_of_eq (hone ∅ φ (fun p a => Aemp[c, u, γ, K, y,
    cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2))) ?_
  rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · have hα1 : α = 0 := by rw [hα']; simp
    have hγ0 : ∀ y, γ y = 0 := fun y => abs_nonpos_iff.1 (by simpa [hα1] using hγb y)
    calc _ ≤ (0 : ℝ) := le_of_eq (by simp [hγ0])
      _ ≤ _ := add_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) hr0)
        (mul_nonneg (by positivity) hc0.le)
  have hprob : ∀ p : SmartPathDisorder N M × (Fin M → ℝ), IsProbabilityMeasure
      (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (VK[c, u, K]) ∅ t q φ φ p.1 p.2)) := fun p =>
    isProbabilityMeasure_tilted_cavityFieldEnergyBg (ρ := ρ) hVm hB ∅ t q φ φ p
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, ∀ y', a y' =
      𝔼Bg⟨Aemp[c, u, γ, K, y', cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ,
        VK[c, u, K], ∅, t, q, φ, φ,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] :=
    ⟨_, fun _ => rfl⟩
  have hsq' := fun y' => integral_integral_sq_le_of_abs_le
    (ν := fun p : SmartPathDisorder N M × (Fin M → ℝ) => ((smartBase[ρ, M]).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (VK[c, u, K]) ∅ t q φ φ p.1 p.2))
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (F := fun p a => Aemp[c, u, γ, K, y', cavityFieldVecBg ∅ t q φ φ p.1 p.2 a])
    (C := 2 * (α * D)) (fun p a => abs_empiricalField_le hu.abs_le hc0.le hα'.ge hγb _ y')
  have ha0 : ∀ y', 0 ≤ a y' := fun y' => by rw [ha]; exact (hsq' y').1
  have hab : BddAbove (Set.range a) :=
    ⟨(2 * (α * D)) ^ 2, by rintro _ ⟨y', rfl⟩; rw [ha]; exact (hsq' y').2⟩
  obtain ⟨S, hS⟩ : ∃ S, S = ⨆ y', a y' := ⟨_, rfl⟩
  have hle : ∀ y', a y' ≤ S := fun y' => hS ▸ le_ciSup hab y'
  have hκ : 0 ≤ (12 * D + 2 * Cb) * c := by positivity
  have hmain : ∀ x', a x' ≤ (12 * D + 2 * Cb) * c +
      Cb * (α * D) * √(a x' + (12 * D + 2 * Cb) * c) * √r +
      (2 * Cd) * (α * D) * (a x' + (⨆ y', a y') + (12 * D + 2 * Cb) * c) := by
    intro x'
    rw [← hS]
    have e1 := sq_empiricalField_le_cavity_term hu hk₀ hexch v hc hα' hγb (ρ := ρ) t q φ x'
    have e2 := abs_le.1 (hCb hu hk₀ (hstd k₀ hk₀) hint v hc hα' hp1 hγb (ρ := ρ) ht hq φ x')
    rw [hov, ← hr] at e2
    have eA := fun y' => sq_empiricalField_deleted_le_two_mul hu hk₀ hc hα' hp4 hγb
      (ρ := ρ) (P := (smartPathDisorder Pold v).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) t q φ y'
    have eB := fun y' => sq_empiricalField_deleted_le_add hu hk₀ hc hα' hp1 hγb hVm hB
      (ρ := ρ) (P := (smartPathDisorder Pold v).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) t q φ y'
    have e3 := abs_le.1 (hCd hu hsymm hk₀ (Pold := Pold) v hc hα' hp1 hγm hγfix (ρ := ρ) t φ x'
      (Sb := 2 * (S + 5 * D * c)) fun y' => by
        have := eA y'
        have := eB y'
        have := ha y'
        have := hle y'
        linarith)
    have hsq : √(𝔼Bg⟨Aemp[c, u, γ, K.erase k₀, x', cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[
        p, a; ρ, VK[c, u, K], ∅, t, q, φ, φ,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) ≤
        √(a x' + (12 * D + 2 * Cb) * c) :=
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
    have hk3 : Cb * (α * D) * (√(𝔼Bg⟨Aemp[c, u, γ, K.erase k₀, x',
          cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ, VK[c, u, K], ∅, t, q, φ, φ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
          √r) ≤
        Cb * (α * D) * (√(a x' + (12 * D + 2 * Cb) * c) * √r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)) hCbp
    have hk4 : Cd * (α * D) * (𝔼Bg⟨Aemp[c, u, γ, K.erase k₀, x',
          cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ, VK[c, u, K.erase k₀], ∅, t, q, φ, φ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] +
          2 * (S + 5 * D * c)) ≤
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
      t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ}, Measurable γ →
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) → ∀ y : ℝ,
      𝔼⟨Aemp[(1 / ((N : ℝ) + 1)), u, γ, K, y, smartPathField t ω x] ^ 2⟩[ω, x;
        VK[(1 / ((N : ℝ) + 1)), u, K], t, smartPathDisorder Pold v] ≤
        L * (α * D) ^ 2 * 𝔼₂⟨R₁₂[N, τ, q] ^ 2⟩[ω, τ; VK[(1 / ((N : ℝ) + 1)), u, K], t,
          smartPathDisorder Pold v] + Kc / ((N : ℝ) + 1) := by
  obtain ⟨c₀, L, hc₀, hL, H⟩ := exists_integral_integral_sq_empiricalFieldBg_le
  refine ⟨c₀, L, hc₀, hL, fun {u w w₁ D} hu hsymm => ?_⟩
  obtain ⟨Kc, hKc, H'⟩ := H hu hsymm
  refine ⟨Kc, hKc, fun {N M K Pold _} hexch hstd hint v {α} hα hαD {t q} ht hq {γ} hγm hγfix y =>
    ?_⟩
  have h := H' hexch hstd hint v hα hαD (ρ := Measure.count) (t := t) (q := q) (φ := 0) ht hq hγm
    hγfix y
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / ((N : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hc] at h ⊢
  exact integral_integral_smartPath_le_of_bg_le (VK[c, u, K]) t q
    (fun S => Aemp[c, u, γ, K, y, S] ^ 2) (smartPathDisorder Pold v) h

end SpinGlasses
