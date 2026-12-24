/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.Tilted.TiltedMeanFluctuation
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CurvatureConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.PressureFluctuation

/-!
# Corollary 4.5.3 and Propositions 4.5.4–4.5.5: fluctuations of overlaps under `G*`

Talagrand, *Spin Glasses*, Section 4.5, (4.130)–(4.133), Corollary 4.5.3 (4.141) and Propositions
4.5.4 (4.142) and 4.5.5 (4.143). Let `G*` be the restriction of the Hopfield law `exp ψ` to a
compact set `B` of positive volume inside the ball of radius `R`, and `g` a continuous observable
with `|g| ≤ M` on `B`. Suppose that, off an event of probability `≤ K₀ e^{-N/K₀}`, every tilt
`ψ + λ N g` with `0 ≤ λ ≤ λ₀` satisfies Maurey's moment bound (4.129) for `g`. Then
`E (⟨g⟩* - E ⟨g⟩*)^(2k) ≤ √(K k / N)^k` and `E ⟨(g - E ⟨g⟩*)^(2k)⟩* ≤ √(K k / N)^k`.

The proof has two parts.
* The pressure `φ(λ) = N⁻¹ log ∫ exp (λ N g) dG*` has the fluctuations (4.134) of Lemma 4.5.1,
  because it is the difference of two pressures of that lemma
  (`integral_cgf_restricted_sub_pow_le`).
* The rest holds for any random measure
  (`ForMathlib/Probability/Moments/Tilted/TiltedMeanFluctuation.lean`). The curvature of `φ` is the
  tilted variance, bounded on the event by (4.129) and everywhere by `4 N M²`, which gives (4.133),
  and Lemma 4.5.2 bounds the fluctuations of `φ'(0) = ⟨g⟩*`
  (`ProbabilityTheory.integral_mean_sub_pow_le_sqrt_pow`). The moment of `g` around `E ⟨g⟩*` splits
  into the Gibbs fluctuation, which is (4.129) at `λ = 0` on the event, and the disorder fluctuation
  (`ProbabilityTheory.integral_integral_sub_pow_le_sqrt_pow`).

The curvature event comes from Theorem 4.2.2 on the ball (4.125)
(`exists_const_measureReal_not_maurey_closedBall_sqrt_le`), which covers the tilts
`t N U_{1,1} + ⟪u, z⟫`, hence both `g = U_{1,1}` and `g = z_j`.

* `SpinGlasses.integral_cgf_restricted_sub_pow_le`: (4.134) for the pressure of a tilt.
* `SpinGlasses.exists_const_integral_tiltedMean_sub_pow_le_of_maurey`: the generic statement.
* `SpinGlasses.exists_const_integral_tiltedMean_offPivotSq_sub_pow_le`: Corollary 4.5.3 and
  Proposition 4.5.4 (`g = U_{1,1} = ∑_{k ≠ k₀} z_k²`).
* `SpinGlasses.exists_const_integral_tiltedMean_coord_sub_pow_le`: Proposition 4.5.5 (`g = z_j`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v w x

/-- The energy `∑ i, ∑ r, log cosh (β ⟪η_i, π r z⟫ + h) - β N ‖z‖² / 2` of replicas `π r z`, for the
sites `ι` and the rows `η_i` of the pattern matrix of the disorder `ω`. -/
scoped notation "hopfieldReplicaEnergy[" ι ", " β ", " h ", " π "; " ζ ", " ω ", " z "]" =>
  ∑ i : ι, ∑ r, Real.log (Real.cosh (β * inner ℝ
    (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ _) (π r z) + h)) -
    β * Fintype.card ι / 2 * ‖z‖ ^ 2

/-- **Fluctuations of the pressure of a tilt, Talagrand (4.134).** Let the pivot column be `1` and
the other entries be independent uniform signs, `B` a compact set of positive measure
in the ball of radius `R`, `π r` contractions and `X` continuous. For the restricted law `ν ω` with
the energy
`∑ i, ∑ r, log cosh (β ⟪η i, π r z⟫ + h) - β N ‖z‖² / 2`, the `2 k`-th centred moment of
`N⁻¹ log ∫ exp (t X) d(ν ω)` is at most `(1024 β² |ρ|² R² k / N) ^ k`: it is the difference of two
pressures of Lemma 4.5.1. -/
theorem integral_cgf_restricted_sub_pow_le {Ω ι κ ρ E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [Fintype ρ] [Nonempty ρ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ₀ : Measure E} [IsFiniteMeasureOnCompacts μ₀] (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    (hN : 0 < Fintype.card ι) (π : ρ → E →L[ℝ] EuclideanSpace ℝ κ) (hπ : ∀ r z, ‖π r z‖ ≤ ‖z‖)
    {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) (h : ℝ) {B : Set E} (hB : IsCompact B) (hB0 : μ₀ B ≠ 0)
    (hBR : B ⊆ closedBall 0 R) {X : E → ℝ} (hX : Continuous X) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ∫ ω, ((Fintype.card ι : ℝ)⁻¹ * cgf X ((μ₀.restrict B).tilted
        fun z => hopfieldReplicaEnergy[ι, β, h, π; ζ, ω, z]) t -
      ∫ ω', (Fintype.card ι : ℝ)⁻¹ * cgf X ((μ₀.restrict B).tilted
        fun z => hopfieldReplicaEnergy[ι, β, h, π; ζ, ω', z]) t ∂P) ^ (2 * k) ∂P ≤
      (1024 * β ^ 2 * (Fintype.card ρ : ℝ) ^ 2 * R ^ 2 * k / Fintype.card ι) ^ k := by
  have : NeZero (μ₀.restrict B) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  let F : ℝ → (ι × κ → ℤˣ) → ℝ := fun t a => (Fintype.card ι : ℝ)⁻¹ * Real.log (∫ z in B, Real.exp
    (∑ i, ∑ r, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun j => ((a (i, j) : ℤ) : ℝ) :
      EuclideanSpace ℝ κ), π r z⟫ + h)) + (-(β * Fintype.card ι / 2 * ‖z‖ ^ 2) + t * X z)) ∂μ₀)
  have hF := fun t => integral_restrictedPressure_sub_integral_pow_le k₀ hpiv hind hlaw hN π hπ
    hβ hR (fun _ => h) hB.isClosed.measurableSet hB0 hBR
    (V₀ := fun z => -(β * Fintype.card ι / 2 * ‖z‖ ^ 2) + t * X z) (by fun_prop) hk
    (F := fun ω => F t fun p => ζ p ω) rfl
  have hint : ∀ ω (t : ℝ), Integrable (fun z => Real.exp
      (hopfieldReplicaEnergy[ι, β, h, π; ζ, ω, z] + t * X z)) (μ₀.restrict B) := fun ω t =>
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact hB
  have hφ : ∀ ω, (Fintype.card ι : ℝ)⁻¹ * cgf X ((μ₀.restrict B).tilted
      fun z => hopfieldReplicaEnergy[ι, β, h, π; ζ, ω, z]) t =
        F t (fun p => ζ p ω) - F 0 (fun p => ζ p ω) := fun ω => by
    rw [cgf_tilted (by simpa using hint ω 0) X t (hint ω t), mul_sub]
    simp only [F, zero_mul, add_zero, ← sub_eq_add_neg, ← add_assoc]
  have hfin : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ fun p => ζ p ω) P :=
    integrable_comp_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  simp only [hφ]
  refine (integral_sub_sub_integral_pow_two_mul_le (hfin (F t)) (hfin (F 0)) (by omega) (hF t).1
    (hF 0).1 (hF t).2 (hF 0).2).trans_eq ?_
  rw [← mul_pow]
  congr 1
  ring

/-- **Overlap fluctuations under `G*` from Maurey's bound (4.129)** (the common proof of
Talagrand's Corollary 4.5.3 and Propositions 4.5.4–4.5.5; the replicas are for Proposition 4.5.6).
Fix a finite nonempty set `ρ` of replicas, `β, R > 0`, `M`, `c₀ > 0`, `λ₀ > 0`, `K₀ > 0`. There is
`K` such that for the pivot disorder, `N ≥ 1`, a finite-dimensional space `E` with a measure `μ₀`
finite on compact sets,
contractions `π r : E → ℝ^M`, the energy
`ψ z = ∑ i, ∑ r, log cosh (β ⟪η i, π r z⟫ + h) - β N ‖z‖² / 2`, a compact set
`B ⊆ closedBall 0 R` with `μ₀ B ≠ 0`, a continuous `g` with `|g| ≤ M` on `B`, and an event `S` of
probability `≤ K₀ e^{-N/K₀}` off which every tilt `ψ + t N g` (`0 ≤ t ≤ λ₀`) of the restricted law
satisfies `∫ (g - ∫ g)^(2k') ≤ 4 (c₀ k' / N)^k'`, the mean `⟨g⟩* = ∫ g dG*` and `g` itself satisfy
`E (⟨g⟩* - E ⟨g⟩*)^(2k) ≤ √(K k / N)^k` and `E ⟨(g - E ⟨g⟩*)^(2k)⟩* ≤ √(K k / N)^k`. -/
theorem exists_const_integral_tiltedMean_sub_pow_le_of_maurey {ρ : Type*} [Fintype ρ] [Nonempty ρ]
    {β h R M c₀ lam₀ K₀ : ℝ}
    (hβ0 : 0 < β) (hRpos : 0 < R) (hc₀ : 0 < c₀) (hlam : 0 < lam₀) (hK₀ : 0 < K₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ι : Type v) (κ : Type w) [Fintype ι] [Fintype κ] (k₀ : κ) (ζ : ι × κ → Ω → ℤˣ)
      (E : Type x) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (μ₀ : Measure E) [IsFiniteMeasureOnCompacts μ₀]
      (π : ρ → E →L[ℝ] EuclideanSpace ℝ κ) (B : Set E) (g : E → ℝ) (S : Set Ω),
      0 < Fintype.card ι → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (∀ r z, ‖π r z‖ ≤ ‖z‖) → IsCompact B → μ₀ B ≠ 0 → B ⊆ closedBall 0 R → Continuous g →
      (∀ z ∈ B, |g z| ≤ M) →
      P.real S ≤ K₀ * Real.exp (-(Fintype.card ι / K₀)) →
      (∀ ω ∉ S, ∀ t ∈ Icc 0 lam₀, ∀ k' : ℕ,
        ∫ z, (g z - ∫ y, g y ∂(μ₀.restrict B).tilted fun z =>
            hopfieldReplicaEnergy[ι, β, h, π; ζ, ω, z] + t * Fintype.card ι * g z) ^ (2 * k')
          ∂(μ₀.restrict B).tilted (fun z =>
            hopfieldReplicaEnergy[ι, β, h, π; ζ, ω, z] + t * Fintype.card ι * g z) ≤
          4 * (c₀ * k' / Fintype.card ι) ^ k') →
      ∀ k : ℕ, 1 ≤ k →
      ∫ ω, (∫ z, g z ∂(μ₀.restrict B).tilted (fun z => hopfieldReplicaEnergy[ι, β, h, π; ζ, ω, z]) -
          ∫ ω', ∫ z, g z ∂(μ₀.restrict B).tilted (fun z => hopfieldReplicaEnergy[ι, β, h, π; ζ, ω',
              z]) ∂P) ^
          (2 * k) ∂P ≤ √(K * k / Fintype.card ι) ^ k ∧
        ∫ ω, ∫ z, (g z -
            ∫ ω', ∫ z, g z ∂(μ₀.restrict B).tilted (fun z => hopfieldReplicaEnergy[ι, β, h, π; ζ,
                ω', z]) ∂P) ^
            (2 * k) ∂(μ₀.restrict B).tilted (fun z => hopfieldReplicaEnergy[ι, β, h, π; ζ, ω, z]) ∂P
                ≤
          √(K * k / Fintype.card ι) ^ k := by
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 4 * c₀ + 4 * M ^ 2 * K₀ ^ 2 := ⟨_, rfl⟩
  have hC₁pos : 0 < C₁ := by rw [hC₁]; positivity
  set c : ℝ := 1024 * β ^ 2 * (Fintype.card ρ : ℝ) ^ 2 * R ^ 2
  set K₁ : ℝ := 2 * (81 * C₁ ^ 2 * c + 16 * M ^ 4 * max 1 K₀ ^ 3) +
    16 * M ^ 4 * c / (lam₀ ^ 4 * C₁ ^ 2)
  have hK₁0 : 0 < K₁ := by positivity
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = 2 * (4 * c₀ * (2 * M) ^ 2 + (2 * M) ^ 4 * max 1 K₀ ^ 3) +
    4 * c₀ * (2 * M) ^ 2 := ⟨_, rfl⟩
  refine ⟨16 * max K₁ K₂, by positivity, fun Ω _ P _ ι κ _ _ k₀ ζ E _ _ _ _ _ μ₀ _ π B g S hN hpiv
    hind hlaw hπ hBc hB0 hBR hgc hgM hS hgood k hk => ?_⟩
  have hNpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hN
  have : NeZero (μ₀.restrict B) := ⟨by rwa [Ne, Measure.restrict_eq_zero]⟩
  -- the energy of an array, and the restricted laws
  let ψ : (ι × κ → ℤˣ) → E → ℝ := fun a z =>
    ∑ i, ∑ r, Real.log (Real.cosh (β * ⟪(WithLp.toLp 2 fun j => ((a (i, j) : ℤ) : ℝ) :
      EuclideanSpace ℝ κ), π r z⟫ + h)) - β * Fintype.card ι / 2 * ‖z‖ ^ 2
  let ν : (ι × κ → ℤˣ) → Measure E := fun a => (μ₀.restrict B).tilted (ψ a)
  have hint0 : ∀ a, Integrable (fun z => Real.exp (ψ a z)) (μ₀.restrict B) := fun a =>
    (by fun_prop : Continuous fun z => Real.exp (ψ a z)).continuousOn.integrableOn_compact hBc
  have hprob : ∀ a, IsProbabilityMeasure (ν a) := fun a => isProbabilityMeasure_tilted (hint0 a)
  have hgB : ∀ a, ∀ᵐ z ∂ν a, |g z| ≤ M := fun a => tilted_absolutelyContinuous _ _
    ((ae_restrict_iff' hBc.isClosed.measurableSet).2 (ae_of_all _ hgM))
  let A : Ω → (ι × κ → ℤˣ) := fun ω p => ζ p ω
  have hfin : ∀ Φ : (ι × κ → ℤˣ) → ℝ, Integrable (fun ω => Φ (A ω)) P :=
    integrable_comp_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  -- (4.129) for the tilts of `ν (A ω)`
  have hgood' : ∀ ω ∉ S, ∀ t ∈ Icc 0 lam₀, ∀ k' : ℕ,
      ∫ z, (g z - ∫ y, g y ∂(ν (A ω)).tilted fun z => t * (Fintype.card ι * g z)) ^ (2 * k')
        ∂(ν (A ω)).tilted (fun z => t * (Fintype.card ι * g z)) ≤
          4 * (c₀ * k' / Fintype.card ι) ^ k' := fun ω hω t ht k' => by
    rw [show (ν (A ω)).tilted (fun z => t * (Fintype.card ι * g z)) = (μ₀.restrict B).tilted
      fun z => ψ (A ω) z + t * Fintype.card ι * g z by
        simp only [mul_assoc]; exact tilted_tilted (hint0 (A ω)) _]
    exact hgood ω hω t ht k'
  have hpress := fun x => integral_cgf_restricted_sub_pow_le k₀ hpiv hind hlaw hN π hπ hβ0 hRpos h
    hBc hB0 hBR (hgc.const_mul (Fintype.card ι : ℝ)) hk x
  have part1 := integral_mean_sub_pow_le_sqrt_pow (P := P) (ν := fun ω => ν (A ω)) hNpos hc₀ hlam
    hK₀ hgc.measurable (fun ω => hgB (A ω))
    (fun t => (hfin fun a => cgf (fun z => Fintype.card ι * g z) (ν a) t).1)
    (fun t => (hfin fun a => ∫ z, g z ∂(ν a).tilted fun z => t * (Fintype.card ι * g z)).1) hS
    (fun ω hω t ht => by simpa [mul_div_assoc] using hgood' ω hω t ht 1) (c := c) (by positivity)
    hC₁ hk (fun x _ => hfin fun a => ((Fintype.card ι : ℝ)⁻¹ *
      cgf (fun z => Fintype.card ι * g z) (ν a) x - ∫ ω', (Fintype.card ι : ℝ)⁻¹ *
        cgf (fun z => Fintype.card ι * g z) (ν (A ω')) x ∂P) ^ (2 * k)) (fun x _ => hpress x)
  refine ⟨part1.trans (by gcongr; linarith only [le_max_left K₁ K₂, hK₁0]), ?_⟩
  exact integral_integral_sub_pow_le_sqrt_pow (P := P) (ν := fun ω => ν (A ω)) hNpos hc₀.le hK₀
    hgc.measurable (fun ω => hgB (A ω)) hk
    (hfin fun a => ∫ z, (g z - ∫ y, g y ∂ν a) ^ (2 * k) ∂ν a)
    (hfin fun a => (∫ z, g z ∂ν a - ∫ ω', ∫ z, g z ∂ν (A ω') ∂P) ^ (2 * k)) hS
    (fun ω hω => by simpa using hgood' ω hω 0 ⟨le_rfl, hlam.le⟩ k) hK₂ part1

/-- **Corollary 4.5.3 (Talagrand (4.141)).** There is `L > 0` such that for `β > 1`, `h ≥ 0` and the
positive root `m = tanh (β m + h)` there is `K` with the following property. Let the pivot column
`k₀` be `1` and the other entries independent uniform signs, `N ≥ 1`, `M ≤ m⁴ N / (L β)`, and let
`G*` be the law `exp (∑ log cosh (β ⟪η_i, z⟫ + h) - β N ‖z‖² / 2)` restricted to the ball
`B = closedBall (m e_{k₀}) (m / (L √β))` of (4.125). Then the mean overlap
`⟨U_{1,1}⟩* = ∫ ∑_{k ≠ k₀} z_k² dG*` satisfies `E (⟨U_{1,1}⟩* - E ⟨U_{1,1}⟩*)^(2k) ≤ √(K k / N)^k`
for every `k ≥ 1`, and (**Proposition 4.5.4**, (4.142)) the overlap itself satisfies
`E ⟨(U_{1,1} - E ⟨U_{1,1}⟩*)^(2k)⟩* ≤ √(K k / N)^k`. -/
theorem exists_const_integral_tiltedMean_offPivotSq_sub_pow_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ β : ℝ, 1 < β → ∀ h m : ℝ, 0 ≤ h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ι : Type v) (κ : Type w) [Fintype ι] [Fintype κ]
      [DecidableEq κ] (k₀ : κ) (ζ : ι × κ → Ω → ℤˣ),
      0 < Fintype.card ι → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ k : ℕ, 1 ≤ k →
      ∫ ω, (∫ z, ∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2
            ∂hopfieldRestrictedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀]; ζ, ω] -
          ∫ ω', ∫ z, ∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2
            ∂hopfieldRestrictedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀]; ζ, ω'] ∂P) ^ (2 * k) ∂P ≤
        √(K * k / Fintype.card ι) ^ k ∧
      ∫ ω, ∫ z, (∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2 -
          ∫ ω', ∫ z, ∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2
            ∂hopfieldRestrictedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀]; ζ, ω'] ∂P) ^ (2 * k)
          ∂hopfieldRestrictedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀]; ζ, ω] ∂P ≤
        √(K * k / Fintype.card ι) ^ k := by
  obtain ⟨L, hL, hcurv⟩ := exists_const_measureReal_not_maurey_closedBall_sqrt_le.{u, v, w}
  refine ⟨L, hL, fun β hβ h m hh hm hroot => ?_⟩
  obtain ⟨κ', hκ', hrest⟩ := hcurv β hβ
  obtain ⟨K₀, hK₀, hprob⟩ := hrest h m hh hm hroot
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  set r : ℝ := m / (L * Real.sqrt β)
  have hrpos : 0 < r := by positivity
  set R : ℝ := m + r
  obtain ⟨K, hK, hgen⟩ :=
    exists_const_integral_tiltedMean_sub_pow_le_of_maurey.{u, v, w, w} (ρ := Unit) (h := h)
    hβ0 (show 0 < R by positivity) (show 0 < 64 * R ^ 2 / κ' by positivity)
    (show 0 < κ' / 2 by positivity) hK₀
  refine ⟨K, hK, fun Ω _ P _ ι κ _ _ _ k₀ ζ hN hpiv hind hlaw hload k hk => ?_⟩
  have hBR : closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r ⊆ closedBall 0 R := by
    simpa [abs_of_pos hm] using closedBall_smul_single_subset_closedBall_zero k₀ m r
  have hlip : ∀ x ∈ closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r,
      ∀ y ∈ closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r,
      |∑ j ∈ Finset.univ.filter (· ≠ k₀), x j ^ 2 - ∑ j ∈ Finset.univ.filter (· ≠ k₀), y j ^ 2| ≤
        2 * R * ‖x - y‖ := fun x hx y hy =>
    abs_sum_filter_ne_sq_sub_le_of_norm_le k₀ (mem_closedBall_zero_iff.1 (hBR hx))
      (mem_closedBall_zero_iff.1 (hBR hy))
  have hbd : ∀ z ∈ closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r,
      |∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2| ≤ R ^ 2 := fun z hz =>
    (abs_sum_filter_ne_sq_le_norm_sq k₀ z).trans
      (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 (hBR hz)) 2)
  obtain ⟨h1, h2⟩ := hgen Ω P ι κ k₀ ζ (EuclideanSpace ℝ κ) volume
    (fun _ => ContinuousLinearMap.id ℝ _) (closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r)
    (fun z => ∑ j ∈ Finset.univ.filter (· ≠ k₀), z j ^ 2) _ hN hpiv hind hlaw
    (fun _ _ => le_rfl) (isCompact_closedBall _ _) (measure_closedBall_pos volume _ hrpos).ne' hBR
    (by fun_prop) hbd (hprob Ω P ι κ k₀ ζ hN hpiv hind hlaw hload) (fun ω hω t ht k' => by
      simp only [Fintype.sum_unique, ContinuousLinearMap.id_apply]
      simp only [Set.mem_ofPred_eq, not_not] at hω
      have h1 := (hω t ht.1 ht.2 0 _ (2 * R) (by positivity) hlip k' _ rfl).2
      simp only [inner_zero_left, add_zero] at h1
      exact h1.trans_eq (by congr 2; ring)) k hk
  simp only [Fintype.sum_unique, ContinuousLinearMap.id_apply] at h1 h2
  exact ⟨h1, h2⟩

/-- **Proposition 4.5.5 (Talagrand (4.143)).** With `L`, `β`, `h`, `m`, the pivot disorder and the
ball `B` of (4.125) as in Corollary 4.5.3, there is `K` such that every coordinate `z_j` satisfies
`E (⟨z_j⟩* - E ⟨z_j⟩*)^(2k) ≤ √(K k / N)^k` and `E ⟨(z_j - E ⟨z_j⟩*)^(2k)⟩* ≤ √(K k / N)^k` for
every `k ≥ 1`. The tilts `ψ + λ N z_j` are the linear tilts `⟪λ N e_j, z⟫` of the curvature
event. -/
theorem exists_const_integral_tiltedMean_coord_sub_pow_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ β : ℝ, 1 < β → ∀ h m : ℝ, 0 ≤ h → 0 < m →
      Real.tanh (β * m + h) = m → ∃ K : ℝ, 0 < K ∧ ∀ (Ω : Type u) [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (ι : Type v) (κ : Type w) [Fintype ι] [Fintype κ]
      [DecidableEq κ] (k₀ : κ) (ζ : ι × κ → Ω → ℤˣ),
      0 < Fintype.card ι → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ (j : κ) (k : ℕ), 1 ≤ k →
      ∫ ω, (∫ z, z j
            ∂hopfieldRestrictedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀]; ζ, ω] -
          ∫ ω', ∫ z, z j
            ∂hopfieldRestrictedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀]; ζ, ω'] ∂P) ^ (2 * k) ∂P ≤
        √(K * k / Fintype.card ι) ^ k ∧
      ∫ ω, ∫ z, (z j -
          ∫ ω', ∫ z, z j
            ∂hopfieldRestrictedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀]; ζ, ω'] ∂P) ^ (2 * k)
          ∂hopfieldRestrictedGibbs[ι, β, h, hopfieldBall[L, β, m; k₀]; ζ, ω] ∂P ≤
        √(K * k / Fintype.card ι) ^ k := by
  obtain ⟨L, hL, hcurv⟩ := exists_const_measureReal_not_maurey_closedBall_sqrt_le.{u, v, w}
  refine ⟨L, hL, fun β hβ h m hh hm hroot => ?_⟩
  obtain ⟨κ', hκ', hrest⟩ := hcurv β hβ
  obtain ⟨K₀, hK₀, hprob⟩ := hrest h m hh hm hroot
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  set r : ℝ := m / (L * Real.sqrt β)
  have hrpos : 0 < r := by positivity
  set R : ℝ := m + r
  obtain ⟨K, hK, hgen⟩ :=
    exists_const_integral_tiltedMean_sub_pow_le_of_maurey.{u, v, w, w} (ρ := Unit) (h := h)
    hβ0 (show 0 < R by positivity) (show 0 < 16 / κ' by positivity)
    (show 0 < κ' / 2 by positivity) hK₀
  refine ⟨K, hK, fun Ω _ P _ ι κ _ _ _ k₀ ζ hN hpiv hind hlaw hload j k hk => ?_⟩
  have hBR : closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r ⊆ closedBall 0 R := by
    simpa [abs_of_pos hm] using closedBall_smul_single_subset_closedBall_zero k₀ m r
  have hcoord : ∀ x : EuclideanSpace ℝ κ, |x j| ≤ ‖x‖ := fun x => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  obtain ⟨h1, h2⟩ := hgen Ω P ι κ k₀ ζ (EuclideanSpace ℝ κ) volume
    (fun _ => ContinuousLinearMap.id ℝ _) (closedBall (m • EuclideanSpace.single k₀ (1 : ℝ)) r)
    (fun z => z j) _ hN hpiv hind hlaw (fun _ _ => le_rfl) (isCompact_closedBall _ _)
    (measure_closedBall_pos volume _ hrpos).ne' hBR (by fun_prop)
    (fun z hz => (hcoord z).trans (mem_closedBall_zero_iff.1 (hBR hz)))
    (hprob Ω P ι κ k₀ ζ hN hpiv hind hlaw hload) (fun ω hω t _ k' => by
      simp only [Fintype.sum_unique, ContinuousLinearMap.id_apply]
      simp only [Set.mem_ofPred_eq, not_not] at hω
      have h1 := (hω 0 le_rfl (by positivity) ((t * Fintype.card ι) • EuclideanSpace.single j 1)
        (fun z => z j) 1 zero_le_one (fun x _ y _ => by simpa using hcoord (x - y)) k' _ rfl).2
      simp only [zero_mul, add_zero, inner_smul_left, EuclideanSpace.inner_single_left, map_one,
        one_mul, conj_trivial] at h1
      exact h1.trans_eq (by congr 2; ring)) k hk
  simp only [Fintype.sum_unique, ContinuousLinearMap.id_apply] at h1 h2
  exact ⟨h1, h2⟩

end SpinGlasses
