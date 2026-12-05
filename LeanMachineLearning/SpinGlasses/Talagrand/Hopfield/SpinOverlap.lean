/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.MagnetizationOverlap
public import LeanMachineLearning.ForMathlib.Probability.Moments.SecondMoment

/-!
# Overlap moments under the spin Gibbs measure (Talagrand, Proposition 4.6.1)

Talagrand, *Spin Glasses*, Section 4.6, Proposition 4.6.1, (4.169)–(4.171). The magnetization Gibbs
measure `G'` is the image of the spin Gibbs measure `count.tilted (-H)` under `σ ↦ m(σ)`, so the
moment bounds (4.157)–(4.162) of Section 4.5 hold verbatim for `ν(f) = E ⟨f(m(σ))⟩`.

* `hopfieldMagnetizationGibbs_eq_map_spin`: `G' = (count.tilted (-H)).map m`.
* `integral_hopfieldMagnetizationGibbs_eq_spin`, `integral_prod_hopfieldMagnetizationGibbs_eq_spin`:
  the corresponding identities for integrals of measurable functions, one and two replicas.
* `exists_const_integral_spinGibbs_overlap_sub_pow_le`: Proposition 4.6.1, with the centred
  coordinate bound (4.158) at every column (used in Section 4.6 at the pivot column).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

universe u v w

section Bridge

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **`G'` is the image of the spin Gibbs measure (Talagrand, Section 4.6).** For sign patterns
`η i k` and `N > 0` sites, the magnetization Gibbs measure of the rows `η i` is the image of the
Gibbs measure `count.tilted (-H)` of the Hopfield Hamiltonian under `σ ↦ m(σ)`. -/
theorem hopfieldMagnetizationGibbs_eq_map_spin (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ)
    (hN : 0 < Fintype.card ι) :
    hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ)) =
    (Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β h η σ).map
      (hopfieldMagnetization η) := by
  rw [hopfieldMagnetizationGibbs_def,
    funext (neg_hopfieldHamiltonian_eq_magnetization β h η · hN)]
  rfl

/-- Integrals under `G'` are spin Gibbs averages of functions of the magnetization. -/
theorem integral_hopfieldMagnetizationGibbs_eq_spin (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ)
    (hN : 0 < Fintype.card ι) {g : EuclideanSpace ℝ κ → ℝ} (hg : Measurable g) :
    ∫ z, g z ∂hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ)) =
    ∫ σ, g (hopfieldMagnetization η σ)
      ∂(Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β h η σ) := by
  rw [hopfieldMagnetizationGibbs_eq_map_spin β h η hN,
    integral_map (measurable_of_finite _).aemeasurable hg.aestronglyMeasurable]

/-- Integrals under `G' ⊗ G'` are spin Gibbs averages over two replicas. -/
theorem integral_prod_hopfieldMagnetizationGibbs_eq_spin (β : ℝ) (h : ι → ℝ) (η : ι → κ → ℤˣ)
    (hN : 0 < Fintype.card ι) {g : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ}
    (hg : Measurable g) :
    ∫ p, g p ∂(hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
      (hopfieldMagnetizationGibbs β h
      (fun i => (WithLp.toLp 2 fun k => (((η i k : ℤˣ) : ℤ) : ℝ) : EuclideanSpace ℝ κ))) =
    ∫ s, g (hopfieldMagnetization η s.1, hopfieldMagnetization η s.2)
      ∂(Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β h η σ).prod
        (Measure.count.tilted fun σ : ι → ℤˣ => -hopfieldHamiltonian β h η σ) := by
  rw [hopfieldMagnetizationGibbs_eq_map_spin β h η hN,
    Measure.map_prod_map _ _ (measurable_of_finite _) (measurable_of_finite _),
    integral_map (measurable_of_finite _).aemeasurable hg.aestronglyMeasurable]
  rfl

end Bridge

/-- **Talagrand, Proposition 4.6.1 (4.169)–(4.171).** With `L` and `K` from Proposition 4.5.11:
for `β > 1`, `h > 0`, the positive root `m = tanh (β m + h)`, the pivot pattern array (measurable
entries), `N ≥ 1`, `M ≤ m⁴ N / (L β)` and `1 ≤ k ≤ N`, writing `ν(f) = E ⟨f⟩` for the spin Gibbs
measure `count.tilted (-H)` and `m_j(σ)` for the magnetization,
`ν((∑_{j ≠ k₀} m_j² - ρ)^(2k)) ≤ √(K k / N)^k` with `ρ = ν(∑_{j ≠ k₀} m_j²)` (4.169),
`ν((m_j - ν(m_j))^(2k)) ≤ √(K k / N)^k` for every column `j` ((4.158) restated),
`ν((∑_{j ≠ k₀} m_j(σ¹) m_j(σ²) - r)^(2k)) ≤ √(K k / N)^k` with `r` its mean, over two replicas
(4.170), and `ν(m_j^(2k)) ≤ √(K k / N)^k` for `j ≠ k₀` (4.171). -/
theorem exists_const_integral_spinGibbs_overlap_sub_pow_le :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {β h m : ℝ}, 1 < β → 0 < h → 0 < m → Real.tanh (β * m + h) = m →
      ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type w} {ι : Type u} {κ : Type v} {_ : MeasurableSpace Ω}
      {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {ζ : ι × κ → Ω → ℤˣ}, (∀ p, Measurable (ζ p)) → (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.1) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn (Set.univ : Set ℤˣ)) P) →
      0 < Fintype.card ι → (Fintype.card κ : ℝ) ≤ m ^ 4 / (L * β) * Fintype.card ι →
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      let G : Ω → Measure (ι → ℤˣ) := fun ω =>
        Measure.count.tilted fun σ => -hopfieldHamiltonian β (fun _ => h) (fun i l => ζ (i, l) ω) σ
      let mag : Ω → (ι → ℤˣ) → EuclideanSpace ℝ κ := fun ω =>
        hopfieldMagnetization fun i l => ζ (i, l) ω
      ∫ ω, ∫ σ, (∑ j ∈ Finset.univ.filter (· ≠ k₀), mag ω σ j ^ 2 -
          ∫ ω', ∫ τ, ∑ j ∈ Finset.univ.filter (· ≠ k₀), mag ω' τ j ^ 2 ∂G ω' ∂P) ^ (2 * k)
          ∂G ω ∂P ≤ √(K * k / Fintype.card ι) ^ k ∧
      (∀ j : κ, ∫ ω, ∫ σ, (mag ω σ j - ∫ ω', ∫ τ, mag ω' τ j ∂G ω' ∂P) ^ (2 * k) ∂G ω ∂P ≤
        √(K * k / Fintype.card ι) ^ k) ∧
      ∫ ω, ∫ s, (∑ j ∈ Finset.univ.filter (· ≠ k₀), mag ω s.1 j * mag ω s.2 j -
          ∫ ω', ∫ t, ∑ j ∈ Finset.univ.filter (· ≠ k₀), mag ω' t.1 j * mag ω' t.2 j
            ∂(G ω').prod (G ω') ∂P) ^ (2 * k) ∂(G ω).prod (G ω) ∂P ≤
        √(K * k / Fintype.card ι) ^ k ∧
      (∀ j : κ, j ≠ k₀ → ∫ ω, ∫ σ, mag ω σ j ^ (2 * k) ∂G ω ∂P ≤
        √(K * k / Fintype.card ι) ^ k) := by
  obtain ⟨L₁, hL₁, h1⟩ := exists_const_integral_magnetizationGibbs_overlap_sub_pow_le.{u, v, w}
  obtain ⟨L₂, hL₂, h2⟩ := exists_const_integral_magnetizationGibbs_coord_pow_le.{u, v, w}
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun {β h m} hβ hh hm hroot => ?_⟩
  obtain ⟨K₁, hK₁, h1'⟩ := h1 hβ hh hm hroot
  obtain ⟨K₂, hK₂, h2'⟩ := h2 hβ hh hm hroot
  refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁, ?_⟩
  intro Ω ι κ _ P _ _ _ _ k₀ ζ hmeas hpiv hind hlaw hN hload k hk hkN G mag
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hLβ : ∀ L', 1 ≤ L' → L' ≤ max L₁ L₂ →
      (Fintype.card κ : ℝ) ≤ m ^ 4 / (L' * β) * Fintype.card ι := fun L' h1L h2L => by
    refine hload.trans ?_
    gcongr
  have hK : ∀ K', K' ≤ max K₁ K₂ → 0 < K' →
      √(K' * k / Fintype.card ι) ^ k ≤ √(max K₁ K₂ * k / Fintype.card ι) ^ k :=
    fun K' hle hK' => by gcongr
  -- one-replica and two-replica transfer of integrals from `G'` to the spins
  have t1 : ∀ ω {g : EuclideanSpace ℝ κ → ℝ}, Measurable g →
      ∫ z, g z ∂hopfieldMagnetizationGibbs β (fun _ => h)
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)) =
      ∫ σ, g (mag ω σ) ∂G ω := fun ω g hg =>
    integral_hopfieldMagnetizationGibbs_eq_spin β _ (fun i l => ζ (i, l) ω) hN hg
  have t2 : ∀ ω {g : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ}, Measurable g →
      ∫ p, g p ∂(hopfieldMagnetizationGibbs β (fun _ => h)
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
        (hopfieldMagnetizationGibbs β (fun _ => h)
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ))) =
      ∫ s, g (mag ω s.1, mag ω s.2) ∂(G ω).prod (G ω) := fun ω g hg =>
    integral_prod_hopfieldMagnetizationGibbs_eq_spin β _ (fun i l => ζ (i, l) ω) hN hg
  have hS := h1' k₀ hmeas hpiv hind hlaw hN (hLβ L₁ hL₁ (le_max_left _ _)) k hk hkN
  dsimp only at hS
  obtain ⟨hU, hZ, hV⟩ := hS
  refine ⟨?_, fun j => ?_, ?_, fun j hj => ?_⟩
  · -- (4.169)
    have c : ∫ ω', ∫ τ, ∑ j ∈ Finset.univ.filter (· ≠ k₀), mag ω' τ j ^ 2 ∂G ω' ∂P =
        ∫ ω', ∫ y, ∑ j ∈ Finset.univ.filter (· ≠ k₀), y j ^ 2
          ∂hopfieldMagnetizationGibbs β (fun _ => h)
          (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω' => (t1 ω' (g := fun y : EuclideanSpace ℝ κ =>
        ∑ j ∈ Finset.univ.filter (· ≠ k₀), y j ^ 2) (by fun_prop)).symm)
    rw [c]
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => (t1 ω (g := fun y =>
      (∑ j ∈ Finset.univ.filter (· ≠ k₀), y j ^ 2 -
        ∫ ω', ∫ y, ∑ j ∈ Finset.univ.filter (· ≠ k₀), y j ^ 2
          ∂hopfieldMagnetizationGibbs β (fun _ => h)
          (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∂P) ^
        (2 * k)) (by fun_prop)).symm))) (hU.trans (hK K₁ (le_max_left _ _) hK₁))
  · -- (4.158) at every column
    have c : ∫ ω', ∫ τ, mag ω' τ j ∂G ω' ∂P = ∫ ω', ∫ y, y j
        ∂hopfieldMagnetizationGibbs β (fun _ => h)
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω' =>
        (t1 ω' (g := fun y : EuclideanSpace ℝ κ => y j) (by fun_prop)).symm)
    rw [c]
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => (t1 ω (g := fun y =>
      (y j - ∫ ω', ∫ y, y j ∂hopfieldMagnetizationGibbs β (fun _ => h)
        (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ)) ∂P) ^
        (2 * k)) (by fun_prop)).symm))) ((hZ j).trans (hK K₁ (le_max_left _ _) hK₁))
  · -- (4.170)
    have c : ∫ ω', ∫ t, ∑ j ∈ Finset.univ.filter (· ≠ k₀), mag ω' t.1 j * mag ω' t.2 j
          ∂(G ω').prod (G ω') ∂P =
        ∫ ω', ∫ q, ∑ j ∈ Finset.univ.filter (· ≠ k₀), q.1 j * q.2 j
          ∂(hopfieldMagnetizationGibbs β (fun _ => h)
          (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
          (hopfieldMagnetizationGibbs β (fun _ => h)
          (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ)))
          ∂P :=
      integral_congr_ae (ae_of_all _ fun ω' => (t2 ω'
        (g := fun q : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ =>
          ∑ j ∈ Finset.univ.filter (· ≠ k₀), q.1 j * q.2 j) (by fun_prop)).symm)
    rw [c]
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => (t2 ω (g := fun p =>
      (∑ j ∈ Finset.univ.filter (· ≠ k₀), p.1 j * p.2 j -
        ∫ ω', ∫ q, ∑ j ∈ Finset.univ.filter (· ≠ k₀), q.1 j * q.2 j
          ∂(hopfieldMagnetizationGibbs β (fun _ => h)
          (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ))).prod
          (hopfieldMagnetizationGibbs β (fun _ => h)
          (fun i => (WithLp.toLp 2 fun l => ((ζ (i, l) ω' : ℤ) : ℝ) : EuclideanSpace ℝ κ)))
          ∂P) ^ (2 * k)) (by fun_prop)).symm))) (hV.trans (hK K₁ (le_max_left _ _) hK₁))
  · -- (4.171)
    have hC := h2' k₀ hmeas hpiv hind hlaw hN (hLβ L₂ hL₂ (le_max_right _ _)) k hk hkN j hj
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => (t1 ω
      (g := fun y : EuclideanSpace ℝ κ => y j ^ (2 * k)) (by fun_prop)).symm)))
      (hC.trans (hK K₂ (le_max_right _ _) hK₂))


section ParameterSigns

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] [Fintype κ]

/-- **Signs of the parameters of Section 4.6.** With `ν` the disorder average of the Gibbs
average, the parameters `r = ν(∑_{k ∈ s} m_k(σ¹) m_k(σ²))`, `ρ = ν(∑_{k ∈ s} m_k(σ)²)` and
`q = ν(N⁻¹ ∑_i σ¹_i σ²_i)` satisfy `0 ≤ r ≤ ρ` and `|q| ≤ 1`. Talagrand uses `0 ≤ r ≤ ρ`
implicitly for the square roots in (4.180); here `s` is any set of patterns (the book's
`2 ≤ k ≤ M`). Only measurability of the free entries is used. -/
theorem hopfieldGibbs_overlap_parameters_le (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}
    (hpiv : ∀ i ω, ζ (i, k₀) ω = 1) (hm : ∀ q : {p : ι × κ // p.2 ≠ k₀}, AEMeasurable (ζ q.1) P)
    (β h : ℝ) (s : Finset κ) :
    let G : Ω → Measure (ι → ℤˣ) := fun ω => Measure.count.tilted fun σ =>
      -hopfieldHamiltonian β (fun _ => h) (fun l k => ζ (l, k) ω) σ
    let r := ∫ ω, ∫ x, ∑ k ∈ s, hopfieldMagnetization (fun l k => ζ (l, k) ω) x.1 k *
      hopfieldMagnetization (fun l k => ζ (l, k) ω) x.2 k ∂((G ω).prod (G ω)) ∂P
    let ρ := ∫ ω, ∫ σ, ∑ k ∈ s, hopfieldMagnetization (fun l k => ζ (l, k) ω) σ k ^ 2 ∂(G ω) ∂P
    let q := ∫ ω, ∫ x, (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)
      ∂((G ω).prod (G ω)) ∂P
    0 ≤ r ∧ r ≤ ρ ∧ |q| ≤ 1 := by
  intro G r ρ q
  have hb := fun ω => integral_prod_sum_mul_nonneg_and_le (G ω) s
    fun k σ => hopfieldMagnetization (fun l k => ζ (l, k) ω) σ k
  refine ⟨integral_nonneg fun ω => (hb ω).1, integral_mono
    (integrable_comp_pivot_array k₀ hpiv hm fun a => ∫ x, ∑ k ∈ s,
      hopfieldMagnetization (fun l k => a (l, k)) x.1 k *
        hopfieldMagnetization (fun l k => a (l, k)) x.2 k ∂(((Measure.count.tilted fun σ =>
          -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ)).prod
          (Measure.count.tilted fun σ =>
          -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ)))
    (integrable_comp_pivot_array k₀ hpiv hm fun a => ∫ σ, ∑ k ∈ s,
      hopfieldMagnetization (fun l k => a (l, k)) σ k ^ 2 ∂(Measure.count.tilted fun σ =>
          -hopfieldHamiltonian β (fun _ => h) (fun l k => a (l, k)) σ))
    fun ω => (hb ω).2, ?_⟩
  have hpt : ∀ x : (ι → ℤˣ) × (ι → ℤˣ),
      |(Fintype.card ι : ℝ)⁻¹ * ∑ i, ((x.1 i : ℤ) : ℝ) * ((x.2 i : ℤ) : ℝ)| ≤ 1 := fun x => by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp
    rw [abs_mul, abs_inv, Nat.abs_cast, inv_mul_le_iff₀ (by positivity), mul_one]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp [abs_mul, abs_units_cast_eq_one]
  refine (abs_integral_le_integral_abs).trans ?_
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const 1)
    (ae_of_all _ fun ω => (abs_integral_le_integral_abs).trans ?_)).trans (by simp)
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const 1)
    (ae_of_all _ hpt)).trans (by simp)

end ParameterSigns

end SpinGlasses
