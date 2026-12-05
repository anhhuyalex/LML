/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityMainTermBound
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityDecomposition
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.CavityDisorder
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteValued

/-!
# The cavity path at `t = 1` and the Hopfield Gibbs measure (Talagrand, Section 4.6)

Talagrand, *Spin Glasses*, Section 4.6, the identity `ν(f₁) = ν₁(f₁)` used after Lemma 4.6.3.
The sites are `Option ι`, the last site is `none`, and `N = card ι + 1`. The cavity data are
built from the patterns of the old sites: `A(ρ) = -H⁻(ρ)` of (4.178), `u_k = n_k` for the
non-pivot patterns `k ≠ k₀` and `w = n_{k₀}` for the pivot, where `n_k` are the cavity overlaps
(4.172). The last pattern row `η_{none, k}` (the book's `η_k`) enters the path only through the
non-pivot coordinates.

* `integral_pi_hopfieldGibbs_option_eq_hopfieldCavityPath`: for fixed patterns with
  `η_{none, k₀} = 1`, the replicas of the Gibbs measure on `Option ι` are the replicas of the cavity
  path at `t = 1` with last row `η_{none, ·}`.
* `integral_integral_pi_hopfieldGibbs_option_eq`: for the pivot pattern array, the disorder
  average of a Gibbs average is the disorder average over the cavity rows of the average over a
  uniform sign vector `e` of the path at `t = 1` with last row `e`
  (`integral_comp_cavity_row_eq`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A normalized sum of signs: `|c⁻¹ ∑_i η_i ρ_i| ≤ 1` for any `c ≥ card ι`. For `c = N` and the
old sites this bounds the cavity overlaps `n_k` (4.172). -/
theorem abs_inv_mul_sum_units_mul_le_one (η ρ : ι → ℤˣ) {c : ℝ}
    (hc : (Fintype.card ι : ℝ) ≤ c) :
    |c⁻¹ * ∑ i, (((η i : ℤˣ) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · have := Fintype.card_eq_zero_iff.1 h0
    simp
  have hc0 : 0 < c := (Nat.cast_pos.2 h0).trans_le hc
  have hS : |∑ i, (((η i : ℤˣ) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ)| ≤ Fintype.card ι := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp [abs_mul, abs_units_cast_eq_one]
  rw [abs_mul, abs_inv, abs_of_pos hc0, inv_mul_le_iff₀ hc0, mul_one]
  exact hS.trans hc

/-- The squared cavity overlaps are dominated by the largest squared magnetization: for
`c ≥ card ι` and any set `s` of patterns, `∑_{k ∈ s} (c⁻¹ ∑_i η_{i,k} ρ_i)² ≤ max_σ ‖m(σ)‖²`. For
`c = N` this is the bound `∑_{k ≠ k₀} n_k² ≤ T⁻` of (4.203). -/
theorem sum_sq_inv_mul_sum_le_iSup_norm_sq_hopfieldMagnetization (η : ι → κ → ℤˣ) {c : ℝ}
    (hc : (Fintype.card ι : ℝ) ≤ c) (s : Finset κ) (ρ : ι → ℤˣ) :
    ∑ k ∈ s, (c⁻¹ * ∑ i, (((η i k : ℤˣ) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ)) ^ 2 ≤
      ⨆ σ : ι → ℤˣ, ‖hopfieldMagnetization η σ‖ ^ 2 := by
  refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) ρ)
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun k _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun _ _ _ => sq_nonneg _)
  rw [Real.norm_eq_abs, sq_abs, hopfieldMagnetization_apply, mul_pow, mul_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · have := Fintype.card_eq_zero_iff.1 h0
    simp
  have h0' : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 h0
  have hc0 : 0 < c := h0'.trans_le hc
  gcongr

variable [DecidableEq κ]

/-- **The Gibbs measure is the cavity path at `t = 1`** (Talagrand, `ν(f₁) = ν₁(f₁)`). For fixed
patterns with `η_{none, k₀} = 1`, the replicas of the Hopfield Gibbs measure on `Option ι` are,
under `σ ↦ (σ ∘ some, σ none)`, the replicas of `hopfieldCavityPath` at `t = 1` with
`A = -H⁻` (4.178), `u_k = n_k`, `w = n_{k₀}`, the non-pivot patterns `s = {k ≠ k₀}`, the last
row `η_{none, ·}` and the site field `h none` of the last site. -/
theorem integral_pi_hopfieldGibbs_option_eq_hopfieldCavityPath {R : Type*} [Fintype R] (k₀ : κ)
    (β : ℝ) (h : Option ι → ℝ) (η : Option ι → κ → ℤˣ) (hη : η none k₀ = 1) (μ a z : ℝ)
    (Ψ : (R → Option ι → ℤˣ) → ℝ) :
    let N : ℝ := Fintype.card ι + 1
    let n : (ι → ℤˣ) → κ → ℝ := fun ρ k =>
      N⁻¹ * ∑ i, (((η (some i) k : ℤˣ) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ)
    let A : (ι → ℤˣ) → ℝ := fun ρ =>
      β * N / 2 * ∑ k, n ρ k ^ 2 + ∑ i, h (some i) * ((ρ i : ℤ) : ℝ)
    ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β h η σ) =
      ∫ x, Ψ (fun r o => o.elim (x r).2 (x r).1) ∂(Measure.pi fun _ : R =>
        hopfieldCavityPath A (fun k ρ => n ρ k) (fun ρ => n ρ k₀)
          (Finset.univ.filter (· ≠ k₀)) β (h none) μ a 1 (fun k => ((η none k : ℤ) : ℝ)) z) := by
  intro N n A
  have key := integral_pi_hopfieldGibbs_option_eq (R := R) β h η Ψ
  dsimp only at key
  rw [key, hopfieldCavityPath_one]
  have hsplit : ∀ f : κ → ℝ, ∑ k, (((η none k : ℤˣ) : ℤ) : ℝ) * f k =
      ∑ k ∈ Finset.univ.filter (· ≠ k₀), (((η none k : ℤˣ) : ℤ) : ℝ) * f k + f k₀ := fun f => by
    rw [← Finset.sum_filter_not_add_sum_filter Finset.univ (· ≠ k₀), add_comm]
    simp [Finset.filter_eq', hη]
  simp only [hsplit]
  rfl

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Averaging the last pattern row** (Talagrand, (4.181) at `t = 1`). For the pivot pattern
array on `Option ι × κ`, the disorder average of a Gibbs average on `Option ι` equals the disorder
average, over the cavity rows `η_{some i, ·}`, of the average over a uniform sign vector `e` of the
cavity path at `t = 1` with last row `e`. The observable `Ψ c e σ` may depend on the cavity rows
`c` and on the last row `e`, but not on its pivot entry `e_{k₀}`, which the path ignores too. -/
theorem integral_integral_pi_hopfieldGibbs_option_eq {R : Type*} [Fintype R] (k₀ : κ)
    {ζ : Option ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun q : {p : Option ι × κ // p.2 ≠ k₀} => ζ q.1) P)
    (hlaw : ∀ q : {p : Option ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn Set.univ) P)
    (β : ℝ) (h : Option ι → ℝ) (μ a z : ℝ)
    (Ψ : (ι × κ → ℤˣ) → (κ → ℤˣ) → (R → Option ι → ℤˣ) → ℝ)
    (hΨ : ∀ c e σ, Ψ c (Function.update e k₀ 1) σ = Ψ c e σ) :
    let N : ℝ := Fintype.card ι + 1
    let n : Ω → (ι → ℤˣ) → κ → ℝ := fun ω ρ k =>
      N⁻¹ * ∑ i, ((ζ (some i, k) ω : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ)
    let A : Ω → (ι → ℤˣ) → ℝ := fun ω ρ =>
      β * N / 2 * ∑ k, n ω ρ k ^ 2 + ∑ i, h (some i) * ((ρ i : ℤ) : ℝ)
    ∫ ω, ∫ σ, Ψ (fun q => ζ (some q.1, q.2) ω) (fun k => ζ (none, k) ω) σ
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun σ =>
          -hopfieldHamiltonian β h (fun i k => ζ (i, k) ω) σ) ∂P =
      ∫ ω, ∫ e, ∫ x, Ψ (fun q => ζ (some q.1, q.2) ω) e (fun r o => o.elim (x r).2 (x r).1)
        ∂(Measure.pi fun _ : R =>
          hopfieldCavityPath (A ω) (fun k ρ => n ω ρ k) (fun ρ => n ω ρ k₀)
            (Finset.univ.filter (· ≠ k₀)) β (h none) μ a 1 (fun k => ((e k : ℤ) : ℝ)) z)
        ∂(Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) ∂P := by
  intro N n A
  -- the path as a function of the cavity rows `c` and the last row `e`
  let G : (ι × κ → ℤˣ) → (κ → ℤˣ) → ℝ := fun c e =>
    let n' : (ι → ℤˣ) → κ → ℝ := fun ρ k => N⁻¹ * ∑ i, ((c (i, k) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ)
    ∫ x, Ψ c e (fun r o => o.elim (x r).2 (x r).1) ∂(Measure.pi fun _ : R =>
      hopfieldCavityPath
        (fun ρ => β * N / 2 * ∑ k, n' ρ k ^ 2 + ∑ i, h (some i) * ((ρ i : ℤ) : ℝ))
        (fun k ρ => n' ρ k) (fun ρ => n' ρ k₀) (Finset.univ.filter (· ≠ k₀)) β (h none) μ a 1
        (fun k => ((e k : ℤ) : ℝ)) z)
  have hG : ∀ c e, G c (Function.update e k₀ 1) = G c e := fun c e => by
    have hs : ∀ f : κ → ℝ,
        ∑ k ∈ Finset.univ.filter (· ≠ k₀), (((Function.update e k₀ 1 k : ℤˣ) : ℤ) : ℝ) * f k =
          ∑ k ∈ Finset.univ.filter (· ≠ k₀), (((e k : ℤˣ) : ℤ) : ℝ) * f k := fun f =>
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.mem_filter.1 hk).2]
    simp only [G, hopfieldCavityPath_def, hs, hΨ]
  have key := integral_comp_cavity_row_eq k₀ hpiv hind hlaw G hG
  refine Eq.trans ?_ key
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  exact integral_pi_hopfieldGibbs_option_eq_hopfieldCavityPath k₀ β h (fun i k => ζ (i, k) ω)
    (hpiv none ω) μ a z (Ψ (fun q => ζ (some q.1, q.2) ω) (fun k => ζ (none, k) ω))

/-- **The four cavity relations averaged over the disorder** (Talagrand, `ν(f₁) ≃ ν₀(f₀)` for the
functions of Lemma 4.6.3, before (4.204)). For the pivot pattern array on `Option ι × κ` and any
constants `μ, a, ρ₀` (the book's `μ, √r, ρ`), the Gibbs averages of `ε¹`, `ε¹ε²`, `ε¹ x(σ¹)`,
`ε¹ x(σ²)` (with `ε = σ_none` and `x = ∑_{k ≠ k₀} η_{none,k} n_k`) are within
`E exp(C₀ + C₁ T) Γ` of their Gaussian values (4.184)–(4.187); the last one within
`(1 + |β(ρ₀ - a²)|)` times that. Here `T = max_ρ ‖m(ρ)‖²` is the largest squared magnetization of
the cavity patterns and `Γ` is a Gibbs average over four replicas of the deviations `D` (as in
`abs_sum_hopfieldCavityMainTerm_add_replicaDiff_sub_le`) and of `∑_{k ≠ k₀} ∑_o n_k⁴`. -/
theorem abs_integral_integral_pi_hopfieldGibbs_option_sub_le (k₀ : κ)
    {ζ : Option ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun q : {p : Option ι × κ // p.2 ≠ k₀} => ζ q.1) P)
    (hlaw : ∀ q : {p : Option ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn Set.univ) P)
    (β : ℝ) (h : Option ι → ℝ) (μ a ρ₀ : ℝ) :
    let N : ℝ := Fintype.card ι + 1
    let G : Ω → Measure (Option ι → ℤˣ) := fun ω =>
      Measure.count.tilted fun σ => -hopfieldHamiltonian β h (fun i k => ζ (i, k) ω) σ
    let n : Ω → (Option ι → ℤˣ) → κ → ℝ := fun ω σ k =>
      N⁻¹ * ∑ i, ((ζ (some i, k) ω : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ)
    let s : Finset κ := Finset.univ.filter (· ≠ k₀)
    let x : Ω → (Option ι → ℤˣ) → ℝ := fun ω σ =>
      ∑ k ∈ s, ((ζ (none, k) ω : ℤ) : ℝ) * n ω σ k
    let T : Ω → ℝ := fun ω =>
      ⨆ ρ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (some i, k) ω) ρ‖ ^ 2
    let Y : ℝ → ℝ := fun z => β * a * z + (β * μ + h none)
    let I₂ : ℝ := ∫ z, Real.tanh (Y z) ^ 2 ∂(gaussianReal 0 1)
    let D : Ω → (Option (Option (Fin 2)) → Option ι → ℤˣ) → ℝ := fun ω σ =>
      ∑ o, ∑ o', |∑ k ∈ s, n ω (σ o) k * n ω (σ o') k - if o = o' then ρ₀ else a ^ 2| +
        ∑ o, |n ω (σ o) k₀ - μ|
    let n₁ : ℝ := Fintype.card (Option (Fin 2))
    let n₂ : ℝ := Fintype.card (Option (Option (Fin 2)))
    let C₀ : ℝ := 2 * n₂ + 1 / 2 + 2 * n₂ * (|β| * (1 + |μ|) + |h none|) +
      (3 * β ^ 2 * n₂ ^ 2 + 1) * a ^ 2 / 2
    let C₁ : ℝ := (3 * β ^ 2 * n₂ ^ 2 + 1) / 2
    let K₁ : ℝ := (((|β| * 1 * n₁ + 1 + |β| * 1 * n₁) * |β| ^ 3 *
        (n₁ ^ 3 + 3 * n₁ ^ 2 + 8 * n₁) + 3 * |β| ^ 3 * 1 * (n₁ ^ 3 + n₁ ^ 2)) *
      (n₁ + 1) ^ 3) * (3 * Real.exp (4 * (n₁ + 1) * |β|))
    let Γ : Ω → ℝ := fun ω => ∫ σ, (4 * |β| * (|β| + 1) * (Fintype.card (Fin 2) + 1) ^ 2 * D ω σ +
      K₁ / 6 * ∑ k ∈ s, ∑ o, n ω (σ o) k ^ 4) ∂(Measure.pi fun _ => G ω)
    let ε : ℝ := ∫ ω, Real.exp (C₀ + C₁ * T ω) * Γ ω ∂P
    |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        ∫ z, Real.tanh (Y z) ∂(gaussianReal 0 1)| ≤ ε ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * ((σ 1 none : ℤ) : ℝ)
        ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) - I₂| ≤ ε ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * x ω (σ 0) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        β * a ^ 2 * (1 - I₂) - β * (ρ₀ - a ^ 2)| ≤ ε ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * x ω (σ 1) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        β * a ^ 2 * (1 - I₂) - β * (ρ₀ - a ^ 2) * I₂| ≤ (1 + |β * (ρ₀ - a ^ 2)|) * ε := by
  intro N G n s x T Y I₂ D n₁ n₂ C₀ C₁ K₁ Γ ε
  have hN : (Fintype.card ι : ℝ) ≤ N := by simp only [N]; linarith
  have hZ : AEMeasurable (fun ω (p : Option ι × κ) => ζ p ω) P := by
    refine aemeasurable_pi_iff.2 fun p => ?_
    by_cases hp : p.2 = k₀
    · have hc : (fun ω => ζ p ω) = fun _ => 1 := funext fun ω => by
        rw [← hpiv p.1 ω, ← hp]
      rw [hc]
      exact aemeasurable_const
    · exact (hlaw ⟨p, hp⟩).aemeasurable
  -- the four relations at fixed disorder `Z`
  have rel := fun Z : Option ι × κ → ℤˣ =>
    abs_integral_pi_hopfieldCavityPath_one_sub_le
      (fun ρ : ι → ℤˣ => β * N / 2 * ∑ k, (N⁻¹ * ∑ i, ((Z (some i, k) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ)) ^ 2 +
        ∑ i, h (some i) * ((ρ i : ℤ) : ℝ))
      (fun k (ρ : ι → ℤˣ) => N⁻¹ * ∑ i, ((Z (some i, k) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ))
      (fun ρ : ι → ℤˣ => N⁻¹ * ∑ i, ((Z (some i, k₀) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ)) s β (h none) μ a ρ₀
      (Cw := 1) (T := ⨆ ρ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => Z (some i, k)) ρ‖ ^ 2)
      (fun k _ ρ => abs_inv_mul_sum_units_mul_le_one (fun i => Z (some i, k)) ρ hN)
      (fun ρ => abs_inv_mul_sum_units_mul_le_one (fun i => Z (some i, k₀)) ρ hN)
      (fun ρ => sum_sq_inv_mul_sum_le_iSup_norm_sq_hopfieldMagnetization
        (fun i k => Z (some i, k)) hN s ρ)
  dsimp only at rel
  simp only [sub_sub] at rel
  -- the error term `ε` as the disorder average of one Gibbs average
  let Ψ : (ι × κ → ℤˣ) → (κ → ℤˣ) → (Option (Option (Fin 2)) → Option ι → ℤˣ) → ℝ := fun c _ σ =>
    let m : (Option ι → ℤˣ) → κ → ℝ := fun σ k =>
      N⁻¹ * ∑ i, ((c (i, k) : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ)
    Real.exp (C₀ + C₁ * ⨆ ρ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => c (i, k)) ρ‖ ^ 2) *
      (4 * |β| * (|β| + 1) * (Fintype.card (Fin 2) + 1) ^ 2 *
        (∑ o, ∑ o', |∑ k ∈ s, m (σ o) k * m (σ o') k - if o = o' then ρ₀ else a ^ 2| +
          ∑ o, |m (σ o) k₀ - μ|) + K₁ / 6 * ∑ k ∈ s, ∑ o, m (σ o) k ^ 4)
  have hεG : ε = ∫ ω, ∫ σ, Ψ (fun q => ζ (some q.1, q.2) ω) (fun k => ζ (none, k) ω) σ
      ∂(Measure.pi fun _ => G ω) ∂P := by
    simp only [ε, Γ, Ψ, ← integral_const_mul]
    rfl
  have key := integral_integral_pi_hopfieldGibbs_option_eq (R := Option (Option (Fin 2))) k₀ hpiv
    hind hlaw β h μ a 0 Ψ fun _ _ _ => rfl
  dsimp only at key
  have hexp : ∀ t, Real.exp (C₀ + C₁ * t) = Real.exp (2 * n₂ + 1 / 2 +
      2 * n₂ * (|β| * (1 + |μ|) + |h none|) + (3 * β ^ 2 * n₂ ^ 2 + 1) * (t + a ^ 2) / 2) :=
    fun t => by congr 1; simp only [C₀, C₁]; ring
  have hF1 := integral_integral_pi_hopfieldGibbs_option_eq (R := Fin 2) k₀ hpiv hind hlaw β h μ a 0
  have e1 := hF1 (fun _ _ σ => ((σ 0 none : ℤ) : ℝ)) fun _ _ _ => rfl
  have e2 := hF1 (fun _ _ σ => ((σ 0 none : ℤ) : ℝ) * ((σ 1 none : ℤ) : ℝ)) fun _ _ _ => rfl
  -- `ε¹ x(σʳ)` depends on the last row only through its non-pivot entries
  have hx : ∀ (r : Fin 2) (c : ι × κ → ℤˣ) (e : κ → ℤˣ) (σ : Fin 2 → Option ι → ℤˣ),
      ((σ 0 none : ℤ) : ℝ) * ∑ k ∈ s, (((Function.update e k₀ 1 k : ℤˣ) : ℤ) : ℝ) *
        (N⁻¹ * ∑ i, ((c (i, k) : ℤ) : ℝ) * ((σ r (some i) : ℤ) : ℝ)) =
      ((σ 0 none : ℤ) : ℝ) * ∑ k ∈ s, (((e k : ℤˣ) : ℤ) : ℝ) *
        (N⁻¹ * ∑ i, ((c (i, k) : ℤ) : ℝ) * ((σ r (some i) : ℤ) : ℝ)) := fun r c e σ => by
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.mem_filter.1 hk).2]
  have e3 := hF1 (fun c e σ => ((σ 0 none : ℤ) : ℝ) * ∑ k ∈ s, (((e k : ℤˣ) : ℤ) : ℝ) *
    (N⁻¹ * ∑ i, ((c (i, k) : ℤ) : ℝ) * ((σ 0 (some i) : ℤ) : ℝ))) (hx 0)
  have e4 := hF1 (fun c e σ => ((σ 0 none : ℤ) : ℝ) * ∑ k ∈ s, (((e k : ℤˣ) : ℤ) : ℝ) *
    (N⁻¹ * ∑ i, ((c (i, k) : ℤ) : ℝ) * ((σ 1 (some i) : ℤ) : ℝ))) (hx 1)
  dsimp only at e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_⟩
  on_goal 1 =>
    rw [e1]
    refine (abs_integral_comp_sub_le_integral_comp hZ fun Z => (rel Z).1).trans_eq ?_
  on_goal 2 =>
    rw [e2]
    refine (abs_integral_comp_sub_le_integral_comp hZ fun Z => (rel Z).2.1).trans_eq ?_
  on_goal 3 =>
    rw [e3, sub_sub]
    refine (abs_integral_comp_sub_le_integral_comp hZ fun Z => (rel Z).2.2.1).trans_eq ?_
  on_goal 4 =>
    rw [e4, sub_sub]
    refine (abs_integral_comp_sub_le_integral_comp hZ fun Z => (rel Z).2.2.2).trans_eq ?_
    rw [integral_const_mul]
    congr 1
  all_goals
    beta_reduce
    rw [hεG, key]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Ψ, hexp, Option.elim_some, K₁, n₁, n₂, integral_const_mul,
      integral_add Integrable.of_finite Integrable.of_finite, integral_finsetSum,
      Integrable.of_finite, implies_true]
    rfl

/-- **The four cavity relations with (4.204)** (Talagrand, Lemma 4.6.5 and Corollary 4.6.6 under
the disorder average). Under the hypotheses of
`abs_integral_integral_pi_hopfieldGibbs_option_sub_le` and the load condition `M ≤ card ι`, the
factor `exp(C₁ T)` is removed by `integral_le_of_le_exp_mul_iSup_norm_sq_hopfieldMagnetization`
applied to the cavity patterns: the error becomes `exp(C₀ + 28 C₁) E Γ` plus a tail
`exp(C₀ + 4C₁(3 + 4C₁) - card ι) (E Γ²)^{1/2}`. -/
theorem abs_integral_integral_pi_hopfieldGibbs_option_sub_le_of_card_le (k₀ : κ)
    {ζ : Option ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun q : {p : Option ι × κ // p.2 ≠ k₀} => ζ q.1) P)
    (hlaw : ∀ q : {p : Option ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.1) (uniformOn Set.univ) P)
    (hM : Fintype.card κ ≤ Fintype.card ι) (β : ℝ) (h : Option ι → ℝ) (μ a ρ₀ : ℝ) :
    let N : ℝ := Fintype.card ι + 1
    let G : Ω → Measure (Option ι → ℤˣ) := fun ω =>
      Measure.count.tilted fun σ => -hopfieldHamiltonian β h (fun i k => ζ (i, k) ω) σ
    let n : Ω → (Option ι → ℤˣ) → κ → ℝ := fun ω σ k =>
      N⁻¹ * ∑ i, ((ζ (some i, k) ω : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ)
    let s : Finset κ := Finset.univ.filter (· ≠ k₀)
    let x : Ω → (Option ι → ℤˣ) → ℝ := fun ω σ =>
      ∑ k ∈ s, ((ζ (none, k) ω : ℤ) : ℝ) * n ω σ k
    let T : Ω → ℝ := fun ω =>
      ⨆ ρ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (some i, k) ω) ρ‖ ^ 2
    let Y : ℝ → ℝ := fun z => β * a * z + (β * μ + h none)
    let I₂ : ℝ := ∫ z, Real.tanh (Y z) ^ 2 ∂(gaussianReal 0 1)
    let D : Ω → (Option (Option (Fin 2)) → Option ι → ℤˣ) → ℝ := fun ω σ =>
      ∑ o, ∑ o', |∑ k ∈ s, n ω (σ o) k * n ω (σ o') k - if o = o' then ρ₀ else a ^ 2| +
        ∑ o, |n ω (σ o) k₀ - μ|
    let n₁ : ℝ := Fintype.card (Option (Fin 2))
    let n₂ : ℝ := Fintype.card (Option (Option (Fin 2)))
    let C₀ : ℝ := 2 * n₂ + 1 / 2 + 2 * n₂ * (|β| * (1 + |μ|) + |h none|) +
      (3 * β ^ 2 * n₂ ^ 2 + 1) * a ^ 2 / 2
    let C₁ : ℝ := (3 * β ^ 2 * n₂ ^ 2 + 1) / 2
    let K₁ : ℝ := (((|β| * 1 * n₁ + 1 + |β| * 1 * n₁) * |β| ^ 3 *
        (n₁ ^ 3 + 3 * n₁ ^ 2 + 8 * n₁) + 3 * |β| ^ 3 * 1 * (n₁ ^ 3 + n₁ ^ 2)) *
      (n₁ + 1) ^ 3) * (3 * Real.exp (4 * (n₁ + 1) * |β|))
    let Γ : Ω → ℝ := fun ω => ∫ σ, (4 * |β| * (|β| + 1) * (Fintype.card (Fin 2) + 1) ^ 2 * D ω σ +
      K₁ / 6 * ∑ k ∈ s, ∑ o, n ω (σ o) k ^ 4) ∂(Measure.pi fun _ => G ω)
    let ε : ℝ := Real.exp (C₀ + 28 * C₁) * ∫ ω, Γ ω ∂P +
      Real.exp (C₀ + 4 * C₁ * (3 + 4 * C₁) - Fintype.card ι) * √(∫ ω, Γ ω ^ 2 ∂P)
    |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        ∫ z, Real.tanh (Y z) ∂(gaussianReal 0 1)| ≤ ε ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * ((σ 1 none : ℤ) : ℝ)
        ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) - I₂| ≤ ε ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * x ω (σ 0) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        β * a ^ 2 * (1 - I₂) - β * (ρ₀ - a ^ 2)| ≤ ε ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * x ω (σ 1) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        β * a ^ 2 * (1 - I₂) - β * (ρ₀ - a ^ 2) * I₂| ≤ (1 + |β * (ρ₀ - a ^ 2)|) * ε := by
  intro N G n s x T Y I₂ D n₁ n₂ C₀ C₁ K₁ Γ ε
  obtain ⟨ha, hb, hc, hd⟩ :=
    abs_integral_integral_pi_hopfieldGibbs_option_sub_le k₀ hpiv hind hlaw β h μ a ρ₀
  have hZ : AEMeasurable (fun ω (p : Option ι × κ) => ζ p ω) P := by
    refine aemeasurable_pi_iff.2 fun p => ?_
    by_cases hp : p.2 = k₀
    · have hc : (fun ω => ζ p ω) = fun _ => 1 := funext fun ω => by
        rw [← hpiv p.1 ω, ← hp]
      rw [hc]
      exact aemeasurable_const
    · exact (hlaw ⟨p, hp⟩).aemeasurable
  -- `Γ` as a function of the pattern array
  let Γa : (Option ι × κ → ℤˣ) → ℝ := fun Z =>
    let m : (Option ι → ℤˣ) → κ → ℝ := fun σ k =>
      N⁻¹ * ∑ i, ((Z (some i, k) : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ)
    ∫ σ, (4 * |β| * (|β| + 1) * (Fintype.card (Fin 2) + 1) ^ 2 *
      (∑ o, ∑ o', |∑ k ∈ s, m (σ o) k * m (σ o') k - if o = o' then ρ₀ else a ^ 2| +
        ∑ o, |m (σ o) k₀ - μ|) + K₁ / 6 * ∑ k ∈ s, ∑ o, m (σ o) k ^ 4)
      ∂(Measure.pi fun _ => Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β h (fun i k => Z (i, k)) σ)
  have hΓa : Γ = fun ω => Γa fun p => ζ p ω := rfl
  have hK₁ : 0 ≤ K₁ := by simp only [K₁, n₁]; positivity
  have hΓ0 : ∀ ω, 0 ≤ Γ ω := fun ω => integral_nonneg fun σ => by
    simp only [D]
    positivity
  have hC₁ : 0 ≤ C₁ := by simp only [C₁]; positivity
  -- the cavity patterns form a pivot array on `ι × κ`
  have hinj : Function.Injective fun q : {p : ι × κ // p.2 ≠ k₀} =>
      (⟨(some q.1.1, q.1.2), q.2⟩ : {p : Option ι × κ // p.2 ≠ k₀}) := fun q₁ q₂ hq => by
    simp only [Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at hq
    exact Subtype.ext (Prod.ext hq.1 hq.2)
  obtain ⟨-, hle⟩ := integral_le_of_le_exp_mul_iSup_norm_sq_hopfieldMagnetization k₀
    (ζ := fun q ω => ζ (some q.1, q.2) ω) (Fintype.card_pos_iff.2 sorry)
    (fun i ω => hpiv (some i) ω) (hind.precomp hinj) (fun q => hlaw ⟨_, q.2⟩) hM hC₁
    (Φ := fun ω => Real.exp (C₀ + C₁ * T ω) * Γ ω) (Γ := Γ) (Γ₂ := fun ω => Γ ω ^ 2)
    (fun ω => mul_nonneg (Real.exp_pos _).le (hΓ0 ω)) sorry (fun ω => le_rfl) hΓ0 sorry
    (fun ω => le_rfl) sorry
  sorry

end SpinGlasses
