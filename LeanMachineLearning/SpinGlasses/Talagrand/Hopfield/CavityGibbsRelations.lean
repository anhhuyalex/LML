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
    (Ψ : (R → Option ι → ℤˣ) → ℝ)
    {N : ℝ} (hN : N = Fintype.card ι + 1)
    {n : (ι → ℤˣ) → κ → ℝ} (hn : n = fun ρ k =>
        N⁻¹ * ∑ i, (((η (some i) k : ℤˣ) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ))
    {A : (ι → ℤˣ) → ℝ} (hA : A = fun ρ =>
        β * N / 2 * ∑ k, n ρ k ^ 2 + ∑ i, h (some i) * ((ρ i : ℤ) : ℝ)) :
    ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β h η σ) =
      ∫ x, Ψ (fun r o => o.elim (x r).2 (x r).1) ∂(Measure.pi fun _ : R =>
        hopfieldCavityPath A (fun k ρ => n ρ k) (fun ρ => n ρ k₀)
          (Finset.univ.filter (· ≠ k₀)) β (h none) μ a 1 (fun k => ((η none k : ℤ) : ℝ)) z) := by
  subst hA hn hN
  have key := integral_pi_hopfieldGibbs_option_eq (R := R) β h η Ψ rfl rfl rfl rfl
  rw [key, hopfieldCavityPath_one]
  have hsplit : ∀ f : κ → ℝ, ∑ k, (((η none k : ℤˣ) : ℤ) : ℝ) * f k =
      ∑ k ∈ Finset.univ.filter (· ≠ k₀), (((η none k : ℤˣ) : ℤ) : ℝ) * f k + f k₀ := fun f => by
    rw [← Finset.sum_filter_not_add_sum_filter Finset.univ (· ≠ k₀), add_comm]
    simp [Finset.filter_eq', hη]
  simp only [hsplit]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Averaging the last pattern row** (Talagrand, (4.181) at `t = 1`). For the pivot pattern
array on `Option ι × κ`, the disorder average of a Gibbs average on `Option ι` equals the disorder
average, over the cavity rows `η_{some i, ·}`, of the average over a uniform sign vector `e` of the
cavity path at `t = 1` with last row `e`. The observable `Ψ c e σ` may depend on the cavity rows
`c` and on the last row `e`, but not on its pivot entry `e_{k₀}`, which the path ignores too. -/
theorem integral_integral_pi_hopfieldGibbs_option_eq {R : Type*} [Fintype R] (k₀ : κ)
    {ζ : Option ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun q : {p : Option ι × κ // p.2 ≠ k₀} => ζ q.val) P)
    (hlaw : ∀ q : {p : Option ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn Set.univ) P)
    (β : ℝ) (h : Option ι → ℝ) (μ a z : ℝ)
    (Ψ : (ι × κ → ℤˣ) → (κ → ℤˣ) → (R → Option ι → ℤˣ) → ℝ)
    (hΨ : ∀ c e σ, Ψ c (Function.update e k₀ 1) σ = Ψ c e σ)
    {N : ℝ} (hN : N = Fintype.card ι + 1)
    {n : Ω → (ι → ℤˣ) → κ → ℝ} (hn : n = fun ω ρ k =>
        N⁻¹ * ∑ i, ((ζ (some i, k) ω : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ))
    {A : Ω → (ι → ℤˣ) → ℝ} (hA : A = fun ω ρ =>
        β * N / 2 * ∑ k, n ω ρ k ^ 2 + ∑ i, h (some i) * ((ρ i : ℤ) : ℝ)) :
    ∫ ω, ∫ σ, Ψ (fun q => ζ (some q.1, q.2) ω) (fun k => ζ (none, k) ω) σ
        ∂(Measure.pi fun _ : R => Measure.count.tilted fun σ =>
          -hopfieldHamiltonian β h (fun i k => ζ (i, k) ω) σ) ∂P =
      ∫ ω, ∫ e, ∫ x, Ψ (fun q => ζ (some q.1, q.2) ω) e (fun r o => o.elim (x r).2 (x r).1)
        ∂(Measure.pi fun _ : R =>
          hopfieldCavityPath (A ω) (fun k ρ => n ω ρ k) (fun ρ => n ω ρ k₀)
            (Finset.univ.filter (· ≠ k₀)) β (h none) μ a 1 (fun k => ((e k : ℤ) : ℝ)) z)
        ∂(Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) ∂P := by
  subst hA hn hN
  set N : ℝ := (Fintype.card ι + 1 : ℝ)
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
    (hpiv none ω) μ a z (Ψ (fun q => ζ (some q.1, q.2) ω) (fun k => ζ (none, k) ω)) rfl rfl rfl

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
    (hind : iIndepFun (fun q : {p : Option ι × κ // p.2 ≠ k₀} => ζ q.val) P)
    (hlaw : ∀ q : {p : Option ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn Set.univ) P)
    (β : ℝ) (h : Option ι → ℝ) (μ a ρ₀ : ℝ)
    {N : ℝ} (hN : N = Fintype.card ι + 1)
    {G : Ω → Measure (Option ι → ℤˣ)} (hG : G = fun ω =>
        Measure.count.tilted fun σ => -hopfieldHamiltonian β h (fun i k => ζ (i, k) ω) σ)
    {n : Ω → (Option ι → ℤˣ) → κ → ℝ} (hn : n = fun ω σ k =>
        N⁻¹ * ∑ i, ((ζ (some i, k) ω : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ))
    {s : Finset κ} (hs : s = Finset.univ.filter (· ≠ k₀))
    {x : Ω → (Option ι → ℤˣ) → ℝ} (hx : x = fun ω σ =>
        ∑ k ∈ s, ((ζ (none, k) ω : ℤ) : ℝ) * n ω σ k)
    {T : Ω → ℝ} (hT : T = fun ω =>
        ⨆ ρ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (some i, k) ω) ρ‖ ^ 2)
    {Y : ℝ → ℝ} (hY : Y = fun z => β * a * z + (β * μ + h none))
    {I₂ : ℝ} (hI₂ : I₂ = ∫ z, Real.tanh (Y z) ^ 2 ∂(gaussianReal 0 1))
    {D : Ω → (Option (Option (Fin 2)) → Option ι → ℤˣ) → ℝ} (hD : D = fun ω σ =>
        ∑ o, ∑ o', |∑ k ∈ s, n ω (σ o) k * n ω (σ o') k - if o = o' then ρ₀ else a ^ 2| +
          ∑ o, |n ω (σ o) k₀ - μ|)
    {n₁ : ℝ} (hn₁ : n₁ = Fintype.card (Option (Fin 2)))
    {n₂ : ℝ} (hn₂ : n₂ = Fintype.card (Option (Option (Fin 2))))
    {C₀ : ℝ} (hC₀ : C₀ = 2 * n₂ + 1 / 2 + 2 * n₂ * (|β| * (1 + |μ|) + |h none|) +
        (3 * β ^ 2 * n₂ ^ 2 + 1) * a ^ 2 / 2)
    {C₁ : ℝ} (hC₁ : C₁ = (3 * β ^ 2 * n₂ ^ 2 + 1) / 2)
    {K₁ : ℝ} (hK₁ : K₁ = (((|β| * 1 * n₁ + 1 + |β| * 1 * n₁) * |β| ^ 3 *
          (n₁ ^ 3 + 3 * n₁ ^ 2 + 8 * n₁) + 3 * |β| ^ 3 * 1 * (n₁ ^ 3 + n₁ ^ 2)) *
        (n₁ + 1) ^ 3) * (3 * Real.exp (4 * (n₁ + 1) * |β|)))
    {Γ : Ω → ℝ}
    (hΓ : Γ = fun ω => ∫ σ, (4 * |β| * (|β| + 1) * (Fintype.card (Fin 2) + 1) ^ 2 * D ω σ +
        K₁ / 6 * ∑ k ∈ s, ∑ o, n ω (σ o) k ^ 4) ∂(Measure.pi fun _ => G ω))
    {ε : ℝ} (hε : ε = ∫ ω, Real.exp (C₀ + C₁ * T ω) * Γ ω ∂P) :
    |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        ∫ z, Real.tanh (Y z) ∂(gaussianReal 0 1)| ≤ ε ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * ((σ 1 none : ℤ) : ℝ)
        ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) - I₂| ≤ ε ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * x ω (σ 0) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        β * a ^ 2 * (1 - I₂) - β * (ρ₀ - a ^ 2)| ≤ ε ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * x ω (σ 1) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        β * a ^ 2 * (1 - I₂) - β * (ρ₀ - a ^ 2) * I₂| ≤ (1 + |β * (ρ₀ - a ^ 2)|) * ε := by
  subst hε hΓ hK₁ hC₁ hC₀ hn₂ hn₁ hD hI₂ hY hT hx hs hn hG hN
  set N : ℝ := (Fintype.card ι + 1 : ℝ)
  set G : Ω → Measure (Option ι → ℤˣ) := fun ω =>
    Measure.count.tilted fun σ => -hopfieldHamiltonian β h (fun i k => ζ (i, k) ω) σ
  set n : Ω → (Option ι → ℤˣ) → κ → ℝ := fun ω σ k =>
    N⁻¹ * ∑ i, ((ζ (some i, k) ω : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ)
  set s : Finset κ := Finset.univ.filter (· ≠ k₀)
  set x : Ω → (Option ι → ℤˣ) → ℝ := fun ω σ =>
    ∑ k ∈ s, ((ζ (none, k) ω : ℤ) : ℝ) * n ω σ k
  set T : Ω → ℝ := fun ω =>
    ⨆ ρ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (some i, k) ω) ρ‖ ^ 2
  set D : Ω → (Option (Option (Fin 2)) → Option ι → ℤˣ) → ℝ := fun ω σ =>
    ∑ o, ∑ o', |∑ k ∈ s, n ω (σ o) k * n ω (σ o') k - if o = o' then ρ₀ else a ^ 2| +
      ∑ o, |n ω (σ o) k₀ - μ|
  set n₁ : ℝ := (Fintype.card (Option (Fin 2)) : ℝ)
  set n₂ : ℝ := (Fintype.card (Option (Option (Fin 2))) : ℝ)
  set C₀ : ℝ := 2 * n₂ + 1 / 2 + 2 * n₂ * (|β| * (1 + |μ|) + |h none|) +
    (3 * β ^ 2 * n₂ ^ 2 + 1) * a ^ 2 / 2
  set C₁ : ℝ := (3 * β ^ 2 * n₂ ^ 2 + 1) / 2
  set K₁ : ℝ := (((|β| * 1 * n₁ + 1 + |β| * 1 * n₁) * |β| ^ 3 *
      (n₁ ^ 3 + 3 * n₁ ^ 2 + 8 * n₁) + 3 * |β| ^ 3 * 1 * (n₁ ^ 3 + n₁ ^ 2)) *
    (n₁ + 1) ^ 3) * (3 * Real.exp (4 * (n₁ + 1) * |β|))
  set Γ : Ω → ℝ := fun ω => ∫ σ, (4 * |β| * (|β| + 1) * (Fintype.card (Fin 2) + 1) ^ 2 * D ω σ +
    K₁ / 6 * ∑ k ∈ s, ∑ o, n ω (σ o) k ^ 4) ∂(Measure.pi fun _ => G ω)
  set ε : ℝ := ∫ ω, Real.exp (C₀ + C₁ * T ω) * Γ ω ∂P
  have hN : (Fintype.card ι : ℝ) ≤ N := by simp only [N]; linarith
  have hZ := aemeasurable_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  -- the four relations at fixed disorder `Z`
  have rel := fun Z : Option ι × κ → ℤˣ =>
    abs_integral_pi_hopfieldCavityPath_one_sub_le
      (fun ρ : ι → ℤˣ =>
        β * N / 2 * ∑ k, (N⁻¹ * ∑ i, ((Z (some i, k) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ)) ^ 2 +
        ∑ i, h (some i) * ((ρ i : ℤ) : ℝ))
      (fun k (ρ : ι → ℤˣ) => N⁻¹ * ∑ i, ((Z (some i, k) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ))
      (fun ρ : ι → ℤˣ => N⁻¹ * ∑ i, ((Z (some i, k₀) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ)) s β (h none)
      μ a ρ₀
      (Cw := 1) (T := ⨆ ρ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => Z (some i, k)) ρ‖ ^ 2)
      (fun k _ ρ => abs_inv_mul_units_dotProduct_le_one hN (fun i => Z (some i, k)) ρ)
      (fun ρ => abs_inv_mul_units_dotProduct_le_one hN (fun i => Z (some i, k₀)) ρ)
      (fun ρ => sum_sq_inv_mul_sum_le_iSup_norm_sq_hopfieldMagnetization
        (fun i k => Z (some i, k)) hN s ρ) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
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
    hind hlaw β h μ a 0 Ψ (fun _ _ _ => rfl) rfl rfl rfl
  have hexp : ∀ t, Real.exp (C₀ + C₁ * t) = Real.exp (2 * n₂ + 1 / 2 +
      2 * n₂ * (|β| * (1 + |μ|) + |h none|) + (3 * β ^ 2 * n₂ ^ 2 + 1) * (t + a ^ 2) / 2) :=
    fun t => by congr 1; simp only [C₀, C₁]; ring
  have hF1 := integral_integral_pi_hopfieldGibbs_option_eq (R := Fin 2) k₀ hpiv hind hlaw β h μ a 0
  have e1 := hF1 (fun _ _ σ => ((σ 0 none : ℤ) : ℝ)) (fun _ _ _ => rfl) rfl rfl rfl
  have e2 := hF1 (fun _ _ σ => ((σ 0 none : ℤ) : ℝ) * ((σ 1 none : ℤ) : ℝ))
    (fun _ _ _ => rfl) rfl rfl rfl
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
    (N⁻¹ * ∑ i, ((c (i, k) : ℤ) : ℝ) * ((σ 0 (some i) : ℤ) : ℝ))) (hx 0) rfl rfl rfl
  have e4 := hF1 (fun c e σ => ((σ 0 none : ℤ) : ℝ) * ∑ k ∈ s, (((e k : ℤˣ) : ℤ) : ℝ) *
    (N⁻¹ * ∑ i, ((c (i, k) : ℤ) : ℝ) * ((σ 1 (some i) : ℤ) : ℝ))) (hx 1) rfl rfl rfl
  dsimp only at e1 e2 e3 e4
  rw [e1, e2, e3, e4]
  simp only [sub_sub]
  have hle {f E : (Option ι × κ → ℤˣ) → ℝ} {c : ℝ} (hf : ∀ Z, |f Z - c| ≤ E Z) :=
    abs_integral_comp_sub_le_integral_comp hZ hf
  -- the four errors are averages of the same function of the disorder
  refine (fun hfin => ⟨(hle fun Z => (rel Z).1).trans_eq hfin,
    (hle fun Z => (rel Z).2.1).trans_eq hfin, (hle fun Z => (rel Z).2.2.1).trans_eq hfin,
    (hle fun Z => (rel Z).2.2.2).trans_eq ((integral_const_mul _ _).trans
      (congrArg _ hfin))⟩) ?_
  beta_reduce
  rw [hεG, key]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Ψ, hexp, Option.elim_some, K₁, n₁, n₂, integral_const_mul,
    integral_add Integrable.of_finite Integrable.of_finite, integral_finsetSum,
    Integrable.of_finite, implies_true]
  rfl

/-- **The four cavity relations with error `K ν(|S - r| + |S - ρ| + |n₁ - μ| + ∑ n_k⁴)`**
(Talagrand, Lemma 4.6.5, Corollary 4.6.6 and (4.210) under the disorder average). Under the
hypotheses of `abs_integral_integral_pi_hopfieldGibbs_option_sub_le` and the load condition
`M ≤ card ι`, the four relations hold with error
`exp(C₀ + 28 C₁) (c₁ (16 (A₁ + A₂) + 4 A₃) + 4 K₁ A₄ / 6) + exp(C₀ + 4C₁(3 + 4C₁) - card ι) B`,
where `A₁ = ν(|∑_{k ≠ k₀} n_k² - ρ₀|)`, `A₂ = ν(|∑_{k ≠ k₀} n_k(σ¹) n_k(σ²) - a²|)`,
`A₃ = ν(|n_{k₀} - μ|)` and `A₄ = ν(∑_{k ≠ k₀} n_k⁴)` are averages over one or two replicas, and
`B = c₁ (16 (M + |ρ₀| + a²) + 4 (1 + |μ|)) + 4 K₁ M / 6` bounds the four-replica error weight.
The factor `exp(C₁ T)` is removed by `integral_le_of_le_exp_mul_iSup_norm_sq_hopfieldMagnetization`
applied to the cavity patterns. -/
theorem abs_integral_integral_pi_hopfieldGibbs_option_sub_le_of_card_le (k₀ : κ)
    {ζ : Option ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun q : {p : Option ι × κ // p.2 ≠ k₀} => ζ q.val) P)
    (hlaw : ∀ q : {p : Option ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn Set.univ) P)
    (hM : Fintype.card κ ≤ Fintype.card ι) (β : ℝ) (h : Option ι → ℝ) (μ a ρ₀ : ℝ)
    {N : ℝ} (hN : N = Fintype.card ι + 1)
    {G : Ω → Measure (Option ι → ℤˣ)} (hG : G = fun ω =>
        Measure.count.tilted fun σ => -hopfieldHamiltonian β h (fun i k => ζ (i, k) ω) σ)
    {n : Ω → (Option ι → ℤˣ) → κ → ℝ} (hn : n = fun ω σ k =>
        N⁻¹ * ∑ i, ((ζ (some i, k) ω : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ))
    {s : Finset κ} (hs : s = Finset.univ.filter (· ≠ k₀))
    {x : Ω → (Option ι → ℤˣ) → ℝ} (hx : x = fun ω σ =>
        ∑ k ∈ s, ((ζ (none, k) ω : ℤ) : ℝ) * n ω σ k)
    {Y : ℝ → ℝ} (hY : Y = fun z => β * a * z + (β * μ + h none))
    {I₂ : ℝ} (hI₂ : I₂ = ∫ z, Real.tanh (Y z) ^ 2 ∂(gaussianReal 0 1))
    {A₁ : ℝ} (hA₁ : A₁ = ∫ ω, ∫ σ, |∑ k ∈ s, n ω σ k ^ 2 - ρ₀| ∂G ω ∂P)
    {A₂ : ℝ} (hA₂ : A₂ = ∫ ω, ∫ y, |∑ k ∈ s, n ω y.1 k * n ω y.2 k - a ^ 2| ∂(G ω).prod (G ω) ∂P)
    {A₃ : ℝ} (hA₃ : A₃ = ∫ ω, ∫ σ, |n ω σ k₀ - μ| ∂G ω ∂P)
    {A₄ : ℝ} (hA₄ : A₄ = ∫ ω, ∫ σ, ∑ k ∈ s, n ω σ k ^ 4 ∂G ω ∂P)
    {n₁ : ℝ} (hn₁ : n₁ = Fintype.card (Option (Fin 2)))
    {n₂ : ℝ} (hn₂ : n₂ = Fintype.card (Option (Option (Fin 2))))
    {C₀ : ℝ} (hC₀ : C₀ = 2 * n₂ + 1 / 2 + 2 * n₂ * (|β| * (1 + |μ|) + |h none|) +
        (3 * β ^ 2 * n₂ ^ 2 + 1) * a ^ 2 / 2)
    {C₁ : ℝ} (hC₁ : C₁ = (3 * β ^ 2 * n₂ ^ 2 + 1) / 2)
    {K₁ : ℝ} (hK₁ : K₁ = (((|β| * 1 * n₁ + 1 + |β| * 1 * n₁) * |β| ^ 3 *
          (n₁ ^ 3 + 3 * n₁ ^ 2 + 8 * n₁) + 3 * |β| ^ 3 * 1 * (n₁ ^ 3 + n₁ ^ 2)) *
        (n₁ + 1) ^ 3) * (3 * Real.exp (4 * (n₁ + 1) * |β|)))
    {c₁ : ℝ} (hc₁ : c₁ = 4 * |β| * (|β| + 1) * (Fintype.card (Fin 2) + 1) ^ 2)
    {ε : ℝ}
    (hε : ε = Real.exp (C₀ + 28 * C₁) * (c₁ * (16 * (A₁ + A₂) + 4 * A₃) + K₁ / 6 * (4 * A₄)) +
        Real.exp (C₀ + 4 * C₁ * (3 + 4 * C₁) - Fintype.card ι) *
          (c₁ * (16 * (Fintype.card κ + |ρ₀| + a ^ 2) + 4 * (1 + |μ|)) +
            K₁ / 6 * (4 * Fintype.card κ))) :
    |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        ∫ z, Real.tanh (Y z) ∂(gaussianReal 0 1)| ≤ ε ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * ((σ 1 none : ℤ) : ℝ)
        ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) - I₂| ≤ ε ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * x ω (σ 0) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        β * a ^ 2 * (1 - I₂) - β * (ρ₀ - a ^ 2)| ≤ ε ∧
      |(∫ ω, ∫ σ, ((σ 0 none : ℤ) : ℝ) * x ω (σ 1) ∂(Measure.pi fun _ : Fin 2 => G ω) ∂P) -
        β * a ^ 2 * (1 - I₂) - β * (ρ₀ - a ^ 2) * I₂| ≤ (1 + |β * (ρ₀ - a ^ 2)|) * ε := by
  subst hε hc₁ hK₁ hC₁ hC₀ hn₂ hn₁ hA₄ hA₃ hA₂ hA₁ hI₂ hY hx hs hn hG hN
  set N : ℝ := (Fintype.card ι + 1 : ℝ)
  set G : Ω → Measure (Option ι → ℤˣ) := fun ω =>
    Measure.count.tilted fun σ => -hopfieldHamiltonian β h (fun i k => ζ (i, k) ω) σ
  set n : Ω → (Option ι → ℤˣ) → κ → ℝ := fun ω σ k =>
    N⁻¹ * ∑ i, ((ζ (some i, k) ω : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ)
  set s : Finset κ := Finset.univ.filter (· ≠ k₀)
  set A₁ : ℝ := ∫ ω, ∫ σ, |∑ k ∈ s, n ω σ k ^ 2 - ρ₀| ∂G ω ∂P
  set A₂ : ℝ := ∫ ω, ∫ y, |∑ k ∈ s, n ω y.1 k * n ω y.2 k - a ^ 2| ∂(G ω).prod (G ω) ∂P
  set A₃ : ℝ := ∫ ω, ∫ σ, |n ω σ k₀ - μ| ∂G ω ∂P
  set A₄ : ℝ := ∫ ω, ∫ σ, ∑ k ∈ s, n ω σ k ^ 4 ∂G ω ∂P
  set n₁ : ℝ := (Fintype.card (Option (Fin 2)) : ℝ)
  set n₂ : ℝ := (Fintype.card (Option (Option (Fin 2))) : ℝ)
  set C₀ : ℝ := 2 * n₂ + 1 / 2 + 2 * n₂ * (|β| * (1 + |μ|) + |h none|) +
    (3 * β ^ 2 * n₂ ^ 2 + 1) * a ^ 2 / 2
  set C₁ : ℝ := (3 * β ^ 2 * n₂ ^ 2 + 1) / 2
  set K₁ : ℝ := (((|β| * 1 * n₁ + 1 + |β| * 1 * n₁) * |β| ^ 3 *
      (n₁ ^ 3 + 3 * n₁ ^ 2 + 8 * n₁) + 3 * |β| ^ 3 * 1 * (n₁ ^ 3 + n₁ ^ 2)) *
    (n₁ + 1) ^ 3) * (3 * Real.exp (4 * (n₁ + 1) * |β|))
  set c₁ : ℝ := 4 * |β| * (|β| + 1) * (Fintype.card (Fin 2) + 1) ^ 2
  set ε : ℝ := Real.exp (C₀ + 28 * C₁) * (c₁ * (16 * (A₁ + A₂) + 4 * A₃) + K₁ / 6 * (4 * A₄)) +
    Real.exp (C₀ + 4 * C₁ * (3 + 4 * C₁) - Fintype.card ι) *
      (c₁ * (16 * (Fintype.card κ + |ρ₀| + a ^ 2) + 4 * (1 + |μ|)) +
        K₁ / 6 * (4 * Fintype.card κ))
  obtain ⟨ha, hb, hc, hd⟩ :=
    abs_integral_integral_pi_hopfieldGibbs_option_sub_le k₀ hpiv hind hlaw β h μ a ρ₀ rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hZ := aemeasurable_pivot_array k₀ hpiv fun q => (hlaw q).aemeasurable
  have hN : (Fintype.card ι : ℝ) ≤ N := by simp only [N]; linarith
  -- the four-replica error weight `Γ`, and the same as a function of the pattern array
  let D : Ω → (Option (Option (Fin 2)) → Option ι → ℤˣ) → ℝ := fun ω σ =>
    ∑ o, ∑ o', |∑ k ∈ s, n ω (σ o) k * n ω (σ o') k - if o = o' then ρ₀ else a ^ 2| +
      ∑ o, |n ω (σ o) k₀ - μ|
  let Γ : Ω → ℝ := fun ω => ∫ σ, (c₁ * D ω σ + K₁ / 6 * ∑ k ∈ s, ∑ o, n ω (σ o) k ^ 4)
    ∂(Measure.pi fun _ => G ω)
  let Γa : (Option ι × κ → ℤˣ) → ℝ := fun Z =>
    let m : (Option ι → ℤˣ) → κ → ℝ := fun σ k =>
      N⁻¹ * ∑ i, ((Z (some i, k) : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ)
    ∫ σ, (c₁ * (∑ o, ∑ o', |∑ k ∈ s, m (σ o) k * m (σ o') k - if o = o' then ρ₀ else a ^ 2| +
        ∑ o, |m (σ o) k₀ - μ|) + K₁ / 6 * ∑ k ∈ s, ∑ o, m (σ o) k ^ 4)
      ∂(Measure.pi fun _ : Option (Option (Fin 2)) => Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β h (fun i k => Z (i, k)) σ)
  have hΓ0 : ∀ ω, 0 ≤ Γ ω := fun ω => integral_nonneg fun σ => by
    simp only [D]
    positivity
  have hC₁ : 0 ≤ C₁ := by simp only [C₁]; positivity
  -- the cavity patterns form a pivot array on `ι × κ`
  have hinj : Function.Injective fun q : {p : ι × κ // p.2 ≠ k₀} =>
      (⟨(some q.val.1, q.val.2), q.property⟩ : {p : Option ι × κ // p.2 ≠ k₀}) := fun q₁ q₂ hq => by
    simp only [Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at hq
    exact Subtype.ext (Prod.ext hq.1 hq.2)
  obtain ⟨-, hle⟩ := integral_le_of_le_exp_mul_iSup_norm_sq_hopfieldMagnetization k₀
    (ζ := fun q ω => ζ (some q.1, q.2) ω) ((Fintype.card_pos_iff.2 ⟨k₀⟩).trans_le hM)
    (fun i ω => hpiv (some i) ω) (hind.precomp hinj) (fun q => hlaw ⟨_, q.property⟩) hM hC₁
    (Φ := fun ω => Real.exp (C₀ + C₁ *
      ⨆ ρ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (some i, k) ω) ρ‖ ^ 2) * Γ ω)
    (Γ := Γ) (Γ₂ := fun ω => Γ ω ^ 2) (fun ω => mul_nonneg (Real.exp_pos _).le (hΓ0 ω))
    (integrable_comp_of_finite hZ fun Z => Real.exp (C₀ + C₁ *
      ⨆ ρ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => Z (some i, k)) ρ‖ ^ 2) *
        Γa Z).aestronglyMeasurable
    (fun ω => le_rfl) hΓ0 (integrable_comp_of_finite hZ Γa).aestronglyMeasurable
    (fun ω => le_rfl) (integrable_comp_of_finite hZ fun Z => Γa Z ^ 2)
  -- `E Γ` through one- and two-replica averages, and a deterministic bound on `Γ`
  let a₁ : Ω → ℝ := fun ω => ∫ σ, |∑ k ∈ s, n ω σ k ^ 2 - ρ₀| ∂G ω
  let a₂ : Ω → ℝ := fun ω => ∫ y, |∑ k ∈ s, n ω y.1 k * n ω y.2 k - a ^ 2| ∂(G ω).prod (G ω)
  let a₃ : Ω → ℝ := fun ω => ∫ σ, |n ω σ k₀ - μ| ∂G ω
  let a₄ : Ω → ℝ := fun ω => ∫ σ, ∑ k ∈ s, n ω σ k ^ 4 ∂G ω
  have hcard : (Fintype.card (Option (Option (Fin 2))) : ℝ) = 4 := by
    simp only [Fintype.card_option, Fintype.card_fin]; norm_num
  have hpt : ∀ ω, Γ ω ≤ c₁ * (16 * (a₁ ω + a₂ ω) + 4 * a₃ ω) + K₁ / 6 * (4 * a₄ ω) := by
    intro ω
    have hev : ∀ (f : (Option ι → ℤˣ) → ℝ) (o : Option (Option (Fin 2))),
        ∫ σ, f (σ o) ∂(Measure.pi fun _ => G ω) = ∫ σ, f σ ∂G ω := fun f o =>
      integral_pi_eval (G ω) o f Measurable.of_discrete.aestronglyMeasurable
    have hpr : ∀ (φ : (Option ι → ℤˣ) → (Option ι → ℤˣ) → ℝ) {o o' : Option (Option (Fin 2))},
        o ≠ o' → ∫ σ, φ (σ o) (σ o') ∂(Measure.pi fun _ => G ω) =
          ∫ y, φ y.1 y.2 ∂(G ω).prod (G ω) :=
      fun φ _ _ hoo => integral_pi_pair_eq_prod (G ω) hoo φ Measurable.of_discrete
    have ha₁ : 0 ≤ a₁ ω := integral_nonneg fun _ => abs_nonneg _
    have ha₂ : 0 ≤ a₂ ω := integral_nonneg fun _ => abs_nonneg _
    have t1 : ∀ o o' : Option (Option (Fin 2)), ∫ σ, |∑ k ∈ s, n ω (σ o) k * n ω (σ o') k -
        if o = o' then ρ₀ else a ^ 2| ∂(Measure.pi fun _ => G ω) ≤ a₁ ω + a₂ ω := by
      intro o o'
      by_cases hoo : o = o'
      · subst hoo
        simp only [↓reduceIte, ← sq]
        rw [hev (fun τ => |∑ k ∈ s, n ω τ k ^ 2 - ρ₀|) o]
        exact le_add_of_nonneg_right ha₂
      · simp only [hoo, ↓reduceIte]
        rw [hpr (fun τ τ' => |∑ k ∈ s, n ω τ k * n ω τ' k - a ^ 2|) hoo]
        exact le_add_of_nonneg_left ha₁
    have s1 : ∑ o : Option (Option (Fin 2)), ∑ o' : Option (Option (Fin 2)),
        ∫ σ, |∑ k ∈ s, n ω (σ o) k * n ω (σ o') k - if o = o' then ρ₀ else a ^ 2|
          ∂(Measure.pi fun _ => G ω) ≤ 16 * (a₁ ω + a₂ ω) := by
      refine (Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun o' _ => t1 o o').trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      ring
    have s2 : ∑ o : Option (Option (Fin 2)), ∫ σ, |n ω (σ o) k₀ - μ|
        ∂(Measure.pi fun _ => G ω) = 4 * a₃ ω := by
      rw [Finset.sum_congr rfl fun o _ => hev (fun τ => |n ω τ k₀ - μ|) o]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, a₃]
    have s3 : ∑ k ∈ s, ∑ o : Option (Option (Fin 2)), ∫ σ, n ω (σ o) k ^ 4
        ∂(Measure.pi fun _ => G ω) = 4 * a₄ ω := by
      simp only [a₄]
      rw [integral_finsetSum _ fun _ _ => Integrable.of_finite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl fun o _ => hev (fun τ => n ω τ k ^ 4) o]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have e : Γ ω = c₁ * (∑ o : Option (Option (Fin 2)), ∑ o' : Option (Option (Fin 2)),
        ∫ σ, |∑ k ∈ s, n ω (σ o) k * n ω (σ o') k - if o = o' then ρ₀ else a ^ 2|
          ∂(Measure.pi fun _ => G ω) +
        ∑ o : Option (Option (Fin 2)), ∫ σ, |n ω (σ o) k₀ - μ| ∂(Measure.pi fun _ => G ω)) +
        K₁ / 6 * ∑ k ∈ s, ∑ o : Option (Option (Fin 2)), ∫ σ, n ω (σ o) k ^ 4
          ∂(Measure.pi fun _ => G ω) := by
      simp only [Γ, D, integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
        integral_finsetSum, Integrable.of_finite, implies_true]
    rw [e, s2, s3]
    gcongr
  have hZi := fun F : (Option ι × κ → ℤˣ) → ℝ => integrable_comp_of_finite hZ F
  let Gz : (Option ι × κ → ℤˣ) → Measure (Option ι → ℤˣ) := fun Z =>
    Measure.count.tilted fun σ => -hopfieldHamiltonian β h (fun i k => Z (i, k)) σ
  let nz : (Option ι × κ → ℤˣ) → (Option ι → ℤˣ) → κ → ℝ := fun Z σ k =>
    N⁻¹ * ∑ i, ((Z (some i, k) : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ)
  have i₁ : Integrable a₁ P := hZi fun Z => ∫ σ, |∑ k ∈ s, nz Z σ k ^ 2 - ρ₀| ∂Gz Z
  have i₂ : Integrable a₂ P := hZi fun Z =>
    ∫ y, |∑ k ∈ s, nz Z y.1 k * nz Z y.2 k - a ^ 2| ∂(Gz Z).prod (Gz Z)
  have i₃ : Integrable a₃ P := hZi fun Z => ∫ σ, |nz Z σ k₀ - μ| ∂Gz Z
  have i₄ : Integrable a₄ P := hZi fun Z => ∫ σ, ∑ k ∈ s, nz Z σ k ^ 4 ∂Gz Z
  have j₁ : Integrable (fun ω => 16 * (a₁ ω + a₂ ω)) P := (i₁.add i₂).const_mul 16
  have j₃ : Integrable (fun ω => 4 * a₃ ω) P := i₃.const_mul 4
  have jA : Integrable (fun ω => c₁ * (16 * (a₁ ω + a₂ ω) + 4 * a₃ ω)) P :=
    (j₁.add j₃).const_mul c₁
  have jB : Integrable (fun ω => K₁ / 6 * (4 * a₄ ω)) P := (i₄.const_mul 4).const_mul _
  have hEΓ : ∫ ω, Γ ω ∂P ≤ c₁ * (16 * (A₁ + A₂) + 4 * A₃) + K₁ / 6 * (4 * A₄) := by
    have jAB : Integrable (fun ω => c₁ * (16 * (a₁ ω + a₂ ω) + 4 * a₃ ω) +
        K₁ / 6 * (4 * a₄ ω)) P := jA.add jB
    refine (integral_mono (hZi Γa) jAB hpt).trans_eq ?_
    rw [integral_add jA jB, integral_const_mul, integral_const_mul, integral_add j₁ j₃,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_add i₁ i₂]
  -- the deterministic bound on `Γ`
  set B : ℝ := c₁ * (16 * (Fintype.card κ + |ρ₀| + a ^ 2) + 4 * (1 + |μ|)) +
    K₁ / 6 * (4 * Fintype.card κ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hs : (s.card : ℝ) ≤ Fintype.card κ := by exact_mod_cast Finset.card_le_univ s
  have hΓle : ∀ ω, Γ ω ≤ B := by
    intro ω
    have hn1 : ∀ τ k, |n ω τ k| ≤ 1 := fun τ k =>
      abs_inv_mul_units_dotProduct_le_one hN (fun i => ζ (some i, k) ω) (fun i => τ (some i))
    have hS : ∀ τ τ', |∑ k ∈ s, n ω τ k * n ω τ' k| ≤ Fintype.card κ := fun τ τ' => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hs)
      refine (Finset.sum_le_sum fun k _ =>
        (?_ : |n ω τ k * n ω τ' k| ≤ 1)).trans_eq (by simp)
      exact (abs_mul_le_mul_of_abs_le (hn1 τ k) (hn1 τ' k)).trans_eq (one_mul 1)
    have hint : ∀ σ : Option (Option (Fin 2)) → Option ι → ℤˣ,
        c₁ * D ω σ + K₁ / 6 * ∑ k ∈ s, ∑ o, n ω (σ o) k ^ 4 ≤ B := fun σ => by
      have hD : D ω σ ≤ 16 * (Fintype.card κ + |ρ₀| + a ^ 2) + 4 * (1 + |μ|) := by
        have t : ∀ o o', |∑ k ∈ s, n ω (σ o) k * n ω (σ o') k - if o = o' then ρ₀ else a ^ 2| ≤
            Fintype.card κ + |ρ₀| + a ^ 2 := fun o o' => by
          refine (abs_sub _ _).trans ?_
          have hc : |if o = o' then ρ₀ else a ^ 2| ≤ |ρ₀| + a ^ 2 := by
            split_ifs
            · exact le_add_of_nonneg_right (sq_nonneg a)
            · rw [abs_of_nonneg (sq_nonneg a)]; exact le_add_of_nonneg_left (abs_nonneg ρ₀)
          exact (add_le_add (hS (σ o) (σ o')) hc).trans_eq (add_assoc _ _ _).symm
        have t' : ∀ o, |n ω (σ o) k₀ - μ| ≤ 1 + |μ| := fun o =>
          (abs_sub _ _).trans (add_le_add (hn1 (σ o) k₀) le_rfl)
        simp only [D]
        refine (add_le_add (Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun o' _ => t o o')
          (Finset.sum_le_sum fun o _ => t' o)).trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        ring
      have h4 : ∑ k ∈ s, ∑ o, n ω (σ o) k ^ 4 ≤ 4 * Fintype.card κ := by
        refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun o _ =>
          (?_ : n ω (σ o) k ^ 4 ≤ 1)).trans ?_
        · rw [show n ω (σ o) k ^ 4 = (n ω (σ o) k ^ 2) ^ 2 by ring]
          exact pow_le_one₀ (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hn1 _ _))
        · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
          linarith only [hs]
      simp only [hB]
      gcongr
    refine (integral_mono Integrable.of_finite (integrable_const B) hint).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  have hΓB : √(∫ ω, Γ ω ^ 2 ∂P) ≤ B := by
    refine (Real.sqrt_le_sqrt ((integral_mono (hZi fun Z => Γa Z ^ 2) (integrable_const (B ^ 2))
      fun ω => pow_le_pow_left₀ (hΓ0 ω) (hΓle ω) 2).trans_eq ?_)).trans_eq (Real.sqrt_sq hB0)
    rw [integral_const, probReal_univ, one_smul]
  have hle' : ∫ ω, Real.exp (C₀ + C₁ *
      ⨆ ρ : ι → ℤˣ, ‖hopfieldMagnetization (fun i k => ζ (some i, k) ω) ρ‖ ^ 2) * Γ ω ∂P ≤ ε :=
    hle.trans (add_le_add (mul_le_mul_of_nonneg_left hEΓ (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_left hΓB (Real.exp_pos _).le))
  have hε1 : 0 ≤ 1 + |β * (ρ₀ - a ^ 2)| := by positivity
  exact ⟨ha.trans hle', hb.trans hle', hc.trans hle',
    hd.trans (mul_le_mul_of_nonneg_left hle' hε1)⟩

end SpinGlasses
