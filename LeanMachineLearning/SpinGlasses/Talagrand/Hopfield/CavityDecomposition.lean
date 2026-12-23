/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.Basic
public import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityInterpolation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteReplicaTiltedShift
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaMarginal

/-!
# The cavity decomposition of the Hopfield Hamiltonian (Talagrand (4.178))

Talagrand, *Spin Glasses*, Section 4.6, (4.172)–(4.178). The sites are `Option ι`: the old sites
`some i` (the book's `i ≤ N - 1`) and the new site `none` (the book's site `N`), so that
`N = card ι + 1`. Write `n_k(ρ) = N⁻¹ ∑_{i} η_{i,k} ρ_i` for the cavity overlaps (4.172) of the
old spins `ρ = σ ∘ some`, still normalized by `N`. Expanding the squares of
`m_k = n_k + η_{N,k} σ_N / N` (4.173) gives

`-H_N(σ) = -H⁻(ρ) + σ_N (β ∑_k η_{N,k} n_k(ρ) + h_N) + β M / (2 N)`,

with `-H⁻(ρ) = (β N / 2) ∑_k n_k(ρ)² + ∑_i h_i ρ_i`. The book drops the constant `β M / (2 N)`,
writes `N h n₁(ρ)` for the field term (equal to `∑_i h ρ_i` when `h` is constant and the first
pattern is all ones), and writes the last-spin field as `β ∑_k η_k n_k + h`.

* `neg_hopfieldHamiltonian_option_eq`: the decomposition (4.178), for an arbitrary site field.
* `hopfieldGibbs_option_eq`: the Gibbs measure is the tilt by the cavity energy; the constant
  cancels.
* `integral_hopfieldGibbs_option_eq`: the `cosh`-ratio form, i.e. the book's
  `⟨f⟩ = ⟨Av_ε f ℰ⟩⁻ / ⟨Av_ε ℰ⟩⁻` for one replica (`Av_ε ℰ = cosh`).
-/

@[expose] public section

open MeasureTheory

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Talagrand (4.178).** Splitting off the site `none` in the Hopfield Hamiltonian on
`Option ι`: with `N = card ι + 1` and `n_k(ρ) = N⁻¹ ∑_i η_{some i, k} ρ_i`,
`-H(σ) = ((β N / 2) ∑_k n_k² + ∑_i h_i ρ_i) + σ_none (β ∑_k η_{none,k} n_k + h_none) + β M / (2N)`,
where `ρ = σ ∘ some` and `M = card κ`. -/
theorem neg_hopfieldHamiltonian_option_eq (β : ℝ) (h : Option ι → ℝ) (η : Option ι → κ → ℤˣ)
    (σ : Option ι → ℤˣ)
    {N : ℝ} (hN : N = Fintype.card ι + 1)
    {n : (ι → ℤˣ) → κ → ℝ} (hn : n = fun ρ k =>
        N⁻¹ * ∑ i, (((η (some i) k : ℤˣ) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ)) :
    -hopfieldHamiltonian β h η σ =
      (β * N / 2 * ∑ k, n (fun i => σ (some i)) k ^ 2 +
          ∑ i, h (some i) * ((σ (some i) : ℤ) : ℝ)) +
        ((σ none : ℤ) : ℝ) *
          (β * ∑ k, (((η none k : ℤˣ) : ℤ) : ℝ) * n (fun i => σ (some i)) k + h none) +
        β * Fintype.card κ / (2 * N) := by
  subst hn hN
  set N : ℝ := (Fintype.card ι + 1 : ℝ)
  set n : (ι → ℤˣ) → κ → ℝ := fun ρ k =>
    N⁻¹ * ∑ i, (((η (some i) k : ℤˣ) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ)
  have hN : N ≠ 0 := by positivity
  have hsq : ∀ k, ((((η none k : ℤˣ) : ℤ) : ℝ) * ((σ none : ℤ) : ℝ)) ^ 2 = 1 := fun k => by
    rw [mul_pow, sq, sq, Int.cast_units_mul_self, Int.cast_units_mul_self, one_mul]
  have hexp : ∀ k, ((((η none k : ℤˣ) : ℤ) : ℝ) * ((σ none : ℤ) : ℝ) +
      ∑ i, (((η (some i) k : ℤˣ) : ℤ) : ℝ) * ((σ (some i) : ℤ) : ℝ)) ^ 2 =
      N ^ 2 * n (fun i => σ (some i)) k ^ 2 +
        2 * N * ((σ none : ℤ) : ℝ) * ((((η none k : ℤˣ) : ℤ) : ℝ) * n (fun i => σ (some i)) k) +
        1 := fun k => by
    rw [add_sq', hsq k]
    simp only [n]
    field_simp
    ring
  rw [hopfieldHamiltonian_def, Fintype.card_option]
  simp_rw [Fintype.sum_option, hexp]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  push_cast
  field_simp
  ring

/-- **Cavity form of the Hopfield Gibbs measure.** By (4.178) the Hopfield Gibbs measure on
`Option ι` is the tilt by the cavity energy `-H⁻(ρ) + σ_none L(ρ)`; the constant `β M / (2 N)`
cancels in the normalization. -/
theorem hopfieldGibbs_option_eq (β : ℝ) (h : Option ι → ℝ) (η : Option ι → κ → ℤˣ)
    {N : ℝ} (hN : N = Fintype.card ι + 1)
    {n : (ι → ℤˣ) → κ → ℝ} (hn : n = fun ρ k =>
        N⁻¹ * ∑ i, (((η (some i) k : ℤˣ) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ)) :
    Measure.count.tilted (fun σ => -hopfieldHamiltonian β h η σ) =
      Measure.count.tilted fun σ : Option ι → ℤˣ =>
        (β * N / 2 * ∑ k, n (fun i => σ (some i)) k ^ 2 +
            ∑ i, h (some i) * ((σ (some i) : ℤ) : ℝ)) +
          ((σ none : ℤ) : ℝ) *
            (β * ∑ k, (((η none k : ℤˣ) : ℤ) : ℝ) * n (fun i => σ (some i)) k + h none) := by
  subst hn hN
  simp_rw [neg_hopfieldHamiltonian_option_eq β h η _ rfl rfl]
  exact Measure.tilted_add_const _ _ _

/-- **Cavity formula for the Hopfield Gibbs average (Talagrand (4.178), (4.181) at `t = 1`).**
The Gibbs average of `f` on `Option ι` is the ratio of cavity averages
`⟨(f(ρ, 1) e^{L(ρ)} + f(ρ, -1) e^{-L(ρ)}) / 2⟩⁻ / ⟨cosh L(ρ)⟩⁻`, where `⟨·⟩⁻` is the tilt by
`-H⁻(ρ) = (β N / 2) ∑_k n_k(ρ)² + ∑_i h_i ρ_i` and `L(ρ) = β ∑_k η_{none,k} n_k(ρ) + h_none`. -/
theorem integral_hopfieldGibbs_option_eq (β : ℝ) (h : Option ι → ℝ) (η : Option ι → κ → ℤˣ)
    (f : (Option ι → ℤˣ) → ℝ)
    {N : ℝ} (hN : N = Fintype.card ι + 1)
    {n : (ι → ℤˣ) → κ → ℝ} (hn : n = fun ρ k =>
        N⁻¹ * ∑ i, (((η (some i) k : ℤˣ) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ))
    {A : (ι → ℤˣ) → ℝ} (hA : A = fun ρ =>
        β * N / 2 * ∑ k, n ρ k ^ 2 + ∑ i, h (some i) * ((ρ i : ℤ) : ℝ))
    {L : (ι → ℤˣ) → ℝ} (hL : L = fun ρ => β * ∑ k, (((η none k : ℤˣ) : ℤ) : ℝ) * n ρ k + h none) :
    ∫ σ, f σ ∂(Measure.count.tilted fun σ => -hopfieldHamiltonian β h η σ) =
      (∫ ρ, (f (fun o => o.elim 1 ρ) * Real.exp (L ρ) +
          f (fun o => o.elim (-1) ρ) * Real.exp (-L ρ)) / 2 ∂(Measure.count.tilted A)) /
        (∫ ρ, Real.cosh (L ρ) ∂(Measure.count.tilted A)) := by
  subst hL hA hn hN
  set N : ℝ := (Fintype.card ι + 1 : ℝ)
  set n : (ι → ℤˣ) → κ → ℝ := fun ρ k =>
    N⁻¹ * ∑ i, (((η (some i) k : ℤˣ) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ)
  set A : (ι → ℤˣ) → ℝ := fun ρ =>
    β * N / 2 * ∑ k, n ρ k ^ 2 + ∑ i, h (some i) * ((ρ i : ℤ) : ℝ)
  set L : (ι → ℤˣ) → ℝ := fun ρ => β * ∑ k, (((η none k : ℤˣ) : ℤ) : ℝ) * n ρ k + h none
  rw [hopfieldGibbs_option_eq β h η rfl rfl]
  exact integral_count_tilted_option_cavity_units A L f

/-- **Replicas of the Hopfield Gibbs measure in cavity coordinates.** Under `σ ↦ (σ ∘ some, σ none)`
the replicas of the Hopfield Gibbs measure on `Option ι` are the replicas of the tilt of the
counting measure on `(ι → ℤˣ) × ℤˣ` by the cavity energy `-H⁻(ρ) + ε L(ρ)` of (4.178). -/
theorem integral_pi_hopfieldGibbs_option_eq {R : Type*} [Fintype R] (β : ℝ) (h : Option ι → ℝ)
    (η : Option ι → κ → ℤˣ) (Ψ : (R → Option ι → ℤˣ) → ℝ)
    {N : ℝ} (hN : N = Fintype.card ι + 1)
    {n : (ι → ℤˣ) → κ → ℝ} (hn : n = fun ρ k =>
        N⁻¹ * ∑ i, (((η (some i) k : ℤˣ) : ℤ) : ℝ) * ((ρ i : ℤ) : ℝ))
    {A : (ι → ℤˣ) → ℝ} (hA : A = fun ρ =>
        β * N / 2 * ∑ k, n ρ k ^ 2 + ∑ i, h (some i) * ((ρ i : ℤ) : ℝ))
    {L : (ι → ℤˣ) → ℝ} (hL : L = fun ρ => β * ∑ k, (((η none k : ℤˣ) : ℤ) : ℝ) * n ρ k + h none) :
    ∫ σ, Ψ σ ∂(Measure.pi fun _ : R => Measure.count.tilted fun σ =>
        -hopfieldHamiltonian β h η σ) =
      ∫ x, Ψ (fun r o => o.elim (x r).2 (x r).1) ∂(Measure.pi fun _ : R =>
        Measure.count.tilted fun x : (ι → ℤˣ) × ℤˣ => A x.1 + ((x.2 : ℤ) : ℝ) * L x.1) := by
  subst hL hA hn hN
  let e : ((ι → ℤˣ) × ℤˣ) ≃ (Option ι → ℤˣ) :=
    (Equiv.prodComm _ _).trans (Equiv.piOptionEquivProd (β := fun _ => ℤˣ)).symm
  have he : ∀ x, e x = fun o => o.elim x.2 x.1 := fun x => funext fun o => by cases o <;> rfl
  rw [hopfieldGibbs_option_eq β h η rfl rfl, integral_pi_count_tilted_equiv e]
  simp only [he, Option.elim_none, Option.elim_some]

end SpinGlasses
