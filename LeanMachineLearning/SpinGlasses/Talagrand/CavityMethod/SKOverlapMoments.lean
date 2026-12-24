/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
public import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKOverlapContraction
public import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDomination

/-!
# Higher moments of the overlap (Talagrand's Proposition 1.6.7)

Induction on `k` for `ν((R - q)^(2k)) ≤ (64 k / (N+1))^k`. The step reuses the contraction
argument of Proposition 1.6.6 (`sk_overlap_pow_le_two_odd_part`): the decoupled average of
`((D + x)^(2k+1) - (D - x)^(2k+1)) / 2`, with `D = R⁻ - q` and `x = 1/(N+1)`, is dominated by
`(2k+1) x (|R - q| + 2x)^(2k)` (a mean-value estimate), compared with `ν` through Lemma 1.6.4 and
split by a weighted Young inequality into the previous moment and a term of order `x^(2k)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- The numerical inequality closing the induction step of Proposition 1.6.7. -/
theorem overlap_moment_step_le_pow {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x)
    (hxk : 16 * ((k : ℝ) + 1) * x ≤ 1) :
    4 * (2 * (k : ℝ) + 1) * x *
        (2 * (64 * (k : ℝ) * x) ^ k + (1 + 4 * (k : ℝ)) ^ (2 * k - 1) * (2 * x) ^ (2 * k)) ≤
      (64 * ((k : ℝ) + 1) * x) ^ (k + 1) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha0 : 0 ≤ 10 * (k : ℝ) * x := by positivity
  have ha1 : 10 * (k : ℝ) * x ≤ 1 := by nlinarith
  have h2x : 2 * x ≤ 1 := by nlinarith
  have hsmall : (1 + 4 * (k : ℝ)) ^ (2 * k - 1) * (2 * x) ^ (2 * k) ≤ (64 * (k : ℝ) * x) ^ k := by
    have h5 : (1 + 4 * (k : ℝ)) ^ (2 * k - 1) ≤ (5 * (k : ℝ)) ^ (2 * k - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have hsplit : (2 * x) ^ (2 * k) = (2 * x) ^ (2 * k - 1) * (2 * x) := by
      rw [← pow_succ]
      congr 1
      omega
    calc (1 + 4 * (k : ℝ)) ^ (2 * k - 1) * (2 * x) ^ (2 * k)
        ≤ (5 * (k : ℝ)) ^ (2 * k - 1) * ((2 * x) ^ (2 * k - 1) * (2 * x)) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = (10 * (k : ℝ) * x) ^ (2 * k - 1) * (2 * x) := by
          rw [← mul_assoc, ← mul_pow]
          ring_nf
      _ ≤ (10 * (k : ℝ) * x) ^ (2 * k - 1) * 1 :=
          mul_le_mul_of_nonneg_left h2x (by positivity)
      _ ≤ (10 * (k : ℝ) * x) ^ k := by
          rw [mul_one]
          exact pow_le_pow_of_le_one ha0 ha1 (by omega)
      _ ≤ (64 * (k : ℝ) * x) ^ k :=
          pow_le_pow_left₀ ha0 (by nlinarith) _
  have htw : (64 * (k : ℝ) * x) ^ k ≤ (64 * ((k : ℝ) + 1) * x) ^ k :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have hw0 : 0 ≤ (64 * ((k : ℝ) + 1) * x) ^ k := by positivity
  calc _ ≤ 4 * (2 * (k : ℝ) + 1) * x * (3 * (64 * ((k : ℝ) + 1) * x) ^ k) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ ≤ (64 * ((k : ℝ) + 1) * x) ^ (k + 1) := by
        rw [pow_succ]
        have : 12 * (2 * (k : ℝ) + 1) * x ≤ 64 * ((k : ℝ) + 1) * x := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this hw0]

/-- Removing the last site changes the overlap (normalized by `N + 1`) by at most `1/(N+1)`. -/
theorem abs_sk_overlap_first_sites_sub_le (N : ℕ) (q : ℝ) (σ τ : Fin (N + 1) → ℤˣ) :
    |(N + 1 : ℝ)⁻¹ * ((fun i : Fin N => (σ i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (τ i.castSucc : ℝ)) - q| ≤
      |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (τ i : ℝ)) - q| + (N + 1 : ℝ)⁻¹ := by
  have hx : 0 < (N + 1 : ℝ)⁻¹ := by positivity
  have he : |(N + 1 : ℝ)⁻¹ * (σ (Fin.last N) : ℝ) * (τ (Fin.last N) : ℝ)| = (N + 1 : ℝ)⁻¹ := by
    rw [abs_mul, abs_mul, abs_unit_intCast, abs_unit_intCast, mul_one, mul_one, abs_of_pos hx]
  rw [sk_overlap_succ_eq_cavity N σ τ]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_sub _ _).trans_eq (congrArg _ he))
  ring

/-- In the range `16 β² exp (64 β²) ≤ 1/2`, the average of a nonnegative two-replica observable at
the decoupled endpoint is at most twice its SK average (Lemma 1.6.4 for two replicas). -/
theorem sk_cavity_decoupled_le_two_mul (N : ℕ) (β q h : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hsmall : 16 * β ^ 2 * Real.exp (64 * β ^ 2) ≤ 1 / 2)
    (G : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) (hG : ∀ σ, 0 ≤ G σ) :
    let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
    let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
        (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    ∫ g', ∫ ω : (Fin N → ℝ) × ℝ, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, G σ
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (E (π / 2) g' ω))
        ∂((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1))
      ∂(Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ≤
    2 * ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, G σ
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (Esk g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  intro B E Esk
  have h1 := sk_cavity_path_square_le_exp_mul N 2 β q h hq G hG 0 ⟨le_rfl, zero_le_one⟩
  dsimp only at h1
  rw [Real.sqrt_zero, Real.arccos_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun _ => integral_nonneg hG))
  have h16 : 16 * β ^ 2 ≤ 1 / 2 :=
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))).trans hsmall
  refine (Real.exp_le_exp.2 ?_).trans Real.exp_half_le_two
  norm_num
  linarith

/-- **Induction step of Talagrand's Proposition 1.6.7.** If the `2k`-th moment of `R - q` is at
most `(64 k x)^k` (`x = 1/(N+1)`) and `16 (k+1) x ≤ 1`, then the `(2k+2)`-th moment is at most
`(64 (k+1) x)^(k+1)`. -/
theorem sk_overlap_moment_step (N : ℕ) (β q h : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hsmall : 16 * β ^ 2 * Real.exp (64 * β ^ 2) ≤ 1 / 2) {k : ℕ} (hk : 1 ≤ k)
    (hxk : 16 * ((k : ℝ) + 1) * (N + 1 : ℝ)⁻¹ ≤ 1) :
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    (∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (2 * k)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (Esk g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤
        (64 * (k : ℝ) * (N + 1 : ℝ)⁻¹) ^ k) →
    ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (2 * k + 2)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (Esk g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤
        (64 * ((k : ℝ) + 1) * (N + 1 : ℝ)⁻¹) ^ (k + 1) := by
  intro Esk hVk
  let B : (FinPairs N → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skCavityBase% N β h)
  let E : ℝ → (FinPairs N → ℝ) → ((Fin N → ℝ) × ℝ) →
      (Fin (N + 1) → ℤˣ) → ℝ := skCavityEnergy% N β q B
  have hEm (a : Fin (N + 1) → ℤˣ) :
      Measurable (fun p : (FinPairs N → ℝ) × ((Fin N → ℝ) × ℝ) => E (π / 2) p.1 p.2 a) := by
    dsimp [E, B]
    fun_prop
  let ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun Φ =>
    ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ, Φ σ
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (Esk g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  let x : ℝ := (N + 1 : ℝ)⁻¹
  have hx : 0 < x := inv_pos.2 (by positivity)
  let A : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ := fun σ =>
    (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q
  let G : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ := fun σ =>
    (2 * (k : ℝ) + 1) * x * (|A σ| + 2 * x) ^ (2 * k)
  have hG0 (σ) : 0 ≤ G σ := by positivity
  have h1 := sk_overlap_pow_le_two_odd_part N β q h hq hfix hsmall k
  have h2 := (le_abs_self _).trans (abs_integral_nested_gibbs_le
    (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
    ((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod (gaussianReal 0 1)) (E (π / 2)) hEm
    (H := G) fun σ => abs_pow_add_sub_pow_sub_div_two_le hx.le
      (abs_sk_overlap_first_sites_sub_le N q (σ 0) (σ 1)) k)
  have h3 := h2.trans (sk_cavity_decoupled_le_two_mul N β q h hq hsmall G hG0)
  have hGA (σ) : G σ ≤ (2 * (2 * (k : ℝ) + 1) * x) * A σ ^ (2 * k) + (2 * (k : ℝ) + 1) * x *
      ((1 + 4 * (k : ℝ)) ^ (2 * k - 1) * (2 * x) ^ (2 * k)) := by
    have := mul_le_mul_of_nonneg_left (abs_add_pow_two_mul_le (k := k) (A σ) (b := 2 * x)
      (by positivity)) (by positivity : 0 ≤ (2 * (k : ℝ) + 1) * x)
    simp only [G]
    linarith
  have h4 : ν G ≤ (2 * (2 * (k : ℝ) + 1) * x) * ν (fun σ => A σ ^ (2 * k)) +
      (2 * (k : ℝ) + 1) * x * ((1 + 4 * (k : ℝ)) ^ (2 * k - 1) * (2 * x) ^ (2 * k)) :=
    (integral_integral_sk_replica_mono N 2 β h hGA).trans_eq
      (integral_integral_sk_replica_affine N 2 β h _ _ _)
  have h5 : 0 ≤ ν G := integral_nonneg fun _ => integral_nonneg hG0
  have hq2 : 0 ≤ 1 - q ^ 2 ∧ 1 - q ^ 2 ≤ 1 := by constructor <;> nlinarith [hq.1, hq.2]
  have h6 := (mul_le_mul_of_nonneg_left h3 hq2.1).trans
    (mul_le_of_le_one_left (by positivity : 0 ≤ 2 * ν G) hq2.2)
  have h7 := mul_le_mul_of_nonneg_left hVk (by positivity : 0 ≤ 2 * (2 * (k : ℝ) + 1) * x)
  refine h1.trans (le_trans ?_ (overlap_moment_step_le_pow hk hx hxk))
  linarith

/-- **Talagrand's Proposition 1.6.7** (for the `(N+1)`-spin system). If
`16 β² exp (64 β²) ≤ 1/2` and `q` solves the fixed-point equation, then for every `k ≥ 1`,
`ν((R_{1,2} - q)^(2k)) ≤ (64 k / (N + 1))^k`. -/
theorem sk_overlap_moment_le (N : ℕ) (β q h : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hfix : ∫ z : ℝ, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1) = q)
    (hsmall : 16 * β ^ 2 * Real.exp (64 * β ^ 2) ≤ 1 / 2) (k : ℕ) (hk : 1 ≤ k) :
    let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
    ∫ g, ∫ σ : Fin 2 → Fin (N + 1) → ℤˣ,
        ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (2 * k)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted (Esk g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤
        (64 * (k : ℝ) / (N + 1 : ℝ)) ^ k := by
  intro Esk
  have hx : 0 < (N + 1 : ℝ)⁻¹ := inv_pos.2 (by positivity)
  have hdiv : ∀ c : ℝ, c / (N + 1 : ℝ) = c * (N + 1 : ℝ)⁻¹ := fun c => div_eq_mul_inv _ _
  simp only [hdiv]
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 := sk_overlap_sq_le_two_div N β q h hq hfix hsmall
    dsimp only at h1 ⊢
    simp only [mul_one, Nat.cast_one, pow_one]
    refine h1.trans ?_
    rw [div_eq_mul_inv]
    nlinarith
  | succ k hk ih =>
    by_cases hxk : 16 * ((k : ℝ) + 1) * (N + 1 : ℝ)⁻¹ ≤ 1
    · have := sk_overlap_moment_step N β q h hq hfix hsmall hk hxk ih
      push_cast
      exact this
    · have hpt : ∀ σ : Fin 2 → Fin (N + 1) → ℤˣ,
          ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
            fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q) ^ (2 * (k + 1)) ≤
            0 * (fun _ : Fin 2 → Fin (N + 1) → ℤˣ => (1 : ℝ)) σ + 4 ^ (k + 1) := fun σ => by
        have h2 := abs_le.1 (abs_inv_mul_units_dotProduct_sub_le_two (c := (N : ℝ) + 1) (by simp)
          (abs_le.2 ⟨by linarith [hq.1], hq.2⟩) (σ 0) (σ 1))
        rw [pow_mul, zero_mul, zero_add]
        exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [h2.1, h2.2]) _
      have h3 := (integral_integral_sk_replica_mono N 2 β h hpt).trans_eq
        (integral_integral_sk_replica_affine N 2 β h 0 (4 ^ (k + 1))
          (fun _ : Fin 2 → Fin (N + 1) → ℤˣ => (1 : ℝ)))
      rw [zero_mul, zero_add] at h3
      refine h3.trans ?_
      push_cast
      exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _

end SpinGlasses
