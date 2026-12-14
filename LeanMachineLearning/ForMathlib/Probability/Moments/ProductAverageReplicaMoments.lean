/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ProductAverageReplicaPower
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.PowTangent
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The moment inequality behind the Franz-Leone bound

Talagrand's Lemma 6.5.5 expands three expected logarithms in power series. The coefficient of
`-E(-b)^n / n` in the combination of the three series is
`U_n - p V_n + (p - 1) W_n`, where, for a Gibbs weight `μ` on `ι → S`, random functions `f (w j)`
and random numbers `m (w j)` (`j ∈ J`, `p = |J|`, i.i.d. coordinates of `w` under `Q`),

* `U_n = N^{-p} ∑_{i⃗} E ⟨∏_j f_j(σ_{i_j})⟩^n`,
* `V_n = N^{-1} ∑_x E ⟨f_{j₀}(σ_x)⟩^n ∏_{j ≠ j₀} m_j^n`,
* `W_n = E ∏_j m_j^n`.

By replicas and independence, `U_n = ⟨B_n^p⟩`, `V_n = ⟨B_n C_n^{p-1}⟩` and `W_n = C_n^p`, where
`B_n = N^{-1} ∑_x E ∏_ℓ f(σ^ℓ_x)` and `C_n = E m^n`, so the combination is
`⟨B_n^p - p B_n C_n^{p-1} + (p-1) C_n^p⟩ ≥ 0` by the tangent-line inequality for `x ↦ x^p`.

## Main declarations

* `zero_le_replica_moment_combination`
-/

@[expose] public section

open MeasureTheory Finset Fintype

namespace MeasureTheory

variable {ι S J W : Type*} [Fintype ι] [Nonempty ι] [Fintype S] [Fintype J] [DecidableEq ι]
  [DecidableEq J] [MeasurableSpace W]

omit [Nonempty ι] [DecidableEq J] in
/-- Powers of product averages are integrable if `f` has all moments. -/
theorem integrable_pow_sum_mul_prod (Q : Measure W) [IsProbabilityMeasure Q] (f : W → S → ℝ)
    (μ : (ι → S) → ℝ)
    (hf : ∀ (k : ℕ) (s : Fin k → S), Integrable (fun w => ∏ l, f w (s l)) Q) (i : J → ι)
    (n : ℕ) :
    Integrable (fun w : J → W => (∑ σ, μ σ * ∏ j, f (w j) (σ (i j))) ^ n)
      (Measure.pi (fun _ : J => Q)) := by
  have h : ∀ w : J → W, (∑ σ, μ σ * ∏ j, f (w j) (σ (i j))) ^ n =
      ∑ τ : Fin n → ι → S, (∏ l, μ (τ l)) * ∏ j, ∏ l, f (w j) (τ l (i j)) := fun w => by
    rw [sum_pow_sum_mul_eq]
    exact sum_congr rfl fun τ _ => by rw [prod_comm]
  simp_rw [h]
  exact integrable_finsetSum _ fun τ _ =>
    (Integrable.fintype_prod (f := fun j w => ∏ l, f w (τ l (i j))) fun j => hf n _).const_mul _

omit [Nonempty ι] in
/-- The summand of the second moment combination is integrable if `f` and `m` have all moments. -/
theorem integrable_pow_sum_mul_mul_prod_erase (Q : Measure W) [IsProbabilityMeasure Q]
    (f : W → S → ℝ) (m : W → ℝ) (μ : (ι → S) → ℝ) (j₀ : J)
    (hf : ∀ (k : ℕ) (s : Fin k → S), Integrable (fun w => ∏ l, f w (s l)) Q)
    (hm : ∀ k : ℕ, Integrable (fun w => m w ^ k) Q) (x : ι) (n : ℕ) :
    Integrable (fun w : J → W => (∑ σ, μ σ * f (w j₀) (σ x)) ^ n *
      ∏ j ∈ univ.erase j₀, m (w j) ^ n) (Measure.pi (fun _ : J => Q)) := by
  set h : (Fin n → ι → S) → J → W → ℝ := fun τ j w =>
    if j = j₀ then ∏ l, f w (τ l x) else m w ^ n with hh
  have hprod : ∀ (τ : Fin n → ι → S) (w : J → W),
      (∏ l, f (w j₀) (τ l x)) * ∏ j ∈ univ.erase j₀, m (w j) ^ n = ∏ j, h τ j (w j) :=
    fun τ w => by
    rw [← mul_prod_erase univ (fun j => h τ j (w j)) (mem_univ j₀)]
    congr 1
    · simp [hh]
    · exact Finset.prod_congr rfl fun j hj => by simp [hh, Finset.ne_of_mem_erase hj]
  have hx : ∀ w : J → W, (∑ σ, μ σ * f (w j₀) (σ x)) ^ n *
      ∏ j ∈ univ.erase j₀, m (w j) ^ n =
      ∑ τ : Fin n → ι → S, (∏ l, μ (τ l)) * ∏ j, h τ j (w j) := fun w => by
    rw [sum_pow_sum_mul_eq μ (fun σ => f (w j₀) (σ x)) n, sum_mul]
    exact sum_congr rfl fun τ _ => by rw [mul_assoc, hprod]
  simp_rw [hx]
  refine integrable_finsetSum _ fun τ _ => (Integrable.fintype_prod_dep ?_).const_mul _
  intro j
  by_cases hj : j = j₀
  · simpa [hh, hj] using hf n (fun l => τ l x)
  · simpa [hh, hj] using hm n

/-- **Moment inequality of Lemma 6.5.5.** For a probability weight `μ` on configurations and
i.i.d. random functions `f (w j)` with random numbers `m (w j)`, the combination
`N^{-p} E ∑_{i⃗} ⟨∏_j f_j(σ_{i_j})⟩^n - p N^{-1} E ∑_x ⟨f_{j₀}(σ_x)⟩^n ∏_{j≠j₀} m_j^n
+ (p - 1) E ∏_j m_j^n` is nonnegative, if all `f ≥ 0` and `m ≥ 0` or if `p` is even. The
integrability hypotheses say that `f` and `m` have all moments. -/
theorem zero_le_replica_moment_combination (Q : Measure W) [IsProbabilityMeasure Q]
    (f : W → S → ℝ) (m : W → ℝ) (μ : (ι → S) → ℝ) (j₀ : J) (hμ0 : ∀ σ, 0 ≤ μ σ)
    (hμ1 : ∑ σ, μ σ = 1)
    (hf : ∀ (k : ℕ) (s : Fin k → S), Integrable (fun w => ∏ l, f w (s l)) Q)
    (hm : ∀ k : ℕ, Integrable (fun w => m w ^ k) Q)
    (hsign : ((∀ w s, 0 ≤ f w s) ∧ ∀ w, 0 ≤ m w) ∨ Even (card J)) (n : ℕ) :
    0 ≤ ((card ι : ℝ)⁻¹) ^ card J * ∫ w, ∑ i : J → ι,
          (∑ σ, μ σ * ∏ j, f (w j) (σ (i j))) ^ n ∂Measure.pi (fun _ : J => Q) -
      card J * ((card ι : ℝ)⁻¹ * ∫ w, ∑ x : ι,
          (∑ σ, μ σ * f (w j₀) (σ x)) ^ n * ∏ j ∈ univ.erase j₀, m (w j) ^ n
            ∂Measure.pi (fun _ : J => Q)) +
      ((card J : ℝ) - 1) * ∫ w, ∏ j, m (w j) ^ n ∂Measure.pi (fun _ : J => Q) := by
  set π : Measure (J → W) := Measure.pi (fun _ : J => Q) with hπ
  set A : (Fin n → ι → S) → W → ℝ := fun τ w => ∑ x, ∏ l, f w (τ l x) with hA
  set a : (Fin n → ι → S) → ℝ := fun τ => ∑ x, ∫ w, ∏ l, f w (τ l x) ∂Q with ha
  set c : ℝ := ∫ w, m w ^ n ∂Q with hc
  set wt : (Fin n → ι → S) → ℝ := fun τ => ∏ l, μ (τ l) with hwt
  have hAi : ∀ τ, Integrable (A τ) Q := fun τ =>
    integrable_finsetSum _ fun x _ => hf n _
  have hAa : ∀ τ, ∫ w, A τ w ∂Q = a τ := fun τ =>
    integral_finsetSum _ fun x _ => hf n _
  have hwt0 : ∀ τ, 0 ≤ wt τ := fun τ => prod_nonneg fun l _ => hμ0 _
  have hwt1 : ∑ τ, wt τ = 1 := by
    have := sum_pow_sum_mul_eq (R := ℝ) μ (fun _ => 1) n
    simpa [hμ1] using this.symm
  have hU : ∫ w, ∑ i : J → ι, (∑ σ, μ σ * ∏ j, f (w j) (σ (i j))) ^ n ∂π =
      ∑ τ, wt τ * a τ ^ card J := by
    have h1 : ∀ w : J → W, ∑ i : J → ι, (∑ σ, μ σ * ∏ j, f (w j) (σ (i j))) ^ n =
        ∑ τ, wt τ * ∏ j, A τ (w j) := fun w =>
      sum_pow_sum_mul_prod_eq μ (fun j => f (w j)) n
    simp_rw [h1]
    rw [integral_finsetSum _ fun τ _ =>
      (Integrable.fintype_prod (fun _ : J => hAi τ)).const_mul _]
    refine sum_congr rfl fun τ _ => ?_
    rw [integral_const_mul, integral_fintype_prod_eq_pow (A τ), hAa]
  have hV : ∫ w, ∑ x : ι, (∑ σ, μ σ * f (w j₀) (σ x)) ^ n *
      ∏ j ∈ univ.erase j₀, m (w j) ^ n ∂π = ∑ τ, wt τ * (a τ * c ^ (card J - 1)) := by
    set h : (Fin n → ι → S) → J → W → ℝ := fun τ j w => if j = j₀ then A τ w else m w ^ n
      with hh
    have hprod : ∀ (τ : Fin n → ι → S) (w : J → W),
        A τ (w j₀) * ∏ j ∈ univ.erase j₀, m (w j) ^ n = ∏ j, h τ j (w j) := fun τ w => by
      rw [← mul_prod_erase univ (fun j => h τ j (w j)) (mem_univ j₀)]
      congr 1
      · simp [hh]
      · exact Finset.prod_congr rfl fun j hj => by simp [hh, Finset.ne_of_mem_erase hj]
    have h1 : ∀ w : J → W, ∑ x : ι, (∑ σ, μ σ * f (w j₀) (σ x)) ^ n *
        ∏ j ∈ univ.erase j₀, m (w j) ^ n = ∑ τ, wt τ * ∏ j, h τ j (w j) := fun w => by
      have hx : ∀ x : ι, (∑ σ, μ σ * f (w j₀) (σ x)) ^ n =
          ∑ τ : Fin n → ι → S, wt τ * ∏ l, f (w j₀) (τ l x) := fun x =>
        sum_pow_sum_mul_eq μ (fun σ => f (w j₀) (σ x)) n
      simp_rw [hx, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun τ _ => ?_
      rw [← hprod, hA]
      simp only [sum_mul, mul_sum]
      refine sum_congr rfl fun x _ => by ring
    simp_rw [h1]
    have hhi : ∀ τ j, Integrable (h τ j) Q := fun τ j => by
      by_cases hj : j = j₀
      · simp [hh, hj, hAi τ]
      · simpa [hh, hj] using hm n
    rw [integral_finsetSum _ fun τ _ => (Integrable.fintype_prod_dep (hhi τ)).const_mul _]
    refine sum_congr rfl fun τ _ => ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod (fun j => h τ j)]
    congr 1
    rw [← mul_prod_erase univ (fun j => ∫ w, h τ j w ∂Q) (mem_univ j₀)]
    congr 1
    · simp [hh, hAa]
    · rw [Finset.prod_congr rfl (fun j hj => show ∫ w, h τ j w ∂Q = c by
        simp [hh, hc, Finset.ne_of_mem_erase hj]), prod_const, card_erase_of_mem (mem_univ _),
        card_univ]
  have hW : ∫ w, ∏ j, m (w j) ^ n ∂π = c ^ card J :=
    integral_fintype_prod_eq_pow (ι := J) (𝕜 := ℝ) (fun w : W => m w ^ n) (μ := Q)
  rw [hU, hV, hW]
  have hN : (0 : ℝ) < card ι := Nat.cast_pos.2 Fintype.card_pos
  have key : ∀ τ, 0 ≤ ((card ι : ℝ)⁻¹ * a τ) ^ card J -
      card J * ((card ι : ℝ)⁻¹ * a τ) * c ^ (card J - 1) + ((card J : ℝ) - 1) * c ^ card J := by
    intro τ
    rcases hsign with ⟨hf0, hm0⟩ | hev
    · refine zero_le_pow_sub_mul_pow_pred_add (mul_nonneg (inv_nonneg.2 hN.le)
        (sum_nonneg fun x _ => integral_nonneg fun w => prod_nonneg fun l _ => hf0 _ _))
        (integral_nonneg fun w => pow_nonneg (hm0 w) n) _
    · exact zero_le_pow_sub_mul_pow_pred_add_of_even hev
  have hsum : ((card ι : ℝ)⁻¹) ^ card J * ∑ τ, wt τ * a τ ^ card J -
      card J * ((card ι : ℝ)⁻¹ * ∑ τ, wt τ * (a τ * c ^ (card J - 1))) +
      ((card J : ℝ) - 1) * c ^ card J =
      ∑ τ, wt τ * (((card ι : ℝ)⁻¹ * a τ) ^ card J -
        card J * ((card ι : ℝ)⁻¹ * a τ) * c ^ (card J - 1) +
        ((card J : ℝ) - 1) * c ^ card J) := by
    have e1 : ∑ τ, wt τ * (((card ι : ℝ)⁻¹ * a τ) ^ card J -
        card J * ((card ι : ℝ)⁻¹ * a τ) * c ^ (card J - 1) +
        ((card J : ℝ) - 1) * c ^ card J) =
        ∑ τ, wt τ * ((card ι : ℝ)⁻¹ * a τ) ^ card J -
          ∑ τ, wt τ * (card J * ((card ι : ℝ)⁻¹ * a τ) * c ^ (card J - 1)) +
          ((card J : ℝ) - 1) * c ^ card J := by
      simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
      rw [← sum_mul, hwt1, one_mul]
    have e2 : ((card ι : ℝ)⁻¹) ^ card J * ∑ τ, wt τ * a τ ^ card J =
        ∑ τ, wt τ * ((card ι : ℝ)⁻¹ * a τ) ^ card J := by
      rw [mul_sum]
      exact sum_congr rfl fun τ _ => by rw [mul_pow]; ring
    have e3 : (card J : ℝ) * ((card ι : ℝ)⁻¹ * ∑ τ, wt τ * (a τ * c ^ (card J - 1))) =
        ∑ τ, wt τ * (card J * ((card ι : ℝ)⁻¹ * a τ) * c ^ (card J - 1)) := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun τ _ => by ring
    rw [e1, e2, e3]
  rw [hsum]
  exact sum_nonneg fun τ _ => mul_nonneg (hwt0 τ) (key τ)

end MeasureTheory
