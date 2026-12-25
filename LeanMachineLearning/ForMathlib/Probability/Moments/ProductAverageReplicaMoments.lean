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

omit [Fintype ι] [Nonempty ι] [Fintype S] [DecidableEq ι] [MeasurableSpace W] in
/-- One distinguished factor and equal other factors, as a product over all coordinates. -/
private theorem mul_prod_erase_eq_prod_ite (F G : W → ℝ) (j₀ : J) (w : J → W) :
    F (w j₀) * ∏ j ∈ univ.erase j₀, G (w j) = ∏ j, (if j = j₀ then F else G) (w j) := by
  rw [← mul_prod_erase univ (fun j => (if j = j₀ then F else G) (w j)) (mem_univ j₀),
    ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj])

/-- The integral over i.i.d. coordinates of a product with one distinguished factor. -/
theorem integrable_and_integral_mul_prod_erase (Q : Measure W) [IsProbabilityMeasure Q]
    {F G : W → ℝ} (hF : Integrable F Q) (hG : Integrable G Q) (j₀ : J) :
    Integrable (fun w : J → W => F (w j₀) * ∏ j ∈ univ.erase j₀, G (w j))
        (Measure.pi fun _ : J => Q) ∧
      ∫ w : J → W, F (w j₀) * ∏ j ∈ univ.erase j₀, G (w j) ∂Measure.pi (fun _ : J => Q) =
        (∫ w, F w ∂Q) * (∫ w, G w ∂Q) ^ (card J - 1) := by
  simp_rw [mul_prod_erase_eq_prod_ite]
  refine ⟨Integrable.fintype_prod_dep fun j => ?_, ?_⟩
  · split_ifs
    exacts [hF, hG]
  · have hcard : #(univ.erase j₀) = card J - 1 := by
      rw [card_erase_of_mem (mem_univ j₀), card_univ]
    rw [integral_fintype_prod_eq_prod (fun j => if j = j₀ then F else G),
      ← mul_prod_erase univ _ (mem_univ j₀), ← hcard, ← prod_const]
    congr 1
    · simp
    · exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]

omit [Nonempty ι] in
/-- The summand of the second moment combination is integrable if `f` and `m` have all moments. -/
theorem integrable_pow_sum_mul_mul_prod_erase (Q : Measure W) [IsProbabilityMeasure Q]
    (f : W → S → ℝ) (m : W → ℝ) (μ : (ι → S) → ℝ) (j₀ : J)
    (hf : ∀ (k : ℕ) (s : Fin k → S), Integrable (fun w => ∏ l, f w (s l)) Q)
    (hm : ∀ k : ℕ, Integrable (fun w => m w ^ k) Q) (x : ι) (n : ℕ) :
    Integrable (fun w : J → W => (∑ σ, μ σ * f (w j₀) (σ x)) ^ n *
      ∏ j ∈ univ.erase j₀, m (w j) ^ n) (Measure.pi (fun _ : J => Q)) := by
  have hx : ∀ w : J → W, (∑ σ, μ σ * f (w j₀) (σ x)) ^ n *
      ∏ j ∈ univ.erase j₀, m (w j) ^ n = ∑ τ : Fin n → ι → S, (∏ l, μ (τ l)) *
        ((∏ l, f (w j₀) (τ l x)) * ∏ j ∈ univ.erase j₀, m (w j) ^ n) := fun w => by
    rw [sum_pow_sum_mul_eq μ (fun σ => f (w j₀) (σ x)) n, sum_mul]
    exact sum_congr rfl fun τ _ => mul_assoc _ _ _
  simp_rw [hx]
  exact integrable_finsetSum _ fun τ _ => (integrable_and_integral_mul_prod_erase Q
    (F := fun w => ∏ l, f w (τ l x)) (hf n fun l => τ l x) (hm n) j₀).1.const_mul _

/-- The weighted average of the tangent-line expression for `x ↦ x ^ q` at `c`, expanded. -/
private theorem sum_mul_pow_sub_mul_pow_pred_add {T : Type*} [Fintype T] {wt : T → ℝ}
    (hwt : ∑ τ, wt τ = 1) (a : T → ℝ) (r c : ℝ) (q : ℕ) :
    r ^ q * ∑ τ, wt τ * a τ ^ q - q * (r * ∑ τ, wt τ * (a τ * c ^ (q - 1))) +
        ((q : ℝ) - 1) * c ^ q =
      ∑ τ, wt τ * ((r * a τ) ^ q - q * (r * a τ) * c ^ (q - 1) + ((q : ℝ) - 1) * c ^ q) := by
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hwt, one_mul, mul_sum]
  congr 2
  · exact sum_congr rfl fun τ _ => by rw [mul_pow]; ring
  · rw [← mul_sum, ← mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun τ _ => by ring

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
    have h1 : ∀ w : J → W, ∑ x : ι, (∑ σ, μ σ * f (w j₀) (σ x)) ^ n *
        ∏ j ∈ univ.erase j₀, m (w j) ^ n =
        ∑ τ, wt τ * (A τ (w j₀) * ∏ j ∈ univ.erase j₀, m (w j) ^ n) := fun w => by
      simp_rw [fun x : ι => sum_pow_sum_mul_eq μ (fun σ => f (w j₀) (σ x)) n, sum_mul]
      rw [sum_comm]
      simp only [hA, hwt, sum_mul, mul_sum, mul_assoc]
    simp_rw [h1]
    have h2 := fun τ => integrable_and_integral_mul_prod_erase Q (hAi τ) (hm n) j₀
    rw [integral_finsetSum _ fun τ _ => (h2 τ).1.const_mul _]
    exact sum_congr rfl fun τ _ => by rw [integral_const_mul, (h2 τ).2, hAa]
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
  rw [sum_mul_pow_sub_mul_pow_pred_add hwt1]
  exact sum_nonneg fun τ _ => mul_nonneg (hwt0 τ) (key τ)

end MeasureTheory
