/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPLinear
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPRecursion
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPStateEvolution

/-!
# Matrix-valued approximate message passing

In matrix-valued approximate message passing each coordinate carries a row of `q` numbers, and the
denoiser of each column reads the whole row of the previous iterate:
`H (k+1) = W X k - X (k-1) B kᵀ`, where `X k` has the columns `g k a (H k)`.

Run the `q` columns one after the other, so that the column `a` of the block `k` is at time
`q k + a`, and let the denoiser at that time read the block before. This is the iteration on linear
combinations of the past (`AMPLinear.lean`) for the matrix that selects the previous block, so the
Onsager term only involves `X (k-1)`, with `B k a b` the average of the derivative of `g k a` in
the column `b`.

The column `a` of the iterate `H (k+1)` is the iterate at time `q k + a + 1`.

## Main results

* `ProbabilityTheory.ampMemDrive_matrix`: the denoised iterates, column by column.
* `ProbabilityTheory.ampMemField_matrix_succ`: the iteration with memory with these denoisers is
  the matrix-valued iteration.
* `ProbabilityTheory.tendsto_measureReal_ampMemField_matrix_goeAction`: state evolution for
  matrix-valued approximate message passing with the spiked Gaussian matrix and side information.

## References

* A. Javanmard and A. Montanari, *State evolution for general approximate message passing
  algorithms, with applications to spatial coupling*, Information and Inference 2 (2013).
* C. Gerbelot and R. Berthier, *Graph-based approximate message passing iterations*, Information
  and Inference 12 (2023).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped RealInnerProductSpace NNReal Matrix

namespace ProbabilityTheory

/-- The matrix that selects, at time `τ`, the block of `q` iterates before the one containing
`τ`; it vanishes in the first block. -/
local notation "𝐐[" q ", " τ "]" => Matrix.of fun (b : Fin q) (j : Fin τ) =>
  ite (q ≤ τ ∧ q * (τ / q - 1) + (b : ℕ) = (j : ℕ)) (1 : ℝ) 0

/-- Applying the block selection picks the entry of the previous block. -/
private theorem sum_block_smul {q : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (τ : ℕ)
    (b : Fin q) (m : ℕ → E) :
    ∑ j : Fin τ, 𝐐[q, τ] b j • m j = ite (q ≤ τ) (m (q * (τ / q - 1) + b)) 0 := by
  simp only [of_apply, ite_smul, one_smul, zero_smul]
  split_ifs with hτ
  · have h1 : 1 ≤ τ / q := (Nat.one_le_div_iff b.pos).2 hτ
    have h2 := Nat.mul_div_le τ q
    have hlt : q * (τ / q - 1) + (b : ℕ) < τ := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h1
      rw [hn, mul_add, mul_one] at h2
      rw [hn, Nat.add_sub_cancel_left]
      have := b.isLt
      omega
    rw [sum_eq_single (⟨_, hlt⟩ : Fin τ)]
    · simp [hτ]
    · exact fun j _ hj => ite_eq_right fun h => hj (Fin.ext h.2.symm)
    · simp
  · exact sum_eq_zero fun j _ => ite_eq_right fun h => hτ h.1

/-- The block selection applied to the history at time `q k + a` is the row of `H k`. -/
private theorem block_mulVec_history {q : ℕ} (x : ℕ → ℝ) (k : ℕ) (a : Fin q) :
    𝐐[q, q * k + (a : ℕ)] *ᵥ (fun j : Fin (q * k + (a : ℕ)) => x ((j : ℕ) + 1)) =
      fun b : Fin q => ite (k = 0) 0 (x (q * (k - 1) + (b : ℕ) + 1)) := by
  funext b
  have h := sum_block_smul (q * k + (a : ℕ)) b fun j => x (j + 1)
  simp only [smul_eq_mul] at h
  refine h.trans ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp [a.isLt.not_ge]
  have hle : q ≤ q * k + (a : ℕ) :=
    (Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hk)).trans (Nat.le_add_right _ _)
  have hd : (q * k + (a : ℕ)) / q = k := by
    rw [Nat.mul_add_div a.pos, Nat.div_eq_of_lt a.isLt, add_zero]
  rw [ite_eq_left hle, ite_eq_right hk, hd]

/-- The denoised iterate at time `q n + b` is the column `b` of the denoiser applied to the rows of
the block `n`. -/
theorem ampMemDrive_matrix {q : ℕ} [NeZero q] {ι : Type*}
    (g : ℕ → Fin q → ι → (Fin q → ℝ) → ℝ) (h : ℕ → EuclideanSpace ℝ ι) (n : ℕ) (b : Fin q) :
    let f := fun τ i (x : Fin τ → ℝ) => g (τ / q) (Fin.ofNat q τ) i (𝐐[q, τ] *ᵥ x)
    ampMemDrive f h (q * n + (b : ℕ)) =
      WithLp.toLp 2 fun i => g n b i fun c => ite (n = 0) 0 (h (q * (n - 1) + (c : ℕ) + 1) i) := by
  intro f
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
  have h1 : (q * n + (b : ℕ)) / q = n := by
    rw [Nat.mul_add_div b.pos, Nat.div_eq_of_lt b.isLt, add_zero]
  have h2 : Fin.ofNat q (q * n + (b : ℕ)) = b := Fin.ext (by simp [Nat.mod_eq_of_lt b.isLt])
  change g ((q * n + (b : ℕ)) / q) (Fin.ofNat q (q * n + (b : ℕ))) i
    (𝐐[q, q * n + (b : ℕ)] *ᵥ fun j : Fin (q * n + (b : ℕ)) => h ((j : ℕ) + 1) i) = _
  rw [block_mulVec_history (fun j => h j i) n b, h1, h2]

/-- **Matrix-valued approximate message passing is message passing with memory**: with the columns
run one after the other, `H (k+1) = A X k + √lam/N ⟨v, X k⟩ v - X (k-1) B kᵀ`, column by
column, where `B k a b = N⁻¹ ∑ i, g' k a i (H k i) b`. -/
theorem ampMemField_matrix_succ {q : ℕ} [NeZero q] {ι : Type*} [Fintype ι] {lam : ℝ}
    {g : ℕ → Fin q → ι → (Fin q → ℝ) → ℝ} {g' : ℕ → Fin q → ι → (Fin q → ℝ) → Fin q → ℝ}
    {A : ℕ → (ℕ → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ ι}
    (k : ℕ) (a : Fin q) :
    let f := fun τ i (x : Fin τ → ℝ) => g (τ / q) (Fin.ofNat q τ) i (𝐐[q, τ] *ᵥ x)
    let f' := fun τ i (x : Fin τ → ℝ) =>
      g' (τ / q) (Fin.ofNat q τ) i (𝐐[q, τ] *ᵥ x) ᵥ* 𝐐[q, τ]
    let h := ampMemField lam f f' A v
    let H := fun (i : ι) (b : Fin q) => ite (k = 0) 0 (h (q * (k - 1) + (b : ℕ) + 1) i)
    let X := fun (n : ℕ) (b : Fin q) =>
      WithLp.toLp 2 fun i => g n b i fun c => ite (n = 0) 0 (h (q * (n - 1) + (c : ℕ) + 1) i)
    h (q * k + (a : ℕ) + 1) =
      A (q * k + a) (ampMemHistory lam f f' A v (q * k + (a : ℕ))) +
        (√lam / Fintype.card ι * ⟪v, X k a⟫) • v -
      ite (k = 0) 0
        (∑ b : Fin q, ((Fintype.card ι : ℝ)⁻¹ * ∑ i, g' k a i (H i) b) • X (k - 1) b) := by
  intro f f' h H X
  have hdm (n : ℕ) (b : Fin q) :
      (q * n + (b : ℕ)) / q = n ∧ Fin.ofNat q (q * n + (b : ℕ)) = b :=
    ⟨by rw [Nat.mul_add_div b.pos, Nat.div_eq_of_lt b.isLt, add_zero],
      Fin.ext (by simp [Nat.mod_eq_of_lt b.isLt])⟩
  have hH (i : ι) (n : ℕ) (b : Fin q) :
      𝐐[q, q * n + (b : ℕ)] *ᵥ (fun j : Fin (q * n + (b : ℕ)) => h ((j : ℕ) + 1) i) =
        fun c : Fin q => ite (n = 0) 0 (h (q * (n - 1) + (c : ℕ) + 1) i) :=
    block_mulVec_history (fun j => h j i) n b
  have hX (n : ℕ) (b : Fin q) : ampMemDrive f h (q * n + (b : ℕ)) = X n b :=
    ampMemDrive_matrix g h n b
  have hB (b : Fin q) : (Fintype.card ι : ℝ)⁻¹ *
        ∑ i, g' ((q * k + (a : ℕ)) / q) (Fin.ofNat q (q * k + (a : ℕ))) i
          (𝐐[q, q * k + (a : ℕ)] *ᵥ fun j : Fin (q * k + (a : ℕ)) => h ((j : ℕ) + 1) i) b =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, g' k a i (H i) b := by
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    rw [hH, (hdm k a).1, (hdm k a).2]
  have hs (b : Fin q) : ∑ j : Fin (q * k + (a : ℕ)), 𝐐[q, q * k + (a : ℕ)] b j •
      ampMemDrive f h j = ite (k = 0) 0 (X (k - 1) b) := by
    rw [sum_block_smul (q * k + (a : ℕ)) b fun j => ampMemDrive f h j]
    rcases eq_or_ne k 0 with h0 | h0
    · rw [ite_eq_left h0, ite_eq_right]
      rw [h0, mul_zero, zero_add]
      exact a.isLt.not_ge
    have hle : q ≤ q * k + (a : ℕ) :=
      (Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero h0)).trans (Nat.le_add_right _ _)
    rw [ite_eq_left hle, ite_eq_right h0, (hdm k a).1, hX]
  have hstep := ampMemField_succ_mulVec (fun τ => 𝐐[q, τ]) (lam := lam)
    (G := fun τ i => g (τ / q) (Fin.ofNat q τ) i)
    (G' := fun τ i => g' (τ / q) (Fin.ofNat q τ) i) (A := A) (v := v) (q * k + (a : ℕ))
  refine hstep.trans ?_
  refine congrArg₂ (· - ·) (congrArg _ (congrArg (fun z => (√lam / Fintype.card ι * ⟪v, z⟫) • v)
    (hX k a))) ?_
  refine (sum_congr rfl fun b _ => congrArg₂ (· • ·) (hB b) (hs b)).trans ?_
  split_ifs
  exacts [sum_eq_zero fun _ _ => smul_zero _, rfl]

/-- **State evolution for matrix-valued approximate message passing** with the spiked Gaussian
matrix and side information: the empirical average of a test function of the first `K` blocks of
the iterates and of the side information converges in probability to its expectation under
`μ_τ σ(s) + Z_τ`, where `τ = q k + a` is the time of the column `a` of the block `k`, and `μ` and
the covariances of `Z` are those of state evolution with memory for the interleaved
denoisers. -/
theorem tendsto_measureReal_ampMemField_matrix_goeAction {q : ℕ} [NeZero q] {J S : Type*}
    [Fintype J] [DecidableEq J] [Nonempty J] [MeasurableSpace S] {ν : J → Measure S}
    [∀ j, IsProbabilityMeasure (ν j)] {σ : S → ℝ} {R : ℝ} {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {b : ∀ n, ι n → J} {c : J → ℝ≥0} {lam : ℝ} {lamSeq : ℕ → ℝ}
    {f : ℕ → Fin q → S → (Fin q → ℝ) → ℝ} {f' : ℕ → Fin q → S → (Fin q → ℝ) → Fin q → ℝ}
    {g : ℕ → ℕ → Fin q → S → (Fin q → ℝ) → ℝ}
    {g' : ℕ → ℕ → Fin q → S → (Fin q → ℝ) → Fin q → ℝ} {B L M : ℕ → Fin q → ℝ≥0}
    (hσ : Measurable σ) (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hlam : Tendsto lamSeq atTop (𝓝 lam))
    (hg : ∀ k a, TendstoUniformly (fun n (p : (Fin q → ℝ) × S) => g n k a p.2 p.1)
      (fun p => f k a p.2 p.1) atTop)
    (hg' : ∀ k a d, TendstoUniformly (fun n (p : (Fin q → ℝ) × S) => g' n k a p.2 p.1 d)
      (fun p => f' k a p.2 p.1 d) atTop)
    (hm : ∀ n k a, Measurable fun p : (Fin q → ℝ) × S => g n k a p.2 p.1)
    (hB : ∀ n k a s x, |g n k a s x| ≤ B k a)
    (hd : ∀ n k a s x, HasFDerivAt (g n k a s)
      (∑ d, g' n k a s x d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) d) x)
    (hL : ∀ n k a s x d, |g' n k a s x d| ≤ L k a)
    (hM : ∀ n k a s, LipschitzWith (M k a) (g' n k a s))
    {K : ℕ} {ψ : (Fin K × Fin q → ℝ) × S → ℝ} (hψm : Measurable ψ) {C : ℝ}
    (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0} (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v))
    {ε : ℝ} (hε : 0 < ε) :
    let F := fun τ s (x : Fin τ → ℝ) => f (τ / q) (Fin.ofNat q τ) s (𝐐[q, τ] *ᵥ x)
    Tendsto (fun n : ℕ => ((Measure.pi fun i => ν (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun ka =>
              ampMemField (lamSeq n)
                (fun τ i x => g n (τ / q) (Fin.ofNat q τ) (p.1 i) (𝐐[q, τ] *ᵥ x))
                (fun τ i x => g' n (τ / q) (Fin.ofNat q τ) (p.1 i) (𝐐[q, τ] *ᵥ x) ᵥ* 𝐐[q, τ])
                (goeAction p.2)
                (WithLp.toLp 2 fun i => σ (p.1 i)) (q * ka.1 + ka.2 + 1) i, p.1 i) -
            ∫ y, ψ (fun ka => ampMemMean (∑ j, c j • ν j) σ lam F (q * ka.1 + ka.2) * σ y.1 +
                y.2 (finProdFinEquiv ka), y.1)
              ∂(∑ j, c j • ν j).prod (multivariateGaussian 0 (Matrix.of fun t t' : Fin (K * q) =>
                ampMemCov (∑ j, c j • ν j) σ lam F t t'))|}) atTop (𝓝 0) := by
  intro F
  obtain ⟨L', M', hp⟩ := IsAmpMemParameters.of_mulVec (d := fun _ => q) (fun τ => 𝐐[q, τ])
    (f := fun τ => f (τ / q) (Fin.ofNat q τ)) (f' := fun τ => f' (τ / q) (Fin.ofNat q τ))
    (g := fun n τ => g n (τ / q) (Fin.ofNat q τ)) (g' := fun n τ => g' n (τ / q) (Fin.ofNat q τ))
    (B := fun τ => B (τ / q) (Fin.ofNat q τ)) (L := fun τ => L (τ / q) (Fin.ofNat q τ))
    (M := fun τ => M (τ / q) (Fin.ofNat q τ)) hlam (fun τ => hg _ _) (fun τ => hg' _ _)
    (fun n τ => hm n _ _) (fun n τ => hB n _ _) (fun n τ => hd n _ _) (fun n τ => hL n _ _)
    (fun n τ => hM n _ _)
  have hidx (ka : Fin K × Fin q) : (finProdFinEquiv ka : ℕ) = q * ka.1 + ka.2 := by
    rw [finProdFinEquiv_apply_val, add_comm]
  have h := tendsto_measureReal_ampMemField_goeAction (ν := ν) (b := b) (c := c) hσ hR hcard hc
    hp (K := K * q) (ψ := fun p => ψ (fun ka => p.1 (finProdFinEquiv ka), p.2))
    (hψm.comp (by fun_prop)) (fun p => hψC _)
    (fun v => LipschitzWith.of_dist_le_mul fun t t' =>
      ((hψL v).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        ((dist_pi_le_iff dist_nonneg).2 fun ka => dist_le_pi_dist t t' _) Lψ.coe_nonneg)) hε
  simpa only [hidx] using h

end ProbabilityTheory
