/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPMatrix
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPRecursion
import LeanMachineLearning.ForMathlib.Analysis.Normed.Module.UniformSMul

/-!
# Block message passing with matrix-valued iterates

Split the coordinates into blocks and let one block be active at each time: the denoisers vanish on
the other ones. The symmetric matrix-valued iteration then computes, on every coordinate outside the
active block, the iteration
`H (k+1) = W f(k, H k) / √n - f(k-1, H (k-1)) B kᵀ`, `B k = n⁻¹ ∑ j, ∇f(k, H k j)`,
where the sums run over the active block and `W` is the symmetrised noise. With two blocks which
take turns this is rectangular approximate message passing, the iteration (4.4)-(4.7) of the second
reference, with its own normalisation `n` and no rescaling of the iterates.

## Main results

* `ProbabilityTheory.ampMemField_block_matrix_succ`: the recursion, for any schedule of the blocks.
* `ProbabilityTheory.ampMemField_block_matrix_succ_of_deriv_eq_zero`: a column with a constant
  denoiser has no Onsager term, so that a teacher can be carried as a column of the iterates.
* `ProbabilityTheory.tendsto_measureReal_ampMemField_block_matrix_goeAction`: state evolution when
  each block has its own denoisers and they are multiplied by a converging factor, as the factor
  `√N / √n` of the recursion.

## References

* A. Javanmard and A. Montanari, *State evolution for general approximate message passing
  algorithms, with applications to spatial coupling*, Information and Inference 2 (2013), for the
  reduction of rectangular to symmetric message passing.
* B. Loureiro, habilitation thesis, equations (4.4)-(4.7).
* C. Gerbelot and R. Berthier, *Graph-based approximate message passing iterations*, Information
  and Inference 12 (2023).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped RealInnerProductSpace NNReal Matrix

namespace ProbabilityTheory

variable {q : ℕ} [NeZero q] {ι J : Type*} [Fintype ι] [DecidableEq J]

/-- The matrix that selects the previous block of iterates, as in the matrix-valued iteration. -/
local notation "𝐐[" q ", " τ "]" => Matrix.of fun (b : Fin q) (j : Fin τ) =>
  ite (q ≤ τ ∧ q * (τ / q - 1) + (b : ℕ) = (j : ℕ)) (1 : ℝ) 0

/-- The denoisers scaled by `√N / √n` turn the normalisations by `N` into normalisations by
`n`. -/
private theorem block_scale {N : ℝ} (hN : 0 < N) {n : ℝ} (hn : 0 ≤ n) :
    (√N)⁻¹ * (√N / √n) = (√n)⁻¹ ∧ N⁻¹ * (√N / √n) * (√N / √n) = n⁻¹ := by
  have hsN : √N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  refine ⟨by rw [div_eq_mul_inv, inv_mul_cancel_left₀ hsN], ?_⟩
  have h : √N / √n * (√N / √n) = N / n := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hN.le, Real.mul_self_sqrt hn]
  rw [mul_assoc, h, div_eq_mul_inv, inv_mul_cancel_left₀ hN.ne']

/-- **Block message passing inside the symmetric one.** The coordinate `j` belongs to the block
`t j`, and at time `k` only the block `β k` is active. On a coordinate `i` outside it, the iterate
is given by the recursion with the sums over the active block, normalised by `n`. -/
theorem ampMemField_block_matrix_succ (t : ι → J) (β : ℕ → J) {n : ℝ} (hn : 0 ≤ n)
    (f : ℕ → Fin q → ι → (Fin q → ℝ) → ℝ) (f' : ℕ → Fin q → ι → (Fin q → ℝ) → Fin q → ℝ)
    (G : EuclideanSpace ℝ (ι × ι)) (v : EuclideanSpace ℝ ι) (k : ℕ) (a : Fin q) {i : ι}
    (hi : t i ≠ β k) :
    let c := √(Fintype.card ι) / √n
    let g := fun k a j x => c * ite (t j = β k) (f k a j x) 0
    let g' := fun k a j x d => c * ite (t j = β k) (f' k a j x d) 0
    let h := ampMemField 0 (fun τ j x => g (τ / q) (Fin.ofNat q τ) j (𝐐[q, τ] *ᵥ x))
      (fun τ j x => g' (τ / q) (Fin.ofNat q τ) j (𝐐[q, τ] *ᵥ x) ᵥ* 𝐐[q, τ])
      (goeAction G) v
    let H := fun (m : ℕ) (j : ι) (b : Fin q) =>
      ite (m = 0) 0 (h (q * (m - 1) + (b : ℕ) + 1) j)
    h (q * k + (a : ℕ) + 1) i =
      (∑ j, (G (i, j) + G (j, i)) / √2 * ite (t j = β k) (f k a j (H k j)) 0) / √n -
      ite (k = 0) 0 (∑ b : Fin q,
        (n⁻¹ * ∑ j, ite (t j = β k) (f' k a j (H k j) b) 0) *
          ite (t i = β (k - 1)) (f (k - 1) b i (H (k - 1) i)) 0) := by
  intro c g g' h H
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  obtain ⟨hc1, hc2⟩ : (√(Fintype.card ι))⁻¹ * c = (√n)⁻¹ ∧
      (Fintype.card ι : ℝ)⁻¹ * c * c = n⁻¹ := block_scale hN hn
  have hstep := congrArg (fun z : EuclideanSpace ℝ ι => z i)
    (ampMemField_matrix_succ (lam := 0) (g := g) (g' := g') (A := goeAction G) (v := v) k a)
  have hdrive := ampMemDrive_matrix g h k a
  refine hstep.trans ?_
  simp only [Real.sqrt_zero, zero_div, zero_mul, zero_smul, add_zero, PiLp.sub_apply]
  congr 1
  · have hsum : (∑ j, (G (i, j) + G (j, i)) * g k a j (H k j)) / √2 =
        c * ∑ j, (G (i, j) + G (j, i)) / √2 * ite (t j = β k) (f k a j (H k j)) 0 := by
      rw [sum_div, mul_sum]
      exact sum_congr rfl fun j _ => by simp only [g]; ring
    set X : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j => g k a j (H k j) with hX
    have hist : ite (q * k + (a : ℕ) ≤ q * k + (a : ℕ)) (ampMemDrive
        (fun τ j x => g (τ / q) (Fin.ofNat q τ) j (𝐐[q, τ] *ᵥ x)) h (q * k + (a : ℕ))) 0 = X :=
      (ite_eq_left le_rfl).trans hdrive
    have hA := congrArg (fun z : EuclideanSpace ℝ ι =>
      (√(Module.finrank ℝ (EuclideanSpace ℝ ι)))⁻¹ • goeMul G z) hist
    refine (congrArg (fun z : EuclideanSpace ℝ ι => z i) hA).trans ?_
    simp only [hX, PiLp.smul_apply, smul_eq_mul, finrank_euclideanSpace]
    rw [hsum, ← mul_assoc, hc1, inv_mul_eq_div]
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    simp only [ite_eq_right hk, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun b _ => ?_
    have hx : (g (k - 1) b i fun d => ite (k - 1 = 0) 0
          (h (q * (k - 1 - 1) + (d : ℕ) + 1) i)) =
        c * ite (t i = β (k - 1)) (f (k - 1) b i (H (k - 1) i)) 0 := rfl
    have hB : (∑ j, g' k a j (fun d => ite (k = 0) 0 (h (q * (k - 1) + (d : ℕ) + 1) j)) b) =
        c * ∑ j, ite (t j = β k) (f' k a j (H k j) b) 0 := by
      rw [mul_sum]
    simp only [ite_eq_right hk] at hB
    rw [hx, hB, ← hc2]
    ring

/-- **A column with a constant denoiser has no Onsager term**: if the derivatives of the denoisers
of the column `a` vanish at time `k`, the next iterate of that column is the noise applied to the
denoised column. With `f k a j x = w j`, the entry of a teacher, this is exactly `X w`. -/
theorem ampMemField_block_matrix_succ_of_deriv_eq_zero (t : ι → J) (β : ℕ → J) {n : ℝ}
    (hn : 0 ≤ n) (f : ℕ → Fin q → ι → (Fin q → ℝ) → ℝ)
    (f' : ℕ → Fin q → ι → (Fin q → ℝ) → Fin q → ℝ) (G : EuclideanSpace ℝ (ι × ι))
    (v : EuclideanSpace ℝ ι) (k : ℕ) (a : Fin q) {i : ι} (hi : t i ≠ β k)
    (hf' : ∀ j x b, f' k a j x b = 0) :
    let c := √(Fintype.card ι) / √n
    let g := fun k a j x => c * ite (t j = β k) (f k a j x) 0
    let g' := fun k a j x d => c * ite (t j = β k) (f' k a j x d) 0
    let h := ampMemField 0 (fun τ j x => g (τ / q) (Fin.ofNat q τ) j (𝐐[q, τ] *ᵥ x))
      (fun τ j x => g' (τ / q) (Fin.ofNat q τ) j (𝐐[q, τ] *ᵥ x) ᵥ* 𝐐[q, τ])
      (goeAction G) v
    let H := fun (m : ℕ) (j : ι) (b : Fin q) =>
      ite (m = 0) 0 (h (q * (m - 1) + (b : ℕ) + 1) j)
    h (q * k + (a : ℕ) + 1) i =
      (∑ j, (G (i, j) + G (j, i)) / √2 * ite (t j = β k) (f k a j (H k j)) 0) / √n := by
  intro c g g' h H
  refine (ampMemField_block_matrix_succ t β hn f f' G v k a hi).trans ?_
  simp [hf', H, h, g, g', c]

/-- **State evolution for block message passing.** The coordinate `i` belongs to the block `b n i`,
its side information has the law of that block, and at time `q k + a` it applies the denoiser of
its block, multiplied by `r n → ρ`. The empirical average of a test function of the first `K`
matrix iterates, the block and the side information converges in probability to its expectation
under state evolution for the mixture of the blocks, with the denoisers multiplied by `ρ`. -/
theorem tendsto_measureReal_ampMemField_block_matrix_goeAction {S : Type*} [Fintype J]
    [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace S]
    {μ : J → Measure S} [∀ j, IsProbabilityMeasure (μ j)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {b : ∀ n, ι n → J} {c : J → ℝ≥0} {r : ℕ → ℝ} {ρ : ℝ}
    {f : ℕ → Fin q → J → S → (Fin q → ℝ) → ℝ}
    {f' : ℕ → Fin q → J → S → (Fin q → ℝ) → Fin q → ℝ} {B L M : ℕ → Fin q → ℝ≥0}
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hr : Tendsto r atTop (𝓝 ρ))
    (hm : ∀ k a j, Measurable fun p : (Fin q → ℝ) × S => f k a j p.2 p.1)
    (hB : ∀ k a j s x, |f k a j s x| ≤ B k a)
    (hd : ∀ k a j s x, HasFDerivAt (f k a j s)
      (∑ d, f' k a j s x d • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) d) x)
    (hL : ∀ k a j s x d, |f' k a j s x d| ≤ L k a)
    (hM : ∀ k a j s, LipschitzWith (M k a) (f' k a j s))
    {K : ℕ} {ψ : (Fin K × Fin q → ℝ) × J × S → ℝ} (hψm : Measurable ψ) {C : ℝ}
    (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0} (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v))
    {ε : ℝ} (hε : 0 < ε) :
    let ν := ∑ j, c j • (μ j).map (Prod.mk j)
    let F := fun τ (y : J × S) (x : Fin τ → ℝ) =>
      ρ * f (τ / q) (Fin.ofNat q τ) y.1 y.2 (𝐐[q, τ] *ᵥ x)
    Tendsto (fun n : ℕ => ((Measure.pi fun i => μ (b n i)).prod
        (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))).real
          {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (fun ka =>
              ampMemField 0
                (fun τ i x => r n * f (τ / q) (Fin.ofNat q τ) (b n i) (p.1 i) (𝐐[q, τ] *ᵥ x))
                (fun τ i x => (fun d => r n *
                  f' (τ / q) (Fin.ofNat q τ) (b n i) (p.1 i) (𝐐[q, τ] *ᵥ x) d) ᵥ* 𝐐[q, τ])
                (goeAction p.2) 0 (q * ka.1 + ka.2 + 1) i, b n i, p.1 i) -
            ∫ y, ψ (fun ka => y.2 (finProdFinEquiv ka), y.1)
              ∂ν.prod (multivariateGaussian 0 (Matrix.of fun t t' : Fin (K * q) =>
                ampMemCov ν 0 0 F t t'))|}) atTop (𝓝 0) := by
  intro ν F
  obtain ⟨C₀, hC₀⟩ := hr.abs.bddAbove_range
  have hC (n : ℕ) : |r n| ≤ C₀.toNNReal := (hC₀ ⟨n, rfl⟩).trans (Real.le_coe_toNNReal C₀)
  have hmul (D : ℝ≥0) (n : ℕ) (y : ℝ) (hy : |y| ≤ D) : |r n * y| ≤ (C₀.toNNReal * D : ℝ≥0) := by
    rw [abs_mul, NNReal.coe_mul]
    exact mul_le_mul (hC n) hy (abs_nonneg _) (NNReal.coe_nonneg _)
  have hmk (j : J) : Measurable (Prod.mk j : S → J × S) := measurable_prodMk_left
  have (j : J) : IsProbabilityMeasure ((μ j).map (Prod.mk j)) :=
    (Measure.isProbabilityMeasure_map_iff (hmk j).aemeasurable).2 inferInstance
  have htag (g : (Fin q → ℝ) × S → J → ℝ) (hg : ∀ j, Measurable fun p => g p j) :
      Measurable fun p : (Fin q → ℝ) × J × S => g (p.1, p.2.2) p.2.1 := by
    have : Measurable fun p : J × (Fin q → ℝ) × S => g p.2 p.1 :=
      measurable_from_prod_countable_right hg
    exact this.comp (f := fun p : (Fin q → ℝ) × J × S => (p.2.1, p.1, p.2.2)) (by fun_prop)
  have h := tendsto_measureReal_ampMemField_matrix_goeAction (q := q)
    (ν := fun j => (μ j).map (Prod.mk j)) (σ := fun _ => 0) (R := 0) (b := b) (c := c)
    (lam := 0) (lamSeq := fun _ => 0) (f := fun k a y x => ρ * f k a y.1 y.2 x)
    (f' := fun k a y x d => ρ * f' k a y.1 y.2 x d)
    (g := fun n k a y x => r n * f k a y.1 y.2 x)
    (g' := fun n k a y x d => r n * f' k a y.1 y.2 x d)
    (B := fun k a => C₀.toNNReal * B k a) (L := fun k a => C₀.toNNReal * L k a)
    (M := fun k a => C₀.toNNReal * M k a) measurable_const
    (fun _ => Eventually.of_forall fun _ => by simp) hcard hc tendsto_const_nhds
    (fun k a => tendstoUniformly_smul_of_norm_le hr fun p => hB k a p.2.1 p.2.2 p.1)
    (fun k a d => tendstoUniformly_smul_of_norm_le hr fun p => hL k a p.2.1 p.2.2 p.1 d)
    (fun n k a => (htag (fun p j => f k a j p.2 p.1) (hm k a)).const_mul _)
    (fun n k a y x => hmul (B k a) n _ (hB k a y.1 y.2 x))
    (fun n k a y x => ((hd k a y.1 y.2 x).const_mul (r n)).congr_fderiv
      (by simp only [Finset.smul_sum, smul_smul]))
    (fun n k a y x d => hmul (L k a) n _ (hL k a y.1 y.2 x d))
    (fun n k a y => ((lipschitzWith_smul (r n)).comp (hM k a y.1 y.2)).weaken
      (mul_le_mul_left (by exact_mod_cast hC n) _))
    (K := K) hψm hψC hψL hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => measureReal_nonneg) fun n => ?_
  have hT := (measurePreserving_pi (fun i => μ (b n i))
    (fun i => (μ (b n i)).map (Prod.mk (b n i)))
    fun i => ⟨hmk _, rfl⟩).prod (MeasurePreserving.id (stdGaussian
      (EuclideanSpace ℝ (ι n × ι n))))
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [← hT.map_eq]
  refine le_trans (le_of_eq (congrArg _ ?_)) (Measure.le_map_apply hT.measurable.aemeasurable _)
  ext p
  simp only [Set.preimage_ofPred_eq, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd, id_eq,
    mul_zero, zero_add, ← WithLp.toLp_zero]
  rfl

end ProbabilityTheory
