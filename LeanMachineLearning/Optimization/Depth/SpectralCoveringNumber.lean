/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import TauCeti.Statistics.Learning.Rademacher.Basic
public import TauCeti.Topology.MetricSpace.CoveringNumbers
import LeanMachineLearning.ForMathlib.Analysis.Convex.MaureyCovering
import LeanMachineLearning.ForMathlib.Probability.Moments.RademacherCovering
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.CoveringNumberComposition
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.CoveringNumberImage
import TauCeti.Analysis.Normed.Lp.PiLp.Lipschitz
import TauCeti.Data.Fin.PartialProd

/-!
# Covering numbers of deep networks with bounded spectral norms

A network with `L` layers maps the output `y i` of the layer `i` to
`y (i + 1) = σ i (W i * y i)`. The activation `σ i` is a `ρ i`-Lipschitz map of Euclidean spaces
with `σ i 0 = 0`. It can mix the coordinates, as max pooling does, and it can change the dimension.
The weight matrix `W i` has operator norm at most `s i`, and the Euclidean norms of the rows of
`W i - M i` have sum at most `b i`, for a fixed reference matrix `M i`, such as `0` or the initial
weights. The outputs on a finite sample `x` are considered together, with the norm
`(∑ k, ‖x k‖ ^ 2) ^ (1 / 2)`.

The number of balls of radius `ε` needed to cover the outputs of all these networks is at most
`(2 D) ^ ⌊(‖x‖ * ∏ ρ i s i) ^ 2 / ε ^ 2 * (∑ i, (b i / s i) ^ (2 / 3)) ^ 3⌋`, where `D` is at least
the number of entries of each weight matrix. The centers of the balls can be any vectors. They do
not have to be outputs of such networks.

The networks are indexed by an arbitrary type `T`, and only the recursion for the outputs of the
layers is used.

## Main results

* `NeuralNetwork.externalCoveringNumber_matrix_mulVec_le`: one linear layer.
* `NeuralNetwork.externalCoveringNumber_range_layers_le_of_tolerances`: all layers, with a tolerance
  for each layer.
* `NeuralNetwork.externalCoveringNumber_range_layers_le`: the best choice of the tolerances.
* `NeuralNetwork.empiricalRademacherComplexity_layers_le`: the bound for the empirical Rademacher
  complexity.
* `NeuralNetwork.empiricalRademacherComplexity_realizeWeights_le_of_l2_opNorm`: the case of
  multilayer perceptrons without bias terms.

## References

* M. Telgarsky, *Deep learning theory lecture notes* (2021), Section 16.
* P. Bartlett, D. Foster and M. Telgarsky, *Spectrally-normalized margin bounds for neural
  networks*, NeurIPS 2017.
-/

public section

open Finset Matrix Metric Set TauCeti WithLp
open scoped NNReal Matrix.Norms.L2Operator

namespace NeuralNetwork

variable {ι : Type*} [Fintype ι]

/-- **Covering numbers of a linear layer.** Let `u` be a sample of vectors with norm at most `B`.
The samples `W u k` for the matrices `W` such that the Euclidean norms of the rows of `W - M` have
sum at most `b` have external covering number at most `(2 * D) ^ ⌊(b * B) ^ 2 / ε ^ 2⌋` at the scale
`ε`, where `D ≠ 0` is at least the number of entries of `W`. The scale `ε = 0` is allowed if
`b = 0`. -/
theorem externalCoveringNumber_matrix_mulVec_le {m p : Type*} [Fintype m] [Fintype p]
    (M : Matrix m p ℝ) (u : PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ p) {b B : ℝ} (hu : ‖u‖ ≤ B)
    {D : ℕ} (hD : D ≠ 0) (hcard : Fintype.card m * Fintype.card p ≤ D) {ε : ℝ≥0}
    (hε : ε = 0 → b = 0) :
    externalCoveringNumber ε ((fun W : Matrix m p ℝ ↦
        (toLp 2 fun k ↦ toLp 2 (W *ᵥ u k) : PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ m)) ''
      {W | ∑ i, √(∑ j, (W i j - M i j) ^ 2) ≤ b}) ≤
        (((2 * D) ^ ⌊(b * B) ^ 2 / ε ^ 2⌋₊ : ℕ) : ℕ∞) := by
  classical
  let v (i : m) (j : p) : PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ m :=
    toLp 2 fun k ↦ EuclideanSpace.single i (u k j)
  let y₀ : PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ m := toLp 2 fun k ↦ toLp 2 (M *ᵥ u k)
  have hv (i : m) (j : p) : ‖v i j‖ ≤ √(∑ k, u k j ^ 2) := by
    simp [v, PiLp.norm_eq_of_L2]
  have ha : ∑ j, √(∑ k, u k j ^ 2) ^ 2 ≤ B ^ 2 := by
    calc ∑ j, √(∑ k, u k j ^ 2) ^ 2 = ‖u‖ ^ 2 := by
          simp only [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), PiLp.norm_sq_eq_of_L2,
            Real.norm_eq_abs, sq_abs]
          exact sum_comm
      _ ≤ B ^ 2 := by gcongr
  refine (externalCoveringNumber_mono_set ?_).trans
    ((Metric.externalCoveringNumber_image_le (f := fun y ↦ y₀ + y) (ε := ε)
      fun _ _ _ h ↦ by rwa [edist_add_left]).trans
    (externalCoveringNumber_sum_smul_le hv ((norm_nonneg u).trans hu) ha hD hcard hε))
  · rintro _ ⟨W, hW, rfl⟩
    refine ⟨_, ⟨fun i j ↦ W i j - M i j, hW, rfl⟩, ?_⟩
    ext k i
    simp [y₀, v, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_apply, Pi.single_apply]

/-- One layer of a network is Lipschitz, on samples of vectors. The constant is the product of the
Lipschitz constant of the activation and a bound for the operator norm of the matrix. -/
theorem lipschitzWith_layer {m p F : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    [PseudoEMetricSpace F] {σ : EuclideanSpace ℝ m → F} {ρ s : ℝ≥0} (hσ : LipschitzWith ρ σ)
    {W : Matrix m p ℝ} (hW : ‖W‖ ≤ s) :
    LipschitzWith (ρ * s) (WithLp.map 2 (Pi.map fun (_ : ι) (v : EuclideanSpace ℝ p) ↦
      σ (toLp 2 (W *ᵥ v))) : PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ p) → PiLp 2 fun _ : ι ↦ F) := by
  refine LipschitzWith.withLpPiMap fun _ ↦ hσ.comp (LipschitzWith.of_dist_le_mul fun v w ↦ ?_)
  rw [dist_eq_norm, dist_eq_norm, ← toLp_sub, ← Matrix.mulVec_sub]
  exact (W.l2_opNorm_mulVec _).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))

section Layers

variable {L : ℕ} {T : Type*} {p : Fin (L + 1) → Type*} {q : Fin L → Type*} [∀ i, Fintype (p i)]
  [∀ i, DecidableEq (p i)] [∀ i, Fintype (q i)]
  {σ : ∀ i : Fin L, EuclideanSpace ℝ (q i) → EuclideanSpace ℝ (p i.succ)} {ρ s : Fin L → ℝ≥0}
  {M : ∀ i : Fin L, Matrix (q i) (p i.castSucc) ℝ} {b : Fin L → ℝ≥0}
  {W : T → ∀ i : Fin L, Matrix (q i) (p i.castSucc) ℝ}
  {y : T → ∀ i, PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ (p i)}
  {x : PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ (p 0)}

/-- The output of the layer `i` has norm at most `‖x‖ * ∏ j < i, ρ j * s j`. -/
theorem norm_layer_le (hσ : ∀ i, LipschitzWith (ρ i) (σ i)) (hσ0 : ∀ i, σ i 0 = 0)
    (hs : ∀ t i, ‖W t i‖ ≤ s i) (h0 : ∀ t, y t 0 = x)
    (hy : ∀ t i k, y t i.succ k = σ i (toLp 2 (W t i *ᵥ y t i.castSucc k))) (t : T)
    (i : Fin (L + 1)) : ‖y t i‖ ≤ ‖x‖ * Fin.partialProd (fun i ↦ ρ i * s i) i := by
  induction i using Fin.induction with
  | zero => simp [h0]
  | succ i ih =>
    have h := (lipschitzWith_layer (ι := ι) (hσ i) (hs t i)).norm_le_mul
      (by ext k : 1; simp [hσ0]) (y t i.castSucc)
    have hstep : y t i.succ = WithLp.map 2 (Pi.map fun (_ : ι)
        (v : EuclideanSpace ℝ (p i.castSucc)) ↦ σ i (toLp 2 (W t i *ᵥ v))) (y t i.castSucc) := by
      ext k : 1
      exact hy t i k
    rw [hstep, Fin.partialProd_succ, NNReal.coe_mul]
    refine h.trans ?_
    calc ((ρ i * s i : ℝ≥0) : ℝ) * ‖y t i.castSucc‖
        ≤ (ρ i * s i : ℝ≥0) * (‖x‖ * Fin.partialProd (fun i ↦ ρ i * s i) i.castSucc) := by gcongr
      _ = _ := by ring

/-- **Covering numbers of a network with a tolerance for each layer.** Let the layers of the
networks be `y (i + 1) = σ i (W i * y i)`, with the same input `y 0 = x`, and let the activations
satisfy `σ i 0 = 0` and be `ρ i`-Lipschitz. Let the matrices `W i` have operator norm at most `s i`,
and let the Euclidean norms of the rows of `W i - M i` have sum at most `b i`. Let `ε i` be a
tolerance for the layer `i`, where `ε i = 0` only if `b i = 0`, and let
`r (i + 1) = ρ i * s i * r i + ρ i * ε i`. Then the outputs of the networks have external covering
number at most `(2 D) ^ ∑ i, ⌊(b i * (‖x‖ * ∏ j < i, ρ j * s j)) ^ 2 / ε i ^ 2⌋` at the scale
`r L`, where `D ≠ 0` is at least the number of entries of each matrix `W i`. -/
theorem externalCoveringNumber_range_layers_le_of_tolerances
    (hσ : ∀ i, LipschitzWith (ρ i) (σ i)) (hσ0 : ∀ i, σ i 0 = 0) (hs : ∀ t i, ‖W t i‖ ≤ s i)
    (hb : ∀ t i, ∑ j, √(∑ l, (W t i j l - M i j l) ^ 2) ≤ b i) (h0 : ∀ t, y t 0 = x)
    (hy : ∀ t i k, y t i.succ k = σ i (toLp 2 (W t i *ᵥ y t i.castSucc k)))
    {D : ℕ} (hD : D ≠ 0) (hcard : ∀ i, Fintype.card (q i) * Fintype.card (p i.castSucc) ≤ D)
    {ε : Fin L → ℝ≥0} (hε : ∀ i, ε i = 0 → b i = 0) {r : Fin (L + 1) → ℝ≥0}
    (hr : ∀ i : Fin L, r i.succ = ρ i * s i * r i.castSucc + ρ i * ε i) :
    externalCoveringNumber (r (Fin.last L)) (range fun t ↦ y t (Fin.last L)) ≤
      (((2 * D) ^ ∑ i : Fin L, ⌊(b i * (‖x‖ * Fin.partialProd (fun i ↦ ρ i * s i) i.castSucc)) ^ 2 /
        ε i ^ 2⌋₊ : ℕ) : ℕ∞) := by
  let R (i : Fin (L + 1)) : ℝ := ‖x‖ * Fin.partialProd (fun i ↦ ρ i * s i) i
  let G (i : Fin L) (V : Matrix (q i) (p i.castSucc) ℝ) :
      PiLp 2 (fun _ : ι ↦ EuclideanSpace ℝ (p i.castSucc)) →
        PiLp 2 fun _ : ι ↦ EuclideanSpace ℝ (p i.succ) :=
    WithLp.map 2 (Pi.map fun _ (v : EuclideanSpace ℝ (p i.castSucc)) ↦ σ i (toLp 2 (V *ᵥ v)))
  let F (i : Fin L) := G i '' {V | ‖V‖ ≤ s i ∧ ∑ j, √(∑ l, (V j l - M i j l) ^ 2) ≤ b i}
  have h := externalCoveringNumber_le_partialProd (K := fun i ↦ closedBall 0 (R i))
    (U := fun i ↦ range fun t ↦ y t i) (F := F) (s := fun i ↦ ρ i * s i)
    (δ := fun i ↦ ρ i * ε i) (r := r)
    (M := fun i ↦ (2 * D) ^ ⌊(b i * R i.castSucc) ^ 2 / (ε i : ℝ) ^ 2⌋₊)
    (fun i ↦ (isCompact_closedBall _ _).isComplete) (fun i ↦ convex_closedBall _ _)
    (fun i ↦ range_subset_iff.2 fun t ↦ mem_closedBall_zero_iff.2
      (norm_layer_le hσ hσ0 hs h0 hy t i))
    (by rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩; exact (h0 t).trans (h0 t').symm)
    (fun i ↦ range_subset_iff.2 fun t ↦ ⟨G i (W t i), ⟨_, ⟨hs t i, hb t i⟩, rfl⟩, _, ⟨t, rfl⟩, by
      ext k : 1
      exact (hy t i k).symm⟩) hr
    (by rintro i _ ⟨V, hV, rfl⟩; exact (lipschitzWith_layer (hσ i) hV.1).lipschitzOnWith)
    (fun i u hu ↦ ?_) (Fin.last L)
  · rwa [Fin.partialProd_last, prod_pow_eq_pow_sum] at h
  · refine (externalCoveringNumber_mono_set ?_).trans
      (((LipschitzWith.withLpPiMap (p := 2) fun _ : ι ↦ hσ i).externalCoveringNumber_image_le (ε i)
        _).trans (externalCoveringNumber_matrix_mulVec_le (M i) u (mem_closedBall_zero_iff.1 hu) hD
          (hcard i) fun h ↦ by rw [hε i h, NNReal.coe_zero]))
    rintro _ ⟨_, ⟨V, hV, rfl⟩, rfl⟩
    exact ⟨_, ⟨V, hV.2, rfl⟩, rfl⟩

/-- If one of the bounds is zero, then the output of the network is zero. -/
private theorem externalCoveringNumber_range_layers_le_one
    (hσ : ∀ i, LipschitzWith (ρ i) (σ i)) (hσ0 : ∀ i, σ i 0 = 0) (hs : ∀ t i, ‖W t i‖ ≤ s i)
    (h0 : ∀ t, y t 0 = x)
    (hy : ∀ t i k, y t i.succ k = σ i (toLp 2 (W t i *ᵥ y t i.castSucc k)))
    (hP : Fin.partialProd (fun i ↦ ρ i * s i) (Fin.last L) = 0) (ε : ℝ≥0) :
    externalCoveringNumber ε (range fun t ↦ y t (Fin.last L)) ≤ 1 := by
  refine (externalCoveringNumber_mono_set (B := {0}) (range_subset_iff.2 fun t ↦ ?_)).trans
    ((externalCoveringNumber_le_encard_self _).trans (encard_singleton _).le)
  have h := norm_layer_le hσ hσ0 hs h0 hy t (Fin.last L)
  rw [hP, NNReal.coe_zero, mul_zero] at h
  exact norm_le_zero_iff.1 h

/-- The partial products of nonzero numbers are nonzero. -/
private theorem partialProd_ne_zero {f : Fin L → ℝ≥0} (hf : ∀ i, f i ≠ 0) (i : Fin (L + 1)) :
    Fin.partialProd f i ≠ 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => simpa only [Fin.partialProd_succ] using mul_ne_zero ih (hf i)

/-- The cube of the power with exponent `2 / 3` is the square. -/
private theorem sq_eq_rpow_two_thirds_pow_three (x : ℝ≥0) :
    (x : ℝ) ^ 2 = ((x ^ (2 / 3 : ℝ) : ℝ≥0) : ℝ) ^ 3 := by
  rw [NNReal.coe_rpow, ← Real.rpow_mul_natCast x.coe_nonneg, ← Real.rpow_natCast]
  norm_num

/-- The tolerance of a layer in the best choice, and the number of sampled entries for it. -/
private theorem sq_div_sq_tolerance_eq {b s a A P Q ε X : ℝ} (hs : s ≠ 0) (hP : P ≠ 0) (hA : A ≠ 0)
    (ha : a ≠ 0) (hab : (b / s) ^ 2 = a ^ 3) :
    (b * (X * P)) ^ 2 / (a / A * ε * s * P / Q) ^ 2 = (X * Q) ^ 2 / ε ^ 2 * A ^ 2 * a := by
  have hb : b ^ 2 = a ^ 3 * s ^ 2 := by rw [← hab]; field_simp
  rw [mul_pow, hb]
  field_simp

/-- **Covering numbers of networks with bounded spectral norms.** Let the layers of the networks be
`y (i + 1) = σ i (W i * y i)`, with the same input `y 0 = x`, and let the activations satisfy
`σ i 0 = 0` and be `ρ i`-Lipschitz. Let the matrices `W i` have operator norm at most `s i`, and let
the Euclidean norms of the rows of `W i - M i` have sum at most `b i`. Then the outputs of the
networks have external covering number at most
`(2 D) ^ ⌊(‖x‖ * ∏ ρ i * s i) ^ 2 / ε ^ 2 * (∑ i, (b i / s i) ^ (2 / 3)) ^ 3⌋` at every scale
`ε > 0`, where `D ≠ 0` is at least the number of entries of each matrix `W i`. -/
theorem externalCoveringNumber_range_layers_le
    (hσ : ∀ i, LipschitzWith (ρ i) (σ i)) (hσ0 : ∀ i, σ i 0 = 0) (hs : ∀ t i, ‖W t i‖ ≤ s i)
    (hb : ∀ t i, ∑ j, √(∑ l, (W t i j l - M i j l) ^ 2) ≤ b i) (h0 : ∀ t, y t 0 = x)
    (hy : ∀ t i k, y t i.succ k = σ i (toLp 2 (W t i *ᵥ y t i.castSucc k)))
    {D : ℕ} (hD : D ≠ 0) (hcard : ∀ i, Fintype.card (q i) * Fintype.card (p i.castSucc) ≤ D)
    {ε : ℝ≥0} (hε : ε ≠ 0) :
    externalCoveringNumber ε (range fun t ↦ y t (Fin.last L)) ≤
      (((2 * D) ^ ⌊(‖x‖ * ∏ i, (ρ i * s i : ℝ)) ^ 2 / ε ^ 2 *
        (∑ i, (b i / s i : ℝ) ^ (2 / 3 : ℝ)) ^ 3⌋₊ : ℕ) : ℕ∞) := by
  let P := Fin.partialProd fun i ↦ ρ i * s i
  have hPL : P (Fin.last L) = ∏ i, ρ i * s i := Fin.partialProd_last _
  have hPL' : (P (Fin.last L) : ℝ) = ∏ i, (ρ i * s i : ℝ) := by rw [hPL]; push_cast; rfl
  rw [← hPL']
  rcases eq_or_ne (P (Fin.last L)) 0 with hP0 | hP0
  · refine (externalCoveringNumber_range_layers_le_one hσ hσ0 hs h0 hy hP0 ε).trans ?_
    exact_mod_cast Nat.one_le_pow _ _ (by positivity)
  have hne (i : Fin L) : ρ i * s i ≠ 0 := prod_ne_zero_iff.1 (hPL ▸ hP0) i (mem_univ i)
  have hs0 (i : Fin L) : s i ≠ 0 := right_ne_zero_of_mul (hne i)
  have hP (i : Fin (L + 1)) : P i ≠ 0 := partialProd_ne_zero hne i
  let a (i : Fin L) : ℝ≥0 := (b i / s i) ^ (2 / 3 : ℝ)
  have ha3 (i : Fin L) : ((b i : ℝ) / s i) ^ 2 = (a i : ℝ) ^ 3 := by
    rw [← NNReal.coe_div, sq_eq_rpow_two_thirds_pow_three]
  have ha0 (i : Fin L) (h : a i = 0) : b i = 0 :=
    (div_eq_zero_iff.1 (NNReal.rpow_eq_zero_iff.1 h).1).resolve_right (hs0 i)
  let A := ∑ i, a i
  have hA (i : Fin L) (h : a i ≠ 0) : A ≠ 0 :=
    (lt_of_lt_of_le (pos_iff_ne_zero.2 h) (single_le_sum (fun _ _ ↦ zero_le) (mem_univ i))).ne'
  let r (i : Fin (L + 1)) : ℝ≥0 := ε * Fin.partialSum (fun i ↦ a i / A) i * P i / P (Fin.last L)
  have hrL : r (Fin.last L) ≤ ε := by
    simp only [r, Fin.partialSum_last, mul_div_assoc, div_self hP0, mul_one, ← sum_div]
    exact mul_le_of_le_one_right zero_le (div_self_le_one A)
  refine (externalCoveringNumber_anti hrL).trans
    ((externalCoveringNumber_range_layers_le_of_tolerances hσ hσ0 hs hb h0 hy hD hcard
      (ε := fun i ↦ a i / A * ε * s i * P i.castSucc / P (Fin.last L)) (fun i h ↦ ?_)
      (fun i ↦ ?_)).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by positivity)
        (Nat.le_floor ?_))))
  · by_contra hbi
    have hai : a i ≠ 0 := fun h ↦ hbi (ha0 i h)
    have := hA i hai
    have := hs0 i
    have := hP i.castSucc
    exact absurd h (by positivity)
  · simp only [r, P, Fin.partialSum_succ, Fin.partialProd_succ]
    ring
  · rw [Nat.cast_sum]
    calc ∑ i, (⌊(b i * (‖x‖ * P i.castSucc)) ^ 2 /
            ((a i / A * ε * s i * P i.castSucc / P (Fin.last L) : ℝ≥0) : ℝ) ^ 2⌋₊ : ℝ)
        ≤ ∑ i, (‖x‖ * P (Fin.last L)) ^ 2 / ε ^ 2 * A ^ 2 * a i := by
          refine sum_le_sum fun i _ ↦ (Nat.floor_le (by positivity)).trans ?_
          rcases eq_or_ne (a i) 0 with h | h
          · simp [h, ha0 i h]
          · push_cast
            exact (sq_div_sq_tolerance_eq (NNReal.coe_ne_zero.2 (hs0 i))
              (NNReal.coe_ne_zero.2 (hP _)) (NNReal.coe_ne_zero.2 (hA i h))
              (NNReal.coe_ne_zero.2 h) (ha3 i)).le
      _ = (‖x‖ * P (Fin.last L)) ^ 2 / ε ^ 2 * (A : ℝ) ^ 3 := by
          rw [← mul_sum, ← NNReal.coe_sum]
          ring
      _ = _ := by simp only [A, a, NNReal.coe_sum, NNReal.coe_rpow, NNReal.coe_div]

/-- **Rademacher complexity of networks with bounded spectral norms.** Let the layers of the
networks be the functions `h (i + 1) = σ i ∘ W i ∘ h i`, with the same first function `h 0 = φ`. Let
the activations satisfy `σ i 0 = 0` and be `ρ i`-Lipschitz. Let the matrices `W i` have operator
norm at most `s i`, and let the Euclidean norms of the rows of `W i - M i` have sum at most `b i`.
Let `ψ w` be a real `1`-Lipschitz function for each input `w`, such as a coordinate or a margin for
the label in `w`. Then the functions `w ↦ ψ w (h L w)` have empirical Rademacher complexity at most
`12 K (1 + log⁺ (√n / 3)) / n` on a sample `z`, for
`K = (∑ k, ‖φ (z k)‖ ^ 2) ^ (1 / 2) * ∏ ρ i * s i *
  ((∑ i, (b i / s i) ^ (2 / 3)) ^ 3 * log (2 D)) ^ (1 / 2)`. Here `D ≠ 0` is at least the number of
entries of each matrix `W i`. -/
theorem empiricalRademacherComplexity_layers_le {n : ℕ} {Z : Type*}
    {h : T → ∀ i, Z → EuclideanSpace ℝ (p i)} {φ : Z → EuclideanSpace ℝ (p 0)}
    {ψ : Z → EuclideanSpace ℝ (p (Fin.last L)) → ℝ} (hψ : ∀ w, LipschitzWith 1 (ψ w))
    (hσ : ∀ i, LipschitzWith (ρ i) (σ i)) (hσ0 : ∀ i, σ i 0 = 0) (hs : ∀ t i, ‖W t i‖ ≤ s i)
    (hb : ∀ t i, ∑ j, √(∑ l, (W t i j l - M i j l) ^ 2) ≤ b i) (h0 : ∀ t w, h t 0 w = φ w)
    (hh : ∀ t i w, h t i.succ w = σ i (toLp 2 (W t i *ᵥ h t i.castSucc w)))
    {D : ℕ} (hD : D ≠ 0) (hcard : ∀ i, Fintype.card (q i) * Fintype.card (p i.castSucc) ≤ D)
    (z : Fin n → Z) :
    empiricalRademacherComplexity (fun t w ↦ ψ w (h t (Fin.last L) w)) z ≤
      ((12 * (√(∑ k, ‖φ (z k)‖ ^ 2) * (∏ i, (ρ i * s i : ℝ)) *
        √((∑ i, (b i / s i : ℝ) ^ (2 / 3 : ℝ)) ^ 3 * Real.log (2 * D))) *
          (1 + Real.posLog (√n / 3)) / n : ℝ) : EReal) := by
  have hlog : 0 ≤ Real.log (2 * D) := by
    exact_mod_cast Real.log_natCast_nonneg (2 * D)
  refine empiricalRademacherComplexity_le_of_log_externalCoveringNumber_le (by positivity)
    fun β hβ ↦ ⟨(2 * D) ^ ⌊(√(∑ k, ‖φ (z k)‖ ^ 2) * ∏ i, (ρ i * s i : ℝ)) ^ 2 / β ^ 2 *
      (∑ i, (b i / s i : ℝ) ^ (2 / 3 : ℝ)) ^ 3⌋₊, ?_, ?_⟩
  · have hcover := externalCoveringNumber_range_layers_le (T := T) (ι := Fin n)
      (y := fun t i ↦ toLp 2 fun k ↦ h t i (z k)) (x := toLp 2 fun k ↦ φ (z k)) hσ hσ0 hs hb
      (fun t ↦ by simp only [h0]) (fun t i k ↦ hh t i (z k)) hD hcard hβ
    rw [PiLp.norm_eq_of_L2] at hcover
    have himage := (LipschitzWith.withLpPiMap (p := 2)
      fun k : Fin n ↦ hψ (z k)).externalCoveringNumber_image_le β
        (range fun t ↦ toLp 2 fun k ↦ h t (Fin.last L) (z k))
    rw [one_mul, ← range_comp] at himage
    exact himage.trans hcover
  · rw [Nat.cast_pow, Real.log_pow, mul_pow _ (√_), Real.sq_sqrt (by positivity)]
    push_cast
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hlog).trans_eq ?_
    ring

end Layers

/-- **Rademacher complexity of multilayer perceptrons with bounded spectral norms.** Let the
activation of the layer `i` be `ρ i`-Lipschitz and zero at `0`; for the output layer this is the
identity. Let the weight matrices `w t i` have operator norm at most `s i`, and let the Euclidean
norms of the rows of `w t i - M i` have sum at most `b i`, for fixed reference weights `M`. Then a
fixed output coordinate of the networks without bias terms has empirical Rademacher complexity at
most `12 K (1 + log⁺ (√n / 3)) / n` on a sample `z`, for
`K = (∑ k, ‖z k‖ ^ 2) ^ (1 / 2) * ∏ ρ i * s i *
  ((∑ i, (b i / s i) ^ (2 / 3)) ^ 3 * log (2 D)) ^ (1 / 2)`. Here `D ≠ 0` is at least the number of
entries of each weight matrix. -/
theorem empiricalRademacherComplexity_realizeWeights_le_of_l2_opNorm {L n : ℕ} {T : Type*}
    (A : Neuromanifold.MLPSpec ℝ L) {ρ s b : Fin L → ℝ≥0}
    (hρ : ∀ i, LipschitzWith (ρ i) (A.layerActivation i)) (h0 : ∀ i, A.layerActivation i 0 = 0)
    {w : T → A.Weights} (hs : ∀ t i, ‖w t i‖ ≤ s i) (M : A.Weights)
    (hb : ∀ t i, ∑ j, √(∑ l, (w t i j l - M i j l) ^ 2) ≤ b i) {D : ℕ} (hD : D ≠ 0)
    (hcard : ∀ i : Fin L, A.width i.succ * A.width i.castSucc ≤ D)
    (j : Fin (A.width (Fin.last L))) (z : Fin n → Fin (A.width 0) → ℝ) :
    empiricalRademacherComplexity (fun t x ↦ A.realizeWeights (w t) x j) z ≤
      ((12 * (√(∑ k, ∑ a, z k a ^ 2) * (∏ i, (ρ i * s i : ℝ)) *
        √((∑ i, (b i / s i : ℝ) ^ (2 / 3 : ℝ)) ^ 3 * Real.log (2 * D))) *
          (1 + Real.posLog (√n / 3)) / n : ℝ) : EReal) := by
  have h := empiricalRademacherComplexity_layers_le (p := fun i ↦ Fin (A.width i))
    (h := fun t i x ↦ toLp 2 (A.evalPrefix (A.zeroBias (w t)) x i)) (φ := toLp 2)
    (ψ := fun _ v ↦ v j) (W := w) (M := M)
    (σ := fun i v ↦ toLp 2 fun j ↦ A.layerActivation i (v j))
    (fun _ ↦ LipschitzWith.of_dist_le_mul fun u v ↦ by
      simpa [dist_eq_norm] using PiLp.norm_apply_le (u - v) j)
    (fun i ↦ LipschitzWith.withLpPiMap fun _ ↦ hρ i) (fun i ↦ by ext j; simp [h0]) hs hb
    (fun t x ↦ by simp) (fun t i x ↦ by
      ext j
      simp [Neuromanifold.MLPSpec.evalPrefix_succ, Neuromanifold.MLPSpec.zeroBias_apply]) hD
    (by simpa using hcard) z
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs,
    Neuromanifold.MLPSpec.realizeWeights_def, Function.comp_apply,
    Neuromanifold.MLPSpec.realize_def] using h

end NeuralNetwork
