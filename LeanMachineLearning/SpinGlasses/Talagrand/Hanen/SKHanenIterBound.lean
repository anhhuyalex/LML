/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIterStructure
import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenPathCalculus
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.HigherOrderCavity.SKCavityHigherOrder
public import TauCeti.Analysis.SpecialFunctions.Pow.Real
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.Hanen.SKHanenIteratedDeriv
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDomination

/-!
# Lemma 1.11.3: size of the iterated cavity derivatives (Talagrand, Eq. (1.334))

On a uniformly replica symmetric set the `m`-th derivative of the cavity path average
`u ↦ ν_u(f)` is bounded, uniformly in `u ∈ [0, 1]`, by `K (N+1)^{-m/2} ν_1(f²)^{1/2}`, where `ν_1`
is the `(N+1)`-spin SK average with `n` replicas (`skCavityPathMean_one`).  The proof expands
all `m` derivatives into signed sums of products of `m` centered overlaps
(`skCavityIterKernel_structure`), applies Cauchy-Schwarz once for each term, compares
the path average with the SK average (Lemma 1.6.4,
`sk_cavity_path_square_le_exp_mul`) and uses the moment bound `sk_cavity_prod_sq_le`.

## Main declarations

* `SpinGlasses.skCavityPathMean_one`: `ν_1` is the `(N+1)`-spin SK average.
* `SpinGlasses.skCavityPathMean_abs_mul_prod_truncDev_le`: the bound for one term.
* `SpinGlasses.abs_skCavityPathMean_iterKernel_le`: the bound for `ν_u(skCavityIterKernel …)`.
* `SpinGlasses.abs_iteratedDerivWithin_skCavityPathMean_le`: Lemma 1.11.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- At `u = 1` the cavity path is the coupled `(N+1)`-spin SK system. -/
theorem skCavityPathMean_one (N n : ℕ) (β q h : ℝ) (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    skCavityPathMean N n β q h 1 f =
      ∫ g : FinPairs (N + 1) → ℝ, ∫ σ : Fin n → Fin (N + 1) → ℤˣ, f σ
        ∂(Measure.pi fun _ : Fin n => Measure.count.tilted fun a : Fin (N + 1) → ℤˣ =>
          (Real.sqrt (N + 1))⁻¹ * β *
            (∑ p : FinPairs (N + 1), g p * (a p.val.1 : ℝ) * (a p.val.2 : ℝ)) +
            h * ∑ i : Fin (N + 1), (a i : ℝ))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  rw [skCavityPathMean_eq, Real.sqrt_one, Real.arccos_one]
  exact integral_sk_cavity_path_zero N n β q h f

/-- The cavity-path average of a nonnegative observable is nonnegative. -/
theorem skCavityPathMean_nonneg (N n : ℕ) (β q h u : ℝ)
    {f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ} (hf : ∀ σ, 0 ≤ f σ) :
    0 ≤ skCavityPathMean N n β q h u f :=
  (map_zero (skCavityPathMeanLM N n β q h u)).symm.trans_le
    (skCavityPathMean_mono N n β q h u hf)

/-- The square root of the second moment of an observable bounded by `M` is at most `M`. -/
theorem sqrt_skCavityPathMean_sq_le (N n : ℕ) (β q h u : ℝ)
    {f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ} {M : ℝ} (hf : ∀ σ, |f σ| ≤ M) :
    √(skCavityPathMean N n β q h u (fun σ => f σ ^ 2)) ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf fun _ _ => 1)
  refine (Real.sqrt_le_sqrt ((skCavityPathMean_mono N n β q h u (g := fun _ => M ^ 2) fun σ =>
    sq_le_sq.2 ((hf σ).trans (le_abs_self M))).trans_eq ?_)).trans_eq (Real.sqrt_sq hM)
  simp [skCavityPathMean]

/-- Lemma 1.6.4 for the cavity-path average of `R` replicas: it is at most a constant times the
`(N+1)`-spin SK average `ν_1`, for a nonnegative observable. -/
theorem skCavityPathMean_le_exp_mul (N R : ℕ) (β q h : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (G : (Fin R → Fin (N + 1) → ℤˣ) → ℝ) (hG : ∀ σ, 0 ≤ G σ) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    skCavityPathMean N R β q h u G ≤
      Real.exp (4 * (R : ℝ) ^ 2 * β ^ 2) * skCavityPathMean N R β q h 1 G := by
  rw [skCavityPathMean_one]
  exact sk_cavity_path_square_le_exp_mul N R β q h hq G hG u hu

/-- Cauchy-Schwarz for the cavity-path average, with square roots. -/
theorem skCavityPathMean_mul_le_sqrt_mul_sqrt (N n : ℕ) (β q h u : ℝ)
    (f g : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) :
    skCavityPathMean N n β q h u (fun σ => f σ * g σ) ≤
      √(skCavityPathMean N n β q h u (fun σ => f σ ^ 2)) *
        √(skCavityPathMean N n β q h u (fun σ => g σ ^ 2)) := by
  rw [← Real.sqrt_mul (skCavityPathMean_nonneg N n β q h u fun σ => sq_nonneg (f σ))]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (skCavityPathMean_mul_sq_le N n β q h u f g))

/-- **One term of the expansion of Lemma 1.11.3.** The average along the cavity path of `|f|` times
a product of `m` overlap deviations is at most `K (N+1)^{-m/2} ν_1(f²)^{1/2}`: Cauchy-Schwarz,
the comparison of `ν_u` with `ν_1` (Lemma 1.6.4) and the moment bound for the deviations. -/
theorem skCavityPathMean_abs_mul_prod_truncDev_le {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (m R : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ) (f : (Fin R → Fin (N + 1) → ℤˣ) → ℝ) (a b : Fin m → Fin R), (∀ r, a r ≠ b r) →
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
      skCavityPathMean N R β q h u
          (fun τ => |f τ| * ∏ r, skCavityTruncDev N q (τ (a r)) (τ (b r))) ≤
        K / ((N : ℝ) + 1) ^ ((m : ℝ) / 2) * √(skCavityPathMean N R β q h 1 (fun τ => f τ ^ 2)) := by
  obtain ⟨K, hK, hKb⟩ := sk_cavity_prod_sq_le hΘ m 1
  obtain ⟨A, -, hA⟩ := hΘ.exists_bound
  refine ⟨Real.exp (4 * (R : ℝ) ^ 2 * A) * √K, by positivity, ?_⟩
  intro β h q hx N f a b hab u hu
  have hN : 0 ≤ (N : ℝ) + 1 := by positivity
  -- the comparison of `ν_u` with `ν_1` for a square
  have hcomp (G : (Fin R → Fin (N + 1) → ℤˣ) → ℝ) :
      √(skCavityPathMean N R β q h u (fun τ => G τ ^ 2)) ≤
        √(Real.exp (4 * (R : ℝ) ^ 2 * A)) * √(skCavityPathMean N R β q h 1 (fun τ => G τ ^ 2)) := by
    rw [← Real.sqrt_mul (Real.exp_pos _).le]
    refine Real.sqrt_le_sqrt ((skCavityPathMean_le_exp_mul N R β q h
      (fixedPoint_mem_Icc (hΘ.fixedPoint hx)) _ (fun _ => sq_nonneg _) u hu).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
          (skCavityPathMean_nonneg N R β q h 1 fun _ => sq_nonneg _)))
    exact mul_le_mul_of_nonneg_left (hA hx).1 (by positivity)
  have hdev : √(skCavityPathMean N R β q h 1
      (fun τ => (∏ r, skCavityTruncDev N q (τ (a r)) (τ (b r))) ^ 2)) ≤
      √K / ((N : ℝ) + 1) ^ ((m : ℝ) / 2) := by
    rw [← Real.sqrt_pow_eq_rpow hN, ← Real.sqrt_div hK.le, skCavityPathMean_one]
    refine Real.sqrt_le_sqrt ?_
    simpa only [skCavityTruncDev, ← Finset.abs_prod, sq_abs, one_mul] using
      hKb β h q hx N R a b hab (fun _ => 1) fun _ => abs_one.le
  refine (skCavityPathMean_mul_le_sqrt_mul_sqrt N R β q h u _ _).trans
    ((mul_le_mul (hcomp _) ((hcomp _).trans (mul_le_mul_of_nonneg_left hdev (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
  simp only [sq_abs]
  linear_combination (√K / ((N : ℝ) + 1) ^ ((m : ℝ) / 2) *
    √(skCavityPathMean N R β q h 1 (fun τ => f τ ^ 2))) *
      Real.mul_self_sqrt (Real.exp_pos (4 * (R : ℝ) ^ 2 * A)).le

/-- **Lemma 1.11.3 (Eq. (1.334)), kernel form.**  For `(β, h, q)` in a uniformly
replica symmetric set `Θ`, the cavity-path average of the `m`-fold iterated kernel is at most
`K (N+1)^{-m/2} ν_1(f²)^{1/2}`, uniformly in `u ∈ [0, 1]`, with `K` depending on `Θ, m, n` only.
Here `ν_1` is the `(N+1)`-spin SK average (`skCavityPathMean_one`). -/
theorem abs_skCavityPathMean_iterKernel_le {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (m n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ) (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) (u : ℝ),
      u ∈ Set.Icc (0 : ℝ) 1 →
      |skCavityPathMean N (skCavityIterReplicaCount m n) β q h u
          (skCavityIterKernel N β q m n f)| ≤
        K / ((N : ℝ) + 1) ^ ((m : ℝ) / 2) *
          √(skCavityPathMean N n β q h 1 (fun σ => f σ ^ 2)) := by
  obtain ⟨T, hT, w, ι, a, b, hι, hab, hw0, hwsum, hbound⟩ := abs_skCavityIterKernel_le m n
  obtain ⟨K, hK, hKb⟩ := skCavityPathMean_abs_mul_prod_truncDev_le hΘ m
    (skCavityIterReplicaCount m n)
  have hW := skCavityIterWeightBound_nonneg m n
  obtain ⟨A, hA1, hA⟩ := hΘ.exists_bound
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  refine ⟨A ^ m * skCavityIterWeightBound m n * K + 1, by positivity, ?_⟩
  intro β h q hx N f u hu
  set X := K / ((N : ℝ) + 1) ^ ((m : ℝ) / 2) * √(skCavityPathMean N n β q h 1 (fun σ => f σ ^ 2))
    with hX
  have hterm (t : T) : skCavityPathMean N (skCavityIterReplicaCount m n) β q h u
      (fun τ => |f (fun r => τ (ι r))| *
      ∏ r, skCavityTruncDev N q (τ (a t r)) (τ (b t r))) ≤ X := by
    have := hKb β h q hx N (fun τ => f (fun r => τ (ι r))) (a t) (b t) (hab t) u hu
    rwa [skCavityPathMean_comp_injective N β q h 1 hι fun σ => f σ ^ 2] at this
  -- domination of the kernel by the positive combination of the terms
  have hdom (τ : Fin (skCavityIterReplicaCount m n) → Fin (N + 1) → ℤˣ) :
      |skCavityIterKernel N β q m n f τ| ≤
      ∑ t, ((β ^ 2) ^ m * w t) *
        (|f (fun r => τ (ι r))| * ∏ r, skCavityTruncDev N q (τ (a t r)) (τ (b t r))) := by
    refine (hbound N β q f τ).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have h1 := abs_skCavityPathMean_le N _ β q h u hdom
  rw [skCavityPathMean_finset_sum] at h1
  calc _ ≤ ∑ t, ((β ^ 2) ^ m * w t) * X := h1.trans (Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (hterm t) (mul_nonneg (by positivity) (hw0 t)))
    _ = (β ^ 2) ^ m * skCavityIterWeightBound m n * X := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hwsum]
    _ ≤ A ^ m * skCavityIterWeightBound m n * X := by
        gcongr
        exact (hA hx).1
    _ = (A ^ m * skCavityIterWeightBound m n * K) / ((N : ℝ) + 1) ^ ((m : ℝ) / 2) *
          √(skCavityPathMean N n β q h 1 (fun σ => f σ ^ 2)) := by rw [hX]; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

/-- **Talagrand's Lemma 1.11.3 (Eq. (1.334)).** For `(β, h, q)` in a uniformly replica symmetric
set `Θ`, every `m`-th derivative of the cavity path average `u ↦ ν_u(f)` of an `n`-replica
observable is bounded on `[0, 1]` by `K (N+1)^{-m/2} ν_1(f²)^{1/2}`, where `ν_1` is the
`(N+1)`-spin SK average (`skCavityPathMean_one`) and `K` depends on `Θ, m, n` only. -/
theorem abs_iteratedDerivWithin_skCavityPathMean_le {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ) (m n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ →
      ∀ (N : ℕ) (f : (Fin n → Fin (N + 1) → ℤˣ) → ℝ) (u : ℝ),
      u ∈ Set.Icc (0 : ℝ) 1 →
      |iteratedDerivWithin m (fun t => skCavityPathMean N n β q h t f) (Set.Icc 0 1) u| ≤
        K / ((N : ℝ) + 1) ^ ((m : ℝ) / 2) *
          √(skCavityPathMean N n β q h 1 (fun σ => f σ ^ 2)) := by
  obtain ⟨K, hK, hK'⟩ := abs_skCavityPathMean_iterKernel_le hΘ m n
  refine ⟨K, hK, fun β h q hx N f u hu => ?_⟩
  rw [iteratedDerivWithin_skCavityPathMean N m β q h (fixedPoint_mem_Icc (hΘ.fixedPoint hx))
    n f u hu]
  exact hK' β h q hx N f u hu

end SpinGlasses
