/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.PiCoordinates
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedHolder
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaMarginal
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.OffDiag
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas

/-!
# Hölder's inequality for replica pairs under a random finite Gibbs measure

Let `E ω` be a random energy on a finite set `α`. The average of `|f| D(τ a, τ b)`, for an
observable `f` of some of the replicas and a nonnegative function `D` of two replicas, is at most
`𝔼⟨|f| ^ p⟩ ^ (1 / p) 𝔼⟨D(σ⁰, σ¹) ^ r⟩ ^ (1 / r)` for conjugate exponents `p, r`. With two factors
`D` the exponent `r` of `D` becomes `2 r`. The proof is Hölder's inequality for the iterated
average and marginalization of the replicas that do not occur.

The derivative of a replica average along an interpolation contains three families of replica
pairs: the pairs of old replicas, the pairs of an old and a new replica, and the pair of two new
replicas (`replicaPairCombination`). `exists_replicaPair_weights` writes their sum with the absolute
weights as one weighted sum of total weight `2 n²`, and `integral_integral_mul_replicaPair_sum_le`
bounds its average by a bound for one pair.

The version of `integral_integral_abs_mul_pair_le_Lp_mul_Lq` for an arbitrary configuration space,
with moment hypotheses, is `integral_integral_pair_holder_prob`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace MeasureTheory

universe u v

/-- **The three families of replica pairs as one weighted list.** For `n = |R|` old replicas, the
sums over the pairs of old replicas, `n` times the pairs of an old and the first new replica and
`n (n + 1) / 2` times the pair of the two new replicas are together
`∑ j, c j * D (τ (a j)) (τ (b j))` with `(a j, b j) = pr j`, `c j ≥ 0`, `a j ≠ b j` and
`∑ j, c j = 2 n²`. These are the absolute values of the weights of `replicaPairCombination`. -/
theorem exists_replicaPair_weights (R : Type u) [Fintype R] [LinearOrder R] :
    ∃ (ι : Type u) (_ : Fintype ι) (pr : ι → Option (Option R) × Option (Option R)) (c : ι → ℝ),
      (∀ j, (pr j).1 ≠ (pr j).2) ∧ (∀ j, 0 ≤ c j) ∧ ∑ j, c j = 2 * (Fintype.card R : ℝ) ^ 2 ∧
      ∀ {α : Type v} (D : α → α → ℝ) (τ : Option (Option R) → α),
        (∑ s : R × R with s.1 < s.2, D (τ (some (some s.1))) (τ (some (some s.2)))) +
          (Fintype.card R : ℝ) * ∑ s : R, D (τ (some (some s))) (τ (some none)) +
          (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) / 2 * D (τ (some none)) (τ none) =
        ∑ j, c j * D (τ (pr j).1) (τ (pr j).2) := by
  refine ⟨{s : R × R // s.1 < s.2} ⊕ (R ⊕ Unit), inferInstance,
    Sum.elim (fun s => (some (some s.val.1), some (some s.val.2)))
      (Sum.elim (fun s => (some (some s), some none)) fun _ => (some none, none)),
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => (Fintype.card R : ℝ))
      fun _ => (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) / 2), ?_, ?_, ?_, ?_⟩
  · rintro (s | s | s)
    · simpa using s.property.ne
    · simp
    · simp
  · rintro (s | s | s) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> positivity
  · have h := sum_filter_lt_add_swap (ι := R) fun _ _ => (1 : ℝ)
    rw [sum_filter_lt_eq_sum_subtype] at h
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one] at h
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, mul_one, Fintype.card_unit, Nat.cast_one, one_mul]
    linarith
  · intro α D τ
    rw [sum_filter_lt_eq_sum_subtype fun s : R × R =>
      D (τ (some (some s.1))) (τ (some (some s.2)))]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, Finset.univ_unique,
      Finset.sum_singleton, ← Finset.mul_sum, add_assoc]

/-- **The average of the three families of replica pairs.** If the averages of
`f (τ ∘ some ∘ some) * D (τ a) (τ b)` are at most `C` for all `a ≠ b`, then the average of `f` times
the sum of the three families with the weights `1`, `n` and `n (n + 1) / 2` is at most `2 n² C`,
where `n = |R|`. -/
theorem integral_integral_mul_replicaPair_sum_le {Ω : Type*} {α : Type v} {R : Type u}
    [MeasurableSpace Ω] [MeasurableSpace α] [Fintype R] [LinearOrder R] (P : Measure Ω)
    (ν : Ω → Measure α) (f : (R → α) → ℝ) (D : α → α → ℝ)
    (hin : ∀ (a b : Option (Option R)) (ω : Ω), Integrable (fun τ : Option (Option R) → α =>
      f (fun s => τ (some (some s))) * D (τ a) (τ b)) (Measure.pi fun _ => ν ω))
    (hout : ∀ a b : Option (Option R), Integrable (fun ω => ∫ τ : Option (Option R) → α,
      f (fun s => τ (some (some s))) * D (τ a) (τ b) ∂(Measure.pi fun _ => ν ω)) P) {C : ℝ}
    (hC : ∀ a b : Option (Option R), a ≠ b → ∫ ω, ∫ τ : Option (Option R) → α,
      f (fun s => τ (some (some s))) * D (τ a) (τ b) ∂(Measure.pi fun _ => ν ω) ∂P ≤ C) :
    ∫ ω, ∫ τ : Option (Option R) → α, f (fun s => τ (some (some s))) *
        ((∑ s : R × R with s.1 < s.2, D (τ (some (some s.1))) (τ (some (some s.2)))) +
          (Fintype.card R : ℝ) * ∑ s : R, D (τ (some (some s))) (τ (some none)) +
          (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) / 2 * D (τ (some none)) (τ none))
      ∂(Measure.pi fun _ => ν ω) ∂P ≤ 2 * (Fintype.card R : ℝ) ^ 2 * C := by
  obtain ⟨ι, _, pr, c, hpr, hc, hsum, hD⟩ := exists_replicaPair_weights.{u, v} R
  simp_rw [hD D, Finset.mul_sum, mul_left_comm (f _)]
  rw [← hsum]
  exact integral_integral_finset_sum_le P (fun ω => Measure.pi fun _ : Option (Option R) => ν ω)
    Finset.univ c (fun j τ => f (fun s => τ (some (some s))) * D (τ (pr j).1) (τ (pr j).2)) C
    (fun _ _ => hin _ _) (fun _ _ => hout _ _) (fun j _ => hc j) fun j _ => hC _ _ (hpr j)

variable {Ω α R R' : Type*} [MeasurableSpace Ω] [Finite α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [Fintype R] [Fintype R'] {P : Measure Ω} [IsFiniteMeasure P]
  {E : Ω → α → ℝ}

/-- **Hölder's inequality for the replica average of a random energy** and two nonnegative
observables of any finite set of replicas. -/
theorem integral_integral_pi_count_tilted_mul_le_Lp_mul_Lq
    (hE : ∀ a, AEMeasurable (fun ω => E ω a) P) {p r : ℝ} (hpr : p.HolderConjugate r)
    {A B : (R → α) → ℝ} (hA : ∀ τ, 0 ≤ A τ) (hB : ∀ τ, 0 ≤ B τ) :
    ∫ ω, ∫ τ : R → α, A τ * B τ ∂(Measure.pi fun _ => Measure.count.tilted (E ω)) ∂P ≤
      (∫ ω, ∫ τ : R → α, A τ ^ p
        ∂(Measure.pi fun _ => Measure.count.tilted (E ω)) ∂P) ^ (1 / p) *
      (∫ ω, ∫ τ : R → α, B τ ^ r
        ∂(Measure.pi fun _ => Measure.count.tilted (E ω)) ∂P) ^ (1 / r) :=
  integral_integral_mul_le_Lp_mul_Lq P (fun ω => Measure.pi fun _ : R => Measure.count.tilted (E ω))
    hpr hA hB (integrable_integral_pi_count_tilted_det (g := fun a ω => E ω a) hE
      _).aestronglyMeasurable
    (integrable_integral_pi_count_tilted_det (g := fun a ω => E ω a) hE _).aestronglyMeasurable

/-- **Hölder's inequality for one pair of replicas.** Here `f` is an observable of the replicas
`ρ s`, and the replicas `a ≠ b` may be among them. -/
theorem integral_integral_abs_mul_pair_le_Lp_mul_Lq
    (hE : ∀ a, AEMeasurable (fun ω => E ω a) P) {p r : ℝ} (hpr : p.HolderConjugate r)
    {ρ : R → R'} (hρ : Function.Injective ρ) (f : (R → α) → ℝ) {D : α → α → ℝ}
    (hD : ∀ x y, 0 ≤ D x y) {a b : R'} (hab : a ≠ b) :
    ∫ ω, ∫ τ : R' → α, |f (fun s => τ (ρ s))| * D (τ a) (τ b)
        ∂(Measure.pi fun _ => Measure.count.tilted (E ω)) ∂P ≤
      (∫ ω, ∫ σ : R → α, |f σ| ^ p
        ∂(Measure.pi fun _ => Measure.count.tilted (E ω)) ∂P) ^ (1 / p) *
      (∫ ω, ∫ σ : Fin 2 → α, D (σ 0) (σ 1) ^ r
        ∂(Measure.pi fun _ => Measure.count.tilted (E ω)) ∂P) ^ (1 / r) := by
  refine (integral_integral_pi_count_tilted_mul_le_Lp_mul_Lq hE hpr (fun _ => abs_nonneg _)
    fun τ => hD (τ a) (τ b)).trans_eq ?_
  have h1 (ω : Ω) := integral_pi_comp_injective (Measure.count.tilted (E ω)) hρ
    (fun σ => |f σ| ^ p) (measurable_of_finite _).aestronglyMeasurable
  have h2 (ω : Ω) := integral_pi_pair_eq_of_aestronglyMeasurable (Measure.count.tilted (E ω)) hab
    (zero_ne_one' (Fin 2)) (fun x y => D x y ^ r) (measurable_of_finite _).aestronglyMeasurable
  simp only [h1, h2]

/-- **Hölder's inequality for two pairs of replicas.** The exponent of `D` doubles, because `D`
occurs twice: `(x y) ^ r ≤ (x ^ (2 r) + y ^ (2 r)) / 2`. The two pairs may have replicas in
common. -/
theorem integral_integral_abs_mul_pair_mul_pair_le_Lp_mul_Lq
    (hE : ∀ a, AEMeasurable (fun ω => E ω a) P) {p r : ℝ} (hpr : p.HolderConjugate r)
    {ρ : R → R'} (hρ : Function.Injective ρ) (f : (R → α) → ℝ) {D : α → α → ℝ}
    (hD : ∀ x y, 0 ≤ D x y) {a b c d : R'} (hab : a ≠ b) (hcd : c ≠ d) :
    ∫ ω, ∫ τ : R' → α, |f (fun s => τ (ρ s))| * (D (τ a) (τ b) * D (τ c) (τ d))
        ∂(Measure.pi fun _ => Measure.count.tilted (E ω)) ∂P ≤
      (∫ ω, ∫ σ : R → α, |f σ| ^ p
        ∂(Measure.pi fun _ => Measure.count.tilted (E ω)) ∂P) ^ (1 / p) *
      (∫ ω, ∫ σ : Fin 2 → α, D (σ 0) (σ 1) ^ (2 * r)
        ∂(Measure.pi fun _ => Measure.count.tilted (E ω)) ∂P) ^ (1 / r) := by
  refine (integral_integral_pi_count_tilted_mul_le_Lp_mul_Lq hE hpr (fun _ => abs_nonneg _)
    fun τ => mul_nonneg (hD (τ a) (τ b)) (hD (τ c) (τ d))).trans ?_
  have h1 (ω : Ω) := integral_pi_comp_injective (Measure.count.tilted (E ω)) hρ
    (fun σ => |f σ| ^ p) (measurable_of_finite _).aestronglyMeasurable
  have h2 {x y : R'} (hxy : x ≠ y) (ω : Ω) :=
    integral_pi_pair_eq_of_aestronglyMeasurable (Measure.count.tilted (E ω)) hxy
      (zero_ne_one' (Fin 2)) (fun u v => D u v ^ (2 * r))
      (measurable_of_finite _).aestronglyMeasurable
  have hnn (τ : R' → α) : 0 ≤ (D (τ a) (τ b) * D (τ c) (τ d)) ^ r :=
    Real.rpow_nonneg (mul_nonneg (hD _ _) (hD _ _)) _
  simp only [h1]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (integral_nonneg fun ω =>
    integral_nonneg hnn) (integral_mono (integrable_integral_pi_count_tilted_det
      (g := fun a ω => E ω a) hE _) (integrable_integral_pi_count_tilted_det
      (g := fun a ω => E ω a) hE _) fun ω => ?_) hpr.symm.one_div_nonneg) (by positivity)
  calc _ ≤ ∫ τ : R' → α, (D (τ a) (τ b) ^ (2 * r) + D (τ c) (τ d) ^ (2 * r)) / 2
        ∂(Measure.pi fun _ => Measure.count.tilted (E ω)) :=
        integral_mono Integrable.of_finite Integrable.of_finite fun τ => by
          simpa using Real.mul_rpow_half_le (hD _ _) (hD _ _) (2 * r)
    _ = _ := by
        simp only [integral_div, integral_add Integrable.of_finite Integrable.of_finite,
          h2 hab, h2 hcd, add_self_div_two]

end MeasureTheory
