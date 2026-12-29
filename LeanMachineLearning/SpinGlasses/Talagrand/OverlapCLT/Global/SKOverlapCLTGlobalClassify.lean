/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Global.SKOverlapCLTGlobalMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Perturbation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.ReplicaOverlaps
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.GibbsMoments.SKOverlapCLTLiveMoments

/-!
# The overlap against a product of blocks (Theorem 1.10.1, the computation after Eq. (1.328))

For pairwise disjoint blocks `{ca u, da u}` of replicas, the averages
`𝔼 ⟨(R_{xy} - q) ∏_u (R_{ca u, da u} - q)⟩` are classified by how `x` and `y` meet the blocks. The
exact integration of the replicas that are touched by no other factor
(`ForMathlib/MeasureTheory/Integral/Replica/ReplicaOverlaps.lean`) and the moments of
`SKOverlapCLTGlobalMoments.lean` give,
with `ν_j = 𝔼 T^j`, `m` the number of blocks, and `t` the number of members of `{x, y}` that lie in
a block and `e = 1` if `{x, y}` is itself a block,
`ν_{m+1} + (t B² + e A²) ν_{m-1} / (N+1) + O(m+2)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real

namespace SpinGlasses

/-- **The exact expansion of `𝔼 (R_{xy} - q) ∏_u (R_{ca u, da u} - q)`.** Let `t` be the indicator
of the replicas of the blocks `{ca u, da u}` and `s` the indicator of the blocks, as a function of
two replicas. With `m` blocks, the average is `𝔼 T^{m+1}` plus the moments of `T_x²`, `T_y²` and
`T_{xy}²` with `T^{m-1}`, and of `T_{xy} T_x T_y` with `T^{m-2}`. -/
theorem sk_overlap_blocks_exact {R V : Type*} [Fintype R] [Fintype V] (ca da : V → R)
    (hinj : Function.Injective (Sum.elim ca da)) {x y : R} (hxy : x ≠ y)
    (t : R → ℝ) (ht1 : ∀ u, t (ca u) = 1 ∧ t (da u) = 1)
    (ht0 : ∀ z, (∀ u, z ≠ ca u ∧ z ≠ da u) → t z = 0)
    (s : R → R → ℝ) (hs1 : ∀ u, s (ca u) (da u) = 1 ∧ s (da u) (ca u) = 1)
    (hs0 : ∀ z z', (∀ u, ¬(z = ca u ∧ z' = da u) ∧ ¬(z = da u ∧ z' = ca u)) → s z z' = 0)
    (N : ℕ) (β h q : ℝ)
    {E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ} (hE : E = skEnergy% N β h)
    {bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ}
    (hb : ∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g)))
    {T : (FinPairs (N + 1) → ℝ) → ℝ}
    (hT : ∀ g, T g = (N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i - q)
    {A : R → (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ}
    (hA : ∀ r g ρ, A r g ρ = (N + 1 : ℝ)⁻¹ * ∑ i, ((ρ r i : ℝ) - bmean g i) * bmean g i)
    {P : (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ}
    (hP : ∀ g ρ, P g ρ =
      (N + 1 : ℝ)⁻¹ * ∑ i, ((ρ x i : ℝ) - bmean g i) * ((ρ y i : ℝ) - bmean g i))
    {ν : ((FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ) → ℝ}
    (hν : ∀ f, ν f = ∫ g, ∫ ρ, f g ρ ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) :
    ν (fun _ ρ => ((N + 1 : ℝ)⁻¹ * ∑ i, (ρ x i : ℝ) * (ρ y i : ℝ) - q) *
        ∏ u, ((N + 1 : ℝ)⁻¹ * ∑ i, (ρ (ca u) i : ℝ) * (ρ (da u) i : ℝ) - q)) =
      ν (fun g _ => T g ^ (Fintype.card V + 1)) +
        t x * ν (fun g ρ => T g ^ (Fintype.card V - 1) * A x g ρ ^ 2) +
        t y * ν (fun g ρ => T g ^ (Fintype.card V - 1) * A y g ρ ^ 2) +
        s x y * ν (fun g ρ => T g ^ (Fintype.card V - 1) * P g ρ ^ 2) +
        (t x * t y - s x y) *
          ν (fun g ρ => T g ^ (Fintype.card V - 2) * (P g ρ * A x g ρ * A y g ρ)) := by
  let Φ : Fin 5 → (FinPairs (N + 1) → ℝ) → (R → Fin (N + 1) → ℤˣ) → ℝ := fun i g ρ =>
    ![T g ^ (Fintype.card V + 1), T g ^ (Fintype.card V - 1) * A x g ρ ^ 2,
      T g ^ (Fintype.card V - 1) * A y g ρ ^ 2, T g ^ (Fintype.card V - 1) * P g ρ ^ 2,
      T g ^ (Fintype.card V - 2) * (P g ρ * A x g ρ * A y g ρ)] i
  let w : Fin 5 → ℝ := ![1, t x, t y, s x y, t x * t y - s x y]
  have hsum := integral_sk_replica_sum_mul_comp_mean (R := R) N β h hE hb univ w Φ fun i ρ => by
    fin_cases i <;> simp only [Φ, hT, hA, hP]
    exacts [⟨fun z => ((N + 1 : ℝ)⁻¹ * ∑ i, z i * z i - q) ^ _, by fun_prop, fun _ => rfl⟩,
      ⟨fun z => ((N + 1 : ℝ)⁻¹ * ∑ i, z i * z i - q) ^ _ *
        ((N + 1 : ℝ)⁻¹ * ∑ i, ((ρ x i : ℝ) - z i) * z i) ^ 2, by fun_prop, fun _ => rfl⟩,
      ⟨fun z => ((N + 1 : ℝ)⁻¹ * ∑ i, z i * z i - q) ^ _ *
        ((N + 1 : ℝ)⁻¹ * ∑ i, ((ρ y i : ℝ) - z i) * z i) ^ 2, by fun_prop, fun _ => rfl⟩,
      ⟨fun z => ((N + 1 : ℝ)⁻¹ * ∑ i, z i * z i - q) ^ _ *
        ((N + 1 : ℝ)⁻¹ * ∑ i, ((ρ x i : ℝ) - z i) * ((ρ y i : ℝ) - z i)) ^ 2, by fun_prop,
        fun _ => rfl⟩,
      ⟨fun z => ((N + 1 : ℝ)⁻¹ * ∑ i, z i * z i - q) ^ _ *
        (((N + 1 : ℝ)⁻¹ * ∑ i, ((ρ x i : ℝ) - z i) * ((ρ y i : ℝ) - z i)) *
          ((N + 1 : ℝ)⁻¹ * ∑ i, ((ρ x i : ℝ) - z i) * z i) *
          ((N + 1 : ℝ)⁻¹ * ∑ i, ((ρ y i : ℝ) - z i) * z i)), by fun_prop, fun _ => rfl⟩]
  simp only [← hν, Fin.sum_univ_five, w, Φ, Matrix.cons_val, one_mul] at hsum
  rw [← hsum, hν, hν]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  refine (integral_pi_overlap_blocks (Measure.count.tilted (E g))
    (fun σ i => (σ i : ℝ)) (bmean g) (fun i => (hb g i).symm) (N + 1 : ℝ)⁻¹ q
    _ (fun _ _ _ => rfl) (T g) (hT g) (fun r => A r g) (fun r => hA r g) _
    (fun _ _ _ => rfl) ca da hinj hxy t ht1 ht0 s hs1 hs0).trans ?_
  subst hE
  symm
  beta_reduce
  iterate 4 rw [integral_add .of_finite .of_finite]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, hP]

/-- **The classification of `𝔼 (R_{xy} - q) ∏_u (R_{ca u, da u} - q)`.** Let `t` be the indicator of
the replicas of the blocks `{ca u, da u}` and `s` the indicator of the blocks, as a function of two
replicas. The average is `ν_{m+1} + ((t x + t y) B² + s x y A²) ν_{m-1} / (N+1) + O(m+2)`, where `m`
is the number of blocks. -/
theorem sk_overlap_blocks_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R V : Type*} [Fintype R] [Fintype V] (ca da : V → R)
    (hinj : Function.Injective (Sum.elim ca da)) {x y : R} (hxy : x ≠ y) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ (N : ℕ) (t : R → ℝ) (s : R → R → ℝ),
      (∀ u, t (ca u) = 1 ∧ t (da u) = 1) → (∀ z, (∀ u, z ≠ ca u ∧ z ≠ da u) → t z = 0) →
      (∀ u, s (ca u) (da u) = 1 ∧ s (da u) (ca u) = 1) →
      (∀ z z', (∀ u, ¬(z = ca u ∧ z' = da u) ∧ ¬(z = da u ∧ z' = ca u)) → s z z' = 0) →
      ∀ (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ), E = skEnergy% N β h →
      ∀ (bmean : (FinPairs (N + 1) → ℝ) → Fin (N + 1) → ℝ),
      (∀ g i, bmean g i = ∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))) →
      ∀ (ν : ℕ → ℝ), (∀ j, ν j = ∫ g, (((N + 1 : ℝ)⁻¹ * ∑ i, bmean g i * bmean g i) - q) ^ j
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      ∀ qhat : ℝ, qhat = ∫ t : ℝ, Real.tanh (β * t * Real.sqrt q + h) ^ 4 ∂gaussianReal 0 1 →
      |(∫ g, ∫ ρ : R → Fin (N + 1) → ℤˣ, ((N + 1 : ℝ)⁻¹ * ∑ i, (ρ x i : ℝ) * (ρ y i : ℝ) - q) *
          ∏ u, ((N + 1 : ℝ)⁻¹ * ∑ i, (ρ (ca u) i : ℝ) * (ρ (da u) i : ℝ) - q)
          ∂(Measure.pi fun _ : R => Measure.count.tilted (E g))
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
        (ν (Fintype.card V + 1) + ((t x + t y) * (skSingleLimitVariance β q qhat / (N + 1 : ℝ)) +
          s x y * (skPairLimitVariance β q qhat / (N + 1 : ℝ))) * ν (Fintype.card V - 1))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card V + 2 : ℕ) : ℝ) / 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := sk_T_single_square_moment_uniform hΘ x (Fintype.card V - 1)
  obtain ⟨C₂, hC₂0, hC₂⟩ := sk_T_single_square_moment_uniform hΘ y (Fintype.card V - 1)
  obtain ⟨C₃, hC₃0, hC₃⟩ := sk_T_pair_square_moment_uniform hΘ hxy (Fintype.card V - 1)
  obtain ⟨C₄, hC₄0, hC₄⟩ := sk_T_pair_two_singles_moment_uniform hΘ hxy (Fintype.card V - 2)
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, fun β h q hx N t s ht1 ht0 hs1 hs0 E hE bmean hb ν hν
    qhat hqhat => ?_⟩
  have hexact := sk_overlap_blocks_exact ca da hinj hxy t ht1 ht0 s hs1 hs0 N β h q hE hb
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  obtain rfl := funext hν
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at hexact
  have hD {C : ℝ} {l : ℕ} (hC : 0 < C) (hl : Fintype.card V + 2 ≤ l) :
      C / ((N : ℝ) + 1) ^ ((l : ℝ) / 2) ≤
        C / ((N : ℝ) + 1) ^ (((Fintype.card V + 2 : ℕ) : ℝ) / 2) :=
    div_le_div_of_nonneg_left hC.le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by simp) (by gcongr))
  have ht z : 0 ≤ t z ∧ t z ≤ 1 := by
    by_cases hz : ∀ u, z ≠ ca u ∧ z ≠ da u
    · simp [ht0 z hz]
    · simp only [not_forall, not_and_or, not_not] at hz
      obtain ⟨u, rfl | rfl⟩ := hz <;> simp [ht1]
  have hs : 0 ≤ s x y ∧ s x y ≤ 1 := by
    by_cases hz : ∀ u, ¬(x = ca u ∧ y = da u) ∧ ¬(x = da u ∧ y = ca u)
    · simp [hs0 x y hz]
    · obtain ⟨u, hu⟩ := not_forall.1 hz
      rw [not_and_or, not_not, not_not] at hu
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hu <;> simp [hs1]
  have key := abs_sum_mul_le_div univ ![t x, t y, s x y, t x * t y - s x y] ![_, _, _, _]
    ![C₁, C₂, C₃, C₄] fun i _ => by
      fin_cases i
      exacts [(hC₁ β h q _ hx hqhat.symm N E hE bmean hb).trans (hD hC₁0 (by omega)),
        (hC₂ β h q _ hx hqhat.symm N E hE bmean hb).trans (hD hC₂0 (by omega)),
        (hC₃ β h q _ hx hqhat.symm N E hE bmean hb).trans (hD hC₃0 (by omega)),
        (hC₄ β h q hx N E hE bmean hb).trans (hD hC₄0 (by omega))]
  simp only [Fin.sum_univ_four, Matrix.cons_val, abs_of_nonneg (ht _).1, abs_of_nonneg hs.1] at key
  rw [hexact]
  refine (le_of_eq (congrArg abs ?_)).trans (key.trans (div_le_div_of_nonneg_right ?_ ?_))
  · ring
  · have hw : |t x * t y - s x y| ≤ 1 := abs_sub_le_of_nonneg_of_le
      (mul_nonneg (ht x).1 (ht y).1)
      ((mul_le_of_le_one_left (ht y).1 (ht x).2).trans (ht y).2) hs.1 hs.2
    exact add_le_add (add_le_add (add_le_add (mul_le_of_le_one_left hC₁0.le (ht x).2)
      (mul_le_of_le_one_left hC₂0.le (ht y).2)) (mul_le_of_le_one_left hC₃0.le hs.2))
      (mul_le_of_le_one_left hC₄0.le hw)
  · positivity

end SpinGlasses
