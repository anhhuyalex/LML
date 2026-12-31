/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Tilted

/-! # First and second moments of symmetric field sums under tilted laws

If the terms of a sum are exchanged by measure-preserving relabellings that keep the energy, the
Gibbs averages of the sum are those of one term times the number of terms
(`integral_integral_tilted_sum_eq_card_mul_of_perm`); the second-moment identity
`integral_integral_tilted_sq_sum_eq_of_perm` follows. The `pi` versions treat coordinatewise
fields of i.i.d. samples. -/

@[expose] public section

open Finset

namespace MeasureTheory

/-- **Exchangeable terms of a sum.** If relabelling the terms by a permutation of `K` is induced
by measure-preserving maps of the disorder and of the configuration that preserve the energy, then
the averaged sum of bounded terms is the number of terms times the average of one of them. The
disorder has a finite measure; a tilted measure is zero or a probability measure. -/
theorem integral_integral_tilted_sum_eq_card_mul_of_perm {Ω X ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure X}
    {E : Ω → X → ℝ} (hE : Measurable (Function.uncurry E))
    {K : Finset ι} {k₀ : ι} (hk₀ : k₀ ∈ K) {F : ι → Ω → X → ℝ}
    (hFm : ∀ k ∈ K, Measurable (Function.uncurry (F k))) {C : ℝ}
    (hFb : ∀ k ∈ K, ∀ ω x, |F k ω x| ≤ C)
    (hperm : ∀ π : Equiv.Perm ι, (∀ j ∈ K, π j ∈ K) →
      ∃ e : Ω ≃ᵐ Ω, ∃ e' : X ≃ᵐ X,
        MeasurePreserving e P P ∧ MeasurePreserving e' μ μ ∧
        (∀ ω x, E (e ω) (e' x) = E ω x) ∧
        (∀ j ∈ K, ∀ ω x, F j (e ω) (e' x) = F (π j) ω x)) :
    (∫ ω, ∫ x, ∑ j ∈ K, F j ω x ∂(μ.tilted (E ω)) ∂P) =
      K.card * ∫ ω, ∫ x, F k₀ ω x ∂(μ.tilted (E ω)) ∂P := by
  classical
  have hin (k : ι) (hk : k ∈ K) (ω : Ω) : Integrable (F k ω) (μ.tilted (E ω)) :=
    integrable_of_measurable_bound
      ((hFm k hk).comp (measurable_const.prodMk measurable_id)) (hFb k hk ω)
  have hout (k : ι) (hk : k ∈ K) :
      Integrable (fun ω => ∫ x, F k ω x ∂(μ.tilted (E ω))) P :=
    integrable_integral_tilted_of_abs_le hE (hFm k hk) (hFb k hk)
  have hsym (k : ι) (hk : k ∈ K) :
      (∫ ω, ∫ x, F k ω x ∂(μ.tilted (E ω)) ∂P) =
      ∫ ω, ∫ x, F k₀ ω x ∂(μ.tilted (E ω)) ∂P := by
    let π := Equiv.swap k₀ k
    have hπ (j : ι) (hj : j ∈ K) : π j ∈ K := by
      simp only [π, Equiv.swap_apply_def]
      split_ifs <;> assumption
    obtain ⟨e, e', he, he', hEp, hFp⟩ := hperm π hπ
    refine (integral_integral_tilted_comp_equiv e e' he he' hEp fun ω x => ?_).symm
    rw [hFp k₀ hk₀, Equiv.swap_apply_left]
  rw [integral_integral_finset_sum_dep P (fun ω => μ.tilted (E ω)) K F hin hout,
    Finset.sum_congr rfl hsym, Finset.sum_const, nsmul_eq_mul]

/-- The second moment of a centered sum equals its product with one representative term,
scaled by the number of terms, when relabelling preserves the laws and the energy. The
disorder has a finite measure and the field is bounded; no normalization is needed because a
tilted measure is zero or a probability measure. The products of the terms with the centered sum
are exchangeable (`integral_integral_tilted_sum_eq_card_mul_of_perm`). -/
theorem integral_integral_tilted_sq_sum_eq_of_perm {Ω X ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure X}
    {E : Ω → X → ℝ} (hE : Measurable (Function.uncurry E))
    {K : Finset ι} {k₀ : ι} (hk₀ : k₀ ∈ K) {F : ι → Ω → X → ℝ}
    (hFm : ∀ k ∈ K, Measurable (Function.uncurry (F k))) {C : ℝ}
    (hFb : ∀ k ∈ K, ∀ ω x, |F k ω x| ≤ C) (c g : ℝ)
    (hperm : ∀ π : Equiv.Perm ι, (∀ j ∈ K, π j ∈ K) →
      ∃ e : Ω ≃ᵐ Ω, ∃ e' : X ≃ᵐ X,
        MeasurePreserving e P P ∧ MeasurePreserving e' μ μ ∧
        (∀ ω x, E (e ω) (e' x) = E ω x) ∧
        (∀ j ∈ K, ∀ ω x, F j (e ω) (e' x) = F (π j) ω x)) :
    (∫ ω, ∫ x, (c * ∑ j ∈ K, F j ω x - g) ^ 2 ∂(μ.tilted (E ω)) ∂P) =
      ∫ ω, ∫ x, (c * K.card * F k₀ ω x - g) * (c * ∑ j ∈ K, F j ω x - g)
        ∂(μ.tilted (E ω)) ∂P := by
  let H (ω : Ω) (x : X) := c * ∑ j ∈ K, F j ω x - g
  let Ψ (k : ι) (ω : Ω) (x : X) := (c * K.card * F k ω x - g) * H ω x
  have hΨm (k : ι) (hk : k ∈ K) : Measurable (Function.uncurry (Ψ k)) :=
    (((hFm k hk).const_mul _).sub_const _).mul
      (((Finset.measurable_sum K hFm).const_mul c).sub_const g)
  let B := |c| * K.card * C + |g|
  have hΨb (k : ι) (hk : k ∈ K) (ω : Ω) (x : X) : |Ψ k ω x| ≤ B ^ 2 := by
    have hfirst : |c * K.card * F k ω x| ≤ |c| * K.card * C := by
      rw [abs_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hFb k hk ω x) (by positivity)
    have hsum : |c * ∑ j ∈ K, F j ω x| ≤ |c| * K.card * C := by
      rw [abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg c)
      simpa only [nsmul_eq_mul] using (Finset.sum_le_card_nsmul _ _ C fun j hj => hFb j hj ω x)
    have h₁ : |c * K.card * F k ω x - g| ≤ B :=
      (abs_sub _ _).trans (add_le_add hfirst le_rfl)
    have h₂ : |H ω x| ≤ B := (abs_sub _ _).trans (add_le_add hsum le_rfl)
    dsimp only [Ψ]
    rw [abs_mul, sq]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  have hΨperm (π : Equiv.Perm ι) (hπ : ∀ j ∈ K, π j ∈ K) :
      ∃ e : Ω ≃ᵐ Ω, ∃ e' : X ≃ᵐ X,
        MeasurePreserving e P P ∧ MeasurePreserving e' μ μ ∧
        (∀ ω x, E (e ω) (e' x) = E ω x) ∧
        (∀ j ∈ K, ∀ ω x, Ψ j (e ω) (e' x) = Ψ (π j) ω x) := by
    obtain ⟨e, e', he, he', hEp, hFp⟩ := hperm π hπ
    refine ⟨e, e', he, he', hEp, fun j hj ω x => ?_⟩
    have hmap : K.map π.toEmbedding = K :=
      Finset.eq_of_subset_of_card_le (fun y hy => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hy
        exact hπ a ha) (by rw [Finset.card_map])
    have hH : H (e ω) (e' x) = H ω x := by
      simp only [H]
      rw [Finset.sum_congr rfl (fun j hj => hFp j hj ω x)]
      conv_rhs => rw [← hmap, Finset.sum_map]
      rfl
    simp only [Ψ, hH, hFp j hj ω x]
  have hsum (ω : Ω) (x : X) : ∑ k ∈ K, Ψ k ω x = K.card * (H ω x) ^ 2 := by
    simp only [Ψ, ← Finset.sum_mul]
    have h : ∑ k ∈ K, (c * K.card * F k ω x - g) = K.card * H ω x := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, H]
      ring
    rw [h]
    ring
  have hK : (K.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨k₀, hk₀⟩).ne'
  have h := integral_integral_tilted_sum_eq_card_mul_of_perm hE hk₀ hΨm hΨb hΨperm
  simp only [hsum, integral_const_mul] at h
  exact mul_left_cancel₀ hK h

/-- Removing one term of a bounded centered sum inside a product costs the bound for the
multiplier times the bound for the removed term. The same tilted law is used on both sides. -/
theorem integral_integral_tilted_mul_sum_le_erase {Ω X ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure X}
    {E : Ω → X → ℝ} (hE : Measurable (Function.uncurry E))
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω)))
    {K : Finset ι} {i : ι} (hi : i ∈ K) {F : ι → Ω → X → ℝ}
    (hFm : ∀ k ∈ K, Measurable (Function.uncurry (F k))) {D : ℝ}
    (hFb : ∀ k ∈ K, ∀ ω x, |F k ω x| ≤ D) {U : Ω → X → ℝ}
    (hUm : Measurable (Function.uncurry U)) {B : ℝ} (hUb : ∀ ω x, |U ω x| ≤ B) (c g : ℝ) :
    (∫ ω, ∫ x, U ω x * (c * ∑ k ∈ K, F k ω x - g) ∂(μ.tilted (E ω)) ∂P) ≤
      (∫ ω, ∫ x, U ω x * (c * ∑ k ∈ K.erase i, F k ω x - g)
        ∂(μ.tilted (E ω)) ∂P) + B * (|c| * D) := by
  let H (s : Finset ι) (ω : Ω) (x : X) := c * ∑ k ∈ s, F k ω x - g
  have hm (s : Finset ι) (hs : s ⊆ K) : Measurable (Function.uncurry (H s)) :=
    ((Finset.measurable_sum s fun k hk => hFm k (hs hk)).const_mul _).sub_const _
  have hb (s : Finset ι) (hs : s ⊆ K) (ω : Ω) (x : X) :
      |H s ω x| ≤ |c| * s.card * D + |g| := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    simpa only [nsmul_eq_mul] using (Finset.sum_le_card_nsmul _ _ D fun k hk => hFb k (hs hk) ω x)
  have hu (s : Finset ι) (hs : s ⊆ K) (ω : Ω) (x : X) :
      |U ω x * H s ω x| ≤ B * (|c| * s.card * D + |g|) :=
    abs_mul_le_mul_of_abs_le (hUb ω x) (hb s hs ω x)
  refine integral_integral_tilted_le_add hE hprob (hUm.mul (hm K Subset.rfl))
    (hUm.mul (hm (K.erase i) (erase_subset i K)))
    (hu K Subset.rfl) (hu (K.erase i) (erase_subset i K)) fun ω x => ?_
  have heq : H K ω x = H (K.erase i) ω x + c * F i ω x := by
    dsimp only [H]
    rw [← add_sum_erase K (fun k => F k ω x) hi]
    ring
  have hrem : |U ω x * (c * F i ω x)| ≤ B * (|c| * D) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (hUb ω x) (mul_le_mul_of_nonneg_left (hFb i hi ω x) (abs_nonneg _))
      (by positivity) ((abs_nonneg _).trans (hUb ω x))
  exact ((congrArg (U ω x * ·) heq).trans (mul_add _ _ _)).trans_le
    (add_le_add le_rfl ((le_abs_self _).trans hrem))

/-- Relabelling the coordinates of two independent i.i.d. samples by a permutation `π` is
measure preserving and relabels the coordinatewise fields `θ (z j, x j)` by `π`. -/
theorem exists_measurePreserving_pi_prod_comp_perm {Z X T ι : Type*} [Fintype ι]
    [MeasurableSpace Z] [MeasurableSpace X] (ρ : Measure Z) (ν : Measure X) [SigmaFinite ρ]
    [SigmaFinite ν] (θ : Z × X → T) (π : Equiv.Perm ι) :
    ∃ e : (ι → Z) ≃ᵐ (ι → Z), ∃ e' : (ι → X) ≃ᵐ (ι → X),
      MeasurePreserving e (Measure.pi fun _ : ι => ρ) (Measure.pi fun _ : ι => ρ) ∧
      MeasurePreserving e' (Measure.pi fun _ : ι => ν) (Measure.pi fun _ : ι => ν) ∧
      ∀ z x, (fun j => θ (e z j, e' x j)) = (fun j => θ (z j, x j)) ∘ π := by
  obtain ⟨e, he, hmp⟩ := exists_measurePreserving_comp_perm_pi ρ π
  obtain ⟨e', he', hmp'⟩ := exists_measurePreserving_comp_perm_pi ν π
  exact ⟨e, e', hmp, hmp', fun z x => funext fun j => by simp only [he, he', Function.comp_apply]⟩

/-- The first-moment identity `𝔼 ⟨∑_{j ∈ K} f(θ(z_j, x_j))⟩ = |K| 𝔼 ⟨f(θ(z_i, x_i))⟩` for
fields formed coordinatewise from independent disorder and state samples, under an interaction
invariant by the permutations of `K`. -/
theorem integral_integral_pi_tilted_sum_eq_card_mul {Z X T ι : Type*} [Fintype ι]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace T]
    (ρ : Measure Z) (ν : Measure X) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {θ : Z × X → T} (hθ : Measurable θ) {V : (ι → T) → ℝ} (hV : Measurable V)
    {K : Finset ι} {i : ι} (hi : i ∈ K)
    (hperm : ∀ π : Equiv.Perm ι, (∀ j ∈ K, π j ∈ K) → ∀ s, V (s ∘ π) = V s)
    {f : T → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ t, |f t| ≤ C) :
    ∫ z : ι → Z, ∫ x, ∑ j ∈ K, f (θ (z j, x j))
        ∂((Measure.pi fun _ : ι => ν).tilted fun x => V fun j => θ (z j, x j))
        ∂(Measure.pi fun _ : ι => ρ) =
      K.card * ∫ z : ι → Z, ∫ x, f (θ (z i, x i))
        ∂((Measure.pi fun _ : ι => ν).tilted fun x => V fun j => θ (z j, x j))
        ∂(Measure.pi fun _ : ι => ρ) := by
  have hS (j : ι) : Measurable fun p : (ι → Z) × (ι → X) => θ (p.1 j, p.2 j) :=
    hθ.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have hE : Measurable (Function.uncurry fun (z : ι → Z) (x : ι → X) => V fun j => θ (z j, x j)) :=
    hV.comp (measurable_pi_iff.mpr hS)
  refine integral_integral_tilted_sum_eq_card_mul_of_perm hE hi
    (F := fun j z x => f (θ (z j, x j))) (fun j _ => hf.comp (hS j)) (fun _ _ _ _ => hC _) ?_
  intro π hπ
  obtain ⟨e, e', he, he', hcoord⟩ := exists_measurePreserving_pi_prod_comp_perm ρ ν θ π
  exact ⟨e, e', he, he', fun z x => (congrArg V (hcoord z x)).trans (hperm π hπ _),
    fun j _ z x => congrArg (fun v : ι → T => f (v j)) (hcoord z x)⟩

/-- The centered-sum identity for fields formed coordinatewise from independent disorder
and state samples. The two coordinate laws may be different, and the field map and the
permutation-invariant interaction may take values in arbitrary measurable spaces. -/
theorem integral_integral_pi_tilted_sq_sum_eq {Z X T ι : Type*} [Fintype ι]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace T]
    (ρ : Measure Z) (ν : Measure X) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {θ : Z × X → T} (hθ : Measurable θ) {V : (ι → T) → ℝ} (hV : Measurable V)
    {K : Finset ι} {i : ι} (hi : i ∈ K)
    (hperm : ∀ π : Equiv.Perm ι, (∀ j ∈ K, π j ∈ K) → ∀ s, V (s ∘ π) = V s)
    {f : T → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ t, |f t| ≤ C) (c g : ℝ) :
    ∫ z : ι → Z, ∫ x, (c * ∑ j ∈ K, f (θ (z j, x j)) - g) ^ 2
        ∂((Measure.pi fun _ : ι => ν).tilted fun x => V fun j => θ (z j, x j))
        ∂(Measure.pi fun _ : ι => ρ) =
      ∫ z : ι → Z, ∫ x, (c * K.card * f (θ (z i, x i)) - g) * (c * ∑ j ∈ K, f (θ (z j, x j)) - g)
        ∂((Measure.pi fun _ : ι => ν).tilted fun x => V fun j => θ (z j, x j))
        ∂(Measure.pi fun _ : ι => ρ) := by
  have hS (j : ι) : Measurable fun p : (ι → Z) × (ι → X) => θ (p.1 j, p.2 j) :=
    hθ.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have hE : Measurable (Function.uncurry fun (z : ι → Z) (x : ι → X) => V fun j => θ (z j, x j)) :=
    hV.comp (measurable_pi_iff.mpr hS)
  refine integral_integral_tilted_sq_sum_eq_of_perm hE hi
    (F := fun j z x => f (θ (z j, x j))) (fun j _ => hf.comp (hS j)) (fun _ _ _ _ => hC _) c g ?_
  intro π hπ
  obtain ⟨e, e', he, he', hcoord⟩ := exists_measurePreserving_pi_prod_comp_perm ρ ν θ π
  exact ⟨e, e', he, he', fun z x => (congrArg V (hcoord z x)).trans (hperm π hπ _),
    fun j _ z x => congrArg (fun v : ι → T => f (v j)) (hcoord z x)⟩

end MeasureTheory
