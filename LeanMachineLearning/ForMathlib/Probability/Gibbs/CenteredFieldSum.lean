/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica

/-! # Second moments of symmetric field sums under tilted laws -/

@[expose] public section

open Finset

namespace MeasureTheory

/-- The second moment of a centered sum equals its product with one representative term,
scaled by the number of terms, when relabelling preserves the laws and the energy. The
disorder has a finite measure, the normalized tilts have mass one, and the field is bounded. -/
theorem integral_integral_tilted_sq_sum_eq_of_perm {Ω X ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsFiniteMeasure P] {μ : Measure X}
    {E : Ω → X → ℝ} (hE : Measurable (Function.uncurry E))
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω)))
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
  classical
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
  have hin (k : ι) (hk : k ∈ K) (ω : Ω) : Integrable (Ψ k ω) (μ.tilted (E ω)) := by
    have := hprob ω
    exact integrable_of_measurable_bound
      ((hΨm k hk).comp (measurable_const.prodMk measurable_id)) (hΨb k hk ω)
  have hout (k : ι) (hk : k ∈ K) :
      Integrable (fun ω => ∫ x, Ψ k ω x ∂(μ.tilted (E ω))) P :=
    integrable_integral_tilted_of_abs_le hE (hΨm k hk) hprob (hΨb k hk)
  have hsym (k : ι) (hk : k ∈ K) :
      (∫ ω, ∫ x, Ψ k₀ ω x ∂(μ.tilted (E ω)) ∂P) =
      ∫ ω, ∫ x, Ψ k ω x ∂(μ.tilted (E ω)) ∂P := by
    let π := Equiv.swap k₀ k
    have hπ (j : ι) (hj : j ∈ K) : π j ∈ K := by
      simp only [π, Equiv.swap_apply_def]
      split_ifs <;> assumption
    obtain ⟨e, e', he, he', hEp, hFp⟩ := hperm π hπ
    refine integral_integral_tilted_comp_equiv e e' he he' hEp fun ω x => ?_
    simp only [Ψ, H, hFp k₀ hk₀, π, Equiv.swap_apply_left]
    rw [Finset.sum_congr rfl (fun j hj => hFp j hj ω x)]
    rw [Finset.sum_equiv π (t := K) (g := fun j => F j ω x)
      (fun j => ⟨hπ j, fun hj => by simpa [π] using hπ (π j) hj⟩) fun _ _ => rfl]
  have hsum (ω : Ω) (x : X) : ∑ k ∈ K, Ψ k ω x = K.card * (H ω x) ^ 2 := by
    simp only [Ψ, ← Finset.sum_mul]
    have h : ∑ k ∈ K, (c * K.card * F k ω x - g) = K.card * H ω x := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, H]
      ring
    rw [h]
    ring
  have hK : (K.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨k₀, hk₀⟩).ne'
  change (∫ ω, ∫ x, (H ω x) ^ 2 ∂(μ.tilted (E ω)) ∂P) =
    ∫ ω, ∫ x, Ψ k₀ ω x ∂(μ.tilted (E ω)) ∂P
  apply mul_left_cancel₀ hK
  calc
    _ = ∫ ω, ∫ x, ∑ k ∈ K, Ψ k ω x ∂(μ.tilted (E ω)) ∂P := by
      simp only [hsum, integral_const_mul]
    _ = ∑ k ∈ K, ∫ ω, ∫ x, Ψ k ω x ∂(μ.tilted (E ω)) ∂P :=
      integral_integral_finset_sum_dep P (fun ω => μ.tilted (E ω)) K Ψ hin hout
    _ = ∑ _k ∈ K, ∫ ω, ∫ x, Ψ k₀ ω x ∂(μ.tilted (E ω)) ∂P :=
      Finset.sum_congr rfl fun k hk => (hsym k hk).symm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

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
      |U ω x * H s ω x| ≤ B * (|c| * s.card * D + |g|) := by
    rw [abs_mul]
    exact mul_le_mul (hUb ω x) (hb s hs ω x) (abs_nonneg _) ((abs_nonneg _).trans (hUb ω x))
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
  change U ω x * H K ω x ≤ U ω x * H (K.erase i) ω x + B * (|c| * D)
  rw [heq, mul_add]
  exact add_le_add le_rfl ((le_abs_self _).trans hrem)

/-- The centered-sum identity for fields formed coordinatewise from independent disorder
and state samples. The two coordinate laws may be different, and the field map and the
permutation-invariant interaction may take values in arbitrary measurable spaces. -/
theorem integral_integral_pi_tilted_sq_sum_eq {Z X T ι : Type*} [Fintype ι]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace T]
    (ρ : Measure Z) (ν : Measure X) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {θ : Z × X → T} (hθ : Measurable θ) {V : (ι → T) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ s, V s ≤ B) {K : Finset ι} {i : ι} (hi : i ∈ K)
    (hperm : ∀ π : Equiv.Perm ι, (∀ j ∈ K, π j ∈ K) → ∀ s, V (s ∘ π) = V s)
    {f : T → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ t, |f t| ≤ C) (c g : ℝ) :
    let P := Measure.pi fun _ : ι => ρ
    let μ := Measure.pi fun _ : ι => ν
    let S (z : ι → Z) (x : ι → X) (j : ι) := θ (z j, x j)
    let E (z : ι → Z) (x : ι → X) := V (S z x)
    (∫ z, ∫ x, (c * ∑ j ∈ K, f (S z x j) - g) ^ 2 ∂(μ.tilted (E z)) ∂P) =
      ∫ z, ∫ x, (c * K.card * f (S z x i) - g) * (c * ∑ j ∈ K, f (S z x j) - g)
        ∂(μ.tilted (E z)) ∂P := by
  intro P μ S E
  have hS (j : ι) : Measurable (fun p : (ι → Z) × (ι → X) => S p.1 p.2 j) :=
    hθ.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have hE : Measurable (Function.uncurry E) := hV.comp (measurable_pi_iff.mpr hS)
  have hprob (z : ι → Z) : IsProbabilityMeasure (μ.tilted (E z)) :=
    isProbabilityMeasure_tilted_of_ae_le
      (hE.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ae_of_all _ fun x => hB (S z x))
  refine integral_integral_tilted_sq_sum_eq_of_perm hE hprob hi
    (F := fun j z x => f (S z x j)) (fun j _ => hf.comp (hS j)) (fun _ _ _ _ => hC _) c g ?_
  intro π hπ
  let ez := (MeasurableEquiv.piCongrLeft (fun _ : ι => Z) π).symm
  let ex := (MeasurableEquiv.piCongrLeft (fun _ : ι => X) π).symm
  have hcoord (z : ι → Z) (x : ι → X) : S (ez z) (ex x) = S z x ∘ π := by
    funext j
    change θ ((Equiv.piCongrLeft (fun _ => Z) π).symm z j,
      (Equiv.piCongrLeft (fun _ => X) π).symm x j) = θ (z (π j), x (π j))
    simp only [Equiv.piCongrLeft_symm_apply]
  exact ⟨ez, ex, (measurePreserving_piCongrLeft (fun _ : ι => ρ) π).symm,
    (measurePreserving_piCongrLeft (fun _ : ι => ν) π).symm, fun z x => by
      dsimp only [E]; rw [hcoord, hperm π hπ],
    fun j _ z x => congrArg (fun v : ι → T => f (v j)) (hcoord z x)⟩

end MeasureTheory
