/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.WeakLimit
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedGibbsMeasures

/-!
# Talagrand's positivity principle for finite systems

A small Gaussian perturbation of the Hamiltonian makes the overlap of two replicas almost
nonnegative, uniformly over all finite systems. The book repeats the proof for the exact
Ghirlanda–Guerra identities, with error terms. Here the statement follows from the exact one by
compactness.

## Main declarations

* `ProbabilityTheory.exists_forall_integral_negPart_overlap_le`: the mean of the negative part of
  the overlap is small.
* `ProbabilityTheory.exists_forall_integral_measureReal_overlap_le`: negative overlaps have a small
  probability. This is Theorem 3.4 of the book.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 3.3.
-/

@[expose] public section

open MeasureTheory Finset Function Filter Topology
open scoped Matrix

namespace ProbabilityTheory

/-- The disorder law: independent vectors with i.i.d. standard Gaussian coordinates. -/
local notation "gaussianField[" ρ "]" =>
  Measure.infinitePi fun p => Measure.pi fun _ : ρ p => gaussianReal 0 1

/-- The law of the parameters: independent, with the uniform distribution on `[1, 2]`. -/
local notation "uniformParameters" =>
  Measure.infinitePi fun _ : ℕ => Measure.restrict volume (Set.Icc (1 : ℝ) 2)

universe u w z

/-- **Talagrand's positivity principle for deterministic Hamiltonians.**  See
`exists_forall_integral_negPart_overlap_le` for the meaning of the terms, and for random
Hamiltonians. If the statement were false, there would be Hamiltonians with `s → ∞` for which the
mean negative part of the overlap is at least `δ`. By
`exists_parameters_forall_ghirlandaGuerra_of_hasGaussianLaw`, applied to minus this mean, the
parameters can be chosen such that the limits of the overlap arrays satisfy the exact
Ghirlanda–Guerra identities and have a negative part of mean at least `δ`. This contradicts the
positivity principle for the exact identities (Panchenko, Theorem 2.16). -/
theorem exists_forall_integral_negPart_overlap_le_of_deterministic {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ {α : Type u} [Finite α] [Nonempty α] [MeasurableSpace α]
      [MeasurableSingletonClass α] {ρ : ℕ → Type w} [∀ p, Fintype (ρ p)] {c : α → ∀ p, ρ p → ℝ}
      {K : α → α → ℝ}, (∀ a a' p, c a p ⬝ᵥ c a' p = K a a' ^ (p + 1)) → (∀ a, K a a = 1) →
      ∀ h : α → ℝ, ∫ y, ∫ ω, ∫ σ, (K (σ 0) (σ 1))⁻ ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun a => h a + ∑' q, ((s * (1 / 2) ^ (q + 1) * y q) • c a q) ⬝ᵥ ω q)
          ∂gaussianField[ρ] ∂uniformParameters ≤ δ := by
  by_contra! hcon
  choose s hs α i₁ i₂ i₃ i₄ ρ i₅ c K hc hK h hlt using fun n : ℕ => hcon (n + 1)
  have := fun n => Fintype.ofFinite (α n)
  have hP : ∀ n (F : (∀ p, ρ n p → ℝ) → ℝ), ∫ ω : PUnit × ∀ p, ρ n p → ℝ, F ω.2
      ∂((Measure.dirac PUnit.unit).prod gaussianField[ρ n]) = ∫ ω, F ω ∂gaussianField[ρ n] :=
    fun n F => by
      rw [integral_fun_snd (μ := Measure.dirac PUnit.unit) (ν := gaussianField[ρ n]) F]
      simp
  let G : ∀ n, (ℕ → ℝ) → (PUnit.{1} × ∀ p, ρ n p → ℝ) → Measure (α n) := fun n y ω =>
    Measure.count.tilted fun a =>
      0 + h n a + ∑' q, ((s n * (1 / 2) ^ (q + 1) * y q) • c n a q) ⬝ᵥ ω.2 q
  let P := fun n => (Measure.dirac PUnit.unit.{1}).prod gaussianField[ρ n]
  have hGp : ∀ n y ω, IsProbabilityMeasure (G n y ω) := fun n y ω =>
    isProbabilityMeasure_tilted .of_finite
  have hGm : ∀ n y, Measurable (G n y) := fun n y =>
    measurable_count_tilted _ fun a => measurable_const.add
      ((measurable_tsum_dotProduct _).comp measurable_snd)
  have hpsd : ∀ n, (Matrix.of (K n)).PosSemidef := fun n => by
    simpa [hc] using Matrix.posSemidef_of_const_mul_dotProduct (fun a => c n a 0) zero_le_one
  have hK1 : ∀ n a a', |K n a a'| ≤ 1 := fun n a a' =>
    Matrix.abs_apply_le_one_of_posSemidef_of_diag_eq_one (hpsd n) (hK n) a a'
  have hneg : ∀ {r : ℝ}, |r| ≤ 1 → |r⁻| ≤ 1 := fun {r} hr => by
    rw [abs_of_nonneg (negPart_nonneg r), negPart_def]
    exact sup_le (by linarith [(abs_le.1 hr).1]) zero_le_one
  have hνp : IsProbabilityMeasure (Measure.restrict volume (Set.Icc (1 : ℝ) 2)) :=
    ⟨by norm_num⟩
  let F : ∀ n, (ℕ → ℝ) → ℝ := fun n y =>
    ∫ ω, ∫ σ, (K n (σ 0) (σ 1))⁻ ∂(Measure.pi fun _ : Fin 2 => G n y ω) ∂P n
  have hF01 : ∀ n y, 0 ≤ F n y ∧ F n y ≤ 1 := fun n y =>
    ⟨integral_nonneg fun ω => integral_nonneg fun σ => negPart_nonneg _, (le_abs_self _).trans (by
      simpa using norm_integral_le_of_norm_le_const (μ := P n) (C := 1)
        (f := fun ω => ∫ σ, (K n (σ 0) (σ 1))⁻ ∂(Measure.pi fun _ : Fin 2 => G n y ω))
        (ae_of_all _ fun ω => abs_integral_pi_count_tilted_le _ fun σ => hneg (hK1 n _ _)))⟩
  have hFlt : ∀ n, δ < ∫ y, F n y ∂uniformParameters := fun n => by
    refine (hlt n).trans_eq (integral_congr_ae (ae_of_all _ fun y => ?_))
    simp only [F, G, P, zero_add]
    exact (hP n _).symm
  obtain ⟨x, δ', hδ', hx, hGG⟩ := exists_parameters_forall_ghirlandaGuerra_of_hasGaussianLaw
    (l := atTop) (P₀ := fun _ : ℕ => Measure.dirac PUnit.unit.{1}) (X := fun _ _ _ => 0)
    (V := fun _ => 0) (s := s) (A := fun n y => -F n y) (m := -1) (M := 0)
    (fun n => ⟨aemeasurable_const, by
      rw [Measure.map_const, measure_univ, one_smul]
      exact (inferInstance : IsGaussian (Measure.dirac (0 : α n → ℝ)))⟩)
    (fun _ _ => measurable_const) (fun _ _ => by simp) h
    (fun n => by linarith [hs n, n.cast_nonneg (α := ℝ)])
    (tendsto_atTop_mono (fun n => (by linarith [hs n] : (n : ℝ) ≤ s n))
      tendsto_natCast_atTop_atTop) (by simp) hc hK (G := G) (fun _ _ _ => rfl) rfl
    (fun n => ((memLp_top_integral_gibbs_perturbation (b := fun q => s n * (1 / 2) ^ (q + 1))
      (P₀ := Measure.dirac PUnit.unit.{1}) (H := fun _ a => 0 + h n a) (fun _ => measurable_const)
      (fun _ _ => rfl) _ _).integrable le_top).neg)
    (fun n => ae_of_all _ fun y => neg_le_neg (hF01 n y).2)
    (fun n => integral_nonpos fun y => neg_nonpos.2 (hF01 n y).1)
  have hgram := fun n => annealed_gram_array (P := P n) (hGm n (x n)) (c := K n)
    (measurable_of_finite _) (hpsd n) (measurableSet_singleton 1) (hK n) (T := ℕ) rfl
  let Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ) := fun n => ⟨_, (hgram n).1⟩
  obtain ⟨φ, Λ', hφ, hlim, hΛ'K, hΛ'e⟩ := exists_tendsto_exchangeable_arrays
    (Matrix.isCompact_setOf_posSemidef_diag_mem (𝕜 := ℝ) (B := fun _ : ℕ => {1}) fun _ =>
      isCompact_singleton) Λ (fun n => (hgram n).2.1) fun n e _ => (hgram n).2.2 e e.injective
  have hgg := hGG (l' := map φ atTop) (Λ := Λ) hφ.tendsto_atTop (tendsto_map'_iff.2 hlim)
    fun _ => rfl
  have h01 := hgg.ae_mem_Icc_of_exchangeable (fun e _ => hΛ'e e e.injective)
    (hΛ'K.mono fun _ hR => hR.1) (C := 1) (hΛ'K.mono fun _ hR => (hR.2 0).le)
  have hint := (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hlim
    (g := fun R : ℕ → ℕ → ℝ => (R 0 1)⁻) (by fun_prop) (K := 1) fun n =>
      (hgram (φ n)).2.1.mono fun R hR =>
        hneg (Matrix.abs_apply_le_one_of_posSemidef_of_diag_eq_one hR.1 hR.2 0 1)).2
  have hzero : ∫ R, (R 0 1)⁻ ∂Λ'.toMeasure = 0 :=
    integral_eq_zero_of_ae (h01.mono fun R hR => negPart_eq_zero.2 hR.1)
  rw [hzero] at hint
  have hδφ : Tendsto (fun n => δ - δ' (φ n)) atTop (𝓝 δ) := by
    simpa using (hδ'.comp hφ.tendsto_atTop).const_sub δ
  refine hδ.not_ge (le_of_tendsto_of_tendsto' hδφ hint fun n => ?_)
  have e : ∫ R, (R 0 1)⁻ ∂(Λ (φ n)).toMeasure = F (φ n) (x (φ n)) :=
    integral_map_bind_infinitePi (hGm _ _) (measurable_of_finite _) rfl (m := 2)
      (g := fun R => (R 0 1)⁻) (Measurable.stronglyMeasurable (by fun_prop)) (C := 1)
      fun σ => hneg (hK1 _ _ _)
  have h1 := (hx (φ n)).2
  rw [integral_neg] at h1
  simp only [comp_apply]
  rw [e]
  linarith [hFlt (φ n)]

/-- **Talagrand's positivity principle** (Panchenko, Theorem 3.4). Let `K` be a kernel on a finite
set with `K a a = 1`, such that `K ^ (p + 1)` is the kernel of the scalar products of vectors `c a
p`; for instance, the overlap of spin configurations. Consider the Gibbs measure of the energy `H a
+ ∑' q, s 2^{-(q + 1)} y q (c a q ⬝ᵥ g q)`, where `H` is random and independent of the standard
Gaussian vectors `g q`, and the parameters `y q` are independent and uniform on `[1, 2]`. For every
`δ > 0` the mean of the negative part of `K (σ¹, σ²)`, for two replicas `σ¹`, `σ²`, is at most `δ`
if `s ≥ s₀`. The number `s₀` depends only on `δ`: not on the finite set, the kernel or `H`. -/
theorem exists_forall_integral_negPart_overlap_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ {α : Type u} [Finite α] [Nonempty α] [MeasurableSpace α]
      [MeasurableSingletonClass α] {ρ : ℕ → Type w} [∀ p, Fintype (ρ p)] {c : α → ∀ p, ρ p → ℝ}
      {K : α → α → ℝ}, (∀ a a' p, c a p ⬝ᵥ c a' p = K a a' ^ (p + 1)) → (∀ a, K a a = 1) →
      ∀ {Ω₀ : Type z} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
        {H : Ω₀ → α → ℝ}, (∀ a, AEMeasurable (fun ω => H ω a) P₀) →
      ∫ y, ∫ ω, ∫ σ, (K (σ 0) (σ 1))⁻ ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun a =>
          H ω.1 a + ∑' q, ((s * (1 / 2) ^ (q + 1) * y q) • c a q) ⬝ᵥ ω.2 q)
            ∂(P₀.prod gaussianField[ρ]) ∂uniformParameters ≤ δ := by
  obtain ⟨s₀, hs₀⟩ := exists_forall_integral_negPart_overlap_le_of_deterministic.{u, w} hδ
  refine ⟨s₀, fun s hs α _ _ _ _ ρ _ c K hc hK Ω₀ _ P₀ _ H hH => ?_⟩
  have hνp : IsProbabilityMeasure (Measure.restrict volume (Set.Icc (1 : ℝ) 2)) := ⟨by norm_num⟩
  let F : (ℕ → ℝ) → Ω₀ → (∀ p, ρ p → ℝ) → ℝ := fun y ω₀ g =>
    ∫ σ, (K (σ 0) (σ 1))⁻ ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
      H ω₀ a + ∑' q, ((s * (1 / 2) ^ (q + 1) * y q) • c a q) ⬝ᵥ g q)
  obtain ⟨C, hC⟩ := Finite.exists_le fun σ : Fin 2 → α => |(K (σ 0) (σ 1))⁻|
  have hE : ∀ a, AEMeasurable (fun q : (ℕ → ℝ) × (Ω₀ × ∀ p, ρ p → ℝ) =>
      H q.2.1 a + ∑' r, ((s * (1 / 2) ^ (r + 1) * q.1 r) • c a r) ⬝ᵥ q.2.2 r)
      (Measure.prod uniformParameters (P₀.prod gaussianField[ρ])) := fun a => by
    refine (hH a).comp_fst.comp_snd.add (Measurable.tsum fun r => ?_).aemeasurable
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have hi : Integrable (fun q : (ℕ → ℝ) × (Ω₀ × ∀ p, ρ p → ℝ) => F q.1 q.2.1 q.2.2)
      (Measure.prod uniformParameters (P₀.prod gaussianField[ρ])) :=
    .of_bound (aestronglyMeasurable_integral_pi_count_tilted (R := Fin 2) hE
      (Θ := fun _ σ => (K (σ 0) (σ 1))⁻) fun σ => aestronglyMeasurable_const) C
      (ae_of_all _ fun q => abs_integral_pi_count_tilted_le _ hC)
  have hi' : Integrable (fun q : (ℕ → ℝ) × Ω₀ => ∫ g, F q.1 q.2 g ∂gaussianField[ρ])
      (Measure.prod uniformParameters P₀) :=
    ((measurePreserving_prodAssoc uniformParameters P₀
      gaussianField[ρ]).integrable_comp_of_integrable hi).integral_prod_left
  calc ∫ y, ∫ ω, F y ω.1 ω.2 ∂(P₀.prod gaussianField[ρ]) ∂uniformParameters
      = ∫ y, ∫ ω₀, ∫ g, F y ω₀ g ∂gaussianField[ρ] ∂P₀ ∂uniformParameters :=
        integral_congr_ae (hi.prod_right_ae.mono fun y hy => integral_prod _ hy)
    _ = ∫ ω₀, ∫ y, ∫ g, F y ω₀ g ∂gaussianField[ρ] ∂uniformParameters ∂P₀ :=
        integral_integral_swap hi'
    _ ≤ ∫ _, δ ∂P₀ := integral_mono hi'.integral_prod_right (integrable_const _) fun ω₀ =>
        hs₀ s hs hc hK (H ω₀)
    _ = δ := by simp

/-- **Talagrand's positivity principle, for the probability of negative overlaps** (Panchenko, Eq.
(3.39)). In the situation of `exists_forall_integral_negPart_overlap_le`, for all `ε, δ > 0` the
event `K (σ¹, σ²) ≤ -ε` has probability at most `δ` if `s ≥ s₀`, where `s₀` depends only on `ε` and
`δ`. -/
theorem exists_forall_integral_measureReal_overlap_le {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ {α : Type u} [Finite α] [Nonempty α] [MeasurableSpace α]
      [MeasurableSingletonClass α] {ρ : ℕ → Type w} [∀ p, Fintype (ρ p)] {c : α → ∀ p, ρ p → ℝ}
      {K : α → α → ℝ}, (∀ a a' p, c a p ⬝ᵥ c a' p = K a a' ^ (p + 1)) → (∀ a, K a a = 1) →
      ∀ {Ω₀ : Type z} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
        {H : Ω₀ → α → ℝ}, (∀ a, Measurable fun ω => H ω a) →
      ∫ y, ∫ ω, (Measure.pi fun _ : Fin 2 => Measure.count.tilted fun a =>
          H ω.1 a + ∑' q, ((s * (1 / 2) ^ (q + 1) * y q) • c a q) ⬝ᵥ ω.2 q).real
            {σ | K (σ 0) (σ 1) ≤ -ε} ∂(P₀.prod gaussianField[ρ]) ∂uniformParameters ≤ δ := by
  obtain ⟨s₀, hs₀⟩ := exists_forall_integral_negPart_overlap_le.{u, w, z} (mul_pos hε hδ)
  refine ⟨s₀, fun s hs α _ _ _ _ ρ _ c K hc hK Ω₀ _ P₀ _ H hH => ?_⟩
  have hνp : IsProbabilityMeasure (Measure.restrict volume (Set.Icc (1 : ℝ) 2)) := ⟨by norm_num⟩
  let G : (ℕ → ℝ) → (Ω₀ × ∀ p, ρ p → ℝ) → Measure α := fun y ω => Measure.count.tilted fun a =>
    H ω.1 a + ∑' q, ((s * (1 / 2) ^ (q + 1) * y q) • c a q) ⬝ᵥ ω.2 q
  have hGp : ∀ y ω, IsProbabilityMeasure (G y ω) := fun y ω =>
    isProbabilityMeasure_tilted .of_finite
  have hmarkov : ∀ y ω, ε * (Measure.pi fun _ : Fin 2 => G y ω).real {σ | K (σ 0) (σ 1) ≤ -ε} ≤
      ∫ σ, (K (σ 0) (σ 1))⁻ ∂(Measure.pi fun _ : Fin 2 => G y ω) := fun y ω =>
    (mul_le_mul_of_nonneg_left (measureReal_mono (s₂ := {σ | ε ≤ (K (σ 0) (σ 1))⁻}) fun σ hσ =>
      (le_neg_of_le_neg (Set.mem_ofPred.1 hσ)).trans (neg_le_negPart _)) hε.le).trans
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun σ => negPart_nonneg _) .of_finite ε)
  have hE : ∀ (y : ℕ → ℝ) a, Measurable fun ω : Ω₀ × ∀ p, ρ p → ℝ =>
      H ω.1 a + ∑' q, ((s * (1 / 2) ^ (q + 1) * y q) • c a q) ⬝ᵥ ω.2 q := fun y a =>
    ((hH a).comp measurable_fst).add ((measurable_tsum_dotProduct _).comp measurable_snd)
  have hi := (memLp_top_integral_gibbs_perturbation (P₀ := P₀) (G := G) (c := c)
    (b := fun q => s * (1 / 2) ^ (q + 1)) hH (fun _ _ => rfl) uniformParameters
      fun σ : Fin 2 → α => (K (σ 0) (σ 1))⁻).integrable le_top
  refine le_of_mul_le_mul_left (le_trans ?_ (hs₀ s hs hc hK (P₀ := P₀)
    fun a => (hH a).aemeasurable)) hε
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg hε.le (integral_nonneg fun ω =>
    measureReal_nonneg)) hi (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg hε.le measureReal_nonneg)
    (integrable_integral_pi_count_tilted_det (fun a => (hE y a).aemeasurable) _)
      (ae_of_all _ fun ω => hmarkov y ω)

end ProbabilityTheory
