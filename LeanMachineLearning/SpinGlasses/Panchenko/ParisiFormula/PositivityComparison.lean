/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Gaussian.GaussianFreeEnergyComparison
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedFreeEnergy
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PositivityPrinciple

/-!
# Gaussian comparison up to negative overlaps

Guerra's interpolation compares the free energies of two Gaussian fields `X` and `Y` for which the
derivative along the path has the right sign only where the overlap `K` of the two replicas is
nonnegative: the bracket `(𝔼 Y(a)² - 𝔼 X(a)²) - (𝔼 Y(a) Y(b) - 𝔼 X(a) X(b))` is at most
`M (K a b)⁻`. A small Gaussian perturbation makes the mean of `K⁻` small along the whole path, by
Talagrand's positivity principle, and it changes the free energies by a bounded amount. The free
energy of `Y` is therefore at most the free energy of `X` plus `M δ + C`, where `C` depends only on
`δ`. In the applications `M` is of the order of the system size `N`, and the free energies are
divided by `N`.

## Main declarations

* `ProbabilityTheory.exists_forall_integral_log_sum_exp_le_of_covariance_le_negPart`: the comparison
  with the error `M δ + C`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.3 and 3.4.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped Matrix

namespace ProbabilityTheory

/-- The disorder law: independent vectors with i.i.d. standard Gaussian coordinates. -/
local notation "gaussianField[" ρ "]" =>
  Measure.infinitePi fun p => Measure.pi fun _ : ρ p => gaussianReal 0 1

/-- The law of the parameters: independent, with the uniform distribution on `[1, 2]`. -/
local notation "uniformParameters" =>
  Measure.infinitePi fun _ : ℕ => Measure.restrict volume (Set.Icc (1 : ℝ) 2)

universe u w z₁ z₂

/-- **Gaussian comparison up to negative overlaps.**  Let `K` be a kernel on a finite set with
`K a a = 1`, such that `K ^ (p + 1)` is the kernel of the scalar products of vectors `c a p`; for
instance, the overlap of spin configurations. Let `X` and `Y` be centered Gaussian fields, possibly
on different probability spaces, such that
`(𝔼 Y(a)² - 𝔼 X(a)²) - (𝔼 Y(a) Y(b) - 𝔼 X(a) X(b)) ≤ M (K a b)⁻`. Then
`𝔼 log ∑ₐ exp (Y(a) + h(a)) ≤ 𝔼 log ∑ₐ exp (X(a) + h(a)) + M δ + C` for every bias `h`, where `C`
depends only on `δ > 0`: not on the finite set, the kernel, the fields, `M` or `h`.

The proof applies `SpinGlasses.integral_log_sum_exp_sub_le_of_forall_integral_le` to the bias `h`
plus the random perturbation of `exists_forall_integral_negPart_overlap_le`. This is how the book
uses the positivity principle in the proof of Guerra's bound. -/
theorem exists_forall_integral_log_sum_exp_le_of_covariance_le_negPart {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ {α : Type u} [Fintype α] [Nonempty α] {ρ : ℕ → Type w} [∀ p, Fintype (ρ p)]
      {c : α → ∀ p, ρ p → ℝ} {K : α → α → ℝ},
      (∀ a a' p, c a p ⬝ᵥ c a' p = K a a' ^ (p + 1)) → (∀ a, K a a = 1) →
      ∀ {Ω₁ : Type z₁} {Ω₂ : Type z₂} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁}
        {P₂ : Measure Ω₂} {X : α → Ω₁ → ℝ} {Y : α → Ω₂ → ℝ}, HasGaussianLaw (fun ω a => X a ω) P₁ →
      HasGaussianLaw (fun ω a => Y a ω) P₂ → (∀ a, ∫ ω, X a ω ∂P₁ = 0) →
      (∀ a, ∫ ω, Y a ω ∂P₂ = 0) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ a b, (∫ ω, Y a ω * Y a ω ∂P₂ - ∫ ω, X a ω * X a ω ∂P₁) -
        (∫ ω, Y a ω * Y b ω ∂P₂ - ∫ ω, X a ω * X b ω ∂P₁) ≤ M * (K a b)⁻) →
      ∀ h : α → ℝ, ∫ ω, Real.log (∑ a, Real.exp (Y a ω + h a)) ∂P₂ ≤
        ∫ ω, Real.log (∑ a, Real.exp (X a ω + h a)) ∂P₁ + M * δ + C := by
  obtain ⟨s₀, hs₀⟩ := exists_forall_integral_negPart_overlap_le.{u, w, max z₁ z₂} hδ
  let s := max s₀ 0
  let b : ℕ → ℝ := fun q => s * (1 / 2) ^ (q + 1)
  have hb0 : ∀ q, 0 ≤ b q := fun q => by positivity
  have hb : Summable b := ((summable_nat_add_iff 1).2 summable_geometric_two).mul_left s
  refine ⟨2 ^ 2 * (∑' q, b q ^ 2) / 2, fun {α} _ _ ρ _ c K hc hK Ω₁ Ω₂ _ _ P₁ P₂ X Y hX hY hX0 hY0
    M hM hMK h => ?_⟩
  let _ : MeasurableSpace α := ⊤
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have hνp : IsProbabilityMeasure (Measure.restrict volume (Set.Icc (1 : ℝ) 2)) := ⟨by norm_num⟩
  have hc1 : ∀ a p, c a p ⬝ᵥ c a p = 1 := fun a p => by rw [hc, hK, one_pow]
  have hy : ∀ᵐ y ∂uniformParameters, ∀ q, |y q| ≤ 2 := ae_all_iff.2 fun q =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => Measure.restrict volume (Set.Icc (1 : ℝ) 2))
      q).quasiMeasurePreserving.ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx =>
        abs_le.2 ⟨by linarith [hx.1], hx.2⟩)
  let T : (ℕ → ℝ) × (∀ p, ρ p → ℝ) → α → ℝ := fun η a => ∑' q, ((b q * η.1 q) • c a q) ⬝ᵥ η.2 q
  have hT : ∀ a, Integrable (fun η => T η a) (Measure.prod uniformParameters gaussianField[ρ]) :=
    fun a => integrable_perturbation_prod (hc1 a) hb hb0 hy
  have hB : ∀ a, Integrable (fun η => h a + T η a)
      (Measure.prod uniformParameters gaussianField[ρ]) := fun a => (integrable_const _).add (hT a)
  have hXi : ∀ a, Integrable (X a) P₁ := fun a => (hX.eval a).integrable
  have hYi : ∀ a, Integrable (Y a) P₂ := fun a => (hY.eval a).integrable
  have key := SpinGlasses.integral_log_sum_exp_sub_le_of_forall_integral_le hX hY hX0 hY0 hB hMK
    (δ := M * δ) fun t _ => by
      let H : Ω₁ × Ω₂ → α → ℝ := fun ω a => Real.cos t * X a ω.1 + Real.sin t * Y a ω.2 + h a
      have hH : ∀ a, AEMeasurable (fun ω => H ω a) (P₁.prod P₂) := fun a =>
        ((((hXi a).comp_fst P₂).const_mul _).add
          (((hYi a).comp_snd P₁).const_mul _)).aemeasurable.add_const _
      obtain ⟨N, hN⟩ := Finite.exists_le fun σ : Fin 2 → α => |(K (σ 0) (σ 1))⁻|
      have hi : Integrable (fun x => ∫ σ, (K (σ 0) (σ 1))⁻ ∂(Measure.pi fun _ : Fin 2 =>
          Measure.count.tilted fun a => H x.2 a + T x.1 a))
          ((Measure.prod uniformParameters gaussianField[ρ]).prod (P₁.prod P₂)) :=
        (memLp_integral_pi_count_tilted_of_bound 1 _
          (fun a => (hH a).comp_snd.add (hT a).aemeasurable.comp_fst)
          (fun _ (σ : Fin 2 → α) => (K (σ 0) (σ 1))⁻) (fun _ => aemeasurable_const) N
          (ae_of_all _ fun _ => hN)).integrable le_rfl
      simp only [integral_const_mul, ← add_assoc]
      exact mul_le_mul_of_nonneg_left (hi.integral_prod_prod_swap.2.trans_le
        (hs₀ s (le_max_left _ _) hc hK hH)) hM
  obtain ⟨-, hY', hY'e⟩ := integral_integral_log_sum_exp_perturbation_mem_Icc hc1 hb hb0 hy
    (W := fun a ω => Y a ω + h a) fun a => (hYi a).add (integrable_const _)
  rw [← hY'e] at hY'
  obtain ⟨-, hX', hX'e⟩ := integral_integral_log_sum_exp_perturbation_mem_Icc hc1 hb hb0 hy
    (W := fun a ω => X a ω + h a) fun a => (hXi a).add (integrable_const _)
  rw [← hX'e] at hX'
  simp only [add_assoc] at hX' hY'
  have : 0 ≤ M * δ := by positivity
  linarith [hX'.2, hY'.1]

end ProbabilityTheory
