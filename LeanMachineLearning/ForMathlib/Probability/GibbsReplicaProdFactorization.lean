/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FreshReplicas
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PiFinMul
public import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaProduct

/-!
# Replica averages on a product space factorize

Replicas of a configuration `(a, b) ∈ A × B` split into replicas of `a` and of `b`.

* `integral_pi_prod_mul`: for the product law, the average of `F(first coordinates) G(second
  coordinates)` is the product of the two replica averages;
* `integral_pi_tilted_prod_add_mul`: if the energy is a sum `E₁(a) + E₂(b)`, the Gibbs replica
  average of such a product is the product of the replica averages of the two Gibbs laws
  (the base laws only need to be finite);
* `integral_pi_mul_of_ne`: two distinct replicas of a probability law are independent.

These are the model-free steps behind the factorization (2.39) of Talagrand's Lemma 2.3.1.
-/

@[expose] public section

open MeasureTheory Filter

namespace MeasureTheory

section

variable {A B ι : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype ι]

/-- **Replicas of a product law.** -/
theorem integral_pi_prod_mul (μ : Measure A) (ν : Measure B) [SigmaFinite μ] [SigmaFinite ν]
    (F : (ι → A) → ℝ) (G : (ι → B) → ℝ) :
    ∫ σ : ι → A × B, F (fun i => (σ i).1) * G (fun i => (σ i).2)
        ∂(Measure.pi fun _ : ι => μ.prod ν) =
      (∫ a, F a ∂(Measure.pi fun _ : ι => μ)) * ∫ b, G b ∂(Measure.pi fun _ : ι => ν) := by
  have h := (measurePreserving_arrowProdEquivProdArrow A B ι (fun _ => μ)
    (fun _ => ν)).integral_comp' (g := fun p => F p.1 * G p.2)
  rw [integral_prod_mul] at h
  exact h

/-- **Gibbs replicas of an additively split energy.** -/
theorem integral_pi_tilted_prod_add_mul {μ : Measure A} {ν : Measure B} [SigmaFinite μ]
    [SigmaFinite ν] (E₁ : A → ℝ) (E₂ : B → ℝ) (F : (ι → A) → ℝ) (G : (ι → B) → ℝ) :
    ∫ σ : ι → A × B, F (fun i => (σ i).1) * G (fun i => (σ i).2)
        ∂(Measure.pi fun _ : ι => (μ.prod ν).tilted fun p => E₁ p.1 + E₂ p.2) =
      (∫ a, F a ∂(Measure.pi fun _ : ι => μ.tilted E₁)) *
        ∫ b, G b ∂(Measure.pi fun _ : ι => ν.tilted E₂) := by
  rw [integral_pi_tilted_eq_div, integral_pi_tilted_eq_div (μ := μ),
    integral_pi_tilted_eq_div (μ := ν)]
  have key (F' : (ι → A) → ℝ) (G' : (ι → B) → ℝ) :
      ∫ σ : ι → A × B, F' (fun i => (σ i).1) * G' (fun i => (σ i).2) *
        Real.exp (∑ i, (E₁ (σ i).1 + E₂ (σ i).2)) ∂(Measure.pi fun _ : ι => μ.prod ν) =
      (∫ a, F' a * Real.exp (∑ i, E₁ (a i)) ∂(Measure.pi fun _ : ι => μ)) *
        ∫ b, G' b * Real.exp (∑ i, E₂ (b i)) ∂(Measure.pi fun _ : ι => ν) := by
    rw [← integral_pi_prod_mul (ι := ι) μ ν (fun a => F' a * Real.exp (∑ i, E₁ (a i)))
      (fun b => G' b * Real.exp (∑ i, E₂ (b i)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    simp only [Finset.sum_add_distrib, Real.exp_add]
    ring
  have hden := key (fun _ => 1) (fun _ => 1)
  simp only [one_mul] at hden
  rw [key F G, hden, mul_div_mul_comm]

end

/-- In a replica average under a tilted product measure, integrate each scalar factor over the
second coordinate against its conditional tilted measure. The other observable depends only on
the first coordinates, whose new energy is the log of the fiber partition function.
The integrability assumptions are on the unnormalized density and the unnormalized numerator. -/
theorem integral_pi_tilted_prod_mul_prod_eq_integral_fst
    {A B R F : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype R]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure A} {ν : Measure B} [SigmaFinite μ] [SigmaFinite ν]
    {E : A × B → ℝ} (hE : Integrable (fun p => Real.exp (E p)) (μ.prod ν))
    {f : (R → A) → F} {g : R → A × B → ℝ}
    (hi : Integrable (fun σ : R → A × B =>
      (∏ r, (g r (σ r) * Real.exp (E (σ r)))) • f (fun r => (σ r).1))
      (Measure.pi fun _ : R => μ.prod ν)) :
    let Z (a : A) := ∫ b, Real.exp (E (a, b)) ∂ν
    let G (r : R) (a : A) := (∫ b, g r (a, b) * Real.exp (E (a, b)) ∂ν) / Z a
    (∫ σ, (∏ r, g r (σ r)) • f (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => (μ.prod ν).tilted E)) =
      ∫ a, (∏ r, G r (a r)) • f a ∂(Measure.pi fun _ : R =>
        μ.tilted (fun a => Real.log (Z a))) := by
  intro Z G
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  by_cases hν : ν = 0
  · subst ν
    rcases isEmpty_or_nonempty R with hR | hR
    · have hf : (fun σ : R → A × B => f (fun r => (σ r).1)) =
          fun _ => f (isEmptyElim : R → A) := by
        funext σ
        congr 1
        funext r
        exact isEmptyElim r
      have hf' : f = fun _ => f (isEmptyElim : R → A) := by
        funext a
        congr 1
        funext r
        exact isEmptyElim r
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
      rw [hf, hf']
      let c := f (isEmptyElim : R → A)
      change (∫ _ : R → A × B, c ∂(Measure.pi fun _ : R => (μ.prod 0).tilted E)) =
        ∫ _ : R → A, c ∂(Measure.pi fun _ : R => μ.tilted (fun a => Real.log (Z a)))
      simp only [integral_const, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty,
        measureReal_def, ENNReal.toReal_one, one_smul]
    · have hcard : Fintype.card R ≠ 0 := Fintype.card_ne_zero
      obtain ⟨r⟩ := hR
      have hπ : Measure.pi (fun _ : R => (0 : Measure (A × B))) = 0 := by
        apply Measure.measure_univ_eq_zero.mp
        rw [Measure.pi_univ]
        exact Finset.prod_eq_zero (Finset.mem_univ r) rfl
      rw [Measure.prod_zero, tilted_zero_measure, hπ, integral_zero_measure]
      have hg (r : R) (a : A) : G r a = 0 := by simp [G]
      simp [hg, hcard]
  have : NeZero ν := ⟨hν⟩
  have hZ : ∀ᵐ a ∂μ, 0 < Z a :=
    hE.prod_right_ae.mono fun a ha => integral_exp_pos ha
  have hden : (∫ a, Real.exp (Real.log (Z a)) ∂μ) = ∫ p, Real.exp (E p) ∂(μ.prod ν) := by
    rw [integral_congr_ae (hZ.mono fun a ha => Real.exp_log ha), integral_prod _ hE]
  simp only [pi_tilted_eq_tilted_pi, integral_tilted, div_eq_inv_mul, ← smul_smul, integral_smul]
  rw [integral_pi_exp_sum E, integral_pi_exp_sum (fun a => Real.log (Z a)), hden]
  congr 1
  let T := MeasurableEquiv.arrowProdEquivProdArrow A B R
  have hT : MeasurePreserving T (Measure.pi fun _ : R => μ.prod ν)
      ((Measure.pi fun _ : R => μ).prod (Measure.pi fun _ : R => ν)) :=
    measurePreserving_arrowProdEquivProdArrow A B R (fun _ => μ) (fun _ => ν)
  let Y (σ : R → A × B) :=
    (∏ r, (g r (σ r) * Real.exp (E (σ r)))) • f (fun r => (σ r).1)
  have hY : Integrable (Y ∘ T.symm)
      ((Measure.pi fun _ : R => μ).prod (Measure.pi fun _ : R => ν)) :=
    (hT.symm T).integrable_comp_of_integrable hi
  calc
    _ = ∫ σ, Y σ ∂(Measure.pi fun _ : R => μ.prod ν) := by
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      simp only [Y, smul_smul, Real.exp_sum, Finset.prod_mul_distrib, mul_comm]
    _ = ∫ a, (∏ r, (∫ b, g r (a r, b) * Real.exp (E (a r, b)) ∂ν)) • f a
        ∂(Measure.pi fun _ : R => μ) := by
      rw [← (hT.symm T).integral_comp' (g := Y)]
      change (∫ p, (Y ∘ T.symm) p ∂((Measure.pi fun _ : R => μ).prod
        (Measure.pi fun _ : R => ν))) = _
      rw [integral_prod _ hY]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      change (∫ b : R → B, (∏ r, (g r (a r, b r) * Real.exp (E (a r, b r)))) • f a
        ∂(Measure.pi fun _ : R => ν)) = _
      rw [integral_smul_const, integral_fintype_prod_eq_prod (μ := fun _ : R => ν)
        (fun r b => g r (a r, b) * Real.exp (E (a r, b)))]
    _ = _ := by
      have hZall : ∀ᵐ a ∂(Measure.pi fun _ : R => μ), ∀ r, 0 < Z (a r) :=
        ae_all_iff.2 fun r => (Measure.quasiMeasurePreserving_eval (fun _ : R => μ) r).ae hZ
      refine integral_congr_ae (hZall.mono fun a ha => ?_)
      dsimp only
      rw [smul_smul, Real.exp_sum, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [Real.exp_log (ha r), mul_comm (Z (a r))]
      exact (div_mul_cancel₀ _ (ha r).ne').symm

/-- **Two distinct replicas are independent.** -/
theorem integral_pi_mul_of_ne {X R : Type*} [MeasurableSpace X] [Fintype R] (ν : Measure X)
    [IsProbabilityMeasure ν] {i j : R} (hij : i ≠ j) {h h' : X → ℝ} (hh : Measurable h)
    (hh' : Measurable h') :
    ∫ τ : R → X, h (τ i) * h' (τ j) ∂(Measure.pi fun _ : R => ν) =
      (∫ x, h x ∂ν) * ∫ x, h' x ∂ν := by
  rw [integral_pi_pair_eq_prod ν hij (fun a b => h a * h' b)
    ((hh.comp measurable_fst).mul (hh'.comp measurable_snd)), integral_prod_mul]

end MeasureTheory
