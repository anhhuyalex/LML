/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FreshReplicas
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PiFinMul
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance
import Mathlib.MeasureTheory.Group.Convolution

/-!
# Replica averages on a product space factorize

Replicas of a configuration `(a, b) ∈ A × B` split into replicas of `a` and of `b`.

* `integral_pi_prod_smul`, `integral_pi_prod_mul`: for the product law, the average of
  `F(first coordinates) • G(second coordinates)` is the product of the two replica averages
  (`F` valued in an `RCLike` field, `G` in a normed space);
* `integral_pi_tilted_prod_add_mul`: if the energy is a sum `E₁(a) + E₂(b)`, the Gibbs replica
  average of such a product is the product of the replica averages of the two Gibbs laws
  (the base laws only need to be σ-finite, the observables are `RCLike`-valued);
* `integral_pi_tilted_prod_add_comp_fst`, `integral_pi_tilted_prod_add_snd_mul`,
  `integral_pi_tilted_prod_add_snd_mul_snd_mul`: when the tilted second factor is a probability
  law, observables of the second coordinates of one or two replicas factor out;
* `integral_pi_mul_of_ne_of_aestronglyMeasurable`, `integral_pi_mul_of_ne`: two distinct replicas
  of a probability law are independent.

These are the model-free steps behind the factorization (2.39) of Talagrand's Lemma 2.3.1.
-/

@[expose] public section

open MeasureTheory Filter

namespace MeasureTheory

section

variable {A B ι : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype ι]

/-- **Replicas of a product law**, for a scalar observable valued in an `RCLike` field acting on
an observable valued in a normed space. -/
theorem integral_pi_prod_smul {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedSpace ℝ E] (μ : Measure A) (ν : Measure B) [SigmaFinite μ] [SigmaFinite ν]
    (F : (ι → A) → 𝕜) (G : (ι → B) → E) :
    ∫ σ : ι → A × B, F (fun i => (σ i).1) • G (fun i => (σ i).2)
        ∂(Measure.pi fun _ : ι => μ.prod ν) =
      (∫ a, F a ∂(Measure.pi fun _ : ι => μ)) • ∫ b, G b ∂(Measure.pi fun _ : ι => ν) := by
  have h := (measurePreserving_arrowProdEquivProdArrow A B ι (fun _ => μ)
    (fun _ => ν)).integral_comp' (g := fun p => F p.1 • G p.2)
  rw [integral_prod_smul] at h
  exact h

/-- **Replicas of a product law.** The observables may take values in any `RCLike` field. -/
theorem integral_pi_prod_mul {𝕜 : Type*} [RCLike 𝕜] (μ : Measure A) (ν : Measure B)
    [SigmaFinite μ] [SigmaFinite ν] (F : (ι → A) → 𝕜) (G : (ι → B) → 𝕜) :
    ∫ σ : ι → A × B, F (fun i => (σ i).1) * G (fun i => (σ i).2)
        ∂(Measure.pi fun _ : ι => μ.prod ν) =
      (∫ a, F a ∂(Measure.pi fun _ : ι => μ)) * ∫ b, G b ∂(Measure.pi fun _ : ι => ν) :=
  integral_pi_prod_smul μ ν F G

/-- **Gibbs replicas of an additively split energy.** The observables may take values in any
`RCLike` field. -/
theorem integral_pi_tilted_prod_add_mul {𝕜 : Type*} [RCLike 𝕜] {μ : Measure A} {ν : Measure B}
    [SigmaFinite μ] [SigmaFinite ν] (E₁ : A → ℝ) (E₂ : B → ℝ) (F : (ι → A) → 𝕜)
    (G : (ι → B) → 𝕜) :
    ∫ σ : ι → A × B, F (fun i => (σ i).1) * G (fun i => (σ i).2)
        ∂(Measure.pi fun _ : ι => (μ.prod ν).tilted fun p => E₁ p.1 + E₂ p.2) =
      (∫ a, F a ∂(Measure.pi fun _ : ι => μ.tilted E₁)) *
        ∫ b, G b ∂(Measure.pi fun _ : ι => ν.tilted E₂) := by
  simp only [pi_tilted_eq_tilted_pi, integral_tilted_eq_inv_smul]
  have key (F' : (ι → A) → 𝕜) (G' : (ι → B) → 𝕜) :
      ∫ σ : ι → A × B, Real.exp (∑ i, (E₁ (σ i).1 + E₂ (σ i).2)) •
        (F' (fun i => (σ i).1) * G' (fun i => (σ i).2)) ∂(Measure.pi fun _ : ι => μ.prod ν) =
      (∫ a, Real.exp (∑ i, E₁ (a i)) • F' a ∂(Measure.pi fun _ : ι => μ)) *
        ∫ b, Real.exp (∑ i, E₂ (b i)) • G' b ∂(Measure.pi fun _ : ι => ν) := by
    rw [← integral_pi_prod_mul (ι := ι) μ ν (fun a => Real.exp (∑ i, E₁ (a i)) • F' a)
      (fun b => Real.exp (∑ i, E₂ (b i)) • G' b)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    simp only [Finset.sum_add_distrib, Real.exp_add, smul_mul_smul_comm]
  have hden : ∫ σ : ι → A × B, Real.exp (∑ i, (E₁ (σ i).1 + E₂ (σ i).2))
      ∂(Measure.pi fun _ : ι => μ.prod ν) =
      (∫ a, Real.exp (∑ i, E₁ (a i)) ∂(Measure.pi fun _ : ι => μ)) *
        ∫ b, Real.exp (∑ i, E₂ (b i)) ∂(Measure.pi fun _ : ι => ν) := by
    rw [← integral_pi_prod_mul (ι := ι) μ ν (fun a => Real.exp (∑ i, E₁ (a i)))
      (fun b => Real.exp (∑ i, E₂ (b i)))]
    simp only [Finset.sum_add_distrib, Real.exp_add]
  rw [key F G, hden, mul_inv, smul_mul_smul_comm]

end

/-- Regroup three independent blocks of disorder when part of the last block belongs with the
first one: apply measure-preserving maps to the second and third blocks and swap. -/
theorem measurePreserving_prodProd_split {Y G G' H Z H' : Type*} [MeasurableSpace Y]
    [MeasurableSpace G] [MeasurableSpace G'] [MeasurableSpace H] [MeasurableSpace Z]
    [MeasurableSpace H'] {μ : Measure Y} {ν : Measure G} {ν' : Measure G'} {τ : Measure H}
    {ζ : Measure Z} {τ' : Measure H'} [SFinite μ] [SFinite ν] [SFinite ν'] [SFinite τ]
    [SFinite ζ] [SFinite τ'] {f : G → G'} (hf : MeasurePreserving f ν ν') {k : H → Z × H'}
    (hk : MeasurePreserving k τ (ζ.prod τ')) :
    MeasurePreserving (fun d : Y × (G × H) => ((d.1, (k d.2.2).1), (f d.2.1, (k d.2.2).2)))
      (μ.prod (ν.prod τ)) ((μ.prod ζ).prod (ν'.prod τ')) := by
  have h1 := (MeasurePreserving.id μ).prod (hf.prod hk)
  have hswap : MeasurePreserving
      (fun p : G' × (Z × H') => (p.2.1, (p.1, p.2.2)))
      (ν'.prod (ζ.prod τ')) (ζ.prod (ν'.prod τ')) :=
    (measurePreserving_prodAssoc ζ ν' τ').comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id τ')).comp
        ((measurePreserving_prodAssoc ν' ζ τ').symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc μ ζ (ν'.prod τ')).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod hswap).comp h1)

/-- A random replica average factors when the disorder splits into two independent parts, the
state space is a product, and the energy is the sum of a function of the first part and first
coordinate and a function of the second part and second coordinate. The observables may take
values in any `RCLike` field. -/
theorem integral_integral_pi_tilted_eq_mul_of_measurePreserving
    {𝕜 Ω Z₁ Z₂ α β γ I : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [MeasurableSpace Z₁]
    [MeasurableSpace Z₂] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [Fintype I]
    (P : Measure Ω) (η₁ : Measure Z₁) (η₂ : Measure Z₂) [SFinite η₁] [SFinite η₂]
    {Φ : Ω → Z₁ × Z₂} (hΦ : MeasurePreserving Φ P (η₁.prod η₂))
    (μ : Measure α) (μ₁ : Measure β) (μ₂ : Measure γ) [SigmaFinite μ₁] [SigmaFinite μ₂]
    (e : α ≃ᵐ β × γ) (he : MeasurePreserving e μ (μ₁.prod μ₂))
    (E : Ω → α → ℝ) (E₁ : Z₁ → β → ℝ) (E₂ : Z₂ → γ → ℝ)
    (hE : ∀ ω x, E ω x = E₁ (Φ ω).1 (e x).1 + E₂ (Φ ω).2 (e x).2)
    (F : (I → β) → 𝕜) (G : (I → γ) → 𝕜)
    (hF : AEStronglyMeasurable
      (fun z => ∫ b, F b ∂(Measure.pi fun _ : I => μ₁.tilted (E₁ z))) η₁)
    (hG : AEStronglyMeasurable
      (fun z => ∫ c, G c ∂(Measure.pi fun _ : I => μ₂.tilted (E₂ z))) η₂) :
    (∫ ω, ∫ σ : I → α, F (fun i => (e (σ i)).1) * G (fun i => (e (σ i)).2)
      ∂(Measure.pi fun _ : I => μ.tilted (E ω)) ∂P) =
    (∫ z, ∫ b, F b ∂(Measure.pi fun _ : I => μ₁.tilted (E₁ z)) ∂η₁) *
      ∫ z, ∫ c, G c ∂(Measure.pi fun _ : I => μ₂.tilted (E₂ z)) ∂η₂ := by
  have h (ω : Ω) : (∫ σ : I → α, F (fun i => (e (σ i)).1) * G (fun i => (e (σ i)).2)
        ∂(Measure.pi fun _ : I => μ.tilted (E ω))) =
      (∫ b, F b ∂(Measure.pi fun _ : I => μ₁.tilted (E₁ (Φ ω).1))) *
        ∫ c, G c ∂(Measure.pi fun _ : I => μ₂.tilted (E₂ (Φ ω).2)) := by
    have hmap : (μ.tilted (E ω)).map e =
        (μ₁.prod μ₂).tilted fun p => E₁ (Φ ω).1 p.1 + E₂ (Φ ω).2 p.2 := by
      rw [map_tilted_measurableEquiv e he]
      congr 1
      funext p
      rw [Function.comp_apply, hE, e.apply_symm_apply]
    rw [← integral_pi_map_equiv (μ.tilted (E ω)) e
      (fun τ => F (fun i => (τ i).1) * G (fun i => (τ i).2)), hmap]
    exact integral_pi_tilted_prod_add_mul _ _ F G
  simp_rw [h]
  rw [← integral_prod_mul]
  exact hΦ.integral_comp_of_aestronglyMeasurable (hF.comp_fst.mul hG.comp_snd)

/-- An additively split replica average factors after averaging two independent disorder laws.
The second disorder variable can be sampled through a measure-preserving map. The observables
may take values in any `RCLike` field. -/
theorem integral_integral_integral_pi_tilted_prod_add_comp_mul
    {𝕜 Ω W Z α β I : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Z]
    [MeasurableSpace α] [MeasurableSpace β] [Fintype I] (P : Measure Ω)
    (μ : Measure α) [SigmaFinite μ] (ν : Measure β) [SigmaFinite ν]
    {γ : Measure W} {η : Measure Z} {g : W → Z} (hg : MeasurePreserving g γ η)
    (E : Ω → α → ℝ) (V : Z → β → ℝ) (F : (I → α) → 𝕜) (G : Z → (I → β) → 𝕜)
    (hG : AEStronglyMeasurable
      (fun z => ∫ b, G z b ∂(Measure.pi fun _ : I => ν.tilted (V z))) η) :
    (∫ ω, ∫ w, ∫ σ : I → α × β, F (fun i => (σ i).1) * G (g w) (fun i => (σ i).2)
      ∂(Measure.pi fun _ : I => (μ.prod ν).tilted (fun p => E ω p.1 + V (g w) p.2))
      ∂γ ∂P) =
    (∫ ω, ∫ a, F a ∂(Measure.pi fun _ : I => μ.tilted (E ω)) ∂P) *
      (∫ z, ∫ b, G z b ∂(Measure.pi fun _ : I => ν.tilted (V z)) ∂η) := by
  simp_rw [integral_pi_tilted_prod_add_mul, integral_const_mul]
  have hchange :
      (∫ w, ∫ b, G (g w) b ∂(Measure.pi fun _ : I => ν.tilted (V (g w))) ∂γ) =
      ∫ z, ∫ b, G z b ∂(Measure.pi fun _ : I => ν.tilted (V z)) ∂η :=
    hg.integral_comp_of_aestronglyMeasurable hG
  simp_rw [hchange, integral_mul_const]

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
    rcases isEmpty_or_nonempty R with hR | ⟨⟨r⟩⟩
    · rw [integral_unique, integral_unique]
      simp only [measureReal_def, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty,
        one_smul]
      exact congrArg (fun a => (1 : ENNReal).toReal • f a) (Subsingleton.elim _ _)
    · have hπ : Measure.pi (fun _ : R => (μ.prod (0 : Measure B)).tilted E) = 0 := by
        refine Measure.measure_univ_eq_zero.mp ?_
        rw [Measure.pi_univ]
        exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
      have hG (a : R → A) : ∏ r, G r (a r) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by simp [G])
      rw [hπ, integral_zero_measure]
      simp [hG]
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

/-- **Two distinct replicas are independent**, for almost everywhere strongly measurable
observables valued in an `RCLike` field. -/
theorem integral_pi_mul_of_ne_of_aestronglyMeasurable {𝕜 X R : Type*} [RCLike 𝕜]
    [MeasurableSpace X] [Fintype R] (ν : Measure X) [IsProbabilityMeasure ν] {i j : R}
    (hij : i ≠ j) {h h' : X → 𝕜} (hh : AEStronglyMeasurable h ν)
    (hh' : AEStronglyMeasurable h' ν) :
    ∫ τ : R → X, h (τ i) * h' (τ j) ∂(Measure.pi fun _ : R => ν) =
      (∫ x, h x ∂ν) * ∫ x, h' x ∂ν := by
  rw [(TauCeti.measurePreserving_eval_pair (fun _ : R => ν) hij).integral_comp_of_aestronglyMeasurable
    (g := fun p : X × X => h p.1 * h' p.2) (hh.comp_fst.mul hh'.comp_snd), integral_prod_mul]

/-- **Two distinct replicas are independent.** See
`integral_pi_mul_of_ne_of_aestronglyMeasurable` for `RCLike`-valued observables. -/
theorem integral_pi_mul_of_ne {X R : Type*} [MeasurableSpace X] [Fintype R] (ν : Measure X)
    [IsProbabilityMeasure ν] {i j : R} (hij : i ≠ j) {h h' : X → ℝ} (hh : Measurable h)
    (hh' : Measurable h') :
    ∫ τ : R → X, h (τ i) * h' (τ j) ∂(Measure.pi fun _ : R => ν) =
      (∫ x, h x ∂ν) * ∫ x, h' x ∂ν :=
  integral_pi_mul_of_ne_of_aestronglyMeasurable ν hij hh.aestronglyMeasurable
    hh'.aestronglyMeasurable

section TiltedProdSnd

variable {A B ι 𝕜 : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype ι] [RCLike 𝕜]
  {μ : Measure A} {ν : Measure B} [SigmaFinite μ] [SigmaFinite ν]

/-- If the tilted second factor is a probability law, a replica observable of the first coordinates
only sees the tilted first factor. -/
theorem integral_pi_tilted_prod_add_comp_fst (E₁ : A → ℝ) (E₂ : B → ℝ)
    [IsProbabilityMeasure (ν.tilted E₂)] (F : (ι → A) → 𝕜) :
    ∫ σ : ι → A × B, F (fun i => (σ i).1)
        ∂(Measure.pi fun _ : ι => (μ.prod ν).tilted fun p => E₁ p.1 + E₂ p.2) =
      ∫ a, F a ∂(Measure.pi fun _ : ι => μ.tilted E₁) := by
  simpa using integral_pi_tilted_prod_add_mul (μ := μ) (ν := ν) E₁ E₂ F (fun _ => (1 : 𝕜))

/-- For an additively split energy, the second coordinate of one replica factors out of a replica
average of an observable of the first coordinates. -/
theorem integral_pi_tilted_prod_add_snd_mul (E₁ : A → ℝ) (E₂ : B → ℝ)
    [IsProbabilityMeasure (ν.tilted E₂)] (i : ι) {h : B → 𝕜}
    (hh : AEStronglyMeasurable h (ν.tilted E₂)) (F : (ι → A) → 𝕜) :
    ∫ σ : ι → A × B, h (σ i).2 * F (fun i => (σ i).1)
        ∂(Measure.pi fun _ : ι => (μ.prod ν).tilted fun p => E₁ p.1 + E₂ p.2) =
      (∫ b, h b ∂(ν.tilted E₂)) * ∫ a, F a ∂(Measure.pi fun _ : ι => μ.tilted E₁) := by
  refine (integral_congr_ae (ae_of_all _ fun σ => mul_comm _ _)).trans ?_
  rw [integral_pi_tilted_prod_add_mul (μ := μ) (ν := ν) E₁ E₂ F (fun τ => h (τ i)),
    integral_comp_eval hh, mul_comm]

/-- For an additively split energy, the second coordinates of two distinct replicas factor out of
a replica average of an observable of the first coordinates, as independent factors. -/
theorem integral_pi_tilted_prod_add_snd_mul_snd_mul (E₁ : A → ℝ) (E₂ : B → ℝ)
    [IsProbabilityMeasure (ν.tilted E₂)] {i j : ι} (hij : i ≠ j) {h h' : B → 𝕜}
    (hh : AEStronglyMeasurable h (ν.tilted E₂)) (hh' : AEStronglyMeasurable h' (ν.tilted E₂))
    (F : (ι → A) → 𝕜) :
    ∫ σ : ι → A × B, h (σ i).2 * h' (σ j).2 * F (fun i => (σ i).1)
        ∂(Measure.pi fun _ : ι => (μ.prod ν).tilted fun p => E₁ p.1 + E₂ p.2) =
      (∫ b, h b ∂(ν.tilted E₂)) * (∫ b, h' b ∂(ν.tilted E₂)) *
        ∫ a, F a ∂(Measure.pi fun _ : ι => μ.tilted E₁) := by
  refine (integral_congr_ae (ae_of_all _ fun σ => mul_comm _ _)).trans ?_
  rw [integral_pi_tilted_prod_add_mul (μ := μ) (ν := ν) E₁ E₂ F (fun τ => h (τ i) * h' (τ j)),
    integral_pi_mul_of_ne_of_aestronglyMeasurable _ hij hh hh', mul_comm]

end TiltedProdSnd

/-- An integrable Boltzmann weight stays integrable after adding a correction bounded from above
which also depends on a second, finite, factor. -/
theorem _root_.MeasureTheory.Integrable.exp_comp_fst_add_of_le {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {μ : Measure A} {ν : Measure B} [IsFiniteMeasure ν]
    {E : A → ℝ} (hE : Integrable (fun a => Real.exp (E a)) μ) {V : A × B → ℝ}
    (hV : AEMeasurable V (μ.prod ν)) {U : ℝ} (hU : ∀ p, V p ≤ U) :
    Integrable (fun p => Real.exp (E p.1 + V p)) (μ.prod ν) := by
  refine ((hE.comp_fst ν).bdd_mul (c := Real.exp U) hV.exp.aestronglyMeasurable
    (ae_of_all _ fun p => ?_)).congr (ae_of_all _ fun p => ?_)
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (hU p)
  · change Real.exp (V p) * Real.exp (E p.1) = Real.exp (E p.1 + V p)
    rw [Real.exp_add, mul_comm]

/-- A bounded tilt correction and bounded replica marks preserve integrability
of the unnormalized replica numerator when adding a finite auxiliary law. -/
theorem integrable_prod_mul_exp_add_smul_of_integrable
    {A B R F : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype R]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure A} {ν : Measure B} [SigmaFinite μ] [IsFiniteMeasure ν]
    {E : A → ℝ} {V : A × B → ℝ} (hV : Measurable V) {U : ℝ} (hVU : ∀ p, V p ≤ U)
    {f : (R → A) → F} {g : R → A × B → ℝ}
    (hg : ∀ r, Measurable (g r)) {C : ℝ} (hgC : ∀ r p, |g r p| ≤ C)
    (hf : Integrable (fun a : R → A => (∏ r, Real.exp (E (a r))) • f a)
      (Measure.pi fun _ : R => μ)) :
    Integrable (fun σ : R → A × B =>
      (∏ r, g r (σ r) * Real.exp (E (σ r).1 + V (σ r))) • f (fun r => (σ r).1))
      (Measure.pi fun _ : R => μ.prod ν) := by
  let Y (a : R → A) := (∏ r, Real.exp (E (a r))) • f a
  let Z (σ : R → A × B) := ∏ r, g r (σ r) * Real.exp (V (σ r))
  let T := MeasurableEquiv.arrowProdEquivProdArrow A B R
  have hT : MeasurePreserving T (Measure.pi fun _ : R => μ.prod ν)
      ((Measure.pi fun _ : R => μ).prod (Measure.pi fun _ : R => ν)) :=
    measurePreserving_arrowProdEquivProdArrow A B R (fun _ => μ) (fun _ => ν)
  have hY : Integrable (fun σ : R → A × B => Y (fun r => (σ r).1))
      (Measure.pi fun _ : R => μ.prod ν) :=
    hT.integrable_comp_of_integrable (hf.comp_fst (Measure.pi fun _ : R => ν))
  have hZ : Measurable Z :=
    Finset.measurable_prod _ fun r _ =>
      ((hg r).comp (measurable_pi_apply r)).mul ((hV.comp (measurable_pi_apply r)).exp)
  have hB (σ : R → A × B) : ‖Z σ‖ ≤ (C * Real.exp U) ^ Fintype.card R := by
    change |∏ r, g r (σ r) * Real.exp (V (σ r))| ≤ (C * Real.exp U) ^ Fintype.card R
    rw [Finset.abs_prod, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun r _ => ?_
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hgC r _) (Real.exp_le_exp.2 (hVU _)) (Real.exp_pos _).le
      ((abs_nonneg (g r (σ r))).trans (hgC r (σ r)))
  refine (hY.bdd_smul _ hZ.aestronglyMeasurable (ae_of_all _ hB)).congr (ae_of_all _ fun σ => ?_)
  change Z σ • Y (fun r => (σ r).1) = _
  simp only [Z, Y, Real.exp_add, smul_smul, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun r _ => by ring

/-- The bounded correction case with the original energy taken out of every
conditional normalizer. -/
theorem integral_pi_tilted_prod_add_mul_prod_eq_integral_fst
    {A B R F : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype R]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure A} {ν : Measure B} [SigmaFinite μ] [IsFiniteMeasure ν] [NeZero ν]
    {E : A → ℝ} (hE : Integrable (fun a => Real.exp (E a)) μ)
    {V : A × B → ℝ} (hV : Measurable V) {U : ℝ} (hVU : ∀ p, V p ≤ U)
    {f : (R → A) → F} {g : R → A × B → ℝ}
    (hg : ∀ r, Measurable (g r)) {C : ℝ} (hgC : ∀ r p, |g r p| ≤ C)
    (hf : Integrable (fun a : R → A => (∏ r, Real.exp (E (a r))) • f a)
      (Measure.pi fun _ : R => μ)) :
    let W (a : A) := ∫ b, Real.exp (V (a, b)) ∂ν
    let G (r : R) (a : A) := (∫ b, g r (a, b) * Real.exp (V (a, b)) ∂ν) / W a
    (∫ σ, (∏ r, g r (σ r)) • f (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => (μ.prod ν).tilted (fun p => E p.1 + V p))) =
      ∫ a, (∏ r, G r (a r)) • f a ∂(Measure.pi fun _ : R =>
        μ.tilted (fun a => E a + Real.log (W a))) := by
  intro W G
  let E' (p : A × B) := E p.1 + V p
  have hE' : Integrable (fun p => Real.exp (E' p)) (μ.prod ν) :=
    hE.exp_comp_fst_add_of_le hV.aemeasurable hVU
  have hF := integral_pi_tilted_prod_mul_prod_eq_integral_fst hE'
    (integrable_prod_mul_exp_add_smul_of_integrable hV hVU hg hgC hf)
  dsimp only at hF
  have hW (a : A) : 0 < W a :=
    integral_exp_pos_of_ae_le (hV.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun b => hVU (a, b))
  have hZ (a : A) : (∫ b, Real.exp (E' (a, b)) ∂ν) = Real.exp (E a) * W a := by
    simp only [E', Real.exp_add, integral_const_mul, W]
  have hLog (a : A) : Real.log (∫ b, Real.exp (E' (a, b)) ∂ν) =
      E a + Real.log (W a) := by
    rw [hZ, Real.log_mul (Real.exp_pos _).ne' (hW a).ne', Real.log_exp]
  have hMark (r : R) (a : A) : (∫ b, g r (a, b) * Real.exp (E' (a, b)) ∂ν) /
      (∫ b, Real.exp (E' (a, b)) ∂ν) = G r a := by
    have he (b : B) : g r (a, b) * Real.exp (E' (a, b)) =
        Real.exp (E a) * (g r (a, b) * Real.exp (V (a, b))) := by
      simp only [E', Real.exp_add]; ring
    simp only [he, hZ, integral_const_mul, G, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  simpa only [hLog, hMark] using hF

/-- Split one independent thermal variable into a sum of two and integrate out the second,
including any bounded marks on the field. The two laws are arbitrary finite measures on a
measurable additive monoid; Gaussians are the instance `gaussianReal_conv_gaussianReal`. -/
theorem integral_pi_tilted_prod_conv_eq_integral_fst
    {A G R F : Type*} [MeasurableSpace A] [AddMonoid G] [MeasurableSpace G] [MeasurableAdd₂ G]
    [Fintype R] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure A} [SigmaFinite μ] (ν₁ ν₂ : Measure G) [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₂] [NeZero ν₂]
    {E : A → ℝ} (hE : Integrable (fun x => Real.exp (E x)) μ)
    {s : A → G} (hs : Measurable s) {u : G → ℝ} (hu : Measurable u) {U : ℝ}
    (hU : ∀ z, u z ≤ U)
    {f : (R → A) → F} (hf : StronglyMeasurable f)
    (hfi : Integrable (fun x : R → A => (∏ r, Real.exp (E (x r))) • f x)
      (Measure.pi fun _ : R => μ))
    {g : R → G → ℝ} (hg : ∀ r, Measurable (g r)) {C : ℝ} (hC : ∀ r z, |g r z| ≤ C) :
    (∫ σ : R → A × G, (∏ r, g r (s (σ r).1 + (σ r).2)) • f (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R =>
        (μ.prod (ν₁ ∗ ν₂)).tilted fun p => E p.1 + u (s p.1 + p.2))) =
    ∫ σ : R → A × G,
      (∏ r, (∫ η, g r (s (σ r).1 + (σ r).2 + η) *
          Real.exp (u (s (σ r).1 + (σ r).2 + η)) ∂ν₂) /
        ∫ η, Real.exp (u (s (σ r).1 + (σ r).2 + η)) ∂ν₂) • f (fun r => (σ r).1)
      ∂(Measure.pi fun _ : R => (μ.prod ν₁).tilted fun p =>
        E p.1 + Real.log (∫ η, Real.exp (u (s p.1 + p.2 + η)) ∂ν₂)) := by
  have hθ : Measurable fun p : A × G => s p.1 + p.2 :=
    (hs.comp measurable_fst).add measurable_snd
  have hT : Measurable fun p : (A × G) × G => (p.1.1, p.1.2 + p.2) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)
  have hmap : ((μ.prod ν₁).prod ν₂).map (fun p : (A × G) × G => (p.1.1, p.1.2 + p.2)) =
      μ.prod (ν₁ ∗ ν₂) := by
    have hB : Measurable (Prod.map (id : A → A) fun q : G × G => q.1 + q.2) :=
      measurable_id.prodMap (measurable_fst.add measurable_snd)
    change ((μ.prod ν₁).prod ν₂).map
      (Prod.map (id : A → A) (fun q : G × G => q.1 + q.2) ∘ MeasurableEquiv.prodAssoc) = _
    have hadd : Measurable fun q : G × G => q.1 + q.2 := measurable_add
    rw [← Measure.map_map hB MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod]
    refine (Measure.map_prod_map μ (ν₁.prod ν₂) measurable_id hadd).symm.trans ?_
    rw [Measure.map_id]
    rfl
  have he : AEMeasurable (fun p : A × G => E p.1 + u (s p.1 + p.2))
      (((μ.prod ν₁).prod ν₂).map fun p : (A × G) × G => (p.1.1, p.1.2 + p.2)) := by
    rw [hmap]
    exact (Real.aemeasurable_of_aemeasurable_exp hE.aemeasurable).comp_fst.add
      (hu.comp hθ).aemeasurable
  have hF : StronglyMeasurable fun σ : R → A × G =>
      (∏ r, g r (s (σ r).1 + (σ r).2)) • f (fun r => (σ r).1) :=
    (Finset.measurable_prod _ fun r _ =>
      (hg r).comp (hθ.comp (measurable_pi_apply r))).stronglyMeasurable.smul
      (hf.comp_measurable (Measurable.of_eval fun r =>
        measurable_fst.comp (measurable_pi_apply r)))
  have hI := integral_pi_tilted_comp_of_aemeasurable (R := R) hT.aemeasurable he
    hF.aestronglyMeasurable
  rw [hmap] at hI
  rw [← hI]
  have hp : Integrable (fun σ : R → A × G =>
      (∏ r, Real.exp (E (σ r).1)) • f (fun r => (σ r).1))
      (Measure.pi fun _ : R => μ.prod ν₁) :=
    (measurePreserving_arrowProdEquivProdArrow A G R (fun _ => μ)
      (fun _ => ν₁)).integrable_comp_of_integrable (hfi.comp_fst (Measure.pi fun _ : R => ν₁))
  have hV : Measurable fun p : (A × G) × G => u (s p.1.1 + p.1.2 + p.2) :=
    hu.comp ((hθ.comp measurable_fst).add measurable_snd)
  have hM := integral_pi_tilted_prod_add_mul_prod_eq_integral_fst
    (μ := μ.prod ν₁) (ν := ν₂) (E := fun a : A × G => E a.1) (hE.comp_fst ν₁)
    (V := fun p : (A × G) × G => u (s p.1.1 + p.1.2 + p.2)) hV (U := U) (fun _ => hU _)
    (f := fun a : R → A × G => f fun r => (a r).1)
    (g := fun r (p : (A × G) × G) => g r (s p.1.1 + p.1.2 + p.2))
    (fun r => (hg r).comp ((hθ.comp measurable_fst).add measurable_snd)) (C := C)
    (fun r _ => hC r _) hp
  have hfun : (fun p : (A × G) × G => E p.1.1 + u (s p.1.1 + (p.1.2 + p.2))) =
      fun p => E p.1.1 + u (s p.1.1 + p.1.2 + p.2) :=
    funext fun p => by rw [add_assoc]
  have hobs : (fun σ : R → (A × G) × G =>
      (∏ r, g r (s (σ r).1.1 + ((σ r).1.2 + (σ r).2))) • f (fun r => (σ r).1.1)) =
      fun σ => (∏ r, g r (s (σ r).1.1 + (σ r).1.2 + (σ r).2)) • f (fun r => (σ r).1.1) :=
    funext fun σ => by simp only [add_assoc]
  exact (congrArg₂ (fun (F' : (R → (A × G) × G) → F) (e' : (A × G) × G → ℝ) =>
    ∫ σ, F' σ ∂(Measure.pi fun _ : R => ((μ.prod ν₁).prod ν₂).tilted e')) hobs hfun).trans hM

end MeasureTheory
