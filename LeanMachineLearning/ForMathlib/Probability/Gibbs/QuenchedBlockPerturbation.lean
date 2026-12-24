/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPerturbation
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SingleReplica

/-!
# Quenched averages over two independent blocks of a split energy

For disorders `z₁, z₂` and configurations `a, b` of two blocks, drawn from the Gibbs law of the
energy `E₁ z₁ a + E₂ z₂ b`, the two blocks are independent. This file bounds quenched averages
for such a pair of blocks.

* `MeasureTheory.integral_integral_tilted_prod_le`: if the average over the first block is at
  most `K` for every configuration of the second block, so is the average over both blocks.
* `MeasureTheory.abs_integral_integral_pi_tilted_prod_add_sub_le`: replica averages of a
  second-block observable under a bounded perturbation `δ` of the split energy are within an
  explicit multiple of `(l + l⁻¹ ∫ δ²)` of the unperturbed value, where the unperturbed average
  is the one for the second block alone.
-/

@[expose] public section

open MeasureTheory

namespace MeasureTheory

section Swap

variable {Z₁ Z₂ A B : Type*} [MeasurableSpace Z₁] [MeasurableSpace Z₂] [MeasurableSpace A]
  [MeasurableSpace B] {η₁ : Measure Z₁} {η₂ : Measure Z₂} {μ : Measure A} {ν : Measure B}
  [IsProbabilityMeasure η₁] [IsProbabilityMeasure η₂] [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {E₁ : Z₁ → A → ℝ} {E₂ : Z₂ → B → ℝ}

/-- A bounded quenched average over two independent blocks is at most `K` if, for each fixed
configuration `(z₂, b)` of the second block, the quenched average over the first block is at most
`K`. The blocks `(z₁, a)` and `(z₂, b)` are independent: `z₁, z₂` are independent disorder
variables and `a, b` are drawn from the Gibbs laws with the energies `E₁ z₁` and `E₂ z₂`. -/
theorem integral_integral_tilted_prod_le {S₁ S₂ C K : ℝ}
    (hE₁ : Measurable fun p : Z₁ × A => E₁ p.1 p.2) (hE₁b : ∀ z a, |E₁ z a| ≤ S₁)
    (hE₂ : Measurable fun p : Z₂ × B => E₂ p.1 p.2) (hE₂b : ∀ z b, |E₂ z b| ≤ S₂)
    {H : Z₁ → A → Z₂ → B → ℝ}
    (hH : Measurable fun x : (Z₁ × A) × (Z₂ × B) => H x.1.1 x.1.2 x.2.1 x.2.2)
    (hC : ∀ z₁ a z₂ b, |H z₁ a z₂ b| ≤ C)
    (hK : ∀ z₂ b, ∫ z₁, ∫ a, H z₁ a z₂ b ∂(μ.tilted (E₁ z₁)) ∂η₁ ≤ K) :
    ∫ z : Z₁ × Z₂, ∫ x : A × B, H z.1 x.1 z.2 x.2
        ∂((μ.prod ν).tilted fun p => E₁ z.1 p.1 + E₂ z.2 p.2) ∂(η₁.prod η₂) ≤ K := by
  have hpa (z : Z₁) : IsProbabilityMeasure (μ.tilted (E₁ z)) :=
    isProbabilityMeasure_tilted_of_ae_le (C := S₁) (hE₁.comp (measurable_const.prodMk
      measurable_id)).aemeasurable (ae_of_all _ fun a => (le_abs_self _).trans (hE₁b z a))
  have hpb (z : Z₂) : IsProbabilityMeasure (ν.tilted (E₂ z)) :=
    isProbabilityMeasure_tilted_of_ae_le (C := S₂) (hE₂.comp (measurable_const.prodMk
      measurable_id)).aemeasurable (ae_of_all _ fun a => (le_abs_self _).trans (hE₂b z a))
  obtain ⟨K', hK'⟩ : ∃ K' : Z₁ → Z₂ → B → ℝ, ∀ z₁ z₂ b,
      K' z₁ z₂ b = ∫ a, H z₁ a z₂ b ∂(μ.tilted (E₁ z₁)) := ⟨_, fun _ _ _ => rfl⟩
  have hK'm : Measurable fun p : (Z₁ × Z₂ × B) => K' p.1 p.2.1 p.2.2 := by
    have h := measurable_integral_tilted_dep (μ := μ)
      (e := fun (p : Z₁ × Z₂ × B) (a : A) => E₁ p.1 a)
      (Y := fun (p : Z₁ × Z₂ × B) (a : A) => H p.1 a p.2.1 p.2.2)
      (hE₁.comp (by fun_prop : Measurable fun q : (Z₁ × Z₂ × B) × A => (q.1.1, q.2)))
      (hH.comp (by fun_prop : Measurable fun q : (Z₁ × Z₂ × B) × A =>
        ((q.1.1, q.2), (q.1.2.1, q.1.2.2))))
    simpa only [hK'] using h
  have hK'b (z₁ z₂ b) : |K' z₁ z₂ b| ≤ C := by
    rw [hK']
    have := hpa z₁
    exact abs_integral_le_of_forall_abs_le _ fun a => hC _ _ _ _
  -- the inner average over the product of the two Gibbs laws, in terms of `K'`
  have hinner (z₁ : Z₁) (z₂ : Z₂) :
      ∫ x : A × B, H z₁ x.1 z₂ x.2 ∂((μ.prod ν).tilted fun p => E₁ z₁ p.1 + E₂ z₂ p.2) =
        ∫ b, K' z₁ z₂ b ∂(ν.tilted (E₂ z₂)) := by
    have := hpa z₁
    have := hpb z₂
    rw [← Measure.tilted_prod_tilted, integral_prod_symm]
    · simp only [hK']
    · exact integrable_of_measurable_bound (M := C)
        (hH.comp (by fun_prop : Measurable fun x : A × B => ((z₁, x.1), (z₂, x.2))))
        fun x => hC _ _ _ _
  have hJi : Integrable (fun p : Z₁ × Z₂ => ∫ b, K' p.1 p.2 b ∂(ν.tilted (E₂ p.2)))
      (η₁.prod η₂) :=
    integrable_integral_tilted_of_abs_le (E := fun (p : Z₁ × Z₂) (b : B) => E₂ p.2 b)
      (Y := fun (p : Z₁ × Z₂) (b : B) => K' p.1 p.2 b)
      (hE₂.comp (by fun_prop : Measurable fun q : (Z₁ × Z₂) × B => (q.1.2, q.2)))
      (hK'm.comp (by fun_prop : Measurable fun q : (Z₁ × Z₂) × B => (q.1.1, q.1.2, q.2)))
      fun p b => hK'b _ _ _
  simp_rw [hinner]
  rw [integral_prod _ hJi, integral_integral_swap hJi]
  refine (integral_mono hJi.integral_prod_right (integrable_const K) fun z₂ => ?_).trans_eq
    (by simp)
  have := hpb z₂
  have hi : Integrable (fun p : Z₁ × B => K' p.1 z₂ p.2) (η₁.prod (ν.tilted (E₂ z₂))) :=
    integrable_of_measurable_bound (M := C)
      (hK'm.comp (by fun_prop : Measurable fun p : Z₁ × B => (p.1, z₂, p.2))) fun p => hK'b _ _ _
  refine (integral_integral_swap hi).trans_le ((integral_mono hi.integral_prod_right
    (integrable_const K) fun b => ?_).trans_eq (by simp))
  simpa only [hK'] using hK z₂ b

omit [IsProbabilityMeasure ν] in
/-- For a split energy the replica average of an observable of the second block is its average for
the energy of the second block. -/
private theorem integral_pi_tilted_prod_add_comp_snd [SigmaFinite ν] {I : Type*} [Fintype I]
    {e₁ : A → ℝ} (he₁ : Measurable e₁) {S₁ : ℝ} (he₁b : ∀ a, |e₁ a| ≤ S₁) (e₂ : B → ℝ)
    (g : (I → B) → ℝ) :
    ∫ σ : I → A × B, g (fun i => (σ i).2)
        ∂(Measure.pi fun _ : I => (μ.prod ν).tilted fun p => e₁ p.1 + e₂ p.2) =
      ∫ τ, g τ ∂(Measure.pi fun _ : I => ν.tilted e₂) := by
  have : IsProbabilityMeasure (μ.tilted e₁) := isProbabilityMeasure_tilted_of_ae_le (C := S₁)
    he₁.aemeasurable (ae_of_all _ fun a => (le_abs_self _).trans (he₁b a))
  simpa using integral_pi_tilted_prod_add_mul (ι := I) (μ := μ) (ν := ν) e₁ e₂ (fun _ => (1 : ℝ)) g

/-- **Quenched replica averages under a bounded perturbation of a split energy.** The energy is
`E₁ z₁ a + E₂ z₂ b + δ z₁ z₂ a b` with `|δ| ≤ S`; an observable `G z₂ (b-replicas)` bounded by
`Aobs` that sees only the second block has a quenched `I`-replica average within
`e^{2 |I| S} (l Aobs² + l⁻¹ |I|² Kδ) / 2` (any `l > 0`) of its average for the unperturbed
product energy `E₂ z₂`, where `Kδ` bounds the quenched second moment of `δ` for the unperturbed
energy `E₁ z₁ a + E₂ z₂ b`. -/
theorem abs_integral_integral_pi_tilted_prod_add_sub_le {I : Type*} [Fintype I]
    {S₁ S₂ S Aobs Kδ l : ℝ} (hl : 0 < l)
    (hE₁ : Measurable fun p : Z₁ × A => E₁ p.1 p.2) (hE₁b : ∀ z a, |E₁ z a| ≤ S₁)
    (hE₂ : Measurable fun p : Z₂ × B => E₂ p.1 p.2) (hE₂b : ∀ z b, |E₂ z b| ≤ S₂)
    {δ : Z₁ → Z₂ → A → B → ℝ}
    (hδ : Measurable fun x : (Z₁ × Z₂) × (A × B) => δ x.1.1 x.1.2 x.2.1 x.2.2)
    (hδb : ∀ z₁ z₂ a b, |δ z₁ z₂ a b| ≤ S)
    {G : Z₂ → (I → B) → ℝ} (hG : Measurable fun p : Z₂ × (I → B) => G p.1 p.2)
    (hGb : ∀ z₂ τ, |G z₂ τ| ≤ Aobs)
    (hKδ : ∫ z : Z₁ × Z₂, ∫ x : A × B, δ z.1 z.2 x.1 x.2 ^ 2
      ∂((μ.prod ν).tilted fun p => E₁ z.1 p.1 + E₂ z.2 p.2) ∂(η₁.prod η₂) ≤ Kδ) :
    |∫ z : Z₁ × Z₂, ∫ σ : I → A × B, G z.2 (fun i => (σ i).2)
        ∂(Measure.pi fun _ : I => (μ.prod ν).tilted
          fun p => E₁ z.1 p.1 + E₂ z.2 p.2 + δ z.1 z.2 p.1 p.2) ∂(η₁.prod η₂) -
      ∫ z₂, ∫ τ, G z₂ τ ∂(Measure.pi fun _ : I => ν.tilted (E₂ z₂)) ∂η₂| ≤
      Real.exp (2 * ((Fintype.card I : ℝ) * S)) *
        ((l * Aobs ^ 2 + l⁻¹ * ((Fintype.card I : ℝ) ^ 2 * Kδ)) / 2) := by
  have hEm : Measurable fun q : (Z₁ × Z₂) × (A × B) => E₁ q.1.1 q.2.1 + E₂ q.1.2 q.2.2 :=
    (hE₁.comp (by fun_prop : Measurable fun q : (Z₁ × Z₂) × (A × B) => (q.1.1, q.2.1))).add
      (hE₂.comp (by fun_prop : Measurable fun q : (Z₁ × Z₂) × (A × B) => (q.1.2, q.2.2)))
  have hGm : Measurable fun p : (Z₁ × Z₂) × (I → A × B) => G p.1.2 (fun i => (p.2 i).2) :=
    hG.comp (f := fun p : (Z₁ × Z₂) × (I → A × B) => (p.1.2, fun i => (p.2 i).2)) (by fun_prop)
  have hexp (z : Z₁ × Z₂) :
      Integrable (fun p : A × B => Real.exp (E₁ z.1 p.1 + E₂ z.2 p.2)) (μ.prod ν) :=
    integrable_exp_of_ae_le (C := S₁ + S₂) (hEm.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun p => (le_abs_self _).trans
        ((abs_add_le _ _).trans (add_le_add (hE₁b _ _) (hE₂b _ _))))
  -- the perturbed Gibbs law is a tilt of the unperturbed one
  have hpw (z : Z₁ × Z₂) :
      |∫ σ : I → A × B, G z.2 (fun i => (σ i).2) ∂(Measure.pi fun _ : I => (μ.prod ν).tilted
          fun p => E₁ z.1 p.1 + E₂ z.2 p.2 + δ z.1 z.2 p.1 p.2) -
        ∫ σ : I → A × B, G z.2 (fun i => (σ i).2) ∂(Measure.pi fun _ : I => (μ.prod ν).tilted
          fun p => E₁ z.1 p.1 + E₂ z.2 p.2)| ≤
      Real.exp (2 * ((Fintype.card I : ℝ) * S)) * ((l * Aobs ^ 2 + l⁻¹ *
        ((Fintype.card I : ℝ) ^ 2 * ∫ x : A × B, δ z.1 z.2 x.1 x.2 ^ 2
          ∂((μ.prod ν).tilted fun p => E₁ z.1 p.1 + E₂ z.2 p.2))) / 2) := by
    have := isProbabilityMeasure_tilted (hexp z)
    have h := abs_integral_pi_tilted_sub_le
      ((μ.prod ν).tilted fun p => E₁ z.1 p.1 + E₂ z.2 p.2)
      (hδ.comp (measurable_prodMk_left (x := z))) (fun x => hδb _ _ _ _)
      (hGm.comp (measurable_prodMk_left (x := z))) (fun σ => hGb _ _) hl
    rwa [tilted_tilted (hexp z)] at h
  -- without the perturbation the first block integrates out
  have hfac (z : Z₁ × Z₂) := integral_pi_tilted_prod_add_comp_snd (μ := μ) (ν := ν)
    (e₁ := E₁ z.1) (hE₁.comp measurable_prodMk_left) (hE₁b _) (E₂ z.2) (G z.2)
  have hQi := integrable_integral_pi_tilted (μ := μ.prod ν) (P := η₁.prod η₂)
    (E := fun z x => E₁ z.1 x.1 + E₂ z.2 x.2 + δ z.1 z.2 x.1 x.2)
    (G := fun z σ => G z.2 fun i => (σ i).2) (hEm.add hδ) hGm fun z σ => hGb _ _
  have hQ'i := integrable_integral_pi_tilted (μ := μ.prod ν) (P := η₁.prod η₂)
    (E := fun z x => E₁ z.1 x.1 + E₂ z.2 x.2)
    (G := fun z σ => G z.2 fun i => (σ i).2) hEm hGm fun z σ => hGb _ _
  have hmi := integrable_integral_tilted_of_abs_le (μ := μ.prod ν) (P := η₁.prod η₂)
    (E := fun z x => E₁ z.1 x.1 + E₂ z.2 x.2) (Y := fun z x => δ z.1 z.2 x.1 x.2 ^ 2)
    hEm (hδ.pow_const 2) (M := S ^ 2) fun z x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hδb _ _ _ _) 2
  have h2 := integral_fun_snd (μ := η₁) (ν := η₂)
    fun z₂ => ∫ τ, G z₂ τ ∂(Measure.pi fun _ : I => ν.tilted (E₂ z₂))
  rw [probReal_univ, one_smul] at h2
  simp_rw [← h2, ← hfac]
  rw [← integral_sub hQi hQ'i]
  refine (abs_integral_le_integral_abs.trans (integral_mono (hQi.sub hQ'i).abs
    ((((integrable_const _).add ((hmi.const_mul _).const_mul _)).div_const 2).const_mul _)
    hpw)).trans ?_
  simp only [integral_const_mul, integral_div, integral_const, probReal_univ, one_smul,
    integral_add' (integrable_const _) ((hmi.const_mul _).const_mul _)]
  gcongr

end Swap

end MeasureTheory
