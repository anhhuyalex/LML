/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.BoundedTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IteratedBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPerturbation
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProdFactorization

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
      ∫ x : A × B, H z₁ x.1 z₂ x.2
        ∂((μ.prod ν).tilted fun p => E₁ z₁ p.1 + E₂ z₂ p.2) =
      ∫ b, K' z₁ z₂ b ∂(ν.tilted (E₂ z₂)) := by
    rw [← Measure.tilted_prod_tilted, integral_prod_symm]
    · simp only [hK']
    · have := hpa z₁
      have := hpb z₂
      exact integrable_of_measurable_bound (M := C)
        (hH.comp (by fun_prop : Measurable fun x : A × B => ((z₁, x.1), (z₂, x.2))))
        fun x => hC _ _ _ _
  simp_rw [hinner]
  obtain ⟨J, hJ⟩ : ∃ J : Z₁ → Z₂ → ℝ, ∀ z₁ z₂, J z₁ z₂ = ∫ b, K' z₁ z₂ b ∂(ν.tilted (E₂ z₂)) :=
    ⟨_, fun _ _ => rfl⟩
  have hJm : Measurable fun p : Z₁ × Z₂ => J p.1 p.2 := by
    have h := measurable_integral_tilted_dep (μ := ν)
      (e := fun (p : Z₁ × Z₂) (b : B) => E₂ p.2 b)
      (Y := fun (p : Z₁ × Z₂) (b : B) => K' p.1 p.2 b)
      (hE₂.comp (by fun_prop : Measurable fun q : (Z₁ × Z₂) × B => (q.1.2, q.2)))
      (hK'm.comp (by fun_prop : Measurable fun q : (Z₁ × Z₂) × B => (q.1.1, q.1.2, q.2)))
    simpa only [hJ] using h
  have hJb (z₁ z₂) : |J z₁ z₂| ≤ C := by
    rw [hJ]
    have := hpb z₂
    exact abs_integral_le_of_forall_abs_le _ fun b => hK'b _ _ _
  have hJi : Integrable (fun p : Z₁ × Z₂ => J p.1 p.2) (η₁.prod η₂) :=
    integrable_of_measurable_bound hJm fun p => hJb _ _
  simp_rw [← hJ]
  rw [integral_prod _ hJi, integral_integral_swap hJi]
  have hz₂ (z₂ : Z₂) : ∫ z₁, J z₁ z₂ ∂η₁ ≤ K := by
    have := hpb z₂
    have hi : Integrable (fun p : Z₁ × B => K' p.1 z₂ p.2) (η₁.prod (ν.tilted (E₂ z₂))) :=
      integrable_of_measurable_bound (M := C)
        (hK'm.comp (by fun_prop : Measurable fun p : Z₁ × B => (p.1, z₂, p.2)))
        fun p => hK'b _ _ _
    have e : ∫ z₁, J z₁ z₂ ∂η₁ =
        ∫ b, ∫ z₁, K' z₁ z₂ b ∂η₁ ∂(ν.tilted (E₂ z₂)) := by
      simp_rw [hJ]
      exact integral_integral_swap hi
    rw [e]
    have hle : ∀ b, ∫ z₁, K' z₁ z₂ b ∂η₁ ≤ K := fun b => by
      simp_rw [hK']
      exact hK z₂ b
    calc _ ≤ ∫ b, K ∂(ν.tilted (E₂ z₂)) := by
          exact integral_mono hi.integral_prod_right (integrable_const _) hle
      _ = K := by simp
  calc _ ≤ ∫ z₂, K ∂η₂ := integral_mono hJi.integral_prod_right (integrable_const _) hz₂
    _ = K := by simp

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
  have hxm (z : Z₁ × Z₂) : Measurable fun p : A × B => E₁ z.1 p.1 + E₂ z.2 p.2 :=
    (hE₁.comp (by fun_prop : Measurable fun p : A × B => (z.1, p.1))).add
      (hE₂.comp (by fun_prop : Measurable fun p : A × B => (z.2, p.2)))
  have hprob (z : Z₁ × Z₂) :
      IsProbabilityMeasure ((μ.prod ν).tilted fun p => E₁ z.1 p.1 + E₂ z.2 p.2) :=
    isProbabilityMeasure_tilted_of_ae_le (C := S₁ + S₂) (hxm z).aemeasurable
      (ae_of_all _ fun p => (le_abs_self _).trans
        ((abs_add_le _ _).trans (add_le_add (hE₁b _ _) (hE₂b _ _))))
  have hδm (z : Z₁ × Z₂) : Measurable fun p : A × B => δ z.1 z.2 p.1 p.2 :=
    hδ.comp (by fun_prop : Measurable fun p : A × B => (z, p))
  -- the perturbed Gibbs law as a tilt of the unperturbed one
  have htilt (z : Z₁ × Z₂) : (μ.prod ν).tilted
      (fun p => E₁ z.1 p.1 + E₂ z.2 p.2 + δ z.1 z.2 p.1 p.2) =
      ((μ.prod ν).tilted fun p => E₁ z.1 p.1 + E₂ z.2 p.2).tilted
        (fun p => δ z.1 z.2 p.1 p.2) := by
    rw [tilted_tilted (integrable_exp_of_ae_le (C := S₁ + S₂) (hxm z).aemeasurable
      (ae_of_all _ fun p => (le_abs_self _).trans
        ((abs_add_le _ _).trans (add_le_add (hE₁b _ _) (hE₂b _ _)))))]
    rfl
  obtain ⟨Q, hQ⟩ : ∃ Q : Z₁ × Z₂ → ℝ, ∀ z : Z₁ × Z₂, Q z = ∫ σ : I → A × B, G z.2 (fun i => (σ i).2)
      ∂(Measure.pi fun _ : I => (μ.prod ν).tilted
        fun p => E₁ z.1 p.1 + E₂ z.2 p.2 + δ z.1 z.2 p.1 p.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : Z₁ × Z₂ → ℝ, ∀ z : Z₁ × Z₂,
      Q' z = ∫ σ : I → A × B, G z.2 (fun i => (σ i).2)
      ∂(Measure.pi fun _ : I => (μ.prod ν).tilted
        fun p => E₁ z.1 p.1 + E₂ z.2 p.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨Q'', hQ''⟩ : ∃ Q'' : Z₂ → ℝ, ∀ z₂ : Z₂, Q'' z₂ =
      ∫ τ, G z₂ τ ∂(Measure.pi fun _ : I => ν.tilted (E₂ z₂)) := ⟨_, fun _ => rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Z₁ × Z₂ → ℝ, ∀ z : Z₁ × Z₂, m z = ∫ x : A × B, δ z.1 z.2 x.1 x.2 ^ 2
      ∂((μ.prod ν).tilted fun p => E₁ z.1 p.1 + E₂ z.2 p.2) := ⟨_, fun _ => rfl⟩
  have hGm : Measurable fun p : (Z₁ × Z₂) × (I → A × B) => G p.1.2 (fun i => (p.2 i).2) :=
    hG.comp (f := fun p : (Z₁ × Z₂) × (I → A × B) => (p.1.2, fun i => (p.2 i).2)) (by fun_prop)
  have hQm : Measurable Q := by
    have h := measurable_integral_pi_tilted (μ := μ.prod ν) (ι := I)
      (G := fun (z : Z₁ × Z₂) (σ : I → A × B) => G z.2 (fun i => (σ i).2))
      (E := fun (z : Z₁ × Z₂) (x : A × B) => E₁ z.1 x.1 + E₂ z.2 x.2 + δ z.1 z.2 x.1 x.2)
      (((hE₁.comp (by fun_prop : Measurable fun q : (Z₁ × Z₂) × (A × B) => (q.1.1, q.2.1))).add
        (hE₂.comp (by fun_prop : Measurable fun q : (Z₁ × Z₂) × (A × B) => (q.1.2, q.2.2)))).add
        hδ) hGm
    rw [show Q = _ from funext hQ]
    exact h
  have hQ'm : Measurable Q' := by
    have h := measurable_integral_pi_tilted (μ := μ.prod ν) (ι := I)
      (G := fun (z : Z₁ × Z₂) (σ : I → A × B) => G z.2 (fun i => (σ i).2))
      (E := fun (z : Z₁ × Z₂) (x : A × B) => E₁ z.1 x.1 + E₂ z.2 x.2)
      ((hE₁.comp (by fun_prop : Measurable fun q : (Z₁ × Z₂) × (A × B) => (q.1.1, q.2.1))).add
        (hE₂.comp (by fun_prop : Measurable fun q : (Z₁ × Z₂) × (A × B) => (q.1.2, q.2.2)))) hGm
    rw [show Q' = _ from funext hQ']
    exact h
  have hmm : Measurable m := by
    have h := measurable_integral_tilted_dep (μ := μ.prod ν)
      (e := fun (z : Z₁ × Z₂) (x : A × B) => E₁ z.1 x.1 + E₂ z.2 x.2)
      (Y := fun (z : Z₁ × Z₂) (x : A × B) => δ z.1 z.2 x.1 x.2 ^ 2)
      ((hE₁.comp (by fun_prop : Measurable fun q : (Z₁ × Z₂) × (A × B) => (q.1.1, q.2.1))).add
        (hE₂.comp (by fun_prop : Measurable fun q : (Z₁ × Z₂) × (A × B) => (q.1.2, q.2.2))))
      (hδ.pow_const 2)
    rw [show m = _ from funext hm]
    exact h
  have hQ''m : Measurable Q'' := by
    have h := measurable_integral_pi_tilted (μ := ν) (ι := I) (E := E₂) hE₂ hG
    rw [show Q'' = _ from funext hQ'']
    exact h
  -- pointwise comparison
  have hpw (z : Z₁ × Z₂) : |Q z - Q' z| ≤ Real.exp (2 * ((Fintype.card I : ℝ) * S)) *
      ((l * Aobs ^ 2 + l⁻¹ * ((Fintype.card I : ℝ) ^ 2 * m z)) / 2) := by
    have := hprob z
    rw [hQ, hQ', htilt z]
    exact abs_integral_pi_tilted_sub_le ((μ.prod ν).tilted fun p => E₁ z.1 p.1 + E₂ z.2 p.2)
      (hδm z) (fun x => hδb _ _ _ _) (F := fun σ : I → A × B => G z.2 (fun i => (σ i).2))
      (hGm.comp (measurable_const.prodMk measurable_id)) (fun σ => hGb _ _) hl |>.trans_eq (by
        rw [hm])
  have hfac (z : Z₁ × Z₂) : Q' z = Q'' z.2 := by
    rw [hQ', hQ'']
    have h := integral_pi_tilted_prod_add_mul (ι := I) (μ := μ) (ν := ν) (E₁ z.1) (E₂ z.2)
      (fun _ => (1 : ℝ)) (G z.2)
    simp only [one_mul] at h
    rw [h]
    have : IsProbabilityMeasure (μ.tilted (E₁ z.1)) :=
      isProbabilityMeasure_tilted_of_ae_le (C := S₁) (hE₁.comp (measurable_const.prodMk
        measurable_id)).aemeasurable (ae_of_all _ fun a => (le_abs_self _).trans (hE₁b _ a))
    simp
  have hQb (z : Z₁ × Z₂) : |Q z| ≤ Aobs := by
    have := hprob z
    rw [hQ, htilt z]
    have : IsProbabilityMeasure (((μ.prod ν).tilted fun p => E₁ z.1 p.1 + E₂ z.2 p.2).tilted
        fun p => δ z.1 z.2 p.1 p.2) := by
      rw [← htilt z]
      exact isProbabilityMeasure_tilted_of_ae_le (C := S₁ + S₂ + S)
        ((hxm z).add (hδm z)).aemeasurable (ae_of_all _ fun p => (le_abs_self _).trans
          ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add (hE₁b _ _) (hE₂b _ _))) (hδb _ _ _ _))))
    exact abs_integral_le_of_forall_abs_le _ fun σ => hGb _ _
  have hQ'b (z : Z₁ × Z₂) : |Q' z| ≤ Aobs := by
    have := hprob z
    rw [hQ']
    exact abs_integral_le_of_forall_abs_le _ fun σ => hGb _ _
  have hmb (z : Z₁ × Z₂) : |m z| ≤ S ^ 2 := by
    have := hprob z
    rw [hm]
    exact abs_integral_le_of_forall_abs_le _ fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hδb _ _ _ _) 2
  have hQi : Integrable Q (η₁.prod η₂) := integrable_of_measurable_bound hQm hQb
  have hQ'i : Integrable Q' (η₁.prod η₂) := integrable_of_measurable_bound hQ'm hQ'b
  have hmi : Integrable m (η₁.prod η₂) := integrable_of_measurable_bound hmm hmb
  have h2 : ∫ z, Q' z ∂(η₁.prod η₂) = ∫ z₂, Q'' z₂ ∂η₂ := by
    simp_rw [hfac]
    exact (measurePreserving_snd (μ := η₁) (ν := η₂)).integral_comp_of_aestronglyMeasurable
      (g := Q'') hQ''m.aestronglyMeasurable
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = Real.exp (2 * ((Fintype.card I : ℝ) * S)) *
      (l * Aobs ^ 2 / 2) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = Real.exp (2 * ((Fintype.card I : ℝ) * S)) *
      (l⁻¹ * (Fintype.card I : ℝ) ^ 2 / 2) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hg (z : Z₁ × Z₂) : Real.exp (2 * ((Fintype.card I : ℝ) * S)) *
      ((l * Aobs ^ 2 + l⁻¹ * ((Fintype.card I : ℝ) ^ 2 * m z)) / 2) = c₀ + c₁ * m z := by
    rw [hc₀, hc₁]; ring
  have hmK : ∫ z, m z ∂(η₁.prod η₂) ≤ Kδ := by
    simp_rw [hm]; exact hKδ
  simp only [← hQ, ← hQ'']
  rw [← h2, ← integral_sub hQi hQ'i]
  calc _ ≤ ∫ z, |Q z - Q' z| ∂(η₁.prod η₂) := abs_integral_le_integral_abs
    _ ≤ ∫ z, (c₀ + c₁ * m z) ∂(η₁.prod η₂) :=
        integral_mono (hQi.sub hQ'i).abs ((integrable_const c₀).add (hmi.const_mul c₁))
          fun z => (hpw z).trans_eq (hg z)
    _ = c₀ + c₁ * ∫ z, m z ∂(η₁.prod η₂) := by
        rw [integral_add (integrable_const c₀) (hmi.const_mul c₁), integral_const_mul]; simp
    _ ≤ c₀ + c₁ * Kδ := by gcongr
    _ = _ := by rw [hc₀, hc₁]; ring

end Swap

end MeasureTheory
