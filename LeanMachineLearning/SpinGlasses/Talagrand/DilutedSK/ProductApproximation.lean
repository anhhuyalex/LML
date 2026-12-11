/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.RatioBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaGibbsRatio
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.PureStateTheorem

/-!
# The diluted SK model: one site at a time (the step (6.45) of Proposition 6.2.7)
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

universe u

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]

theorem DilutedPropertyC.integral_abs_replica_ratio_sub_le {p : ℕ} {θ : T → (Fin p → X) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {η : Measure X} [IsProbabilityMeasure η] {N : ℕ}
    {γ₀ B B' : ℝ} (h : DilutedPropertyC.{u, u} p θ ν η N γ₀ B B')
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    {ι : Type u} [Fintype ι] [LinearOrder ι] (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) {K S : Finset ι} (hSK : S ⊆ K) {i : ι}
    (hi : i ∈ K) (hiS : i ∉ S) (a₀ : ι) {f f' : (ι → X) → ℝ} (hfm : Measurable f)
    (hf'm : Measurable f') {M : ℝ} (hfb : ∀ ρ, f ρ ≤ M) (hf0 : ∀ ρ, 0 ≤ f ρ)
    (hf' : ∀ ρ, |f' ρ| ≤ f ρ) (hfK : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f ρ = f ρ')
    (hf'K : ∀ ρ ρ', (∀ j ∈ K, ρ j = ρ' j) → f' ρ = f' ρ') {Q : ℝ} (hQ : 0 ≤ Q)
    (hstep : ∀ ρ ρ', (∀ j, j ≠ i → ρ j = ρ' j) →
      |f' ρ - f' ρ'| ≤ Q * f ρ ∧ |f ρ - f ρ'| ≤ Q * f ρ) :
    ∫ ω, |(∫ τ : ι → ι → X, f' (fun j => if j ∈ S then τ j j else τ a₀ j)
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : ι → ι → X, f (fun j => if j ∈ S then τ j j else τ a₀ j)
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, f' (fun j => if j ∈ insert i S then τ j j else τ a₀ j)
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : ι → ι → X, f (fun j => if j ∈ insert i S then τ j j else τ a₀ j)
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))|
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      2 * (K.card * B + B') * Q / N := by
  have hθm' : ∀ t, Measurable (θ t) := fun t => hθm.comp (measurable_const.prodMk measurable_id)
  -- the configuration seen by `f`: sites of `S` read their own replica, the others replica `a₀`
  let gs : Finset ι → (ι → ι → X) → ι → X := fun S σ j => if j ∈ S then σ j j else σ j a₀
  have hgsm : ∀ S, Measurable (gs S) := fun S => measurable_pi_iff.2 fun j => by
    by_cases hj : j ∈ S
    · simp only [gs, hj, ite_true]
      fun_prop
    · simp only [gs, hj, ite_false]
      fun_prop
  have hT1 : ∀ σ : ι → ι → X,
      gs S (Function.update σ i (σ i ∘ Equiv.swap a₀ i)) = gs (insert i S) σ := fun σ => by
    funext j
    by_cases hji : j = i
    · subst hji
      simp [gs, hiS]
    · simp [gs, hji]
  have hT2 : ∀ σ : ι → ι → X,
      gs (insert i S) (Function.update σ i (σ i ∘ Equiv.swap a₀ i)) = gs S σ := fun σ => by
    funext j
    by_cases hji : j = i
    · subst hji
      simp [gs, hiS]
    · simp [gs, hji]
  have hgs_eq : ∀ σ : ι → ι → X, ∀ j, j ≠ i → gs S σ j = gs (insert i S) σ j := fun σ j hj => by
    simp [gs, hj]
  have hgsK : ∀ S', S' ⊆ K → ∀ σ σ' : ι → ι → X, (∀ j ∈ K, σ j = σ' j) →
      ∀ j ∈ K, gs S' σ j = gs S' σ' j := fun S' _ σ σ' h j hj => by
    simp only [gs, h j hj]
  obtain ⟨hMf, hMf'⟩ : (∀ ρ, |f ρ| ≤ M) ∧ ∀ ρ, |f' ρ| ≤ M :=
    ⟨fun ρ => by rw [abs_of_nonneg (hf0 ρ)]; exact hfb ρ,
      fun ρ => (hf' ρ).trans (hfb ρ)⟩
  let eb : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → (ι → ι → X) → ℝ := fun ω σ =>
    exp (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) fun j => σ j l)
  let Num : ({I : Finset ι // I.card = p} → ℕ × (ℕ → T)) → ((ι → ι → X) → ℝ) → ℝ :=
    fun ω F => ∫ σ, F σ * eb ω σ ∂Measure.pi fun _ : ι => Measure.pi fun _ : ι => η
  have hint : ∀ (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (F : (ι → ι → X) → ℝ),
      Measurable F → (∃ C, ∀ σ, |F σ| ≤ C) →
      Integrable (fun σ => F σ * eb ω σ) (Measure.pi fun _ : ι => Measure.pi fun _ : ι => η) :=
    fun ω F hF ⟨C, hC⟩ => integrable_mul_exp_sum_dilutedEnergy p hθm' hθ _ _ _
      hF.aestronglyMeasurable (y := id) measurable_id hC
  have key : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      |(∫ τ : ι → ι → X, f' (fun j => if j ∈ S then τ j j else τ a₀ j)
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : ι → ι → X, f (fun j => if j ∈ S then τ j j else τ a₀ j)
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        (∫ τ : ι → ι → X, f' (fun j => if j ∈ insert i S then τ j j else τ a₀ j)
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
          (∫ τ : ι → ι → X, f (fun j => if j ∈ insert i S then τ j j else τ a₀ j)
            ∂Measure.pi fun _ : ι => (Measure.pi fun _ : ι => η).tilted
              (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)))| ≤
      |Num ω (fun σ => f' (gs S σ) - f' (gs (insert i S) σ)) / Num ω (fun σ => f (gs S σ))| +
      |Num ω (fun σ => f (gs S σ) - f (gs (insert i S) σ)) / Num ω (fun σ => f (gs S σ))| := by
    intro ω
    have hEm := measurable_dilutedEnergy p hθm' (fun I => (ω I).1) (fun I => (ω I).2)
    have hEbd : ∀ ρ : ι → X, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2) ρ ≤
        ∑ I, ∑ k ∈ range (ω I).1, Sθ ((ω I).2 k) := fun ρ =>
      le_of_abs_le (abs_dilutedEnergy_le p θ _ _ hθ univ ρ)
    have hZ := (integral_exp_pos_of_ae_le hEm.aemeasurable (ae_of_all _ hEbd)
      (μ := Measure.pi fun _ : ι => η)).ne'
    rw [integral_pi_tilted_div_eq_integral_pi_pi_mul_exp_sum _ hZ,
      integral_pi_tilted_div_eq_integral_pi_pi_mul_exp_sum _ hZ]
    have hiF : ∀ S' : Finset ι, Integrable (fun σ => f (gs S' σ) * eb ω σ)
        (Measure.pi fun _ : ι => Measure.pi fun _ : ι => η) := fun S' =>
      hint ω _ (hfm.comp (hgsm S')) ⟨M, fun σ => hMf _⟩
    have hiF' : ∀ S' : Finset ι, Integrable (fun σ => f' (gs S' σ) * eb ω σ)
        (Measure.pi fun _ : ι => Measure.pi fun _ : ι => η) := fun S' =>
      hint ω _ (hf'm.comp (hgsm S')) ⟨M, fun σ => hMf' _⟩
    have hb : 0 ≤ Num ω (fun σ => f (gs S σ)) :=
      integral_nonneg fun σ => mul_nonneg (hf0 _) (exp_pos _).le
    have hcd : |Num ω (fun σ => f' (gs (insert i S) σ))| ≤
        Num ω (fun σ => f (gs (insert i S) σ)) := by
      have := norm_integral_le_of_norm_le (hiF (insert i S)) (ae_of_all _ fun σ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hf' _) (exp_pos _).le)
      simpa only [Real.norm_eq_abs] using this
    have hdb : Num ω (fun σ => f (gs (insert i S) σ)) ≤ (1 + Q) * Num ω (fun σ => f (gs S σ)) := by
      change ∫ σ, f (gs (insert i S) σ) * eb ω σ ∂_ ≤ (1 + Q) * ∫ σ, f (gs S σ) * eb ω σ ∂_
      rw [← integral_const_mul]
      refine integral_mono (hiF _) ((hiF S).const_mul _) fun σ => ?_
      have := (hstep _ _ (hgs_eq σ)).2
      rw [abs_le] at this
      dsimp only
      nlinarith [exp_pos (∑ l, dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)
        fun j => σ j l)]
    have h0 : Num ω (fun σ => f (gs S σ)) = 0 → Num ω (fun σ => f (gs (insert i S) σ)) = 0 :=
      fun h0 => le_antisymm (by simpa [h0] using hdb)
        (integral_nonneg fun σ => mul_nonneg (hf0 _) (exp_pos _).le)
    have hA : Num ω (fun σ => f' (gs S σ) - f' (gs (insert i S) σ)) =
        Num ω (fun σ => f' (gs S σ)) - Num ω (fun σ => f' (gs (insert i S) σ)) := by
      change ∫ σ, (f' (gs S σ) - f' (gs (insert i S) σ)) * eb ω σ ∂_ = _
      simp_rw [sub_mul]
      exact integral_sub (hiF' _) (hiF' _)
    have hB : Num ω (fun σ => f (gs S σ) - f (gs (insert i S) σ)) =
        Num ω (fun σ => f (gs S σ)) - Num ω (fun σ => f (gs (insert i S) σ)) := by
      change ∫ σ, (f (gs S σ) - f (gs (insert i S) σ)) * eb ω σ ∂_ = _
      simp_rw [sub_mul]
      exact integral_sub (hiF _) (hiF _)
    rw [hA, hB, ← abs_neg, neg_sub]
    exact abs_div_sub_div_le_abs_div_add_abs_div hb hcd h0

end SpinGlasses
