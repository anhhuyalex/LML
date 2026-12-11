/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ClauseMagnetizationComparison
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricPressure
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedUniformPi
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegralBounds
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MulExpMoment

/-!
# Lemma 6.4.12: the derivative of the free energy against the replica-symmetric pressure term

The derivative `p_N'(γ)` (Lemma 6.4.11, `hasDerivAt_dilutedPressure`) is within `K / N` of
`(1 / p) E log ⟨exp θ(σ_1, …, σ_p)⟩_X`, with `X` i.i.d. of law `μ_γ`, given Theorem 6.4.1 for `p`
sites (`hcost`) and Property `C` (Theorem 6.2.2): for each clause and each parameter `x` the Gibbs
average of `exp θ_x` on the clause is compared with its value for independent spins of means
`μ_γ` (`ClauseMagnetizationComparison`), and the bound is integrated against `ν`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {q : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]

/-- **The mean of `log ⟨exp θ_x⟩_y` over `y ~ μ^{⊗p}` is an integrable function of the mark `x`**
(for a law `μ` concentrated on `[-1, 1]`, it is bounded by `S_θ(x)`). -/
theorem integrable_integral_log_average_hypercube {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} (hθm' : ∀ s, Measurable fun x => θ x s) {Sθ : T → ℝ}
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (hSint : Integrable Sθ ν) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) :
    Integrable (fun x => ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
      (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
        ∂Measure.pi (fun _ : Fin (q + 1) => μ)) ν := by
  classical
  have hbox : ∀ᵐ y ∂(Measure.pi fun _ : Fin (q + 1) => μ), ∀ ℓ, |y ℓ| ≤ 1 := by
    rw [ae_all_iff]
    intro i
    have : ∀ᵐ x ∂μ, |x| ≤ 1 :=
      (ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ)).mono fun x hx => abs_le.2 hx
    exact (measurePreserving_eval (fun _ : Fin (q + 1) => μ) i).quasiMeasurePreserving.ae
      (p := fun x : ℝ => |x| ≤ 1) this
  set Gj : (Fin (q + 1) → ℝ) × T → ℝ := fun z => log (∑ s : Fin (q + 1) → ℤˣ,
    (∏ ℓ, (1 + z.1 ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ z.2 s)) with hGj
  have hGjm : Measurable Gj := by
    refine Real.measurable_log.comp (Finset.measurable_sum _ fun s _ => ?_)
    exact (Finset.measurable_prod _ fun ℓ _ => (measurable_const.add
      (((measurable_pi_apply ℓ).comp measurable_fst).mul measurable_const)).div_const _).mul
      (Real.measurable_exp.comp ((hθm' s).comp measurable_snd))
  set B : T → ℝ := fun x => ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
    (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
      ∂Measure.pi (fun _ : Fin (q + 1) => μ) with hB
  have hBm : Measurable B := (hGjm.stronglyMeasurable.integral_prod_left').measurable
  have hBb : ∀ x, |B x| ≤ Sθ x := fun x => by
    have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin (q + 1) => μ)
      (f := fun y => Gj (y, x)) (C := Sθ x) (hbox.mono fun y hy => by
        rw [Real.norm_eq_abs]
        obtain ⟨h1, h2⟩ := sum_prod_mul_mem_Icc (x := y) hy (g := fun s => exp (θ x s))
          (m := exp (-Sθ x)) (M := exp (Sθ x))
          (fun s => Real.exp_le_exp.2 (by linarith [(abs_le.1 (hθ x s)).1]))
          (fun s => Real.exp_le_exp.2 (by linarith [(abs_le.1 (hθ x s)).2]))
        rw [abs_le]
        constructor
        · have := Real.log_le_log (exp_pos _) h1
          rw [Real.log_exp] at this; simpa [hGj] using this
        · have := Real.log_le_log ((exp_pos _).trans_le h1) h2
          rw [Real.log_exp] at this; simpa [hGj] using this)
    simpa [Real.norm_eq_abs] using this
  exact Integrable.mono' hSint hBm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hBb x)

/-- **(6.113) for one clause, integrated over the mark.** Under Property `C(N, γ₀, K₀, K₀)` and a
bound `c₀` for the `ℓ¹` transport cost of the magnetizations on every set of `p = q + 1` sites,
`|E_ω ∫ log ⟨exp θ_x(σ_I)⟩ dν(x) - ∫ ∫ log ⟨exp θ_x⟩_y dμ^{⊗p}(y) dν(x)|
  ≤ (2 p (p + 1) K₀ / N + 2 c₀) ∫ e^{2 S_θ} dν`. -/
theorem abs_integral_integral_log_clause_sub_le [Nonempty ι] {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ} {γ₀ K₀ : ℝ}
    (h : DilutedPropertyC.{0, 0} (q + 1) θ ν (uniformOn (Set.univ : Set ℤˣ)) N γ₀ K₀ K₀)
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hSm : Measurable Sθ) (hE : Integrable (fun t => exp (2 * Sθ t)) ν)
    (hN : Fintype.card ι = N) (lam : ℝ≥0) (hlam : (lam : ℝ) * (N - 1).choose q ≤ γ₀)
    (I : {I : Finset ι // I.card = q + 1}) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) {c₀ : ℝ}
    (hc : ∀ e : Fin (q + 1) ↪ ι,
      (transportCost (fun x y : ι → ℝ => ∑ i ∈ Finset.univ.map e, edist (x i) (y i))
        (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ)).toReal ≤ c₀) :
    |∫ ω, ∫ x, log (∑ σ : ι → ℤˣ,
          (exp (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2) σ) /
            ∑ σ', exp (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2) σ')) *
          exp (θ x (σ ∘ I.1.orderEmbOfFin I.2))) ∂ν
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) -
      ∫ x, ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
        (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
          ∂Measure.pi (fun _ : Fin (q + 1) => μ) ∂ν| ≤
      (2 * (q + 1) * (q + 2) * K₀ / N + 2 * c₀) * ∫ x, exp (2 * Sθ x) ∂ν := by
  classical
  set e : Fin (q + 1) ↪ ι := (I.1.orderEmbOfFin I.2).toEmbedding with he
  have hθm' : ∀ s, Measurable fun x => θ x s := fun s => hθm.comp measurable_prodMk_right
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  set P : Measure ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) :=
    Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) with hPdef
  have hPprob : IsProbabilityMeasure P := by rw [hPdef]; infer_instance
  set H : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) → (ι → ℤˣ) → ℝ := fun ω σ =>
    dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2) σ with hH
  have hHm : ∀ σ, Measurable fun ω => H ω σ := fun σ =>
    measurable_dilutedEnergy_disorder θ hθm' σ
  set Fj : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) × T → ℝ := fun z =>
    log (∑ σ : ι → ℤˣ, (exp (H z.1 σ) / ∑ σ', exp (H z.1 σ')) * exp (θ z.2 (σ ∘ e))) with hFj
  -- the log of the Gibbs average of `exp θ_x(σ_e)`, as an integral against the Gibbs measure
  have hconv : ∀ ω x, ∑ σ : ι → ℤˣ, (exp (H ω σ) / ∑ σ', exp (H ω σ')) * exp (θ x (σ ∘ e)) =
      ∫ ρ, exp (θ x (fun ℓ => ρ (e ℓ))) ∂(Measure.pi fun _ : ι =>
        uniformOn (Set.univ : Set ℤˣ)).tilted (H ω) := fun ω x =>
    (integral_tilted_pi_uniformOn_eq_sum (H ω) (fun ρ => exp (θ x (fun ℓ => ρ (e ℓ)))) ).symm
  have hGp : ∀ ω, IsProbabilityMeasure ((Measure.pi fun _ : ι =>
      uniformOn (Set.univ : Set ℤˣ)).tilted (H ω)) := fun ω =>
    isProbabilityMeasure_tilted Integrable.of_finite
  have hbd : ∀ z, |Fj z| ≤ Sθ z.2 := fun z => by
    have := hGp z.1
    rw [hFj]; simp only
    rw [hconv]
    exact abs_log_integral_le_of_bounds (fun ρ => Real.exp_le_exp.2 (by
      linarith [(abs_le.1 (hθ z.2 (fun ℓ => ρ (e ℓ)))).1])) (fun ρ => Real.exp_le_exp.2
      (by linarith [(abs_le.1 (hθ z.2 (fun ℓ => ρ (e ℓ)))).2])) Integrable.of_finite
  have hSint : Integrable Sθ ν := by
    refine hE.mono' hSm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hS0 x)]
    have h1 := Real.add_one_le_exp (2 * Sθ x)
    linarith [hS0 x]
  have hFjm : Measurable Fj := by
    refine Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ => ?_)
    refine Measurable.mul ?_ (Real.measurable_exp.comp ?_)
    · exact (Real.measurable_exp.comp ((hHm σ).comp measurable_fst)).div
        (Finset.measurable_sum _ fun σ' _ =>
          Real.measurable_exp.comp ((hHm σ').comp measurable_fst))
    · exact (hθm' (σ ∘ e)).comp measurable_snd
  have hFjint : Integrable Fj (P.prod ν) :=
    Integrable.mono' ((measurePreserving_snd (μ := P) (ν := ν)).integrable_comp_of_integrable
      hSint) hFjm.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]; exact hbd z)
  set A : T → ℝ := fun x => ∫ ω, Fj (ω, x) ∂P with hA
  set B : T → ℝ := fun x => ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
    (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
      ∂Measure.pi (fun _ : Fin (q + 1) => μ) with hB
  change |(∫ ω, ∫ x, Fj (ω, x) ∂ν ∂P) - ∫ x, B x ∂ν| ≤ _
  rw [integral_integral_swap (f := fun ω x => Fj (ω, x)) hFjint]
  have hlam' : (lam : ℝ) * (N - 1).choose q ≤ γ₀ := hlam
  have hpt : ∀ x, |A x - B x| ≤ (2 * (q + 1) * (q + 2) * K₀ / N + 2 * c₀) * exp (2 * Sθ x) := by
    intro x
    have hg0 : ∀ s : Fin (q + 1) → ℤˣ, exp (-Sθ x) ≤ exp (θ x s) := fun s =>
      Real.exp_le_exp.2 (by linarith [(abs_le.1 (hθ x s)).1])
    have hgS : ∀ s : Fin (q + 1) → ℤˣ, exp (θ x s) ≤ exp (Sθ x) := fun s =>
      Real.exp_le_exp.2 (by linarith [(abs_le.1 (hθ x s)).2])
    have := abs_integral_log_clause_gibbs_sub_le h hθm hθ hN lam hlam' e hg0 hgS hμ (hc e)
    have hA' : A x = ∫ ω, log (∫ ρ, exp (θ x fun ℓ => ρ (e ℓ)) ∂(Measure.pi fun _ : ι =>
        uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy (q + 1) θ (fun I => (ω I).1)
          (fun I => (ω I).2))) ∂P := by
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [hFj, hconv]
      rfl
    rw [hA']
    refine this.trans (le_of_eq ?_)
    ring
  have hAm : Measurable A := (hFjm.stronglyMeasurable.integral_prod_left').measurable
  have hAb : ∀ x, |A x| ≤ Sθ x := fun x => by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => Fj (ω, x))
      (C := Sθ x) (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbd (ω, x))
    simpa [Real.norm_eq_abs] using this
  have hBint : Integrable B ν := integrable_integral_log_average_hypercube hθm' hθ hSint hμ
  have hAint : Integrable A ν := Integrable.mono' hSint hAm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hAb x)
  rw [← integral_sub hAint hBint]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ x, |A x - B x| ∂ν ≤ ∫ x, (2 * (q + 1) * (q + 2) * K₀ / N + 2 * c₀) * exp (2 * Sθ x) ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hE.const_mul _)
          (ae_of_all _ hpt)
    _ = _ := integral_const_mul _ _

/-- **Lemma 6.4.12 (6.112), clause form, given Theorem 6.4.1 for `p` sites.** Under (6.62)
(`16 γ₀ p E S e^{4S} ≤ 1`), `γ ≤ γ₀`, a fixed point `μ` of `T_γ` on `[-1, 1]` and Theorem 6.4.1 for
`k = p` sites in the form `replicaSymmetricCost ≤ K₁ / N` (`hcost`, (6.65) with the constant of
(6.67)), the free energy `p_N` of the `N`-site system is differentiable at `γ` and
`|p_N'(γ) - (1/p) ∫ ∫ log ⟨exp θ_x⟩_y dμ^{⊗p}(y) dν(x)| ≤
 (2 p (p + 1) K₀ + 2 K₁) ∫ e^{2 S_θ} dν / (p N)`, with the `K₀` of Theorem 6.2.2. -/
theorem exists_hasDerivAt_dilutedPressure_sub_le {θ : T → (Fin (q + 1) → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] (hθm : Measurable (Function.uncurry θ))
    {Sθ : T → ℝ} (hSm : Measurable Sθ) (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hU : Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν) {γ₀ : ℝ}
    (h610 : 16 * γ₀ * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1)
    (hqN : q + 1 ≤ Fintype.card ι) {γ : ℝ≥0} (hγ0 : 0 < γ) (hγ : (γ : ℝ) ≤ γ₀)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1)
    (hfix : dilutedFieldOperator θ ν γ μ = μ) {K₁ : ℝ}
    (hcost : replicaSymmetricCost θ ν γ (Fintype.card ι) (q + 1) ≤ K₁ / Fintype.card ι) :
    ∃ d : ℝ, HasDerivAt (dilutedPressure ι (q + 1) θ ν) d γ ∧
      |d - ((q + 1 : ℕ) : ℝ)⁻¹ * ∫ x, ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
          (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
            ∂Measure.pi (fun _ : Fin (q + 1) => μ) ∂ν| ≤
        ((q + 1 : ℕ) : ℝ)⁻¹ * ((2 * (q + 1) * (q + 2) *
          max 1 (4 * (q + 1 : ℕ) * γ₀ * ((q + 1 : ℕ) * (1 + γ₀) + 1)) + 2 * K₁) *
          ∫ x, exp (2 * Sθ x) ∂ν) / Fintype.card ι := by
  classical
  have hNpos : 0 < Fintype.card ι := by omega
  have : Nonempty ι := Fintype.card_pos_iff.1 hNpos
  have hθm' : ∀ s, Measurable fun x => θ x s := fun s => hθm.comp measurable_prodMk_right
  have hS0 : ∀ x, 0 ≤ Sθ x := fun x => (abs_nonneg _).trans (hθ x fun _ => 1)
  have hE4 : Integrable (fun t => exp (4 * Sθ t)) ν :=
    integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable (ae_of_all _ hS0) 4 hU
  have hE : Integrable (fun t => exp (2 * Sθ t)) ν :=
    hE4.mono' (Real.measurable_exp.comp (hSm.const_mul 2)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact Real.exp_le_exp.2 (by linarith [hS0 x]))
  have hSint : Integrable Sθ ν := by
    refine hE.mono' hSm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hS0 x)]
    have h1 := Real.add_one_le_exp (2 * Sθ x)
    linarith [hS0 x]
  set C : ℝ := (((Fintype.card ι - 1).choose q : ℕ) : ℝ) with hC
  have hCpos : 0 < C := by
    rw [hC]; exact_mod_cast Nat.choose_pos (by omega)
  set lam : ℝ≥0 := ((γ : ℝ) / C).toNNReal with hlamdef
  have hlamC : (lam : ℝ) * C = γ := by
    rw [hlamdef, Real.coe_toNNReal _ (by positivity)]
    field_simp
  have hlam : (lam : ℝ) * (Fintype.card ι - 1).choose q = γ := hlamC
  have hlam' : (lam : ℝ) * (Fintype.card ι - 1).choose q ≤ γ₀ := hlam.trans_le hγ
  have hPC := dilutedPropertyC_of_sixteen_mul_le_one.{0, 0} (q + 1) hθm hSm hθ ν hU
    (uniformOn (Set.univ : Set ℤˣ)) h610 (Fintype.card ι)
  have hder := hasDerivAt_dilutedPressure (ι := ι) (θ := θ) (by omega) hqN ν Sθ hSint hθ hθm'
    (γ := (γ : ℝ)) (by exact_mod_cast hγ0)
  refine ⟨_, hder, ?_⟩
  have hc : ∀ e : Fin (q + 1) ↪ ι,
      (transportCost (fun x y : ι → ℝ => ∑ i ∈ Finset.univ.map e, edist (x i) (y i))
        (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ)).toReal ≤
        K₁ / Fintype.card ι := fun e =>
    (toReal_transportCost_le_replicaSymmetricCost hθm rfl hlam
      (by simp : (Finset.univ.map e).card ≤ q + 1) hμ hfix).trans hcost
  have hB1 := fun I : {I : Finset ι // I.card = q + 1} =>
    abs_integral_integral_log_clause_sub_le hPC hθm hθ hSm hE rfl lam hlam' I hμ (hc ·)
  have hcard : (Fintype.card {I : Finset ι // I.card = q + 1} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (by rw [Fintype.card_finset_len]; exact (Nat.choose_pos hqN).ne')
  have hp0 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  set H : ℝ := ∫ x, ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
    (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * exp (θ x s))
      ∂Measure.pi (fun _ : Fin (q + 1) => μ) ∂ν with hHdef
  rw [show ((q + 1 : ℕ) : ℝ)⁻¹ * H = ((q + 1 : ℕ) : ℝ)⁻¹ *
      (Fintype.card {I : Finset ι // I.card = q + 1} : ℝ)⁻¹ *
      ∑ _I : {I : Finset ι // I.card = q + 1}, H by
    rw [sum_const, nsmul_eq_mul, card_univ, mul_assoc, inv_mul_cancel_left₀ hcard],
    ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity :
      0 < ((q + 1 : ℕ) : ℝ)⁻¹ * (Fintype.card {I : Finset ι // I.card = q + 1} : ℝ)⁻¹)]
  have hbd := fun I : {I : Finset ι // I.card = q + 1} => hB1 I
  calc ((q + 1 : ℕ) : ℝ)⁻¹ * (Fintype.card {I : Finset ι // I.card = q + 1} : ℝ)⁻¹ *
        |∑ I : {I : Finset ι // I.card = q + 1}, (∫ ω, ∫ x, log (∑ σ : ι → ℤˣ,
          (exp (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2) σ) /
            ∑ σ', exp (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2) σ')) *
          exp (θ x (σ ∘ I.1.orderEmbOfFin I.2))) ∂ν
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) - H)|
      ≤ ((q + 1 : ℕ) : ℝ)⁻¹ * (Fintype.card {I : Finset ι // I.card = q + 1} : ℝ)⁻¹ *
        ∑ I : {I : Finset ι // I.card = q + 1}, ((2 * (q + 1) * (q + 2) *
          max 1 (4 * (q + 1 : ℕ) * γ₀ * ((q + 1 : ℕ) * (1 + γ₀) + 1)) /
            Fintype.card ι + 2 * (K₁ / Fintype.card ι)) * ∫ x, exp (2 * Sθ x) ∂ν) := by
        gcongr
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun I _ => hbd I)
    _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_univ]
        field_simp

end SpinGlasses
