/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiAeMem
public import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LpProductDensity
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.CavityDensityMarginals
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ContinuousMarkLawCanonical
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricInduction

/-!
# Quantitative couplings for the continuous-spin diluted model

Talagrand's (6.151) makes the cavity recursion contractive uniformly in the clause rate.
The factor from the initial bound is proportional to the exponential moment of the marks.

## Main declarations

* `SpinGlasses.exists_coupling_siteDensities_le_div`: Theorem 6.6.8 in the form (6.165).
* `SpinGlasses.dilutedJointDensity`: the joint Gibbs density `Y_{N,k}` of a set of spins, and
  `SpinGlasses.map_tilted_dilutedEnergy_eq_withDensity_dilutedJointDensity`, which identifies it
  as the density of their Gibbs law.
* `SpinGlasses.exists_coupling_dilutedJointDensity_le_div`: Theorem 6.6.4 (6.152).
-/

@[expose] public section

open Finset Filter MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal NNReal

namespace SpinGlasses

universe u v

/-- The coefficient of (6.151) dominates that of (6.62): `16 γ₀ p ≤ 320 p³ (γ₀ + γ₀³)`. -/
theorem sixteen_mul_mul_le_mul_pow_three_mul_add_pow_three (q : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    16 * g * ((q + 1 : ℕ) : ℝ) ≤ 320 * ((q + 1 : ℕ) : ℝ) ^ 3 * (g + g ^ 3) := by
  have hp : (1 : ℝ) ≤ (q + 1 : ℕ) := by exact_mod_cast Nat.succ_pos q
  calc 16 * g * ((q + 1 : ℕ) : ℝ) = 16 * ((q + 1 : ℕ) : ℝ) * 1 ^ 2 * g := by ring
    _ ≤ 320 * ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) ^ 2 * g := by gcongr; norm_num
    _ ≤ _ := by
      rw [show 320 * ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) ^ 2 = 320 * ((q + 1 : ℕ) : ℝ) ^ 3 by
        ring]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hg 3)) (by positivity)

/-- **Theorem 6.6.8 (6.165).** Under (6.151) and slot-law invariance, the vector of
one-site densities can be coupled with independent fixed-point densities with expected
sum of distances at most `K k³ E exp(2S) / N`. The constant is uniform in the rate and
the mark and reference laws, and every system size is allowed: when `N < p` the bound
follows from the diameter `2` of the probability densities. The continuity of the marks in
the spins is not assumed by the book (its marks are Borel); it is used only to pass from the
law form of the slot symmetry to the canonical model (`exists_continuousSpinCost_le_of_law`). -/
theorem exists_coupling_siteDensities_le_div (q : ℕ) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type u} [MeasurableSpace α] [TopologicalSpace α]
      [TopologicalSpace.MetrizableSpace α] [SecondCountableTopology α] [OpensMeasurableSpace α]
      [MeasurableSpace.CountablyGenerated α]
      {T : Type v} [MeasurableSpace T] {θ : T → (Fin (q + 1) → α) → ℝ},
      (∀ t, Continuous (θ t)) → Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      (∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ) →
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      320 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)]
        {ι : Type} [Fintype ι] [LinearOrder ι] {γ : ℝ≥0}, γ ≤ γ₀ → ∀ lam : ℝ≥0,
      (lam : ℝ) * (Fintype.card ι - 1).choose q = γ → ∀ s : Finset ι,
      ∃ μ : Measure (Lp ℝ 1 η),
        (IsProbabilityMeasure μ ∧ μ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1) ∧
        continuousSpinOperator η θ ν γ μ = μ ∧
        ∃ coupling : Measure ((ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η)),
          coupling.fst = siteDensityLaw η θ ν lam ι ∧ coupling.snd = Measure.pi (fun _ : ι => μ) ∧
          ∫⁻ p, ∑ i ∈ s, edist (p.1 i) (p.2 i) ∂coupling ≤
            ENNReal.ofReal (K * s.card ^ 3 / Fintype.card ι * ∫ t, exp (2 * Sθ t) ∂ν) := by
  obtain ⟨C, hC0, hC⟩ := exists_continuousSpinCost_le_of_law.{u, v} q γ₀
  let p : ℝ := (q + 1 : ℕ)
  let g : ℝ := γ₀
  let L : ℝ := 12 * (q * g + g ^ 2 + q ^ 2 * g ^ 2) + 4 * q * g + 2 * p * g
  let K₀ : ℝ := 4 * p + 2 * C * (g + g ^ 2) + L
  have hL : 0 ≤ L := by dsimp [L, p, g]; positivity
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀, p, g]; positivity
  refine ⟨2 * K₀ + 1, by positivity, ?_⟩
  intro α _ _ _ _ _ _ T _ θ hθc hθm Sθ hSm hθ ν _ hperm hU h151 η _ _ _ ι _ _ γ hγ lam hlam s
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
  have hS0 : 0 ≤ᵐ[ν] Sθ := ae_of_all _ fun t => (abs_nonneg _).trans (hθ t fun _ => x₀)
  have hU2 : Integrable (fun t => Sθ t * exp (2 * Sθ t)) ν :=
    integrable_mul_exp_mul_of_le hSm.aemeasurable hS0 (by norm_num) hU
  let E₂ : ℝ := ∫ t, exp (2 * Sθ t) ∂ν
  have hE₂ : 1 ≤ E₂ := one_le_integral_exp_mul (by norm_num) hS0
    (integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable hS0 2 hU2)
  have hp : 1 ≤ p := by dsimp [p]; exact_mod_cast (Nat.succ_pos q)
  have hg : 0 ≤ g := γ₀.2
  have hγr : (γ : ℝ) ≤ g := by exact_mod_cast hγ
  have h610 : 16 * g * p * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 :=
    mul_integral_mul_exp_mul_le_of_le hS0 le_rfl hU (by positivity)
      (sixteen_mul_mul_le_mul_pow_three_mul_add_pow_three q hg) h151
  have h652 : 4 * γ * p * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν ≤ 1 := by
    refine mul_integral_mul_exp_mul_le_of_le hS0 (by norm_num) hU (by positivity) ?_ h610
    gcongr
    norm_num
  obtain ⟨μ, hμ, -⟩ := existsUnique_continuousSpinOperator_fixedPoint (η := η) hθm hθ hSm
    ν γ hU2 (by simpa [p] using h652)
  have : IsProbabilityMeasure μ := hμ.1.1
  refine ⟨μ, hμ.1, hμ.2, ?_⟩
  let N := Fintype.card ι
  let k := s.card
  by_cases hs : s = ∅
  · have := isProbabilityMeasure_siteDensityLaw (η := η) hθm (fun t x => le_of_abs_le (hθ t x))
      ν lam ι
    refine ⟨(siteDensityLaw η θ ν lam ι).prod (Measure.pi fun _ : ι => μ),
      Measure.fst_prod, Measure.snd_prod, ?_⟩
    simp [hs]
  have hk : 0 < k := card_pos.2 (nonempty_iff_ne_empty.2 hs)
  have hN0 : 0 < N := (card_pos.2 (nonempty_iff_ne_empty.2 hs)).trans_le (card_le_univ s)
  have hK₀p : 4 * p ≤ K₀ := by dsimp [K₀]; nlinarith [hL, hC0, hg]
  by_cases hN : q + 1 ≤ N
  swap
  · refine exists_coupling_of_continuousSpinCost_lt hθm hθ ((continuousSpinCost_le (η := η) hθm
      hθ γ N k).trans_lt ?_) rfl hlam le_rfl hμ.1.2 hμ.2
    have hNp : (N : ℝ) ≤ p := by dsimp [p]; exact_mod_cast (by omega : N ≤ q + 1)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
    rw [div_mul_eq_mul_div, lt_div_iff₀ hNr]
    calc 2 * (k : ℝ) * N ≤ 2 * k * p := by gcongr
      _ ≤ K₀ * (k * 1 ^ 2) * 1 := by nlinarith
      _ ≤ K₀ * (k * k ^ 2) * E₂ := by gcongr
      _ < (2 * K₀ + 1) * k ^ 3 * E₂ := by
        have h3 : 0 < (k : ℝ) ^ 3 * E₂ :=
          mul_pos (pow_pos (zero_lt_one.trans_le hk1) 3) (zero_lt_one.trans_le hE₂)
        nlinarith
  let A₀ := K₀ * E₂
  let c : ℝ := 40 * p ^ 3 * (g + g ^ 3) * (4 * ∫ t, Sθ t * exp (2 * Sθ t) ∂ν)
  have hc0 : 0 ≤ c := by
    have hI : 0 ≤ ∫ t, Sθ t * exp (2 * Sθ t) ∂ν :=
      integral_nonneg_of_ae (hS0.mono fun t ht => mul_nonneg ht (exp_pos _).le)
    dsimp [c]
    positivity
  have hc : c ≤ 1 / 2 := by
    have h := mul_integral_mul_exp_mul_le_of_le hS0 (by norm_num : (2 : ℝ) ≤ 4) hU
      (show 0 ≤ 320 * p ^ 3 * (g + g ^ 3) by positivity) le_rfl h151
    dsimp [c]
    linarith
  let A (n : ℕ) : ℝ := Nat.rec A₀ (fun _ a => A₀ + c * a) n
  have hA : ∀ n, A (n + 1) = A₀ + c * A n := fun _ => rfl
  have hA₀ : 4 * p ≤ A₀ := by
    have hcoef' : 0 ≤ 2 * C * (g + g ^ 2) := by positivity
    have h := mul_le_mul_of_nonneg_left hE₂ hK₀
    dsimp [A₀, K₀] at h ⊢
    nlinarith
  have hA₀' : 2 * C * E₂ * (g + g ^ 2) + L ≤ A₀ := by
    have h := mul_le_mul_of_nonneg_left hE₂ (add_nonneg (by positivity : 0 ≤ 4 * p) hL)
    dsimp [A₀, K₀]
    nlinarith
  have h2 := le_two_mul_of_succ_eq_add_mul
    (le_trans (by positivity : 0 ≤ 4 * p) hA₀) hc0 hc rfl hA
  have hlim : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n * k + k ^ 3 * (2 * A₀) / N)
      atTop (𝓝 (k ^ 3 * (2 * A₀) / N)) := by
    simpa using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 2).mul_const (k : ℝ)).add_const (k ^ 3 * (2 * A₀) / N)
  have hc' := ge_of_tendsto' hlim fun n => by
    refine (hC hθc hθm hSm hθ ν hperm hU η h610 A₀ (by simpa [p] using hA₀)
      ?_ A rfl hA n N k γ hγ hN).trans ?_
    · convert hA₀' using 1
      dsimp [L, g, p, E₂]
      push_cast
      ring
    · gcongr
      exact h2 n
  have hstrict : continuousSpinCost η θ ν γ N k <
      (2 * K₀ + 1) * k ^ 3 / N * E₂ := by
    refine hc'.trans_lt ?_
    calc _ = 2 * K₀ * k ^ 3 / N * E₂ := by dsimp [A₀]; ring
      _ < _ := by
        have : (0 : ℝ) < k := by exact_mod_cast hk
        gcongr
        linarith
  exact exists_coupling_of_continuousSpinCost_lt hθm hθ hstrict rfl hlam le_rfl hμ.1.2 hμ.2

section Joint

variable {α T ι : Type*} [MeasurableSpace α] [MeasurableSpace T] [Fintype ι] [LinearOrder ι]
  {q : ℕ} {θ : T → (Fin (q + 1) → α) → ℝ} {Sθ : T → ℝ}
  (η : Measure α) [IsProbabilityMeasure η] (s : Finset ι)

local notation "Ω" => (Subtype (fun I : Finset ι => Finset.card I = q + 1) → ℕ × (ℕ → T))
local notation "ηs" => (Measure.pi fun _ : {i : ι // ¬ i ∉ s} => η)

/-- The joint Gibbs density of the spins in `s`, written using the Gibbs law on its complement. -/
noncomputable def dilutedJointDensity (θ : T → (Fin (q + 1) → α) → ℝ)
    (ω : Ω) : ({i : ι // ¬ i ∉ s} → α) → ℝ :=
  cavityDensity (q + 1) θ s η (fun I => (ω I).1) (fun I => (ω I).2)
    ((Measure.pi fun _ : {j // j ∉ s} => η).tilted (dilutedEnergy (q + 1) θ
      (fun I => (ω (restrictClause s I)).1) (fun I => (ω (restrictClause s I)).2)))

omit [MeasurableSpace T] in
/-- The joint Gibbs density is integrable at each disorder realization. -/
theorem integrable_dilutedJointDensity (hθm : ∀ t, Measurable (θ t))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ω : Ω) : Integrable (dilutedJointDensity η s θ ω) ηs := by
  have := isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm hθ s η ω
  exact integrable_cavityDensity hθm hθ s η _ _ _

omit [MeasurableSpace T] in
/-- **`dilutedJointDensity` is Talagrand's `Y_{N,k}` (6.153)-(6.154):** the law of the spins in
`s` under the Gibbs measure has density `dilutedJointDensity` with respect to `η^{⊗ s}`. -/
theorem map_tilted_dilutedEnergy_eq_withDensity_dilutedJointDensity
    (hθm : ∀ t, Measurable (θ t)) (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ω : Ω) :
    ((Measure.pi fun _ : ι => η).tilted (dilutedEnergy (q + 1) θ (fun I => (ω I).1)
        (fun I => (ω I).2))).map (fun σ (i : {i : ι // ¬ i ∉ s}) => σ i.1) =
      (Measure.pi fun _ : {i : ι // ¬ i ∉ s} => η).withDensity
        fun ε => ENNReal.ofReal (dilutedJointDensity η s θ ω ε) := by
  have hG : IsProbabilityMeasure ((Measure.pi fun _ : ι => η).tilted (dilutedEnergy (q + 1) θ
      (fun I => (ω I).1) (fun I => (ω I).2))) :=
    isProbabilityMeasure_tilted_of_ae_le (measurable_dilutedEnergy (q + 1) hθm _ _).aemeasurable
      (C := ∑ I, ∑ k ∈ range (ω I).1, Sθ ((ω I).2 k))
      (ae_of_all _ fun σ => le_of_abs_le (abs_dilutedEnergy_le (q + 1) θ _ _ hθ univ σ))
  have hr : Measurable fun (σ : ι → α) (i : {i : ι // ¬ i ∉ s}) => σ i.1 :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.1
  have hF := integrable_dilutedJointDensity η s hθm hθ ω
  refine Measure.ext fun S hS => ?_
  have h := integral_tilted_dilutedEnergy_comp_eq_integral_mul_cavityDensity (q + 1) hθm hθ η
    (fun I => (ω I).1) (fun I => (ω I).2) s (measurable_const.indicator hS) (M := 1)
    (s := S.indicator fun _ => (1 : ℝ)) fun ε => by
      by_cases hε : ε ∈ S <;> simp [hε]
  rw [Measure.map_apply hr hS, withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal hF.integrableOn
      (ae_of_all _ fun ε => cavityDensity_nonneg s η _ _ _ ε),
    ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    ← integral_indicator_one (hr hS),
    ← integral_indicator hS]
  congr 1
  convert h using 1
  · exact integral_congr_ae (ae_of_all _ fun σ => by
      by_cases hσ : (fun i : {i : ι // ¬ i ∉ s} => σ i.1) ∈ S <;> simp [hσ])
  · refine integral_congr_ae (ae_of_all _ fun ε => ?_)
    by_cases hε : ε ∈ S
    · simp only [hε, Set.indicator_of_mem, one_mul, dilutedJointDensity]
      rfl
    · simp [hε]

variable [MeasurableSpace (Lp ℝ 1 η)] [BorelSpace (Lp ℝ 1 η)]
  [SecondCountableTopology (Lp ℝ 1 η)] [TopologicalSpace.SeparableSpace (Lp ℝ 1 η)]

/-- Assemble the two bounds in the reduction from (6.165) to (6.152). The coupling has the
original disorder as its first marginal and independent densities as its second marginal. -/
theorem exists_coupling_dilutedJointDensity_le_add
    [TopologicalSpace.SeparableSpace (Lp ℝ 1 ηs)] (hθm : Measurable (Function.uncurry θ))
    (hθ : ∀ t x, |θ t x| ≤ Sθ t) (ν : Measure T) [IsProbabilityMeasure ν] (lam : ℝ≥0)
    {μ : Measure (Lp ℝ 1 η)} [IsProbabilityMeasure μ]
    (hμ : μ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1)
    {κ : Measure ((ι → Lp ℝ 1 η) × (ι → Lp ℝ 1 η))}
    (hκ1 : κ.fst = siteDensityLaw η θ ν lam ι) (hκ2 : κ.snd = Measure.pi fun _ : ι => μ) :
    ∃ ρ : Measure (Ω × ({i : ι // ¬ i ∉ s} → Lp ℝ 1 η)),
      ρ.fst = dilutedDisorder ι (q + 1) ν lam ∧
      ρ.snd = Measure.pi (fun _ : {i : ι // ¬ i ∉ s} => μ) ∧
      (∫⁻ z, ENNReal.ofReal (∫ ε, |dilutedJointDensity η s θ z.1 ε - ∏ i, z.2 i (ε i)| ∂ηs)
        ∂ρ) ≤
        ENNReal.ofReal (∫ ω, ∫ ε, |dilutedJointDensity η s θ ω ε -
          ∏ i : {i : ι // ¬ i ∉ s}, ∫ x, dilutedJointDensity η s θ ω
            (Function.update x i (ε i)) ∂ηs| ∂ηs ∂dilutedDisorder ι (q + 1) ν lam) +
          ∫⁻ z, ∑ i ∈ s, edist (z.1 i) (z.2 i) ∂κ := by
  let _ : MeasurableSpace (Lp ℝ 1 ηs) := borel _
  have _ : BorelSpace (Lp ℝ 1 ηs) := ⟨rfl⟩
  let P := dilutedDisorder ι (q + 1) ν lam
  let F : Ω → ({i : ι // ¬ i ∉ s} → α) → ℝ := dilutedJointDensity η s θ
  let hθm' (t : T) : Measurable (θ t) := hθm.comp measurable_prodMk_left
  let hi (ω : Ω) := integrable_dilutedJointDensity η s hθm' hθ ω
  let D (ω : Ω) : Lp ℝ 1 ηs := (hi ω).toL1 (F ω)
  have hD : Measurable D :=
    measurable_toLp_section one_ne_zero ENNReal.one_ne_top (measurable_cavityDensity_tilted hθm s η)
      (fun ω => memLp_one_iff_integrable.2 (hi ω))
  let M₀ (ω : Ω) (i : ι) := gibbsSiteDensity (q + 1) θ η (fun I => (ω I).1)
    (fun I => (ω I).2) i
  let R (x : ι → Lp ℝ 1 η) (i : {i : ι // ¬ i ∉ s}) := x i.1
  have hR : Measurable R := measurable_pi_iff.2 fun i => measurable_pi_apply i.1
  have hM₀ : Measurable M₀ :=
    measurable_gibbsSiteDensity η hθm (fun t x => le_of_abs_le (hθ t x))
  let M := R ∘ M₀
  have hM : Measurable M := hR.comp hM₀
  have hMmem (ω : Ω) (i : {i : ι // ¬ i ∉ s}) :
      (0 ≤ᵐ[η] M ω i) ∧ ∫ x, M ω i x ∂η = 1 :=
    gibbsSiteDensity_mem η (fun I => (ω I).1) (fun I => (ω I).2) hθm'
      (fun t x => le_of_abs_le (hθ t x)) i.1
  let κs := κ.map (Prod.map R R)
  have hmπ : Measurable (Prod.map R R) := (hR.comp measurable_fst).prodMk (hR.comp measurable_snd)
  have hπ1 : κs.fst = P.map M := by
    change (κ.map (Prod.map R R)).map Prod.fst = _
    rw [Measure.map_map measurable_fst hmπ, show Prod.fst ∘ Prod.map R R = R ∘ Prod.fst by rfl,
      ← Measure.map_map hR measurable_fst, ← Measure.fst, hκ1]
    exact Measure.map_map hR hM₀
  have hπ2 : κs.snd = Measure.pi (fun _ : {i : ι // ¬ i ∉ s} => μ) := by
    change (κ.map (Prod.map R R)).map Prod.snd = _
    rw [Measure.map_map measurable_snd hmπ, show Prod.snd ∘ Prod.map R R = R ∘ Prod.snd by rfl,
      ← Measure.map_map hR measurable_snd, ← Measure.snd, hκ2]
    exact Measure.map_pi_restrict_subtype μ (fun i => ¬ i ∉ s)
  have hCm : MeasurableSet {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} :=
    measurableSet_setOf_ae_nonneg_integral_eq_one η
  have hμae : ∀ᵐ f ∂μ, f ∈ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} :=
    (mem_ae_iff_prob_eq_one hCm).2 hμ
  have hQ : ∀ᵐ f ∂Measure.pi (fun _ : {i : ι // ¬ i ∉ s} => μ),
      ∀ i, 0 ≤ᵐ[η] f i ∧ ∫ x, f i x ∂η = 1 :=
    Measure.ae_forall_pi_of_ae μ hμae
  obtain ⟨ρ, hρ1, hρ2, hb⟩ :=
    exists_coupling_lpPiProduct_le_add (fun _ : {i : ι // ¬ i ∉ s} => η) hD hM hMmem hQ hπ1 hπ2
  refine ⟨ρ, hρ1, hρ2, ?_⟩
  have hL : (∫⁻ z, ENNReal.ofReal (∫ ε, |F z.1 ε - ∏ i, z.2 i (ε i)| ∂ηs) ∂ρ) =
      ∫⁻ z, edist (D z.1) (lpPiProduct (fun _ : {i : ι // ¬ i ∉ s} => η) z.2) ∂ρ :=
    lintegral_congr fun z => (edist_toL1_lpPiProduct _ (hi z.1) z.2).symm
  refine hL.trans_le (hb.trans ?_)
  have hπcost : (∫⁻ z, ∑ i, edist (z.1 i) (z.2 i) ∂κs) =
      ∫⁻ z, ∑ i ∈ s, edist (z.1 i) (z.2 i) ∂κ := by
    rw [lintegral_map (by fun_prop) hmπ]
    refine lintegral_congr fun z => ?_
    exact (Finset.sum_subtype s (fun _ => not_not.symm) fun i => edist (z.1 i) (z.2 i)).symm
  rw [hπcost]
  refine add_le_add ?_ le_rfl
  let G := fun ω => lpPiProduct (fun _ : {i : ι // ¬ i ∉ s} => η) (M ω)
  have hG : Measurable G := measurable_lpPiProduct_comp _ hM hMmem
  have hnorm (ω : Ω) : ‖D ω - G ω‖ ≤ 2 := by
    have hD' : (0 ≤ᵐ[ηs] D ω) ∧ ∫ x, D ω x ∂ηs = 1 := by
      have := isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm' hθ s η ω
      refine ⟨?_, (integral_congr_ae (hi ω).coeFn_toL1).trans
        (integral_cavityDensity hθm' hθ s η _ _ _)⟩
      filter_upwards [(hi ω).coeFn_toL1] with x hx
      rw [hx]
      exact cavityDensity_nonneg s η _ _ _ x
    have hG' := lpPiProduct_mem (fun _ : {i : ι // ¬ i ∉ s} => η) (M ω) (hMmem ω)
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_eq_one_of_ae_nonneg_of_integral_eq_one hD'.1 hD'.2,
      norm_eq_one_of_ae_nonneg_of_integral_eq_one hG'.1 hG'.2]
    norm_num
  have hin : Integrable (fun ω => ‖D ω - G ω‖) P := Integrable.of_bound
    (hD.sub hG).norm.aestronglyMeasurable 2 (ae_of_all _ fun ω => by simpa using hnorm ω)
  have hErr (ω : Ω) :
      ‖D ω - G ω‖ = ∫ ε, |F ω ε - ∏ i, ∫ x, F ω (Function.update x i (ε i)) ∂ηs| ∂ηs := by
    have hm (i : {i : ι // ¬ i ∉ s}) :
        ∀ᵐ a ∂η, M ω i a = ∫ x, F ω (Function.update x i a) ∂ηs := by
      change (M₀ ω i.1 : α → ℝ) =ᵐ[η] _
      rw [show M₀ ω i.1 = marginalDensity η (F ω) i from
        gibbsSiteDensity_eq_marginalDensity_cavityDensity η hθm' hθ _ _ s i]
      exact coeFn_marginalDensity (hi ω) i
    have hp : ∀ᵐ x ∂ηs, ∀ i, M ω i (x i) = ∫ y, F ω (Function.update y i (x i)) ∂ηs :=
      ae_all_iff.2 fun i =>
        (Measure.tendsto_eval_ae_ae (μ := fun _ => η) (i := i)).eventually (hm i)
    rw [norm_sub_eq_integral_abs_sub]
    apply integral_congr_ae
    filter_upwards [(hi ω).coeFn_toL1, coeFn_lpPiProduct _ (M ω), hp] with x hx hy hz
    simp only [show D ω x = F ω x from hx, show G ω x = ∏ i, M ω i (x i) from hy, hz]
  calc ∫⁻ ω, edist (D ω) (G ω) ∂P = ENNReal.ofReal (∫ ω, ‖D ω - G ω‖ ∂P) := by
        simp_rw [edist_dist, dist_eq_norm]
        exact (ofReal_integral_eq_lintegral_ofReal hin (ae_of_all _ fun _ => norm_nonneg _)).symm
    _ = _ := congrArg ENNReal.ofReal (integral_congr_ae (ae_of_all _ hErr))
    _ ≤ _ := le_rfl

end Joint

/-- The arithmetic of the reduction of (6.152) to (6.165): for `1 ≤ k`, `2k ≤ N`, `γ ≤ γ₀` and
`1 ≤ E`, the bound of (6.159) is at most `(4 K (γ₀ + γ₀²) + 12 Q) k³ E / N`, with
`Q = qγ₀ + γ₀² + q²γ₀²`. -/
theorem marginalProductBound_le_cube_div {K g q c x n E : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hcg : c ≤ g) (hq : 0 ≤ q) (hx : 1 ≤ x) (hxn : 2 * x ≤ n) (hE : 1 ≤ E) :
    (1 + x) * (K * (x * c + (x * c) ^ 2) / (n - x) * E +
        2 * (x ^ 2 * q * c + x * c ^ 2 + x ^ 2 * q ^ 2 * c ^ 2) / (n - 1)) +
      2 * ((x ^ 2 * q * c + x * c ^ 2 + x ^ 2 * q ^ 2 * c ^ 2) / (n - 1)) ≤
    (4 * K * (g + g ^ 2) + 12 * (q * g + g ^ 2 + q ^ 2 * g ^ 2)) * x ^ 3 / n * E := by
  have hg : 0 ≤ g := hc.trans hcg
  have hn : 0 < n := by linarith
  have h1 : 1 / (n - x) ≤ 2 / n := by
    rw [div_le_div_iff₀ (by linarith) hn]
    linarith
  have h2 : 1 / (n - 1) ≤ 2 / n := by
    rw [div_le_div_iff₀ (by linarith) hn]
    linarith
  have hx2 : x ≤ x ^ 2 := le_self_pow₀ hx (by norm_num)
  have hA : x * c + (x * c) ^ 2 ≤ x ^ 2 * (g + g ^ 2) := by
    have : x * c ≤ x ^ 2 * g := by gcongr
    have : (x * c) ^ 2 ≤ x ^ 2 * g ^ 2 := by rw [mul_pow]; gcongr
    linarith
  have hR : x ^ 2 * q * c + x * c ^ 2 + x ^ 2 * q ^ 2 * c ^ 2 ≤
      x ^ 2 * (q * g + g ^ 2 + q ^ 2 * g ^ 2) := by
    have : x * c ^ 2 ≤ x ^ 2 * g ^ 2 := by gcongr
    have : x ^ 2 * q * c ≤ x ^ 2 * q * g := by gcongr
    have : x ^ 2 * q ^ 2 * c ^ 2 ≤ x ^ 2 * q ^ 2 * g ^ 2 := by gcongr
    linarith
  set Q := q * g + g ^ 2 + q ^ 2 * g ^ 2
  set R := x ^ 2 * q * c + x * c ^ 2 + x ^ 2 * q ^ 2 * c ^ 2
  have hQ : 0 ≤ Q := by positivity
  have T1 : K * (x * c + (x * c) ^ 2) / (n - x) * E ≤ K * (x ^ 2 * (g + g ^ 2)) * (2 / n) * E := by
    rw [div_eq_mul_one_div (K * _)]
    gcongr
    exact one_div_nonneg.2 (by linarith)
  have T2 : 2 * R / (n - 1) ≤ 2 * (x ^ 2 * Q) * (2 / n) := by
    rw [div_eq_mul_one_div (2 * R)]
    gcongr
    exact one_div_nonneg.2 (by linarith)
  have T2' : 2 * (R / (n - 1)) ≤ 2 * (x ^ 2 * Q) * (2 / n) := by
    rw [← mul_div_assoc]
    exact T2
  calc _ ≤ (1 + x) * (K * (x ^ 2 * (g + g ^ 2)) * (2 / n) * E + 2 * (x ^ 2 * Q) * (2 / n)) +
        2 * (x ^ 2 * Q) * (2 / n) := by gcongr
    _ = ((1 + x) * (2 * K * x ^ 2 * (g + g ^ 2) * E + 4 * x ^ 2 * Q) + 4 * x ^ 2 * Q) / n := by
        field_simp
        ring
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      gcongr
      have ha : 0 ≤ K * (g + g ^ 2) * E := by positivity
      have h3 : 0 ≤ x ^ 2 * (x - 1) * (K * (g + g ^ 2) * E) :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) ha
      have h4 : 0 ≤ x ^ 2 * (x - 1) * Q := mul_nonneg (mul_nonneg (by positivity) (by linarith)) hQ
      have h5 : 0 ≤ x ^ 3 * Q * (E - 1) :=
        mul_nonneg (mul_nonneg (by positivity) hQ) (by linarith)
      nlinarith

/-- **Theorem 6.6.4 (6.152).** Under (6.151) and slot-law invariance of the marks, let `γ ≤ γ₀`
and let `s` be a set of `k` sites of an `N`-site system. There is a fixed point `μ = T_γ μ` and
i.i.d. densities `X_ℓ` of law `μ`, coupled with the disorder, such that the joint Gibbs density
`Y_{N,k}` of the spins in `s` (`dilutedJointDensity`, the density of their Gibbs law by
`map_tilted_dilutedEnergy_eq_withDensity_dilutedJointDensity`) satisfies
`E ∫ |Y_{N,k}(σ) - ∏_ℓ X_ℓ(σ_ℓ)| dη^{⊗ k}(σ) ≤ K k³ E exp(2S) / N`.
The constant depends only on `p` and `γ₀`, and every `N` and `k` are allowed. As in
`exists_coupling_siteDensities_le_div`, the continuity of the marks is an added hypothesis. The
proof adds
(6.159) (`exists_integral_integral_abs_cavityDensity_sub_prod_marginals_le`) to (6.165)
(`exists_coupling_siteDensities_le_div`) as in the book, and uses the diameter `2` of the
probability densities when `N < 2k` or `N ≤ p`. -/
theorem exists_coupling_dilutedJointDensity_le_div (q : ℕ) (hq : 1 ≤ q) (γ₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {α : Type u} [MeasurableSpace α] [TopologicalSpace α]
      [TopologicalSpace.MetrizableSpace α] [SecondCountableTopology α] [OpensMeasurableSpace α]
      [MeasurableSpace.CountablyGenerated α]
      {T : Type v} [MeasurableSpace T] {θ : T → (Fin (q + 1) → α) → ℝ},
      (∀ t, Continuous (θ t)) → Measurable (Function.uncurry θ) → ∀ {Sθ : T → ℝ}, Measurable Sθ →
      (∀ t x, |θ t x| ≤ Sθ t) → ∀ (ν : Measure T) [IsProbabilityMeasure ν],
      (∀ ψ : Equiv.Perm (Fin (q + 1)), ν.map (fun t s => θ t (s ∘ ψ)) = ν.map θ) →
      Integrable (fun t => Sθ t * exp (4 * Sθ t)) ν →
      320 * (q + 1 : ℕ) ^ 3 * ((γ₀ : ℝ) + (γ₀ : ℝ) ^ 3) *
        ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 →
      ∀ (η : Measure α) [IsProbabilityMeasure η] [MeasurableSpace (Lp ℝ 1 η)]
        [BorelSpace (Lp ℝ 1 η)] {ι : Type} [Fintype ι] [LinearOrder ι] {γ : ℝ≥0}, γ ≤ γ₀ →
      ∀ lam : ℝ≥0, (lam : ℝ) * (Fintype.card ι - 1).choose q = γ → ∀ s : Finset ι,
      ∃ μ : Measure (Lp ℝ 1 η),
        (IsProbabilityMeasure μ ∧ μ {f : Lp ℝ 1 η | 0 ≤ᵐ[η] f ∧ ∫ y, f y ∂η = 1} = 1) ∧
        continuousSpinOperator η θ ν γ μ = μ ∧
        ∃ ρ : Measure (({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) ×
            ({i : ι // ¬ i ∉ s} → Lp ℝ 1 η)),
          ρ.fst = dilutedDisorder ι (q + 1) ν lam ∧
          ρ.snd = Measure.pi (fun _ : {i : ι // ¬ i ∉ s} => μ) ∧
          ∫⁻ z, ENNReal.ofReal (∫ ε, |dilutedJointDensity η s θ z.1 ε - ∏ i, z.2 i (ε i)|
              ∂Measure.pi fun _ : {i : ι // ¬ i ∉ s} => η) ∂ρ ≤
            ENNReal.ofReal (K * s.card ^ 3 / Fintype.card ι * ∫ t, exp (2 * Sθ t) ∂ν) := by
  obtain ⟨Kc, hKc0, hKc⟩ := exists_coupling_siteDensities_le_div.{u, v} q γ₀
  obtain ⟨Km, hKm0, hKm⟩ :=
    exists_integral_integral_abs_cavityDensity_sub_prod_marginals_le.{0, u, v} (q + 1)
      (by omega) γ₀
  let p : ℝ := (q + 1 : ℕ)
  let g : ℝ := γ₀
  let Q : ℝ := q * g + g ^ 2 + q ^ 2 * g ^ 2
  let Kb : ℝ := 4 * Km * (g + g ^ 2) + 12 * Q + 4 * p
  have hg : 0 ≤ g := γ₀.2
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hKb : 0 ≤ Kb := by dsimp [Kb, p]; positivity
  refine ⟨Kc + Kb, by positivity, ?_⟩
  intro α _ _ _ _ _ _ T _ θ hθc hθm Sθ hSm hθ ν _ hperm hU h151 η _ _ _ ι _ _ γ hγ lam hlam s
  obtain ⟨μ, hμ, hfix, κ, hκ1, hκ2, hκ⟩ := hKc hθc hθm hSm hθ ν hperm hU h151 η hγ lam hlam s
  have := hμ.1
  obtain ⟨ρ, hρ1, hρ2, hρ⟩ :=
    exists_coupling_dilutedJointDensity_le_add η s hθm hθ ν lam hμ.2 hκ1 hκ2
  refine ⟨μ, hμ, hfix, ρ, hρ1, hρ2, hρ.trans ?_⟩
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure η
  have hS0 : 0 ≤ᵐ[ν] Sθ := ae_of_all _ fun t => (abs_nonneg _).trans (hθ t fun _ => x₀)
  let E₂ : ℝ := ∫ t, exp (2 * Sθ t) ∂ν
  have hE₂ : 1 ≤ E₂ := one_le_integral_exp_mul (by norm_num) hS0
    (integrable_exp_mul_of_integrable_mul_exp hSm.aemeasurable hS0 2
      (integrable_mul_exp_mul_of_le hSm.aemeasurable hS0 (by norm_num) hU))
  let N := Fintype.card ι
  let k := s.card
  let P := dilutedDisorder ι (q + 1) ν lam
  have hθm' (t : T) : Measurable (θ t) := hθm.comp measurable_prodMk_left
  let H (ω : {I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) : ℝ :=
    ∫ ε, |dilutedJointDensity η s θ ω ε - ∏ i : {i : ι // ¬ i ∉ s},
      ∫ x, dilutedJointDensity η s θ ω (Function.update x i (ε i))
        ∂Measure.pi fun _ : {i : ι // ¬ i ∉ s} => η| ∂Measure.pi fun _ : {i : ι // ¬ i ∉ s} => η
  have hH0 (ω) : 0 ≤ H ω := integral_nonneg fun _ => abs_nonneg _
  have hH2 : ∫ ω, H ω ∂P ≤ 2 := by
    have h := norm_integral_le_of_norm_le_const (μ := P) (f := H) (C := 2) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hH0 ω)]
      exact integral_abs_cavityDensity_sub_prod_marginals_le_two hθm' hθ s η ω)
    rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hEm : ∫ ω, H ω ∂P ≤ Kb * k ^ 3 / N * E₂ := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have : IsEmpty {i : ι // ¬ i ∉ s} := by
        rw [Finset.card_eq_zero.1 hk]
        exact ⟨fun i => i.2 (Finset.notMem_empty _)⟩
      have hH (ω) : H ω = 0 := by
        have := isProbabilityMeasure_tilted_dilutedEnergy_restrictClause hθm' hθ s η ω
        exact integral_abs_sub_prod_integral_update_of_isEmpty η
          (integral_cavityDensity hθm' hθ s η _ _ _)
      simp [hH, hk]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hN0 : 0 < N := hk.trans_le (card_le_univ s)
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
    have hrhs : 0 ≤ Kb * k ^ 3 / N * E₂ := by positivity
    by_cases hsmall : 2 * k ≤ N ∧ q + 1 < N
    · obtain ⟨h2k, hpN⟩ := hsmall
      have hlam' : (lam : ℝ) * ((Fintype.card ι : ℕ) - 1).choose (q + 1 - 1) ≤ γ₀ := by
        simpa [hlam] using hγ
      have h610 : 16 * (γ₀ : ℝ) * (q + 1 : ℕ) * ∫ t, Sθ t * exp (4 * Sθ t) ∂ν ≤ 1 :=
        mul_integral_mul_exp_mul_le_of_le hS0 le_rfl hU (by positivity)
          (sixteen_mul_mul_le_mul_pow_three_mul_add_pow_three q hg) h151
      have hb := hKm hθm hSm hθ ν hU η h610 s (by omega) hpN lam hlam'
      simp only [Nat.add_sub_cancel, hlam] at hb
      have hq1 : ((q + 1 : ℕ) : ℝ) - 1 = q := by push_cast; ring
      refine hb.trans ?_
      rw [hq1]
      refine (marginalProductBound_le_cube_div hKm0 γ.2 (by exact_mod_cast hγ) q.cast_nonneg hk1
        (by exact_mod_cast h2k) hE₂).trans ?_
      gcongr
      dsimp [Kb, Q]
      linarith [(by positivity : (0 : ℝ) ≤ p)]
    · have h2N : 2 * (N : ℝ) ≤ 4 * p * k ^ 3 := by
        have hp1 : (1 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast Nat.succ_pos q
        have hk3 : (k : ℝ) ≤ k ^ 3 := le_self_pow₀ hk1 (by norm_num)
        rcases not_and_or.1 hsmall with h | h
        · have : (N : ℝ) < 2 * k := by exact_mod_cast (by omega : N < 2 * k)
          nlinarith
        · have : (N : ℝ) ≤ p := by dsimp [p]; exact_mod_cast (by omega : N ≤ q + 1)
          nlinarith
      refine hH2.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hNr]
      have : 4 * p ≤ Kb := by dsimp [Kb]; nlinarith [hKm0]
      calc 2 * (N : ℝ) ≤ 4 * p * k ^ 3 * 1 := by linarith
        _ ≤ Kb * k ^ 3 * E₂ := by gcongr
  calc ENNReal.ofReal (∫ ω, H ω ∂P) + ∫⁻ z, ∑ i ∈ s, edist (z.1 i) (z.2 i) ∂κ
      ≤ ENNReal.ofReal (Kb * k ^ 3 / N * E₂) + ENNReal.ofReal (Kc * k ^ 3 / N * E₂) :=
        add_le_add (ENNReal.ofReal_le_ofReal hEm) hκ
    _ = ENNReal.ofReal ((Kc + Kb) * k ^ 3 / N * E₂) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end SpinGlasses
