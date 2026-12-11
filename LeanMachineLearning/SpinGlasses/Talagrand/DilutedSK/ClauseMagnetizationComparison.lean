/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ReplicaSymmetricCost
public import LeanMachineLearning.SpinGlasses.Talagrand.DilutedSK.ProductApproximation
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiCompInjective
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostLipschitzOn
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeAverageLipschitz
public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogRatio

/-!
# The Gibbs average of a clause seen through the magnetizations (Talagrand (6.113))

For a clause `I` of `p` sites and a positive observable `g` of its `p` spins, the Gibbs average
`⟨g(σ_I)⟩` is compared with `⟨g⟩_Y = ∑_s ∏_ℓ (1 + Y_ℓ s_ℓ) / 2 · g(s)` (the average of `g` for independent
spins of means `Y_ℓ = ⟨σ_{I(ℓ)}⟩`): first by the chain (6.44) of Proposition 6.2.7 (the spins of the
`p` sites are taken from `p` independent replicas, `DilutedPropertyC.integral_abs_gibbs_ratio_sub_diag_le`),
then, for the law of the magnetizations `Y`, by Theorem 6.4.1 and a Lipschitz estimate for `log ⟨g⟩_y`
(Lemma 6.3.3).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace SpinGlasses

variable {T : Type*} [MeasurableSpace T] {p : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]

omit [MeasurableSpace T] in
/-- **The `p`-fold replica diagonal of a clause is the average for independent spins of the
magnetizations.** For independent replicas `τ k ~ G` of the Gibbs measure `G` and a clause with spins
`e ℓ`, `∫ g (τ (e ℓ) (e ℓ))_ℓ = ∑_s ∏_ℓ (1 + Y_{e ℓ} s_ℓ) / 2 · g(s)`, `Y_k = ⟨σ_k⟩`. -/
theorem integral_diag_clause_eq (θ : T → (Fin p → ℤˣ) → ℝ)
    (ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T)) (e : Fin p ↪ ι)
    (g : (Fin p → ℤˣ) → ℝ) :
    ∫ τ : ι → ι → ℤˣ, g (fun ℓ => τ (e ℓ) (e ℓ)) ∂Measure.pi (fun _ : ι =>
        (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) =
      ∑ s : Fin p → ℤˣ, (∏ ℓ, (1 + (∫ σ, ((σ (e ℓ) : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ (fun I => (ω I).1)
          (fun I => (ω I).2))) * ((s ℓ : ℤ) : ℝ)) / 2) * g s := by
  classical
  set G := (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
    (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2)) with hG
  have hGp : IsProbabilityMeasure G := isProbabilityMeasure_tilted Integrable.of_finite
  set Y : ι → ℝ := fun k => ∫ σ, ((σ k : ℤ) : ℝ) ∂G with hY
  have hY1 : ∀ k, |Y k| ≤ 1 := fun k => abs_integral_tilted_dilutedEnergy_le_one p ω k
  have h1 := integral_diag_pi G (Φ := fun ρ : ι → ℤˣ => g (ρ ∘ e))
    (measurable_of_finite _).stronglyMeasurable
  simp only [Function.comp_def] at h1
  rw [h1]
  have h2 : ∀ k, G.map (fun σ : ι → ℤˣ => σ k) = spinLaw[Y k] := fun k =>
    map_tilted_dilutedEnergy_eq_spinLaw p ω k
  simp only [h2]
  have : ∀ k, IsProbabilityMeasure (spinLaw[Y k]) := fun k => isProbabilityMeasure_spinLaw (hY1 k)
  have hmp := measurePreserving_pi_comp_injective_of_ne (fun k => spinLaw[Y k]) e.injective
  have h3 : ∫ s, g s ∂Measure.pi (fun ℓ => spinLaw[Y (e ℓ)]) =
      ∫ ρ : ι → ℤˣ, g (fun ℓ => ρ (e ℓ)) ∂Measure.pi (fun k => spinLaw[Y k]) := by
    rw [← hmp.map_eq]
    exact integral_map (μ := Measure.pi fun k => spinLaw[Y k]) hmp.measurable.aemeasurable
      (measurable_of_finite g).aestronglyMeasurable
  rw [← h3, integral_pi_spinLaw (fun ℓ => hY1 (e ℓ))]

/-- **(6.113), first step: replacing the spins of a clause by spins of independent replicas.**
Let `g > 0` be an observable of the `p` spins of the clause `e`, with `e^{-S} ≤ g ≤ e^S`. Under
Property `C(N, γ₀, K₀, K₀)` (Theorem 6.2.2), for a system of `N` sites and rate `λ`,
`E |⟨g(σ_e)⟩ - ∑_s ∏_ℓ (1 + Y_ℓ s_ℓ) / 2 · g(s)| ≤ 2 p (p + 1) K₀ e^S / N`, where `Y_ℓ = ⟨σ_{e ℓ}⟩`.
This is the chain (6.44) of Proposition 6.2.7 for `f = 1`, `f' = g / e^S`. -/
theorem integral_abs_clause_gibbs_sub_diag_le [Nonempty ι] {θ : T → (Fin p → ℤˣ) → ℝ}
    {ν : Measure T} [IsProbabilityMeasure ν] {N : ℕ} {γ₀ K₀ : ℝ}
    (h : DilutedPropertyC.{0, 0} p θ ν (uniformOn (Set.univ : Set ℤˣ)) N γ₀ K₀ K₀)
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose (p - 1) ≤ γ₀) (e : Fin p ↪ ι)
    {g : (Fin p → ℤˣ) → ℝ} {S : ℝ} (hg0 : ∀ s, exp (-S) ≤ g s) (hgS : ∀ s, g s ≤ exp S) :
    ∫ ω, |(∫ ρ, g (fun ℓ => ρ (e ℓ)) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) -
        ∑ s : Fin p → ℤˣ, (∏ ℓ, (1 + (∫ σ, ((σ (e ℓ) : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ (fun I => (ω I).1)
          (fun I => (ω I).2))) * ((s ℓ : ℤ) : ℝ)) / 2) * g s|
      ∂Measure.pi (fun _ : {I : Finset ι // I.card = p} =>
        (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ≤
      2 * p * (p + 1) * K₀ * exp S / N := by
  have hM : 0 < exp S := exp_pos S
  have hg0' : ∀ s, 0 < g s := fun s => (exp_pos _).trans_le (hg0 s)
  set K : Finset ι := Finset.univ.map e with hKdef
  have hKc : K.card = p := by simp [hKdef]
  have hf'm : Measurable fun ρ : ι → ℤˣ => g (fun ℓ => ρ (e ℓ)) / exp S :=
    (measurable_of_finite _).div_const _
  have key := h.integral_abs_gibbs_ratio_sub_diag_le hθm hθ hN lam hlam (K := K)
    (f := fun _ => 1) (f' := fun ρ => g (fun ℓ => ρ (e ℓ)) / exp S) measurable_const hf'm
    (M := 1) (fun _ => le_rfl) (fun _ => zero_le_one) (fun ρ => by
      rw [abs_of_nonneg (div_nonneg (hg0' _).le hM.le), div_le_one hM]; exact hgS _)
    (fun _ _ _ => rfl) (fun ρ ρ' hρ => by
      have : (fun ℓ => ρ (e ℓ)) = fun ℓ => ρ' (e ℓ) := funext fun ℓ => hρ _ (by simp [hKdef])
      simp only [this])
    (Q := fun _ => 1) (fun _ _ => zero_le_one) (fun i hi ρ ρ' hρ => by
      refine ⟨?_, by simp⟩
      have h1 : 0 ≤ g (fun ℓ => ρ (e ℓ)) / exp S := div_nonneg (hg0' _).le hM.le
      have h2 : 0 ≤ g (fun ℓ => ρ' (e ℓ)) / exp S := div_nonneg (hg0' _).le hM.le
      have h3 : g (fun ℓ => ρ (e ℓ)) / exp S ≤ 1 := (div_le_one hM).2 (hgS _)
      have h4 : g (fun ℓ => ρ' (e ℓ)) / exp S ≤ 1 := (div_le_one hM).2 (hgS _)
      rw [abs_le]; constructor <;> simp <;> linarith)
  have hGp : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      IsProbabilityMeasure ((Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
        (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) := fun ω =>
    isProbabilityMeasure_tilted Integrable.of_finite
  have e1 : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      (∫ ρ, g (fun ℓ => ρ (e ℓ)) / exp S ∂(Measure.pi fun _ : ι =>
        uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
        (∫ _ρ, (1 : ℝ) ∂(Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) =
      (∫ ρ, g (fun ℓ => ρ (e ℓ)) ∂(Measure.pi fun _ : ι =>
        uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) / exp S := fun ω => by
    have := hGp ω
    simp [integral_div]
  have e2 : ∀ ω : {I : Finset ι // I.card = p} → ℕ × (ℕ → T),
      (∫ τ : ι → ι → ℤˣ, g (fun ℓ => τ (e ℓ) (e ℓ)) / exp S ∂Measure.pi fun _ : ι =>
        (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) /
        (∫ _τ : ι → ι → ℤˣ, (1 : ℝ) ∂Measure.pi fun _ : ι =>
        (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
          (dilutedEnergy p θ (fun I => (ω I).1) (fun I => (ω I).2))) =
      (∑ s : Fin p → ℤˣ, (∏ ℓ, (1 + (∫ σ, ((σ (e ℓ) : ℤ) : ℝ) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted (dilutedEnergy p θ (fun I => (ω I).1)
          (fun I => (ω I).2))) * ((s ℓ : ℤ) : ℝ)) / 2) * g s) / exp S := fun ω => by
    have := hGp ω
    simp only [integral_div, integral_const, probReal_univ, one_smul, div_one]
    rw [integral_diag_clause_eq θ ω e g]
  simp only [e1, e2] at key
  have hsum : ∑ _i ∈ K, 2 * ((K.card : ℝ) * K₀ + K₀) * 1 / N =
      2 * p * (p + 1) * K₀ / N := by
    rw [sum_const, hKc, nsmul_eq_mul]
    ring
  rw [hsum] at key
  have hpt : ∀ a b : ℝ, |a / exp S - b / exp S| = |a - b| / exp S := fun a b => by
    rw [← sub_div, abs_div, abs_of_pos hM]
  simp only [hpt, integral_div] at key
  rw [div_le_iff₀ hM] at key
  refine key.trans (le_of_eq ?_)
  ring

section Transport

/-- **`y ↦ log ⟨g⟩_y` is Lipschitz on the cube, so its mean is controlled by a transport cost.**
Let `g` be an observable of the `p` spins of the clause `e` with `e^{-S} ≤ g ≤ e^S`, and
`⟨g⟩_y = ∑_s ∏_ℓ (1 + y_ℓ s_ℓ) / 2 · g(s)`. For two probability measures `L`, `ρ` on `ι → ℝ`
concentrated on `[-1, 1]^ι`, with `ℓ¹` transport cost on the sites of `e` at most `c₀`,
`|∫ log ⟨g⟩_{m∘e} dL - ∫ log ⟨g⟩_{m∘e} dρ| ≤ 2 e^{2S} c₀` (Lemma 6.3.3). -/
theorem abs_integral_log_hypercube_sub_le_of_transportCost {p : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Fin p ↪ ι) {g : (Fin p → ℤˣ) → ℝ} {S : ℝ} (hg0 : ∀ s, exp (-S) ≤ g s)
    (hgS : ∀ s, g s ≤ exp S) {L ρ : Measure (ι → ℝ)} [IsProbabilityMeasure L]
    [IsProbabilityMeasure ρ] (hL : ∀ᵐ m ∂L, ∀ i, |m i| ≤ 1) (hρ : ∀ᵐ m ∂ρ, ∀ i, |m i| ≤ 1)
    {c₀ : ℝ} (hc : transportCost (fun x y : ι → ℝ => ∑ i ∈ Finset.univ.map e, edist (x i) (y i)) L
      ρ ≤ ENNReal.ofReal c₀) (hc₀ : 0 ≤ c₀) :
    |∫ m, log (∑ s : Fin p → ℤˣ, (∏ ℓ, (1 + m (e ℓ) * ((s ℓ : ℤ) : ℝ)) / 2) * g s) ∂L -
      ∫ m, log (∑ s : Fin p → ℤˣ, (∏ ℓ, (1 + m (e ℓ) * ((s ℓ : ℤ) : ℝ)) / 2) * g s) ∂ρ| ≤
      2 * exp (2 * S) * c₀ := by
  set Φ : (Fin p → ℝ) → ℝ := fun y => ∑ s : Fin p → ℤˣ,
    (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * g s with hΦ
  have hS0 : 0 ≤ S := by
    have h1 := (hg0 fun _ => 1).trans (hgS fun _ => 1)
    linarith [Real.exp_le_exp.1 h1]
  have hM : 0 < exp S := exp_pos S
  have hgabs : ∀ s, |g s| ≤ exp S := fun s => by
    rw [abs_of_pos ((exp_pos _).trans_le (hg0 s))]; exact hgS s
  have hrange : ∀ y : Fin p → ℝ, (∀ ℓ, |y ℓ| ≤ 1) → exp (-S) ≤ Φ y ∧ Φ y ≤ exp S :=
    fun y hy => sum_prod_mul_mem_Icc hy hg0 hgS
  have hlog : ∀ y y' : Fin p → ℝ, (∀ ℓ, |y ℓ| ≤ 1) → (∀ ℓ, |y' ℓ| ≤ 1) →
      |log (Φ y) - log (Φ y')| ≤ 2 * exp (2 * S) * ∑ ℓ, |y ℓ - y' ℓ| := fun y y' hy hy' => by
    have h1 := abs_sum_prod_mul_sub_le hy hy' hM hgabs
    have h2 := Real.mul_abs_log_sub_log_le (hrange y hy).1 (hrange y' hy').1
    have h3 : |log (Φ y) - log (Φ y')| ≤ exp S * |Φ y - Φ y'| := by
      have : exp (-S) * |log (Φ y) - log (Φ y')| ≤ |Φ y - Φ y'| := h2
      rw [Real.exp_neg, inv_mul_le_iff₀ hM] at this
      linarith
    calc _ ≤ exp S * |Φ y - Φ y'| := h3
      _ ≤ exp S * (2 * exp S * ∑ ℓ, |y ℓ - y' ℓ|) := mul_le_mul_of_nonneg_left h1 hM.le
      _ = 2 * exp (2 * S) * ∑ ℓ, |y ℓ - y' ℓ| := by
        rw [show (2 : ℝ) * S = S + S by ring, Real.exp_add]; ring
  set F : (ι → ℝ) → ℝ := fun m => log (Φ fun ℓ => m (e ℓ)) with hF
  have hΦm : Measurable Φ := Finset.measurable_sum _ fun s _ => (Finset.measurable_prod _
    fun ℓ _ => (measurable_const.add ((measurable_pi_apply ℓ).mul measurable_const)).div_const
      _).mul measurable_const
  have hFm : Measurable F := Real.measurable_log.comp
    (hΦm.comp (measurable_pi_iff.2 fun ℓ => measurable_pi_apply (e ℓ)))
  have hFb : ∀ m : ι → ℝ, (∀ i, |m i| ≤ 1) → |F m| ≤ S := fun m hm => by
    obtain ⟨h1, h2⟩ := hrange (fun ℓ => m (e ℓ)) fun ℓ => hm _
    rw [abs_le]
    constructor
    · have := Real.log_le_log (exp_pos _) h1
      rw [Real.log_exp] at this; linarith
    · have := Real.log_le_log ((exp_pos _).trans_le h1) h2
      rw [Real.log_exp] at this; exact this
  have hIntL : Integrable F L :=
    Integrable.mono' (integrable_const S) hFm.aestronglyMeasurable
      (hL.mono fun m hm => by rw [Real.norm_eq_abs]; exact hFb m hm)
  have hIntρ : Integrable F ρ :=
    Integrable.mono' (integrable_const S) hFm.aestronglyMeasurable
      (hρ.mono fun m hm => by rw [Real.norm_eq_abs]; exact hFb m hm)
  have hK0 : (0 : ℝ) < 2 * exp (2 * S) := by positivity
  have hK : ((2 * exp (2 * S)).toNNReal : ℝ≥0) ≠ 0 := by simpa using hK0
  have hlip : ∀ m ∈ {m : ι → ℝ | ∀ i, |m i| ≤ 1}, ∀ m' ∈ {m : ι → ℝ | ∀ i, |m i| ≤ 1},
      ‖F m - F m'‖ₑ ≤ ((2 * exp (2 * S)).toNNReal : ℝ≥0∞) *
        ∑ i ∈ Finset.univ.map e, edist (m i) (m' i) := fun m hm m' hm' => by
    have h1 := hlog (fun ℓ => m (e ℓ)) (fun ℓ => m' (e ℓ)) (fun ℓ => hm _) (fun ℓ => hm' _)
    rw [Real.enorm_eq_ofReal_abs]
    simp only [Finset.sum_map, edist_dist, Real.dist_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    change ENNReal.ofReal |F m - F m'| ≤ ENNReal.ofReal (2 * exp (2 * S)) * _
    rw [← ENNReal.ofReal_mul hK0.le]
    exact ENNReal.ofReal_le_ofReal h1
  have hmain := enorm_integral_sub_le_transportCost_of_lipschitzOn hK hL hρ hlip hIntL hIntρ
  have hmain' : ‖∫ m, F m ∂L - ∫ m, F m ∂ρ‖ₑ ≤ ENNReal.ofReal (2 * exp (2 * S) * c₀) := by
    refine hmain.trans ?_
    rw [ENNReal.ofReal_mul hK0.le]
    exact mul_le_mul' le_rfl hc
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.enorm_eq_ofReal_abs]
  exact hmain'

end Transport

section Clause

variable {q : ℕ} {θ : T → (Fin (q + 1) → ℤˣ) → ℝ} {ν : Measure T}

/-- **(6.113) for one clause and one observable.** Let `g` be an observable of the `p = q + 1`
spins of the clause `e` with `e^{-S} ≤ g ≤ e^S`, Property `C(N, γ₀, K₀, K₀)` hold, and the `ℓ¹`
transport cost between the law of the magnetizations on the sites of `e` and `μ^{⊗ι}` be at most
`c₀`. Then
`|E log ⟨g(σ_e)⟩ - ∫ log ⟨g⟩_y dμ^{⊗p}(y)| ≤ 2 p (p + 1) K₀ e^{2S} / N + 2 e^{2S} c₀`,
with `⟨g⟩_y = ∑_s ∏_ℓ (1 + y_ℓ s_ℓ) / 2 · g(s)`. -/
theorem abs_integral_log_clause_gibbs_sub_le [Nonempty ι] [IsProbabilityMeasure ν] {N : ℕ}
    {γ₀ K₀ : ℝ}
    (h : DilutedPropertyC.{0, 0} (q + 1) θ ν (uniformOn (Set.univ : Set ℤˣ)) N γ₀ K₀ K₀)
    (hθm : Measurable (Function.uncurry θ)) {Sθ : T → ℝ} (hθ : ∀ t x, |θ t x| ≤ Sθ t)
    (hN : Fintype.card ι = N) (lam : ℝ≥0)
    (hlam : (lam : ℝ) * (N - 1).choose q ≤ γ₀) (hK₀ : 0 ≤ K₀) (e : Fin (q + 1) ↪ ι)
    {g : (Fin (q + 1) → ℤˣ) → ℝ} {S : ℝ} (hg0 : ∀ s, exp (-S) ≤ g s) (hgS : ∀ s, g s ≤ exp S)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (-1 : ℝ) 1) = 1) {c₀ : ℝ}
    (hc : (transportCost (fun x y : ι → ℝ => ∑ i ∈ Finset.univ.map e, edist (x i) (y i))
      (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ)).toReal ≤ c₀) :
    |∫ ω, log (∫ ρ, g (fun ℓ => ρ (e ℓ)) ∂(Measure.pi fun _ : ι =>
          uniformOn (Set.univ : Set ℤˣ)).tilted
            (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2)))
        ∂Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
          (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) -
      ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
        (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * g s) ∂Measure.pi (fun _ : Fin (q + 1) => μ)| ≤
      2 * (q + 1) * (q + 2) * K₀ * exp (2 * S) / N + 2 * exp (2 * S) * c₀ := by
  classical
  have hM : 0 < exp S := exp_pos S
  set G : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) → Measure (ι → ℤˣ) := fun ω =>
    (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ)).tilted
      (dilutedEnergy (q + 1) θ (fun I => (ω I).1) (fun I => (ω I).2)) with hGdef
  have hGp : ∀ ω, IsProbabilityMeasure (G ω) := fun ω =>
    isProbabilityMeasure_tilted Integrable.of_finite
  set Y : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) → ι → ℝ := fun ω i =>
    ∫ σ, ((σ i : ℤ) : ℝ) ∂G ω with hY
  have hY1 : ∀ ω i, |Y ω i| ≤ 1 := fun ω i => abs_integral_tilted_dilutedEnergy_le_one (q + 1) ω i
  set a : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) → ℝ := fun ω =>
    ∫ ρ, g (fun ℓ => ρ (e ℓ)) ∂G ω with ha
  set b : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) → ℝ := fun ω =>
    ∑ s : Fin (q + 1) → ℤˣ, (∏ ℓ, (1 + Y ω (e ℓ) * ((s ℓ : ℤ) : ℝ)) / 2) * g s with hb
  have hgpos : ∀ s, 0 < g s := fun s => (exp_pos _).trans_le (hg0 s)
  have har : ∀ ω, exp (-S) ≤ a ω ∧ a ω ≤ exp S := fun ω => by
    have := hGp ω
    constructor
    · calc exp (-S) = ∫ _ρ, exp (-S) ∂G ω := by simp
        _ ≤ a ω := integral_mono (integrable_const _) Integrable.of_finite fun ρ => hg0 _
    · calc a ω ≤ ∫ _ρ, exp S ∂G ω :=
          integral_mono Integrable.of_finite (integrable_const _) fun ρ => hgS _
        _ = exp S := by simp
  have hbr : ∀ ω, exp (-S) ≤ b ω ∧ b ω ≤ exp S := fun ω =>
    sum_prod_mul_mem_Icc (fun ℓ => hY1 ω (e ℓ)) hg0 hgS
  have hlogab : ∀ ω, |log (a ω) - log (b ω)| ≤ exp S * |a ω - b ω| := fun ω => by
    have h2 := Real.mul_abs_log_sub_log_le (har ω).1 (hbr ω).1
    rw [Real.exp_neg, inv_mul_le_iff₀ hM] at h2
    exact h2
  have hS0 : 0 ≤ S := by
    have h1 := (hg0 fun _ => 1).trans (hgS fun _ => 1)
    linarith [Real.exp_le_exp.1 h1]
  have ham : Measurable a :=
    measurable_integral_tilted_dilutedEnergy (q + 1) hθm
      (f := fun ρ : ι → ℤˣ => g fun ℓ => ρ (e ℓ)) (measurable_of_finite _)
      (Measure.pi fun _ : ι => uniformOn (Set.univ : Set ℤˣ))
  have hYm : ∀ i, Measurable fun ω => Y ω i := fun i =>
    (measurable_pi_apply i).comp (measurable_magnetizations (q := q) hθm)
  have hbm : Measurable b := Finset.measurable_sum _ fun s _ => (Finset.measurable_prod _
    fun ℓ _ => (measurable_const.add ((hYm (e ℓ)).mul measurable_const)).div_const _).mul
      measurable_const
  have hlogbd : ∀ (f : ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) → ℝ),
      (∀ ω, exp (-S) ≤ f ω ∧ f ω ≤ exp S) → ∀ ω, |log (f ω)| ≤ S := fun f hf ω => by
    obtain ⟨h1, h2⟩ := hf ω
    rw [abs_le]
    constructor
    · have := Real.log_le_log (exp_pos _) h1
      rw [Real.log_exp] at this; linarith
    · have := Real.log_le_log ((exp_pos _).trans_le h1) h2
      rw [Real.log_exp] at this; exact this
  set P : Measure ({I : Finset ι // I.card = q + 1} → ℕ × (ℕ → T)) :=
    Measure.pi (fun _ : {I : Finset ι // I.card = q + 1} =>
      (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) with hPdef
  have hPprob : IsProbabilityMeasure P := by rw [hPdef]; infer_instance
  have hlogam : Integrable (fun ω => log (a ω)) P :=
    Integrable.mono' (integrable_const S)
      (Real.measurable_log.comp ham).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hlogbd a har ω)
  have hlogbm : Integrable (fun ω => log (b ω)) P :=
    Integrable.mono' (integrable_const S)
      (Real.measurable_log.comp hbm).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hlogbd b hbr ω)
  have hlam' : (lam : ℝ) * (N - 1).choose (q + 1 - 1) ≤ γ₀ := by simpa using hlam
  have hab := integral_abs_clause_gibbs_sub_diag_le h hθm hθ hN lam hlam' e hg0 hgS
  have habint : Integrable (fun ω => |a ω - b ω|) P :=
    Integrable.mono' (integrable_const (2 * exp S))
      (continuous_abs.measurable.comp (ham.sub hbm)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        constructor <;> linarith [(har ω).1, (har ω).2, (hbr ω).1, (hbr ω).2, exp_pos (-S)] )
  have h1 : |∫ ω, log (a ω) ∂P -
      ∫ ω, log (b ω) ∂P| ≤
      2 * (q + 1) * (q + 2) * K₀ * exp (2 * S) / N := by
    rw [← integral_sub hlogam hlogbm]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ ω, |log (a ω) - log (b ω)| ∂P ≤ ∫ ω, exp S * |a ω - b ω| ∂P :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (habint.const_mul _) (ae_of_all _ hlogab)
      _ = exp S * ∫ ω, |a ω - b ω| ∂P := integral_const_mul _ _
      _ ≤ exp S * (2 * ((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) + 1) * K₀ * exp S / N) :=
          mul_le_mul_of_nonneg_left (by simpa [ha, hb, hY, hGdef] using hab) hM.le
      _ = 2 * (q + 1) * (q + 2) * K₀ * exp (2 * S) / N := by
          push_cast
          rw [show (2 : ℝ) * S = S + S by ring, Real.exp_add]
          ring
  have hbox_L : ∀ᵐ m ∂(magnetizationLaw q (ι := ι) θ ν lam), ∀ i, |m i| ≤ 1 := by
    have h1 : ∀ᵐ m ∂(magnetizationLaw q (ι := ι) θ ν lam),
        m ∈ Set.univ.pi fun _ : ι => Set.Icc (-1 : ℝ) 1 :=
      (ae_map_iff (measurable_magnetizations hθm).aemeasurable
        (MeasurableSet.univ_pi fun i => measurableSet_Icc)).2 (ae_of_all _ fun ω =>
          Set.mem_univ_pi.2 fun i => abs_le.1 (hY1 ω i))
    exact h1.mono fun m hm i => abs_le.2 (Set.mem_univ_pi.1 hm i)
  have hbox_μ : ∀ᵐ m ∂(Measure.pi fun _ : ι => μ), ∀ i, |m i| ≤ 1 := by
    rw [ae_all_iff]
    intro i
    have : ∀ᵐ x ∂μ, |x| ≤ 1 :=
      (ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ)).mono fun x hx => abs_le.2 hx
    exact (measurePreserving_eval (fun _ : ι => μ) i).quasiMeasurePreserving.ae
      (p := fun x : ℝ => |x| ≤ 1) this
  have hLp := isProbabilityMeasure_magnetizationLaw (ι := ι) hθm ν lam (q := q)
  have hc₀ : 0 ≤ c₀ := (ENNReal.toReal_nonneg).trans hc
  have hcost : transportCost (fun x y : ι → ℝ => ∑ i ∈ Finset.univ.map e, edist (x i) (y i))
      (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ) ≤ ENNReal.ofReal c₀ := by
    have hfin : transportCost (fun x y : ι → ℝ => ∑ i ∈ Finset.univ.map e, edist (x i) (y i))
        (magnetizationLaw q (ι := ι) θ ν lam) (Measure.pi fun _ : ι => μ) ≠ ⊤ :=
      ne_top_of_le_ne_top (by finiteness)
        (transportCost_magnetizationLaw_le (ι := ι) hθm ν lam (Finset.univ.map e) μ hμ)
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hc
  have h2 := abs_integral_log_hypercube_sub_le_of_transportCost e hg0 hgS hbox_L hbox_μ hcost hc₀
  have hLeq : ∫ m, log (∑ s : Fin (q + 1) → ℤˣ, (∏ ℓ, (1 + m (e ℓ) * ((s ℓ : ℤ) : ℝ)) / 2) * g s)
        ∂(magnetizationLaw q (ι := ι) θ ν lam) = ∫ ω, log (b ω) ∂P := by
    refine integral_map (measurable_magnetizations hθm).aemeasurable
      (Real.measurable_log.comp ?_).aestronglyMeasurable
    exact Finset.measurable_sum _ fun s _ => (Finset.measurable_prod _
      fun ℓ _ => (measurable_const.add ((measurable_pi_apply (e ℓ)).mul measurable_const)).div_const
        _).mul measurable_const
  have hρeq : ∫ m, log (∑ s : Fin (q + 1) → ℤˣ, (∏ ℓ, (1 + m (e ℓ) * ((s ℓ : ℤ) : ℝ)) / 2) * g s)
        ∂(Measure.pi fun _ : ι => μ) = ∫ y : Fin (q + 1) → ℝ, log (∑ s : Fin (q + 1) → ℤˣ,
        (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * g s) ∂Measure.pi (fun _ : Fin (q + 1) => μ) := by
    have hmp := measurePreserving_pi_comp_injective μ e.injective
    have hΦm' : Measurable fun y : Fin (q + 1) → ℝ => log (∑ s : Fin (q + 1) → ℤˣ,
        (∏ ℓ, (1 + y ℓ * ((s ℓ : ℤ) : ℝ)) / 2) * g s) :=
      Real.measurable_log.comp (Finset.measurable_sum _ fun s _ => (Finset.measurable_prod _
        fun ℓ _ => (measurable_const.add ((measurable_pi_apply ℓ).mul
          measurable_const)).div_const _).mul measurable_const)
    have h := integral_map (μ := Measure.pi fun _ : ι => μ) hmp.measurable.aemeasurable
      hΦm'.aestronglyMeasurable
    rw [hmp.map_eq] at h
    exact h.symm
  rw [hLeq, hρeq] at h2
  exact (abs_sub_le (∫ ω, log (a ω) ∂P) (∫ ω, log (b ω) ∂P) _).trans (add_le_add h1 h2)

end Clause

end SpinGlasses
