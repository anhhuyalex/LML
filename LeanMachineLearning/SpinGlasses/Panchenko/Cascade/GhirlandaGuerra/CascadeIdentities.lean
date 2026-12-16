/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.BolthausenSznitman.CascadeRealInvariance

/-!
# Gaussian integration by parts for the Gibbs measure of the Ruelle cascade

The expected Gibbs average `E ⟨F(Rⁿ) g(σ^{l₀})⟩` is computed in two ways: by Lemma 2.5 of Panchenko
(`integral_cascadeEnergy`) and by Gaussian integration by parts. The equality of the two results is
the Ghirlanda--Guerra identity of the cascade, derived in `CascadeGhirlandaGuerra.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SpinGlasses

section Setting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (r : ℕ) (ζ σ : ℕ → ℝ) (nu : (p : ℕ) → ℕ → Measure ℝ) [∀ p k, IsProbabilityMeasure (nu p k)]
  (rate : (p : ℕ) → ℕ → ℝ≥0)
  (𝔡 : ℕ → Measure ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ)))
  (D : (Σ p : ℕ, Fin p → ℕ) → Ω → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ))
  (u : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞)
  (lab : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ)

/-- **Integrated Gaussian integration by parts for the Gibbs measure of the cascade.** Conditionally
on the Poisson blocks the leaf field `g(α) = ∑ᵢ σᵢ ℓ(α|ᵢ, αᵢ)` is a Gaussian process with covariance
`Q (α ∧ β)`, `Q m = ∑_{i < m} σᵢ²`; integrating over the blocks gives, for a function `F` of the
overlap pattern of `n` replicas,
`E ⟨F g(σ^{l₀})⟩ = E ⟨F (∑_l Q(σ^{l₀} ∧ σ^l) - n Q(σ^{l₀} ∧ σ^{n+1}))⟩`,
where the Gibbs measure has the weights `w_α exp (g(α))`. -/
theorem integral_cascade_ibp (hζ0 : ∀ p, 0 < ζ p) (hζ1 : ∀ p, ζ p < 1)
    (hmono : StrictMono ζ)
    (hmu : ∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k)
    (h𝔡 : ∀ p, 𝔡 p = (Measure.infinitePi fun k =>
      Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
        (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
    (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
    (hu : u = fun ω p γ m => nthLargestAtom m (poissonCountingMeasure
      (fun k => ((D ⟨p, γ⟩ ω).1 k).1) (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l)))
    (hlab : lab = fun ω p γ k => (D ⟨p, γ⟩ ω).2 k) (n : ℕ)
    (F : (Fin n → Fin n → Fin (r + 1)) → ℝ) (l₀ : Fin n) (Q : Fin (r + 1) → ℝ)
    (hQ : ∀ m, Q m = ∑ i : Fin r, if i.val < m.val then σ i ^ 2 else 0) :
    Integrable (fun ω => ∑' τ : Fin n → Fin r → ℕ, (∏ l, (cascadeBranchWeight (u ω) (τ l)).toReal *
          Real.exp (∑ i : Fin r, σ i * leafLabel (lab ω) (τ l) i) /
        ∑' b : Fin r → ℕ, (cascadeBranchWeight (u ω) b).toReal *
          Real.exp (∑ i : Fin r, σ i * leafLabel (lab ω) b i)) *
        (F (fun l l' => prefixOverlap (τ l) (τ l')) *
          ∑ i : Fin r, σ i * leafLabel (lab ω) (τ l₀) i)) P ∧
    ∫ ω, ∑' τ : Fin n → Fin r → ℕ, (∏ l, (cascadeBranchWeight (u ω) (τ l)).toReal *
          Real.exp (∑ i : Fin r, σ i * leafLabel (lab ω) (τ l) i) /
        ∑' b : Fin r → ℕ, (cascadeBranchWeight (u ω) b).toReal *
          Real.exp (∑ i : Fin r, σ i * leafLabel (lab ω) b i)) *
        (F (fun l l' => prefixOverlap (τ l) (τ l')) *
          ∑ i : Fin r, σ i * leafLabel (lab ω) (τ l₀) i) ∂P = (∑ i : Fin r, σ i ^ 2 * ζ i) * ∫ ω,
      ∑' τ : Fin n → Fin r → ℕ, (∏ l, (cascadeBranchWeight (u ω) (τ l)).toReal *
          Real.exp (∑ i : Fin r, σ i * leafLabel (lab ω) (τ l) i) /
        ∑' b : Fin r → ℕ, (cascadeBranchWeight (u ω) b).toReal *
          Real.exp (∑ i : Fin r, σ i * leafLabel (lab ω) b i)) *
        F (fun l l' => prefixOverlap (τ l) (τ l')) ∂P ∧
    ∫ ω, ∑' τ : Fin n → Fin r → ℕ, (∏ l, (cascadeBranchWeight (u ω) (τ l)).toReal *
          Real.exp (∑ i : Fin r, σ i * leafLabel (lab ω) (τ l) i) /
        ∑' b : Fin r → ℕ, (cascadeBranchWeight (u ω) b).toReal *
          Real.exp (∑ i : Fin r, σ i * leafLabel (lab ω) b i)) *
        (F (fun l l' => prefixOverlap (τ l) (τ l')) *
          ∑ i : Fin r, σ i * leafLabel (lab ω) (τ l₀) i) ∂P = ∫ ω, ∑' τ : Option (Fin n) → Fin r →
      ℕ, (∏ o, (cascadeBranchWeight (u ω) (τ o)).toReal *
          Real.exp (∑ i : Fin r, σ i * leafLabel (lab ω) (τ o) i) /
        ∑' b : Fin r → ℕ, (cascadeBranchWeight (u ω) b).toReal *
          Real.exp (∑ i : Fin r, σ i * leafLabel (lab ω) b i)) *
        (F (fun l l' => prefixOverlap (τ (some l)) (τ (some l'))) *
          (∑ k : Fin n, Q (prefixOverlap (τ (some l₀)) (τ (some k))) -
            n * Q (prefixOverlap (τ (some l₀)) (τ none)))) ∂P := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin r → ℕ) → ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ) → ℝ, ∀ α ℓ,
      g α ℓ = ∑ i : Fin r, σ i * ℓ ⟨i, Fin.take i i.isLt.le α⟩ (α i) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨C, hC⟩ := Finite.exists_le fun P => |F P|
  have hM : ∀ τ : Fin n → Fin r → ℕ, |F (fun l l' => prefixOverlap (τ l) (τ l'))| ≤ C :=
    fun τ => hC _
  -- the blocks and the labels are independent
  obtain ⟨hBlaw, hLlaw, hind⟩ := hasLaw_indepFun_fst_snd_of_iIndepFun D hDm hD
    (fun v : Σ p : ℕ, Fin p → ℕ => Measure.infinitePi fun k =>
      Po(rate v.1 k).prod (Measure.infinitePi fun _ : ℕ => nu v.1 k))
    (fun _ => Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
    fun v => by rw [← h𝔡 v.1]; exact hDlaw v
  have hpair : AEMeasurable (fun ω => ((fun v => (D v ω).1), fun v => (D v ω).2)) P :=
    hBlaw.aemeasurable.prodMk hLlaw.aemeasurable
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hBlaw.aemeasurable hLlaw.aemeasurable).1 hind
  rw [hLlaw.map_eq] at hmap
  have h0 := ae_cascadeMass_pos_finite r ζ nu rate 𝔡 D u hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw hu
  have h1 := ae_cascadeWeights_good r ζ σ nu rate 𝔡 D u lab hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw hu
    hlab 1
  obtain ⟨hsumE, hintE, hzeroE⟩ := integral_cascadeEnergy r ζ σ nu rate 𝔡 D u lab hζ0 hζ1 hmono
    hmu h𝔡 hDm hD hDlaw hu hlab n 1 F l₀
  simp only [one_mul] at h1 hsumE hintE hzeroE
  -- Gaussian integration by parts, with the branch weights as functions `w` of the blocks
  obtain ⟨w, hw⟩ : ∃ w : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℕ × (ℕ → ℝ)) → (Fin r → ℕ) → ℝ≥0∞, ∀ b α,
      w b α = cascadeBranchWeight (fun p γ m => nthLargestAtom m (poissonCountingMeasure
        (fun k => (b ⟨p, γ⟩ k).1) (fun k l => (b ⟨p, γ⟩ k).2 l))) α := ⟨_, fun _ _ => rfl⟩
  have hwm : ∀ α, Measurable fun b => w b α := fun α => by
    simpa only [hw] using measurable_branchWeight_blocks α
  have hwω : ∀ ω α, w (fun v => (D v ω).1) α = cascadeBranchWeight (u ω) α := fun ω α => by
    subst hu; rw [hw]
  have hgω : ∀ ω α, g α (fun v => (D v ω).2) = ∑ i : Fin r, σ i * leafLabel (lab ω) α i :=
    fun ω α => by subst hlab; rw [hg]; rfl
  have hW : ∀ᵐ b ∂P.map fun ω v => (D v ω).1,
      (∀ α, 0 ≤ (w b α).toReal) ∧ Summable fun α => (w b α).toReal := by
    refine ((ae_map_iff hBlaw.aemeasurable (measurableSet_lt (Measurable.tsum hwm)
      measurable_const)).2 (h0.mono fun ω h => ?_)).mono fun b (hb : _ < ∞) =>
        ⟨fun α => ENNReal.toReal_nonneg, ENNReal.summable_toReal hb.ne⟩
    simpa only [hwω] using h.2
  have hibp := integral_gibbs_leafField_ibp hg Q hQ
    (fun α => ENNReal.measurable_toReal.comp (hwm α)) hW l₀ hM
  rw [← hmap] at hibp
  obtain ⟨hI1, hI2, hcalc⟩ := hibp
  rw [integral_map hpair hI1.aestronglyMeasurable, integral_map hpair hI2.aestronglyMeasurable,
    Fintype.card_fin] at hcalc
  replace hI1 := hI1.comp_aemeasurable hpair
  simp only [Function.comp_def, hgω, hwω] at hI1 hcalc
  refine ⟨hI1, ?_, hcalc⟩
  -- Lemma 2.5 gives the first expectation
  have h := integral_sub hI1 hintE
  rw [hzeroE, sub_zero] at h
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h1, hsumE] with ω ⟨_, _, h3⟩ hs
  have hsb := summable_prod_div_mul (K := Fin n) h3 hM
  rw [sub_eq_iff_eq_add', ← tsum_mul_left, ← Summable.tsum_add hs (hsb.mul_left _)]
  exact tsum_congr fun τ => by ring

end Setting

end SpinGlasses
