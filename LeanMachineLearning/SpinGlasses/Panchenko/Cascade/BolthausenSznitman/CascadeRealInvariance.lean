/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.Tree.CascadeGaussianField
public import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.MonomialBound

/-!
# Lemma 2.5 of Panchenko for real Gibbs series

The Gibbs measure of the Ruelle cascade for the weights `w_α exp (t g(α))`, where
`g(α) = ∑ᵢ σᵢ (label of α at level i)`, is written as a real series. This file proves Lemma 2.5 of
Panchenko for this series,
`E ⟨F(Rⁿ) ∏ₗ (g(σˡ) - t b)^{kₗ}⟩_t = E ⟨F(Rⁿ) ∏ₗ g(σˡ)^{kₗ}⟩_0` with `b = ∑ᵢ σᵢ² ζᵢ`,
for all exponents `kₗ`, with the absolute convergence and the integrability that make both sides
meaningful.

* `ae_tiltedMass_pos_finite`, `ae_cascadeWeights_good`: the tilted weights are almost surely
  summable with a positive sum.
* `integral_cascadeSeries_tilt`: the invariance for every observable integrable at `t = 0`.
* `integral_cascadeSeries_prod_pow_tilt`: Lemma 2.5.
* `integral_cascadeEnergy`: the case `k = (1, 0, …, 0)`, in which both sides vanish.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SpinGlasses

/-- The Gibbs weight `∏_l w_{τ l} exp (t g(τ l)) / ∑_α w_α exp (t g(α))` of a family `τ` of `n`
leaves. -/
local notation "gibbsWeight(" r ", " n ", " σ ", " t ", " u ", " lab "; " τ ")" =>
  ∏ l : Fin n, ENNReal.toReal (cascadeBranchWeight u (τ l)) *
      Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab (τ l) i) /
    ∑' b : Fin r → ℕ, ENNReal.toReal (cascadeBranchWeight u b) *
      Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab b i)

section Setting

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (r : ℕ) (ζ σ : ℕ → ℝ) (nu : (p : ℕ) → ℕ → Measure ℝ) [∀ p k, IsProbabilityMeasure (nu p k)]
  (rate : (p : ℕ) → ℕ → ℝ≥0)
  (𝔡 : ℕ → Measure ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ)))
  (D : (Σ p : ℕ, Fin p → ℕ) → Ω → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ))
  (u : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞)
  (lab : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ)

/-- **The tilted total mass is almost surely positive and finite.** The total mass
`∑_α w_α exp (t g(α))` has, up to the constant `exp (-t²/2 ∑ σᵢ² ζᵢ)`, the law of the untilted
total mass (Bolthausen--Sznitman invariance of the replica sums for one replica). -/
theorem ae_tiltedMass_pos_finite (hζ0 : ∀ p, 0 < ζ p) (hζ1 : ∀ p, ζ p < 1)
    (hmono : StrictMono ζ)
    (hmu : ∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k)
    (h𝔡 : ∀ p, 𝔡 p = (Measure.infinitePi fun k =>
      Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
        (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
    (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
    (hu : u = fun ω p γ m => nthLargestAtom m (poissonCountingMeasure
      (fun k => ((D ⟨p, γ⟩ ω).1 k).1) (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l)))
    (hlab : lab = fun ω p γ k => (D ⟨p, γ⟩ ω).2 k) (t : ℝ) :
    ∀ᵐ ω ∂P, (∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α *
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel (lab ω) α i))) ≠ 0 ∧
      (∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α *
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel (lab ω) α i))) ≠ ∞ := by
  have h := identDistrib_cascadeReplicaSum_tilt (P := P) r ζ σ t hζ0 hζ1 nu rate hmu 𝔡 h𝔡 D hDm
    hD hDlaw (X := Fin 1 → Fin 1 → Fin (r + 1)) (fun _ => Fin 1) (fun P l l' => (P l l').val)
    (fun _ _ _ => fun _ => 1) fun _ _ _ => measurable_const
  have hΨm : Measurable fun z : (Fin 1 → Fin 1 → Fin (r + 1)) → ℝ≥0∞ => ∑ P, z P :=
    Finset.measurable_sum _ fun P _ => measurable_pi_apply P
  have h2 := h.comp hΨm
  have key : ∀ (ω : Ω) (t' : ℝ), ∑ P : Fin 1 → Fin 1 → Fin (r + 1), cascadeReplicaSum r
      (fun l l' => (P l l').val) (fun l i => tiltTest (t' * σ i) (ζ i) (fun _ => 1))
      (fun v => D v ω) = ENNReal.ofReal (Real.exp (-(t' ^ 2 / 2 * ∑ i : Fin r, σ i ^ 2 * ζ i))) *
      ∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α *
        ENNReal.ofReal (Real.exp (t' * ∑ i : Fin r, σ i * leafLabel (lab ω) α i)) := by
    intro ω t'
    have e := sum_replicaSum_tilt_pattern r 1 σ ζ t' (fun _ _ _ => 1) (u ω) (lab ω) (fun _ => 1)
    simp only [one_mul, Finset.prod_const_one, mul_one, pow_one] at e
    rw [ENNReal.tsum_pi_prod fun _ α => cascadeBranchWeight (u ω) α *
      ENNReal.ofReal (Real.exp (t' * ∑ i : Fin r, σ i * leafLabel (lab ω) α i))] at e
    simp only [Finset.univ_unique, Finset.prod_singleton] at e
    subst hu hlab
    exact e
  have key0 : ∀ ω, ∑ P : Fin 1 → Fin 1 → Fin (r + 1), cascadeReplicaSum r
      (fun l l' => (P l l').val) (fun l i => fun _ => (1 : ℝ≥0∞)) (fun v => D v ω) =
      ∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α := fun ω => by
    have := key ω 0
    simp only [zero_mul, tiltTest_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one, one_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div] at this
    exact this
  have hc0 : ENNReal.ofReal (Real.exp (-(t ^ 2 / 2 * ∑ i : Fin r, σ i ^ 2 * ζ i))) ≠ 0 := by
    simp [Real.exp_pos]
  have hct : ENNReal.ofReal (Real.exp (-(t ^ 2 / 2 * ∑ i : Fin r, σ i ^ 2 * ζ i))) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  have hae := ae_cascadeMass_pos_finite r ζ nu rate 𝔡 D u hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw hu
  have hident : IdentDistrib (fun ω => ENNReal.ofReal (Real.exp (-(t ^ 2 / 2 *
      ∑ i : Fin r, σ i ^ 2 * ζ i))) * ∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α *
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel (lab ω) α i)))
      (fun ω => ∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α) P P := by
    have h3 : IdentDistrib (fun ω => ∑ P : Fin 1 → Fin 1 → Fin (r + 1), cascadeReplicaSum r
        (fun l l' => (P l l').val) (fun l i => tiltTest (t * σ i) (ζ i) (fun _ => 1))
        (fun v => D v ω)) (fun ω => ∑ P : Fin 1 → Fin 1 → Fin (r + 1), cascadeReplicaSum r
        (fun l l' => (P l l').val) (fun l i => fun _ => (1 : ℝ≥0∞)) (fun v => D v ω)) P P := h2
    simp_rw [key, key0] at h3
    exact h3
  have hnull : ∀ x : ℝ≥0∞, (∀ᵐ ω ∂P, ∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α ≠ x) →
      ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (-(t ^ 2 / 2 * ∑ i : Fin r, σ i ^ 2 * ζ i))) *
        ∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α *
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel (lab ω) α i)) ≠ x :=
    fun x hx => hident.symm.ae_snd (measurableSet_singleton x).compl hx
  have hae' : (∀ᵐ ω ∂P, ∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α ≠ 0) ∧
      ∀ᵐ ω ∂P, ∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α ≠ ∞ := by
    exact ⟨hae.mono fun ω h => h.1, hae.mono fun ω h => h.2.ne⟩
  filter_upwards [hnull 0 hae'.1, hnull ∞ hae'.2] with ω h0 h1
  refine ⟨fun h => h0 (by rw [h, mul_zero]), fun h => h1 (by rw [h, ENNReal.mul_top hc0])⟩

/-- The weights `w_α exp (t g(α))` are almost surely nonnegative, summable, with a nonzero sum. -/
theorem ae_cascadeWeights_good (hζ0 : ∀ p, 0 < ζ p) (hζ1 : ∀ p, ζ p < 1)
    (hmono : StrictMono ζ)
    (hmu : ∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k)
    (h𝔡 : ∀ p, 𝔡 p = (Measure.infinitePi fun k =>
      Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
        (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
    (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
    (hu : u = fun ω p γ m => nthLargestAtom m (poissonCountingMeasure
      (fun k => ((D ⟨p, γ⟩ ω).1 k).1) (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l)))
    (hlab : lab = fun ω p γ k => (D ⟨p, γ⟩ ω).2 k) (t : ℝ) : ∀ᵐ ω ∂P,
    (∀ α : Fin r → ℕ, 0 ≤ (cascadeBranchWeight (u ω) α).toReal *
      Real.exp (t * ∑ i : Fin r, σ i * leafLabel (lab ω) α i)) ∧
    Summable (fun α : Fin r → ℕ => (cascadeBranchWeight (u ω) α).toReal *
      Real.exp (t * ∑ i : Fin r, σ i * leafLabel (lab ω) α i)) ∧
    ∑' α : Fin r → ℕ, (cascadeBranchWeight (u ω) α).toReal *
      Real.exp (t * ∑ i : Fin r, σ i * leafLabel (lab ω) α i) ≠ 0 := by
  have h0 := ae_cascadeMass_pos_finite r ζ nu rate 𝔡 D u hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw
    hu
  have ht := ae_tiltedMass_pos_finite (P := P) r ζ σ nu rate 𝔡 D u lab hζ0 hζ1 hmono hmu h𝔡 hDm hD
    hDlaw hu hlab t
  filter_upwards [h0, ht] with ω hω0 hωt
  obtain ⟨hs, hne⟩ := summable_tsum_ne_zero_cascadeWeight r σ t (u ω) (lab ω)
    (fun α => ne_top_of_tsum_ne_top hω0.2.ne α) hωt.1 hωt.2
  exact ⟨fun α => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le, hs, hne⟩

variable (hζ0 : ∀ p, 0 < ζ p) (hζ1 : ∀ p, ζ p < 1) (hmono : StrictMono ζ)
  (hmu : ∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k)
  (h𝔡 : ∀ p, 𝔡 p = (Measure.infinitePi fun k =>
    Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
  (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
  (hu : u = fun ω p γ m => nthLargestAtom m (poissonCountingMeasure
    (fun k => ((D ⟨p, γ⟩ ω).1 k).1) (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l)))
  (hlab : lab = fun ω p γ k => (D ⟨p, γ⟩ ω).2 k)

section Labels

include h𝔡 hDm hD hDlaw hlab

/-- **The leaf energies `g(α) = ∑ᵢ σᵢ (label of α at level i)` are centred Gaussians of variance
`∑ᵢ σᵢ²`.** -/
theorem hasLaw_cascadeEnergy (α : Fin r → ℕ) :
    HasLaw (fun ω => ∑ i : Fin r, σ i * leafLabel (lab ω) α i)
      (gaussianReal 0 (∑ i : Fin r, σ i ^ 2).toNNReal) P := by
  obtain ⟨-, hL, -⟩ := hasLaw_indepFun_fst_snd_of_iIndepFun D hDm hD
    (fun v : Σ p : ℕ, Fin p → ℕ => Measure.infinitePi fun k =>
      Po(rate v.1 k).prod (Measure.infinitePi fun _ : ℕ => nu v.1 k))
    (fun _ => Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
    fun v => by rw [← h𝔡 v.1]; exact hDlaw v
  obtain ⟨g, hg⟩ : ∃ g : (Fin r → ℕ) → ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ) → ℝ, ∀ α ℓ,
      g α ℓ = ∑ i : Fin r, σ i * ℓ ⟨i, Fin.take i i.isLt.le α⟩ (α i) := ⟨_, fun _ _ => rfl⟩
  have hG := (isGaussianProcess_leafField hg).hasGaussianLaw_eval α
  have hlaw : HasLaw (g α) (gaussianReal 0 (∑ i : Fin r, σ i ^ 2).toNNReal)
      (Measure.infinitePi fun _ : Σ p : ℕ, Fin p → ℕ =>
        Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) := by
    refine ⟨hG.aemeasurable, ?_⟩
    rw [hG.map_eq_gaussianReal, integral_leafField hg,
      variance_of_integral_eq_zero hG.aemeasurable (integral_leafField hg α)]
    simp_rw [sq, integral_leafField_mul hg, prefixOverlap_self]
    simp [sq]
  have h := hlaw.comp hL
  subst hlab
  simp only [Function.comp_def, hg] at h
  exact h

/-- The mixed moments of the leaf energies are bounded uniformly in the leaves. -/
theorem exists_lintegral_prod_pow_cascadeEnergy_le {n : ℕ} (k : Fin n → ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ α : Fin n → Fin r → ℕ,
      ∫⁻ ω, ∏ l, ‖∑ i : Fin r, σ i * leafLabel (lab ω) (α l) i‖ₑ ^ k l ∂P ≤ C := by
  have hlaw := hasLaw_cascadeEnergy (P := P) r σ nu rate 𝔡 D lab h𝔡 hDm hD hDlaw hlab
  have hmom : ∫⁻ x, ‖x‖ₑ ^ (∑ l, k l) ∂gaussianReal 0 (∑ i : Fin r, σ i ^ 2).toNNReal ≠ ∞ := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := (∑ i : Fin r, σ i ^ 2).toNNReal)
      (((∑ l, k l : ℕ) : ℝ≥0))).integrable_norm_pow'
    simpa [enorm_pow] using h.2.ne
  refine ⟨1 + n * ∫⁻ x, ‖x‖ₑ ^ (∑ l, k l) ∂gaussianReal 0 (∑ i : Fin r, σ i ^ 2).toNNReal,
    by finiteness, fun α => ?_⟩
  refine (lintegral_mono fun ω => Finset.prod_pow_le_one_add_sum_pow _ k
    fun _ _ => zero_le).trans_eq ?_
  have hm : ∀ l, AEMeasurable (fun ω => ‖∑ i : Fin r, σ i * leafLabel (lab ω) (α l) i‖ₑ ^
      ∑ l, k l) P := fun l => (hlaw (α l)).aemeasurable.enorm.pow_const _
  rw [lintegral_add_left measurable_const, lintegral_finsetSum' _ fun l _ => hm l]
  rw [Finset.sum_congr rfl fun l _ => (hlaw (α l)).lintegral_comp
    (f := fun x => ‖x‖ₑ ^ ∑ l, k l) (by fun_prop)]
  simp

end Labels

include hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw hu hlab

/-- **The expected Gibbs series of a real observable** `Ξ` with `E ⟨|Ξ|⟩_t < ∞`: the series
converges absolutely almost surely, it is integrable, and its expectation is the
difference of the expected Gibbs averages of the positive and negative parts. -/
theorem integral_cascadeSeries_eq (n : ℕ) (t : ℝ)
    {Ξ : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ} (hΞm : ∀ P, Measurable (Ξ P))
    (hΞ : ∫⁻ ω, replicaGibbs r n σ t (fun P y => ‖Ξ P y‖ₑ) (u ω) (lab ω) ∂P ≠ ∞) :
    (∀ᵐ ω ∂P, Summable fun τ : Fin n → Fin r → ℕ => gibbsWeight(r, n, σ, t, (u ω), (lab ω); τ) *
      Ξ (fun l l' => prefixOverlap (τ l) (τ l'))
        (fun l i => leafLabel (lab ω) (τ l) i)) ∧
    Integrable (fun ω => ∑' τ : Fin n → Fin r → ℕ, gibbsWeight(r, n, σ, t, (u ω), (lab ω); τ) *
      Ξ (fun l l' => prefixOverlap (τ l) (τ l'))
        (fun l i => leafLabel (lab ω) (τ l) i)) P ∧
    ∫ ω, ∑' τ : Fin n → Fin r → ℕ, gibbsWeight(r, n, σ, t, (u ω), (lab ω); τ) *
      Ξ (fun l l' => prefixOverlap (τ l) (τ l'))
        (fun l i => leafLabel (lab ω) (τ l) i) ∂P =
      (∫⁻ ω, replicaGibbs r n σ t (fun P y => ENNReal.ofReal (Ξ P y)) (u ω) (lab ω) ∂P).toReal -
        (∫⁻ ω, replicaGibbs r n σ t (fun P y => ENNReal.ofReal (-Ξ P y))
          (u ω) (lab ω) ∂P).toReal := by
  obtain ⟨hum, hlm⟩ := measurable_branchWeight_label r D u lab hDm hu hlab
  have hm : ∀ {H : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ≥0∞},
      (∀ P, Measurable (H P)) → Measurable fun ω => replicaGibbs r n σ t H (u ω) (lab ω) :=
    measurable_replicaGibbs hum hlm t
  have hp := hm fun P => (hΞm P).ennreal_ofReal
  have hn := hm (H := fun P y => ENNReal.ofReal (-Ξ P y)) fun P => (hΞm P).neg.ennreal_ofReal
  have hle : ∀ {H : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ≥0∞},
      (∀ P y, H P y ≤ ‖Ξ P y‖ₑ) → ∫⁻ ω, replicaGibbs r n σ t H (u ω) (lab ω) ∂P ≠ ∞ := fun h =>
    ne_top_of_le_ne_top hΞ (lintegral_mono fun ω => by
      simp only [replicaGibbs_eq_tsum]
      exact tsum_le_tsum fun α => mul_le_mul_right (h _ _) _)
  have hpf := hle fun P y => Real.ofReal_le_enorm (Ξ P y)
  have hnf := hle fun P y => (Real.ofReal_le_enorm (-Ξ P y)).trans_eq (enorm_neg _)
  have hae := ((ae_cascadeMass_pos_finite r ζ nu rate 𝔡 D u hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw
    hu).and ((ae_tiltedMass_pos_finite r ζ σ nu rate 𝔡 D u lab hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw hu
      hlab t).and (ae_lt_top (hm fun P => (hΞm P).enorm) hΞ))).mono fun ω ⟨h0, ht, hω⟩ =>
    summable_and_tsum_cascadeSeries_eq r n σ t (u ω) (lab ω) Ξ
      (fun α => ne_top_of_tsum_ne_top h0.2.ne α) ht.2 hω.ne
  have hcongr := hae.mono fun ω h => h.2
  have hI := (integrable_toReal_of_lintegral_ne_top hp.aemeasurable hpf).sub
    (integrable_toReal_of_lintegral_ne_top hn.aemeasurable hnf)
  refine ⟨hae.mono fun ω h => h.1, hI.congr (hcongr.mono fun ω h => h.symm), ?_⟩
  rw [integral_congr_ae hcongr, integral_sub
    (integrable_toReal_of_lintegral_ne_top hp.aemeasurable hpf)
    (integrable_toReal_of_lintegral_ne_top hn.aemeasurable hnf),
    integral_toReal hp.aemeasurable (ae_lt_top hp hpf),
    integral_toReal hn.aemeasurable (ae_lt_top hn hnf)]

/-- **Lemma 2.5 of Panchenko for every integrable observable.** If the function `Ξ` of the overlap
pattern and the labels `η` of `n` replicas has `E ⟨|Ξ|⟩_0 < ∞`, then the Gibbs series
`⟨Ξ(Rⁿ, (ηₗᵢ - t σᵢ ζᵢ)ₗᵢ)⟩_t` converges absolutely almost surely, is integrable, and has the
expectation of `⟨Ξ(Rⁿ, η)⟩_0`. -/
theorem integral_cascadeSeries_tilt (n : ℕ) (t : ℝ)
    {Ξ : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ} (hΞm : ∀ P, Measurable (Ξ P))
    (hΞ : ∫⁻ ω, replicaGibbs r n σ 0 (fun P y => ‖Ξ P y‖ₑ) (u ω) (lab ω) ∂P ≠ ∞) :
    (∀ᵐ ω ∂P, Summable fun τ : Fin n → Fin r → ℕ => gibbsWeight(r, n, σ, t, (u ω), (lab ω); τ) *
      Ξ (fun l l' => prefixOverlap (τ l) (τ l'))
        (fun l i => leafLabel (lab ω) (τ l) i - t * σ i * ζ i)) ∧
    Integrable (fun ω => ∑' τ : Fin n → Fin r → ℕ, gibbsWeight(r, n, σ, t, (u ω), (lab ω); τ) *
      Ξ (fun l l' => prefixOverlap (τ l) (τ l'))
        (fun l i => leafLabel (lab ω) (τ l) i - t * σ i * ζ i)) P ∧
    ∫ ω, ∑' τ : Fin n → Fin r → ℕ, gibbsWeight(r, n, σ, t, (u ω), (lab ω); τ) *
      Ξ (fun l l' => prefixOverlap (τ l) (τ l'))
        (fun l i => leafLabel (lab ω) (τ l) i - t * σ i * ζ i) ∂P =
      ∫ ω, ∑' τ : Fin n → Fin r → ℕ, gibbsWeight(r, n, σ, 0, (u ω), (lab ω); τ) *
      Ξ (fun l l' => prefixOverlap (τ l) (τ l'))
        (fun l i => leafLabel (lab ω) (τ l) i) ∂P := by
  have key := fun {H : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ≥0∞}
    (hH : ∀ P, Measurable (H P)) => lintegral_replicaGibbs_tilt r ζ σ t nu rate 𝔡 D u lab h𝔡 hDm
      hD hDlaw hu hlab hζ0 hζ1 hmu hH
  have h1 := integral_cascadeSeries_eq r ζ σ nu rate 𝔡 D u lab hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw
    hu hlab n t (Ξ := fun P y => Ξ P fun l i => y l i - t * σ i * ζ i)
    (fun P => (hΞm P).comp (by fun_prop)) (by rwa [key fun P => (hΞm P).enorm])
  have h2 := integral_cascadeSeries_eq r ζ σ nu rate 𝔡 D u lab hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw
    hu hlab n 0 hΞm hΞ
  refine ⟨h1.1, h1.2.1, h1.2.2.trans ?_⟩
  rw [h2.2.2, key fun P => (hΞm P).ennreal_ofReal,
    key (H := fun P y => ENNReal.ofReal (-Ξ P y)) fun P => (hΞm P).neg.ennreal_ofReal]

/-- If an observable has mean zero under the labels of every family of leaves, its untilted
expected Gibbs series vanishes. -/
theorem integral_cascadeSeries_eq_zero (n : ℕ)
    {Ξ : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ} (hΞm : ∀ P, Measurable (Ξ P))
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hΞC : ∀ α : Fin n → Fin r → ℕ, ∫⁻ ω, ‖Ξ (fun l l' => prefixOverlap (α l) (α l'))
      (fun l i => leafLabel (lab ω) (α l) i)‖ₑ ∂P ≤ C)
    (hΞ0 : ∀ α : Fin n → Fin r → ℕ, ∫ ω, Ξ (fun l l' => prefixOverlap (α l) (α l'))
      (fun l i => leafLabel (lab ω) (α l) i) ∂P = 0) :
    ∫ ω, ∑' τ : Fin n → Fin r → ℕ, gibbsWeight(r, n, σ, 0, (u ω), (lab ω); τ) *
      Ξ (fun l l' => prefixOverlap (τ l) (τ l')) (fun l i => leafLabel (lab ω) (τ l) i) ∂P = 0 := by
  obtain ⟨hum, hlm⟩ := measurable_branchWeight_label r D u lab hDm hu hlab
  have hind := indepFun_branchWeight_leafLabel r nu rate 𝔡 D u lab h𝔡 hDm hD hDlaw hu hlab
  have hfin := (lintegral_replicaGibbs_zero_le r σ nu rate 𝔡 D u lab h𝔡 hDm hD hDlaw hu hlab
    (fun P => (hΞm P).enorm) hΞC).trans_lt hC.lt_top
  rw [(integral_cascadeSeries_eq r ζ σ nu rate 𝔡 D u lab hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw hu hlab
    n 0 hΞm hfin.ne).2.2, sub_eq_zero]
  congr 1
  rw [lintegral_replicaGibbs_zero hum hlm hind fun P => (hΞm P).ennreal_ofReal,
    lintegral_replicaGibbs_zero hum hlm hind (H := fun P y => ENNReal.ofReal (-Ξ P y))
      fun P => (hΞm P).neg.ennreal_ofReal]
  refine tsum_congr fun α => congrArg _ ?_
  have hm : Measurable fun ω => Ξ (fun l l' => prefixOverlap (α l) (α l'))
      (fun l i => leafLabel (lab ω) (α l) i) := (hΞm _).comp
    (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun i => measurable_leafLabel hlm _ _)
  have hI : Integrable (fun ω => Ξ (fun l l' => prefixOverlap (α l) (α l'))
      (fun l i => leafLabel (lab ω) (α l) i)) P :=
    ⟨hm.aestronglyMeasurable, (hΞC α).trans_lt hC.lt_top⟩
  obtain ⟨h1, h2⟩ := (integrable_iff_lintegral_ofReal_lt_top hm).1 hI
  have h := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hI
  rw [hΞ0 α] at h
  exact (ENNReal.toReal_eq_toReal_iff' h1.ne h2.ne).1 (sub_eq_zero.1 h.symm)

/-- **Lemma 2.5 of Panchenko, Eq. (2.73).** For every function `F` of the overlap pattern of `n`
replicas and all exponents `k₁, …, kₙ`, with `b = ∑ᵢ σᵢ² ζᵢ`,
`E ⟨F(Rⁿ) ∏ₗ (g(σˡ) - t b)^{kₗ}⟩_t = E ⟨F(Rⁿ) ∏ₗ g(σˡ)^{kₗ}⟩_0`.
The series on the left converges absolutely almost surely and is integrable. -/
theorem integral_cascadeSeries_prod_pow_tilt (n : ℕ) (t : ℝ)
    (F : (Fin n → Fin n → Fin (r + 1)) → ℝ) (k : Fin n → ℕ) :
    (∀ᵐ ω ∂P, Summable fun τ : Fin n → Fin r → ℕ => gibbsWeight(r, n, σ, t, (u ω), (lab ω); τ) *
      (F (fun l l' => prefixOverlap (τ l) (τ l')) * ∏ l, (∑ i : Fin r, σ i *
        leafLabel (lab ω) (τ l) i - t * ∑ i : Fin r, σ i ^ 2 * ζ i) ^ k l)) ∧
    Integrable (fun ω => ∑' τ : Fin n → Fin r → ℕ, gibbsWeight(r, n, σ, t, (u ω), (lab ω); τ) *
      (F (fun l l' => prefixOverlap (τ l) (τ l')) * ∏ l, (∑ i : Fin r, σ i *
        leafLabel (lab ω) (τ l) i - t * ∑ i : Fin r, σ i ^ 2 * ζ i) ^ k l)) P ∧
    ∫ ω, ∑' τ : Fin n → Fin r → ℕ, gibbsWeight(r, n, σ, t, (u ω), (lab ω); τ) *
      (F (fun l l' => prefixOverlap (τ l) (τ l')) * ∏ l, (∑ i : Fin r, σ i *
        leafLabel (lab ω) (τ l) i - t * ∑ i : Fin r, σ i ^ 2 * ζ i) ^ k l) ∂P =
    ∫ ω, ∑' τ : Fin n → Fin r → ℕ, gibbsWeight(r, n, σ, 0, (u ω), (lab ω); τ) *
      (F (fun l l' => prefixOverlap (τ l) (τ l')) * ∏ l, (∑ i : Fin r, σ i *
        leafLabel (lab ω) (τ l) i) ^ k l) ∂P := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun P => ‖F P‖₊
  obtain ⟨C, hC, hCk⟩ := exists_lintegral_prod_pow_cascadeEnergy_le (P := P) r σ nu rate 𝔡 D lab h𝔡
    hDm hD hDlaw hlab k
  have h := integral_cascadeSeries_tilt r ζ σ nu rate 𝔡 D u lab hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw
    hu hlab n t (Ξ := fun P y => F P * ∏ l, (∑ i : Fin r, σ i * y l i) ^ k l)
    (fun P => by fun_prop)
    ((lintegral_replicaGibbs_zero_le r σ nu rate 𝔡 D u lab h𝔡 hDm hD hDlaw hu hlab (C := M * C)
      (fun P => by fun_prop) fun α => ?_).trans_lt (ENNReal.mul_lt_top (by simp) hC.lt_top)).ne
  · have e : ∀ y : Fin r → ℝ, ∑ i : Fin r, σ i * (y i - t * σ i * ζ i) =
        ∑ i : Fin r, σ i * y i - t * ∑ i : Fin r, σ i ^ 2 * ζ i := fun y => by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simpa only [e] using h
  · refine le_trans ?_ (mul_le_mul_right (hCk α) _)
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun ω => ?_
    have hF := ENNReal.coe_le_coe.2 (hM fun l l' => prefixOverlap (α l) (α l'))
    simpa only [enorm_eq_nnnorm, nnnorm_mul, nnnorm_prod, nnnorm_pow, ENNReal.coe_mul,
      ENNReal.ofNNReal_finsetProd, ENNReal.coe_pow] using mul_le_mul_left hF _

/-- **Lemma 2.5 for `k = (1, 0, …, 0)`.** For a function `F` of the overlap pattern, the Gibbs
series of `F (g(σ^{l₀}) - t b)` with `b = ∑ᵢ σᵢ² ζᵢ` converges absolutely almost surely, is
integrable and has expectation zero. -/
theorem integral_cascadeEnergy (n : ℕ) (t : ℝ) (F : (Fin n → Fin n → Fin (r + 1)) → ℝ)
    (l₀ : Fin n) :
    (∀ᵐ ω ∂P, Summable fun τ : Fin n → Fin r → ℕ => gibbsWeight(r, n, σ, t, (u ω), (lab ω); τ) *
      (F (fun l l' => prefixOverlap (τ l) (τ l')) *
        (∑ i : Fin r, σ i * leafLabel (lab ω) (τ l₀) i - t * ∑ i : Fin r, σ i ^ 2 * ζ i))) ∧
    Integrable (fun ω => ∑' τ : Fin n → Fin r → ℕ, gibbsWeight(r, n, σ, t, (u ω), (lab ω); τ) *
      (F (fun l l' => prefixOverlap (τ l) (τ l')) *
        (∑ i : Fin r, σ i * leafLabel (lab ω) (τ l₀) i - t * ∑ i : Fin r, σ i ^ 2 * ζ i))) P ∧
    ∫ ω, ∑' τ : Fin n → Fin r → ℕ, gibbsWeight(r, n, σ, t, (u ω), (lab ω); τ) *
      (F (fun l l' => prefixOverlap (τ l) (τ l')) *
        (∑ i : Fin r, σ i * leafLabel (lab ω) (τ l₀) i - t * ∑ i : Fin r, σ i ^ 2 * ζ i)) ∂P =
      0 := by
  have hone : ∀ x : Fin n → ℝ, ∏ l, x l ^ (Pi.single l₀ 1 : Fin n → ℕ) l = x l₀ := fun x => by
    rw [Fintype.prod_eq_single l₀ fun l hl => by simp [hl]]
    simp
  have hlaw := hasLaw_cascadeEnergy (P := P) r σ nu rate 𝔡 D lab h𝔡 hDm hD hDlaw hlab
  obtain ⟨M, hM⟩ := Finite.exists_le fun P => ‖F P‖₊
  have h := integral_cascadeSeries_prod_pow_tilt r ζ σ nu rate 𝔡 D u lab hζ0 hζ1 hmono hmu h𝔡 hDm
    hD hDlaw hu hlab n t F (Pi.single l₀ 1)
  simp only [hone] at h
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  refine integral_cascadeSeries_eq_zero r ζ σ nu rate 𝔡 D u lab hζ0 hζ1 hmono hmu h𝔡 hDm hD hDlaw
    hu hlab n (Ξ := fun P y => F P * ∑ i : Fin r, σ i * y l₀ i) (fun P => by fun_prop)
    (C := M * ∫⁻ x, ‖x‖ₑ ∂gaussianReal 0 (∑ i : Fin r, σ i ^ 2).toNNReal)
    (ENNReal.mul_ne_top (by simp) (IsGaussian.integrable_id.2.ne)) (fun α => ?_) fun α => ?_
  · rw [← (hlaw (α l₀)).lintegral_comp (by fun_prop), ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun ω => ?_
    rw [enorm_mul]
    exact mul_le_mul_left (ENNReal.coe_le_coe.2 (hM _)) _
  · rw [integral_const_mul, (hlaw (α l₀)).integral_eq, integral_id_gaussianReal, mul_zero]

end Setting

end SpinGlasses
