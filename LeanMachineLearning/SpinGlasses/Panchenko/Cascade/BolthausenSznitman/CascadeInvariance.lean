/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.BolthausenSznitman.CascadeReplicaLaw
public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.Tree.CascadeGibbsAverage
public import LeanMachineLearning.ForMathlib.Probability.Independence.IndepFstSndInfinitePi

/-!
# Bolthausen--Sznitman invariance of the Gibbs measure of a Ruelle cascade

The Gibbs average `⟨·⟩_t` of the Ruelle probability cascade with vertex data `D` for the Gaussian
field `g(α) = ∑ᵢ σᵢ (label of α at level i)`, tilted by `exp (t g)`. Lemma 2.5 of Panchenko says
that the tilt, compensated by the shift `g ↦ g - t b`, does not change the expected Gibbs average of
a function of the overlaps and of the field. It is deduced here, for every nonnegative measurable
function of the overlaps and of the single labels, from the equality in law of replica sums
(`identDistrib_cascadeReplicaSum_tilt`). The real-valued form is in `CascadeRealInvariance.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SpinGlasses

section Model

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (r : ℕ)
  (ζ σ : ℕ → ℝ) (t : ℝ) (nu : (p : ℕ) → ℕ → Measure ℝ) [∀ p k, IsProbabilityMeasure (nu p k)]
  (rate : (p : ℕ) → ℕ → ℝ≥0) (𝔡 : ℕ → Measure ((ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ)))
  (D : (Σ p : ℕ, Fin p → ℕ) → Ω → (ℕ → ℕ × (ℕ → ℝ)) × (ℕ → ℝ))
  (u : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞) (lab : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ)

/-- The branch weight of a leaf is a measurable function of the blocks of the vertices. -/
theorem measurable_branchWeight_blocks {r : ℕ} (α : Fin r → ℕ) :
    Measurable fun b : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℕ × (ℕ → ℝ) =>
      cascadeBranchWeight (fun p γ m => nthLargestAtom m (poissonCountingMeasure
        (fun k => (b ⟨p, γ⟩ k).1) (fun k l => (b ⟨p, γ⟩ k).2 l))) α :=
  Finset.measurable_prod _ fun _ _ => (measurable_nthLargestAtom _).comp
    (measurable_poissonCountingMeasure.comp (measurable_pi_apply _))

omit [IsProbabilityMeasure P] in
/-- The branch weights and the labels are measurable functions of the vertex data. -/
theorem measurable_branchWeight_label (hDm : ∀ v, Measurable (D v))
    (hu : u = fun ω p γ m => nthLargestAtom m (poissonCountingMeasure
      (fun k => ((D ⟨p, γ⟩ ω).1 k).1) (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l)))
    (hlab : lab = fun ω p γ k => (D ⟨p, γ⟩ ω).2 k) :
    (∀ α : Fin r → ℕ, Measurable fun ω => cascadeBranchWeight (u ω) α) ∧
      ∀ p γ k, Measurable fun ω => lab ω p γ k := by
  have hb : Measurable fun ω (v : Σ p : ℕ, Fin p → ℕ) => (D v ω).1 :=
    measurable_pi_iff.2 fun v => (hDm v).fst
  subst hu hlab
  refine ⟨fun α => ?_, fun p γ k => by have := hDm ⟨p, γ⟩; fun_prop⟩
  have h := (measurable_branchWeight_blocks α).comp hb
  exact h

/-- **The branch weights and the labels are independent**, for labels of any law `τ`. -/
theorem indepFun_branchWeight_leafLabel {τ : Measure ℝ} [IsProbabilityMeasure τ]
    (h𝔡 : ∀ p, 𝔡 p = (Measure.infinitePi fun k =>
      Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
        (Measure.infinitePi fun _ : ℕ => τ))
    (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
    (hu : u = fun ω p γ m => nthLargestAtom m (poissonCountingMeasure
      (fun k => ((D ⟨p, γ⟩ ω).1 k).1) (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l)))
    (hlab : lab = fun ω p γ k => (D ⟨p, γ⟩ ω).2 k) :
    IndepFun (fun ω (α : Fin r → ℕ) => cascadeBranchWeight (u ω) α)
      (fun ω (α : Fin r → ℕ) i => leafLabel (lab ω) α i) P := by
  obtain ⟨-, -, hind⟩ := hasLaw_indepFun_fst_snd_of_iIndepFun D hDm hD
    (fun v => Measure.infinitePi fun k =>
      Po(rate v.1 k).prod (Measure.infinitePi fun _ : ℕ => nu v.1 k))
    (fun _ => Measure.infinitePi fun _ : ℕ => τ)
    (fun v => by rw [← h𝔡 v.1]; exact hDlaw v)
  have hψ : Measurable fun (ℓ : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ) (α : Fin r → ℕ) (i : Fin r) =>
      ℓ ⟨i, Fin.take i i.isLt.le α⟩ (α i) := by fun_prop
  subst hu hlab
  exact hind.comp (measurable_pi_iff.2 fun α => measurable_branchWeight_blocks α) hψ

variable (h𝔡 : ∀ p, 𝔡 p = (Measure.infinitePi fun k =>
    Po(rate p k).prod (Measure.infinitePi fun _ : ℕ => nu p k)).prod
      (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
  (hDm : ∀ v, Measurable (D v)) (hD : iIndepFun D P) (hDlaw : ∀ v, HasLaw (D v) (𝔡 v.1) P)
  (hu : u = fun ω p γ m => nthLargestAtom m (poissonCountingMeasure
    (fun k => ((D ⟨p, γ⟩ ω).1 k).1) (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l)))
  (hlab : lab = fun ω p γ k => (D ⟨p, γ⟩ ω).2 k)

include h𝔡 hDm hD hDlaw hu hlab

/-- If the labels of every family of leaves give a test a mean at most `C`, its untilted expected
Gibbs average is at most `C`. -/
theorem lintegral_replicaGibbs_zero_le {n : ℕ}
    {H : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ≥0∞} (hH : ∀ P, Measurable (H P))
    {C : ℝ≥0∞} (hC : ∀ α : Fin n → Fin r → ℕ, ∫⁻ ω, H (fun l l' => prefixOverlap (α l) (α l'))
      (fun l i => leafLabel (lab ω) (α l) i) ∂P ≤ C) :
    ∫⁻ ω, replicaGibbs r n σ 0 H (u ω) (lab ω) ∂P ≤ C := by
  obtain ⟨hum, hlm⟩ := measurable_branchWeight_label r D u lab hDm hu hlab
  have hind := indepFun_branchWeight_leafLabel r nu rate 𝔡 D u lab h𝔡 hDm hD hDlaw hu hlab
  have h1 := lintegral_replicaGibbs_zero (n := n) (σ := σ) hum hlm hind (H := fun _ _ => 1)
    fun _ => measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at h1
  rw [lintegral_replicaGibbs_zero hum hlm hind hH]
  refine (tsum_le_tsum fun α => mul_le_mul_right (hC α) _).trans ?_
  rw [ENNReal.tsum_mul_right, ← h1]
  refine (mul_le_mul_left ((lintegral_mono fun ω => replicaGibbs_le r n σ 0 (C := 1)
    (fun _ _ => le_rfl) (u ω) (lab ω)).trans_eq (by simp)) C).trans_eq (one_mul C)

variable (hζ0 : ∀ p, 0 < ζ p) (hζ1 : ∀ p, ζ p < 1)
  (hmu : ∀ p, zetaPoissonMeasure (ζ p) = Measure.sum fun k => (rate p k : ℝ≥0∞) • nu p k)

include hζ0 hζ1 hmu

/-- **Invariance in law of the Gibbs averages under the tilt, for product tests.** For any family of
functions of the overlap patterns times products of functions of single labels, the Gibbs averages
at `t` with the labels shifted by `t σᵢ ζᵢ` have, jointly, the law of the Gibbs averages at `0`. -/
theorem identDistrib_replicaGibbs_tilt {J : Type} (n : J → ℕ)
    (F : ∀ j, (Fin (n j) → Fin (n j) → Fin (r + 1)) → ℝ≥0∞)
    (a : ∀ j, Fin (n j) → ℕ → ℝ → ℝ≥0∞) (ha : ∀ j l i, Measurable (a j l i)) :
    IdentDistrib
      (fun ω j => replicaGibbs r (n j) σ t
        (fun P y => F j P * ∏ l, ∏ i : Fin r, a j l i (y l i - t * σ i * ζ i)) (u ω) (lab ω))
      (fun ω j => replicaGibbs r (n j) σ 0
        (fun P y => F j P * ∏ l, ∏ i : Fin r, a j l i (y l i)) (u ω) (lab ω)) P P := by
  subst hu hlab
  have h := identDistrib_cascadeReplicaSum_tilt (P := P) r ζ σ t hζ0 hζ1 nu rate hmu 𝔡 h𝔡 D hDm
    hD hDlaw (X := (Σ j, Fin (n j) → Fin (n j) → Fin (r + 1)) × Bool) (fun x => Fin (n x.1.1))
    (fun x l l' => (x.1.2 l l').val) (fun x => if x.2 then a x.1.1 else fun _ _ _ => 1)
    fun x l i => by
      by_cases hx : x.2
      · simp only [hx, ite_true]; exact ha _ l i
      · simp only [hx]; exact measurable_const
  have hΨ : Measurable fun (z : (Σ j, Fin (n j) → Fin (n j) → Fin (r + 1)) × Bool → ℝ≥0∞) j =>
      (∑ P : Fin (n j) → Fin (n j) → Fin (r + 1), F j P * z (⟨j, P⟩, true)) /
        ∑ P : Fin (n j) → Fin (n j) → Fin (r + 1), z (⟨j, P⟩, false) := by fun_prop
  convert h.comp hΨ using 1
  · funext ω j
    rw [replicaGibbs_eq_div]
    rfl
  · funext ω j
    have := replicaGibbs_eq_div r (n j) σ ζ 0 (F j) (a j) (fun p γ m => nthLargestAtom m
      (poissonCountingMeasure (fun k => ((D ⟨p, γ⟩ ω).1 k).1) (fun k l => ((D ⟨p, γ⟩ ω).1 k).2 l)))
      (fun p γ k => (D ⟨p, γ⟩ ω).2 k)
    simp only [zero_mul, sub_zero, tiltTest_zero] at this
    exact this

/-- **The invariance behind Lemma 2.5 of Panchenko.** For every `[0, ∞]`-valued function `H` of the
overlap pattern and, measurably, of the labels `η` of `n` replicas,
`E ⟨H(Rⁿ, (ηₗᵢ - t σᵢ ζᵢ)ₗᵢ)⟩_t = E ⟨H(Rⁿ, η)⟩_0`. In particular the expected Gibbs average of a
function of the overlaps alone does not depend on `t`. -/
theorem lintegral_replicaGibbs_tilt {n : ℕ}
    {H : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ≥0∞}
    (hH : ∀ P, Measurable (H P)) :
    ∫⁻ ω, replicaGibbs r n σ t (fun P y => H P fun l i => y l i - t * σ i * ζ i) (u ω) (lab ω) ∂P =
      ∫⁻ ω, replicaGibbs r n σ 0 H (u ω) (lab ω) ∂P := by
  obtain ⟨hum, hlm⟩ := measurable_branchWeight_label r D u lab hDm hu hlab
  refine lintegral_replicaGibbs_congr_of_prod hum hlm t 0 (fun i => t * σ i * ζ i)
    (fun F a ha => ?_) hH
  have h := ((identDistrib_replicaGibbs_tilt r ζ σ t nu rate 𝔡 D u lab h𝔡 hDm hD hDlaw hu hlab
    hζ0 hζ1 hmu (J := Unit) (fun _ => n) (fun _ => F)
    (fun _ l i => if h : i < r then a l ⟨i, h⟩ else 1) fun _ l i => by
      split_ifs; exacts [ha _ _, measurable_one]).comp (measurable_pi_apply ())).lintegral_eq
  simpa using h

end Model

end SpinGlasses
