/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.BolthausenSznitman.CascadeLeafPermutation
public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.Tree.CascadeGibbsAverage
public import LeanMachineLearning.ForMathlib.Probability.Independence.IndepFstSndInfinitePi

/-!
# Bolthausen--Sznitman invariance of the Gibbs measure of a Ruelle cascade

The Gibbs average `⟨·⟩_t` of the Ruelle probability cascade with vertex data `D` for the Gaussian
field `g(α) = ∑ᵢ σᵢ (label of α at level i)`, tilted by `exp (t g)`. Lemma 2.5 of Panchenko says
that the tilt, compensated by the shift `g ↦ g - t b`, does not change the expected Gibbs average of
a function of the overlaps and of the field. As in the book, it is deduced here from the random
permutation of the leaves of Theorem 2.11 (`exists_perm_identDistrib_cascadeBranchWeight_tilt`), for
every nonnegative measurable function of the overlaps and of the single labels. The real-valued form
is in `CascadeRealInvariance.lean`.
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

omit [IsProbabilityMeasure P] in
/-- **Invariance in law of the Gibbs averages under the tilt.**  For any family of measurable
functions `H j` of the overlap pattern and of the labels of `n j` replicas, the Gibbs averages at
`t` with the labels shifted by `t σᵢ ζᵢ` have, jointly, the law of the Gibbs averages at `0`.  The
random permutation of the leaves (`exists_perm_identDistrib_cascadeBranchWeight_tilt`) changes only
the order of summation in a Gibbs average. -/
theorem identDistrib_replicaGibbs_tilt {J : Type*} (n : J → ℕ)
    {H : ∀ j, (Fin (n j) → Fin (n j) → Fin (r + 1)) → (Fin (n j) → Fin r → ℝ) → ℝ≥0∞}
    (hH : ∀ j Q, Measurable (H j Q)) :
    IdentDistrib
      (fun ω j => replicaGibbs r (n j) σ t
        (fun Q y => H j Q fun l i => y l i - t * σ i * ζ i) (u ω) (lab ω))
      (fun ω j => replicaGibbs r (n j) σ 0 (H j) (u ω) (lab ω)) P P := by
  obtain ⟨π, -, hπo, hπ⟩ := exists_perm_identDistrib_cascadeBranchWeight_tilt r h𝔡 hDm hD hDlaw
    hu hlab hζ0 hζ1 hmu σ t
  have hΨ : Measurable fun (x : (Fin r → ℕ) → ℝ≥0∞ × (Fin r → ℝ)) j =>
      (∑' α : Fin (n j) → Fin r → ℕ, (∏ l, (x (α l)).1) *
        H j (fun l l' => prefixOverlap (α l) (α l')) fun l => (x (α l)).2) /
        (∑' α, (x α).1) ^ n j := by
    refine measurable_pi_iff.2 fun j => (Measurable.tsum fun α => ?_).div
      ((Measurable.tsum fun α => by fun_prop).pow_const _)
    have := hH j fun l l' => prefixOverlap (α l) (α l')
    fun_prop
  convert hπ.comp hΨ using 1
  · funext ω j
    -- the constant of the tilt cancels, and `π` permutes the leaves
    set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(t ^ 2 / 2 * ∑ i : Fin r, σ i ^ 2 * ζ i)))
    have hc : c ^ n j ≠ 0 := pow_ne_zero _ (by simp [c, Real.exp_pos])
    have hexp : ∀ x : ℝ, ENNReal.ofReal (Real.exp (x - t ^ 2 / 2 * ∑ i : Fin r, σ i ^ 2 * ζ i)) =
        ENNReal.ofReal (Real.exp x) * c := fun x => by
      rw [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hnum : ∀ α : Fin (n j) → Fin r → ℕ, (∏ l, cascadeBranchWeight (u ω) (π ω (α l)) *
        (ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel (lab ω) (π ω (α l)) i)) * c)) =
        (∏ l, cascadeBranchWeight (u ω) (π ω (α l)) * ENNReal.ofReal (Real.exp
          (t * ∑ i : Fin r, σ i * leafLabel (lab ω) (π ω (α l)) i))) * c ^ n j := fun α => by
      simp [← mul_assoc, Finset.prod_mul_distrib]
    rw [replicaGibbs_def, ← ((Equiv.refl (Fin (n j))).arrowCongr (π ω)).tsum_eq,
      ← (π ω).tsum_eq fun β => cascadeBranchWeight (u ω) β *
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel (lab ω) β i)),
      ← ENNReal.mul_div_mul_right _ _ hc (by finiteness), ← mul_pow, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_mul_right]
    simp only [Function.comp_apply, hexp, hnum, hπo, Equiv.arrowCongr_apply, Equiv.refl_symm,
      Equiv.coe_refl, Function.comp_id, mul_assoc, mul_comm (c ^ n j)]
  · funext ω j
    simp [replicaGibbs_def]

omit [IsProbabilityMeasure P] in
/-- **The invariance behind Lemma 2.5 of Panchenko.** For every `[0, ∞]`-valued function `H` of the
overlap pattern and, measurably, of the labels `η` of `n` replicas,
`E ⟨H(Rⁿ, (ηₗᵢ - t σᵢ ζᵢ)ₗᵢ)⟩_t = E ⟨H(Rⁿ, η)⟩_0`. In particular the expected Gibbs average of a
function of the overlaps alone does not depend on `t`. -/
theorem lintegral_replicaGibbs_tilt {n : ℕ}
    {H : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ≥0∞}
    (hH : ∀ Q, Measurable (H Q)) :
    ∫⁻ ω, replicaGibbs r n σ t (fun Q y => H Q fun l i => y l i - t * σ i * ζ i) (u ω) (lab ω) ∂P =
      ∫⁻ ω, replicaGibbs r n σ 0 H (u ω) (lab ω) ∂P :=
  ((identDistrib_replicaGibbs_tilt r ζ σ t nu rate 𝔡 D u lab h𝔡 hDm hD hDlaw hu hlab hζ0 hζ1 hmu
    (J := Unit) (fun _ => n) fun _ => hH).comp (measurable_pi_apply ())).lintegral_eq

end Model

end SpinGlasses
