/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.Tree.CascadeReplicaSum

/-!
# Gibbs averages of functions of the overlaps and the labels of a cascade

The Gibbs average `⟨H⟩_t` of a `[0, ∞]`-valued function `H` of the overlap pattern and of the labels
of `n` replicas, for the leaf weights `w(α) exp (t g(α))`.

* `replicaGibbs_eq_div`: for a product test it is a quotient of sums of replica sums; this is how
  the invariance of the replica sums applies to it.
* `lintegral_replicaGibbs_congr_of_prod`: the expected Gibbs averages of all measurable `H` are
  determined by those of the product tests.
* `lintegral_replicaGibbs_zero`: for `t = 0`, and weights independent of the labels, the expectation
  of the weights and that of the observable separate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SpinGlasses

/-- The Gibbs average `⟨H(Rⁿ, η)⟩_t` of a function `H` of the overlap pattern `Rₗₗ' = αˡ ∧ αˡ'`
(the length of the common prefix) and of the labels `ηₗᵢ = label of αˡ at level i` of `n` replicas,
for the leaf weights `w(α) exp (t g(α))`, where `g(α) = ∑ᵢ σᵢ (label of α at level i)`. -/
noncomputable def replicaGibbs (r n : ℕ) (σ : ℕ → ℝ) (t : ℝ)
    (H : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ≥0∞)
    (u : (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞) (lab : (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ) : ℝ≥0∞ :=
  (∑' α : Fin n → Fin r → ℕ, (∏ l, cascadeBranchWeight u (α l) *
      ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab (α l) i))) *
    H (fun l l' => prefixOverlap (α l) (α l')) fun l i => leafLabel lab (α l) i) /
  (∑' α : Fin r → ℕ, cascadeBranchWeight u α *
    ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab α i))) ^ n

/-- The defining formula of `replicaGibbs`, for rewriting. -/
theorem replicaGibbs_def (r n : ℕ) (σ : ℕ → ℝ) (t : ℝ)
    (H : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ≥0∞)
    (u : (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞) (lab : (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ) :
    replicaGibbs r n σ t H u lab =
      (∑' α : Fin n → Fin r → ℕ, (∏ l, cascadeBranchWeight u (α l) *
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab (α l) i))) *
      H (fun l l' => prefixOverlap (α l) (α l')) fun l i => leafLabel lab (α l) i) /
    (∑' α : Fin r → ℕ, cascadeBranchWeight u α *
      ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab α i))) ^ n := rfl

/-- **The Gibbs average of a product test as a ratio of replica sums.** -/
theorem replicaGibbs_eq_div (r n : ℕ) (σ ζ : ℕ → ℝ) (t : ℝ)
    (F : (Fin n → Fin n → Fin (r + 1)) → ℝ≥0∞) (a : Fin n → ℕ → ℝ → ℝ≥0∞)
    (u : (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞) (lab : (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ) :
    replicaGibbs r n σ t (fun P y => F P * ∏ l, ∏ i : Fin r, a l i (y l i - t * σ i * ζ i)) u lab =
      (∑ P : Fin n → Fin n → Fin (r + 1), F P * replicaSum r (fun l l' => (P l l').val)
          (fun l i => tiltTest (t * σ i) (ζ i) (a l i)) u lab) /
      ∑ P : Fin n → Fin n → Fin (r + 1), replicaSum r (fun l l' => (P l l').val)
          (fun _ i => tiltTest (t * σ i) (ζ i) (fun _ => 1)) u lab := by
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(t ^ 2 / 2 * ∑ i : Fin r, σ i ^ 2 * ζ i))) with hc
  have hc0 : c ≠ 0 := by simp [hc, Real.exp_pos]
  have h2 := sum_replicaSum_tilt_pattern r n σ ζ t (fun _ _ => fun _ => 1) u lab fun _ => 1
  simp only [one_mul, Finset.prod_const_one, mul_one] at h2
  rw [sum_replicaSum_tilt_pattern r n σ ζ t a u lab F, h2,
    ENNReal.tsum_pi_prod fun _ α => cascadeBranchWeight u α *
      ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab α i))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.mul_div_mul_left _ _ (pow_ne_zero n hc0) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    replicaGibbs_def]
  congr 1
  refine tsum_congr fun α => ?_
  simp only [Finset.prod_mul_distrib]
  ring

/-- A Gibbs average of a function bounded by `C` is bounded by `C`. -/
theorem replicaGibbs_le (r n : ℕ) (σ : ℕ → ℝ) (t : ℝ)
    {H : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ≥0∞} {C : ℝ≥0∞}
    (hH : ∀ P y, H P y ≤ C)
    (u : (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞) (lab : (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ) :
    replicaGibbs r n σ t H u lab ≤ C := by
  rw [replicaGibbs_def]
  refine ENNReal.div_le_of_le_mul ((tsum_le_tsum fun α => mul_le_mul_right (hH _ _) _).trans_eq ?_)
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_pi_prod fun _ α => cascadeBranchWeight u α *
    ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab α i))]
  simp [mul_comm]

/-- The Gibbs average as one sum over the families of leaves. -/
theorem replicaGibbs_eq_tsum (r n : ℕ) (σ : ℕ → ℝ) (t : ℝ)
    (H : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ≥0∞)
    (u : (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞) (lab : (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ) :
    replicaGibbs r n σ t H u lab = ∑' α : Fin n → Fin r → ℕ, (∏ l, cascadeBranchWeight u (α l) *
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab (α l) i))) /
      (∑' α : Fin r → ℕ, cascadeBranchWeight u α *
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel lab α i))) ^ n *
      H (fun l l' => prefixOverlap (α l) (α l')) fun l i => leafLabel lab (α l) i := by
  rw [replicaGibbs_def, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun α => by rw [div_eq_mul_inv]; ring

section Law

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r n : ℕ} {σ : ℕ → ℝ}
  {u : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ≥0∞} {lab : Ω → (p : ℕ) → (Fin p → ℕ) → ℕ → ℝ}
  (hum : ∀ α : Fin r → ℕ, Measurable fun ω => cascadeBranchWeight (u ω) α)
  (hlm : ∀ p γ k, Measurable fun ω => lab ω p γ k)

include hlm in
/-- The label of a leaf at a level is measurable. -/
theorem measurable_leafLabel (α : Fin r → ℕ) (i : Fin r) :
    Measurable fun ω => leafLabel (lab ω) α i := by
  simpa only [leafLabel_def] using hlm _ _ _

include hum hlm in
/-- The Gibbs weight of a family of leaves is measurable. -/
theorem measurable_gibbsCoeff (t : ℝ) (α : Fin n → Fin r → ℕ) :
    Measurable fun ω => (∏ l, cascadeBranchWeight (u ω) (α l) *
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel (lab ω) (α l) i))) /
      (∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α *
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel (lab ω) α i))) ^ n := by
  have hw : ∀ α : Fin r → ℕ, Measurable fun ω => cascadeBranchWeight (u ω) α *
      ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel (lab ω) α i)) := fun α => by
    have := measurable_leafLabel hlm α
    have := hum α
    fun_prop
  exact (Finset.measurable_prod _ fun l _ => hw (α l)).div ((Measurable.tsum hw).pow_const n)

include hum hlm in
/-- The Gibbs average of a measurable function of the labels is measurable. -/
theorem measurable_replicaGibbs (t : ℝ)
    {H : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ≥0∞}
    (hH : ∀ P, Measurable (H P)) : Measurable fun ω => replicaGibbs r n σ t H (u ω) (lab ω) := by
  simp_rw [replicaGibbs_eq_tsum]
  exact Measurable.tsum fun α => (measurable_gibbsCoeff hum hlm t α).mul ((hH _).comp
    (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun i => measurable_leafLabel hlm _ _))

include hum hlm in
/-- **Two expected Gibbs averages agree if they agree on product tests.** For each of the finitely
many overlap patterns, the expected Gibbs average of a function of the labels is the integral
against a finite measure on `ℝ^{n r}`, and such a measure is determined by its values on boxes. -/
theorem lintegral_replicaGibbs_congr_of_prod [IsFiniteMeasure P] (t s : ℝ) (c : Fin r → ℝ)
    (h : ∀ (F : (Fin n → Fin n → Fin (r + 1)) → ℝ≥0∞) (a : Fin n → Fin r → ℝ → ℝ≥0∞),
      (∀ l i, Measurable (a l i)) →
      ∫⁻ ω, replicaGibbs r n σ t (fun P y => F P * ∏ l, ∏ i, a l i (y l i - c i)) (u ω) (lab ω) ∂P =
        ∫⁻ ω, replicaGibbs r n σ s (fun P y => F P * ∏ l, ∏ i, a l i (y l i)) (u ω) (lab ω) ∂P)
    {H : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ≥0∞}
    (hH : ∀ P, Measurable (H P)) :
    ∫⁻ ω, replicaGibbs r n σ t (fun P y => H P fun l i => y l i - c i) (u ω) (lab ω) ∂P =
      ∫⁻ ω, replicaGibbs r n σ s H (u ω) (lab ω) ∂P := by
  -- the expected law of the labels of the replicas with the overlap pattern `Q`
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ → (Fin r → ℝ) → (Fin n → Fin n → Fin (r + 1)) →
      Measure (Fin n × Fin r → ℝ), ∀ t c Q (f : (Fin n × Fin r → ℝ) → ℝ≥0∞), Measurable f →
      ∫⁻ y, f y ∂ν t c Q = ∫⁻ ω, replicaGibbs r n σ t
        (fun P y => if P = Q then f fun p => y p.1 p.2 - c p.2 else 0) (u ω) (lab ω) ∂P := by
    refine ⟨fun t c Q => Measure.sum fun α : Fin n → Fin r → ℕ => (P.withDensity fun ω =>
      (∏ l, cascadeBranchWeight (u ω) (α l) *
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel (lab ω) (α l) i))) /
      (∑' α : Fin r → ℕ, cascadeBranchWeight (u ω) α *
        ENNReal.ofReal (Real.exp (t * ∑ i : Fin r, σ i * leafLabel (lab ω) α i))) ^ n *
      if (fun l l' => prefixOverlap (α l) (α l')) = Q then 1 else 0).map
        fun ω p => leafLabel (lab ω) (α p.1) p.2 - c p.2, fun t c Q f hf => ?_⟩
    have hm := fun α : Fin n → Fin r → ℕ => measurable_gibbsCoeff (σ := σ) hum hlm t α
    have hl : ∀ α : Fin n → Fin r → ℕ, Measurable fun ω (p : Fin n × Fin r) =>
        leafLabel (lab ω) (α p.1) p.2 - c p.2 := fun α =>
      measurable_pi_iff.2 fun p => (measurable_leafLabel hlm _ _).sub_const _
    simp_rw [replicaGibbs_eq_tsum]
    rw [lintegral_sum_measure, lintegral_tsum]
    swap
    · refine fun α => ((hm α).mul ?_).aemeasurable
      split_ifs
      exacts [hf.comp (hl α), measurable_const]
    refine tsum_congr fun α => ?_
    rw [lintegral_map hf (hl α)]
    refine (lintegral_withDensity_eq_lintegral_mul _ ((hm α).mul_const _)
      (hf.comp (hl α))).trans (lintegral_congr fun ω => ?_)
    by_cases hQ : (fun l l' => prefixOverlap (α l) (α l')) = Q <;> simp [hQ]
  have hνeq : ∀ Q, ν t c Q = ν s 0 Q := fun Q => by
    have hbox : ∀ S : Fin n × Fin r → Set ℝ, (∀ p, MeasurableSet (S p)) →
        ν t c Q (univ.pi S) = ν s 0 Q (univ.pi S) := fun S hS => by
      have hSm := MeasurableSet.univ_pi hS
      have hind : ∀ (P : Fin n → Fin n → Fin (r + 1)) (y : Fin n × Fin r → ℝ),
          (if P = Q then (univ.pi S).indicator (1 : (Fin n × Fin r → ℝ) → ℝ≥0∞) y else 0) =
          (if P = Q then 1 else 0) * ∏ l, ∏ i, (S (l, i)).indicator (1 : ℝ → ℝ≥0∞) (y (l, i)) :=
        fun P y => by
          rw [← Fintype.prod_prod_type' fun l i => (S (l, i)).indicator (1 : ℝ → ℝ≥0∞) (y (l, i)),
            ite_mul, one_mul, zero_mul]
          congr 1
          by_cases hy : y ∈ univ.pi S
          · rw [indicator_of_mem hy, Pi.one_apply, Finset.prod_eq_one]
            exact fun p _ => indicator_of_mem (hy p (mem_univ p)) _
          · obtain ⟨p, hp⟩ : ∃ p, y p ∉ S p := by simpa [mem_univ_pi] using hy
            rw [indicator_of_notMem hy, Finset.prod_eq_zero (Finset.mem_univ p)
              (indicator_of_notMem hp _)]
      rw [← lintegral_indicator_one hSm, ← lintegral_indicator_one hSm,
        hν _ _ _ _ (measurable_one.indicator hSm), hν _ _ _ _ (measurable_one.indicator hSm)]
      simp_rw [hind]
      simpa using h (fun P => if P = Q then 1 else 0)
        (fun l i => (S (l, i)).indicator 1) fun l i => measurable_one.indicator (hS _)
    have hfin : IsFiniteMeasure (ν t c Q) := ⟨by
      rw [← lintegral_one, hν _ _ _ _ measurable_const]
      exact (lintegral_mono fun ω => replicaGibbs_le r n σ t (C := 1)
        (fun P y => by split_ifs <;> simp) _ _).trans_lt (by simp [measure_lt_top])⟩
    refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
    · rintro _ ⟨S, hS, rfl⟩
      exact hbox S fun p => hS p (mem_univ p)
    · simpa using hbox (fun _ => univ) fun _ => MeasurableSet.univ
  -- sum over the finitely many overlap patterns
  have hsum : ∀ (t : ℝ) (c : Fin r → ℝ), ∫⁻ ω, replicaGibbs r n σ t
      (fun P y => H P fun l i => y l i - c i) (u ω) (lab ω) ∂P =
      ∑ Q, ∫⁻ y, H Q (fun l i => y (l, i)) ∂ν t c Q := fun t c => by
    have hHm : ∀ Q, Measurable fun y : Fin n × Fin r → ℝ => H Q fun l i => y (l, i) := fun Q =>
      (hH Q).comp (by fun_prop)
    simp_rw [hν _ _ _ _ (hHm _)]
    rw [← lintegral_finsetSum _ fun Q _ => measurable_replicaGibbs hum hlm t fun P => by
      split_ifs
      exacts [(hH Q).comp (by fun_prop), measurable_const]]
    refine lintegral_congr fun ω => ?_
    simp_rw [replicaGibbs_eq_tsum]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
    refine tsum_congr fun α => ?_
    rw [← Finset.mul_sum, Finset.sum_ite_eq Finset.univ _ fun Q => H Q _]
    simp
  have h0 := hsum s 0
  simp only [Pi.zero_apply, sub_zero] at h0
  rw [hsum, h0]
  simp_rw [hνeq]

include hum hlm in
/-- **Without the tilt the weights and the labels separate**: at `t = 0` the expected Gibbs average
is a sum over the families of leaves of the mean Gibbs weight times the mean of the observable under
the labels of the family. -/
theorem lintegral_replicaGibbs_zero
    (hind : IndepFun (fun ω (α : Fin r → ℕ) => cascadeBranchWeight (u ω) α)
      (fun ω (α : Fin r → ℕ) i => leafLabel (lab ω) α i) P)
    {H : (Fin n → Fin n → Fin (r + 1)) → (Fin n → Fin r → ℝ) → ℝ≥0∞}
    (hH : ∀ P, Measurable (H P)) :
    ∫⁻ ω, replicaGibbs r n σ 0 H (u ω) (lab ω) ∂P = ∑' α : Fin n → Fin r → ℕ,
      (∫⁻ ω, (∏ l, cascadeBranchWeight (u ω) (α l)) /
        (∑' β : Fin r → ℕ, cascadeBranchWeight (u ω) β) ^ n ∂P) *
      ∫⁻ ω, H (fun l l' => prefixOverlap (α l) (α l'))
        (fun l i => leafLabel (lab ω) (α l) i) ∂P := by
  simp_rw [replicaGibbs_eq_tsum, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one]
  have hw : ∀ α : Fin n → Fin r → ℕ, Measurable fun w : (Fin r → ℕ) → ℝ≥0∞ =>
      (∏ l, w (α l)) / (∑' β, w β) ^ n := fun α => by fun_prop
  have hl : ∀ α : Fin n → Fin r → ℕ, Measurable fun y : (Fin r → ℕ) → Fin r → ℝ =>
      H (fun l l' => prefixOverlap (α l) (α l')) fun l i => y (α l) i := fun α =>
    (hH _).comp (by fun_prop)
  have hum' : Measurable fun ω (α : Fin r → ℕ) => cascadeBranchWeight (u ω) α :=
    measurable_pi_iff.2 hum
  have hlm' : Measurable fun ω (α : Fin r → ℕ) i => leafLabel (lab ω) α i :=
    measurable_pi_iff.2 fun α => measurable_pi_iff.2 fun i => measurable_leafLabel hlm α i
  exact (lintegral_tsum fun α => (((hw α).comp hum').mul ((hl α).comp hlm')).aemeasurable).trans
    (tsum_congr fun α => lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((hw α).comp hum') ((hl α).comp hlm') (hind.comp (hw α) (hl α)))

end Law

end SpinGlasses
