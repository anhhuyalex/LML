/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.Topology.Algebra.InfiniteSum.PiProdENNReal
public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.Tree.CascadeTree

/-!
# Gibbs averages of functions of the overlaps and the labels of a cascade

The Gibbs average `⟨H⟩_t` of a `[0, ∞]`-valued function `H` of the overlap pattern and of the labels
of `n` replicas, for the leaf weights `w(α) exp (t g(α))`.

* `replicaGibbs_eq_tsum`: it is one sum over the families of `n` leaves.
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
