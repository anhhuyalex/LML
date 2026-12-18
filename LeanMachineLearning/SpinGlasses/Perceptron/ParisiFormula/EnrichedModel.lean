/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.MomentCriterion
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Synchronization
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.PoissonCloudLogPartition
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogSumExpVariance
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.ContactPointPerturbation
public import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedFreeEnergy
public import LeanMachineLearning.SpinGlasses.Panchenko.RuelleCascade.CascadePoint
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeStepPath
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FreshPattern

/-!
# The finite-leaf enriched model for the upper bound on the Ising perceptron

In Section 5 of OpenAI (2026), the upper bound `limsup 𝔼 p_N ≤ α V_f(q) + S_I(q)` for a step path
`q` on a partition `0 = ζ_0 < … < ζ_k = 1` uses an enriched Gibbs measure on pairs `(σ, γ)` of an
Ising spin configuration `σ ∈ {-1, 1}^N` and a leaf `γ` of a depth-`r` Ruelle cascade (`r = k - 1`).
To apply the finite-state-space contact-point perturbation theorem (`ContactPointPerturbation.lean`)
and Gaussian covariance-path differentiation (`CovarianceDependence.lean`), we work with a finite
nonempty subset `L` of cascade leaves and positive weights `w : L → ℝ`.

## Main declarations

* `SpinGlasses.shiftedTreeOverlap`: the normalized tree overlap `(γ ∧ η + 1) / (r + 1) ∈ (0, 1]`,
  with constant diagonal `1` (including `r = 0`).
* `SpinGlasses.treeGramVec` and `SpinGlasses.jointMonomialVec`: finite-dimensional unit Gram
  vectors for `shiftedTreeOverlap` and for the mixed monomials
  `R(σ, σ') ^ p₁ * shiftedTreeOverlap(γ, γ') ^ p₂`.
* `SpinGlasses.hierarchicalFieldVec`: the coefficient vector for the hierarchical Gaussian magnetic
  field `z(γ) · σ` with covariance `(σ · σ') h(γ ∧ η)` and constant diagonal `N h_r`.
* `SpinGlasses.enrichedBaseEnergy` and `SpinGlasses.enrichedLogPartition`: the base energy and
  log-partition function of the finite-leaf enriched model with `n` patterns, hierarchical field
  `h`, and countable joint-monomial perturbation `u`.
* `SpinGlasses.variance_enrichedBaseEnergy_add_le` and
  `SpinGlasses.variance_enrichedLogPartition_poisson_le`: Lemma 5.2 (for fixed leaf weights `w`,
  combining Gaussian Poincaré, Efron–Stein, and Poisson variance).
* `SpinGlasses.hasDerivAt_integral_poissonMeasure_enrichedLogPartition`: Lemma 5.3, Eq. (5.8)
  (derivative in the Poisson pattern mean `t > 0`).
* `SpinGlasses.hasDerivWithinAt_Ici_integral_hierarchicalField_sub`: Lemma 5.3, Eq. (5.7)
  (right directional derivative in the field path `h` with arbitrary independent random bias `B`).
* `SpinGlasses.exists_fieldCap_coercive`, `SpinGlasses.exists_isMinOn_enriched_box`,
  `SpinGlasses.penalty_le_of_min_and_abs_sub_le`,
  `SpinGlasses.second_difference_le_of_isMinOn_quadratic`: Lemma 5.4, Eq. (5.9)–(5.12), and (5.16)
  (coercivity on the field cap, existence of a minimizer on the compact parameter box, quadratic
  penalty bound, and second-difference bound at a minimizer).
* `SpinGlasses.enrichedMeanLogPartition`, `SpinGlasses.abs_enrichedMeanLogPartition_sub_t_le`,
  `SpinGlasses.enrichedMeanLogPartition_mem_Icc_of_perturbation`,
  `SpinGlasses.abs_enrichedMeanLogPartition_sub_hu_le`,
  `SpinGlasses.enrichedMeanLogPartition_zero_eq_poisson_perceptronFreeEnergy`: continuity in
  `(t, h, u)`, the `O(K² ∑ b²)` perturbation bound, and the `h = 0, u = 0` reduction to the
  Poissonized perceptron free energy.
* `SpinGlasses.enrichedJointOverlap`, `SpinGlasses.enrichedGibbs`,
  `SpinGlasses.abs_enriched_ghirlandaGuerra_defect_le`,
  `SpinGlasses.integral_spin_mul_indicator_tree_ge_eq_tail_integral`: finite-size joint
  Ghirlanda–Guerra defect bound (Lemma 5.5) and the synchronized tail-integral identity (5.20).

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1, Lemmas 5.2 and 5.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

section TreeOverlap

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- The normalized tree overlap `T(α, β) = (prefixOverlap α β + 1) / (r + 1) ∈ (0, 1]`.
Shifting by `1` makes the diagonal identically `1` (`T(α, α) = 1`), even when `r = 0`, while
preserving ultrametricity, positive semidefiniteness, and the order of levels. -/
noncomputable def shiftedTreeOverlap (α β : Fin r → V) : ℝ :=
  ((Fin.prefixOverlap α β : ℕ) + 1 : ℝ) / (r + 1 : ℝ)

theorem shiftedTreeOverlap_self (α : Fin r → V) :
    shiftedTreeOverlap α α = 1 := by
  simp only [shiftedTreeOverlap, Fin.prefixOverlap_self, Fin.val_last]
  exact div_self (by positivity)

theorem shiftedTreeOverlap_comm (α β : Fin r → V) :
    shiftedTreeOverlap α β = shiftedTreeOverlap β α := by
  simp only [shiftedTreeOverlap, Fin.prefixOverlap_comm]

theorem shiftedTreeOverlap_mem_Icc (α β : Fin r → V) :
    shiftedTreeOverlap α β ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · unfold shiftedTreeOverlap; positivity
  · unfold shiftedTreeOverlap
    rw [div_le_one (by positivity)]
    have h : (Fin.prefixOverlap α β : ℕ) ≤ r := Nat.lt_succ_iff.1 (Fin.prefixOverlap α β).isLt
    exact_mod_cast Nat.succ_le_succ h

/-- The finite set of level-`p` prefixes occurring among a finite set of leaves `L`. -/
def leafPrefixes (L : Finset (Fin r → V)) (p : Fin r) : Finset (Fin (p.val + 1) → V) :=
  L.image (Fin.take (p.val + 1) p.isLt)

/-- Vertex index type for representing `shiftedTreeOverlap` and the hierarchical magnetic field on
a finite set of leaves `L`: root `none` plus one coordinate per `(level p, prefix in L)`. -/
abbrev TreeGramIndex (L : Finset (Fin r → V)) : Type _ :=
  Option (Σ p : Fin r, leafPrefixes L p)

/-- Unit Gram vector for `shiftedTreeOverlap` on a finite set of leaves `L`. -/
noncomputable def treeGramVec {L : Finset (Fin r → V)} (α : L) : TreeGramIndex L → ℝ
  | none => (√(r + 1 : ℝ))⁻¹
  | some ⟨p, x⟩ =>
      if Fin.take (p.val + 1) p.isLt α.1 = x.1 then (√(r + 1 : ℝ))⁻¹ else 0

theorem dotProduct_treeGramVec {L : Finset (Fin r → V)} (α β : L) :
    treeGramVec α ⬝ᵥ treeGramVec β = shiftedTreeOverlap α.1 β.1 := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hsq : (√(r + 1 : ℝ))⁻¹ * (√(r + 1 : ℝ))⁻¹ = (r + 1 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hr.le]
  rw [dotProduct, Fintype.sum_option, Fintype.sum_sigma]
  simp only [treeGramVec, hsq]
  have hsum : ∀ p : Fin r,
      ∑ x : leafPrefixes L p,
        (if Fin.take (p.val + 1) p.isLt α.1 = x.1 then (√(r + 1 : ℝ))⁻¹ else 0) *
        (if Fin.take (p.val + 1) p.isLt β.1 = x.1 then (√(r + 1 : ℝ))⁻¹ else 0) =
      if p.val < (Fin.prefixOverlap α.1 β.1).val then (r + 1 : ℝ)⁻¹ else 0 := by
    intro p
    let xα : leafPrefixes L p :=
      ⟨Fin.take (p.val + 1) p.isLt α.1, Finset.mem_image_of_mem _ α.2⟩
    rw [Finset.sum_eq_single xα]
    · simp only [xα, ↓reduceIte]
      by_cases h : Fin.take (p.val + 1) p.isLt β.1 = Fin.take (p.val + 1) p.isLt α.1
      · have hlt : p.val < (Fin.prefixOverlap α.1 β.1).val :=
          (Fin.take_eq_take_iff_le_prefixOverlap p.isLt α.1 β.1).1 h.symm
        simp [h, hlt, hsq]
      · have hnot : ¬ p.val < (Fin.prefixOverlap α.1 β.1).val := fun hlt =>
          h ((Fin.take_eq_take_iff_le_prefixOverlap p.isLt α.1 β.1).2 hlt).symm
        simp [h, hnot]
    · intro x _ hx
      have hne : Fin.take (p.val + 1) p.isLt α.1 ≠ x.1 := fun h => hx (Subtype.ext h.symm)
      simp [hne]
    · intro hx; exact absurd (mem_univ xα) hx
  simp_rw [hsum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun p : Fin r => p.val < (Fin.prefixOverlap α.1 β.1).val).card =
      (Fin.prefixOverlap α.1 β.1).val := by
    have heq : (Finset.univ.filter fun p : Fin r => p.val < (Fin.prefixOverlap α.1 β.1).val) =
        (Finset.range (Fin.prefixOverlap α.1 β.1).val).attach.map
          ⟨fun i => ⟨i.1, lt_of_lt_of_le (Finset.mem_range.1 i.2)
            (Nat.lt_succ_iff.1 (Fin.prefixOverlap α.1 β.1).isLt)⟩,
           fun a b h => Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      exact ⟨fun hp => ⟨p.val, hp, Fin.ext rfl⟩, fun ⟨_, hi, h⟩ => by subst h; exact hi⟩
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  rw [hcard, shiftedTreeOverlap, div_eq_mul_inv]
  ring

/-- **Gram vectors for mixed monomials `R(σ, σ') ^ p₁ * T(γ, γ') ^ p₂`.**
The dot product is `((N : ℝ)⁻¹ * σ · σ') ^ p₁ * shiftedTreeOverlap γ γ' ^ p₂`. -/
noncomputable def jointMonomialVec {N : ℕ} {L : Finset (Fin r → V)}
    (x : (Fin N → ℤˣ) × L) (p : ℕ × ℕ) :
    (Fin p.1 → Fin N) × (Fin p.2 → TreeGramIndex L) → ℝ :=
  fun idx =>
    (∏ i : Fin p.1, (√(N : ℝ))⁻¹ * ((x.1 (idx.1 i) : ℤ) : ℝ)) *
    (∏ j : Fin p.2, treeGramVec x.2 (idx.2 j))

theorem dotProduct_jointMonomialVec {N : ℕ} {L : Finset (Fin r → V)}
    (x y : (Fin N → ℤˣ) × L) (p : ℕ × ℕ) :
    jointMonomialVec x p ⬝ᵥ jointMonomialVec y p =
      ((N : ℝ)⁻¹ * (fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) ^ p.1 *
        shiftedTreeOverlap x.2.1 y.2.1 ^ p.2 := by
  rw [dotProduct, Fintype.sum_prod_type]
  have hfac : ∀ (a : Fin p.1 → Fin N) (b : Fin p.2 → TreeGramIndex L),
      jointMonomialVec x p (a, b) * jointMonomialVec y p (a, b) =
        (∏ i : Fin p.1, ((√(N : ℝ))⁻¹ * ((x.1 (a i) : ℤ) : ℝ)) *
            ((√(N : ℝ))⁻¹ * ((y.1 (a i) : ℤ) : ℝ))) *
        (∏ j : Fin p.2, treeGramVec x.2 (b j) * treeGramVec y.2 (b j)) := fun a b => by
    simp only [jointMonomialVec, Finset.prod_mul_distrib]
    ring
  simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1
  · rw [← Fintype.prod_sum (fun (_ : Fin p.1) (j : Fin N) =>
        (√(N : ℝ))⁻¹ * ((x.1 j : ℤ) : ℝ) * ((√(N : ℝ))⁻¹ * ((y.1 j : ℤ) : ℝ))),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N)]
  · rw [← Fintype.prod_sum (fun (_ : Fin p.2) (j : TreeGramIndex L) =>
        treeGramVec x.2 j * treeGramVec y.2 j),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact congrArg (· ^ p.2) (dotProduct_treeGramVec x.2 y.2)

theorem dotProduct_jointMonomialVec_self {N : ℕ} (hN : N ≠ 0) {L : Finset (Fin r → V)}
    (x : (Fin N → ℤˣ) × L) (p : ℕ × ℕ) :
    jointMonomialVec x p ⬝ᵥ jointMonomialVec x p = 1 := by
  rw [dotProduct_jointMonomialVec, shiftedTreeOverlap_self, one_pow, mul_one]
  have h1 : (N : ℝ)⁻¹ * (fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((x.1 i : ℤ) : ℝ)) = 1 := by
    have : ∀ i : Fin N, ((x.1 i : ℤ) : ℝ) * ((x.1 i : ℤ) : ℝ) = 1 := fun i => by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    simp [dotProduct, this, hN]
  rw [h1, one_pow]

/-- Coefficient vector for the hierarchical magnetic field `z(γ) · σ` on `(Fin N → ℤˣ) × L` with
field values `0 ≤ h 0 ≤ h 1 ≤ … ≤ h r`. Its Gram matrix is `(σ · σ') * h (γ ∧ γ')`. -/
noncomputable def hierarchicalFieldVec {N : ℕ} {L : Finset (Fin r → V)} (h : Fin (r + 1) → ℝ)
    (x : (Fin N → ℤˣ) × L) : TreeGramIndex L × Fin N → ℝ
  | (none, i) => √(h 0) * ((x.1 i : ℤ) : ℝ)
  | (some ⟨p, v⟩, i) =>
      if Fin.take (p.val + 1) p.isLt x.2.1 = v.1 then
        √(h p.succ - h p.castSucc) * ((x.1 i : ℤ) : ℝ)
      else 0

theorem dotProduct_hierarchicalFieldVec {N : ℕ} {L : Finset (Fin r → V)}
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    (x y : (Fin N → ℤˣ) × L) :
    hierarchicalFieldVec h x ⬝ᵥ hierarchicalFieldVec h y =
      ((fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
        h (Fin.prefixOverlap x.2.1 y.2.1) := by
  rw [dotProduct, Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sigma]
  have hroot : ∑ i : Fin N, hierarchicalFieldVec h x (none, i) *
        hierarchicalFieldVec h y (none, i) =
      ((fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) * h 0 := by
    simp only [hierarchicalFieldVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_mul_mul_comm, Real.mul_self_sqrt h0, mul_comm]
  have hlevel : ∀ p : Fin r,
      ∑ v : leafPrefixes L p, ∑ i : Fin N,
        hierarchicalFieldVec h x (some ⟨p, v⟩, i) * hierarchicalFieldVec h y (some ⟨p, v⟩, i) =
      if p.val < (Fin.prefixOverlap x.2.1 y.2.1).val then
        ((fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
          (h p.succ - h p.castSucc)
      else 0 := by
    intro p
    let vx : leafPrefixes L p :=
      ⟨Fin.take (p.val + 1) p.isLt x.2.1, Finset.mem_image_of_mem _ x.2.2⟩
    rw [Finset.sum_eq_single vx]
    · simp only [vx, hierarchicalFieldVec, ↓reduceIte]
      by_cases hEq : Fin.take (p.val + 1) p.isLt y.2.1 = Fin.take (p.val + 1) p.isLt x.2.1
      · have hlt : p.val < (Fin.prefixOverlap x.2.1 y.2.1).val :=
          (Fin.take_eq_take_iff_le_prefixOverlap p.isLt x.2.1 y.2.1).1 hEq.symm
        simp only [hEq, ↓reduceIte, hlt, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hd : 0 ≤ h p.succ - h p.castSucc := sub_nonneg.2 (hm (Fin.castSucc_lt_succ).le)
        rw [mul_mul_mul_comm, Real.mul_self_sqrt hd, mul_comm]
      · have hnot : ¬ p.val < (Fin.prefixOverlap x.2.1 y.2.1).val := fun hlt =>
          hEq ((Fin.take_eq_take_iff_le_prefixOverlap p.isLt x.2.1 y.2.1).2 hlt).symm
        simp [hEq, hnot]
    · intro v _ hv
      have hne : Fin.take (p.val + 1) p.isLt x.2.1 ≠ v.1 := fun heq => hv (Subtype.ext heq.symm)
      simp [hierarchicalFieldVec, hne]
    · intro hv; exact absurd (mem_univ vx) hv
  rw [hroot]
  simp_rw [hlevel]
  have htel : ∑ p : Fin r, (if p.val < (Fin.prefixOverlap x.2.1 y.2.1).val then
        ((fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
          (h p.succ - h p.castSucc) else 0) =
      ((fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
        (h (Fin.prefixOverlap x.2.1 y.2.1) - h 0) := by
    rw [← Fin.sum_ite_lt_succ_sub_castSucc h (Fin.prefixOverlap x.2.1 y.2.1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  rw [htel]
  ring

theorem dotProduct_hierarchicalFieldVec_self {N : ℕ} {L : Finset (Fin r → V)}
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    (x : (Fin N → ℤˣ) × L) :
    hierarchicalFieldVec h x ⬝ᵥ hierarchicalFieldVec h x = N * h (Fin.last r) := by
  rw [dotProduct_hierarchicalFieldVec h0 hm, Fin.prefixOverlap_self]
  have h1 : (fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((x.1 i : ℤ) : ℝ)) = N := by
    have : ∀ i : Fin N, ((x.1 i : ℤ) : ℝ) * ((x.1 i : ℤ) : ℝ) = 1 := fun i => by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    simp [dotProduct, this]
  rw [h1]

end TreeOverlap

section EnrichedModel

variable {r N : ℕ} {V : Type*} [DecidableEq V]

/-- The Gaussian disorder space for the hierarchical magnetic field on `L`. -/
abbrev FieldDisorder (N : ℕ) (L : Finset (Fin r → V)) : Type _ :=
  TreeGramIndex L × Fin N → ℝ

/-- The standard Gaussian law of the hierarchical magnetic field disorder on `L`. -/
noncomputable abbrev fieldDisorderLaw (N : ℕ) (L : Finset (Fin r → V)) :
    Measure (FieldDisorder N L) :=
  Measure.pi fun _ : TreeGramIndex L × Fin N => gaussianReal 0 1

/-- The perturbation tensor index for mixed monomial `p = (p₁, p₂)`. -/
abbrev JointPerturbIndex (N : ℕ) (L : Finset (Fin r → V)) (p : ℕ × ℕ) : Type _ :=
  (Fin p.1 → Fin N) × (Fin p.2 → TreeGramIndex L)

/-- The Gaussian disorder space for the countable joint-monomial perturbation. -/
abbrev JointPerturbDisorder (N : ℕ) (L : Finset (Fin r → V)) : Type _ :=
  ∀ p : ℕ × ℕ, JointPerturbIndex N L p → ℝ

/-- The standard Gaussian law of the countable joint-monomial perturbation. -/
noncomputable abbrev jointPerturbLaw (N : ℕ) (L : Finset (Fin r → V)) :
    Measure (JointPerturbDisorder N L) :=
  gaussianField[JointPerturbIndex N L]

/-- **The base energy of the finite-leaf enriched model** (without patterns):
`-log (2^N) + log (w γ) + z(γ) · σ + ∑' p, b p * u p * (jointMonomialVec (σ, γ) p ⬝ᵥ ξ p)`
minus `N h_r / 2`. Here `w : L → ℝ` are positive leaf weights, `h` is the field path, `b` are
positive summable perturbation scales, and `u` are bounded perturbation parameters. -/
noncomputable def enrichedBaseEnergy {L : Finset (Fin r → V)} (w : L → ℝ)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (ω : FieldDisorder N L × JointPerturbDisorder N L) (x : (Fin N → ℤˣ) × L) : ℝ :=
  -Real.log (2 ^ N) + Real.log (w x.2) - N * h (Fin.last r) / 2 +
    hierarchicalFieldVec h x ⬝ᵥ ω.1 +
    ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ ω.2 p

/-- **The log-partition function of the finite-leaf enriched model** with `n` patterns
`g 0, …, g (n-1)`:
`log ∑_{(σ, γ)} exp (enrichedBaseEnergy (σ, γ) + ∑_{j < n} f (N^{-1/2} σ · g_j))`. -/
noncomputable def enrichedLogPartition {L : Finset (Fin r → V)} (f : ℝ → ℝ) (w : L → ℝ)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ)
    (ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) : ℝ :=
  Real.log (∑ x : (Fin N → ℤˣ) × L,
    Real.exp (enrichedBaseEnergy w h b u ω.1 x +
      ∑ j ∈ Finset.range n, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j)))

theorem measurable_enrichedBaseEnergy {L : Finset (Fin r → V)} (w : L → ℝ)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (x : (Fin N → ℤˣ) × L) :
    Measurable fun ω : FieldDisorder N L × JointPerturbDisorder N L =>
      enrichedBaseEnergy w h b u ω x := by
  unfold enrichedBaseEnergy
  refine (((measurable_const.add ?_)).add ?_)
  · simp only [dotProduct]
    exact (Finset.measurable_sum _ fun (k : TreeGramIndex L × Fin N) _ =>
      measurable_const.mul (measurable_pi_apply k)).comp measurable_fst
  · exact (measurable_tsum_dotProduct _).comp measurable_snd

/-- The random part of `enrichedBaseEnergy` (hierarchical field plus joint-monomial perturbation)
is a centered Gaussian field on `(Fin N → ℤˣ) × L` with variance at most `N h_r + K² ∑ b²`. -/
theorem hasGaussianLaw_enrichedField_add_perturb (hN : N ≠ 0) {L : Finset (Fin r → V)}
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) :
    let P := (fieldDisorderLaw N L).prod (jointPerturbLaw N L)
    let X : (FieldDisorder N L × JointPerturbDisorder N L) → (Fin N → ℤˣ) × L → ℝ :=
      fun ω x => hierarchicalFieldVec h x ⬝ᵥ ω.1 +
        ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ ω.2 p
    HasGaussianLaw X P ∧
    (∀ x, ∫ ω, X ω x ∂P = 0) ∧
    (∀ x, ∫ ω, X ω x ^ 2 ∂P ≤ N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2) := by
  intro P X
  have h1 : HasGaussianLaw (fun (ω : FieldDisorder N L) (x : (Fin N → ℤˣ) × L) =>
      hierarchicalFieldVec h x ⬝ᵥ ω) (fieldDisorderLaw N L) :=
    hasGaussianLaw_dotProduct_family (hierarchicalFieldVec h)
  have h1_0 : ∀ x : (Fin N → ℤˣ) × L,
      ∫ ω, hierarchicalFieldVec h x ⬝ᵥ ω ∂fieldDisorderLaw N L = 0 := fun x =>
    integral_dotProduct_pi_gaussianReal _
  have hc1 : ∀ (x : (Fin N → ℤˣ) × L) (p : ℕ × ℕ),
      jointMonomialVec x p ⬝ᵥ jointMonomialVec x p = 1 :=
    fun x p => dotProduct_jointMonomialVec_self hN x p
  have hs := summable_sqrt_smul_dotProduct hb hb0 hc1 hu
  have h2 := hasGaussianLaw_tsum_dotProduct hs
  have h2_0 : ∀ x : (Fin N → ℤˣ) × L,
      ∫ ω, ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ ω p ∂jointPerturbLaw N L = 0 :=
    fun x => integral_tsum_dotProduct_eq_zero (hs x)
  obtain ⟨hG, hG0, hGcov⟩ := h1.add_prod_of_centered h2 h1_0 h2_0 id id
  refine ⟨hG, hG0, fun x => ?_⟩
  have hsq : ∫ ω, X ω x ^ 2 ∂P = ∫ ω, X ω x * X ω x ∂P := by simp_rw [sq]
  rw [hsq]
  have hcov_x := hGcov x x
  simp only [id] at hcov_x
  refine hcov_x.trans_le ?_
  rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal,
    dotProduct_hierarchicalFieldVec_self h0 hm x,
    integral_tsum_dotProduct_mul_tsum_dotProduct (hs x) (hs x)]
  exact add_le_add_right (tsum_smul_dotProduct_self_le hb hc1 hu x) _

/-- **Variance of the base log-partition function with arbitrary deterministic shift `c`**
(Gaussian Poincaré part of Lemma 5.2): for fixed leaf weights `w` and any deterministic shift
`c : (Fin N → ℤˣ) × L → ℝ`,
`Var[log ∑ exp (enrichedBaseEnergy + c)] ≤ N h_r + K² ∑ b²`. -/
theorem variance_enrichedBaseEnergy_add_le (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    (w : L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (c : (Fin N → ℤˣ) × L → ℝ) :
    let P := (fieldDisorderLaw N L).prod (jointPerturbLaw N L)
    MemLp (fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy w h b u ω x + c x))) 2 P ∧
    Var[fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy w h b u ω x + c x)); P] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 := by
  intro P
  obtain ⟨hG, _, hV⟩ := hasGaussianLaw_enrichedField_add_perturb (L := L) hN h0 hm hb hb0 hu
  let det : (Fin N → ℤˣ) × L → ℝ := fun x =>
    -Real.log (2 ^ N) + Real.log (w x.2) - N * h (Fin.last r) / 2 + c x
  have heq : (fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy w h b u ω x + c x))) =
      fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp ((hierarchicalFieldVec h x ⬝ᵥ ω.1 +
          ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ ω.2 p) + det x)) := by
    funext ω; congr 1; refine Finset.sum_congr rfl fun x _ => congrArg Real.exp ?_
    simp only [enrichedBaseEnergy, det]; ring
  rw [heq]
  exact ⟨hG.memLp_log_sum_exp det, variance_log_sum_exp_le_of_hasGaussianLaw hG hV det⟩

/-- **Variance of the finite-leaf enriched log-partition function with Poisson patterns**
(OpenAI, Lemma 5.2, for fixed leaf weights `w`):
`Var[L_N] ≤ N h_r + K² ∑ b² + 3 C² r_Po`, where `|f| ≤ C` and `r_Po` is the Poisson pattern mean.
Dividing by `N²` gives `Var[P_N] ≤ C_H / N` whenever `h_r ≤ H`, `K² ∑ b² = O(N)`, and
`r_Po = N t ≤ N α`. -/
theorem variance_enrichedLogPartition_poisson_le (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    (w : L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (rPo : ℝ≥0) :
    let PB := (fieldDisorderLaw N L).prod (jointPerturbLaw N L)
    let PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
    Var[fun p : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) =>
        enrichedLogPartition f w h b u p.1 p.2;
      (poissonMeasure rPo).prod (PB.prod PX)] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 3 * (C : ℝ) ^ 2 * rPo := by
  intro PB PX
  have hB0 : MemLp (fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
      Real.exp (enrichedBaseEnergy w h b u ω x))) 2 PB := by
    simpa only [Pi.zero_apply, add_zero] using
      (variance_enrichedBaseEnergy_add_le hN w h0 hm hb hb0 hu 0).1
  have hVB : ∀ c : (Fin N → ℤˣ) × L → ℝ,
      Var[fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy w h b u ω x + c x)); PB] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 := fun c =>
    (variance_enrichedBaseEnergy_add_le hN w h0 hm hb hb0 hu c).2
  have hεm : ∀ (j : ℕ) (x : (Fin N → ℤˣ) × L),
      Measurable fun y : Fin N → ℝ =>
        f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ y) := fun _ x =>
    hf.comp (continuous_const.dotProduct continuous_id).measurable
  exact variance_prod_poissonMeasure_log_sum_exp_add_sum_range_le
    (A := (Fin N → ℤˣ) × L) PB (Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (B := enrichedBaseEnergy w h b u) (measurable_enrichedBaseEnergy w h b u)
    (g := fun _ x y => f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ y))
    hεm (fun _ _ _ => hC _) hB0 hVB rPo

/-- **Time derivative of the finite-leaf enriched free energy** (OpenAI, Lemma 5.3, Eq. (5.8)):
for `t > 0`, the derivative in `t` of the expected enriched log-partition function with
`Po(N t)` patterns is `N` times the expected increment from adding one fresh independent pattern. -/
theorem hasDerivAt_integral_poissonMeasure_enrichedLogPartition (hN : N ≠ 0)
    {L : Finset (Fin r → V)} [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) (w : L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ =>
        ∫ n, ∫ ω, enrichedLogPartition f w h b u n ω
          ∂(((fieldDisorderLaw N L).prod (jointPerturbLaw N L)).prod
            (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1))
          ∂poissonMeasure (N * s).toNNReal)
      (N * ∫ n, ∫ ω, (enrichedLogPartition f w h b u (n + 1) ω -
          enrichedLogPartition f w h b u n ω)
          ∂(((fieldDisorderLaw N L).prod (jointPerturbLaw N L)).prod
            (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1))
          ∂poissonMeasure (N * t).toNNReal) t := by
  set PB := (fieldDisorderLaw N L).prod (jointPerturbLaw N L)
  set PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
  set P := PB.prod PX
  have hB0' : Integrable (fun ω : FieldDisorder N L × JointPerturbDisorder N L =>
      Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy w h b u ω x))) PB := by
    have h1 := (variance_enrichedBaseEnergy_add_le hN w h0 hm hb hb0 hu 0).1.integrable one_le_two
    simpa only [Pi.zero_apply, add_zero] using h1
  have hB0 : Integrable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ) =>
      Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy w h b u ω.1 x))) P :=
    hB0'.comp_fst PX
  have hNt : 0 < (N : ℝ) * t := by positivity
  have hBm : ∀ x : (Fin N → ℤˣ) × L,
      AEMeasurable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ) =>
        enrichedBaseEnergy w h b u ω.1 x) P := fun x =>
    ((measurable_enrichedBaseEnergy w h b u x).comp measurable_fst).aemeasurable
  have hεm : ∀ (j : ℕ) (x : (Fin N → ℤˣ) × L),
      AEMeasurable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ) =>
        f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j)) P := fun j x =>
    (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
      ((measurable_pi_apply j).comp measurable_snd))).aemeasurable
  have hinc : ∀ n : ℕ,
      ‖∫ ω, enrichedLogPartition f w h b u (n + 1) ω ∂P -
        ∫ ω, enrichedLogPartition f w h b u n ω ∂P‖ ≤ C := fun n =>
    (Real.norm_eq_abs _).trans_le
      (abs_integral_log_sum_exp_add_sum_range_succ_sub_le P hBm hεm hB0 (fun _ _ _ => hC _) n)
  have hd := hasDerivAt_integral_poissonMeasure_of_norm_succ_sub_le
    (g := fun n : ℕ => ∫ ω, enrichedLogPartition f w h b u n ω ∂P) hinc hNt
  have hd' := hd.congr_deriv (integral_congr_ae (ae_of_all _ fun n =>
    (integral_sub
      (integrable_log_sum_exp_add_sum_range P hBm hεm (fun _ _ _ => hC _) hB0 (n + 1))
      (integrable_log_sum_exp_add_sum_range P hBm hεm (fun _ _ _ => hC _) hB0 n)).symm))
  have hcomp := hd'.comp t ((hasDerivAt_id t).const_mul (N : ℝ))
  refine hcomp.congr_deriv ?_
  rw [mul_one, mul_comm]
  rfl

/-- **Right directional derivative in the field path `h` with independent random bias `B`**
(OpenAI, Lemma 5.3, Eq. (5.7)): for any random bias `B : Ω₀ → (Fin N → ℤˣ) × L → ℝ` independent of
the hierarchical Gaussian field `z(γ) · σ`, the right derivative at `a = 0` of
`a ↦ 𝔼 log ∑_{(σ, γ)} exp (z_{h + a λ}(γ) · σ + B(σ, γ)) - a N λ_r / 2` equals
`-½ 𝔼⟨(σ¹ · σ²) λ(γ¹ ∧ γ²)⟩` (the diagonal `N λ_r / 2` cancels with the deterministic term).
-/
theorem hasDerivWithinAt_Ici_integral_hierarchicalField_sub
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    {L : Finset (Fin r → V)} [Nonempty L]
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    {h lam : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    (hlam0 : 0 ≤ lam 0) (hlam_m : Monotone lam)
    {B : Ω₀ → (Fin N → ℤˣ) × L → ℝ} (hBm : ∀ x, Measurable (fun ω₀ => B ω₀ x))
    (hB0 : Integrable (fun ω₀ =>
      ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x))
      ∂fieldDisorderLaw N L) P₀) :
    HasDerivWithinAt
      (fun a : ℝ =>
        (∫ ω₀, ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
            Real.exp (hierarchicalFieldVec (fun i => h i + a * lam i) x ⬝ᵥ z + B ω₀ x))
          ∂fieldDisorderLaw N L ∂P₀) - a * (N * lam (Fin.last r) / 2))
      (-(2 : ℝ)⁻¹ * ∫ ω₀, ∫ z, ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.1 (τ 1).2.1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x)
        ∂fieldDisorderLaw N L ∂P₀)
      (Set.Ici 0) 0 := by
  let PF := fieldDisorderLaw N L
  let Cmat : Matrix ((Fin N → ℤˣ) × L) ((Fin N → ℤˣ) × L) ℝ :=
    Matrix.of fun x y => 1 * (hierarchicalFieldVec h x ⬝ᵥ hierarchicalFieldVec h y)
  let Kmat : Matrix ((Fin N → ℤˣ) × L) ((Fin N → ℤˣ) × L) ℝ :=
    Matrix.of fun x y => 1 * (hierarchicalFieldVec lam x ⬝ᵥ hierarchicalFieldVec lam y)
  have hCpsd : Cmat.PosSemidef :=
    Matrix.posSemidef_of_const_mul_dotProduct (hierarchicalFieldVec h) zero_le_one
  have hKpsd : Kmat.PosSemidef :=
    Matrix.posSemidef_of_const_mul_dotProduct (hierarchicalFieldVec lam) zero_le_one
  let Z : ℝ → ((Fin N → ℤˣ) × L) → FieldDisorder N L → ℝ := fun a x z =>
    hierarchicalFieldVec (fun i => h i + a * lam i) x ⬝ᵥ z
  have hZ : ∀ a ≥ 0, HasGaussianLaw (fun z x => Z a x z) PF := fun a _ =>
    hasGaussianLaw_dotProduct_family (hierarchicalFieldVec (fun i => h i + a * lam i))
  have hZ0 : ∀ a ≥ 0, ∀ x, ∫ z, Z a x z ∂PF = 0 := fun a _ x =>
    integral_dotProduct_pi_gaussianReal _
  have hZc : ∀ a ≥ 0, ∀ x y, ∫ z, Z a x z * Z a y z ∂PF = Cmat x y + a * Kmat x y := by
    intro a ha x y
    have ha0 : 0 ≤ h 0 + a * lam 0 := add_nonneg h0 (mul_nonneg ha hlam0)
    have ham : Monotone (fun i => h i + a * lam i) := hm.add (hlam_m.const_mul ha)
    change ∫ z, (hierarchicalFieldVec (fun i => h i + a * lam i) x ⬝ᵥ z) *
        (hierarchicalFieldVec (fun i => h i + a * lam i) y ⬝ᵥ z) ∂PF =
      1 * (hierarchicalFieldVec h x ⬝ᵥ hierarchicalFieldVec h y) +
        a * (1 * (hierarchicalFieldVec lam x ⬝ᵥ hierarchicalFieldVec lam y))
    rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal,
      dotProduct_hierarchicalFieldVec ha0 ham,
      dotProduct_hierarchicalFieldVec h0 hm,
      dotProduct_hierarchicalFieldVec hlam0 hlam_m]
    ring
  have hZ0eq : (fun ω₀ => ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
      Real.exp (Z 0 x z + B ω₀ x)) ∂PF) =
      (fun ω₀ => ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x)) ∂PF) := by
    funext ω₀; refine integral_congr_ae (ae_of_all _ fun z => congrArg Real.log ?_)
    refine Finset.sum_congr rfl fun x _ => congrArg Real.exp ?_
    simp only [Z, zero_mul, add_zero]
  have hd_main := hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance
    (P := fun _ => PF) (Z := Z) P₀ hCpsd hKpsd hZ hZ0 hZc hBm (hZ0eq ▸ hB0)
  have hd_sub : HasDerivWithinAt (fun a : ℝ => a * (N * lam (Fin.last r) / 2))
      (1 * (N * lam (Fin.last r) / 2)) (Set.Ici 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const (N * lam (Fin.last r) / 2)).hasDerivWithinAt
  have hd_diff := hd_main.sub hd_sub
  refine hd_diff.congr_deriv ?_
  have htilted : ∀ ω₀ z,
      (fun x : (Fin N → ℤˣ) × L => Z 0 x z + B ω₀ x) =
      (fun x : (Fin N → ℤˣ) × L => hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x) := fun ω₀ z => by
    funext x; simp only [Z, zero_mul, add_zero]
  have hKdiag : ∀ x : (Fin N → ℤˣ) × L, Kmat x x = N * lam (Fin.last r) := fun x => by
    change 1 * (hierarchicalFieldVec lam x ⬝ᵥ hierarchicalFieldVec lam x) = N * lam (Fin.last r)
    rw [one_mul, dotProduct_hierarchicalFieldVec_self hlam0 hlam_m]
  have hKoff : ∀ x y : (Fin N → ℤˣ) × L,
      Kmat x y = ((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
        lam (Fin.prefixOverlap x.2.1 y.2.1) := fun x y => by
    change 1 * (hierarchicalFieldVec lam x ⬝ᵥ hierarchicalFieldVec lam y) = _
    rw [one_mul, dotProduct_hierarchicalFieldVec hlam0 hlam_m]
  have hE : ∀ x : (Fin N → ℤˣ) × L,
      AEMeasurable (fun p : Ω₀ × FieldDisorder N L =>
        hierarchicalFieldVec h x ⬝ᵥ p.2 + B p.1 x) (P₀.prod PF) := fun x =>
    ((by simp only [dotProduct]; fun_prop :
      Measurable fun z : FieldDisorder N L =>
        hierarchicalFieldVec h x ⬝ᵥ z).comp measurable_snd |>.add
      ((hBm x).comp measurable_fst)).aemeasurable
  have hint_K : Integrable (fun ω₀ => ∫ z, ∫ τ,
      ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
        lam (Fin.prefixOverlap (τ 0).2.1 (τ 1).2.1)
      ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
          hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x) ∂PF) P₀ :=
    (integrable_integral_pi_count_tilted_det (P := P₀.prod PF) hE _).integral_prod_left
  have hinner : ∀ ω₀ z,
      ∫ τ, (Kmat (τ 0) (τ 0) - Kmat (τ 0) (τ 1))
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            Z 0 x z + B ω₀ x) =
      N * lam (Fin.last r) - ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.1 (τ 1).2.1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x) := fun ω₀ z => by
    simp_rw [htilted ω₀ z, hKdiag, hKoff]
    have : IsProbabilityMeasure (Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
        hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x) := isProbabilityMeasure_tilted .of_finite
    rw [integral_sub (integrable_const _) .of_finite, integral_const, probReal_univ, one_smul]
  simp_rw [hinner]
  have houter : ∀ ω₀,
      ∫ z, (N * lam (Fin.last r) - ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.1 (τ 1).2.1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x)) ∂PF =
      N * lam (Fin.last r) - ∫ z, ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.1 (τ 1).2.1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x) ∂PF := fun ω₀ => by
    have hi : Integrable (fun z => ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.1 (τ 1).2.1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x)) PF :=
      integrable_integral_pi_count_tilted_det
        (fun x => ((by simp only [dotProduct]; fun_prop :
          Measurable fun z : FieldDisorder N L =>
            hierarchicalFieldVec h x ⬝ᵥ z).add measurable_const).aemeasurable) _
    rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  simp_rw [houter]
  rw [integral_sub (integrable_const _) hint_K, integral_const, probReal_univ, one_smul]
  ring

end EnrichedModel

section MinimizerBounds

/-- **Coercivity of the comparison functional on the boundary `h_r = H`** (OpenAI, Lemma 5.4,
Eq. (5.11)): if `c > 0` (e.g. `c = w_last * (1 - q_last) / 2`), then for any constant `C₀` there
exists a cap `H ≥ 1` such that `c H' - √H' 𝔼|G| - C₀ > 0` for all `H' ≥ H`. -/
theorem exists_fieldCap_coercive {c : ℝ} (hc : 0 < c) (C₀ : ℝ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ H' ≥ H, 0 < c * H' - √H' * (∫ y, |y| ∂gaussianReal 0 1) - C₀ := by
  set m := ∫ y, |y| ∂gaussianReal 0 1
  have hm : 0 ≤ m := integral_nonneg fun _ => abs_nonneg _
  set R : ℝ := max 1 ((m + max C₀ 0 + 1) / c)
  refine ⟨R ^ 2, by nlinarith [le_max_left (1 : ℝ) ((m + max C₀ 0 + 1) / c)], fun H' hH' => ?_⟩
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := by linarith
  have hRbound : (m + max C₀ 0 + 1) / c ≤ R := le_max_right _ _
  have hH'0 : 0 ≤ H' := le_trans (sq_nonneg R) hH'
  have hsq : R ≤ √H' := by
    rw [← Real.sqrt_sq hRpos.le]
    exact Real.sqrt_le_sqrt hH'
  have hsq1 : 1 ≤ √H' := hR1.trans hsq
  have hH'eq : √H' * √H' = H' := Real.mul_self_sqrt hH'0
  have hcR : m + max C₀ 0 + 1 ≤ c * R := by
    have := (div_le_iff₀ hc).1 hRbound; linarith
  have hcS : m + max C₀ 0 + 1 ≤ c * √H' := hcR.trans (mul_le_mul_of_nonneg_left hsq hc.le)
  have hC0 : C₀ ≤ max C₀ 0 := le_max_left _ _
  have hmul : (m + max C₀ 0 + 1) * √H' ≤ c * √H' * √H' :=
    mul_le_mul_of_nonneg_right hcS (Real.sqrt_nonneg H')
  have hC0' : max C₀ 0 + 1 ≤ (max C₀ 0 + 1) * √H' :=
    le_mul_of_one_le_right (by positivity) hsq1
  nlinarith

/-- **Existence of a minimizer on the compact parameter box**
`[0, α] × {0 ≤ h_0 ≤ … ≤ h_r ≤ H} × [1, 2]^m` (OpenAI, Eq. (5.9)) for any continuous comparison
functional `J`. -/
theorem exists_isMinOn_enriched_box {r m : ℕ} {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    {J : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) → ℝ}
    (hJ : ContinuousOn J
      (Set.Icc 0 α ×ˢ ({h : Fin (r + 1) → ℝ | 0 ≤ h 0 ∧ Monotone h ∧ h (Fin.last r) ≤ H} ×ˢ
        Set.pi Set.univ fun _ : Fin m => Set.Icc (1 : ℝ) 2))) :
    let S : Set (ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)) :=
      Set.Icc 0 α ×ˢ ({h : Fin (r + 1) → ℝ | 0 ≤ h 0 ∧ Monotone h ∧ h (Fin.last r) ≤ H} ×ˢ
        Set.pi Set.univ fun _ : Fin m => Set.Icc (1 : ℝ) 2)
    ∃ x ∈ S, IsMinOn J S x := by
  intro S
  have hH_closed : IsClosed {h : Fin (r + 1) → ℝ | 0 ≤ h 0 ∧ Monotone h ∧ h (Fin.last r) ≤ H} := by
    have h1 : IsClosed {h : Fin (r + 1) → ℝ | 0 ≤ h 0} :=
      isClosed_le continuous_const (continuous_apply 0)
    have h2 : IsClosed {h : Fin (r + 1) → ℝ | Monotone h} := by
      have : {h : Fin (r + 1) → ℝ | Monotone h} =
          ⋂ (i : Fin (r + 1)) (j : Fin (r + 1)) (_ : i ≤ j), {h | h i ≤ h j} := by
        ext h; simp [Monotone]
      rw [this]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply i) (continuous_apply j)
    have h3 : IsClosed {h : Fin (r + 1) → ℝ | h (Fin.last r) ≤ H} :=
      isClosed_le (continuous_apply (Fin.last r)) continuous_const
    exact h1.inter (h2.inter h3)
  have hH_sub : {h : Fin (r + 1) → ℝ | 0 ≤ h 0 ∧ Monotone h ∧ h (Fin.last r) ≤ H} ⊆
      Set.pi Set.univ fun _ : Fin (r + 1) => Set.Icc (0 : ℝ) H := fun h hh i _ =>
    ⟨hh.1.trans (hh.2.1 (Fin.zero_le i)), (hh.2.1 (Fin.le_last i)).trans hh.2.2⟩
  have hH_cpt : IsCompact {h : Fin (r + 1) → ℝ | 0 ≤ h 0 ∧ Monotone h ∧ h (Fin.last r) ≤ H} :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hH_closed hH_sub
  have hS_cpt : IsCompact S :=
    isCompact_Icc.prod (hH_cpt.prod (isCompact_univ_pi fun _ => isCompact_Icc))
  have hS_ne : S.Nonempty :=
    ⟨(0, fun _ => 0, fun _ => 1), ⟨⟨le_rfl, hα⟩, ⟨le_rfl, monotone_const, hH⟩,
      fun _ _ => ⟨le_rfl, by norm_num⟩⟩⟩
  exact hS_cpt.exists_isMinOn hS_ne hJ

/-- **Quadratic penalty bound on the minimizer** (OpenAI, Eq. (5.12)):
if `-F u + P u ≤ -F u₀ + P u₀`
with `P u₀ = 0` and `|F u - F u₀| ≤ ε`, then `P u ≤ ε`. -/
theorem penalty_le_of_min_and_abs_sub_le {α : Type*} {F P : α → ℝ} {u u₀ : α} {ε : ℝ}
    (hmin : -F u + P u ≤ -F u₀ + P u₀) (hP0 : P u₀ = 0) (hF : |F u - F u₀| ≤ ε) :
    P u ≤ ε := by
  have := (abs_le.1 hF).2
  linarith

/-- **Second-difference bound at a minimizer of a quadratically penalized functional** (OpenAI,
Eq. (5.16)): if `u ↦ -F(u) + ∑_j a_j (u_j - c)^2` achieves a minimum at `u`, then for any
coordinate `p` and step `s` with `u p ± s` feasible, the second difference of `F` in direction `p`
satisfies `F(u + s e_p) + F(u - s e_p) - 2 F(u) ≤ 2 a_p s^2`. -/
theorem second_difference_le_of_isMinOn_quadratic {τ : Type*} [DecidableEq τ]
    {F : (τ → ℝ) → ℝ} {a : τ → ℝ} {c : ℝ} {u : τ → ℝ} {p : τ} {s : ℝ}
    (hplus : -F u + a p * (u p - c) ^ 2 ≤ -F (Function.update u p (u p + s)) +
      a p * (u p + s - c) ^ 2)
    (hminus : -F u + a p * (u p - c) ^ 2 ≤ -F (Function.update u p (u p - s)) +
      a p * (u p - s - c) ^ 2) :
    F (Function.update u p (u p + s)) + F (Function.update u p (u p - s)) - 2 * F u ≤
      2 * a p * s ^ 2 := by
  linarith

end MinimizerBounds

section EnrichedContinuityAndBounds

variable {r N : ℕ} {V : Type*} [DecidableEq V]

/-- **Mean enriched log-partition function** with `Po(N t)` patterns, fixed leaf weights `w`,
field path `h`, and perturbation parameters `u`. -/
noncomputable def enrichedMeanLogPartition {L : Finset (Fin r → V)} (f : ℝ → ℝ) (w : L → ℝ)
    (b : ℕ × ℕ → ℝ) (t : ℝ) (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ) : ℝ :=
  ∫ n, ∫ ω, enrichedLogPartition f w h b u n ω
    ∂(((fieldDisorderLaw N L).prod (jointPerturbLaw N L)).prod
      (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1))
    ∂poissonMeasure (N * t).toNNReal

/-- **Lipschitz dependence of `enrichedMeanLogPartition` on `t`** (from the Poisson coupling
`Po(a + d) = Po(a) + Po(d)`): for `|f| ≤ C` and `0 ≤ t₁, t₂`, changing `t₁` to `t₂` changes the
mean enriched log-partition function by at most `C * N * |t₁ - t₂|`. -/
theorem abs_enrichedMeanLogPartition_sub_t_le (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    (w : L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |enrichedMeanLogPartition (N := N) f w b t₁ h u -
      enrichedMeanLogPartition (N := N) f w b t₂ h u| ≤ (C : ℝ) * N * |t₁ - t₂| := by
  set PB := (fieldDisorderLaw N L).prod (jointPerturbLaw N L)
  set PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
  set P := PB.prod PX
  have hB0 : Integrable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ) =>
      Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy w h b u ω.1 x))) P := by
    have h1 := (variance_enrichedBaseEnergy_add_le hN w h0 hm hb hb0 hu 0).1.integrable one_le_two
    simpa only [Pi.zero_apply, add_zero] using h1.comp_fst PX
  have hBm : ∀ x : (Fin N → ℤˣ) × L,
      AEMeasurable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ) =>
        enrichedBaseEnergy w h b u ω.1 x) P := fun x =>
    ((measurable_enrichedBaseEnergy w h b u x).comp measurable_fst).aemeasurable
  have hεm : ∀ (j : ℕ) (x : (Fin N → ℤˣ) × L),
      AEMeasurable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ) =>
        f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j)) P := fun j x =>
    (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
      ((measurable_pi_apply j).comp measurable_snd))).aemeasurable
  have hinc : ∀ n : ℕ,
      ‖∫ ω, enrichedLogPartition f w h b u (n + 1) ω ∂P -
        ∫ ω, enrichedLogPartition f w h b u n ω ∂P‖ ≤ C := fun n =>
    (Real.norm_eq_abs _).trans_le
      (abs_integral_log_sum_exp_add_sum_range_succ_sub_le P hBm hεm hB0 (fun _ _ _ => hC _) n)
  have hlip := norm_integral_poissonMeasure_sub_integral_poissonMeasure_le_of_norm_succ_sub_le
    (g := fun n : ℕ => ∫ ω, enrichedLogPartition f w h b u n ω ∂P) hinc
    (N * t₁).toNNReal (N * t₂).toNNReal
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)] at hlip
  simpa only [enrichedMeanLogPartition, mul_assoc] using hlip

/-- **Perturbation bound for the finite-leaf enriched model:** turning off the perturbation `u`
changes `enrichedMeanLogPartition` by at most `K² (∑' p, b p ^ 2) / 2` (in fact it raises the mean
log-partition function by an amount in `[0, K² (∑' p, b p ^ 2) / 2]`). -/
theorem enrichedMeanLogPartition_mem_Icc_of_perturbation (hN : N ≠ 0) {L : Finset (Fin r → V)}
    [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    (w : L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ) :
    enrichedMeanLogPartition (N := N) f w b t h u ∈
      Set.Icc (enrichedMeanLogPartition (N := N) f w b t h 0)
        (enrichedMeanLogPartition (N := N) f w b t h 0 + (K ^ 2 * ∑' p, b p ^ 2) / 2) := by
  set PF := fieldDisorderLaw N L
  set PJ := jointPerturbLaw N L
  set PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
  set P₀ := PF.prod PX
  set P := (PF.prod PJ).prod PX
  have hB0_zero : Integrable (fun ω : FieldDisorder N L × JointPerturbDisorder N L =>
      Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy w h b 0 ω x)))
      (PF.prod PJ) := by
    have h1 := (variance_enrichedBaseEnergy_add_le hN w h0 hm hb hb0 (u := 0)
      (K := 0) (fun _ => by simp) 0).1.integrable one_le_two
    simpa only [Pi.zero_apply, add_zero] using h1
  have hB0_u : Integrable (fun ω : FieldDisorder N L × JointPerturbDisorder N L =>
      Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy w h b u ω x)))
      (PF.prod PJ) := by
    have h1 := (variance_enrichedBaseEnergy_add_le hN w h0 hm hb hb0 hu 0).1.integrable one_le_two
    simpa only [Pi.zero_apply, add_zero] using h1
  have hBm : ∀ (v : ℕ × ℕ → ℝ) (x : (Fin N → ℤˣ) × L),
      AEMeasurable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ) =>
        enrichedBaseEnergy w h b v ω.1 x) P := fun v x =>
    ((measurable_enrichedBaseEnergy w h b v x).comp measurable_fst).aemeasurable
  have hεm : ∀ (j : ℕ) (x : (Fin N → ℤˣ) × L),
      AEMeasurable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ) =>
        f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j)) P := fun j x =>
    (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
      ((measurable_pi_apply j).comp measurable_snd))).aemeasurable
  have hinc_u : ∀ n : ℕ, ‖∫ ω, enrichedLogPartition f w h b u (n + 1) ω ∂P -
      ∫ ω, enrichedLogPartition f w h b u n ω ∂P‖ ≤ C := fun n =>
    (Real.norm_eq_abs _).trans_le
      (abs_integral_log_sum_exp_add_sum_range_succ_sub_le P (hBm u) hεm (hB0_u.comp_fst PX)
        (fun _ _ _ => hC _) n)
  have hinc_0 : ∀ n : ℕ, ‖∫ ω, enrichedLogPartition f w h b 0 (n + 1) ω ∂P -
      ∫ ω, enrichedLogPartition f w h b 0 n ω ∂P‖ ≤ C := fun n =>
    (Real.norm_eq_abs _).trans_le
      (abs_integral_log_sum_exp_add_sum_range_succ_sub_le P (hBm 0) hεm (hB0_zero.comp_fst PX)
        (fun _ _ _ => hC _) n)
  have hint_u := integrable_poissonMeasure_of_norm_succ_sub_le
    (g := fun n : ℕ => ∫ ω, enrichedLogPartition f w h b u n ω ∂P) hinc_u (N * t).toNNReal
  have hint_0 := integrable_poissonMeasure_of_norm_succ_sub_le
    (g := fun n : ℕ => ∫ ω, enrichedLogPartition f w h b 0 n ω ∂P) hinc_0 (N * t).toNNReal
  -- For each fixed pattern count `n`, swap the last two factors and apply
  -- `integral_log_sum_exp_perturbation_mem_Icc`.
  let e : ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) ≃ᵐ
      ((FieldDisorder N L × (ℕ → Fin N → ℝ)) × JointPerturbDisorder N L) :=
    (MeasurableEquiv.prodAssoc.trans
      ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)).trans
        MeasurableEquiv.prodAssoc.symm
  have he_apply : ∀ ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ),
      e ω = ((ω.1.1, ω.2), ω.1.2) := fun _ => rfl
  have he_mp : MeasurePreserving e P (P₀.prod PJ) :=
    measurePreserving_prod_right_comm PF PJ PX
  have hpoint : ∀ n : ℕ,
      ∫ ω, enrichedLogPartition f w h b u n ω ∂P ∈
        Set.Icc (∫ ω, enrichedLogPartition f w h b 0 n ω ∂P)
          (∫ ω, enrichedLogPartition f w h b 0 n ω ∂P + (K ^ 2 * ∑' p, b p ^ 2) / 2) := by
    intro n
    let H : (FieldDisorder N L × (ℕ → Fin N → ℝ)) → ((Fin N → ℤˣ) × L) → ℝ := fun ω₀ x =>
      -Real.log (2 ^ N) + Real.log (w x.2) - N * h (Fin.last r) / 2 +
        hierarchicalFieldVec h x ⬝ᵥ ω₀.1 +
        ∑ j ∈ Finset.range n, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω₀.2 j)
    have hHm : ∀ x, AEMeasurable (fun ω₀ => H ω₀ x) P₀ := fun x => by
      have h1 : Measurable fun z : FieldDisorder N L => hierarchicalFieldVec h x ⬝ᵥ z := by
        simp only [dotProduct]
        exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
      have h2 : Measurable fun y : ℕ → Fin N → ℝ => ∑ j ∈ Finset.range n,
          f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ y j) :=
        Finset.measurable_sum _ fun j _ => hf.comp
          ((continuous_const.dotProduct continuous_id).measurable.comp (measurable_pi_apply j))
      exact (((measurable_const.add (h1.comp measurable_fst)).add
        (h2.comp measurable_snd))).aemeasurable
    have h0eq : ∀ ω, enrichedLogPartition f w h b 0 n ω =
        Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (H (e ω).1 x)) := fun ω => by
      simp only [enrichedLogPartition, enrichedBaseEnergy, H, he_apply, Pi.zero_apply, mul_zero,
        zero_smul, zero_dotProduct, tsum_zero, add_zero]
    have hHZ : Integrable (fun ω₀ => Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (H ω₀ x))) P₀ := by
      have hi0 : Integrable (fun ω => enrichedLogPartition f w h b 0 n ω) P :=
        integrable_log_sum_exp_add_sum_range P (hBm 0) hεm (fun _ _ _ => hC _)
          (hB0_zero.comp_fst PX) n
      have hi0' : Integrable (fun ω => Real.log (∑ x, Real.exp (H (e ω).1 x))) P :=
        hi0.congr (ae_of_all _ h0eq)
      have hi1 : Integrable (fun ω : (FieldDisorder N L × (ℕ → Fin N → ℝ)) ×
          JointPerturbDisorder N L => Real.log (∑ x, Real.exp (H ω.1 x))) (P₀.prod PJ) :=
        (he_mp.integrable_comp_emb e.measurableEmbedding).1 hi0'
      exact (hi1.integral_prod_left).congr (ae_of_all _ fun ω₀ => by
        simp only [integral_const, probReal_univ, one_smul])
    have hpert := integral_log_sum_exp_perturbation_mem_Icc (P₀ := P₀) hHm hHZ hb hb0
      (fun x p => dotProduct_jointMonomialVec_self hN x p) hu
    have heq_u : ∫ ω, enrichedLogPartition f w h b u n ω ∂P =
        ∫ ω, Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (H ω.1 x +
          ∑' q : ℕ × ℕ, ((b q * u q) • jointMonomialVec x q) ⬝ᵥ ω.2 q)) ∂(P₀.prod PJ) := by
      rw [← he_mp.integral_comp' (fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (H ω.1 x +
          ∑' q : ℕ × ℕ, ((b q * u q) • jointMonomialVec x q) ⬝ᵥ ω.2 q)))]
      refine integral_congr_ae (ae_of_all _ fun ω => congrArg Real.log ?_)
      refine Finset.sum_congr rfl fun x _ => congrArg Real.exp ?_
      simp only [enrichedBaseEnergy, H, he_apply]
      ring
    have heq_0 : ∫ ω, enrichedLogPartition f w h b 0 n ω ∂P =
        ∫ ω₀, Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (H ω₀ x)) ∂P₀ := by
      have hfst := integral_fun_fst (μ := P₀) (ν := PJ)
        (fun ω₀ => Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (H ω₀ x)))
      simp only [probReal_univ, one_smul] at hfst
      rw [← hfst, ← he_mp.integral_comp' (fun ω =>
        Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (H ω.1 x)))]
      exact integral_congr_ae (ae_of_all _ h0eq)
    rw [heq_u, heq_0]
    exact hpert.2
  constructor
  · exact integral_mono hint_0 hint_u fun n => (hpoint n).1
  · calc enrichedMeanLogPartition (N := N) f w b t h u
        ≤ ∫ n, ((∫ ω, enrichedLogPartition f w h b 0 n ω ∂P) +
            (K ^ 2 * ∑' p, b p ^ 2) / 2) ∂poissonMeasure (N * t).toNNReal :=
          integral_mono hint_u (hint_0.add (integrable_const _)) fun n => (hpoint n).2
      _ = enrichedMeanLogPartition (N := N) f w b t h 0 + (K ^ 2 * ∑' p, b p ^ 2) / 2 := by
          rw [integral_add hint_0 (integrable_const _), integral_const, probReal_univ, one_smul]
          rfl

/-- **Lipschitz dependence of `enrichedMeanLogPartition` on `(h, u)`:** if `0 ≤ h₁ 0, h₂ 0`,
`h₁, h₂` are monotone, and `|u₁ p|, |u₂ p| ≤ K`, then changing `(h₁, u₁)` to `(h₂, u₂)` changes
`enrichedMeanLogPartition` by at most
`N * (3 / 2) * (sup_i |h₁ i - h₂ i|) + 2 * K * ∑' p, b p ^ 2 * |u₁ p - u₂ p|`.
In particular, `enrichedMeanLogPartition` is jointly continuous in `(t, h, u)` on any compact box
`[0, α] × {0 ≤ h 0 ≤ … ≤ h r ≤ H} × [1, 2]^m`. -/
theorem abs_enrichedMeanLogPartition_sub_hu_le (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    (w : L → ℝ) {h₁ h₂ : Fin (r + 1) → ℝ} (h₁0 : 0 ≤ h₁ 0) (hm₁ : Monotone h₁)
    (h₂0 : 0 ≤ h₂ 0) (hm₂ : Monotone h₂)
    {b u₁ u₂ : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ}
    (hu₁ : ∀ p, |u₁ p| ≤ K) (hu₂ : ∀ p, |u₂ p| ≤ K)
    {δh δu : ℝ} (hδh : ∀ i : Fin (r + 1), |h₁ i - h₂ i| ≤ δh)
    (hδu : ∀ p : ℕ × ℕ, |u₁ p - u₂ p| ≤ δu) (t : ℝ) :
    |enrichedMeanLogPartition (N := N) f w b t h₁ u₁ -
      enrichedMeanLogPartition (N := N) f w b t h₂ u₂| ≤
      (3 / 2 : ℝ) * N * δh + 2 * K * δu * ∑' p, b p ^ 2 := by
  set PB := (fieldDisorderLaw N L).prod (jointPerturbLaw N L)
  set PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
  set P := PB.prod PX
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hu₁ (0, 0))
  have hδu0 : 0 ≤ δu := (abs_nonneg _).trans (hδu (0, 0))
  have hδh0 : 0 ≤ δh := (abs_nonneg _).trans (hδh 0)
  have hb2 : Summable fun p => b p ^ 2 := hb.pow two_pos
  -- Gaussian law and covariance of the random part for `(h₁, u₁)` and `(h₂, u₂)`
  let X : (Fin (r + 1) → ℝ) → (ℕ × ℕ → ℝ) →
      (FieldDisorder N L × JointPerturbDisorder N L) → ((Fin N → ℤˣ) × L) → ℝ :=
    fun h u ω x => hierarchicalFieldVec h x ⬝ᵥ ω.1 +
      ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ ω.2 p
  have hGauss : ∀ (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ), 0 ≤ h 0 → Monotone h →
      (∀ p, |u p| ≤ K) →
      HasGaussianLaw (X h u) PB ∧ (∀ x, ∫ ω, X h u ω x ∂PB = 0) ∧
      ∀ x y, ∫ ω, X h u ω x * X h u ω y ∂PB =
        ((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
          h (Fin.prefixOverlap x.2.1 y.2.1) +
        ∑' p : ℕ × ℕ, (b p * u p) ^ 2 * (jointMonomialVec x p ⬝ᵥ jointMonomialVec y p) := by
    intro h u hh0 hhm hu
    have h1 := hasGaussianLaw_dotProduct_family (hierarchicalFieldVec (N := N) (L := L) h)
    have h1_0 : ∀ x,
        ∫ ω, hierarchicalFieldVec (N := N) (L := L) h x ⬝ᵥ ω ∂fieldDisorderLaw N L = 0 :=
      fun _ => integral_dotProduct_pi_gaussianReal _
    have hc1 : ∀ x p, jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec x p = 1 :=
      fun x p => dotProduct_jointMonomialVec_self hN x p
    have hs := summable_sqrt_smul_dotProduct hb hb0 hc1 hu
    have h2 := hasGaussianLaw_tsum_dotProduct hs
    have h2_0 : ∀ x, ∫ ω, ∑' p, ((b p * u p) • jointMonomialVec (N := N) (L := L) x p) ⬝ᵥ ω p
        ∂jointPerturbLaw N L = 0 := fun x => integral_tsum_dotProduct_eq_zero (hs x)
    obtain ⟨hG, hG0, hGcov⟩ := h1.add_prod_of_centered h2 h1_0 h2_0 id id
    refine ⟨hG, hG0, fun x y => ?_⟩
    have hcov := hGcov x y
    simp only [id] at hcov
    rw [hcov, integral_dotProduct_mul_dotProduct_pi_gaussianReal,
      dotProduct_hierarchicalFieldVec hh0 hhm,
      integral_tsum_dotProduct_mul_tsum_dotProduct (hs x) (hs y)]
    congr 1
    refine tsum_congr fun p => ?_
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨hG₁, h0₁, hcov₁⟩ := hGauss h₁ u₁ h₁0 hm₁ hu₁
  obtain ⟨hG₂, h0₂, hcov₂⟩ := hGauss h₂ u₂ h₂0 hm₂ hu₂
  -- Bound the covariance difference between `X h₁ u₁` and `X h₂ u₂`
  have hcov_diff : ∀ x y : (Fin N → ℤˣ) × L,
      |∫ ω, X h₁ u₁ ω x * X h₁ u₁ ω y ∂PB - ∫ ω, X h₂ u₂ ω x * X h₂ u₂ ω y ∂PB| ≤
        N * δh + 2 * K * δu * ∑' p, b p ^ 2 := by
    intro x y
    rw [hcov₁ x y, hcov₂ x y]
    have hdot_le : |(fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))| ≤ N := by
      simp only [dotProduct]
      calc |∑ i : Fin N, ((x.1 i : ℤ) : ℝ) * ((y.1 i : ℤ) : ℝ)|
          ≤ ∑ i : Fin N, |((x.1 i : ℤ) : ℝ) * ((y.1 i : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _i : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by
            rw [abs_mul, abs_unit_intCast, abs_unit_intCast, mul_one]
        _ = N := by simp
    have hJ_le : ∀ p : ℕ × ℕ,
        |jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p| ≤ 1 := by
      intro p
      rw [dotProduct_jointMonomialVec, abs_mul, abs_pow, abs_pow]
      have hR : |(N : ℝ)⁻¹ *
          (fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))| ≤ 1 := by
        rw [abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg N)]
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
        rw [inv_mul_le_one₀ hNpos]
        exact hdot_le
      have hT : |shiftedTreeOverlap x.2.1 y.2.1| ≤ 1 := by
        have hm := shiftedTreeOverlap_mem_Icc x.2.1 y.2.1
        rw [abs_of_nonneg hm.1]; exact hm.2
      calc |(N : ℝ)⁻¹ *
              (fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))| ^ p.1 *
              |shiftedTreeOverlap x.2.1 y.2.1| ^ p.2
          ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg _) hR) (pow_le_one₀ (abs_nonneg _) hT)
            (pow_nonneg (abs_nonneg _) _) zero_le_one
        _ = 1 := one_mul 1
    have hsum_term : ∀ p : ℕ × ℕ,
        |((b p * u₁ p) ^ 2 - (b p * u₂ p) ^ 2) *
          (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p)| ≤
        2 * K * δu * b p ^ 2 := fun p => by
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hJ_le p)).trans ?_
      have hsq : (b p * u₁ p) ^ 2 - (b p * u₂ p) ^ 2 =
          b p ^ 2 * ((u₁ p - u₂ p) * (u₁ p + u₂ p)) := by ring
      rw [hsq, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
      have hadd : |u₁ p + u₂ p| ≤ 2 * K :=
        (abs_add_le _ _).trans (by linarith [hu₁ p, hu₂ p])
      have hprod : |u₁ p - u₂ p| * |u₁ p + u₂ p| ≤ δu * (2 * K) :=
        mul_le_mul (hδu p) hadd (abs_nonneg _) hδu0
      nlinarith [sq_nonneg (b p)]
    have hs1 : Summable fun p : ℕ × ℕ =>
        (b p * u₁ p) ^ 2 * (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p) := by
      refine Summable.of_norm_bounded (hb2.mul_left (K ^ 2)) fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine (mul_le_of_le_one_right (sq_nonneg _) (hJ_le p)).trans ?_
      rw [mul_pow, mul_comm (b p ^ 2)]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hu₁ p)).1 (abs_le.1 (hu₁ p)).2)
        (sq_nonneg _)
    have hs2 : Summable fun p : ℕ × ℕ =>
        (b p * u₂ p) ^ 2 * (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p) := by
      refine Summable.of_norm_bounded (hb2.mul_left (K ^ 2)) fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine (mul_le_of_le_one_right (sq_nonneg _) (hJ_le p)).trans ?_
      rw [mul_pow, mul_comm (b p ^ 2)]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hu₂ p)).1 (abs_le.1 (hu₂ p)).2)
        (sq_nonneg _)
    have htsum_le :
        |(∑' p, (b p * u₁ p) ^ 2 *
            (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p)) -
          (∑' p, (b p * u₂ p) ^ 2 *
            (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p))| ≤
        2 * K * δu * ∑' p, b p ^ 2 := by
      rw [← hs1.tsum_sub hs2]
      have hrew : (fun p : ℕ × ℕ =>
          (b p * u₁ p) ^ 2 * (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p) -
          (b p * u₂ p) ^ 2 * (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p)) =
        fun p => ((b p * u₁ p) ^ 2 - (b p * u₂ p) ^ 2) *
          (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p) := by
        funext p; ring
      rw [hrew, ← tsum_mul_left]
      have hdom : Summable fun p : ℕ × ℕ => 2 * K * δu * b p ^ 2 := hb2.mul_left (2 * K * δu)
      have hnorm : Summable fun p : ℕ × ℕ =>
          ‖((b p * u₁ p) ^ 2 - (b p * u₂ p) ^ 2) *
            (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p)‖ :=
        hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => by
          rw [Real.norm_eq_abs]; exact hsum_term p
      calc |∑' p, ((b p * u₁ p) ^ 2 - (b p * u₂ p) ^ 2) *
              (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p)|
          = ‖∑' p, ((b p * u₁ p) ^ 2 - (b p * u₂ p) ^ 2) *
              (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∑' p, ‖((b p * u₁ p) ^ 2 - (b p * u₂ p) ^ 2) *
              (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p)‖ :=
            norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' p, 2 * K * δu * b p ^ 2 :=
            hnorm.tsum_le_tsum (fun p => by rw [Real.norm_eq_abs]; exact hsum_term p) hdom
    have hfield_le :
        |((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
            h₁ (Fin.prefixOverlap x.2.1 y.2.1) -
          ((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
            h₂ (Fin.prefixOverlap x.2.1 y.2.1)| ≤ N * δh := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul hdot_le (hδh _) (abs_nonneg _) (Nat.cast_nonneg N)
    calc |(_ + _) - (_ + _)|
        = |((((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
              h₁ (Fin.prefixOverlap x.2.1 y.2.1) -
            ((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
              h₂ (Fin.prefixOverlap x.2.1 y.2.1)) +
          ((∑' p, (b p * u₁ p) ^ 2 *
              (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p)) -
            (∑' p, (b p * u₂ p) ^ 2 *
              (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p))))| := by
          congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hfield_le htsum_le)
  -- For each fixed pattern count `n` and pattern realization `y`, compare via Gaussian covariance
  -- comparison plus the deterministic diagonal shift `-N (h₁_r - h₂_r) / 2`.
  have hpoint : ∀ n : ℕ,
      |∫ ω, enrichedLogPartition f w h₁ b u₁ n ω ∂P -
        ∫ ω, enrichedLogPartition f w h₂ b u₂ n ω ∂P| ≤
      (3 / 2 : ℝ) * N * δh + 2 * K * δu * ∑' p, b p ^ 2 := by
    intro n
    have hint : ∀ (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ), 0 ≤ h 0 → Monotone h →
        (∀ p, |u p| ≤ K) →
        Integrable (fun ω => enrichedLogPartition f w h b u n ω) P := fun h u hh0 hhm hu => by
      have hB0 : Integrable (fun ω : FieldDisorder N L × JointPerturbDisorder N L =>
          Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy w h b u ω x))) PB := by
        simpa only [Pi.zero_apply, add_zero] using
          (variance_enrichedBaseEnergy_add_le hN w hh0 hhm hb hb0 hu 0).1.integrable one_le_two
      exact integrable_log_sum_exp_add_sum_range P
        (fun x => ((measurable_enrichedBaseEnergy w h b u x).comp measurable_fst).aemeasurable)
        (fun j x => (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
          ((measurable_pi_apply j).comp measurable_snd))).aemeasurable)
        (fun _ _ _ => hC _) (hB0.comp_fst PX) n
    have hi₁ := hint h₁ u₁ h₁0 hm₁ hu₁
    have hi₂ := hint h₂ u₂ h₂0 hm₂ hu₂
    rw [integral_prod_symm _ hi₁, integral_prod_symm _ hi₂,
      ← integral_sub hi₁.integral_prod_right hi₂.integral_prod_right]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (integrable_const _) (ae_of_all _ fun y => ?_)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    -- Pull out the deterministic diagonal shift `-N h_r / 2` from each log-partition function.
    let det : (Fin N → ℤˣ) × L → ℝ := fun x =>
      -Real.log (2 ^ N) + Real.log (w x.2) +
        ∑ j ∈ Finset.range n, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ y j)
    have hshift : ∀ (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ)
        (ω₁ : FieldDisorder N L × JointPerturbDisorder N L),
        enrichedLogPartition f w h b u n (ω₁, y) =
          Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (X h u ω₁ x + det x)) -
            N * h (Fin.last r) / 2 := fun h u ω₁ => by
      have hpos : 0 < ∑ x : (Fin N → ℤˣ) × L, Real.exp (X h u ω₁ x + det x) :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      have hexp : ∑ x : (Fin N → ℤˣ) × L,
          Real.exp (enrichedBaseEnergy w h b u ω₁ x +
            ∑ j ∈ Finset.range n, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ y j)) =
          Real.exp (-(N * h (Fin.last r) / 2)) *
            ∑ x : (Fin N → ℤˣ) × L, Real.exp (X h u ω₁ x + det x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Real.exp_add]
        congr 1
        simp only [enrichedBaseEnergy, X, det]
        ring
      simp only [enrichedLogPartition, hexp, Real.log_mul (Real.exp_pos _).ne' hpos.ne',
        Real.log_exp]
      ring
    simp_rw [hshift]
    rw [integral_sub ((hG₁.memLp_log_sum_exp det).integrable one_le_two) (integrable_const _),
      integral_sub ((hG₂.memLp_log_sum_exp det).integrable one_le_two) (integrable_const _),
      integral_const, integral_const, probReal_univ, one_smul, one_smul]
    have hcmp := abs_integral_log_sum_exp_sub_le_of_covariance
      (X := fun x ω => X h₂ u₂ ω x) (Y := fun x ω => X h₁ u₁ ω x)
      hG₂ hG₁ h0₂ h0₁ hcov_diff det
    have hdiag : |N * h₂ (Fin.last r) / 2 - N * h₁ (Fin.last r) / 2| ≤ N * δh / 2 := by
      have : N * h₂ (Fin.last r) / 2 - N * h₁ (Fin.last r) / 2 =
          -(N / 2) * (h₁ (Fin.last r) - h₂ (Fin.last r)) := by ring
      rw [this, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
      have := mul_le_mul_of_nonneg_left (hδh (Fin.last r)) (by positivity : (0 : ℝ) ≤ N / 2)
      linarith
    calc |(∫ ω, Real.log (∑ x, Real.exp (X h₁ u₁ ω x + det x)) ∂PB - N * h₁ (Fin.last r) / 2) -
          (∫ ω, Real.log (∑ x, Real.exp (X h₂ u₂ ω x + det x)) ∂PB - N * h₂ (Fin.last r) / 2)|
        = |(∫ ω, Real.log (∑ x, Real.exp (X h₁ u₁ ω x + det x)) ∂PB -
            ∫ ω, Real.log (∑ x, Real.exp (X h₂ u₂ ω x + det x)) ∂PB) +
          (N * h₂ (Fin.last r) / 2 - N * h₁ (Fin.last r) / 2)| := by congr 1; ring
      _ ≤ (N * δh + 2 * K * δu * ∑' p, b p ^ 2) + N * δh / 2 :=
          (abs_add_le _ _).trans (add_le_add hcmp hdiag)
      _ = (3 / 2 : ℝ) * N * δh + 2 * K * δu * ∑' p, b p ^ 2 := by ring
  -- Integrate over the Poisson pattern count `n ~ Po(N t)`.
  have hint_Po : ∀ (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ), 0 ≤ h 0 → Monotone h →
      (∀ p, |u p| ≤ K) →
      Integrable (fun n : ℕ => ∫ ω, enrichedLogPartition f w h b u n ω ∂P)
        (poissonMeasure (N * t).toNNReal) := fun h u hh0 hhm hu => by
    have hB0 : Integrable (fun ω : FieldDisorder N L × JointPerturbDisorder N L =>
        Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy w h b u ω x))) PB := by
      simpa only [Pi.zero_apply, add_zero] using
        (variance_enrichedBaseEnergy_add_le hN w hh0 hhm hb hb0 hu 0).1.integrable one_le_two
    have hinc : ∀ n : ℕ, ‖∫ ω, enrichedLogPartition f w h b u (n + 1) ω ∂P -
        ∫ ω, enrichedLogPartition f w h b u n ω ∂P‖ ≤ C := fun n =>
      (Real.norm_eq_abs _).trans_le
        (abs_integral_log_sum_exp_add_sum_range_succ_sub_le P
          (fun x => ((measurable_enrichedBaseEnergy w h b u x).comp measurable_fst).aemeasurable)
          (fun j x => (hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
            ((measurable_pi_apply j).comp measurable_snd))).aemeasurable)
          (hB0.comp_fst PX) (fun _ _ _ => hC _) n)
    exact integrable_poissonMeasure_of_norm_succ_sub_le
      (g := fun n : ℕ => ∫ ω, enrichedLogPartition f w h b u n ω ∂P) hinc (N * t).toNNReal
  rw [enrichedMeanLogPartition, enrichedMeanLogPartition,
    ← integral_sub (hint_Po h₁ u₁ h₁0 hm₁ hu₁) (hint_Po h₂ u₂ h₂0 hm₂ hu₂)]
  exact (abs_integral_le_integral_abs).trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
      (ae_of_all _ hpoint)).trans_eq (by rw [integral_const, probReal_univ, one_smul]))

/-- **Reduction at `h = 0`, `u = 0` to the Poisson perceptron free energy:**
when `h = 0`, `u = 0`, and `w : L → ℝ` are positive weights summing to `1`, the finite-leaf
enriched mean log-partition function equals the expected Poisson perceptron free energy
`∫ n, ∫ x, perceptronFreeEnergy f (fun a : Fin n => x a) ∂PX ∂Po(N t)`. -/
theorem enrichedMeanLogPartition_zero_eq_poisson_perceptronFreeEnergy
    {L : Finset (Fin r → V)} {f : ℝ → ℝ}
    {w : L → ℝ} (hw : ∀ γ, 0 < w γ) (hwsum : ∑ γ : L, w γ = 1)
    (b : ℕ × ℕ → ℝ) (t : ℝ) :
    enrichedMeanLogPartition (N := N) f w b t 0 0 =
      ∫ n, ∫ x, perceptronFreeEnergy f (fun a : Fin n => x a)
        ∂(Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1)
        ∂poissonMeasure (N * t).toNNReal := by
  set PB := (fieldDisorderLaw N L).prod (jointPerturbLaw N L)
  set PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
  have hpoint : ∀ (n : ℕ) (ω₁ : FieldDisorder N L × JointPerturbDisorder N L) (y : ℕ → Fin N → ℝ),
      enrichedLogPartition f w 0 b 0 n (ω₁, y) =
        perceptronFreeEnergy f (fun a : Fin n => y a) := by
    intro n ω₁ y
    rw [enrichedLogPartition,
      perceptronFreeEnergy_eq_log_sum_exp_sum_range f n (fun j (y : ℕ → Fin N → ℝ) => y j) y]
    have hbase : ∀ x : (Fin N → ℤˣ) × L,
        enrichedBaseEnergy w 0 b 0 ω₁ x = -Real.log (2 ^ N) + Real.log (w x.2) := fun x => by
      have hvec : hierarchicalFieldVec (N := N) (L := L) 0 x = 0 := by
        funext idx
        cases idx with
        | mk a i =>
          cases a with
          | none => simp [hierarchicalFieldVec]
          | some p => simp [hierarchicalFieldVec]
      simp [enrichedBaseEnergy, hvec]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hfac : ∀ γ : L,
        Real.exp (enrichedBaseEnergy w 0 b 0 ω₁ (σ, γ) +
          ∑ j ∈ Finset.range n, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ y j)) =
        w γ * Real.exp (-Real.log (2 ^ N) +
          ∑ j ∈ Finset.range n, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ y j)) := by
      intro γ
      rw [hbase (σ, γ),
        show -Real.log (2 ^ N) + Real.log (w γ) +
          ∑ j ∈ Finset.range n, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ y j) =
          Real.log (w γ) + (-Real.log (2 ^ N) +
            ∑ j ∈ Finset.range n, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)) ⬝ᵥ y j))
          by ring,
        Real.exp_add, Real.exp_log (hw γ)]
    simp_rw [hfac, ← Finset.sum_mul, hwsum, one_mul]
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  dsimp only
  have hfst := integral_fun_snd (μ := PB) (ν := PX)
    (fun y : ℕ → Fin N → ℝ => perceptronFreeEnergy f (fun a : Fin n => y a))
  simp only [probReal_univ, one_smul] at hfst
  change ∫ ω, enrichedLogPartition f w 0 b 0 n ω ∂(PB.prod PX) =
    ∫ x, perceptronFreeEnergy f (fun a : Fin n => x a) ∂PX
  rw [← hfst]
  exact integral_congr_ae (ae_of_all _ fun ⟨ω₁, y⟩ => hpoint n ω₁ y)

end EnrichedContinuityAndBounds

section EnrichedGhirlandaGuerra

variable {r N : ℕ} {V : Type*} [DecidableEq V]

/-- **The joint overlap kernel `(R, T)`** on `(Fin N → ℤˣ) × L`, pairing the normalized Ising spin
overlap `N⁻¹ (σ · σ')` with the shifted tree overlap `shiftedTreeOverlap γ γ'`. -/
noncomputable def enrichedJointOverlap {L : Finset (Fin r → V)}
    (x y : (Fin N → ℤˣ) × L) : ℝ × ℝ :=
  ((N : ℝ)⁻¹ * (fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ)),
    shiftedTreeOverlap x.2.1 y.2.1)

/-- The random Gibbs measure of the finite-leaf enriched model, indexed by the disorder
`(n, (ω_field, ω_pert), y_patterns)` in
`ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ))`. -/
noncomputable def enrichedGibbs {L : Finset (Fin r → V)}
    [MeasurableSpace ((Fin N → ℤˣ) × L)]
    (f : ℝ → ℝ) (w : L → ℝ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (d : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ))) :
    Measure ((Fin N → ℤˣ) × L) :=
  Measure.count.tilted fun x =>
    enrichedBaseEnergy w h b u d.2.1 x +
      ∑ j ∈ Finset.range d.1, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ d.2.2 j)

/-- **Fixed-size joint Ghirlanda–Guerra defect bound for the finite-leaf enriched model**
(OpenAI, Lemma 5.5, finite-`N` estimate): at a parameter `u` bounded by `K` with `u p > 0`, if
the second difference of `enrichedMeanLogPartition` in coordinate `p` with step `s > 0` is at most
`κ` and `|u p ± s| ≤ K`, then for any `|Φ| ≤ 1` of `n` replicas, the Ghirlanda–Guerra defect for
the mixed monomial `R^{p.1} T^{p.2}` under the Poissonized enriched Gibbs measure is at most
`(Real.log 2 + κ + 3 * √(N * h r + K² * ∑ b² + 3 * C² * (N * t).toNNReal)) / (s * u p * b p²)`.
-/
theorem abs_enriched_ghirlandaGuerra_defect_le (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    (w : L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ q, 0 < b q) {K : ℝ} (hu : ∀ q, |u q| ≤ K)
    {p : ℕ × ℕ} (hup : 0 < u p) {s κ : ℝ} (hs : 0 < s)
    (hplusK : |u p + s| ≤ K) (hminusK : |u p - s| ≤ K) (t : ℝ)
    (hκ : enrichedMeanLogPartition (N := N) f w b t h (Function.update u p (u p + s)) +
      enrichedMeanLogPartition (N := N) f w b t h (Function.update u p (u p - s)) -
      2 * enrichedMeanLogPartition (N := N) f w b t h u ≤ κ)
    {R : Type*} [Fintype R] [DecidableEq R] (r₀ : R)
    {Φ : (R → (Fin N → ℤˣ) × L) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    let rPo := (N * t).toNNReal
    let P := (poissonMeasure rPo).prod
      (((fieldDisorderLaw N L).prod (jointPerturbLaw N L)).prod
        (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1))
    |(∫ d, ∫ σ, Φ (fun i => σ (some i)) *
        (∑ i ∈ univ.erase r₀,
            (enrichedJointOverlap (σ (some r₀)) (σ (some i))).1 ^ p.1 *
              (enrichedJointOverlap (σ (some r₀)) (σ (some i))).2 ^ p.2 -
          Fintype.card R *
            ((enrichedJointOverlap (σ (some r₀)) (σ none)).1 ^ p.1 *
              (enrichedJointOverlap (σ (some r₀)) (σ none)).2 ^ p.2))
        ∂(Measure.pi fun _ : Option R => enrichedGibbs f w h b u d) ∂P) +
      (∫ d, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => enrichedGibbs f w h b u d) ∂P) *
      (∫ d, ∫ σ, (enrichedJointOverlap (σ 0) (σ 1)).1 ^ p.1 *
          (enrichedJointOverlap (σ 0) (σ 1)).2 ^ p.2
        ∂(Measure.pi fun _ : Fin 2 => enrichedGibbs f w h b u d) ∂P)| ≤
      (Real.log 2 + κ + 3 * √(N * h (Fin.last r) + K ^ 2 * ∑' q, b q ^ 2 +
        3 * (C : ℝ) ^ 2 * rPo)) / (s * u p * b p ^ 2) := by
  intro rPo P
  set PF := fieldDisorderLaw N L
  set PJ := jointPerturbLaw N L
  set PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
  set P₀ := (poissonMeasure rPo).prod (PF.prod PX)
  -- Reorder `P = Po × ((PF × PJ) × PX)` to `P₀ × PJ = (Po × (PF × PX)) × PJ`.
  let e : (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ))) ≃ᵐ
      ((ℕ × (FieldDisorder N L × (ℕ → Fin N → ℝ))) × JointPerturbDisorder N L) :=
    ((MeasurableEquiv.refl ℕ).prodCongr
      ((MeasurableEquiv.prodAssoc.trans
        ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)).trans
          MeasurableEquiv.prodAssoc.symm)).trans
      MeasurableEquiv.prodAssoc.symm
  have he_apply : ∀ d : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)),
      e d = ((d.1, (d.2.1.1, d.2.2)), d.2.1.2) := fun _ => rfl
  have he_mp : MeasurePreserving e P (P₀.prod PJ) :=
    (measurePreserving_prodAssoc (poissonMeasure rPo) (PF.prod PX) PJ).symm.comp
      ((MeasurePreserving.id (poissonMeasure rPo)).prod
        (measurePreserving_prod_right_comm PF PJ PX))
  let H : (ℕ × (FieldDisorder N L × (ℕ → Fin N → ℝ))) → ((Fin N → ℤˣ) × L) → ℝ := fun ω₀ x =>
    -Real.log (2 ^ N) + Real.log (w x.2) - N * h (Fin.last r) / 2 +
      hierarchicalFieldVec h x ⬝ᵥ ω₀.2.1 +
      ∑ j ∈ Finset.range ω₀.1, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω₀.2.2 j)
  have hHm : ∀ x, Measurable fun ω₀ : ℕ × (FieldDisorder N L × (ℕ → Fin N → ℝ)) => H ω₀ x := by
    intro x
    have h1 : Measurable fun z : FieldDisorder N L => hierarchicalFieldVec h x ⬝ᵥ z := by
      simp only [dotProduct]
      exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
    have h2 : Measurable fun p : ℕ × (ℕ → Fin N → ℝ) =>
        ∑ j ∈ Finset.range p.1, f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ p.2 j) :=
      measurable_from_prod_countable_right fun n =>
        Finset.measurable_sum (Finset.range n) fun j _ => hf.comp
          ((continuous_const.dotProduct continuous_id).measurable.comp (measurable_pi_apply j))
    exact (measurable_const.add (h1.comp (measurable_fst.comp measurable_snd))).add
      (h2.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  -- Integrability of the unperturbed log-partition function `log ∑ exp H` under `P₀`.
  have hmemLp_u : ∀ (v : ℕ × ℕ → ℝ), (∀ q, |v q| ≤ K) →
      MemLp (fun d : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) =>
        enrichedLogPartition f w h b v d.1 d.2) 2 P := by
    intro v hv
    have hB0 : MemLp (fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy w h b v ω x))) 2 (PF.prod PJ) := by
      simpa only [Pi.zero_apply, add_zero] using
        (variance_enrichedBaseEnergy_add_le hN w h0 hm hb (fun q => (hb0 q).le) hv 0).1
    have hεm : ∀ (j : ℕ) (x : (Fin N → ℤˣ) × L),
        Measurable fun y : Fin N → ℝ =>
          f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ y) := fun _ x =>
      hf.comp (continuous_const.dotProduct continuous_id).measurable
    have hBm : ∀ x : (Fin N → ℤˣ) × L,
        Measurable fun ω : FieldDisorder N L × JointPerturbDisorder N L =>
          enrichedBaseEnergy w h b v ω x :=
      measurable_enrichedBaseEnergy w h b v
    -- Combine across `n ~ Po(rPo)` via `MemLp` on the product space: `|F(n, ω)| ≤ |F(0, ω)| + C n`.
    have hmeas : AEStronglyMeasurable
        (fun d : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) =>
          enrichedLogPartition f w h b v d.1 d.2) P := by
      refine (measurable_from_prod_countable_right fun n => ?_).aestronglyMeasurable
      exact Real.measurable_log.comp (Finset.measurable_sum _ fun x _ => Real.measurable_exp.comp
        (((hBm x).comp measurable_fst).add (Finset.measurable_sum (Finset.range n) fun j _ =>
          (hεm j x).comp ((measurable_pi_apply j).comp measurable_snd))))
    have hdom : MemLp (fun d : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
        (ℕ → Fin N → ℝ)) =>
        |Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy w h b v d.2.1 x))| +
          (C : ℝ) * (d.1 : ℝ)) 2 P :=
      ((hB0.comp_fst PX).abs.comp_snd (poissonMeasure rPo)).add
        (((memLp_natCast_poissonMeasure rPo).const_mul (C : ℝ)).comp_fst ((PF.prod PJ).prod PX))
    refine hdom.mono' hmeas (ae_of_all _ fun d => ?_)
    have hdiff : |enrichedLogPartition f w h b v d.1 d.2 -
        Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy w h b v d.2.1 x))| ≤
        (C : ℝ) * (d.1 : ℝ) := by
      have hstep : ∀ k : ℕ, |enrichedLogPartition f w h b v k d.2 -
          Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy w h b v d.2.1 x))| ≤
          (C : ℝ) * (k : ℝ) := by
        intro k
        induction k with
        | zero => simp [enrichedLogPartition]
        | succ k ih =>
          have h1 : |enrichedLogPartition f w h b v (k + 1) d.2 -
              enrichedLogPartition f w h b v k d.2| ≤ C :=
            abs_log_sum_exp_add_sum_range_succ_sub_le
              (B := fun (ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) x =>
                enrichedBaseEnergy w h b v ω.1 x)
              (ε := fun j ω x => f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j))
              (C := C) (fun _ _ _ => hC _) k d.2
          have htri := abs_sub_le (enrichedLogPartition f w h b v (k + 1) d.2)
            (enrichedLogPartition f w h b v k d.2)
            (Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy w h b v d.2.1 x)))
          push_cast
          linarith
      exact hstep d.1
    have := abs_sub_abs_le_abs_sub (enrichedLogPartition f w h b v d.1 d.2)
      (Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy w h b v d.2.1 x)))
    rw [Real.norm_eq_abs]
    linarith
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hu (0, 0))
  have h0eq : ∀ d, enrichedLogPartition f w h b 0 d.1 d.2 =
      Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (H (e d).1 x)) := fun d => by
    simp only [enrichedLogPartition, enrichedBaseEnergy, H, he_apply, Pi.zero_apply, mul_zero,
      zero_smul, zero_dotProduct, tsum_zero, add_zero]
  have hHZ : Integrable (fun ω₀ => Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (H ω₀ x))) P₀ := by
    have hi0 : Integrable (fun d => enrichedLogPartition f w h b 0 d.1 d.2) P :=
      (hmemLp_u 0 (fun _ => by simpa using hK0)).integrable one_le_two
    have hi1 : Integrable (fun ω : (ℕ × (FieldDisorder N L × (ℕ → Fin N → ℝ))) ×
        JointPerturbDisorder N L => Real.log (∑ x, Real.exp (H ω.1 x))) (P₀.prod PJ) :=
      (he_mp.integrable_comp_emb e.measurableEmbedding).1 (hi0.congr (ae_of_all _ h0eq))
    exact hi1.integral_prod_left.congr (ae_of_all _ fun ω₀ => by
      simp only [integral_const, probReal_univ, one_smul])
  -- Define `φ` and `G` on `P₀ × PJ` matching `abs_perturbation_defect_le_of_second_difference`.
  let φ : (ℕ × ℕ → ℝ) →
      ((ℕ × (FieldDisorder N L × (ℕ → Fin N → ℝ))) × JointPerturbDisorder N L) → ℝ :=
    fun y ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
      Real.exp (H ω.1 x + ∑' q : ℕ × ℕ, ((b q * y q) • jointMonomialVec x q) ⬝ᵥ ω.2 q))
  let G : (ℕ × ℕ → ℝ) → ((ℕ × (FieldDisorder N L × (ℕ → Fin N → ℝ))) × JointPerturbDisorder N L) →
      Measure ((Fin N → ℤˣ) × L) :=
    fun y ω => Measure.count.tilted fun x =>
      H ω.1 x + ∑' q : ℕ × ℕ, ((b q * y q) • jointMonomialVec x q) ⬝ᵥ ω.2 q
  have hφ_comp : ∀ (y : ℕ × ℕ → ℝ) (d : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → Fin N → ℝ))), φ y (e d) = enrichedLogPartition f w h b y d.1 d.2 := fun y d => by
    simp only [φ, enrichedLogPartition, enrichedBaseEnergy, H, he_apply]
    congr 1; refine Finset.sum_congr rfl fun x _ => congrArg Real.exp ?_; ring
  have hG_comp : ∀ (y : ℕ × ℕ → ℝ) (d : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → Fin N → ℝ))), G y (e d) = enrichedGibbs f w h b y d := fun y d => by
    simp only [G, enrichedGibbs, enrichedBaseEnergy, H, he_apply]
    congr 1; funext x; ring
  have hmean_eq : ∀ (y : ℕ × ℕ → ℝ), (∀ q, |y q| ≤ K) →
      ∫ ω, φ y ω ∂(P₀.prod PJ) = enrichedMeanLogPartition (N := N) f w b t h y := fun y hy => by
    rw [← he_mp.integral_comp' (φ y)]
    simp_rw [hφ_comp y]
    exact integral_prod _ ((hmemLp_u y hy).integrable one_le_two)
  -- Verify `hv` and `hκ` for `abs_perturbation_defect_le_of_second_difference`.
  have hv_bound : ∀ y0 ∈ ({u p - s, u p, u p + s} : Set ℝ),
      ∫ ω, |φ (Function.update u p y0) ω - ∫ ω', φ (Function.update u p y0) ω' ∂(P₀.prod PJ)|
        ∂(P₀.prod PJ) ≤
      √(N * h (Fin.last r) + K ^ 2 * ∑' q, b q ^ 2 + 3 * (C : ℝ) ^ 2 * rPo) := by
    intro y0 hy0
    have hyv : ∀ q, |Function.update u p y0 q| ≤ K := fun q => by
      by_cases hq : q = p
      · subst hq
        simp only [Function.update_self]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy0
        rcases hy0 with h1 | h2 | h3
        · rw [h1]; exact hminusK
        · rw [h2]; exact hu q
        · rw [h3]; exact hplusK
      · simp only [Function.update_of_ne hq]; exact hu q
    have hmemP := hmemLp_u (Function.update u p y0) hyv
    have hvar := variance_enrichedLogPartition_poisson_le hN hf hC w h0 hm hb
      (fun q => (hb0 q).le) hyv rPo
    have hL1 := (integral_abs_sub_integral_le_sqrt_variance hmemP).trans (Real.sqrt_le_sqrt hvar)
    have h1 : ∫ ω, |φ (Function.update u p y0) ω -
          ∫ ω', φ (Function.update u p y0) ω' ∂(P₀.prod PJ)| ∂(P₀.prod PJ) =
        ∫ d, |enrichedLogPartition f w h b (Function.update u p y0) d.1 d.2 -
          ∫ d', enrichedLogPartition f w h b (Function.update u p y0) d'.1 d'.2 ∂P| ∂P := by
      rw [← he_mp.integral_comp' (fun ω => |φ (Function.update u p y0) ω -
          ∫ ω', φ (Function.update u p y0) ω' ∂(P₀.prod PJ)|),
        ← he_mp.integral_comp' (φ (Function.update u p y0))]
      simp_rw [hφ_comp]
    rw [h1]
    exact hL1
  have hu_plus : ∀ q, |Function.update u p (u p + s) q| ≤ K := fun q => by
    rcases eq_or_ne q p with rfl | hq
    · simpa using hplusK
    · simpa [hq] using hu q
  have hu_minus : ∀ q, |Function.update u p (u p - s) q| ≤ K := fun q => by
    rcases eq_or_ne q p with rfl | hq
    · simpa using hminusK
    · simpa [hq] using hu q
  have hκ' : ∫ ω, φ (Function.update u p (u p + s)) ω ∂(P₀.prod PJ) +
      ∫ ω, φ (Function.update u p (u p - s)) ω ∂(P₀.prod PJ) -
      2 * ∫ ω, φ u ω ∂(P₀.prod PJ) ≤ κ := by
    rw [hmean_eq _ hu_plus, hmean_eq _ hu_minus, hmean_eq u hu]
    exact hκ
  -- Apply `abs_perturbation_defect_le_of_second_difference` and transport back along `e`.
  have hdef := abs_perturbation_defect_le_of_second_difference (P₀ := P₀) (H := H)
    (c := jointMonomialVec (N := N) (L := L)) (b := b) (G := G) (φ := φ)
    hHm hHZ hb hb0 (fun x q => dotProduct_jointMonomialVec_self hN x q)
    (fun _ _ => rfl) (fun _ _ => rfl) hu hup hs hv_bound hκ' r₀ hΦ
  have hrew1 : ∫ ω, ∫ σ, Φ (fun i => σ (some i)) *
        (∑ i ∈ univ.erase r₀, jointMonomialVec (σ (some r₀)) p ⬝ᵥ jointMonomialVec (σ (some i)) p -
          Fintype.card R * (jointMonomialVec (σ (some r₀)) p ⬝ᵥ jointMonomialVec (σ none) p))
        ∂(Measure.pi fun _ : Option R => G u ω) ∂(P₀.prod PJ) =
      ∫ d, ∫ σ, Φ (fun i => σ (some i)) *
        (∑ i ∈ univ.erase r₀,
            (enrichedJointOverlap (σ (some r₀)) (σ (some i))).1 ^ p.1 *
              (enrichedJointOverlap (σ (some r₀)) (σ (some i))).2 ^ p.2 -
          Fintype.card R *
            ((enrichedJointOverlap (σ (some r₀)) (σ none)).1 ^ p.1 *
              (enrichedJointOverlap (σ (some r₀)) (σ none)).2 ^ p.2))
        ∂(Measure.pi fun _ : Option R => enrichedGibbs f w h b u d) ∂P := by
    rw [← he_mp.integral_comp']
    simp_rw [hG_comp u, dotProduct_jointMonomialVec]
    rfl
  have hrew2 : ∫ ω, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => G u ω) ∂(P₀.prod PJ) =
      ∫ d, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => enrichedGibbs f w h b u d) ∂P := by
    rw [← he_mp.integral_comp']
    simp_rw [hG_comp u]
  have hrew3 : ∫ ω, ∫ σ, jointMonomialVec (σ 0) p ⬝ᵥ jointMonomialVec (σ 1) p
        ∂(Measure.pi fun _ : Fin 2 => G u ω) ∂(P₀.prod PJ) =
      ∫ d, ∫ σ, (enrichedJointOverlap (σ 0) (σ 1)).1 ^ p.1 *
          (enrichedJointOverlap (σ 0) (σ 1)).2 ^ p.2
        ∂(Measure.pi fun _ : Fin 2 => enrichedGibbs f w h b u d) ∂P := by
    rw [← he_mp.integral_comp']
    simp_rw [hG_comp u, dotProduct_jointMonomialVec]
    rfl
  rw [hrew1, hrew2, hrew3] at hdef
  exact hdef

/-- **Synchronization of spin and tree overlaps implies tail-integral order** (OpenAI, Section 5.3,
Eq. (5.20)): let `μ` be an exchangeable probability law on joint arrays `(R, T)` in `ℝ × ℝ`
satisfying the joint Ghirlanda–Guerra identities, where `R` and `T` are almost surely positive
semidefinite with diagonal `1`. Suppose `T 0 1` has the law of the step function
`t(u) = (i + 1) / (r + 1)` on `[ζ_i, ζ_{i+1})` for a partition `0 = ζ_0 < … < ζ_{r+1} = 1`, and
`p` is the quantile path of `R 0 1`. Then for every `j ≤ r + 1`,
`∫ B, (B 0 1).1 * 1{(B 0 1).2 ≥ (j + 1) / (r + 1)} ∂μ = ∫ u in ζ j..1, p u`. -/
theorem integral_spin_mul_indicator_tree_ge_eq_tail_integral {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ζ 0 = 0) (hζlast : ζ (r + 1) = 1) (hζmono : StrictMonoOn ζ (Set.Iic (r + 1)))
    {μ : Measure (ℕ → ℕ → ℝ × ℝ)} [IsProbabilityMeasure μ]
    (hgg : GhirlandaGuerra μ)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite →
      μ.map (fun B l l' => B (e l) (e l')) = μ)
    (hpsd : ∀ᵐ B ∂μ, (Matrix.of fun l l' => (B l l').1).PosSemidef ∧
      (Matrix.of fun l l' => (B l l').2).PosSemidef)
    (hdiag : ∀ᵐ B ∂μ, (B 0 0).1 ≤ 1 ∧ (B 0 0).2 ≤ 1)
    {p : ℝ → ℝ} (hp : IsQuantilePath (μ.map fun B l l' => (B l l').1) p)
    (hT : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map
      (stepPath (r + 1) ζ fun i => if i = 0 then 0 else (i : ℝ) / (r + 1 : ℝ)) =
      μ.map fun B => (B 0 1).2) (j : ℕ) (hj : j ≤ r + 1) :
    ∫ B, (B 0 1).1 * (if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then 1 else 0) ∂μ =
      ∫ u in ζ j..1, p u := by
  let qT : ℕ → ℝ := fun i => if i = 0 then 0 else (i : ℝ) / (r + 1 : ℝ)
  have hstepT : IsStepPath (r + 1) ζ qT := {
    weight_zero := hζ0
    weight_last := hζlast
    strictMonoOn_weight := hζmono
    value_zero := by simp [qT]
    monotoneOn_value := fun a _ b _ hab => by
      simp only [qT]
      split_ifs with ha hb
      · exact le_rfl
      · positivity
      · omega
      · exact div_le_div_of_nonneg_right (Nat.cast_le.2 hab) (by positivity)
  }
  have hR_map : (volume.restrict (Set.Ioo (0 : ℝ) 1)).map p = μ.map fun B => (B 0 1).1 := by
    rw [hp.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hpm : AEMeasurable p (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hp.isMonotonePath.monotoneOn
  have htm : AEMeasurable (stepPath (r + 1) ζ qT) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (measurable_stepPath (r + 1) ζ qT).aemeasurable
  have hsync := hgg.map_prodMk_eq_of_monotoneOn hexch hpsd hdiag hpm htm
    (ae_restrict_mem measurableSet_Ioo) hp.isMonotonePath.monotoneOn
    (hstepT.monotone_stepPath.monotoneOn _) hR_map hT
  -- Push the integral along `hsync : (volume.restrict Ioo 0 1).map (p, stepPath) = μ.map (B 0 1)`.
  let g : ℝ × ℝ → ℝ := fun z =>
    z.1 * if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ z.2 then 1 else 0
  have hgm : Measurable g :=
    measurable_fst.mul (measurable_const.ite (measurableSet_le measurable_const measurable_snd)
      measurable_const)
  have hL : ∫ B, g (B 0 1) ∂μ =
      ∫ u in Set.Ioo (0 : ℝ) 1, g (p u, stepPath (r + 1) ζ qT u) := by
    have h1 : ∫ B, g (B 0 1) ∂μ = ∫ z, g z ∂(μ.map fun B => B 0 1) :=
      (integral_map (Measurable.aemeasurable (by fun_prop)) hgm.aestronglyMeasurable).symm
    have h2 : ∫ z, g z ∂((volume.restrict (Set.Ioo (0 : ℝ) 1)).map
        fun u => (p u, stepPath (r + 1) ζ qT u)) =
        ∫ u in Set.Ioo (0 : ℝ) 1, g (p u, stepPath (r + 1) ζ qT u) :=
      integral_map (hpm.prodMk htm) hgm.aestronglyMeasurable
    rw [h1, ← hsync, h2]
  rw [show (∫ B, (B 0 1).1 * (if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then 1 else 0) ∂μ) =
      ∫ B, g (B 0 1) ∂μ from rfl, hL]
  -- Evaluate the indicator `((j + 1) / (r + 1) ≤ stepPath (r + 1) ζ qT u)` on `(0, 1)`.
  have hζj_mem : ζ j ∈ Set.Icc (0 : ℝ) 1 := ⟨hstepT.weight_nonneg hj, hstepT.weight_le_one hj⟩
  have hind : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      g (p u, stepPath (r + 1) ζ qT u) = Set.indicator (Set.Ico (ζ j) 1) p u := by
    intro u hu
    obtain ⟨i, hi, hui⟩ := hstepT.exists_mem_Ico ⟨hu.1.le, hu.2⟩
    have hval : stepPath (r + 1) ζ qT u = ((i + 1 : ℕ) : ℝ) / (r + 1 : ℝ) := by
      rw [hstepT.stepPath_of_mem_Ico hi hui]
      simp [qT]
    have hge : ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ↔ j ≤ i := by
      rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (r + 1 : ℝ))]
      exact_mod_cast Nat.succ_le_succ_iff
    have hmem : u ∈ Set.Ico (ζ j) 1 ↔ j ≤ i := by
      constructor
      · intro hju
        by_contra hlt
        have hi1 : i + 1 ≤ j := Nat.lt_of_not_ge hlt
        have : ζ (i + 1) ≤ ζ j := hζmono.monotoneOn (by simpa using hi) (by simpa using hj) hi1
        linarith [hui.2, hju.1]
      · intro hji
        have : ζ j ≤ ζ i := hζmono.monotoneOn (by simpa using hj) (by simpa using hi.le) hji
        exact ⟨this.trans hui.1, hu.2⟩
    simp only [g, hval, hge, Set.indicator, hmem]
    split_ifs <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioo hind,
    setIntegral_indicator measurableSet_Ico]
  have hset_ae : (Set.Ioo (0 : ℝ) 1 ∩ Set.Ico (ζ j) 1 : Set ℝ) =ᵐ[volume] Set.Ioo (ζ j) 1 := by
    have hsub1 : Set.Ioo (ζ j) 1 ⊆ Set.Ioo (0 : ℝ) 1 ∩ Set.Ico (ζ j) 1 := fun u hu =>
      ⟨⟨hζj_mem.1.trans_lt hu.1, hu.2⟩, hu.1.le, hu.2⟩
    have hsub2 : (Set.Ioo (0 : ℝ) 1 ∩ Set.Ico (ζ j) 1) \ Set.Ioo (ζ j) 1 ⊆ {ζ j} := by
      rintro u ⟨⟨⟨_, hu1⟩, ⟨hju, _⟩⟩, hnot⟩
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
      have : u ≤ ζ j := hnot.resolve_right (not_le.2 hu1)
      exact le_antisymm this hju
    have hnull : volume ((Set.Ioo (0 : ℝ) 1 ∩ Set.Ico (ζ j) 1) \ Set.Ioo (ζ j) 1) = 0 :=
      measure_mono_null hsub2 (by simp)
    exact Filter.eventuallyEq_of_mem (compl_mem_ae_iff.2 hnull) fun u hu => by
      simp only [Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not] at hu
      exact propext ⟨hu, fun h => hsub1 h⟩
  rw [setIntegral_congr_set hset_ae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hζj_mem.2]

end EnrichedGhirlandaGuerra

end SpinGlasses
