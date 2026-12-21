/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.MonomialBound
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.MomentCriterion
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Synchronization
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.CovarianceDependence
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.PoissonCloudLogPartition
public import LeanMachineLearning.ForMathlib.Probability.Moments.GaussianLogSumExpVariance
public import LeanMachineLearning.ForMathlib.Topology.MetricSpace.PiCoordinatewiseLipschitz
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

The perturbation differs from (5.2) of the paper in three harmless ways. It is a series over all
exponent pairs `(p₁, p₂) ∈ ℕ²` with any summable weights `b ≥ 0`, not over `j ≤ N` with the
weights `√N e_N 2^{-j}`. It includes the constant monomial `(0, 0)`, a common Gaussian shift
that changes neither the Gibbs measure nor `𝔼 log Z`. And the tree overlap is
`T = (γ ∧ η + 1) / (r + 1)`, the paper's `T` plus `1 / k`. The Ghirlanda–Guerra identities are
linear in the covariance, so by the binomial expansion they hold for every `R^p T^d` of the
paper exactly when they hold for every `R^p (T + 1/k)^d`.

## Main declarations

* `SpinGlasses.treeGramVec` and `SpinGlasses.jointMonomialVec`: finite-dimensional unit Gram
  vectors for the shifted tree overlap `(γ ∧ η + 1) / (r + 1)` and for the mixed monomials
  `R(σ, σ') ^ p₁ * ((γ ∧ η + 1) / (r + 1)) ^ p₂`.
* `SpinGlasses.hierarchicalFieldVec`: the coefficient vector for the hierarchical Gaussian magnetic
  field `z(γ) · σ` with covariance `(σ · σ') h(γ ∧ η)` and constant diagonal `N h_r`.
* `SpinGlasses.enrichedBaseEnergy` and `SpinGlasses.enrichedLogPartition`: the base energy and
  log-partition function of the finite-leaf enriched model with `n` patterns, hierarchical field
  `h`, and countable joint-monomial perturbation `u`;
  `SpinGlasses.measurable_enrichedBaseEnergy_uncurry` and
  `SpinGlasses.measurable_enrichedLogPartition_uncurry`: joint measurability for weights that
  depend measurably on a parameter.
* `SpinGlasses.variance_enrichedBaseEnergy_add_le`,
  `SpinGlasses.variance_enrichedLogPartition_poisson_le` and
  `SpinGlasses.integral_abs_enrichedLogPartition_sub_le_poisson`: Lemma 5.2 (for fixed leaf weights
  `w`, combining Gaussian Poincaré, Efron–Stein, and Poisson variance), and its `L¹` form.
* `SpinGlasses.hasDerivAt_integral_poissonMeasure_enrichedLogPartition`: Lemma 5.3, Eq. (5.8)
  (derivative in the Poisson pattern mean `t > 0`).
* `SpinGlasses.hasDerivWithinAt_Ici_integral_hierarchicalField_sub`: Lemma 5.3, Eq. (5.7)
  (right directional derivative in the field path `h` with arbitrary independent random bias `B`).
* `SpinGlasses.exists_fieldCap_coercive`, `SpinGlasses.exists_isMinOn_enriched_box`: Lemma 5.4,
  Eq. (5.9)–(5.11) (coercivity on the field cap, existence of a minimizer on the compact parameter
  box). The penalty bound (5.12) and the second-difference bound (5.16) at a minimizer are one
  `linarith` step each from minimality, so they are not separate lemmas.
* `SpinGlasses.enrichedMeanLogPartition`, `SpinGlasses.abs_enrichedMeanLogPartition_sub_t_le`,
  `SpinGlasses.enrichedMeanLogPartition_mem_Icc_of_perturbation`,
  `SpinGlasses.abs_enrichedMeanLogPartition_sub_hu_le`,
  `SpinGlasses.enrichedMeanLogPartition_zero_eq_poisson_perceptronFreeEnergy`: continuity in
  `(t, h, u)`, the `O(K² ∑ b²)` perturbation bound, and the `h = 0, u = 0` reduction to the
  Poissonized perceptron free energy.
* `SpinGlasses.abs_enriched_ghirlandaGuerra_defect_le_of_random_weights`,
  `SpinGlasses.abs_enriched_ghirlandaGuerra_defect_le`,
  `SpinGlasses.integral_spin_mul_indicator_tree_ge_eq_tail_integral`: finite-size joint
  Ghirlanda–Guerra defect bound (Lemma 5.5), for leaf weights depending on an independent random
  parameter and for fixed weights, and the synchronized tail-integral identity (5.20).

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1, Lemmas 5.2 and 5.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

section TreeOverlap

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- Vertex index type for representing the shifted tree overlap `(prefixOverlap α β + 1) / (r + 1)`
and the hierarchical magnetic field on a finite set of leaves `L`: root `none` plus one coordinate
per `(level p, prefix in L)`. -/
abbrev TreeGramIndex (L : Finset (Fin r → V)) : Type _ :=
  Option (Σ p : Fin r, L.image (Fin.take (p.val + 1) p.isLt))

/-- General weighted Gram vector on `TreeGramIndex L` with root weight `w₀` and level-`p` weight
`w p`. Its dot product on `(α, β)` is `w₀² + ∑_{p < prefixOverlap α β} (w p)²`. -/
noncomputable def weightedTreeVec {L : Finset (Fin r → V)} (w₀ : ℝ) (w : Fin r → ℝ)
    (α : L) : TreeGramIndex L → ℝ
  | none => w₀
  | some ⟨p, x⟩ => if Fin.take (p.val + 1) p.isLt α.val = x.val then w p else 0

theorem dotProduct_weightedTreeVec {L : Finset (Fin r → V)} (w₀ : ℝ) (w : Fin r → ℝ)
    (α β : L) :
    weightedTreeVec w₀ w α ⬝ᵥ weightedTreeVec w₀ w β =
      w₀ * w₀ + ∑ p : Fin r,
          if p.val < (Fin.prefixOverlap α.val β.val).val then w p * w p else 0 := by
  rw [dotProduct, Fintype.sum_option, Fintype.sum_sigma]
  simp only [weightedTreeVec]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  let xα : L.image (Fin.take (p.val + 1) p.isLt) :=
    ⟨Fin.take (p.val + 1) p.isLt α.val, Finset.mem_image_of_mem _ α.property⟩
  rw [Finset.sum_eq_single xα]
  · simp only [xα, ↓reduceIte]
    by_cases h : Fin.take (p.val + 1) p.isLt β.val = Fin.take (p.val + 1) p.isLt α.val
    · have hlt : p.val < (Fin.prefixOverlap α.val β.val).val :=
        (Fin.take_eq_take_iff_le_prefixOverlap p.isLt α.val β.val).1 h.symm
      simp [h, hlt]
    · have hnot : ¬ p.val < (Fin.prefixOverlap α.val β.val).val := fun hlt =>
        h ((Fin.take_eq_take_iff_le_prefixOverlap p.isLt α.val β.val).2 hlt).symm
      simp [h, hnot]
  · intro x _ hx
    have hne : Fin.take (p.val + 1) p.isLt α.val ≠ x.val := fun h => hx (Subtype.ext h.symm)
    simp [hne]
  · intro hx; exact absurd (mem_univ xα) hx

/-- Unit Gram vector for the shifted tree overlap `(prefixOverlap α β + 1) / (r + 1)` on a finite
set of leaves `L`. -/
noncomputable def treeGramVec {L : Finset (Fin r → V)} (α : L) : TreeGramIndex L → ℝ :=
  weightedTreeVec (√(r + 1 : ℝ))⁻¹ (fun _ => (√(r + 1 : ℝ))⁻¹) α

theorem dotProduct_treeGramVec {L : Finset (Fin r → V)} (α β : L) :
    treeGramVec α ⬝ᵥ treeGramVec β = ((Fin.prefixOverlap α.val β.val : ℕ) + 1 : ℝ) /
        (r + 1 : ℝ) := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hsq : (√(r + 1 : ℝ))⁻¹ * (√(r + 1 : ℝ))⁻¹ = (r + 1 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hr.le]
  rw [treeGramVec, treeGramVec, dotProduct_weightedTreeVec]
  simp_rw [hsq, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun p : Fin r => p.val <
      (Fin.prefixOverlap α.val β.val).val).card =
      (Fin.prefixOverlap α.val β.val).val := by
    by_cases hlt : (Fin.prefixOverlap α.val β.val).val < r
    · convert Fin.card_Iio ⟨(Fin.prefixOverlap α.val β.val).val, hlt⟩ using 2
      ext p; simp [Fin.lt_def]
    · have heq : (Fin.prefixOverlap α.val β.val).val = r := by
        have := (Fin.prefixOverlap α.val β.val).isLt; omega
      rw [heq, Finset.filter_true_of_mem fun p _ => p.isLt, Finset.card_univ, Fintype.card_fin]
  rw [hcard, div_eq_mul_inv]
  ring

/-- The shifted tree overlap `(α ∧ β + 1) / (r + 1)` is at most `1` in absolute value, since the
common prefix of two leaves has length at most `r`. -/
theorem abs_prefixOverlap_add_one_div_le_one (α β : Fin r → V) :
    |((Fin.prefixOverlap α β : ℕ) + 1 : ℝ) / (r + 1)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.1 (Fin.prefixOverlap α β).isLt)

/-- **Vertex-indexed Gram vectors for mixed monomials `R(σ, σ') ^ p₁ * T(γ, γ') ^ p₂`.**
For `T(γ, γ') = (γ ∧ γ' + 1) / (r + 1)`, the increments of `T ^ p₂` along the tree are
`w₀² = ((0 + 1)/(r + 1)) ^ p₂` at the root `none`, and
`w_q² = ((q + 2)/(r + 1)) ^ p₂ - ((q + 1)/(r + 1)) ^ p₂` at level `q : Fin r`.
Indexing the Gaussian disorder by a single tree vertex `TreeGramIndex L` (as in OpenAI 2026,
Section 5.1) keeps the vertex increments independent across levels, so Bolthausen–Sznitman
invariance applies to the full-tree perturbation. -/
noncomputable def jointMonomialVec {N : ℕ} {L : Finset (Fin r → V)}
    (x : (Fin N → ℤˣ) × L) (p : ℕ × ℕ) :
    (Fin p.1 → Fin N) × TreeGramIndex L → ℝ :=
  fun idx =>
    (∏ i : Fin p.1, (√(N : ℝ))⁻¹ * ((x.1 (idx.1 i) : ℤ) : ℝ)) *
    weightedTreeVec (√(((1 : ℝ) / (r + 1 : ℝ)) ^ p.2))
      (fun q : Fin r =>
        √((((q.val + 2 : ℕ) : ℝ) / (r + 1 : ℝ)) ^ p.2 -
          (((q.val + 1 : ℕ) : ℝ) / (r + 1 : ℝ)) ^ p.2)) x.2 idx.2

/-- The mixed overlap monomial `R(σ, σ') ^ p.1 * T(γ, γ') ^ p.2` of `x = (σ, γ)` and
`y = (σ', γ')`, with the spin overlap `R(σ, σ') = N⁻¹ σ · σ'` and the tree overlap
`T(γ, γ') = (γ ∧ γ' + 1) / (r + 1)`. -/
scoped notation "overlapMonomial[" N ", " r ", " p ", " x ", " y "]" =>
  ((N : ℝ)⁻¹ * (fun i => ((Prod.fst x i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((Prod.fst y i : ℤ) : ℝ))) ^
      Prod.fst p *
    (((Fin.prefixOverlap (Subtype.val (Prod.snd x)) (Subtype.val (Prod.snd y)) : ℕ) + 1 : ℝ) /
      (r + 1 : ℝ)) ^ Prod.snd p

theorem dotProduct_jointMonomialVec {N : ℕ} {L : Finset (Fin r → V)}
    (x y : (Fin N → ℤˣ) × L) (p : ℕ × ℕ) :
    jointMonomialVec x p ⬝ᵥ jointMonomialVec y p = overlapMonomial[N, r, p, x, y] := by
  let g : Fin (r + 1) → ℝ := fun j => (((j.val : ℝ) + 1) / (r + 1 : ℝ)) ^ p.2
  have hg0 : 0 ≤ g 0 := by dsimp [g]; positivity
  have hgm : Monotone g := fun i j hij => by
    dsimp [g]
    gcongr
    exact Fin.le_def.1 hij
  set w : L → TreeGramIndex L → ℝ :=
    weightedTreeVec (√(g 0)) (fun q : Fin r => √(g q.succ - g q.castSucc))
  rw [dotProduct, Fintype.sum_prod_type]
  have hfac : ∀ (a : Fin p.1 → Fin N) (k : TreeGramIndex L),
      jointMonomialVec x p (a, k) * jointMonomialVec y p (a, k) =
        (∏ i : Fin p.1, ((√(N : ℝ))⁻¹ * ((x.1 (a i) : ℤ) : ℝ)) *
            ((√(N : ℝ))⁻¹ * ((y.1 (a i) : ℤ) : ℝ))) *
        (w x.2 k * w y.2 k) := fun a k => by
    simp only [jointMonomialVec, Finset.prod_mul_distrib, w, g, Fin.val_zero, Fin.val_succ,
      Fin.val_castSucc, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    have hq : ∀ q : Fin r, (q.val : ℝ) + 2 = (q.val : ℝ) + 1 + 1 := fun _ => by ring
    simp_rw [hq]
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
  · change w x.2 ⬝ᵥ w y.2 = g (Fin.prefixOverlap x.2.val y.2.val)
    rw [dotProduct_weightedTreeVec, Real.mul_self_sqrt hg0]
    have hsq : ∀ q : Fin r,
        (if q.val < (Fin.prefixOverlap x.2.val y.2.val).val then
          √(g q.succ - g q.castSucc) * √(g q.succ - g q.castSucc) else 0) =
        if q.val < (Fin.prefixOverlap x.2.val y.2.val).val then g q.succ - g q.castSucc else 0 :=
      fun q => by
        split_ifs
        · exact Real.mul_self_sqrt (sub_nonneg.2 (hgm (Fin.castSucc_lt_succ).le))
        · rfl
    simp_rw [hsq, Fin.sum_ite_lt_succ_sub_castSucc]
    ring

theorem dotProduct_jointMonomialVec_self {N : ℕ} (hN : N ≠ 0) {L : Finset (Fin r → V)}
    (x : (Fin N → ℤˣ) × L) (p : ℕ × ℕ) :
    jointMonomialVec x p ⬝ᵥ jointMonomialVec x p = 1 := by
  rw [dotProduct_jointMonomialVec, Fin.prefixOverlap_self, Fin.val_last,
    div_self (by positivity : (r + 1 : ℝ) ≠ 0), one_pow, mul_one]
  rw [inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hN) x.1, one_pow]

/-- The joint monomials of two configurations have scalar product at most `1` in absolute value:
it is a product of powers of the normalized spin overlap and of `(γ ∧ γ' + 1) / (r + 1)`. -/
theorem abs_dotProduct_jointMonomialVec_le_one {N : ℕ} {L : Finset (Fin r → V)}
    (x y : (Fin N → ℤˣ) × L) (p : ℕ × ℕ) :
    |jointMonomialVec x p ⬝ᵥ jointMonomialVec y p| ≤ 1 := by
  rw [dotProduct_jointMonomialVec]
  exact abs_pow_mul_pow_le_one (abs_inv_mul_units_dotProduct_le_one (by simp) x.1 y.1)
    (abs_prefixOverlap_add_one_div_le_one x.2.val y.2.val) _ _

/-- Coefficient vector for the hierarchical magnetic field `z(γ) · σ` on `(Fin N → ℤˣ) × L` with
field values `0 ≤ h 0 ≤ h 1 ≤ … ≤ h r`. Its Gram matrix is `(σ · σ') * h (γ ∧ γ')`. -/
noncomputable def hierarchicalFieldVec {N : ℕ} {L : Finset (Fin r → V)} (h : Fin (r + 1) → ℝ)
    (x : (Fin N → ℤˣ) × L) : TreeGramIndex L × Fin N → ℝ :=
  fun ⟨k, i⟩ =>
    weightedTreeVec (√(h 0)) (fun p => √(h p.succ - h p.castSucc)) x.2 k * ((x.1 i : ℤ) : ℝ)

theorem dotProduct_hierarchicalFieldVec {N : ℕ} {L : Finset (Fin r → V)}
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    (x y : (Fin N → ℤˣ) × L) :
    hierarchicalFieldVec h x ⬝ᵥ hierarchicalFieldVec h y =
      ((fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
        h (Fin.prefixOverlap x.2.val y.2.val) := by
  set w : L → TreeGramIndex L → ℝ :=
    weightedTreeVec (√(h 0)) (fun p : Fin r => √(h p.succ - h p.castSucc))
  rw [dotProduct, Fintype.sum_prod_type]
  have hfac : ∀ k : TreeGramIndex L,
      ∑ i : Fin N, hierarchicalFieldVec h x (k, i) * hierarchicalFieldVec h y (k, i) =
        (w x.2 k * w y.2 k) *
          ((fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) := fun k => by
    simp only [hierarchicalFieldVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [w]
    ring
  simp_rw [hfac, ← Finset.sum_mul]
  rw [mul_comm]
  congr 1
  change w x.2 ⬝ᵥ w y.2 = h (Fin.prefixOverlap x.2.val y.2.val)
  rw [dotProduct_weightedTreeVec, Real.mul_self_sqrt h0]
  have hsq : ∀ p : Fin r,
      (if p.val < (Fin.prefixOverlap x.2.val y.2.val).val then
        √(h p.succ - h p.castSucc) * √(h p.succ - h p.castSucc) else 0) =
      if p.val < (Fin.prefixOverlap x.2.val y.2.val).val then h p.succ - h p.castSucc else 0 :=
    fun p => by
      split_ifs
      · exact Real.mul_self_sqrt (sub_nonneg.2 (hm (Fin.castSucc_lt_succ).le))
      · rfl
  simp_rw [hsq, Fin.sum_ite_lt_succ_sub_castSucc]
  ring

theorem dotProduct_hierarchicalFieldVec_self {N : ℕ} {L : Finset (Fin r → V)}
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    (x : (Fin N → ℤˣ) × L) :
    hierarchicalFieldVec h x ⬝ᵥ hierarchicalFieldVec h x = N * h (Fin.last r) := by
  rw [dotProduct_hierarchicalFieldVec h0 hm, Fin.prefixOverlap_self]
  rw [dotProduct_units_cast_self, Fintype.card_fin]

end TreeOverlap

section EnrichedModel

variable {r N : ℕ} {V : Type*} [DecidableEq V]

/-- The Gaussian disorder space for the hierarchical magnetic field on `L`. -/
abbrev FieldDisorder (N : ℕ) (L : Finset (Fin r → V)) : Type _ :=
  TreeGramIndex L × Fin N → ℝ

/-- The Gaussian disorder space for the countable joint-monomial perturbation. -/
abbrev JointPerturbDisorder (N : ℕ) (L : Finset (Fin r → V)) : Type _ :=
  ∀ p : ℕ × ℕ, (Fin p.1 → Fin N) × TreeGramIndex L → ℝ

/-- Standard Gaussian law of the hierarchical magnetic field disorder on `L`. -/
scoped notation "fieldLaw[" N ", " L "]" =>
  (Measure.pi fun _ : TreeGramIndex L × Fin N => gaussianReal 0 1)

/-- Standard Gaussian law of the countable joint-monomial perturbation on `L`. -/
scoped notation "perturbLaw[" N ", " L "]" =>
  gaussianField[fun p : ℕ × ℕ => (Fin p.1 → Fin N) × TreeGramIndex L]

/-- Standard Gaussian law of a sequence of patterns `g j ∈ ℝ^N`, `j : ℕ`; the first `n` of them
enter the energy, `n` being Poisson distributed. -/
scoped notation "patternSeqLaw[" N "]" =>
  (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1)

/-- The law of the Gaussian disorder (field and perturbation) of the finite-leaf model on `L`. -/
scoped notation "disorderLaw[" N ", " L "]" => (Measure.prod fieldLaw[N, L] perturbLaw[N, L])

/-- The law of the Gaussian disorder and of the pattern sequence of the finite-leaf model. -/
scoped notation "enrichedLaw[" N ", " L "]" => (Measure.prod disorderLaw[N, L] patternSeqLaw[N])

/-- The compact parameter box `[0, α] × {0 ≤ h_0 ≤ … ≤ h_r ≤ H} × [1, 2]^m` of OpenAI, Eq. (5.9). -/
scoped notation "comparisonBox[" r ", " m ", " α ", " H "]" =>
  (SProd.sprod (Set.Icc 0 α) (SProd.sprod
    (Set.ofPred fun h : Fin (r + 1) → ℝ => 0 ≤ h 0 ∧ Monotone h ∧ h (Fin.last r) ≤ H)
    (Set.pi Set.univ fun _ : Fin m => Set.Icc (1 : ℝ) 2)))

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
      ∑ j ∈ Finset.range n, f patternField[N, x.1, ω.2 j]))

/-- **The Gibbs measure of the finite-leaf enriched model** with `n` patterns at the disorder
`ω = (base disorder, patterns)`: the counting measure on `(σ, γ)` tilted by the energy inside
`enrichedLogPartition f w h b u n ω`. -/
scoped notation "enrichedGibbs[" N ", " f ", " w ", " h ", " b ", " u ", " n ", " ω "]" =>
  Measure.count.tilted fun x : (Fin N → ℤˣ) × _ =>
    enrichedBaseEnergy w h b u (Prod.fst ω) x +
      ∑ j ∈ Finset.range n, f patternField[N, Prod.fst x, Prod.snd ω j]

/-- **The overlap kernel of the enriched model.** For configurations `x = (σ, γ)` and
`y = (σ', γ')` it pairs the spin overlap `N⁻¹ σ · σ'` with the leaf overlap
`(|γ ∧ γ'| + 1) / (r + 1)`, where `|γ ∧ γ'|` is the length of the common prefix. -/
scoped notation "enrichedOverlap[" N ", " r "]" =>
  fun x y : (Fin N → ℤˣ) × _ => ((N : ℝ)⁻¹ * ((fun i => ((Prod.fst x i : ℤ) : ℝ)) ⬝ᵥ
    fun i => ((Prod.fst y i : ℤ) : ℝ)),
    ((Fin.prefixOverlap (Subtype.val (Prod.snd x)) (Subtype.val (Prod.snd y)) : ℕ) +
      1 : ℝ) / (r + 1))

/-- **The overlap array of a sample of the enriched model**: the entry `(l, l')` is
`enrichedOverlap[N, r] (σ l) (σ l')`, written out so that it is a plain lambda term. -/
scoped notation "enrichedOverlapArray[" N ", " r "]" =>
  fun (σ : _ → (Fin N → ℤˣ) × _) l l' =>
    ((N : ℝ)⁻¹ * ((fun i => ((Prod.fst (σ l) i : ℤ) : ℝ)) ⬝ᵥ
      fun i => ((Prod.fst (σ l') i : ℤ) : ℝ)),
      ((Fin.prefixOverlap (Subtype.val (Prod.snd (σ l))) (Subtype.val (Prod.snd (σ l'))) : ℕ) +
        1 : ℝ) / (r + 1))

/-- The overlap array of a sample of the enriched model is a measurable function of the sample,
for any index set of the replicas. -/
theorem measurable_enrichedOverlapArray {L : Finset (Fin r → V)} {ι : Type*}
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] :
    Measurable (enrichedOverlapArray[N, r] : (ι → (Fin N → ℤˣ) × L) → ι → ι → ℝ × ℝ) :=
  measurable_array_of_uncurry (K := enrichedOverlap[N, r]) (measurable_of_finite _)

/-- Both entries of the overlap kernel of the enriched model lie in `[-1, 1]`. -/
theorem abs_enrichedOverlap_le_one {L : Finset (Fin r → V)} (x y : (Fin N → ℤˣ) × L) :
    |(enrichedOverlap[N, r] x y).1| ≤ 1 ∧ |(enrichedOverlap[N, r] x y).2| ≤ 1 :=
  ⟨abs_inv_mul_units_dotProduct_le_one (by simp) _ _, abs_prefixOverlap_add_one_div_le_one _ _⟩

/-- Under the image of any law of samples, every entry of the overlap array lies almost surely in
each measurable set that contains all values of the overlap kernel. -/
theorem ae_map_enrichedOverlapArray_mem_of_forall {L : Finset (Fin r → V)}
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    (Q : Measure (ℕ → (Fin N → ℤˣ) × L)) {P : Set (ℝ × ℝ)} (hP : MeasurableSet P)
    (h : ∀ x y : (Fin N → ℤˣ) × L, enrichedOverlap[N, r] x y ∈ P) (l l' : ℕ) :
    ∀ᵐ B ∂Q.map enrichedOverlapArray[N, r], B l l' ∈ P :=
  (ae_map_iff measurable_enrichedOverlapArray.aemeasurable
    (hP.preimage (by fun_prop : Measurable fun B : ℕ → ℕ → ℝ × ℝ => B l l'))).2
    (ae_of_all _ fun σ => h (σ l) (σ l'))

/-- The base energy is jointly measurable in the disorder and in weights `w ω_c` that depend
measurably on a parameter `ω_c`. -/
theorem measurable_enrichedBaseEnergy_uncurry {L : Finset (Fin r → V)} {Ω : Type*}
    [MeasurableSpace Ω] {w : Ω → L → ℝ} (hw : ∀ α, Measurable fun ω => w ω α)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (x : (Fin N → ℤˣ) × L) :
    Measurable fun p : Ω × (FieldDisorder N L × JointPerturbDisorder N L) =>
      enrichedBaseEnergy (w p.1) h b u p.2 x := by
  simp only [enrichedBaseEnergy]
  refine (((measurable_const.add (Real.measurable_log.comp ((hw x.2).comp measurable_fst))).sub
    measurable_const).add ?_).add ?_
  · simp only [dotProduct]
    exact (Finset.measurable_sum _ fun (k : TreeGramIndex L × Fin N) _ =>
      measurable_const.mul (measurable_pi_apply k)).comp (measurable_fst.comp measurable_snd)
  · exact (measurable_tsum_dotProduct _).comp (measurable_snd.comp measurable_snd)

theorem measurable_enrichedBaseEnergy {L : Finset (Fin r → V)} (w : L → ℝ)
    (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (x : (Fin N → ℤˣ) × L) :
    Measurable fun ω : FieldDisorder N L × JointPerturbDisorder N L =>
      enrichedBaseEnergy w h b u ω x := by
  -- elaborated before it is unified with the goal, which is much cheaper
  have hm := (measurable_enrichedBaseEnergy_uncurry (w := fun _ : Unit => w)
      (fun _ => measurable_const) h b u x).comp (measurable_const (a := ()).prodMk measurable_id)
  exact hm

/-- The energy of the enriched model at a configuration `x` is jointly measurable in the pattern
count, the disorder and weights `w ω_c` that depend measurably on a parameter `ω_c`. -/
theorem measurable_enrichedEnergy_uncurry {L : Finset (Fin r → V)} {f : ℝ → ℝ}
    (hf : Measurable f) {Ω : Type*} [MeasurableSpace Ω] {w : Ω → L → ℝ}
    (hw : ∀ α, Measurable fun ω => w ω α) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    (x : (Fin N → ℤˣ) × L) :
    Measurable fun q : Ω × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → Fin N → ℝ))) => enrichedBaseEnergy (w q.1) h b u q.2.2.1 x +
        ∑ j ∈ Finset.range q.2.1, f patternField[N, x.1, q.2.2.2 j] := by
  have hjoint : ∀ n : ℕ, Measurable fun p : Ω × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → Fin N → ℝ)) => enrichedBaseEnergy (w p.1) h b u p.2.1 x +
        ∑ j ∈ Finset.range n, f patternField[N, x.1, p.2.2 j] := fun n =>
    ((measurable_enrichedBaseEnergy_uncurry hw h b u x).comp
      (measurable_fst.prodMk measurable_snd.fst)).add (by fun_prop)
  have h2 := measurable_from_prod_countable_right (f := fun q : ℕ × (Ω ×
      ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ))) =>
      enrichedBaseEnergy (w q.2.1) h b u q.2.2.1 x +
        ∑ j ∈ Finset.range q.1, f patternField[N, x.1, q.2.2.2 j]) hjoint
  have hg : Measurable fun q : Ω × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → Fin N → ℝ))) => (q.2.1, (q.1, q.2.2)) := by fun_prop
  have h3 := h2.comp hg
  simp only [Function.comp_def] at h3
  exact h3

/-- The enriched log-partition function is jointly measurable in the pattern count, the disorder and
weights `w ω_c` that depend measurably on a parameter `ω_c`. -/
theorem measurable_enrichedLogPartition_uncurry {L : Finset (Fin r → V)} {f : ℝ → ℝ}
    (hf : Measurable f) {Ω : Type*} [MeasurableSpace Ω] {w : Ω → L → ℝ}
    (hw : ∀ α, Measurable fun ω => w ω α) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) :
    Measurable fun q : Ω × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → Fin N → ℝ))) => enrichedLogPartition f (w q.1) h b u q.2.1 q.2.2 :=
  Real.measurable_log.comp (Finset.measurable_sum _ fun x _ => Real.measurable_exp.comp
    (measurable_enrichedEnergy_uncurry hf hw h b u x))

/-- The Gibbs measure of the enriched model depends measurably on the pattern count, the disorder
and weights `w ω_c` that depend measurably on a parameter `ω_c`. -/
theorem measurable_enrichedGibbs_uncurry {L : Finset (Fin r → V)} {f : ℝ → ℝ}
    (hf : Measurable f) {Ω : Type*} [MeasurableSpace Ω] {w : Ω → L → ℝ}
    (hw : ∀ α, Measurable fun ω => w ω α) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ)
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] :
    Measurable fun q : Ω × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → Fin N → ℝ))) => enrichedGibbs[N, f, w q.1, h, b, u, q.2.1, q.2.2] :=
  measurable_count_tilted _ fun x => measurable_enrichedEnergy_uncurry hf hw h b u x

/-- The random part of `enrichedBaseEnergy`: the hierarchical field plus the joint-monomial
perturbation, as a function of the disorder `ω` and of the configuration `x = (σ, α)`. -/
scoped notation "enrichedField[" h ", " b ", " u "]" =>
  (fun (ω : FieldDisorder _ _ × JointPerturbDisorder _ _) (x : (Fin _ → ℤˣ) × _) =>
    hierarchicalFieldVec h x ⬝ᵥ Prod.fst ω +
      ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ Prod.snd ω p)

/-- The random part of `enrichedBaseEnergy` (hierarchical field plus joint-monomial perturbation)
is a centered Gaussian field on `(Fin N → ℤˣ) × L` with covariance
`(σ · σ') h(α ∧ α') + ∑ p, (b p u p)² (J x p · J y p)` and variance at most `N h_r + K² ∑ b²`. -/
theorem hasGaussianLaw_enrichedField_add_perturb (hN : N ≠ 0) {L : Finset (Fin r → V)}
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) :
    HasGaussianLaw enrichedField[h, b, u] disorderLaw[N, L] ∧
    (∀ x, ∫ ω, enrichedField[h, b, u] ω x ∂disorderLaw[N, L] = 0) ∧
    (∀ x y : (Fin N → ℤˣ) × L,
      ∫ ω, enrichedField[h, b, u] ω x * enrichedField[h, b, u] ω y ∂disorderLaw[N, L] =
        ((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
          h (Fin.prefixOverlap x.2.val y.2.val) +
        ∑' p : ℕ × ℕ, (b p * u p) ^ 2 * (jointMonomialVec x p ⬝ᵥ jointMonomialVec y p)) ∧
    (∀ x, ∫ ω, enrichedField[h, b, u] ω x ^ 2 ∂disorderLaw[N, L] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2) := by
  have h1 : HasGaussianLaw (fun (ω : FieldDisorder N L) (x : (Fin N → ℤˣ) × L) =>
      hierarchicalFieldVec h x ⬝ᵥ ω) (fieldLaw[N, L]) :=
    hasGaussianLaw_dotProduct_family (hierarchicalFieldVec h)
  have h1_0 : ∀ x : (Fin N → ℤˣ) × L,
      ∫ ω, hierarchicalFieldVec h x ⬝ᵥ ω ∂fieldLaw[N, L] = 0 := fun x =>
    integral_dotProduct_pi_gaussianReal _
  have hc1 : ∀ (x : (Fin N → ℤˣ) × L) (p : ℕ × ℕ),
      jointMonomialVec x p ⬝ᵥ jointMonomialVec x p = 1 :=
    fun x p => dotProduct_jointMonomialVec_self hN x p
  have hs := summable_sqrt_smul_dotProduct hb hb0 hc1 hu
  have h2 := hasGaussianLaw_tsum_dotProduct hs
  have h2_0 : ∀ x : (Fin N → ℤˣ) × L,
      ∫ ω, ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ ω p ∂perturbLaw[N, L] = 0 :=
    fun x => integral_tsum_dotProduct_eq_zero (hs x)
  obtain ⟨hG, hG0, hGcov⟩ := h1.add_prod_of_centered h2 h1_0 h2_0 id id
  refine ⟨hG, hG0, fun x y => ?_, fun x => ?_⟩
  · have hcov := hGcov x y
    simp only [id] at hcov
    rw [hcov, integral_dotProduct_mul_dotProduct_pi_gaussianReal,
      dotProduct_hierarchicalFieldVec h0 hm,
      integral_tsum_dotProduct_mul_tsum_dotProduct (hs x) (hs y)]
    congr 1
    refine tsum_congr fun p => ?_
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  · refine (integral_congr_ae (ae_of_all _ fun ω => sq _)).trans_le ?_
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
    MemLp (fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy w h b u ω x + c x))) 2 disorderLaw[N, L] ∧
    Var[fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy w h b u ω x + c x)); disorderLaw[N, L]] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 := by
  set P := disorderLaw[N, L]
  obtain ⟨hG, -, -, hV⟩ := hasGaussianLaw_enrichedField_add_perturb (L := L) hN h0 hm hb hb0 hu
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

private theorem memLp_two_baseLogPartition (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    (w : L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) :
    MemLp (fun ω : FieldDisorder N L × JointPerturbDisorder N L =>
      Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (enrichedBaseEnergy w h b u ω x))) 2
      disorderLaw[N, L] := by
  simpa only [Pi.zero_apply, add_zero] using
    (variance_enrichedBaseEnergy_add_le hN w h0 hm hb hb0 hu 0).1

private theorem aemeasurable_patternTerm {L : Finset (Fin r → V)} {f : ℝ → ℝ} (hf : Measurable f)
    (j : ℕ) (x : (Fin N → ℤˣ) × L) :
    AEMeasurable (fun ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ) =>
      f patternField[N, x.1, ω.2 j])
      enrichedLaw[N, L] := by
  fun_prop

/-- **One more pattern changes the mean enriched log-partition function by at most `C`**, for any
fixed leaf weights `w` and `|f| ≤ C`. -/
theorem norm_integral_enrichedLogPartition_succ_sub_le (hN : N ≠ 0)
    {L : Finset (Fin r → V)} [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) (w : L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (n : ℕ) :
    ‖∫ ω, enrichedLogPartition f w h b u (n + 1) ω
        ∂enrichedLaw[N, L] -
      ∫ ω, enrichedLogPartition f w h b u n ω
        ∂enrichedLaw[N, L]‖ ≤ C :=
  (Real.norm_eq_abs _).trans_le
    (abs_integral_log_sum_exp_add_sum_range_succ_sub_le _
      (fun x => ((measurable_enrichedBaseEnergy w h b u x).comp measurable_fst).aemeasurable)
      (aemeasurable_patternTerm hf)
      (((memLp_two_baseLogPartition hN w h0 hm hb hb0 hu).integrable one_le_two).comp_fst _)
      (fun _ _ _ => hC _) n)

/-- **Square integrability of the enriched log-partition function** with `n` patterns, for any
fixed leaf weights `w` and bounded measurable `f`. -/
theorem memLp_two_enrichedLogPartition (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) (w : L → ℝ)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) (n : ℕ) :
    MemLp (enrichedLogPartition f w h b u n) 2
      enrichedLaw[N, L] :=
  memLp_two_log_sum_exp_add_sum_range _
    (fun x => ((measurable_enrichedBaseEnergy w h b u x).comp measurable_fst).aemeasurable)
    (aemeasurable_patternTerm hf) (fun _ _ _ => hC _)
    ((memLp_two_baseLogPartition hN w h0 hm hb hb0 hu).comp_fst _) n

/-- **Integrability of the enriched log-partition function** with `n` patterns, for any fixed leaf
weights `w` and bounded measurable `f`. -/
theorem integrable_enrichedLogPartition (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ y, |f y| ≤ C) (w : L → ℝ)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) (n : ℕ) :
    Integrable (enrichedLogPartition f w h b u n)
      enrichedLaw[N, L] :=
  (memLp_two_enrichedLogPartition hN hf hC w h0 hm hb hb0 hu n).integrable one_le_two

/-- **Integrability of the mean enriched log-partition function in the Poisson pattern count**:
one more pattern changes the mean by at most `C`, so it grows at most linearly. -/
theorem integrable_integral_enrichedLogPartition_poissonMeasure (hN : N ≠ 0)
    {L : Finset (Fin r → V)} [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) (w : L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (s : ℝ≥0) :
    Integrable (fun n : ℕ => ∫ ω, enrichedLogPartition f w h b u n ω ∂enrichedLaw[N, L])
      (poissonMeasure s) :=
  integrable_poissonMeasure_of_norm_succ_sub_le
    (g := fun n : ℕ => ∫ ω, enrichedLogPartition f w h b u n ω ∂enrichedLaw[N, L])
    (norm_integral_enrichedLogPartition_succ_sub_le hN hf hC w h0 hm hb hb0 hu) s

/-- **Square integrability of the enriched log-partition function with Poisson patterns**: with a
`Po(r_Po)` number of patterns, independent of the disorder, `L_N` is in `L²`. -/
theorem memLp_two_enrichedLogPartition_poisson (hN : N ≠ 0) {L : Finset (Fin r → V)}
    [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C) (w : L → ℝ)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) (rPo : ℝ≥0) :
    MemLp (fun d : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) =>
      enrichedLogPartition f w h b u d.1 d.2) 2
      ((poissonMeasure rPo).prod enrichedLaw[N, L]) :=
  memLp_two_log_sum_exp_add_sum_range_prod enrichedLaw[N, L]
    (B := fun ω x => enrichedBaseEnergy w h b u ω.1 x)
    (ε := fun j ω x => f patternField[N, x.1, ω.2 j])
    (fun x => (measurable_enrichedBaseEnergy w h b u x).comp measurable_fst)
    (fun j _ => by fun_prop) (fun _ _ _ => hC _)
    ((memLp_two_baseLogPartition hN w h0 hm hb hb0 hu).comp_fst _) rPo

/-- **Variance of the finite-leaf enriched log-partition function with Poisson patterns**
(OpenAI, Lemma 5.2, for fixed leaf weights `w`):
`Var[L_N] ≤ N h_r + K² ∑ b² + 2 C² r_Po`, where `|f| ≤ C` and `r_Po` is the Poisson pattern mean.
Dividing by `N²` gives `Var[P_N] ≤ C_H / N` whenever `h_r ≤ H`, `K² ∑ b² = O(N)`, and
`r_Po = N t ≤ N α`. -/
theorem variance_enrichedLogPartition_poisson_le (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    (w : L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (rPo : ℝ≥0) :
    Var[fun p : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) =>
        enrichedLogPartition f w h b u p.1 p.2;
      (poissonMeasure rPo).prod enrichedLaw[N, L]] ≤
      N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * rPo := by
  set PB := disorderLaw[N, L]
  set PX := patternSeqLaw[N]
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
        f patternField[N, x.1, y] := fun _ _ => by
    fun_prop
  exact variance_prod_poissonMeasure_log_sum_exp_add_sum_range_le
    (A := (Fin N → ℤˣ) × L) PB (Measure.pi fun _ : Fin N => gaussianReal 0 1)
    (B := enrichedBaseEnergy w h b u) (measurable_enrichedBaseEnergy w h b u)
    (g := fun _ x y => f patternField[N, x.1, y])
    hεm (fun _ _ _ => hC _) hB0 hVB rPo

/-- **Mean absolute deviation of the finite-leaf enriched log-partition function with Poisson
patterns**: the `L¹` form of `variance_enrichedLogPartition_poisson_le`,
`𝔼 |L_N - 𝔼 L_N| ≤ √(N h_r + K² ∑ b² + 2 C² r_Po)`. -/
theorem integral_abs_enrichedLogPartition_sub_le_poisson (hN : N ≠ 0) {L : Finset (Fin r → V)}
    [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C) (w : L → ℝ)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) {b u : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) (rPo : ℝ≥0) :
    ∫ d, |enrichedLogPartition f w h b u d.1 d.2 -
        ∫ d', enrichedLogPartition f w h b u d'.1 d'.2 ∂(poissonMeasure rPo).prod enrichedLaw[N, L]|
      ∂(poissonMeasure rPo).prod enrichedLaw[N, L] ≤
      √(N * h (Fin.last r) + K ^ 2 * ∑' p, b p ^ 2 + 2 * (C : ℝ) ^ 2 * rPo) :=
  (integral_abs_sub_integral_le_sqrt_variance (memLp_two_enrichedLogPartition_poisson hN hf hC w
    h0 hm hb hb0 hu rPo)).trans
    (Real.sqrt_le_sqrt (variance_enrichedLogPartition_poisson_le hN hf hC w h0 hm hb hb0 hu rPo))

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
          ∂enrichedLaw[N, L]
          ∂poissonMeasure (N * s).toNNReal)
      (N * ∫ n, ∫ ω, (enrichedLogPartition f w h b u (n + 1) ω -
          enrichedLogPartition f w h b u n ω)
          ∂enrichedLaw[N, L]
          ∂poissonMeasure (N * t).toNNReal) t := by
  have hcomp := (hasDerivAt_integral_poissonMeasure_log_sum_exp_add_sum_range _
    (fun x => ((measurable_enrichedBaseEnergy w h b u x).comp measurable_fst).aemeasurable)
    (aemeasurable_patternTerm hf)
    (((memLp_two_baseLogPartition hN w h0 hm hb hb0 hu).integrable one_le_two).comp_fst _)
    (fun _ _ _ => hC _) (by positivity : 0 < (N : ℝ) * t)).comp t
      ((hasDerivAt_id t).const_mul (N : ℝ))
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
      ∂fieldLaw[N, L]) P₀) :
    HasDerivWithinAt
      (fun a : ℝ =>
        (∫ ω₀, ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
            Real.exp (hierarchicalFieldVec (fun i => h i + a * lam i) x ⬝ᵥ z + B ω₀ x))
          ∂fieldLaw[N, L] ∂P₀) - a * (N * lam (Fin.last r) / 2))
      (-(2 : ℝ)⁻¹ * ∫ ω₀, ∫ z, ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.val (τ 1).2.val)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
            hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x)
        ∂fieldLaw[N, L] ∂P₀)
      (Set.Ici 0) 0 := by
  let PF := fieldLaw[N, L]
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
  have hKdiag : ∀ x : (Fin N → ℤˣ) × L, Kmat x x = N * lam (Fin.last r) := fun x => by
    change 1 * (hierarchicalFieldVec lam x ⬝ᵥ hierarchicalFieldVec lam x) = N * lam (Fin.last r)
    rw [one_mul, dotProduct_hierarchicalFieldVec_self hlam0 hlam_m]
  have hKoff : ∀ x y : (Fin N → ℤˣ) × L,
      Kmat x y = ((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
        lam (Fin.prefixOverlap x.2.val y.2.val) := fun x y => by
    change 1 * (hierarchicalFieldVec lam x ⬝ᵥ hierarchicalFieldVec lam y) = _
    rw [one_mul, dotProduct_hierarchicalFieldVec hlam0 hlam_m]
  have hd_main := hasDerivWithinAt_Ici_integral_integral_log_sum_exp_of_covariance_of_diag
    (P := fun _ => PF) (Z := Z) P₀ hCpsd hKpsd hZ hZ0 hZc hBm (hZ0eq ▸ hB0) hKdiag
  have hd_sub : HasDerivWithinAt (fun a : ℝ => a * (N * lam (Fin.last r) / 2))
      (1 * (N * lam (Fin.last r) / 2)) (Set.Ici 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const (N * lam (Fin.last r) / 2)).hasDerivWithinAt
  refine (hd_main.sub hd_sub).congr_deriv ?_
  simp only [hKoff, Z, zero_mul, add_zero]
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

/-- **The comparison box** `[0, α] × {0 ≤ h_0 ≤ … ≤ h_r ≤ H} × [1, 2]^m` is compact. -/
theorem isCompact_comparisonBox {r m : ℕ} {α H : ℝ} : IsCompact comparisonBox[r, m, α, H] := by
  have hH_closed : IsClosed {h : Fin (r + 1) → ℝ | 0 ≤ h 0 ∧ Monotone h ∧ h (Fin.last r) ≤ H} :=
    (isClosed_le continuous_const (continuous_apply 0)).inter
      (isClosed_monotone.inter (isClosed_le (continuous_apply (Fin.last r)) continuous_const))
  have hH_sub : {h : Fin (r + 1) → ℝ | 0 ≤ h 0 ∧ Monotone h ∧ h (Fin.last r) ≤ H} ⊆
      Set.pi Set.univ fun _ : Fin (r + 1) => Set.Icc (0 : ℝ) H := fun h hh i _ =>
    ⟨hh.1.trans (hh.2.1 (Fin.zero_le i)), (hh.2.1 (Fin.le_last i)).trans hh.2.2⟩
  exact isCompact_Icc.prod (((isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    hH_closed hH_sub).prod (isCompact_univ_pi fun _ => isCompact_Icc))

/-- Moving one perturbation coordinate of a point of the comparison box to a value in `[1, 2]`
stays in the box. -/
theorem update_mem_comparisonBox {r m : ℕ} {α H : ℝ} {x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)}
    (hx : x ∈ comparisonBox[r, m, α, H]) (j : Fin m) {a : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 2) :
    (x.1, x.2.1, Function.update x.2.2 j a) ∈ comparisonBox[r, m, α, H] :=
  ⟨hx.1, hx.2.1, (Set.update_mem_pi_iff_of_mem hx.2.2).2 fun _ => ha⟩

/-- **Existence of a minimizer on the compact parameter box**
`[0, α] × {0 ≤ h_0 ≤ … ≤ h_r ≤ H} × [1, 2]^m` (OpenAI, Eq. (5.9)) for any continuous comparison
functional `J`. -/
theorem exists_isMinOn_enriched_box {r m : ℕ} {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    {J : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) → ℝ}
    (hJ : ContinuousOn J comparisonBox[r, m, α, H]) :
    ∃ x ∈ (comparisonBox[r, m, α, H]), IsMinOn J (comparisonBox[r, m, α, H]) x :=
  isCompact_comparisonBox.exists_isMinOn ⟨(0, fun _ => 0, fun _ => 1),
    ⟨⟨le_rfl, hα⟩, ⟨le_rfl, monotone_const, hH⟩, fun _ _ => ⟨le_rfl, by norm_num⟩⟩⟩ hJ

end MinimizerBounds

section EnrichedContinuityAndBounds

variable {r N : ℕ} {V : Type*} [DecidableEq V]

/-- **Mean enriched log-partition function** with `Po(N t)` patterns, fixed leaf weights `w`,
field path `h`, and perturbation parameters `u`. -/
noncomputable def enrichedMeanLogPartition {L : Finset (Fin r → V)} (f : ℝ → ℝ) (w : L → ℝ)
    (b : ℕ × ℕ → ℝ) (t : ℝ) (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ) : ℝ :=
  ∫ n, ∫ ω, enrichedLogPartition f w h b u n ω
    ∂enrichedLaw[N, L]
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
  have hlip := norm_integral_poissonMeasure_sub_integral_poissonMeasure_le_of_norm_succ_sub_le
    (g := fun n : ℕ => ∫ ω, enrichedLogPartition f w h b u n ω
      ∂enrichedLaw[N, L])
    (norm_integral_enrichedLogPartition_succ_sub_le hN hf hC w h0 hm hb hb0 hu)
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
  set PF := fieldLaw[N, L]
  set PJ := perturbLaw[N, L]
  set PX := patternSeqLaw[N]
  set P₀ := PF.prod PX
  set P := (PF.prod PJ).prod PX
  have hint_u := integrable_integral_enrichedLogPartition_poissonMeasure hN hf hC w h0 hm hb hb0 hu
    (N * t).toNNReal
  have hint_0 := integrable_integral_enrichedLogPartition_poissonMeasure hN hf hC w h0 hm hb hb0
    (u := 0) (K := 0) (fun _ => by simp) (N * t).toNNReal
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
        ∑ j ∈ Finset.range n, f patternField[N, x.1, ω₀.2 j]
    have hHm : ∀ x, AEMeasurable (fun ω₀ => H ω₀ x) P₀ := fun x => by
      have h1 : Measurable fun z : FieldDisorder N L => hierarchicalFieldVec h x ⬝ᵥ z := by
        simp only [dotProduct]
        exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
      have h2 : Measurable fun y : ℕ → Fin N → ℝ => ∑ j ∈ Finset.range n,
          f patternField[N, x.1, y j] := by
        fun_prop
      exact (((measurable_const.add (h1.comp measurable_fst)).add
        (h2.comp measurable_snd))).aemeasurable
    have h0eq : ∀ ω, enrichedLogPartition f w h b 0 n ω =
        Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (H (e ω).1 x)) := fun ω => by
      simp only [enrichedLogPartition, enrichedBaseEnergy, H, he_apply, Pi.zero_apply, mul_zero,
        zero_smul, zero_dotProduct, tsum_zero, add_zero]
    have hHZ : Integrable (fun ω₀ => Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (H ω₀ x))) P₀ := by
      have hi0 : Integrable (fun ω => enrichedLogPartition f w h b 0 n ω) P :=
        integrable_enrichedLogPartition hN hf hC w h0 hm hb hb0 (u := 0) (K := 0)
          (fun _ => by simp) n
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

/-- **The covariances of the enriched field for two parameter choices are close:** changing
`(h, u)` by at most `δh` and `δu` coordinatewise changes the covariance
`(σ · σ') h(α ∧ α') + ∑ p, (b p u p)² (J x p · J y p)` by at most `N δh + 2 K δu ∑ b²`. -/
theorem abs_enrichedCovariance_sub_le {N : ℕ} {L : Finset (Fin r → V)}
    {h₁ h₂ : Fin (r + 1) → ℝ} {b u₁ u₂ : ℕ × ℕ → ℝ} (hb : Summable b) {K : ℝ}
    (hu₁ : ∀ p, |u₁ p| ≤ K) (hu₂ : ∀ p, |u₂ p| ≤ K) {δh δu : ℝ}
    (hδh : ∀ i : Fin (r + 1), |h₁ i - h₂ i| ≤ δh) (hδu : ∀ p : ℕ × ℕ, |u₁ p - u₂ p| ≤ δu)
    (x y : (Fin N → ℤˣ) × L) :
    |(((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
          h₁ (Fin.prefixOverlap x.2.val y.2.val) +
        ∑' p : ℕ × ℕ, (b p * u₁ p) ^ 2 * (jointMonomialVec x p ⬝ᵥ jointMonomialVec y p)) -
      (((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
          h₂ (Fin.prefixOverlap x.2.val y.2.val) +
        ∑' p : ℕ × ℕ, (b p * u₂ p) ^ 2 * (jointMonomialVec x p ⬝ᵥ jointMonomialVec y p))| ≤
      N * δh + 2 * K * δu * ∑' p, b p ^ 2 := by
  have hδu0 : 0 ≤ δu := (abs_nonneg _).trans (hδu (0, 0))
  have hb2 : Summable fun p => b p ^ 2 := hb.pow two_pos
  have hdot_le : |(fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))| ≤ N := by
    simpa [dotProduct] using Int.abs_sum_units_mul_units_le (R := ℝ) x.1 y.1
  have hJ_le := abs_dotProduct_jointMonomialVec_le_one (L := L) x y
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
  have hs : ∀ v : ℕ × ℕ → ℝ, (∀ p, |v p| ≤ K) → Summable fun p : ℕ × ℕ =>
      (b p * v p) ^ 2 * (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p) :=
    fun v hv => by
      refine Summable.of_norm_bounded (hb2.mul_left (K ^ 2)) fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine (mul_le_of_le_one_right (sq_nonneg _) (hJ_le p)).trans ?_
      rw [mul_pow, mul_comm (b p ^ 2)]
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hv p)).1 (abs_le.1 (hv p)).2)
        (sq_nonneg _)
  have htsum_le :
      |(∑' p, (b p * u₁ p) ^ 2 *
          (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p)) -
        (∑' p, (b p * u₂ p) ^ 2 *
          (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p))| ≤
      2 * K * δu * ∑' p, b p ^ 2 := by
    rw [← (hs u₁ hu₁).tsum_sub (hs u₂ hu₂)]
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
          h₁ (Fin.prefixOverlap x.2.val y.2.val) -
        ((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
          h₂ (Fin.prefixOverlap x.2.val y.2.val)| ≤ N * δh := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hdot_le (hδh _) (abs_nonneg _) (Nat.cast_nonneg N)
  calc |(_ + _) - (_ + _)|
      = |((((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
            h₁ (Fin.prefixOverlap x.2.val y.2.val) -
          ((fun i : Fin N => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
            h₂ (Fin.prefixOverlap x.2.val y.2.val)) +
        ((∑' p, (b p * u₁ p) ^ 2 *
            (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p)) -
          (∑' p, (b p * u₂ p) ^ 2 *
            (jointMonomialVec (N := N) (L := L) x p ⬝ᵥ jointMonomialVec y p))))| := by
        congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hfield_le htsum_le)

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
  set PB := disorderLaw[N, L]
  set PX := patternSeqLaw[N]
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
          h (Fin.prefixOverlap x.2.val y.2.val) +
        ∑' p : ℕ × ℕ, (b p * u p) ^ 2 * (jointMonomialVec x p ⬝ᵥ jointMonomialVec y p) := by
    intro h u hh0 hhm hu
    obtain ⟨hG, hG0, hcov, -⟩ :=
      hasGaussianLaw_enrichedField_add_perturb (L := L) hN hh0 hhm hb hb0 hu
    exact ⟨hG, hG0, hcov⟩
  obtain ⟨hG₁, h0₁, hcov₁⟩ := hGauss h₁ u₁ h₁0 hm₁ hu₁
  obtain ⟨hG₂, h0₂, hcov₂⟩ := hGauss h₂ u₂ h₂0 hm₂ hu₂
  -- Bound the covariance difference between `X h₁ u₁` and `X h₂ u₂`
  have hcov_diff : ∀ x y : (Fin N → ℤˣ) × L,
      |∫ ω, X h₁ u₁ ω x * X h₁ u₁ ω y ∂PB - ∫ ω, X h₂ u₂ ω x * X h₂ u₂ ω y ∂PB| ≤
        N * δh + 2 * K * δu * ∑' p, b p ^ 2 := by
    intro x y
    rw [hcov₁ x y, hcov₂ x y]
    exact abs_enrichedCovariance_sub_le hb hu₁ hu₂ hδh hδu x y
  -- For each fixed pattern count `n` and pattern realization `y`, compare via Gaussian covariance
  -- comparison plus the deterministic diagonal shift `-N (h₁_r - h₂_r) / 2`.
  have hpoint : ∀ n : ℕ,
      |∫ ω, enrichedLogPartition f w h₁ b u₁ n ω ∂P -
        ∫ ω, enrichedLogPartition f w h₂ b u₂ n ω ∂P| ≤
      (3 / 2 : ℝ) * N * δh + 2 * K * δu * ∑' p, b p ^ 2 := by
    intro n
    have hi₁ := integrable_enrichedLogPartition hN hf hC w h₁0 hm₁ hb hb0 hu₁ n
    have hi₂ := integrable_enrichedLogPartition hN hf hC w h₂0 hm₂ hb hb0 hu₂ n
    rw [integral_prod_symm _ hi₁, integral_prod_symm _ hi₂,
      ← integral_sub hi₁.integral_prod_right hi₂.integral_prod_right]
    refine (abs_integral_le_integral_abs).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (integrable_const _) (ae_of_all _ fun y => ?_)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
    -- Pull out the deterministic diagonal shift `-N h_r / 2` from each log-partition function.
    let det : (Fin N → ℤˣ) × L → ℝ := fun x =>
      -Real.log (2 ^ N) + Real.log (w x.2) +
        ∑ j ∈ Finset.range n, f patternField[N, x.1, y j]
    have hshift : ∀ (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ)
        (ω₁ : FieldDisorder N L × JointPerturbDisorder N L),
        enrichedLogPartition f w h b u n (ω₁, y) =
          Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (X h u ω₁ x + det x)) -
            N * h (Fin.last r) / 2 := fun h u ω₁ => by
      have hpos : 0 < ∑ x : (Fin N → ℤˣ) × L, Real.exp (X h u ω₁ x + det x) :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      have hexp : ∑ x : (Fin N → ℤˣ) × L,
          Real.exp (enrichedBaseEnergy w h b u ω₁ x +
            ∑ j ∈ Finset.range n, f patternField[N, x.1, y j]) =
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
  rw [enrichedMeanLogPartition, enrichedMeanLogPartition,
    ← integral_sub
      (integrable_integral_enrichedLogPartition_poissonMeasure hN hf hC w h₁0 hm₁ hb hb0 hu₁ _)
      (integrable_integral_enrichedLogPartition_poissonMeasure hN hf hC w h₂0 hm₂ hb hb0 hu₂ _)]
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
        ∂patternSeqLaw[N]
        ∂poissonMeasure (N * t).toNNReal := by
  set PB := disorderLaw[N, L]
  set PX := patternSeqLaw[N]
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
          | none => simp [hierarchicalFieldVec, weightedTreeVec]
          | some p => simp [hierarchicalFieldVec, weightedTreeVec]
      simp [enrichedBaseEnergy, hvec]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hfac : ∀ γ : L,
        Real.exp (enrichedBaseEnergy w 0 b 0 ω₁ (σ, γ) +
          ∑ j ∈ Finset.range n, f patternField[N, σ, y j]) =
        w γ * Real.exp (-Real.log (2 ^ N) +
          ∑ j ∈ Finset.range n, f patternField[N, σ, y j]) := by
      intro γ
      rw [hbase (σ, γ),
        show -Real.log (2 ^ N) + Real.log (w γ) +
          ∑ j ∈ Finset.range n, f patternField[N, σ, y j] =
          Real.log (w γ) + (-Real.log (2 ^ N) +
            ∑ j ∈ Finset.range n, f patternField[N, σ, y j])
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

/-- The perturbation `Function.extend enum v 3/2` with `v ∈ [1, 2]^m` is bounded by `2`. -/
theorem abs_extend_perturbation_le_two {m : ℕ} (enum : Fin m ↪ ℕ × ℕ)
    {v : Fin m → ℝ} (hv : ∀ j, v j ∈ Set.Icc (1 : ℝ) 2) (p : ℕ × ℕ) :
    |Function.extend enum v (fun _ => (3 / 2 : ℝ)) p| ≤ 2 := by
  by_cases h : ∃ j : Fin m, enum j = p
  · obtain ⟨j, rfl⟩ := h
    rw [enum.injective.extend_apply]
    exact abs_le.2 ⟨by linarith [(hv j).1], (hv j).2⟩
  · rw [Function.extend_apply' _ _ _ h]
    norm_num

/-- **Lipschitz bound for the mean enriched log-partition function on the comparison box**, for
any fixed leaf weights: on `[0, α] × {0 ≤ h_0 ≤ … ≤ h_r ≤ H} × [1, 2]^m`, with the free
perturbation coordinates `enum j` and the others at `3/2`, the Lipschitz constant (for the sup
distance) is `C N + 3/2 N + 4 ∑ b²`. -/
theorem abs_enrichedMeanLogPartition_sub_le_mul_dist (hN : N ≠ 0) {L : Finset (Fin r → V)}
    [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C) (w : L → ℝ)
    {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {m : ℕ} (enum : Fin m ↪ ℕ × ℕ)
    {α H : ℝ} {x y : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)} (hx : x ∈ comparisonBox[r, m, α, H])
    (hy : y ∈ comparisonBox[r, m, α, H]) :
    |enrichedMeanLogPartition (N := N) f w b x.1 x.2.1 (extend enum x.2.2 fun _ => (3 / 2 : ℝ)) -
      enrichedMeanLogPartition (N := N) f w b y.1 y.2.1 (extend enum y.2.2 fun _ => (3 / 2 : ℝ))| ≤
      ((C : ℝ) * N + (3 / 2 : ℝ) * N + 4 * ∑' p, b p ^ 2) * dist x y := by
  have hxu : ∀ p, |extend enum x.2.2 (fun _ => (3 / 2 : ℝ)) p| ≤ 2 :=
    abs_extend_perturbation_le_two enum fun j => hx.2.2 j (Set.mem_univ j)
  have hyu : ∀ p, |extend enum y.2.2 (fun _ => (3 / 2 : ℝ)) p| ≤ 2 :=
    abs_extend_perturbation_le_two enum fun j => hy.2.2 j (Set.mem_univ j)
  have h1 := abs_enrichedMeanLogPartition_sub_t_le (L := L) hN hf hC w hx.2.1.1 hx.2.1.2.1 hb hb0
    hxu hx.1.1 hy.1.1
  have h2 := abs_enrichedMeanLogPartition_sub_hu_le (L := L) hN hf hC w hx.2.1.1 hx.2.1.2.1
    hy.2.1.1 hy.2.1.2.1 hb hb0 hxu hyu (δh := dist x.2.1 y.2.1)
    (fun i => (Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist _ _ i)) (δu := dist x.2.2 y.2.2)
    (fun p => (Real.dist_eq _ _).symm.le.trans (enum.injective.dist_extend_le _ _ _ p)) y.1
  have htri := abs_sub_le
    (enrichedMeanLogPartition (N := N) f w b x.1 x.2.1 (extend enum x.2.2 fun _ => (3 / 2 : ℝ)))
    (enrichedMeanLogPartition (N := N) f w b y.1 x.2.1 (extend enum x.2.2 fun _ => (3 / 2 : ℝ)))
    (enrichedMeanLogPartition (N := N) f w b y.1 y.2.1 (extend enum y.2.2 fun _ => (3 / 2 : ℝ)))
  have hd1 : |x.1 - y.1| ≤ dist x y := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist x.2.1 y.2.1 ≤ dist x y := by
    rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hd3 : dist x.2.2 y.2.2 ≤ dist x y := by
    rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hsq : 0 ≤ ∑' p, b p ^ 2 := tsum_nonneg fun p => sq_nonneg _
  calc _ ≤ (C : ℝ) * N * |x.1 - y.1| +
          ((3 / 2 : ℝ) * N * dist x.2.1 y.2.1 + 2 * 2 * dist x.2.2 y.2.2 * ∑' p, b p ^ 2) := by
        linarith
    _ ≤ (C : ℝ) * N * dist x y +
          ((3 / 2 : ℝ) * N * dist x y + 2 * 2 * dist x y * ∑' p, b p ^ 2) := by gcongr
    _ = _ := by ring


end EnrichedContinuityAndBounds

section EnrichedGhirlandaGuerra

variable {r N : ℕ} {V : Type*} [DecidableEq V]

/-- **Joint Ghirlanda–Guerra defect bound for the finite-leaf enriched model with random leaf
weights** (OpenAI, Lemma 5.5, finite-`N` estimate): the weights `w ω_c` depend measurably on an
independent parameter `ω_c` with law `μ`, and all the means and deviations are taken over `ω_c`
and the rest of the disorder jointly. If the second difference in coordinate `p` with step `s > 0`
of the joint mean is at most `κ`, and the joint mean absolute deviation at `u p` and `u p ± s` is
at most `v`, then for any `|Φ| ≤ 1` of `n` replicas the defect for the mixed monomial
`R^{p.1} T^{p.2}` is at most `(log 2 + κ + 3 v) / (s u_p b_p²)`. -/
theorem abs_enriched_ghirlandaGuerra_defect_le_of_random_weights (hN : N ≠ 0)
    {L : Finset (Fin r → V)} [Nonempty L] [MeasurableSpace ((Fin N → ℤˣ) × L)]
    [MeasurableSingletonClass ((Fin N → ℤˣ) × L)] {f : ℝ → ℝ} (hf : Measurable f)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → L → ℝ}
    (hw : ∀ α, Measurable fun ω => w ω α) {h : Fin (r + 1) → ℝ}
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ q, 0 ≤ b q) {K : ℝ} (hu : ∀ q, |u q| ≤ K)
    {p : ℕ × ℕ} (hbp : 0 < b p) (hup : 0 < u p) {s κ v : ℝ} (hs : 0 < s) (rPo : ℝ≥0)
    (hint : ∀ y : ℕ × ℕ → ℝ, (∀ q, |y q| ≤ K) → Integrable (fun q : Ω × (ℕ ×
      ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ))) =>
        enrichedLogPartition f (w q.1) h b y q.2.1 q.2.2)
      (μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L])))
    (hv : ∀ y0 ∈ ({u p - s, u p, u p + s} : Set ℝ),
      ∫ q, |enrichedLogPartition f (w q.1) h b (update u p y0) q.2.1 q.2.2 -
        ∫ q', enrichedLogPartition f (w q'.1) h b (update u p y0) q'.2.1 q'.2.2
          ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L]))|
        ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L])) ≤ v)
    (hκ : ∫ q, enrichedLogPartition f (w q.1) h b (update u p (u p + s)) q.2.1 q.2.2
          ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L])) +
        ∫ q, enrichedLogPartition f (w q.1) h b (update u p (u p - s)) q.2.1 q.2.2
          ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L])) -
        2 * ∫ q, enrichedLogPartition f (w q.1) h b u q.2.1 q.2.2
          ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L])) ≤ κ)
    {R : Type*} [Fintype R] [DecidableEq R] (r₀ : R)
    {Φ : (R → (Fin N → ℤˣ) × L) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    |(∫ q, ∫ σ, Φ (fun i => σ (some i)) *
        (∑ i ∈ univ.erase r₀, overlapMonomial[N, r, p, σ (some r₀), σ (some i)] -
          Fintype.card R * overlapMonomial[N, r, p, σ (some r₀), σ none])
        ∂(Measure.pi fun _ : Option R => enrichedGibbs[N, f, w q.1, h, b, u, q.2.1, q.2.2])
        ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L]))) +
      (∫ q, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w q.1, h, b, u, q.2.1, q.2.2])
        ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L]))) *
      (∫ q, ∫ σ, overlapMonomial[N, r, p, σ 0, σ 1]
        ∂(Measure.pi fun _ : Fin 2 => enrichedGibbs[N, f, w q.1, h, b, u, q.2.1, q.2.2])
        ∂(μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L])))| ≤
      (Real.log 2 + κ + 3 * v) / (s * u p * b p ^ 2) := by
  set P := μ.prod ((poissonMeasure rPo).prod enrichedLaw[N, L])
  set PF := fieldLaw[N, L]
  set PJ := perturbLaw[N, L]
  set PX := patternSeqLaw[N]
  set P₀ := μ.prod ((poissonMeasure rPo).prod (PF.prod PX))
  -- Reorder `μ × (Po × ((PF × PJ) × PX))` to `(μ × (Po × (PF × PX))) × PJ`.
  let e : Ω × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ))) ≃ᵐ
      (Ω × (ℕ × (FieldDisorder N L × (ℕ → Fin N → ℝ)))) × JointPerturbDisorder N L :=
    ((MeasurableEquiv.refl Ω).prodCongr (((MeasurableEquiv.refl ℕ).prodCongr
      ((MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl _).prodCongr
        MeasurableEquiv.prodComm)).trans MeasurableEquiv.prodAssoc.symm)).trans
      MeasurableEquiv.prodAssoc.symm)).trans MeasurableEquiv.prodAssoc.symm
  have he_apply : ∀ q : Ω × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → Fin N → ℝ))), e q = ((q.1, (q.2.1, (q.2.2.1.1, q.2.2.2))), q.2.2.1.2) := fun _ => rfl
  have he_mp : MeasurePreserving e P (P₀.prod PJ) :=
    (measurePreserving_prodAssoc μ ((poissonMeasure rPo).prod (PF.prod PX)) PJ).symm.comp
      ((MeasurePreserving.id μ).prod
        ((measurePreserving_prodAssoc (poissonMeasure rPo) (PF.prod PX) PJ).symm.comp
          ((MeasurePreserving.id (poissonMeasure rPo)).prod
            (measurePreserving_prod_right_comm PF PJ PX))))
  let H : (Ω × (ℕ × (FieldDisorder N L × (ℕ → Fin N → ℝ)))) → ((Fin N → ℤˣ) × L) → ℝ :=
    fun ω₀ x => -Real.log (2 ^ N) + Real.log (w ω₀.1 x.2) - N * h (Fin.last r) / 2 +
      hierarchicalFieldVec h x ⬝ᵥ ω₀.2.2.1 +
      ∑ j ∈ Finset.range ω₀.2.1, f patternField[N, x.1, ω₀.2.2.2 j]
  have hHm : ∀ x, Measurable fun ω₀ : Ω × (ℕ × (FieldDisorder N L × (ℕ → Fin N → ℝ))) =>
      H ω₀ x := fun x => by
    have hn : Measurable fun ω₀ : ℕ × (FieldDisorder N L × (ℕ → Fin N → ℝ)) =>
        ∑ j ∈ Finset.range ω₀.1, f patternField[N, x.1, ω₀.2.2 j] :=
      measurable_from_prod_countable_right fun n => by dsimp only; simp only [dotProduct]; fun_prop
    exact ((((measurable_const.add (Real.measurable_log.comp ((hw x.2).comp measurable_fst))).sub
      measurable_const).add (by simp only [dotProduct]; fun_prop)).add (hn.comp measurable_snd))
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hu (0, 0))
  have h0eq : ∀ q, enrichedLogPartition f (w q.1) h b 0 q.2.1 q.2.2 =
      Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (H (e q).1 x)) := fun q => by
    simp only [enrichedLogPartition, enrichedBaseEnergy, H, he_apply, Pi.zero_apply, mul_zero,
      zero_smul, zero_dotProduct, tsum_zero, add_zero]
  have hHZ : Integrable (fun ω₀ => Real.log (∑ x : (Fin N → ℤˣ) × L, Real.exp (H ω₀ x))) P₀ := by
    have hi1 : Integrable (fun ω : (Ω × (ℕ × (FieldDisorder N L × (ℕ → Fin N → ℝ)))) ×
        JointPerturbDisorder N L => Real.log (∑ x, Real.exp (H ω.1 x))) (P₀.prod PJ) :=
      (he_mp.integrable_comp_emb e.measurableEmbedding).1
        ((hint 0 fun _ => by simpa using hK0).congr (ae_of_all _ h0eq))
    exact hi1.integral_prod_left.congr (ae_of_all _ fun ω₀ => by
      simp only [integral_const, probReal_univ, one_smul])
  let φ : (ℕ × ℕ → ℝ) → ((Ω × (ℕ × (FieldDisorder N L × (ℕ → Fin N → ℝ)))) ×
      JointPerturbDisorder N L) → ℝ :=
    fun y ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
      Real.exp (H ω.1 x + ∑' q : ℕ × ℕ, ((b q * y q) • jointMonomialVec x q) ⬝ᵥ ω.2 q))
  let G : (ℕ × ℕ → ℝ) → ((Ω × (ℕ × (FieldDisorder N L × (ℕ → Fin N → ℝ)))) ×
      JointPerturbDisorder N L) → Measure ((Fin N → ℤˣ) × L) :=
    fun y ω => Measure.count.tilted fun x =>
      H ω.1 x + ∑' q : ℕ × ℕ, ((b q * y q) • jointMonomialVec x q) ⬝ᵥ ω.2 q
  have hφ_comp : ∀ y q, φ y (e q) = enrichedLogPartition f (w q.1) h b y q.2.1 q.2.2 :=
    fun y q => by
      simp only [φ, enrichedLogPartition, enrichedBaseEnergy, H, he_apply]
      congr 1; refine Finset.sum_congr rfl fun x _ => congrArg Real.exp ?_; ring
  have hG_comp : ∀ q, G u (e q) = enrichedGibbs[N, f, w q.1, h, b, u, q.2.1, q.2.2] := fun q => by
    simp only [G, enrichedBaseEnergy, H, he_apply]
    congr 1; funext x; ring
  have hmean : ∀ y, ∫ ω, φ y ω ∂(P₀.prod PJ) =
      ∫ q, enrichedLogPartition f (w q.1) h b y q.2.1 q.2.2 ∂P := fun y => by
    rw [← he_mp.integral_comp' (φ y)]
    simp_rw [hφ_comp y]
  have hv' : ∀ y0 ∈ ({u p - s, u p, u p + s} : Set ℝ),
      ∫ ω, |φ (update u p y0) ω - ∫ ω', φ (update u p y0) ω' ∂(P₀.prod PJ)| ∂(P₀.prod PJ) ≤ v :=
    fun y0 hy0 => by
      rw [hmean, ← he_mp.integral_comp' (fun ω => |φ (update u p y0) ω -
        ∫ q, enrichedLogPartition f (w q.1) h b (update u p y0) q.2.1 q.2.2 ∂P|)]
      simp_rw [hφ_comp]
      exact hv y0 hy0
  have hκ' : ∫ ω, φ (update u p (u p + s)) ω ∂(P₀.prod PJ) +
      ∫ ω, φ (update u p (u p - s)) ω ∂(P₀.prod PJ) - 2 * ∫ ω, φ u ω ∂(P₀.prod PJ) ≤ κ := by
    rw [hmean, hmean, hmean]
    exact hκ
  have hdef := abs_perturbation_defect_le_of_second_difference (P₀ := P₀) (H := H)
    (c := jointMonomialVec (N := N) (L := L)) (b := b) (G := G) (φ := φ)
    hHm hHZ hb hb0 (fun x q => dotProduct_jointMonomialVec_self hN x q)
    (fun _ _ => rfl) (fun _ _ => rfl) hu hbp hup hs hv' hκ' r₀ hΦ
  rw [← he_mp.integral_comp', ← he_mp.integral_comp', ← he_mp.integral_comp'] at hdef
  simpa only [hG_comp, dotProduct_jointMonomialVec] using hdef

/-- **Fixed-size joint Ghirlanda–Guerra defect bound for the finite-leaf enriched model**
(OpenAI, Lemma 5.5, finite-`N` estimate): at a parameter `u` bounded by `K` with `u p > 0`, if
the second difference of `enrichedMeanLogPartition` in coordinate `p` with step `s > 0` is at most
`κ` and `|u p ± s| ≤ K`, then for any `|Φ| ≤ 1` of `n` replicas, the Ghirlanda–Guerra defect for
the mixed monomial `R^{p.1} T^{p.2}` under the Poissonized enriched Gibbs measure is at most
`(Real.log 2 + κ + 3 * √(N * h r + K² * ∑ b² + 2 * C² * (N * t).toNNReal)) / (s * u p * b p²)`.
The case of constant weights of `abs_enriched_ghirlandaGuerra_defect_le_of_random_weights`.
-/
theorem abs_enriched_ghirlandaGuerra_defect_le (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    (w : L → ℝ) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ q, 0 ≤ b q) {K : ℝ} (hu : ∀ q, |u q| ≤ K)
    {p : ℕ × ℕ} (hbp : 0 < b p) (hup : 0 < u p) {s κ : ℝ} (hs : 0 < s)
    (hplusK : |u p + s| ≤ K) (hminusK : |u p - s| ≤ K) (t : ℝ)
    (hκ : enrichedMeanLogPartition (N := N) f w b t h (Function.update u p (u p + s)) +
      enrichedMeanLogPartition (N := N) f w b t h (Function.update u p (u p - s)) -
      2 * enrichedMeanLogPartition (N := N) f w b t h u ≤ κ)
    {R : Type*} [Fintype R] [DecidableEq R] (r₀ : R)
    {Φ : (R → (Fin N → ℤˣ) × L) → ℝ} (hΦ : ∀ σ, |Φ σ| ≤ 1) :
    |(∫ d, ∫ σ, Φ (fun i => σ (some i)) *
        (∑ i ∈ univ.erase r₀, overlapMonomial[N, r, p, σ (some r₀), σ (some i)] -
          Fintype.card R * overlapMonomial[N, r, p, σ (some r₀), σ none])
        ∂(Measure.pi fun _ : Option R => enrichedGibbs[N, f, w, h, b, u, d.1, d.2])
        ∂(poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L]) +
      (∫ d, ∫ σ, Φ σ ∂(Measure.pi fun _ : R => enrichedGibbs[N, f, w, h, b, u, d.1, d.2])
        ∂(poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L]) *
      (∫ d, ∫ σ, overlapMonomial[N, r, p, σ 0, σ 1]
        ∂(Measure.pi fun _ : Fin 2 => enrichedGibbs[N, f, w, h, b, u, d.1, d.2])
        ∂(poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L])| ≤
      (Real.log 2 + κ + 3 * √(N * h (Fin.last r) + K ^ 2 * ∑' q, b q ^ 2 +
        2 * (C : ℝ) ^ 2 * (N * t).toNNReal)) / (s * u p * b p ^ 2) := by
  have hsnd := fun g : Unit × (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
      (ℕ → Fin N → ℝ))) → ℝ => (Measure.dirac_prod (ν := (poissonMeasure (N * t).toNNReal).prod
        enrichedLaw[N, L]) ()) ▸ (measurableEmbedding_prodMk_left ()).integral_map
          (μ := (poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L]) g
  have hupd : ∀ y0, |y0| ≤ K → ∀ q, |update u p y0 q| ≤ K := fun y0 hy0 =>
    (Function.forall_update_iff u fun _ z => |z| ≤ K).2 ⟨hy0, fun q _ => hu q⟩
  have hmemLp := fun (y : ℕ × ℕ → ℝ) (hy : ∀ q, |y q| ≤ K) =>
    memLp_two_enrichedLogPartition_poisson hN hf hC w h0 hm hb hb0 hy (N * t).toNNReal
  have hmean : ∀ y, (∀ q, |y q| ≤ K) → ∫ q : Unit × _, enrichedLogPartition f w h b y q.2.1 q.2.2
      ∂(Measure.dirac ()).prod ((poissonMeasure (N * t).toNNReal).prod enrichedLaw[N, L]) =
      enrichedMeanLogPartition (N := N) f w b t h y := fun y hy => by
    rw [hsnd]
    exact integral_prod _ ((hmemLp y hy).integrable one_le_two)
  have hdef := abs_enriched_ghirlandaGuerra_defect_le_of_random_weights hN hf
    (μ := Measure.dirac ()) (w := fun _ => w) (κ := κ) (fun _ => measurable_const) hb hb0 hu hbp
    hup hs
    (N * t).toNNReal (fun y hy => ((hmemLp y hy).integrable one_le_two).comp_snd _)
    (v := √(N * h (Fin.last r) + K ^ 2 * ∑' q, b q ^ 2 + 2 * (C : ℝ) ^ 2 * (N * t).toNNReal))
    (fun y0 hy0 => by
      have hy := hupd y0 (by rcases hy0 with rfl | rfl | rfl <;> first | assumption | exact hu p)
      rw [hsnd, hsnd]
      exact integral_abs_enrichedLogPartition_sub_le_poisson hN hf hC w h0 hm hb hb0 hy _)
    (by rw [hmean _ (hupd _ hplusK), hmean _ (hupd _ hminusK), hmean _ hu]; exact hκ) r₀ hΦ
  rw [hsnd, hsnd, hsnd] at hdef
  exact hdef

/-- **Synchronization of spin and tree overlaps gives the block averages of the quantile**
(OpenAI, Section 5.3, the identity behind (5.20)): let `μ` be an exchangeable probability law on
joint arrays `(R, T)` in `ℝ × ℝ` satisfying the joint Ghirlanda–Guerra identities, where `R` and
`T` are almost surely positive semidefinite with diagonal at most `1`. Suppose that `T 0 1` has
the law of the step function (the paper's (5.5), proved for the full cascade in the paper and
taken here as the hypothesis `hT`)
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
      (stepPath (r + 1) ζ fun i => (i : ℝ) / (r + 1 : ℝ)) =
      μ.map fun B => (B 0 1).2) (j : ℕ) (hj : j ≤ r + 1) :
    ∫ B, (B 0 1).1 * (if ((j + 1 : ℕ) : ℝ) / (r + 1 : ℝ) ≤ (B 0 1).2 then 1 else 0) ∂μ =
      ∫ u in ζ j..1, p u := by
  let qT : ℕ → ℝ := fun i => (i : ℝ) / (r + 1 : ℝ)
  have hstepT : IsStepPath (r + 1) ζ qT := isStepPath_natCast_div hζ0 hζlast hζmono (by positivity)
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
    have hval : stepPath (r + 1) ζ qT u = ((i + 1 : ℕ) : ℝ) / (r + 1 : ℝ) :=
      hstepT.stepPath_of_mem_Ico hi hui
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
    exact Filter.eventually_of_mem (compl_mem_ae_iff.2 hnull) fun u hu => by
      simp only [Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not] at hu
      exact ⟨hu, fun h => hsub1 h⟩
  rw [setIntegral_congr_set hset_ae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hζj_mem.2]

end EnrichedGhirlandaGuerra

end SpinGlasses
