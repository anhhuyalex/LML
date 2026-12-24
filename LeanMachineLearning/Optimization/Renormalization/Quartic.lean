/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Renormalization.Gaussian
public import LeanMachineLearning.Optimization.Renormalization.EvenCoupling
public import LeanMachineLearning.Optimization.Renormalization.Perturbation

/-!
# Symmetric quartic Gaussian perturbations

A quartic interaction is an `EvenCoupling ι 2`: a totally symmetric coefficient function on ordered
four-tuples.  Positivity is deliberately separate from symmetry: symmetry
drives contraction identities, whereas nonnegativity supplies right-hand normalizability.

A Gaussian moment of external coordinates times the potential is computed by joining the external
legs one after the other (`sum_mul_integral_insert_multivariateGaussian`).  The symmetry of the
coefficient identifies the terms in which the leg is joined to different vertex legs, so the
multiplicities of the contractions appear as products and no list of pairings is needed.

## References

* L. Isserlis, *On a Formula for the Product-Moment Coefficient of any Order of a Normal Frequency
  Distribution in any Number of Variables*: <https://doi.org/10.1093/biomet/12.1-2.134>.
* The contractions and response formulas are described in
  `LML/blueprint/src/chapters/renormalization.tex`, Section "Quartic Gaussian deformation".
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Renormalization

namespace EvenCoupling

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The potential of a coupling with four slots, with the conventional `1 / 4!` symmetry factor. -/
theorem potential_two (A : EvenCoupling ι 2) (z : EuclideanSpace ℝ ι) :
    A.potential z =
      (((4 : ℕ).factorial : ℝ)⁻¹) * ∑ q : Fin 4 → ι, A.coeff q * ∏ r, z (q r) := rfl

/-- Vacuum contraction appearing in the first-order relative partition function. -/
def quarticContraction (A : EvenCoupling ι 2) (K : Matrix ι ι ℝ) : ℝ :=
  ∑ q : Fin 4 → ι,
    A.coeff q * K (q 0) (q 1) * K (q 2) (q 3)

/-- Contraction with two external coordinate legs. -/
def twoPointContraction (A : EvenCoupling ι 2) (K : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  ∑ q : Fin 4 → ι,
    A.coeff q * K i (q 0) * K j (q 1) * K (q 2) (q 3)

/-- Fully connected contraction with four external coordinate legs. -/
def fourPointContraction (A : EvenCoupling ι 2) (K : Matrix ι ι ℝ)
    (index : Fin 4 → ι) : ℝ :=
  ∑ q : Fin 4 → ι, A.coeff q * ∏ r, K (index r) (q r)

/-- Nonnegative even potentials are normalizable at every nonnegative coupling.

Informal proof: `continuous_potential` supplies measurability, and nonnegativity gives the
pointwise bound `exp (-ε V_A) ≤ 1` for `ε ≥ 0`.  Apply
`Renormalization.integrable_exp_neg_mul_of_nonneg` to the Gaussian probability measure. -/
theorem normalizable {m : ℕ} (A : EvenCoupling ι m) {K : Matrix ι ι ℝ}
    (hA : ∀ z, 0 ≤ A.potential z) {ε : ℝ} (hε : 0 ≤ ε) :
    Integrable (fun z ↦ Real.exp (-ε * A.potential z)) (multivariateGaussian 0 K) :=
  integrable_exp_neg_mul_of_nonneg A.continuous_potential.aestronglyMeasurable hA hε

/-- Every coordinate remains centered under an even deformation of a centered Gaussian. -/
theorem integral_coordinate_deform_eq_zero {m : ℕ} (A : EvenCoupling ι m)
    (K : Matrix ι ι ℝ) (ε : ℝ) (i : ι) :
    ∫ z, z i ∂deform (multivariateGaussian 0 K) A.potential ε = 0 := by
  rw [integral_deform]
  let F : EuclideanSpace ℝ ι → ℝ := fun z ↦
    (Real.exp (-ε * A.potential z) /
      mgf A.potential (multivariateGaussian 0 K) (-ε)) * z i
  have hodd : Function.Odd F := by
    intro z
    simp [F, A.potential_neg]
  simpa only [F, smul_eq_mul] using
    integral_eq_zero_of_odd (μ := multivariateGaussian 0 K) (ae_of_all _ hodd)

/-! ## Pairing-orbit moment formulae -/

/-- Expanding the quartic potential inside a Gaussian integral.

Informal proof: unfold `coordinateMonomial` and `potential`, distribute multiplication over the
finite sum over quartic labels, and use finite linearity of the Bochner integral.  The required
integrability statements are polynomial-moment bounds for a finite-dimensional Gaussian. -/
theorem integrable_coordinateMonomial_mul_potential
    {n : ℕ} (A : EvenCoupling ι 2) (K : Matrix ι ι ℝ) (index : Fin n → ι) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ coordinateMonomial index z * A.potential z)
      (multivariateGaussian 0 K) := by
  let μ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 K
  have hmono : ∀ q : Fin 4 → ι, Integrable (fun z : EuclideanSpace ℝ ι ↦
      coordinateMonomial index z * ∏ r : Fin 4, z (q r)) μ := fun q ↦ by
    simpa [coordinateMonomial, Fintype.prod_sum_type] using
      (integrable_finset_prod_gaussian_coordinate (μ := μ)
        (s := (Finset.univ : Finset (Sum (Fin n) (Fin 4)))) (coord := Sum.elim index q))
  have hsum : Integrable (fun z : EuclideanSpace ℝ ι ↦
      ∑ q : Fin 4 → ι, A.coeff q *
        (coordinateMonomial index z * ∏ r : Fin 4, z (q r))) μ :=
    integrable_finsetSum Finset.univ (fun q _hq ↦ (hmono q).const_mul (A.coeff q))
  have hfun : (fun z : EuclideanSpace ℝ ι ↦ coordinateMonomial index z * A.potential z) =
      fun z ↦ (((4 : ℕ).factorial : ℝ)⁻¹) *
        ∑ q : Fin 4 → ι, A.coeff q *
          (coordinateMonomial index z * ∏ r : Fin 4, z (q r)) := by
    funext z
    simp only [potential_two]
    calc
      coordinateMonomial index z *
          ((((4 : ℕ).factorial : ℝ)⁻¹) *
            ∑ q : Fin 4 → ι, A.coeff q * ∏ r : Fin 4, z (q r)) =
          (((4 : ℕ).factorial : ℝ)⁻¹) *
            (coordinateMonomial index z *
              ∑ q : Fin 4 → ι, A.coeff q * ∏ r : Fin 4, z (q r)) := by ring
      _ = (((4 : ℕ).factorial : ℝ)⁻¹) *
            ∑ q : Fin 4 → ι,
              coordinateMonomial index z * (A.coeff q * ∏ r : Fin 4, z (q r)) := by
        rw [Finset.mul_sum]
      _ = (((4 : ℕ).factorial : ℝ)⁻¹) *
            ∑ q : Fin 4 → ι, A.coeff q *
              (coordinateMonomial index z * ∏ r : Fin 4, z (q r)) := by
        congr 1
        exact Finset.sum_congr rfl (fun q _hq ↦ by ring)
  rw [hfun]
  exact hsum.const_mul _

theorem integral_coordinateMonomial_mul_potential_eq_sum_integral
    {n : ℕ} (A : EvenCoupling ι 2) (K : Matrix ι ι ℝ) (index : Fin n → ι) :
    ∫ z, coordinateMonomial index z * A.potential z ∂multivariateGaussian 0 K =
      (((4 : ℕ).factorial : ℝ)⁻¹) *
        ∑ q : Fin 4 → ι, A.coeff q *
          ∫ z, coordinateMonomial index z * ∏ r, z (q r) ∂multivariateGaussian 0 K := by
  let μ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 K
  let c : ℝ := (((4 : ℕ).factorial : ℝ)⁻¹)
  let monomial (q : Fin 4 → ι) (z : EuclideanSpace ℝ ι) : ℝ :=
    coordinateMonomial index z * ∏ r, z (q r)
  have h_integrable_monomial : ∀ q : Fin 4 → ι, Integrable (monomial q) μ := fun q => by
    simpa [monomial, coordinateMonomial, Fintype.prod_sum_type] using
      (integrable_finset_prod_gaussian_coordinate (μ := μ)
        (s := (Finset.univ : Finset (Sum (Fin n) (Fin 4)))) (coord := Sum.elim index q))
  have h_integrable_summand :
      ∀ q ∈ (Finset.univ : Finset (Fin 4 → ι)),
        Integrable (fun z : EuclideanSpace ℝ ι ↦ A.coeff q * monomial q z) μ :=
    fun q _ => (h_integrable_monomial q).const_mul _
  calc
    ∫ z, coordinateMonomial index z * A.potential z ∂multivariateGaussian 0 K =
        ∫ z, c * ∑ q : Fin 4 → ι, A.coeff q * monomial q z ∂μ := by
      congr with z
      simp [c, monomial, coordinateMonomial, potential_two, Finset.mul_sum]
      ring_nf
    _ = c * ∫ z, ∑ q : Fin 4 → ι, A.coeff q * monomial q z ∂μ := by
      rw [MeasureTheory.integral_const_mul]
    _ = c * ∑ q : Fin 4 → ι, ∫ z, A.coeff q * monomial q z ∂μ := by
      rwa [MeasureTheory.integral_finsetSum]
    _ = (((4 : ℕ).factorial : ℝ)⁻¹) *
        ∑ q : Fin 4 → ι, A.coeff q *
          ∫ z, coordinateMonomial index z * ∏ r, z (q r) ∂multivariateGaussian 0 K := by
      simp [μ, c, monomial, MeasureTheory.integral_const_mul]

/-- A finite product of coordinates of a centered multivariate Gaussian is its Wick sum. -/
theorem integral_coordinateMonomial_eq_wick {n : ℕ} (K : Matrix ι ι ℝ)
    (hK : K.PosSemidef) (index : Fin n → ι) :
    ∫ z, coordinateMonomial index z ∂multivariateGaussian 0 K =
      wick (fun r s : Fin n ↦ K (index r) (index s)) Finset.univ := by
  calc
    (∫ z, coordinateMonomial index z ∂multivariateGaussian 0 K) =
        jointMoment (multivariateGaussian 0 K)
          (fun r : Fin n ↦ fun z ↦ z (index r) -
            (0 : EuclideanSpace ℝ ι) (index r)) := by
      simp [jointMoment, blockMoment, coordinateMonomial]
    _ = wick (fun r s : Fin n ↦ K (index r) (index s)) Finset.univ :=
      integral_prod_multivariateGaussian_centered_eq_wick
        (m := (0 : EuclideanSpace ℝ ι)) (S := K) hK index

omit [Fintype ι] [DecidableEq ι] in
-- Notation conversion: a coordinate product times the quartic monomial `∏ r, z (q r)` is the
-- zero-centered joint moment of the coordinate family `Sum.elim index q` indexed by the disjoint
-- union `Sum (Fin n) (Fin 4)`.  This puts integrals of the shape needed by the centered Wick
-- theorem, and holds for any measure (no Gaussian hypothesis is required).
private lemma integral_coordinateMonomial_mul_prod_eq_jointMoment
    {n : ℕ} (μ : Measure (EuclideanSpace ℝ ι))
    (index : Fin n → ι) (q : Fin 4 → ι) :
    ∫ z, coordinateMonomial index z * ∏ r, z (q r) ∂μ =
      jointMoment μ
        (fun a : Sum (Fin n) (Fin 4) ↦ fun z ↦
          z (Sum.elim index q a) - (0 : EuclideanSpace ℝ ι) (Sum.elim index q a)) := by
  simp [jointMoment, blockMoment, coordinateMonomial, Fintype.prod_sum_type]

/-- Wick evaluation of the monomial obtained by adjoining a quartic tuple to external
coordinates.

Informal proof: identify
`(coordinateMonomial index z) * (∏ r, z (q r))` with the product over the disjoint union
`Sum (Fin n) (Fin 4)` of the coordinate family `Sum.elim index q`.  Then apply the centered
multivariate Wick theorem/Isserlis formula to the Gaussian `multivariateGaussian 0 K`; its
covariance entries are `K`, by `covariance_eval_multivariateGaussian hK`. -/
theorem integral_coordinateMonomial_mul_quarticMonomial_eq_wick
    {n : ℕ} (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (index : Fin n → ι) (q : Fin 4 → ι) :
    ∫ z, coordinateMonomial index z * ∏ r, z (q r) ∂multivariateGaussian 0 K =
      wick (fun r s : Sum (Fin n) (Fin 4) ↦
        K (Sum.elim index q r) (Sum.elim index q s)) Finset.univ :=
  (integral_coordinateMonomial_mul_prod_eq_jointMoment (μ := multivariateGaussian 0 K)
    index q).trans
    (integral_prod_multivariateGaussian_centered_eq_wick
      (m := (0 : EuclideanSpace ℝ ι)) (S := K) hK (Sum.elim index q))

/-- A coordinate product times the quartic potential reduces to one Wick sum per coefficient
tuple.

Informal proof: distribute the finite tuple sum in `potential` through the integral.  For each
tuple `q`, apply the multivariate-coordinate Wick theorem to the family indexed by
`Sum (Fin n) (Fin 4)`, with the external indices on the left and `q` on the right. -/
theorem integral_coordinateMonomial_mul_potential_eq_sum_wick
    {n : ℕ} (A : EvenCoupling ι 2) (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (index : Fin n → ι) :
    ∫ z, coordinateMonomial index z * A.potential z ∂multivariateGaussian 0 K =
      (((4 : ℕ).factorial : ℝ)⁻¹) *
        ∑ q : Fin 4 → ι, A.coeff q *
          wick (fun r s : Sum (Fin n) (Fin 4) ↦
            K (Sum.elim index q r) (Sum.elim index q s)) Finset.univ :=
  (integral_coordinateMonomial_mul_potential_eq_sum_integral A K index).trans (by
    simp [integral_coordinateMonomial_mul_quarticMonomial_eq_wick K hK index])

-- Isserlis' fourth-moment formula on four slots: the Wick sum of a symmetric covariance
-- `C : Fin 4 → Fin 4 → ℝ` is the sum over the three pairings `01|23`, `02|13`, `03|12`.
-- This is the `Fin 4` instance of the general recurrence `wick_erase` specialized to a
-- symmetric covariance.  It is generic in `C` so that it applies to `C r s = K (q r) (q s)`
-- for every quartic tuple `q` in the contraction proofs below.
private lemma wick_quartic_slots (C : Fin 4 → Fin 4 → ℝ) (hC : ∀ r s, C r s = C s r) :
    wick C Finset.univ = C 0 1 * C 2 3 + C 0 2 * C 1 3 + C 0 3 * C 1 2 := by
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  exact wick_four C hC (a := (0 : Fin 4)) (b := (1 : Fin 4))
    (c := (2 : Fin 4)) (d := (3 : Fin 4))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

omit [DecidableEq ι] in
/-- Pull a coefficient-weighted tuple sum back along a permutation of the quartic slots.

This packages total symmetry of `A` together with equivariance of finite sums under
`Equiv.arrowCongr`. -/
theorem coeff_sum_perm (A : EvenCoupling ι 2) (σ : Equiv.Perm (Fin 4))
    (g : (Fin 4 → ι) → ℝ) :
    (∑ q : Fin 4 → ι, A.coeff q * g (q ∘ σ)) = ∑ q : Fin 4 → ι, A.coeff q * g q := by
  simpa [A.coeff_perm, Equiv.arrowCongr, Equiv.symm_symm] using
    (Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl ι)) (fun q : Fin 4 → ι ↦ A.coeff q * g q))

omit [DecidableEq ι] in
/-- Every ordering of the four vertex legs gives the same two-point contraction. -/
theorem twoPointContraction_sum_perm (A : EvenCoupling ι 2)
    (K : Matrix ι ι ℝ) (i j : ι) (σ : Equiv.Perm (Fin 4)) :
    (∑ q : Fin 4 → ι, A.coeff q *
      (K i (q (σ 0)) * (K j (q (σ 1)) * K (q (σ 2)) (q (σ 3))))) =
        A.twoPointContraction K i j := by
  simpa [twoPointContraction, Function.comp_apply, mul_assoc] using
    coeff_sum_perm A σ
      (fun q : Fin 4 → ι ↦ K i (q 0) * (K j (q 1) * K (q 2) (q 3)))

omit [DecidableEq ι] in
/-- Permuting the four vertex legs does not change a four-point contraction.

Informal proof: apply `coeff_sum_perm` to the product of the four external-to-vertex covariance
factors. Total symmetry of `A.coeff` absorbs the permutation of the vertex tuple. -/
theorem fourPointContraction_sum_perm (A : EvenCoupling ι 2)
    (K : Matrix ι ι ℝ) (index : Fin 4 → ι) (σ : Equiv.Perm (Fin 4)) :
    (∑ q : Fin 4 → ι, A.coeff q * ∏ r : Fin 4, K (index r) (q (σ r))) =
      A.fourPointContraction K index := by
  exact coeff_sum_perm A σ (fun q : Fin 4 → ι ↦ ∏ r : Fin 4, K (index r) (q r))

omit [DecidableEq ι] in
/-- The quartic Wick sum collapses to three copies of the vacuum contraction.

Informal proof: for each ordered tuple `q`, Isserlis' fourth-moment formula gives the three pairings
`01|23`, `02|13`, and `03|12`.  The first sum is exactly `A.quarticContraction K`.  The other two
are reindexed by the transpositions of the four slots sending their pairings to `01|23`; the
coefficient tensor is invariant under all such permutations by `A.coeff_perm`. -/
theorem quartic_wick_sum_eq_three_quarticContraction
    (A : EvenCoupling ι 2) (K : Matrix ι ι ℝ) (hKsymm : ∀ i j, K i j = K j i) :
    (∑ q : Fin 4 → ι, A.coeff q *
      wick (fun r s : Fin 4 ↦ K (q r) (q s)) Finset.univ) =
        3 * A.quarticContraction K := by
  -- The second and third pairing sums are reindexed to the first by the transpositions
  -- `(1 2)` and `(1 3)` of the four slots, using `A.coeff_perm`.
  have hT2 :
      (∑ q : Fin 4 → ι, A.coeff q * (K (q 0) (q 2) * K (q 1) (q 3))) =
        (∑ q : Fin 4 → ι, A.coeff q * (K (q 0) (q 1) * K (q 2) (q 3))) := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have hσ : ∀ q : Fin 4 → ι,
        K (q (σ 0)) (q (σ 1)) * K (q (σ 2)) (q (σ 3)) =
          K (q 0) (q 2) * K (q 1) (q 3) := by
      intro q
      simp [σ, Equiv.swap_apply_of_ne_of_ne]
    simpa [hσ] using coeff_sum_perm A σ (fun q : Fin 4 → ι ↦ K (q 0) (q 1) * K (q 2) (q 3))
  have hT3 :
      (∑ q : Fin 4 → ι, A.coeff q * (K (q 0) (q 3) * K (q 1) (q 2))) =
        (∑ q : Fin 4 → ι, A.coeff q * (K (q 0) (q 1) * K (q 2) (q 3))) := by
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    have hσ : ∀ q : Fin 4 → ι,
        K (q (σ 0)) (q (σ 1)) * K (q (σ 2)) (q (σ 3)) =
          K (q 0) (q 3) * K (q 1) (q 2) := by
      intro q
      simp [σ, Equiv.swap_apply_of_ne_of_ne, hKsymm (q 2) (q 1)]
    simpa [hσ] using coeff_sum_perm A σ (fun q : Fin 4 → ι ↦ K (q 0) (q 1) * K (q 2) (q 3))
  calc
    (∑ q : Fin 4 → ι, A.coeff q *
        wick (fun r s : Fin 4 ↦ K (q r) (q s)) Finset.univ)
        = ∑ q : Fin 4 → ι, A.coeff q *
            (K (q 0) (q 1) * K (q 2) (q 3) + K (q 0) (q 2) * K (q 1) (q 3) +
              K (q 0) (q 3) * K (q 1) (q 2)) := by
            exact Finset.sum_congr rfl (fun q _hq => by
              rw [wick_quartic_slots (fun r s ↦ K (q r) (q s)) (fun r s ↦ hKsymm (q r) (q s))])
    _ = 3 * (∑ q : Fin 4 → ι, A.coeff q * (K (q 0) (q 1) * K (q 2) (q 3))) := by
            simp [Finset.sum_add_distrib, mul_add, hT2, hT3]
            ring
    _ = 3 * A.quarticContraction K := by
            simp [quarticContraction, mul_assoc]

/-! ## Gaussian moments of external legs and vertex legs

The integral `M[K, S, T, a, q]` is the Gaussian moment of the external legs `S`, with coordinates
`a`, and the vertex legs `T`, with coordinates `q`.  Integration by parts in one external leg joins
it with another external leg or with a vertex leg.  In a sum with a coefficient that is symmetric in
the vertex legs `T`, all choices of the vertex leg contribute the same.  Hence each external leg
costs one step, and the numerical factors are products of the numbers of free vertex legs. -/

local notation "M[" K ", " S ", " T ", " a ", " q "]" =>
  ∫ z : EuclideanSpace ℝ _, (∏ s ∈ S, z (a s)) * ∏ r ∈ T, z (q r) ∂multivariateGaussian 0 K

/-- With no external leg, the three pairings of the vertex legs give the vacuum contraction. -/
private lemma sum_coeff_mul_integral_vertex (A : EvenCoupling ι 2) {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) {α : Type*} (a : α → ι) :
    ∑ q, A.coeff q * M[K, ∅, Finset.univ, a, q] = 3 * A.quarticContraction K := by
  rw [← quartic_wick_sum_eq_three_quarticContraction A K fun i j => hK.isHermitian.apply j i]
  simp only [Finset.prod_empty, one_mul, ← integral_coordinateMonomial_eq_wick K hK,
    coordinateMonomial]

/-- One vertex leg is already joined to `i`.  The external leg `n` joins one of the three remaining
vertex legs, and the last two vertex legs join each other. -/
private lemma sum_coeff_mul_integral_one_external (A : EvenCoupling ι 2) {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) {α : Type*} (a : α → ι) (i : ι) (n : α) :
    ∑ q, A.coeff q * K i (q 0) * M[K, {n}, {1, 2, 3}, a, q] =
      3 * A.twoPointContraction K i (a n) := by
  classical
  have hc (r) (hr : r ∈ ({1, 2, 3} : Finset (Fin 4))) (q : Fin 4 → ι) :
      A.coeff (q ∘ Equiv.swap 1 r) * K i ((q ∘ Equiv.swap 1 r) 0) = A.coeff q * K i (q 0) := by
    have h0 : Equiv.swap 1 r 0 = 0 := by revert r; decide
    rw [Function.comp_apply, h0]
    exact congrArg (· * _) (A.coeff_perm _ q)
  have h := sum_mul_integral_insert_multivariateGaussian hK a (Finset.notMem_empty n)
    (show (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide)
    (fun q => A.coeff q * K i (q 0)) hc
  have hT : ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} := by decide
  simpa [hT, integral_mul_eval_multivariateGaussian hK, twoPointContraction] using h

/-- The external leg `m` joins `n`, or one of the four vertex legs. -/
private lemma sum_coeff_mul_integral_two_external (A : EvenCoupling ι 2) {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) {α : Type*} [DecidableEq α] (a : α → ι) {m n : α} (hmn : m ≠ n) :
    ∑ q, A.coeff q * M[K, {m, n}, Finset.univ, a, q] =
      3 * (K (a m) (a n) * A.quarticContraction K) +
        12 * A.twoPointContraction K (a m) (a n) := by
  have h := sum_mul_integral_insert_multivariateGaussian hK a (Finset.notMem_singleton.2 hmn)
    (Finset.mem_univ (0 : Fin 4)) A.coeff fun r _ q => A.coeff_perm _ q
  have hT : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  simp only [hT, Finset.sum_singleton, Finset.erase_singleton, sum_coeff_mul_integral_vertex A hK,
    sum_coeff_mul_integral_one_external A hK, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  push_cast
  ring

/-- The external leg `0` is already joined to the vertex leg `0`.  The external leg `1` joins `2`,
or `3`, or one of the three remaining vertex legs; in the last case the same argument applies to
`2`. -/
private lemma sum_coeff_mul_integral_three_external (A : EvenCoupling ι 2) {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (a : Fin 4 → ι) :
    ∑ q, A.coeff q * K (a 0) (q 0) * M[K, {1, 2, 3}, {1, 2, 3}, a, q] =
      3 * (K (a 1) (a 2) * A.twoPointContraction K (a 0) (a 3) +
        K (a 1) (a 3) * A.twoPointContraction K (a 0) (a 2) +
        K (a 2) (a 3) * A.twoPointContraction K (a 0) (a 1)) +
      6 * A.fourPointContraction K a := by
  have h₁ := sum_mul_integral_insert_multivariateGaussian hK a
    (show (1 : Fin 4) ∉ ({2, 3} : Finset _) by decide)
    (show (1 : Fin 4) ∈ ({1, 2, 3} : Finset (Fin 4)) by decide)
    (fun q => A.coeff q * K (a 0) (q 0)) fun r hr q => by
      have h0 : Equiv.swap 1 r 0 = 0 := by revert r; decide
      exact congrArg₂ (· * ·) (A.coeff_perm _ q) (by rw [Function.comp_apply, h0])
  have h₂ := sum_mul_integral_insert_multivariateGaussian hK a
    (show (2 : Fin 4) ∉ ({3} : Finset _) by decide)
    (show (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) by decide)
    (fun q => A.coeff q * K (a 0) (q 0) * K (a 1) (q 1)) fun r hr q => by
      have h0 : Equiv.swap 2 r 0 = 0 ∧ Equiv.swap 2 r 1 = 1 := by revert r; decide
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (A.coeff_perm _ q)
        (by rw [Function.comp_apply, h0.1])) (by rw [Function.comp_apply, h0.2])
  have hT₁ : ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} := by decide
  have hT₂ : ({2, 3} : Finset (Fin 4)).erase 2 = {3} := by decide
  have hT₃ : ({2, 3} : Finset (Fin 4)).erase 3 = {2} := by decide
  have hsum := Finset.sum_pair (f := fun s => K (a 1) (a s) * ∑ q, A.coeff q * K (a 0) (q 0) *
    M[K, ({2, 3} : Finset (Fin 4)).erase s, {1, 2, 3}, a, q]) (show (2 : Fin 4) ≠ 3 by decide)
  simp only [hT₂, hT₃, sum_coeff_mul_integral_one_external A hK] at hsum
  rw [hsum, hT₁, h₂] at h₁
  rw [h₁]
  simp only [Finset.sum_singleton, Finset.erase_singleton, hT₂, Finset.prod_empty, one_mul,
    Finset.prod_singleton, Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide),
    integral_mul_eval_multivariateGaussian hK, twoPointContraction, fourPointContraction,
    Fin.prod_univ_four, Finset.card_pair (show (2 : Fin 4) ≠ 3 by decide), mul_assoc,
    show ({1, 2, 3} : Finset (Fin 4)).card = 3 by decide]
  push_cast
  ring

/-- The external leg `0` joins one of the three other external legs, or one of the four vertex
legs. -/
private lemma sum_coeff_mul_integral_four_external (A : EvenCoupling ι 2) {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) (a : Fin 4 → ι) :
    ∑ q, A.coeff q * M[K, Finset.univ, Finset.univ, a, q] =
      3 * (K (a 0) (a 1) * K (a 2) (a 3) + K (a 0) (a 2) * K (a 1) (a 3) +
            K (a 0) (a 3) * K (a 1) (a 2)) * A.quarticContraction K +
        12 * (K (a 0) (a 1) * A.twoPointContraction K (a 2) (a 3) +
            K (a 0) (a 2) * A.twoPointContraction K (a 1) (a 3) +
            K (a 0) (a 3) * A.twoPointContraction K (a 1) (a 2) +
            K (a 1) (a 2) * A.twoPointContraction K (a 0) (a 3) +
            K (a 1) (a 3) * A.twoPointContraction K (a 0) (a 2) +
            K (a 2) (a 3) * A.twoPointContraction K (a 0) (a 1)) +
        24 * A.fourPointContraction K a := by
  have h := sum_mul_integral_insert_multivariateGaussian hK a
    (show (0 : Fin 4) ∉ ({1, 2, 3} : Finset _) by decide)
    (Finset.mem_univ (0 : Fin 4)) A.coeff fun r _ q => A.coeff_perm _ q
  have hT : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
  have hS₁ : ({1, 2, 3} : Finset (Fin 4)).erase 1 = {2, 3} := by decide
  have hS₂ : ({1, 2, 3} : Finset (Fin 4)).erase 2 = {1, 3} := by decide
  have hS₃ : ({1, 2, 3} : Finset (Fin 4)).erase 3 = {1, 2} := by decide
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), hT] at h
  simp only [hS₁, hS₂, hS₃,
    sum_coeff_mul_integral_two_external A hK a (show (2 : Fin 4) ≠ 3 by decide),
    sum_coeff_mul_integral_two_external A hK a (show (1 : Fin 4) ≠ 3 by decide),
    sum_coeff_mul_integral_two_external A hK a (show (1 : Fin 4) ≠ 2 by decide),
    sum_coeff_mul_integral_three_external A hK, Finset.card_univ, Fintype.card_fin] at h
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide] at h ⊢
  rw [h]
  push_cast
  ring

/-- Gaussian expectation of a symmetric quartic potential.

Informal proof: the three pairings of the four slots give the same sum by symmetry of `A`, so the
factor is `3 / 4! = 1 / 8`. -/
theorem integral_potential (A : EvenCoupling ι 2) (K : Matrix ι ι ℝ)
    (hK : K.PosSemidef) :
    ∫ z, A.potential z ∂multivariateGaussian 0 K =
      (1 / 8 : ℝ) * A.quarticContraction K := by
  have h := integral_coordinateMonomial_mul_potential_eq_sum_integral A K Fin.elim0
  have h₀ := sum_coeff_mul_integral_vertex A hK (Fin.elim0 (α := ι))
  simp only [Finset.prod_empty, one_mul] at h₀
  simp only [coordinateMonomial, Finset.univ_eq_empty, Finset.prod_empty, one_mul, h₀] at h
  rw [h]
  norm_num [Nat.factorial]
  ring

/-- Gaussian moment of two coordinates times a symmetric quartic potential.

Informal proof: the sixth-order pairings split equivariantly into three pairings where the two
external legs pair together and twelve where they pair to distinct quartic legs.  Symmetry of `A`
identifies each orbit, producing coefficients `3 / 4! = 1 / 8` and `12 / 4! = 1 / 2`. -/
theorem integral_coord_mul_potential (A : EvenCoupling ι 2) (K : Matrix ι ι ℝ)
    (hK : K.PosSemidef) (i j : ι) :
    ∫ z, z i * z j * A.potential z ∂multivariateGaussian 0 K =
      K i j * ((1 / 8 : ℝ) * A.quarticContraction K) +
        (1 / 2 : ℝ) * A.twoPointContraction K i j := by
  have h := integral_coordinateMonomial_mul_potential_eq_sum_integral A K ![i, j]
  have h₂ := sum_coeff_mul_integral_two_external A hK ![i, j] (show (0 : Fin 2) ≠ 1 by decide)
  rw [show ({0, 1} : Finset (Fin 2)) = Finset.univ by decide] at h₂
  simp only [coordinateMonomial] at h
  rw [h₂] at h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h]
  norm_num [Nat.factorial]
  ring

/-- Gaussian moment of four coordinates times the potential, retained as an eighth-order Wick
sum rather than a list of 105 terms.

Informal proof: this is `integral_coordinateMonomial_mul_potential_eq_sum_wick` at `n=4`.  Keeping
the result as a pairing sum is the reusable form from which orbit cancellations in the connected
four-point theorem are derived. -/
theorem integral_fourCoords_mul_potential (A : EvenCoupling ι 2)
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (index : Fin 4 → ι) :
    ∫ z, coordinateMonomial index z * A.potential z ∂multivariateGaussian 0 K =
      (((4 : ℕ).factorial : ℝ)⁻¹) *
        ∑ q : Fin 4 → ι, A.coeff q *
          wick (fun r s : Sum (Fin 4) (Fin 4) ↦
            K (Sum.elim index q r) (Sum.elim index q s)) Finset.univ :=
  integral_coordinateMonomial_mul_potential_eq_sum_wick A K hK index

/-- Fourth centered Gaussian coordinate moment, in the explicit three-pairing form.

This is the four-slot specialization of Isserlis' theorem already encoded in
`integral_coordinateMonomial_eq_wick`; the remaining step is the local pairing enumeration
`wick_quartic_slots`. -/
theorem integral_coordinateMonomial_four (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (index : Fin 4 → ι) :
    ∫ z, coordinateMonomial index z ∂multivariateGaussian 0 K =
      K (index 0) (index 1) * K (index 2) (index 3) +
        K (index 0) (index 2) * K (index 1) (index 3) +
          K (index 0) (index 3) * K (index 1) (index 2) := by
  rw [integral_coordinateMonomial_eq_wick K hK index]
  exact wick_quartic_slots (fun r s : Fin 4 ↦ K (index r) (index s))
    (fun r s ↦ hK.isHermitian.apply (index s) (index r))

/-- Gaussian moment of four coordinates times a symmetric quartic potential, in contracted form.

Informal proof: join the external legs one after the other.  Of the 105 pairings, `3 * 3 = 9` have
no edge between external legs and vertex legs, `6 * 12 = 72` have two such edges, and `4! = 24` have
four.  Division by `4!` gives the coefficients `1 / 8`, `1 / 2` and `1`.

Source: `docs/Renormalization.md`, equation `eq:full-four-point-intro`; Isserlis' theorem,
<https://doi.org/10.1093/biomet/12.1-2.134>. -/
theorem integral_fourCoords_mul_potential_closed (A : EvenCoupling ι 2)
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (index : Fin 4 → ι) :
    ∫ z, coordinateMonomial index z * A.potential z ∂multivariateGaussian 0 K =
      ((1 / 8 : ℝ) * A.quarticContraction K) *
        (K (index 0) (index 1) * K (index 2) (index 3) +
          K (index 0) (index 2) * K (index 1) (index 3) +
            K (index 0) (index 3) * K (index 1) (index 2)) +
        (1 / 2 : ℝ) *
          (K (index 0) (index 1) * A.twoPointContraction K (index 2) (index 3) +
            K (index 0) (index 2) * A.twoPointContraction K (index 1) (index 3) +
            K (index 0) (index 3) * A.twoPointContraction K (index 1) (index 2) +
            K (index 1) (index 2) * A.twoPointContraction K (index 0) (index 3) +
            K (index 1) (index 3) * A.twoPointContraction K (index 0) (index 2) +
            K (index 2) (index 3) * A.twoPointContraction K (index 0) (index 1)) +
          A.fourPointContraction K index := by
  have h := sum_coeff_mul_integral_four_external A hK index
  rw [integral_coordinateMonomial_mul_potential_eq_sum_integral]
  simp only [coordinateMonomial, h]
  norm_num [Nat.factorial]
  ring

/-- Covariance of a four-coordinate observable with a symmetric quartic potential.

Informal proof: expand the eighth Gaussian moment by Isserlis' theorem.  Its 105 pairings split
into three equivariant classes.  There are nine pairings with no external-to-vertex edge; these
are exactly the product of the four-point Gaussian moment and `integral_potential`, so they cancel
in `covarianceWith`.  There are 72 pairings with exactly two external-to-vertex edges: for each of
the six choices of an external pair, the remaining two external legs can be attached to ordered
distinct vertex legs in `4 * 3 = 12` ways.  After the `1 / 4!` symmetry factor these give the six
terms below with coefficient `1 / 2`.  The remaining `4! = 24` pairings biject all four external
legs with the vertex legs, giving `fourPointContraction` with coefficient one.  Reindexing each
orbit uses `coeff_sum_perm` and total symmetry of `A`; no list of 105 pairings is required.

This is the orbit calculation in `docs/Renormalization.md`, equation
`eq:full-four-point-intro`, and is an instance of Isserlis' formula
<https://doi.org/10.1093/biomet/12.1-2.134>. -/
theorem covarianceWith_coordinateMonomial_potential (A : EvenCoupling ι 2)
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (index : Fin 4 → ι) :
    covarianceWith (multivariateGaussian 0 K) (coordinateMonomial index) A.potential =
      (1 / 2 : ℝ) *
        (K (index 0) (index 1) * A.twoPointContraction K (index 2) (index 3) +
          K (index 0) (index 2) * A.twoPointContraction K (index 1) (index 3) +
          K (index 0) (index 3) * A.twoPointContraction K (index 1) (index 2) +
          K (index 1) (index 2) * A.twoPointContraction K (index 0) (index 3) +
          K (index 1) (index 3) * A.twoPointContraction K (index 0) (index 2) +
          K (index 2) (index 3) * A.twoPointContraction K (index 0) (index 1)) +
        A.fourPointContraction K index := by
  simp_rw [covarianceWith_def, smul_eq_mul, mul_comm (A.potential _)]
  rw [integral_fourCoords_mul_potential_closed A K hK, integral_potential A K hK,
    integral_coordinateMonomial_four K hK]
  ring

/-! ## First-order quartic response -/

/-- First-order relative partition-function formula with a quadratic right-hand remainder.

`hV2` is the second-moment hypothesis used by the generic remainder theorem.  No normalizability
hypothesis is needed: a nonnegative coupling already makes every tilt a probability measure.

Informal proof: apply `partitionFunction_sub_linear_isBigO` and rewrite `∫ V_A` using
`integral_potential`.  The coefficient is `3 / 4! = 1 / 8`, obtained from the pairing orbit rather
than a manual list. -/
theorem partitionFunction_isBigO (A : EvenCoupling ι 2) (K : Matrix ι ι ℝ)
    (hK : K.PosSemidef) (hA : ∀ z, 0 ≤ A.potential z)
    (hV2 : Integrable (fun z ↦ A.potential z ^ 2) (multivariateGaussian 0 K)) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ici 0))
      (fun ε ↦ mgf A.potential (multivariateGaussian 0 K) (-ε) -
        (1 - (ε / 8) * A.quarticContraction K))
      (fun ε : ℝ ↦ ε ^ 2) := by
  have hVnonneg : 0 ≤ A.potential := by
    intro z
    exact hA z
  -- The generic quadratic remainder of the partition function, with the linear term rewritten
  -- by `integral_potential`.
  have hbase : Asymptotics.IsBigO (nhdsWithin 0 (Set.Ici 0))
      (fun ε ↦ mgf A.potential (multivariateGaussian 0 K) (-ε) - 1 +
        ε * ∫ z, A.potential z ∂multivariateGaussian 0 K)
      (fun ε : ℝ ↦ ε ^ 2) :=
    partitionFunction_sub_linear_isBigO (μ := multivariateGaussian 0 K)
      (V := A.potential) hVnonneg A.continuous_potential.aestronglyMeasurable hV2
  have hint : (∫ z, A.potential z ∂multivariateGaussian 0 K) =
      (1 / 8 : ℝ) * A.quarticContraction K :=
    integral_potential A K hK
  -- `1 - (ε / 8) * C = 1 - ε * ∫ V`, so the displayed remainder is exactly the generic one.
  refine hbase.congr_left ?_
  intro ε
  rw [hint]
  ring

/-- First-order two-point function with a quadratic right-hand remainder.

The hypotheses state the exact second-moment integrability needed for the observable `z_i z_j`;
normalizability is automatic for a nonnegative coupling.

Informal proof: apply `integral_deform_sub_linear_isBigO` to `O(z)=z_i z_j`.  Substitute
`integral_coord_mul_potential` and `integral_potential`; the disconnected `K i j` term cancels in
the covariance, leaving the twelve-element pairing orbit and hence the coefficient `1 / 2`. -/
theorem twoPoint_isBigO (A : EvenCoupling ι 2) (K : Matrix ι ι ℝ)
    (hK : K.PosSemidef) (hA : ∀ z, 0 ≤ A.potential z) (i j : ι)
    (hV2 : Integrable (fun z ↦ A.potential z ^ 2) (multivariateGaussian 0 K))
    (hV2O : Integrable (fun z ↦ A.potential z ^ 2 * (z i * z j))
      (multivariateGaussian 0 K)) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ici 0))
      (fun ε ↦ (∫ z, z i * z j ∂deform (multivariateGaussian 0 K) A.potential ε) -
        (K i j - (ε / 2) * A.twoPointContraction K i j))
      (fun ε : ℝ ↦ ε ^ 2) := by
  have hO : Integrable (fun z : EuclideanSpace ℝ ι ↦ z i * z j) (multivariateGaussian 0 K) := by
    simpa [Fin.prod_univ_two] using integrable_finset_prod_gaussian_coordinate
      (μ := multivariateGaussian 0 K) (s := Finset.univ) (coord := ![i, j])
  have hcov : covarianceWith (multivariateGaussian 0 K) (fun z ↦ z i * z j) A.potential =
      (1 / 2 : ℝ) * A.twoPointContraction K i j := by
    simp_rw [covarianceWith_def, smul_eq_mul, mul_comm (A.potential _)]
    rw [integral_coord_mul_potential A K hK, integral_potential A K hK,
      integral_mul_eval_multivariateGaussian hK]
    ring
  refine (integral_deform_sub_linear_isBigO (O := fun z : EuclideanSpace ℝ ι ↦ z i * z j) hA
    A.continuous_potential.aestronglyMeasurable hO hV2 hV2O).congr_left fun ε ↦ ?_
  rw [hcov, integral_mul_eval_multivariateGaussian hK, smul_eq_mul]
  ring

/-- First-order connected four-point function with a quadratic right-hand remainder.

Nonnegativity of the coupling makes every right-hand deformation a probability measure.  The
hypotheses `hV2`, `hV2two`, and `hV2four` explicitly state the second-moment bounds needed for the
partition, all two-point subtractions, and the four-point observable.

Informal proof: expand the centered fourth cumulant with the generic low-order theorem, apply the
quadratic response theorem to the four-point and each two-point observable, and rewrite all Gaussian
moments by Wick.  Pairing orbits containing an internal or disconnected external pair cancel via
finite-sum equivalences.  The remaining orbit bijects the four external legs with the four coupling
legs; its cardinality is `4!`, cancelling the potential's symmetry factor. -/
theorem fourthCumulant_isBigO (A : EvenCoupling ι 2) (K : Matrix ι ι ℝ)
    (hK : K.PosSemidef) (hA : ∀ z, 0 ≤ A.potential z)
    (hV2 : Integrable (fun z ↦ A.potential z ^ 2) (multivariateGaussian 0 K))
    (index : Fin 4 → ι)
    (hV2two : ∀ r s : Fin 4,
      Integrable (fun z ↦ A.potential z ^ 2 * (z (index r) * z (index s)))
        (multivariateGaussian 0 K))
    (hV2four : Integrable
      (fun z ↦ A.potential z ^ 2 * coordinateMonomial index z)
      (multivariateGaussian 0 K)) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ici 0))
      (fun ε ↦ jointCumulant (deform (multivariateGaussian 0 K) A.potential ε)
        (fun r : Fin 4 ↦ fun z ↦ z (index r)) + ε * A.fourPointContraction K index)
      (fun ε : ℝ ↦ ε ^ 2) := by
  have hl : Tendsto (fun ε : ℝ ↦ ε) (𝓝[Set.Ici 0] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hO : Integrable (coordinateMonomial index) (multivariateGaussian 0 K) :=
    integrable_finset_prod_gaussian_coordinate (μ := multivariateGaussian 0 K) (s := Finset.univ)
      (coord := index)
  have hfour := integral_deform_sub_linear_isBigO hA A.continuous_potential.aestronglyMeasurable
    hO hV2 hV2four
  have hpair (r s : Fin 4) : Asymptotics.IsBigO (𝓝[Set.Ici 0] 0)
      (fun ε ↦ (∫ z, z (index r) * z (index s)
          ∂deform (multivariateGaussian 0 K) A.potential ε) -
        (K (index r) (index s) +
          ε * (-(1 / 2 : ℝ) * A.twoPointContraction K (index r) (index s))))
      (fun ε : ℝ ↦ ε ^ 2) :=
    (A.twoPoint_isBigO K hK hA (index r) (index s) hV2 (hV2two r s)).congr_left fun ε ↦ by ring
  refine (((hfour.sub (mul_sub_linear_isBigO hl (hpair 0 1) (hpair 2 3))).sub
    (mul_sub_linear_isBigO hl (hpair 0 2) (hpair 1 3))).sub
    (mul_sub_linear_isBigO hl (hpair 0 3) (hpair 1 2))).congr_left fun ε ↦ ?_
  rw [jointCumulant_four_of_centered _ fun r ↦ A.integral_coordinate_deform_eq_zero K ε (index r),
    covarianceWith_coordinateMonomial_potential A K hK, integral_coordinateMonomial_four K hK]
  simp only [coordinateMonomial, Fin.prod_univ_four, smul_eq_mul]
  ring

/-- The two-point function of the Gaussian law with covariance `K` deformed by `A` at coupling
`ε`. -/
local notation "twoPoint(" A ", " K ", " ε ", " i ", " j ")" =>
  ∫ z, z i * z j ∂deform (multivariateGaussian 0 K) (EvenCoupling.potential A) ε

/-- First-order formula for the full, rather than connected, four-point correlator.

The leading expression is written in terms of the deformed two-point functions, exactly as in the
source: the three disconnected products are retained, and the connected contraction is subtracted
at order `ε`.

Informal proof: use `jointCumulant_four_of_centered` to express the full four-point moment as the
connected fourth cumulant plus the three products of two-point functions.  Apply
`fourthCumulant_isBigO`; its `O(ε²)` remainder is unchanged.  Source: equation
`eq:full-four-point-intro` and its simplified display immediately before
`eq:single-variable-connected-four-point` in `docs/Renormalization.md`.
-/
theorem fullFourPoint_isBigO (A : EvenCoupling ι 2) (K : Matrix ι ι ℝ)
    (hK : K.PosSemidef) (hA : ∀ z, 0 ≤ A.potential z)
    (hV2 : Integrable (fun z ↦ A.potential z ^ 2) (multivariateGaussian 0 K))
    (index : Fin 4 → ι)
    (hV2two : ∀ r s : Fin 4,
      Integrable (fun z ↦ A.potential z ^ 2 * (z (index r) * z (index s)))
        (multivariateGaussian 0 K))
    (hV2four : Integrable
      (fun z ↦ A.potential z ^ 2 * coordinateMonomial index z)
      (multivariateGaussian 0 K)) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ici 0))
      (fun ε ↦ ∫ z, coordinateMonomial index z ∂deform (multivariateGaussian 0 K) A.potential ε -
        (twoPoint(A, K, ε, index 0, index 1) *
            twoPoint(A, K, ε, index 2, index 3) +
          twoPoint(A, K, ε, index 0, index 2) *
            twoPoint(A, K, ε, index 1, index 3) +
          twoPoint(A, K, ε, index 0, index 3) *
            twoPoint(A, K, ε, index 1, index 2) -
          ε * A.fourPointContraction K index))
      (fun ε : ℝ ↦ ε ^ 2) := by
  have hconnected := A.fourthCumulant_isBigO K hK hA hV2 index hV2two hV2four
  refine hconnected.congr_left ?_
  intro ε
  have hcenter : ∀ r : Fin 4,
      ∫ z, z (index r) ∂deform (multivariateGaussian 0 K) A.potential ε = 0 := by
    intro r
    exact A.integral_coordinate_deform_eq_zero K ε (index r)
  rw [jointCumulant_four_of_centered
    (μ := deform (multivariateGaussian 0 K) A.potential ε)
    (fun r : Fin 4 ↦ fun z ↦ z (index r)) hcenter]
  simp only [coordinateMonomial, Fin.prod_univ_four]
  ring

/-- One-dimensional specialization exhibiting quartic self-interaction.

Even though there are no distinct coordinates to couple, the two-point function is shifted from
its Gaussian value by the quartic contraction.

Informal proof: specialize `twoPoint_isBigO` to the unique coordinate `0 : Fin 1`.  Source: the
`n=1` self-interaction footnote following equation `eq:gaussian-statistical-independence-day` in
`docs/Renormalization.md`.
-/
theorem oneDimensional_selfInteraction_isBigO
    (A : EvenCoupling (Fin 1) 2) (K : Matrix (Fin 1) (Fin 1) ℝ)
    (hK : K.PosSemidef) (hA : ∀ z, 0 ≤ A.potential z)
    (hV2 : Integrable (fun z ↦ A.potential z ^ 2) (multivariateGaussian 0 K))
    (hV2O : Integrable (fun z ↦ A.potential z ^ 2 * (z 0 * z 0))
      (multivariateGaussian 0 K)) :
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ici 0))
      (fun ε ↦ ∫ z, z 0 * z 0 ∂deform (multivariateGaussian 0 K) A.potential ε -
        (K 0 0 - (ε / 2) * A.twoPointContraction K 0 0))
      (fun ε : ℝ ↦ ε ^ 2) :=
  A.twoPoint_isBigO K hK hA 0 0 hV2 hV2O

end EvenCoupling

end Renormalization

end

end
