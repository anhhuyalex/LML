/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianCentralMoments
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import LeanMachineLearning.Optimization.Renormalization.Cumulant
public import LeanMachineLearning.Optimization.Renormalization.PairingWick
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import TauCeti.Probability.Distributions.Gaussian.MixedMoments
public import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Wick calculus for Gaussian measures

This file uses the canonical pairing sums of `PairingWick.lean` and states scalar,
coordinate-free, and coordinate Wick formulae.  The coordinate-free theorem is primary; the
multivariate-coordinate theorem and the sixth-moment theorem are direct specializations.

Wick's theorem follows by induction from Gaussian integration by parts.

References:

* L. Isserlis, *On a Formula for the Product-Moment Coefficient of any Order of a Normal Frequency
  Distribution in any Number of Variables*: <https://doi.org/10.1093/biomet/12.1-2.134>.
* Mathlib's Gaussian MGF and `IsGaussian` API:
  see `Mathlib/Probability/Distributions/Gaussian`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal MatrixOrder

namespace Renormalization

variable {ι : Type*} [DecidableEq ι]

/-- Odd moments of a centered real Gaussian vanish.

This is Tau Ceti's `TauCeti.Probability.integral_sub_pow_two_mul_add_one_gaussianReal` at mean
`0`. -/
theorem integral_pow_gaussianReal_odd (v : ℝ≥0) (m : ℕ) :
    ∫ x, x ^ (2 * m + 1) ∂gaussianReal 0 v = 0 := by
  simpa using TauCeti.Probability.integral_sub_pow_two_mul_add_one_gaussianReal 0 v m

/-- Exact even moments of a centered real Gaussian.

Tau Ceti gives `𝔼 g^(2m) = v^m (2m - 1)‼`
(`TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal`), and
`(2m - 1)‼ = (2m)! / (2^m m!)`. -/
theorem integral_pow_gaussianReal_even (v : ℝ≥0) (m : ℕ) :
    ∫ x, x ^ (2 * m) ∂gaussianReal 0 v =
      ((2 * m).factorial : ℝ) / ((2 : ℝ) ^ m * (m.factorial : ℝ)) * (v : ℝ) ^ m := by
  simpa using integral_sub_pow_two_mul_gaussianReal_eq_factorial_div 0 v m

/-! ## Coordinate-free Wick theorem -/

namespace IsGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gaussian integration by parts for a product of centered continuous linear observables:
`∫ (L₀ - 𝔼 L₀) ∏ (Lᵢ - 𝔼 Lᵢ) = ∑ⱼ cov(L₀, Lⱼ) ∫ ∏_{i ≠ j} (Lᵢ - 𝔼 Lᵢ)`.

The centered observables form a Gaussian vector, so this is
`ProbabilityTheory.integral_mul_prod_eq_sum_integral_prod_erase`.  Tau Ceti has the same statement
for real and complex observables as
`ProbabilityTheory.IsGaussian.integral_sub_clm_mul_prod_sub_clm`. -/
theorem integral_mul_prod_centered_dual_eq_sum (μ : Measure E) [ProbabilityTheory.IsGaussian μ]
    (L₀ : StrongDual ℝ E) (s : Finset ι) (L : ι → StrongDual ℝ E) :
    ∫ x, (L₀ x - μ[L₀]) * ∏ i ∈ s, (L i x - μ[L i]) ∂μ =
      ∑ j ∈ s, cov[L₀, L j; μ] * ∫ x, ∏ i ∈ s.erase j, (L i x - μ[L i]) ∂μ := by
  let Λ : E →L[ℝ] (Unit ⊕ s → ℝ) :=
    ContinuousLinearMap.pi (Sum.elim (fun _ ↦ L₀) fun i : s ↦ L i)
  have hG : HasGaussianLaw (fun x t ↦ Sum.elim (fun (_ : Unit) x ↦ L₀ x - μ[L₀])
      (fun (i : s) x ↦ L i x - μ[L i]) t x) μ := by
    have hvec : (fun x t ↦ Sum.elim (fun (_ : Unit) x ↦ L₀ x - μ[L₀])
        (fun (i : s) x ↦ L i x - μ[L i]) t x) = (· - fun t ↦ ∫ y, Λ y t ∂μ) ∘ Λ := by
      ext x (t | t) <;> simp [Λ]
    have hgauss : IsGaussian (μ.map ((· - fun t ↦ ∫ y, Λ y t ∂μ) ∘ Λ)) := by
      rw [← Measure.map_map (by fun_prop) Λ.measurable]
      infer_instance
    rw [hvec]
    exact hgauss.hasGaussianLaw (by fun_prop)
  have hint (A : StrongDual ℝ E) : ∫ x, (A x - μ[A]) ∂μ = 0 := by
    simpa only [average_eq_integral] using integral_sub_average μ A
  have herase (j : s) (x : E) : ∏ i ∈ Finset.univ.erase j, (L i x - μ[L i]) =
      ∏ i ∈ s.erase j, (L i x - μ[L i]) := by
    refine (Finset.prod_map (Finset.univ.erase j) (Function.Embedding.subtype (· ∈ s))
      fun i ↦ L i x - μ[L i]).symm.trans (Finset.prod_congr ?_ fun _ _ ↦ rfl)
    ext i
    simp [and_comm]
  have h := integral_mul_prod_eq_sum_integral_prod_erase hG (hint L₀)
  simp only [herase, fun x ↦ Finset.prod_coe_sort s fun i ↦ L i x - μ[L i]] at h
  exact h.trans (Finset.sum_coe_sort s fun j ↦ cov[L₀, L j; μ] *
    ∫ x, ∏ i ∈ s.erase j, (L i x - μ[L i]) ∂μ)

/-- Coordinate-free Wick theorem on a finite set of positions: the block moments of centered
continuous linear observables of a Gaussian measure are the Wick sums of their covariances.

Informal proof: induction on the set.  Remove one position `a`.  The Gaussian integration by parts
formula `integral_mul_prod_centered_dual_eq_sum` pairs `a` with each remaining position `b`, and
`wick_erase` is the same recurrence for the Wick sum. -/
theorem blockMoment_centered_dual_eq_wick (μ : Measure E) [ProbabilityTheory.IsGaussian μ]
    (L : ι → StrongDual ℝ E) :
    blockMoment μ (fun i x ↦ L i x - μ[L i]) = wick fun i j ↦ cov[L i, L j; μ] := by
  funext s
  induction s using Finset.strongInduction with
  | H s ih =>
    obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
    · rw [blockMoment_empty, wick_empty]
    · rw [wick_erase _ (fun i j ↦ covariance_comm _ _) s ha, blockMoment_def]
      simp only [← Finset.mul_prod_erase s _ ha]
      rw [integral_mul_prod_centered_dual_eq_sum μ (L a) (s.erase a) L]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [← ih _ ((Finset.erase_ssubset hb).trans (Finset.erase_ssubset ha))]
      rfl

/-- Coordinate-free Wick theorem for centered continuous linear observables: the joint moment is
the sum over all pairings of the products of the covariances.  This is
`blockMoment_centered_dual_eq_wick` for the set of all positions.  Tau Ceti states the theorem with
a sum over perfect matchings as
`ProbabilityTheory.IsGaussian.integral_prod_sub_dual_eq_sum_perfectMatching`. -/
theorem integral_prod_centered_dual_eq_wick (μ : Measure E) [ProbabilityTheory.IsGaussian μ]
    [Fintype ι] (L : ι → StrongDual ℝ E) :
    jointMoment μ (fun i x ↦ L i x - μ[L i]) =
      wick (fun i j ↦ cov[L i, L j; μ]) Finset.univ :=
  congrFun (blockMoment_centered_dual_eq_wick μ L) Finset.univ

end IsGaussian

/-! ## Cumulants of laws with a quadratic cumulant generating function -/

/-- Exponential moments of every scalar linear combination give finite joint moments for every
matrix of linear combinations.

Informal proof.  For each row `r`, scaling that row by an arbitrary real `t` shows that the
exponential-integrability interval of `∑ j, A r j * Z j` is all of `ℝ`.  Mathlib's
`memLp_of_mem_interior_integrableExpSet` therefore puts that row in every finite `L^p`.  For a
nonempty block `B`, put each factor in `L^{|B|}` and apply finite Hölder; the resulting product is
in `L¹`.  The empty product is the integrable constant one.

References: Mathlib, `Probability.Moments.IntegrableExpMul`,
<https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/Moments/IntegrableExpMul.html>;
and Terence Tao, *An Introduction to Measure Theory*, §1.11 (Hölder's inequality),
<https://terrytao.files.wordpress.com/2011/01/measure-book1.pdf>. -/
lemma hasFiniteJointMoments_sum_mul_of_integrable_exp {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Fintype κ] (ν : Measure Ω) [IsFiniteMeasure ν]
    (Z : κ → Ω → ℝ)
    (h_exp_integrable : ∀ a : κ → ℝ,
      Integrable (fun ω ↦ Real.exp (∑ j : κ, a j * Z j ω)) ν)
    (A : ι → κ → ℝ) :
    HasFiniteJointMoments ν fun i ω ↦ ∑ j, A i j * Z j ω := by
  intro B
  by_cases hB : B.Nonempty
  · have hrow_memLp : ∀ r ∈ B,
        MemLp (fun ω ↦ ∑ j, A r j * Z j ω) (((B.card : ℕ) : ℝ≥0∞)) ν := by
      intro r _hr
      have hset : integrableExpSet (fun ω ↦ ∑ j, A r j * Z j ω) ν = Set.univ := by
        ext t
        simp only [Set.mem_univ, iff_true]
        change Integrable
          (fun ω ↦ Real.exp (t * ∑ j, A r j * Z j ω)) ν
        have heq :
            (fun ω ↦ Real.exp (t * ∑ j, A r j * Z j ω)) =
              (fun ω ↦ Real.exp (∑ j : κ, (t * A r j) * Z j ω)) := by
          funext ω
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _hj
          ring
        rw [heq]
        exact h_exp_integrable (fun j ↦ t * A r j)
      have hzero : 0 ∈ interior (integrableExpSet (fun ω ↦ ∑ j, A r j * Z j ω) ν) := by
        rw [hset]
        simp
      simpa using
        (ProbabilityTheory.memLp_of_mem_interior_integrableExpSet hzero (B.card : ℝ≥0))
    have hprod :
        MemLp (fun ω ↦ ∏ r ∈ B, ∑ j, A r j * Z j ω)
          ((∑ r ∈ B, (((B.card : ℕ) : ℝ≥0∞))⁻¹)⁻¹) ν := by
      convert
        (MeasureTheory.MemLp.prod
          (μ := ν) (f := fun r ω ↦ ∑ j, A r j * Z j ω)
          (p := fun _ : ι ↦ (((B.card : ℕ) : ℝ≥0∞))) (s := B) hrow_memLp) using 1
      ext ω
      simp
    have hexponent :
        ((∑ r ∈ B, (((B.card : ℕ) : ℝ≥0∞))⁻¹)⁻¹) = (1 : ℝ≥0∞) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_ne_zero : B.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr hB)
      have hzero : (((B.card : ℕ) : ℝ≥0∞) ≠ 0) := by
        norm_num [hcard_ne_zero]
      have htop : (((B.card : ℕ) : ℝ≥0∞) ≠ ∞) := ENNReal.natCast_ne_top _
      rw [ENNReal.mul_inv_cancel hzero htop]
      simp
    exact (hexponent ▸ hprod :
      MemLp (fun ω ↦ ∏ r ∈ B, ∑ j, A r j * Z j ω) 1 ν).integrable
        (by norm_num)
  · have hB_empty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
    simp [hB_empty]

/-- A repeated-variable joint cumulant of order at least three vanishes when its scalar CGF is a
quadratic monomial.

This is the one-dimensional analytic part of the multivariate argument.  The local theorem
`cumulant_eq_jointCumulant` identifies the derivative definition with the partition definition;
Mathlib's `iteratedDeriv_fun_pow_zero` then evaluates the derivative of `t²`. -/
lemma jointCumulant_const_eq_zero_of_cgf_eq_quadratic {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (X : Ω → ℝ) (q : ℝ)
    (hmgf : 0 ∈ interior (integrableExpSet X ν))
    (hcgf : cgf X ν = fun t ↦ q * t ^ 2)
    (hcard : 3 ≤ Fintype.card ι) :
    jointCumulant ν (fun _ : ι ↦ X) = 0 := by
  let n := Fintype.card ι
  have hn_two : n ≠ 2 := by omega
  have hfin : jointCumulant ν (fun _ : Fin n ↦ X) = 0 := by
    rw [← cumulant_eq_jointCumulant X n hmgf]
    change iteratedDeriv n (cgf X ν) 0 = 0
    rw [hcgf]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    simp [hn_two]
  let e : ι ≃ Fin n := Fintype.equivFin ι
  have hperm := jointCumulant_perm (μ := ν) e (fun _ : ι ↦ X)
  rw [← hperm]
  exact hfin

/-- Full-family analytic coefficient extraction for a quadratic joint CGF.

If the exponential defining the joint MGF is integrable for every coefficient vector and the
logarithm of that MGF is a quadratic polynomial, then the full joint cumulant vanishes in degree at
least three.  This is the analytic core of the block theorem below; separating it from block
restriction keeps the finite-index bookkeeping reusable.

Informal proof.  Fix a coefficient vector `a` and put `Xₐ = ∑ i, a i Zᵢ`.  The assumed identity
along the line `t ↦ t a` says that the scalar CGF of `Xₐ` is `q(a) t²`, so its derivative of every
order at least three is zero.  The scalar moment--cumulant bridge identifies that derivative with
the joint cumulant of repeated copies of `Xₐ`.  Joint cumulants are symmetric multilinear forms
when the needed moments exist; the polarization identity therefore recovers the mixed cumulant
from these zero diagonal values.  Global exponential integrability supplies all required finite
moments by finite Hölder.

References: Scholarpedia, *Cumulants*, <http://www.scholarpedia.org/article/Cumulants>; Statlect,
*Cumulant generating function*,
<https://www.statlect.com/fundamentals-of-probability/cumulant-generating-function>; and Mathlib's
one-variable analytic MGF implementation,
<https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Probability/Moments/MGFAnalytic.lean>.
The polarization step is Theorem 1 of Erik G. F. Thomas,
<https://arxiv.org/abs/1309.1275>. -/
lemma jointCumulant_eq_zero_of_log_mgf_quadratic {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] (ν : Measure Ω)
    [IsProbabilityMeasure ν] (Z : ι → Ω → ℝ)
    (h_exp_integrable : ∀ a : ι → ℝ,
      Integrable (fun ω ↦ Real.exp (∑ k : ι, a k * Z k ω)) ν)
    (h_log_mgf :
      (fun a : ι → ℝ ↦
          Real.log (ProbabilityTheory.mgf
            (fun ω ↦ ∑ k : ι, a k * Z k ω) ν 1)) =
        (fun a : ι → ℝ ↦
          (∑ i : ι, ∑ j : ι, a i * a j * covariance (Z i) (Z j) ν) / 2))
    (hcard : 3 ≤ Fintype.card ι) :
    jointCumulant ν Z = 0 := by
  apply jointCumulant_eq_zero_of_diagonal_linearCombination Z
  · intro A
    exact hasFiniteJointMoments_sum_mul_of_integrable_exp ν Z
      h_exp_integrable A
  · intro a
    let X : Ω → ℝ := fun ω ↦ ∑ j : ι, a j * Z j ω
    have hscale (t : ℝ) (ω : Ω) : t * X ω = ∑ j : ι, (t * a j) * Z j ω := by
      simp only [X, Finset.mul_sum, mul_assoc]
    have hset : integrableExpSet X ν = Set.univ := Set.eq_univ_of_forall fun t ↦ by
      change Integrable (fun ω ↦ Real.exp (t * X ω)) ν
      simpa only [hscale] using h_exp_integrable fun j ↦ t * a j
    let q : ℝ := (∑ i : ι, ∑ j : ι, a i * a j * covariance (Z i) (Z j) ν) / 2
    have hcgf : cgf X ν = fun t ↦ q * t ^ 2 := by
      funext t
      have hlog := congrFun h_log_mgf fun j ↦ t * a j
      simp only [mgf, one_mul] at hlog
      simp only [cgf, mgf, hscale, hlog, q, div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact jointCumulant_const_eq_zero_of_cgf_eq_quadratic ν X q (by simp [hset]) hcgf hcard

/-! ## Cumulants of Wick sums and of translated families -/

/-- The partition transform of a block weight that vanishes off two-element blocks is exactly the
pairing sum of that weight: a partition with a block of cardinality different from two has a zero
factor in its block product. -/
private lemma partitionTransform_card_two_eq_pairingSum {α : Type*} [DecidableEq α]
    (K : Finset α → ℝ) (s : Finset α) :
    Finpartition.partitionTransform (fun B : Finset α ↦ if B.card = 2 then K B else 0) s =
      Finpartition.pairingSum K s := by
  rw [Finpartition.partitionTransform, Finpartition.pairingSum_eq_sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  split_ifs with hP
  · exact Finset.prod_congr rfl fun B hB ↦ ite_eq_left (hP B hB)
  · push Not at hP
    obtain ⟨B, hB, hcard⟩ := hP
    exact Finset.prod_eq_zero hB (ite_eq_right hcard)

/-- Cumulants of a Wick-moment sequence vanish in orders other than two.
Informal proof:
If the moments of a sequence of variables are given by `wick C s` for some covariance `C`,
then by the moment-cumulant relation and Möbius inversion, the cumulants are the connected
components of the moments. Since `wick C` is a sum over pairings (blocks of size 2),
the only non-zero connected component of size `n` occurs when `n = 2` and the partition
is just a single pair.
For `n ≠ 2`, the cumulant must be zero.
Formally: the Wick sum is the partition transform of the block weight that vanishes off
two-element blocks (`partitionTransform_card_two_eq_pairingSum`).  By the Möbius inversion
`Finpartition.cumulantTransform_partitionTransform`, the cumulant transform of this partition
transform recovers that block weight, which vanishes at `s` because `s.card ≠ 2`.
(Source: Cumulant, Wikipedia, https://en.wikipedia.org/wiki/Cumulant#Joint_cumulants) -/
theorem cumulantTransform_wick_eq_zero (C : ι → ι → ℝ)
    {s : Finset ι} (hs : s.card ≠ 2) :
    Finpartition.cumulantTransform (wick C) s = 0 := by
  let K : Finset ι → ℝ := pairWeight C
  have h_wick_partition :
      Finpartition.partitionTransform (fun B : Finset ι ↦ if B.card = 2 then K B else 0) =
        wick C := by
    funext t
    simpa [K, wick] using (partitionTransform_card_two_eq_pairingSum K t)
  have hf0 : (fun B : Finset ι ↦ if B.card = 2 then K B else 0) ∅ = 0 := by
    simp
  have h_inv := Finpartition.cumulantTransform_partitionTransform
    (R := ℝ) (fun B : Finset ι ↦ if B.card = 2 then K B else 0) hf0
  rw [h_wick_partition] at h_inv
  rw [h_inv]
  simp [hs]

/-- Adding constants to all coordinates preserves finite joint moments.

This is the integrability half of translation invariance: every finite product of the translated
observables expands by `Finset.prod_add` into a finite sum of constant multiples of finite
products of the original observables, and each summand is integrable by `hX`. -/
private lemma hasFiniteJointMoments_add_const {ι : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ι → Ω → ℝ) (d : ι → ℝ) (hX : HasFiniteJointMoments μ X) :
    HasFiniteJointMoments μ (fun j x ↦ X j x + d j) := by
  classical
  intro B
  change Integrable (fun ω => ∏ j ∈ B, (X j ω + d j)) μ
  have h_expand : (fun ω : Ω => ∏ j ∈ B, (X j ω + d j)) =
      (fun ω : Ω => ∑ T ∈ B.powerset, (∏ j ∈ T, d j) * (∏ j ∈ B \ T, X j ω)) := by
    funext ω
    simpa [add_comm] using Finset.prod_add (fun j => d j) (fun j => X j ω) B
  rw [h_expand]
  exact MeasureTheory.integrable_finsetSum B.powerset
    (fun T _hT => (hX (B \ T)).const_mul (∏ j ∈ T, d j))

/-- Block moments of a family in which one coordinate is replaced by a constant: the constant
factors out of the blocks that contain this coordinate. -/
private lemma blockMoment_update_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : ι → Ω → ℝ) (i : ι) (c : ℝ) (s : Finset ι) :
    blockMoment μ (Function.update Y i fun _ ↦ c) s =
      if i ∈ s then c * blockMoment μ Y (s.erase i) else blockMoment μ Y s := by
  split_ifs with hi
  · rw [blockMoment_def, blockMoment_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [← Finset.mul_prod_erase s _ hi, Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  · exact blockMoment_update_not_mem Y i _ s hi

-- Replacing one coordinate by a constant preserves finite joint moments: on blocks containing
-- the coordinate the product acquires a constant factor, and elsewhere it is unchanged.
private lemma hasFiniteJointMoments_update_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : ι → Ω → ℝ) (i : ι) (c : ℝ) (hY : HasFiniteJointMoments μ Y) :
    HasFiniteJointMoments μ (Function.update Y i (fun _ ↦ c)) := by
  intro s
  by_cases hi : i ∈ s
  · refine ((hY (s.erase i)).const_mul c).congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [← Finset.mul_prod_erase s _ hi, Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  · refine (hY s).congr (ae_of_all _ fun ω ↦ Finset.prod_congr rfl fun j hj ↦ ?_)
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

/-- A family with one constant coordinate has zero cumulant transform on a carrier of
cardinality at least two.

The block-moment sequence of such a family factors over the singleton `{i}` and its complement,
so `cumulantTransform_eq_zero_of_split` forces the cumulant transform on `univ` to vanish. -/
private lemma cumulantTransform_const_coordinate_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]
    (hs : 1 < Fintype.card ι) (Y : ι → Ω → ℝ) (i : ι) (c : ℝ) :
    Finpartition.cumulantTransform (blockMoment μ (Function.update Y i (fun _ ↦ c)))
      (Finset.univ : Finset ι) = 0 := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 hs
  obtain ⟨j, hj⟩ := exists_ne i
  refine cumulantTransform_eq_zero_of_split _ {i} (Finset.singleton_nonempty i)
    ⟨j, by simpa using hj⟩ fun s ↦ ?_
  by_cases hi : i ∈ s
  · simp [blockMoment_update_const, hi, blockMoment_empty, Finset.sdiff_singleton_eq_erase]
  · simp [hi, blockMoment_empty, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem]

/-- Adding constants to random variables only affects their first cumulant.

The finite-moment hypothesis is necessary: the version without it is false for Lean's total
Bochner integral convention, since non-integrable block moments are assigned value `0` and the
usual finite-sum expansion of translated moments can fail.

Informal proof: add the constants one coordinate at a time.  By additivity in this coordinate the
cumulant changes by the cumulant of a family with a constant coordinate, which vanishes in order
at least two. -/
theorem jointCumulant_add_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι]
    (hs : 1 < Fintype.card ι) (X : ι → Ω → ℝ) (c : ι → ℝ)
    (hX : HasFiniteJointMoments μ X) :
    jointCumulant μ (fun i x ↦ X i x + c i) = jointCumulant μ X := by
  have hstep (Y : ι → Ω → ℝ) (hY : HasFiniteJointMoments μ Y) (i : ι) :
      jointCumulant μ (Function.update Y i (Y i + fun _ ↦ c i)) = jointCumulant μ Y := by
    rw [jointCumulant_add Y i _ hY (hasFiniteJointMoments_update_const Y i (c i) hY)]
    exact add_eq_left.2 (cumulantTransform_const_coordinate_eq_zero hs Y i (c i))
  have hmain (S : Finset ι) :
      jointCumulant μ (fun j x ↦ X j x + if j ∈ S then c j else 0) = jointCumulant μ X := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      refine Eq.trans ?_ ((hstep _
        (hasFiniteJointMoments_add_const X (fun j ↦ if j ∈ S then c j else 0) hX) i).trans ih)
      congr 1
      funext j x
      obtain rfl | hji := eq_or_ne j i <;> simp [*]
  simpa using hmain Finset.univ

namespace IsGaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Subtracting the means does not change the joint cumulants of order at least two of Gaussian
linear observables. -/
private lemma jointCumulant_centered_dual (μ : Measure E) [ProbabilityTheory.IsGaussian μ]
    [Fintype ι] (hι : 1 < Fintype.card ι) (L : ι → StrongDual ℝ E) :
    jointCumulant μ (fun i x ↦ L i x - μ[L i]) = jointCumulant μ fun i ↦ ⇑(L i) := by
  simpa only [sub_eq_add_neg] using jointCumulant_add_const hι (fun i ↦ ⇑(L i)) (fun i ↦ -μ[L i])
    fun B ↦ by simpa using ProbabilityTheory.IsGaussian.integrable_prod_clm μ B L 0

/-- The centered second joint cumulant of Gaussian linear observables is their covariance. -/
theorem jointCumulant_two_centered_dual (μ : Measure E) [ProbabilityTheory.IsGaussian μ]
    (L : Fin 2 → StrongDual ℝ E) :
    jointCumulant μ (fun i x ↦ L i x - μ[L i]) = cov[L 0, L 1; μ] := by
  rw [jointCumulant_centered_dual μ (by simp) L]
  exact jointCumulant_two_eq_covariance _ (IsGaussian.memLp_dual μ (L 0) 2 (by simp))
    (IsGaussian.memLp_dual μ (L 1) 2 (by simp))

/-- Centered Gaussian cumulants vanish in every order other than two.

Informal proof: by the coordinate-free Wick theorem the block moments are Wick sums, and Möbius
inversion recovers from them the block weight, which vanishes off two-element blocks
(`cumulantTransform_wick_eq_zero`). -/
theorem jointCumulant_centered_dual_eq_zero (μ : Measure E)
    [ProbabilityTheory.IsGaussian μ] [Fintype ι] (hn : Fintype.card ι ≠ 2)
    (L : ι → StrongDual ℝ E) :
    jointCumulant μ (fun i x ↦ L i x - μ[L i]) = 0 := by
  dsimp only [jointCumulant, blockCumulant]
  rw [blockMoment_centered_dual_eq_wick]
  exact cumulantTransform_wick_eq_zero _ (by simpa using hn)

/-- Noncentered Gaussian linear observables have no cumulants above order two.

Informal proof: subtracting the means changes only the first cumulant, and the centered cumulants
vanish by the previous theorem. -/
theorem jointCumulant_dual_eq_zero (μ : Measure E) [ProbabilityTheory.IsGaussian μ]
    [Fintype ι] (hn : 2 < Fintype.card ι) (L : ι → StrongDual ℝ E) :
    jointCumulant μ (fun i x ↦ L i x) = 0 := by
  rw [← jointCumulant_centered_dual_eq_zero μ hn.ne' L]
  exact (jointCumulant_centered_dual μ (by omega) L).symm

end IsGaussian

/-! ## Multivariate Gaussian coordinates -/

/-- A centered multivariate Gaussian is invariant under global negation. -/
instance instIsNegInvariantMultivariateGaussianZero
    {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) :
    Measure.IsNegInvariant (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) :=
  ⟨IsGaussian.map_neg_eq_self _ (by rw [integral_id_multivariateGaussian])⟩

/-- Finite products of coordinate projections are integrable under any Gaussian measure. -/
theorem integrable_finset_prod_gaussian_coordinate
    {ι : Type*} [Finite ι] (μ : Measure (EuclideanSpace ℝ ι))
    [ProbabilityTheory.IsGaussian μ] {α : Type*} (s : Finset α) (coord : α → ι) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦ ∏ a ∈ s, z (coord a)) μ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simpa using IsGaussian.integrable_prod_clm μ s
    (fun a ↦ (EuclideanSpace.proj (coord a) : StrongDual ℝ (EuclideanSpace ℝ ι))) 0

/-- Wick theorem for repeated coordinates of a multivariate Gaussian, with positions indexed by any
finite type `α`.  This is the coordinate-free theorem
`IsGaussian.integral_prod_centered_dual_eq_wick` for coordinate projections, whose covariances are
the entries of `S`. -/
theorem integral_prod_multivariateGaussian_centered_eq_wick
    {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    (m : EuclideanSpace ℝ κ) (S : Matrix κ κ ℝ) (hS : S.PosSemidef)
    (index : α → κ) :
    jointMoment (multivariateGaussian m S)
        (fun r z ↦ z (index r) - m (index r)) =
      wick (fun r q ↦ S (index r) (index q)) Finset.univ := by
  have h := IsGaussian.integral_prod_centered_dual_eq_wick (multivariateGaussian m S)
    fun r ↦ (EuclideanSpace.proj (index r) : StrongDual ℝ (EuclideanSpace ℝ κ))
  simp_rw [IsGaussian.integral_dual, integral_id_multivariateGaussian] at h
  simpa only [EuclideanSpace.coe_proj, covariance_eval_multivariateGaussian hS] using h

/-- Gaussian integration by parts for coordinates of a centered multivariate Gaussian:
`𝔼[zᵢ ∏_{r ∈ s} z_{a r}] = ∑_{r ∈ s} K i (a r) 𝔼[∏_{t ∈ s, t ≠ r} z_{a t}]`. -/
theorem integral_coord_mul_prod_multivariateGaussian {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (i : ι) (s : Finset α) (a : α → ι) :
    ∫ z, z i * ∏ r ∈ s, z (a r) ∂multivariateGaussian 0 K =
      ∑ r ∈ s, K i (a r) * ∫ z, ∏ t ∈ s.erase r, z (a t) ∂multivariateGaussian 0 K := by
  have h := IsGaussian.integral_mul_prod_centered_dual_eq_sum (multivariateGaussian 0 K)
    (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ ι)) s
    fun r ↦ (EuclideanSpace.proj (a r) : StrongDual ℝ (EuclideanSpace ℝ ι))
  simp_rw [IsGaussian.integral_dual, integral_id_multivariateGaussian, map_zero, sub_zero] at h
  simpa only [EuclideanSpace.coe_proj, covariance_eval_multivariateGaussian hK] using h

/-- `M[K, S, T, a, q]` is the moment of the coordinates `a s`, for `s ∈ S`, and `q r`, for `r ∈ T`,
under the centered Gaussian law with covariance `K`. -/
local notation "M[" K ", " S ", " T ", " a ", " q "]" =>
  ∫ z : EuclideanSpace ℝ _, (∏ s ∈ S, z (a s)) * ∏ r ∈ T, z (q r) ∂multivariateGaussian 0 K

/-- Integration by parts in a sum over index tuples `q`, with a weight `c` that is symmetric under
the exchanges of `t` with the other elements of `T`.  The factor `z (a s₀)` is contracted with
another factor `z (a s)`, or with one of the factors `z (q r)`.  By symmetry the latter terms are
all equal to the one for `r = t`, which gives the factor `#T`. -/
theorem sum_mul_integral_insert_multivariateGaussian {ι α κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] [Fintype κ] [DecidableEq κ]
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (a : α → ι) {s₀ : α} {S : Finset α} (hs₀ : s₀ ∉ S)
    {t : κ} {T : Finset κ} (ht : t ∈ T) (c : (κ → ι) → ℝ)
    (hc : ∀ r ∈ T, ∀ q, c (q ∘ Equiv.swap t r) = c q) :
    ∑ q, c q * M[K, insert s₀ S, T, a, q] =
      ∑ s ∈ S, K (a s₀) (a s) * ∑ q, c q * M[K, S.erase s, T, a, q] +
        T.card * ∑ q, c q * K (a s₀) (q t) * M[K, S, T.erase t, a, q] := by
  have hstep (q : κ → ι) : M[K, insert s₀ S, T, a, q] =
      ∑ s ∈ S, K (a s₀) (a s) * M[K, S.erase s, T, a, q] +
        ∑ r ∈ T, K (a s₀) (q r) * M[K, S, T.erase r, a, q] := by
    have h := integral_coord_mul_prod_multivariateGaussian hK (a s₀) (S.disjSum T) (Sum.elim a q)
    have hl (s) : (S.disjSum T).erase (Sum.inl s) = (S.erase s).disjSum T := by ext (x | x) <;> simp
    have hr (r) : (S.disjSum T).erase (Sum.inr r) = S.disjSum (T.erase r) := by ext (x | x) <;> simp
    simpa only [Finset.prod_insert hs₀, mul_assoc, Finset.sum_disjSum, Finset.prod_disjSum, hl, hr,
      Sum.elim_inl, Sum.elim_inr] using h
  have hslot (r) (hr : r ∈ T) : ∑ q, c q * (K (a s₀) (q r) * M[K, S, T.erase r, a, q]) =
      ∑ q, c q * K (a s₀) (q t) * M[K, S, T.erase t, a, q] := by
    rw [← ((Equiv.swap t r).arrowCongr (Equiv.refl ι)).sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hprod (z : EuclideanSpace ℝ ι) : ∏ x ∈ T.erase r, z (q (Equiv.swap t r x)) =
        ∏ x ∈ T.erase t, z (q x) := by
      refine Finset.prod_nbij' (Equiv.swap t r) (Equiv.swap t r) ?_ ?_ ?_ ?_ ?_ <;> grind
    change c (q ∘ Equiv.swap t r) * (K (a s₀) (q (Equiv.swap t r r)) *
      ∫ z : EuclideanSpace ℝ ι, (∏ s ∈ S, z (a s)) * ∏ x ∈ T.erase r, z (q (Equiv.swap t r x))
        ∂multivariateGaussian 0 K) = _
    simp only [hc r hr, hprod, Equiv.swap_apply_right, mul_assoc]
  simp only [hstep, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (t := T), Finset.sum_congr rfl hslot, Finset.sum_const,
    nsmul_eq_mul, Finset.mul_sum]
  exact congrArg (· + _) (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ =>
    mul_left_comm _ _ _)

end Renormalization

end

end
