/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Matrix.GordonProcess
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import Mathlib.Topology.Sion
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

/-!
# Gordon's min-max comparison for a Gaussian matrix

A random linear map `A : E → F` between Euclidean spaces is a *standard Gaussian operator* if the
values `⟪u, A v⟫` form a centered Gaussian process with covariance `⟪u, u'⟫ ⟪v, v'⟫`. In
orthonormal bases this says that the matrix entries of `A` are independent standard Gaussian
variables. The notion does not depend on bases and is stable under adjoints and signs.

## Main results

* `ProbabilityTheory.isStandardGaussianOperator_of_iIndepFun`: independent standard Gaussian rows
  `g k` give the standard Gaussian operator `v ↦ (⟪g k, v⟫)ₖ`.
* `ProbabilityTheory.IsStandardGaussianOperator.measureReal_exists_forall_inner_le_le`: for a
  compact set `S` and any set `T`, the probability that some `u ∈ S` satisfies
  `⟪u, A v⟫ ≤ ψ u v` for all `v ∈ T` is at most twice the probability that some `u ∈ S` satisfies
  `‖u‖ ⟪v, g⟫ + ‖v‖ ⟪u, h⟫ ≤ ψ u v` for all `v ∈ T`, where `g` and `h` are independent standard
  Gaussian vectors.
* `ProbabilityTheory.IsStandardGaussianOperator.measureReal_exists_forall_le_inner_le`: the same
  comparison for the reversed inequality `ψ u v ≤ ⟪u, A v⟫`, with `v` in a compact set.
* `ProbabilityTheory.IsStandardGaussianOperator.measureReal_forall_exists_le_inner_le`: the
  **convex Gaussian minimax theorem**: for compact convex sets and `ψ` concave in `u` and convex in
  `v`, the quantifiers may be exchanged, so that both tails of the min-max of the primary
  process are
  controlled by the auxiliary process.
* `ProbabilityTheory.IsStandardGaussianOperator.measureReal_exists_isMinimax_le`: localization of
  the minimizers: they avoid a region where the auxiliary problem has a larger value.

## References

* Y. Gordon, *On Milman's inequality and random subspaces which escape through a mesh in ℝⁿ*,
  Geometric Aspects of Functional Analysis, Lecture Notes in Math. 1317 (1988), 84-106.
* C. Thrampoulidis, S. Oymak, B. Hassibi, *Regularized linear regression: a precise analysis of
  the estimation error*, COLT 2015.
-/

@[expose] public section

open MeasureTheory Filter Topology TopologicalSpace
open scoped RealInnerProductSpace
open TauCeti.Probability (gaussianReal_zero_Iic_zero)

namespace ProbabilityTheory

variable {E F Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A random linear map is a **standard Gaussian operator** if its bilinear form `⟪u, A v⟫` is a
centered Gaussian process with covariance `⟪u, u'⟫ ⟪v, v'⟫`. -/
structure IsStandardGaussianOperator (A : Ω → E →L[ℝ] F) (P : Measure Ω) : Prop where
  /-- The values of the bilinear form are jointly Gaussian. -/
  isGaussianProcess : IsGaussianProcess (fun (p : F × E) ω => ⟪p.1, A ω p.2⟫) P
  /-- The values of the bilinear form are centered. -/
  integral_inner (u : F) (v : E) : ∫ ω, ⟪u, A ω v⟫ ∂P = 0
  /-- The covariance is the product of the two inner products. -/
  covariance_inner (u u' : F) (v v' : E) :
    cov[fun ω => ⟪u, A ω v⟫, fun ω => ⟪u', A ω v'⟫; P] = ⟪u, u'⟫ * ⟪v, v'⟫

namespace IsStandardGaussianOperator

/-- The negative of a standard Gaussian operator is a standard Gaussian operator. -/
theorem neg {A : Ω → E →L[ℝ] F} (hA : IsStandardGaussianOperator A P) :
    IsStandardGaussianOperator (fun ω => -A ω) P where
  isGaussianProcess := by simpa using hA.isGaussianProcess.smul fun _ => (-1 : ℝ)
  integral_inner u v := by simp [integral_neg, hA.integral_inner]
  covariance_inner u u' v v' := by
    simp [covariance_fun_neg_left, covariance_fun_neg_right, hA.covariance_inner]

/-- The adjoint of a standard Gaussian operator is a standard Gaussian operator. -/
theorem adjoint [CompleteSpace E] [CompleteSpace F]
    {A : Ω → E →L[ℝ] F} (hA : IsStandardGaussianOperator A P) :
    IsStandardGaussianOperator (fun ω => (A ω).adjoint) P where
  isGaussianProcess := by
    simpa [Function.comp_def, ContinuousLinearMap.adjoint_inner_right, real_inner_comm] using
      hA.isGaussianProcess.comp_right (Prod.swap : E × F → F × E)
  integral_inner u v := by
    simpa [ContinuousLinearMap.adjoint_inner_right, real_inner_comm] using hA.integral_inner v u
  covariance_inner u u' v v' := by
    have := hA.covariance_inner v v' u u'
    simp only [ContinuousLinearMap.adjoint_inner_right]
    simp only [real_inner_comm] at this ⊢
    linarith

end IsStandardGaussianOperator

section Rows

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {κ : Type*} [Fintype κ]

/-- **Independent standard Gaussian rows** `g k` define the standard Gaussian operator
`v ↦ (⟪g k, v⟫)ₖ`. -/
theorem isStandardGaussianOperator_of_iIndepFun {g : κ → Ω → E}
    (hg : ∀ k, HasLaw (g k) (stdGaussian E) P) (hind : iIndepFun g P) :
    IsStandardGaussianOperator (F := EuclideanSpace ℝ κ) (fun ω =>
      (EuclideanSpace.equiv κ ℝ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun k => innerSL ℝ (g k ω)) P := by
  classical
  have hP := hind.isProbabilityMeasure
  have hsum (u : EuclideanSpace ℝ κ) (v : E) (ω : Ω) :
      ⟪u, ((EuclideanSpace.equiv κ ℝ).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.pi fun k => innerSL ℝ (g k ω)) v⟫ = ∑ k, u k * ⟪v, g k ω⟫ := by
    simp [PiLp.inner_apply, real_inner_comm, mul_comm]
  have hGP : IsGaussianProcess g P :=
    iIndepFun.isGaussianProcess_of_hasGaussianLaw (fun k => (hg k).hasGaussianLaw) hind
  have hm (k) (v : E) : MemLp (fun ω => ⟪v, g k ω⟫) 2 P :=
    ((hg k).hasGaussianLaw.map_fun (innerSL ℝ v)).memLp_two
  have hcov (k l) (v v' : E) : cov[fun ω => ⟪v, g k ω⟫, fun ω => ⟪v', g l ω⟫; P] =
      if k = l then ⟪v, v'⟫ else 0 := by
    split_ifs with h
    · subst h
      rw [← TauCeti.Probability.covariance_inner_stdGaussian, ← (hg k).map_eq,
        covariance_map (by fun_prop) (by fun_prop) (hg k).aemeasurable]
      rfl
    · exact ((hind.indepFun h).comp (φ := fun x => ⟪v, x⟫) (ψ := fun x => ⟪v', x⟫)
        (by fun_prop) (by fun_prop)).covariance_eq_zero (hm k v) (hm l v')
  refine ⟨?_, fun u v => ?_, fun u u' v v' => ?_⟩
  · simp only [hsum]
    refine hGP.of_isGaussianProcess fun p => ⟨Finset.univ,
      ∑ k, p.1 k • (innerSL ℝ p.2 ∘L ContinuousLinearMap.proj ⟨k, Finset.mem_univ k⟩), ?_⟩
    intro ω
    simp
  · simp only [hsum]
    rw [integral_finsetSum _ fun k _ => ((hm k v).integrable one_le_two).const_mul _]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h := (hg k).integral_comp (f := fun x => ⟪v, x⟫) (by fun_prop)
    have h0 : ∫ x, ⟪v, x⟫ ∂stdGaussian E = 0 := integral_strongDual_stdGaussian (innerSL ℝ v)
    rw [integral_const_mul, show ∫ ω, ⟪v, g k ω⟫ ∂P = 0 from h.trans h0, mul_zero]
  · simp only [hsum]
    rw [covariance_fun_sum_fun_sum (fun k => (hm k v).const_mul _)
      (fun k => (hm k v').const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right, hcov]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring

end Rows

section MinMax

/-- Continuous linear functionals of a Gaussian vector form a Gaussian process. -/
theorem isGaussianProcess_strongDual {T V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [IsGaussian μ] (L : T → StrongDual ℝ V) :
    IsGaussianProcess (fun t x => L t x) μ where
  hasGaussianLaw I := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun
    (ContinuousLinearMap.pi fun t : I => L t)

/-- The covariance of the sum of two independent Gaussian processes on the factors of a product
space is the sum of the covariances. -/
theorem IsGaussianProcess.covariance_add_prod {T Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {Q : Measure Ω'} {X : T → Ω → ℝ} {Y : T → Ω' → ℝ} (hX : IsGaussianProcess X P)
    (hY : IsGaussianProcess Y Q) (s t : T) :
    cov[fun ω : Ω × Ω' => X s ω.1 + Y s ω.2, fun ω => X t ω.1 + Y t ω.2; P.prod Q] =
      cov[X s, X t; P] + cov[Y s, Y t; Q] := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have hX2 (t) : MemLp (X t) 2 P := (hX.hasGaussianLaw_eval t).memLp_two
  have hY2 (t) : MemLp (Y t) 2 Q := (hY.hasGaussianLaw_eval t).memLp_two
  have hX' (t) : MemLp (fun ω : Ω × Ω' => X t ω.1) 2 (P.prod Q) := (hX2 t).comp_fst Q
  have hY' (t) : MemLp (fun ω : Ω × Ω' => Y t ω.2) 2 (P.prod Q) := (hY2 t).comp_snd P
  have e1 : cov[fun ω : Ω × Ω' => X s ω.1, fun ω => X t ω.1; P.prod Q] = cov[X s, X t; P] := by
    conv_rhs => rw [← (measurePreserving_fst (μ := P) (ν := Q)).map_eq]
    rw [covariance_map] <;> first
      | rfl
      | (rw [measurePreserving_fst.map_eq]; exact (hX2 _).aestronglyMeasurable)
      | fun_prop
  have e2 : cov[fun ω : Ω × Ω' => Y s ω.2, fun ω => Y t ω.2; P.prod Q] = cov[Y s, Y t; Q] := by
    conv_rhs => rw [← (measurePreserving_snd (μ := P) (ν := Q)).map_eq]
    rw [covariance_map] <;> first
      | rfl
      | (rw [measurePreserving_snd.map_eq]; exact (hY2 _).aestronglyMeasurable)
      | fun_prop
  have e3 : cov[fun ω : Ω × Ω' => Y s ω.2, fun ω => X t ω.1; P.prod Q] = 0 := by
    rw [covariance_comm, covariance_fst_snd_prod (hX2 t) (hY2 s)]
  change cov[(fun ω : Ω × Ω' => X s ω.1) + fun ω => Y s ω.2,
    (fun ω : Ω × Ω' => X t ω.1) + fun ω => Y t ω.2; P.prod Q] = _
  rw [covariance_add_left (hX' s) (hY' s) ((hX' t).add (hY' t)),
    covariance_add_right (hX' s) (hX' t) (hY' t), covariance_add_right (hY' s) (hX' t) (hY' t),
    e1, e2, e3, covariance_fst_snd_prod (hX2 s) (hY2 t)]
  ring

/-- The process `⟪u, A v⟫ + ‖u‖ ‖v‖ z`, with a standard Gaussian variable `z` independent of the
standard Gaussian operator `A`, is a centered Gaussian process with covariance
`⟪u, u'⟫ ⟪v, v'⟫ + ‖u‖ ‖v‖ ‖u'‖ ‖v'‖`. -/
theorem IsStandardGaussianOperator.isGaussianProcess_inner_add_norm_mul_norm_mul
    {A : Ω → E →L[ℝ] F} (hA : IsStandardGaussianOperator A P) :
    IsGaussianProcess (fun (p : F × E) (z : Ω × ℝ) => ⟪p.1, A z.1 p.2⟫ + ‖p.1‖ * ‖p.2‖ * z.2)
      (P.prod (gaussianReal 0 1)) ∧
    (∀ p : F × E, ∫ z : Ω × ℝ, (⟪p.1, A z.1 p.2⟫ + ‖p.1‖ * ‖p.2‖ * z.2)
      ∂P.prod (gaussianReal 0 1) = 0) ∧
    ∀ p q : F × E, cov[fun z : Ω × ℝ => ⟪p.1, A z.1 p.2⟫ + ‖p.1‖ * ‖p.2‖ * z.2,
      fun z => ⟪q.1, A z.1 q.2⟫ + ‖q.1‖ * ‖q.2‖ * z.2; P.prod (gaussianReal 0 1)] =
      ⟪p.1, q.1⟫ * ⟪p.2, q.2⟫ + ‖p.1‖ * ‖p.2‖ * (‖q.1‖ * ‖q.2‖) := by
  have := hA.isGaussianProcess.isProbabilityMeasure
  have hz : IsGaussianProcess (fun (p : F × E) (x : ℝ) => ‖p.1‖ * ‖p.2‖ * x)
      (gaussianReal 0 1) := by
    simpa using isGaussianProcess_strongDual (μ := gaussianReal 0 1)
      fun p : F × E => (‖p.1‖ * ‖p.2‖) • ContinuousLinearMap.id ℝ ℝ
  have hid : cov[fun x : ℝ => x, fun x => x; gaussianReal 0 1] = 1 := by
    rw [covariance_self aemeasurable_id']
    simp
  have hzcov (p q : F × E) : cov[fun x : ℝ => ‖p.1‖ * ‖p.2‖ * x, fun x => ‖q.1‖ * ‖q.2‖ * x;
      gaussianReal 0 1] = ‖p.1‖ * ‖p.2‖ * (‖q.1‖ * ‖q.2‖) := by
    rw [covariance_const_mul_left (X := fun x => x), covariance_const_mul_right (Y := fun x => x),
      hid, mul_one]
  refine ⟨hA.isGaussianProcess.add_prod hz id id, fun p => ?_, fun p q => ?_⟩
  · rw [integral_add_prod (X := fun ω => ⟪p.1, A ω p.2⟫) (Y := fun x => ‖p.1‖ * ‖p.2‖ * x)
      (hA.isGaussianProcess.hasGaussianLaw_eval p).integrable (hz.hasGaussianLaw_eval p).integrable,
      hA.integral_inner, integral_const_mul]
    simp
  · exact (hA.isGaussianProcess.covariance_add_prod hz p q).trans
      (congrArg₂ (· + ·) (hA.covariance_inner _ _ _ _) (hzcov p q))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The process `‖u‖ ⟪v, g⟫ + ‖v‖ ⟪u, h⟫` of two independent standard Gaussian vectors is a
centered Gaussian process with covariance `‖u‖ ‖u'‖ ⟪v, v'⟫ + ‖v‖ ‖v'‖ ⟪u, u'⟫`. -/
theorem isGaussianProcess_norm_mul_inner_add_norm_mul_inner :
    IsGaussianProcess (fun (p : F × E) (z : E × F) => ‖p.1‖ * ⟪p.2, z.1⟫ + ‖p.2‖ * ⟪p.1, z.2⟫)
      ((stdGaussian E).prod (stdGaussian F)) ∧
    (∀ p : F × E, ∫ z : E × F, (‖p.1‖ * ⟪p.2, z.1⟫ + ‖p.2‖ * ⟪p.1, z.2⟫)
      ∂(stdGaussian E).prod (stdGaussian F) = 0) ∧
    ∀ p q : F × E, cov[fun z : E × F => ‖p.1‖ * ⟪p.2, z.1⟫ + ‖p.2‖ * ⟪p.1, z.2⟫,
      fun z => ‖q.1‖ * ⟪q.2, z.1⟫ + ‖q.2‖ * ⟪q.1, z.2⟫; (stdGaussian E).prod (stdGaussian F)] =
      ‖p.1‖ * ‖q.1‖ * ⟪p.2, q.2⟫ + ‖p.2‖ * ‖q.2‖ * ⟪p.1, q.1⟫ := by
  have h1 : IsGaussianProcess (fun (p : F × E) (x : E) => ‖p.1‖ * ⟪p.2, x⟫) (stdGaussian E) := by
    simpa using isGaussianProcess_strongDual (μ := stdGaussian E)
      fun p : F × E => ‖p.1‖ • innerSL ℝ p.2
  have h2 : IsGaussianProcess (fun (p : F × E) (x : F) => ‖p.2‖ * ⟪p.1, x⟫) (stdGaussian F) := by
    simpa using isGaussianProcess_strongDual (μ := stdGaussian F)
      fun p : F × E => ‖p.2‖ • innerSL ℝ p.1
  refine ⟨h1.add_prod h2 id id, fun p => ?_, fun p q => ?_⟩
  · rw [integral_add_prod (X := fun x => ‖p.1‖ * ⟪p.2, x⟫) (Y := fun x => ‖p.2‖ * ⟪p.1, x⟫)
      ((h1.hasGaussianLaw_eval p).integrable) ((h2.hasGaussianLaw_eval p).integrable),
      integral_const_mul, integral_const_mul,
      show ∫ x, ⟪p.2, x⟫ ∂stdGaussian E = 0 from integral_strongDual_stdGaussian (innerSL ℝ p.2),
      show ∫ x, ⟪p.1, x⟫ ∂stdGaussian F = 0 from integral_strongDual_stdGaussian (innerSL ℝ p.1)]
    simp
  · rw [h1.covariance_add_prod h2 p q]
    simp only [covariance_const_mul_left, covariance_const_mul_right,
      TauCeti.Probability.covariance_inner_stdGaussian]
    ring

/-- **Gordon's min-max comparison for a Gaussian matrix.** Let `A` be a standard Gaussian operator,
`S` a compact set, `T` any set and `ψ` a continuous function. The probability that some `u ∈ S`
satisfies `⟪u, A v⟫ ≤ ψ u v` for all `v ∈ T` is at most twice the probability of the same event for
the simpler process `‖u‖ ⟪v, g⟫ + ‖v‖ ⟪u, h⟫`, with independent standard Gaussian vectors `g` and
`h`. The factor `2` comes from the auxiliary variable `z` in
`⟪u, A v⟫ + ‖u‖ ‖v‖ z`, which is nonpositive with probability `1 / 2`. -/
theorem IsStandardGaussianOperator.measureReal_exists_forall_inner_le_le {A : Ω → E →L[ℝ] F}
    (hA : IsStandardGaussianOperator A P) {S : Set F} (hS : IsCompact S) (T : Set E)
    {ψ : F → E → ℝ} (hψ : Continuous fun p : F × E => ψ p.1 p.2) :
    P.real {ω | ∃ u ∈ S, ∀ v ∈ T, ⟪u, A ω v⟫ ≤ ψ u v} ≤
      2 * ((stdGaussian E).prod (stdGaussian F)).real
        {z | ∃ u ∈ S, ∀ v ∈ T, ‖u‖ * ⟪v, z.1⟫ + ‖v‖ * ⟪u, z.2⟫ ≤ ψ u v} := by
  have := isCompact_iff_compactSpace.1 hS
  have := hA.isGaussianProcess.isProbabilityMeasure
  let e : S × T → F × E := fun p => (p.1, p.2)
  obtain ⟨hX, hX0, hXcov⟩ := hA.isGaussianProcess_inner_add_norm_mul_norm_mul
  obtain ⟨hY, hY0, hYcov⟩ := isGaussianProcess_norm_mul_inner_add_norm_mul_inner (E := E) (F := F)
  have key := (hX.comp_right e).measureReal_exists_forall_le_le (hY.comp_right e)
    (fun p => hX0 _) (fun p => hY0 _) (fun p => ?_) (fun u t s => ?_) (fun u v _ t s => ?_)
    (fun ω j => ?_) (fun ω j => ?_) (fun ω i => ?_) (b := fun u v => ψ u v)
    (fun j => ?_) (fun i => ?_)
  · have hneg : (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
      rw [measureReal_def, gaussianReal_zero_Iic_zero one_ne_zero]
      simp
    have hsub : {ω | ∃ u ∈ S, ∀ v ∈ T, ⟪u, A ω v⟫ ≤ ψ u v} ×ˢ Set.Iic (0 : ℝ) ⊆
        {z : Ω × ℝ | ∃ u : S, ∀ v : T, ⟪(u : F), A z.1 v⟫ + ‖(u : F)‖ * ‖(v : E)‖ * z.2 ≤
          ψ u v} := by
      rintro ⟨ω, x⟩ ⟨⟨u, hu, h⟩, hx⟩
      refine ⟨⟨u, hu⟩, fun v => ?_⟩
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ ‖u‖ * ‖(v : E)‖) hx
      linarith [h v v.property]
    have h1 := (measureReal_mono (μ := P.prod (gaussianReal 0 1)) hsub).trans key
    rw [measureReal_prod_prod, hneg] at h1
    have h2 : {z : E × F | ∃ i : S, ∀ j : T,
        ‖(i : F)‖ * ⟪(j : E), z.1⟫ + ‖(j : E)‖ * ⟪(i : F), z.2⟫ ≤ ψ i j} =
        {z | ∃ u ∈ S, ∀ v ∈ T, ‖u‖ * ⟪v, z.1⟫ + ‖v‖ * ⟪u, z.2⟫ ≤ ψ u v} := by
      ext z; simp
    have h3 := h1.trans_eq (congrArg _ h2)
    linarith
  · refine (hXcov _ _).trans (Eq.trans ?_ (hYcov _ _).symm)
    simp only [real_inner_self_eq_norm_sq]
    ring
  · refine (hXcov _ _).trans_le (le_trans (le_of_eq ?_) (hYcov _ _).symm.le)
    simp only [e, real_inner_self_eq_norm_sq]
    ring
  · refine (hYcov _ _).trans_le (le_trans ?_ (hXcov _ _).symm.le)
    simp only [e]
    nlinarith [mul_nonneg (sub_nonneg.2 (real_inner_le_norm (u : F) v))
      (sub_nonneg.2 (real_inner_le_norm (t : E) s))]
  all_goals try simp only [Function.comp_def, e]
  all_goals fun_prop

/-- **Gordon's comparison for the reversed inequality**: the probability that some `v` in a
compact set `T` satisfies `ψ u v ≤ ⟪u, A v⟫` for all `u ∈ S` is at most twice the probability of the
same event for the auxiliary process. No convexity is needed. -/
theorem IsStandardGaussianOperator.measureReal_exists_forall_le_inner_le {A : Ω → E →L[ℝ] F}
    (hA : IsStandardGaussianOperator A P) (S : Set F) {T : Set E} (hT : IsCompact T)
    {ψ : F → E → ℝ} (hψ : Continuous fun p : F × E => ψ p.1 p.2) :
    P.real {ω | ∃ v ∈ T, ∀ u ∈ S, ψ u v ≤ ⟪u, A ω v⟫} ≤
      2 * ((stdGaussian E).prod (stdGaussian F)).real
        {z | ∃ v ∈ T, ∀ u ∈ S, ψ u v ≤ ‖u‖ * ⟪v, z.1⟫ + ‖v‖ * ⟪u, z.2⟫} := by
  have key := hA.adjoint.neg.measureReal_exists_forall_inner_le_le hT S
    (ψ := fun v u => -ψ u v) (hψ.comp continuous_swap).neg
  have hE : MeasurePreserving (MeasurableEquiv.neg E) (stdGaussian E) (stdGaussian E) :=
    ⟨(MeasurableEquiv.neg E).measurable, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hF : MeasurePreserving (MeasurableEquiv.neg F) (stdGaussian F) (stdGaussian F) :=
    ⟨(MeasurableEquiv.neg F).measurable, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.neg F) (MeasurableEquiv.neg E)))
      ((stdGaussian E).prod (stdGaussian F)) ((stdGaussian F).prod (stdGaussian E)) :=
    (hF.prod hE).comp Measure.measurePreserving_swap
  have hmap (K : Set (F × E)) : ((stdGaussian F).prod (stdGaussian E)).real K =
      ((stdGaussian E).prod (stdGaussian F)).real (MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.neg F) (MeasurableEquiv.neg E)) ⁻¹' K) := by
    rw [measureReal_def, measureReal_def, hswap.measure_preimage_equiv]
  rw [hmap] at key
  have h1 : {ω | ∃ v ∈ T, ∀ u ∈ S, ⟪v, (-(A ω).adjoint) u⟫ ≤ -ψ u v} =
      {ω | ∃ v ∈ T, ∀ u ∈ S, ψ u v ≤ ⟪u, A ω v⟫} := by
    simp [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  refine (congrArg P.real h1).symm.trans_le (key.trans_eq ?_)
  congr 2
  refine Set.ext fun z => ?_
  refine exists_congr fun v => and_congr_right fun _ => forall₂_congr fun u _ => ?_
  change ‖v‖ * ⟪u, -z.2⟫ + ‖u‖ * ⟪v, -z.1⟫ ≤ -ψ u v ↔ _
  rw [inner_neg_right, inner_neg_right]
  constructor <;> intro h <;> linarith

/-- **The convex Gaussian minimax theorem** (Thrampoulidis, Oymak and Hassibi), the half which needs
convexity. Let `S`, `T` be compact convex sets and `ψ` continuous, concave in `u` and convex in `v`.
The probability that for every `u ∈ S` some `v ∈ T` satisfies `ψ u v ≤ ⟪u, A v⟫` is at most twice
the probability that one `v ∈ T` satisfies the auxiliary inequality for all `u ∈ S`. The other half
is `IsStandardGaussianOperator.measureReal_exists_forall_inner_le_le`. -/
theorem IsStandardGaussianOperator.measureReal_forall_exists_le_inner_le {A : Ω → E →L[ℝ] F}
    (hA : IsStandardGaussianOperator A P) {S : Set F} (hS : IsCompact S) (hSc : Convex ℝ S)
    {T : Set E} (hT : IsCompact T) (hTc : Convex ℝ T) (hT0 : T.Nonempty)
    {ψ : F → E → ℝ} (hψ : Continuous fun p : F × E => ψ p.1 p.2)
    (hψS : ∀ v ∈ T, ConcaveOn ℝ S fun u => ψ u v) (hψT : ∀ u ∈ S, ConvexOn ℝ T (ψ u)) :
    P.real {ω | ∀ u ∈ S, ∃ v ∈ T, ψ u v ≤ ⟪u, A ω v⟫} ≤
      2 * ((stdGaussian E).prod (stdGaussian F)).real
        {z | ∃ v ∈ T, ∀ u ∈ S, ψ u v ≤ ‖u‖ * ⟪v, z.1⟫ + ‖v‖ * ⟪u, z.2⟫} := by
  have := hA.isGaussianProcess.isProbabilityMeasure
  refine (measureReal_mono fun ω h => ?_).trans
    (hA.measureReal_exists_forall_le_inner_le S hT hψ)
  rcases S.eq_empty_or_nonempty with rfl | hS0
  · exact hT0.imp fun v hv => ⟨hv, by simp⟩
  have hcu (v : E) : Continuous fun u => ⟪u, A ω v⟫ - ψ u v := by
    have : Continuous fun u => ψ u v := hψ.comp (continuous_id.prodMk continuous_const)
    fun_prop
  have hcv (u : F) : Continuous fun v => ⟪u, A ω v⟫ - ψ u v := by
    have : Continuous (ψ u) := hψ.comp (continuous_const.prodMk continuous_id)
    fun_prop
  obtain ⟨a, ha, b, hb, hsad⟩ := Sion.exists_isSaddlePointOn (X := S) (Y := T)
    (f := fun u v => ⟪u, A ω v⟫ - ψ u v) hS0 hSc hS
    (fun v _ => (hcu v).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun v hv => ((((innerSL ℝ).flip (A ω v)).toLinearMap.convexOn hSc).sub
      (hψS v hv)).quasiconvexOn)
    hTc hT0 hT (fun u _ => (hcv u).upperSemicontinuous.upperSemicontinuousOn _)
    (fun u hu => ((((innerSL ℝ u).comp (A ω)).toLinearMap.concaveOn hTc).sub
      (hψT u hu)).quasiconcaveOn)
  obtain ⟨v, hv, hle⟩ := h a ha
  exact ⟨b, hb, fun u hu => by linarith [hsad u hu v hv]⟩

/-- **Localization of the minimizers** (Thrampoulidis, Abbasi and Hassibi). Consider the primary
problem `min_{u ∈ S} max_{v ∈ T} (⟪u, A v⟫ - ψ u v)` and a region `Sout ⊆ S`, compact. The
probability that some minimizer lies in `Sout` is small as soon as there is a level `c` such that,
for the auxiliary process, the value over `Sout` exceeds `c` and the value over `S` stays below `c`,
both with high probability. Only `S` and `T` need to be convex, not `Sout`. -/
theorem IsStandardGaussianOperator.measureReal_exists_isMinimax_le {A : Ω → E →L[ℝ] F}
    (hA : IsStandardGaussianOperator A P) {S Sout : Set F} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hSout : IsCompact Sout) {T : Set E} (hT : IsCompact T) (hTc : Convex ℝ T) (hT0 : T.Nonempty)
    {ψ : F → E → ℝ} (hψ : Continuous fun p : F × E => ψ p.1 p.2)
    (hψS : ∀ v ∈ T, ConcaveOn ℝ S fun u => ψ u v) (hψT : ∀ u ∈ S, ConvexOn ℝ T (ψ u)) (c : ℝ) :
    P.real {ω | ∃ u₀ ∈ Sout, ∀ u ∈ S, ∃ v ∈ T, ∀ v' ∈ T,
        ⟪u₀, A ω v'⟫ - ψ u₀ v' ≤ ⟪u, A ω v⟫ - ψ u v} ≤
      2 * ((stdGaussian E).prod (stdGaussian F)).real
          {z | ∃ u ∈ Sout, ∀ v ∈ T, ‖u‖ * ⟪v, z.1⟫ + ‖v‖ * ⟪u, z.2⟫ ≤ ψ u v + c} +
        2 * ((stdGaussian E).prod (stdGaussian F)).real
          {z | ∃ v ∈ T, ∀ u ∈ S, ψ u v + c ≤ ‖u‖ * ⟪v, z.1⟫ + ‖v‖ * ⟪u, z.2⟫} := by
  have := hA.isGaussianProcess.isProbabilityMeasure
  have hψc : Continuous fun p : F × E => ψ p.1 p.2 + c := hψ.add_const c
  have h1 := hA.measureReal_exists_forall_inner_le_le hSout T (ψ := fun u v => ψ u v + c) hψc
  have h2 := hA.measureReal_forall_exists_le_inner_le hS hSc hT hTc hT0
    (ψ := fun u v => ψ u v + c) hψc (fun v hv => (hψS v hv).add_const c)
    (fun u hu => (hψT u hu).add_const c)
  refine (measureReal_mono fun ω h => ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add h1 h2))
  obtain ⟨u₀, hu₀, hmin⟩ := h
  by_cases hle : ∀ v ∈ T, ⟪u₀, A ω v⟫ ≤ ψ u₀ v + c
  · exact Or.inl ⟨u₀, hu₀, hle⟩
  push Not at hle
  obtain ⟨v', hv', hlt⟩ := hle
  refine Or.inr fun u hu => ?_
  obtain ⟨v, hv, h⟩ := hmin u hu
  exact ⟨v, hv, by linarith [h v' hv']⟩

end MinMax
end ProbabilityTheory
