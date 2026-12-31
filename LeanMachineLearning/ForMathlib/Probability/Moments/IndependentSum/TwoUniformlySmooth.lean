/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Convex.Uniform.TwoUniform
import LeanMachineLearning.ForMathlib.Analysis.Convex.TwoUniformlySmooth
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.FiniteDimensionalNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import TauCeti.Analysis.Normed.Lp.PiLp.ExponentComparison
import TauCeti.Data.ENNReal.Inv

/-!
# Sums of independent vectors in two-uniformly smooth spaces

Let `X i` be independent centered random vectors of a normed space that is two-uniformly smooth with
the constant `c`. Then `𝔼 ‖∑ i, X i‖² ≤ c ∑ i, 𝔼 ‖X i‖²`. For an inner product space `c = 1`, and
equality holds. The proof adds one vector at a time. For a fixed `x`, the squared norm satisfies
`‖x + y‖² ≤ ‖x‖² + 2 g(y) + c ‖y‖²` for a linear functional `g`, and `g` of a centered vector has
mean `0`.

For the `ℓ_p` norm on `ℝ^d` with `2 ≤ p < ∞` the constant is `p - 1`. This does not depend on `d`,
but it is large for large `p`. A comparison with the `ℓ_q` norm for `q ≤ p` gives the constant
`(q - 1) d ^ (2 / q - 2 / p)`, also for `p = ∞`. For `q = 2` it is `d ^ (1 - 2 / p)`. The comparison
with the Euclidean norm is also possible for `p < 2`.

## Main results

* `TauCeti.IsTwoUniformlySmooth.integral_norm_sum_sq_le`: the bound in a two-uniformly smooth space.
* `ProbabilityTheory.integral_norm_sum_sq_piLp_le`: the constant `c (q - 1) d ^ (2 / q - 2 / p)`.
* `ProbabilityTheory.integral_norm_sum_sq_piLp_le_card_rpow_abs_mul`: the constant
  `d ^ |2 / p - 1|` for all `p ≥ 1`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercises 13.23 and 13.24.
* L. Dümbgen, S. van de Geer, M. Veraar and J. Wellner, *Nemirovski's inequalities revisited*,
  Amer. Math. Monthly 117 (2010), 138–160.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace ProbabilityTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {c : ℝ}

/-- **Adding an independent centered vector** in a two-uniformly smooth space:
`𝔼 ‖X + Y‖² ≤ 𝔼 ‖X‖² + c 𝔼 ‖Y‖²`. -/
theorem _root_.TauCeti.IsTwoUniformlySmooth.integral_norm_add_sq_le
    (h : TauCeti.IsTwoUniformlySmooth E c) [IsProbabilityMeasure μ] {X Y : Ω → E}
    (hXY : X ⟂ᵢ[μ] Y) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (h0 : ∀ g : StrongDual ℝ E, ∫ ω, g (Y ω) ∂μ = 0) :
    ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ + c * ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
  have hXm := hX.aestronglyMeasurable.aemeasurable
  have hYm := hY.aestronglyMeasurable.aemeasurable
  have hYi : Integrable (fun y : E ↦ ‖y‖ ^ 2) (μ.map Y) :=
    (integrable_map_measure (by fun_prop) hYm).2 (hY.integrable_norm_pow two_ne_zero)
  have hXi : Integrable (fun x : E ↦ ‖x‖ ^ 2) (μ.map X) :=
    (integrable_map_measure (by fun_prop) hXm).2 (hX.integrable_norm_pow two_ne_zero)
  have := (Measure.isProbabilityMeasure_map_iff hXm).2 ‹_›
  have := (Measure.isProbabilityMeasure_map_iff hYm).2 ‹_›
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hXm hYm).1 hXY
  have hsum : Integrable (fun p : E × E ↦ ‖p.1 + p.2‖ ^ 2) ((μ.map X).prod (μ.map Y)) := by
    rw [← hlaw, integrable_map_measure (by fun_prop) (hXm.prodMk hYm)]
    exact (hX.add hY).integrable_norm_pow two_ne_zero
  have hinner (x : E) : ∫ y, ‖x + y‖ ^ 2 ∂μ.map Y ≤ ‖x‖ ^ 2 + c * ∫ y, ‖y‖ ^ 2 ∂μ.map Y := by
    obtain ⟨g, hg⟩ := h.exists_norm_add_sq_le x
    have hgi : Integrable (fun y ↦ g y) (μ.map Y) :=
      (integrable_map_measure (by fun_prop) hYm).2
        (g.integrable_comp (hY.integrable one_le_two))
    have hg0 : ∫ y, g y ∂μ.map Y = 0 := by rw [integral_map hYm (by fun_prop), h0]
    have hrhs : Integrable (fun y ↦ ‖x‖ ^ 2 + 2 * g y + c * ‖y‖ ^ 2) (μ.map Y) :=
      ((integrable_const _).add (hgi.const_mul 2)).add (hYi.const_mul c)
    refine (integral_mono_of_nonneg (.of_forall fun y ↦ by positivity) hrhs
      (.of_forall hg)).trans_eq ?_
    rw [integral_add (f := fun y ↦ ‖x‖ ^ 2 + 2 * g y)
        ((integrable_const _).add (hgi.const_mul 2)) (hYi.const_mul c),
      integral_add (integrable_const _) (hgi.const_mul 2), integral_const_mul, integral_const_mul,
      hg0]
    simp
  calc ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂μ = ∫ x, ∫ y, ‖x + y‖ ^ 2 ∂μ.map Y ∂μ.map X := by
        rw [← integral_prod _ hsum, ← hlaw, integral_map (hXm.prodMk hYm) (by fun_prop)]
    _ ≤ ∫ x, (‖x‖ ^ 2 + c * ∫ y, ‖y‖ ^ 2 ∂μ.map Y) ∂μ.map X :=
        integral_mono hsum.integral_prod_left (hXi.add (integrable_const _)) hinner
    _ = _ := by
        rw [integral_add hXi (integrable_const _), integral_map hXm (by fun_prop),
          integral_map hYm (by fun_prop)]
        simp

variable {ι : Type*} {s : Finset ι} {X : ι → Ω → E}

/-- **Sums of independent centered vectors in a two-uniformly smooth space**:
`𝔼 ‖∑ i, X i‖² ≤ c ∑ i, 𝔼 ‖X i‖²`. -/
theorem _root_.TauCeti.IsTwoUniformlySmooth.integral_norm_sum_sq_le
    (h : TauCeti.IsTwoUniformlySmooth E c) (hind : iIndepFun X μ) (hX : ∀ i, MemLp (X i) 2 μ)
    (h0 : ∀ i, ∀ g : StrongDual ℝ E, ∫ ω, g (X i ω) ∂μ = 0) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ ≤ c * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  classical
  have := hind.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hindep : (fun ω ↦ ∑ j ∈ s, X j ω) ⟂ᵢ[μ] X i := by
      simpa only [Finset.sum_fn] using hind.indepFun_finsetSum_of_notMem₀
        (fun j ↦ (hX j).aestronglyMeasurable.aemeasurable) hi
    have := h.integral_norm_add_sq_le hindep (memLp_finsetSum s fun j _ ↦ hX j) (hX i) (h0 i)
    simp only [Finset.sum_insert hi, add_comm (X i _)]
    linarith only [this, ih]

section PiLp

variable {κ F : Type*} [Fintype κ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The identity between two `ℓ_p` products. -/
private noncomputable def piLpEquiv (κ F : Type*) (p q : ℝ≥0∞) [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    PiLp p (fun _ : κ ↦ F) ≃L[ℝ] PiLp q (fun _ : κ ↦ F) :=
  (PiLp.continuousLinearEquiv p ℝ fun _ : κ ↦ F).trans
    (PiLp.continuousLinearEquiv q ℝ fun _ : κ ↦ F).symm

/-- The norm of the identity between two `ℓ_p` products at a vector. -/
private lemma norm_piLpEquiv_apply_le (x : PiLp p fun _ : κ ↦ F) :
    ‖piLpEquiv κ F p q x‖ ≤
      (Fintype.card κ : ℝ) ^ max (1 / q.toReal - 1 / p.toReal) 0 * ‖x‖ :=
  x.norm_toLp_ofLp_le_card_rpow_max (one_pos.trans_le Fact.out).ne' (one_pos.trans_le Fact.out).ne'

/-- The norm of the identity between two `ℓ_p` products. -/
private lemma norm_piLpEquiv_le :
    ‖(piLpEquiv κ F p q : PiLp p (fun _ : κ ↦ F) →L[ℝ] PiLp q fun _ : κ ↦ F)‖ ≤
      (Fintype.card κ : ℝ) ^ max (1 / q.toReal - 1 / p.toReal) 0 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    norm_piLpEquiv_apply_le

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  {X : ι → Ω → PiLp p fun _ : κ ↦ F}

/-- **Nemirovski's inequality for the `ℓ_p` norm, large exponents** (Boucheron, Lugosi and Massart,
Exercise 13.24, there for real coordinates, where `c = 1`). Let `X i` be independent centered random
vectors with `d` coordinates in a two-uniformly smooth space with the constant `c`. For `2 ≤ q ≤ p`
with `q < ∞`, `𝔼 ‖∑ i, X i‖_p² ≤ c (q - 1) d ^ (2 / q - 2 / p) ∑ i, 𝔼 ‖X i‖_p²`. The exponent
`p = ∞` is allowed, and `2 / p = 0` in this case. -/
theorem integral_norm_sum_sq_piLp_le (h : TauCeti.IsTwoUniformlySmooth F c) (hq : 2 ≤ q)
    (hq' : q ≠ ∞) (hqp : q ≤ p) (hind : iIndepFun X μ) (hX : ∀ i, MemLp (X i) 2 μ)
    (h0 : ∀ i, ∀ g : StrongDual ℝ (PiLp p fun _ : κ ↦ F), ∫ ω, g (X i ω) ∂μ = 0) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ ≤ c * (q.toReal - 1) *
      (Fintype.card κ : ℝ) ^ (2 / q.toReal - 2 / p.toReal) * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  set T := piLpEquiv κ F p q
  have hq0 : q ≠ 0 := (two_pos.trans_le hq).ne'
  have he := ENNReal.one_div_toReal_sub_one_div_toReal_nonneg hq0 hqp
  have hle (x : PiLp p fun _ : κ ↦ F) : ‖x‖ ≤ ‖T x‖ := by
    have := norm_piLpEquiv_apply_le (q := p) (T x)
    rwa [max_eq_right (by linarith only [he]), Real.rpow_zero, one_mul] at this
  have hge (x : PiLp p fun _ : κ ↦ F) :
      ‖T x‖ ^ 2 ≤ (Fintype.card κ : ℝ) ^ (2 / q.toReal - 2 / p.toReal) * ‖x‖ ^ 2 := by
    have := norm_piLpEquiv_apply_le (q := q) x
    rw [max_eq_left he] at this
    refine (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 2
    push_cast
    ring
  have hTX (i : ι) : MemLp (fun ω ↦ T (X i ω)) 2 μ :=
    (T : PiLp p (fun _ : κ ↦ F) →L[ℝ] PiLp q fun _ : κ ↦ F).comp_memLp' (hX i)
  have hsum : MemLp (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ := memLp_finsetSum s fun i _ ↦ hX i
  have key := (h.piLp (κ := κ) hq hq').integral_norm_sum_sq_le (s := s)
    (hind.comp (fun _ ↦ T) fun _ ↦ T.continuous.measurable) hTX
    fun i g ↦ h0 i (g.comp (T : PiLp p (fun _ : κ ↦ F) →L[ℝ] PiLp q fun _ : κ ↦ F))
  have hq1 : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq' hq
  rcases h.nonneg_or_subsingleton with hc | hF
  swap
  · have : Subsingleton (PiLp p fun _ : κ ↦ F) := (WithLp.equiv p (κ → F)).subsingleton
    have hX0 (i : ι) (ω : Ω) : X i ω = 0 := Subsingleton.elim _ _
    simp [hX0]
  calc ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖∑ i ∈ s, T (X i ω)‖ ^ 2 ∂μ := by
        refine integral_mono (hsum.integrable_norm_pow two_ne_zero)
          ((memLp_finsetSum s fun i _ ↦ hTX i).integrable_norm_pow two_ne_zero) fun ω ↦ ?_
        simpa only [map_sum] using pow_le_pow_left₀ (norm_nonneg _) (hle (∑ i ∈ s, X i ω)) 2
    _ ≤ c * (q.toReal - 1) * ∑ i ∈ s, ∫ ω, ‖T (X i ω)‖ ^ 2 ∂μ := key
    _ ≤ c * (q.toReal - 1) * ∑ i ∈ s, ∫ ω,
        (Fintype.card κ : ℝ) ^ (2 / q.toReal - 2 / p.toReal) * ‖X i ω‖ ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          integral_mono ((hTX i).integrable_norm_pow two_ne_zero)
            (((hX i).integrable_norm_pow two_ne_zero).const_mul _) fun ω ↦ hge (X i ω))
          (mul_nonneg hc (by linarith only [hq1]))
    _ = _ := by
        simp only [integral_const_mul, ← Finset.mul_sum]
        ring

/-- **Nemirovski's inequality for the `ℓ_p` norm** (Boucheron, Lugosi and Massart, Exercise 13.23,
there for real coordinates). Let `X i` be pairwise independent centered random vectors with `d`
coordinates in a Hilbert space. For `1 ≤ p ≤ ∞`,
`𝔼 ‖∑ i, X i‖_p² ≤ d ^ |2 / p - 1| ∑ i, 𝔼 ‖X i‖_p²`. The exponent is `2 / p - 1` for `p ≤ 2` and
`1 - 2 / p` for `p ≥ 2`. -/
theorem integral_norm_sum_sq_piLp_le_card_rpow_abs_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [IsProbabilityMeasure μ] {X : ι → Ω → PiLp p fun _ : κ ↦ H}
    (h : Set.Pairwise ↑s fun i j ↦ X i ⟂ᵢ[μ] X j) (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (h0 : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ ≤
      (Fintype.card κ : ℝ) ^ |2 / p.toReal - 1| * ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  refine (integral_norm_sum_sq_le_norm_mul_norm_symm_sq_mul h hX h0 (piLpEquiv κ H p 2)).trans
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦
      sq_nonneg _))
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [ContinuousLinearMap.opNorm_subsingleton]
    simpa using Real.rpow_nonneg le_rfl _
  have h1 := norm_piLpEquiv_le (κ := κ) (F := H) (p := p) (q := 2)
  have h2 := norm_piLpEquiv_le (κ := κ) (F := H) (p := 2) (q := p)
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul h1 h2 (ContinuousLinearMap.opNorm_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) 2).trans_eq ?_
  rw [← Real.rpow_add (Nat.cast_pos.2 Fintype.card_pos), ← Real.rpow_mul_natCast
    (Nat.cast_nonneg _), ENNReal.toReal_ofNat]
  congr 1
  have ha : 2 / p.toReal - 1 = 2 * (1 / p.toReal - 1 / 2) := by ring
  rw [ha, abs_mul, abs_two]
  rcases le_total (1 / p.toReal) (1 / 2) with h3 | h3
  · rw [max_eq_left (by linarith only [h3]), max_eq_right (by linarith only [h3]),
      abs_of_nonpos (by linarith only [h3])]
    push_cast
    ring
  · rw [max_eq_right (by linarith only [h3]), max_eq_left (by linarith only [h3]),
      abs_of_nonneg (by linarith only [h3])]
    push_cast
    ring

end PiLp

end ProbabilityTheory
