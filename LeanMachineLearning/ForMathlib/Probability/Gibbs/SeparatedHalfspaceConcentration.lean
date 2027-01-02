/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.HalfspaceMassLowerTail
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TruncatedLogPartitionConcentration

/-!
# Concentration of half-space partition functions for a separated reference measure

Let `ν` be a probability measure on any space of configurations `t`, each with a vector `a t` of
entries of size at most `R / √n`. Suppose that `ν` is *separated*: for every `t`, the
configurations `s` that nearly agree with `t` on a large set of coordinates have a mass of at most
`exp (-δ n)`. Then for independent sub-Gaussian rows `x j` the logarithm of
`∫ ∏ j, w j (a t ⬝ᵥ x j) dν(t)`, truncated at `exp (-κ n)` with `κ < δ`, concentrates
exponentially around its mean. The weights `w j` are between `0` and `1` and equal to `1` on a
half-line. Examples of `ν` are the uniform measure on the discrete cube and product measures.

The estimate combines two results of `ForMathlib/Probability/Gibbs`: a random half-space rarely
has a very small mass (`HalfspaceMassLowerTail.lean`), and a truncated partition function with
independent factors concentrates (`TruncatedLogPartitionConcentration.lean`). We know of no source
that states the result in this form.

## Main results

* `ProbabilityTheory.exists_forall_measureReal_abs_log_max_integral_sub_le_exp`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix NNReal

namespace ProbabilityTheory

/-- If every `ν`-ball in the sense of the truncated coordinates has a mass of at most
`exp (-δ n)`, then two independent points of a measure `G ≤ ν / exp (-κ n)` are in such a ball of
each other with a probability of at most `exp (-(δ - κ) n)`. -/
private theorem measureReal_prod_le_exp_of_forall_measureReal_le {T : Type*} [MeasurableSpace T]
    {ν G : Measure T} [IsProbabilityMeasure G] {S : Set (T × T)}
    (hS : MeasurableSet S) {n δ κ : ℝ}
    (h : ∀ t, ν.real ((fun s => (s, t)) ⁻¹' S) ≤ Real.exp (-(δ * n)))
    (hG : ∀ A, G.real A ≤ ν.real A / Real.exp (-(κ * n))) :
    (G.prod G).real S ≤ Real.exp (-((δ - κ) * n)) := by
  have hB (t : T) : G.real ((fun s => (s, t)) ⁻¹' S) ≤ Real.exp (-((δ - κ) * n)) := by
    refine (hG _).trans ((div_le_div_of_nonneg_right (h t) (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_sub]
    ring_nf
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
  rw [Measure.prod_apply_symm hS]
  refine (lintegral_mono fun t => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (Real.exp_pos _).le).2 (hB t)).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- A vector with `n` entries of size at most `R / √n` has a square norm of at most `R ^ 2`. -/
private theorem dotProduct_self_le_sq_of_abs_le_div_sqrt {ι : Type*} [Fintype ι] {a : ι → ℝ}
    {R : ℝ} (ha : ∀ i, |a i| ≤ R / √(Fintype.card ι)) : a ⬝ᵥ a ≤ R ^ 2 := by
  have hsum : a ⬝ᵥ a ≤ Fintype.card ι • (R / √(Fintype.card ι)) ^ 2 := by
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
    rw [← sq]
    exact sq_le_sq.2 ((ha i).trans (le_abs_self _))
  refine hsum.trans ?_
  rw [nsmul_eq_mul, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rcases eq_or_ne (Fintype.card ι : ℝ) 0 with h0 | h0
  · rw [h0, zero_mul]
    positivity
  · rw [mul_div_cancel₀ _ h0]

/-- **Exponential concentration of a truncated half-space partition function for a separated
reference measure.** The entries of `a t` are at most `R / √n` in absolute value, and for every `t`
and every set `I` of at least `(1 - ρ) n` coordinates the `ν`-mass of
`{s | ∑ i ∈ I, (a s i - a t i) ^ 2 ≤ θ}` is at most `exp (-δ n)`. The rows are independent, with
independent sub-Gaussian entries of variance proxy `V` and second moments at least `v > 0`. There
are at most `α n` rows. For `0 ≤ κ < δ`, the logarithm of the partition function, truncated at
`exp (-κ n)`, differs from its mean by at least `η n` with probability at most `2 exp (-c n)`,
where `c > 0` depends only on the numbers `τ, α, R, V, v, θ, ρ, δ, κ, η`. -/
theorem exists_forall_measureReal_abs_log_max_integral_sub_le_exp (τ α R : ℝ) (V : ℝ≥0)
    {v θ ρ δ κ η : ℝ} (hv : 0 < v) (hθ : 0 < θ) (hρ : 0 < ρ) (hκ0 : 0 ≤ κ) (hκ : κ < δ)
    (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∀ {T : Type*} [MeasurableSpace T] {ν : Measure T}
      [IsProbabilityMeasure ν] {ι : Type*} [Fintype ι] {J : Type*} [Fintype J] {a : T → ι → ℝ}
      {μ : J → ι → Measure ℝ} [∀ j i, IsProbabilityMeasure (μ j i)] {w : J → ℝ → ℝ}
      {X : (J → ι → ℝ) → ℝ},
      (Fintype.card J : ℝ) ≤ α * Fintype.card ι → Measurable a →
      (∀ t i, |a t i| ≤ R / √(Fintype.card ι)) →
      (∀ t, ∀ I : Finset ι, (1 - ρ) * Fintype.card ι ≤ I.card →
        ν.real {s | ∑ i ∈ I, (a s i - a t i) ^ 2 ≤ θ} ≤ Real.exp (-(δ * Fintype.card ι))) →
      (∀ j i, HasSubgaussianMGF id V (μ j i)) → (∀ j i, v ≤ ∫ y, y ^ 2 ∂μ j i) →
      (∀ j, Measurable (w j)) → (∀ j y, 0 ≤ w j y) → (∀ j y, w j y ≤ 1) →
      (∀ j y, τ ≤ y → w j y = 1) →
      (∀ x, X x = Real.log (max (Real.exp (-(κ * Fintype.card ι)))
        (∫ t, ∏ j, w j (a t ⬝ᵥ x j) ∂ν))) →
      (Measure.pi fun j => Measure.pi (μ j)).real {x | η * Fintype.card ι ≤
        |X x - ∫ y, X y ∂Measure.pi fun j => Measure.pi (μ j)|} ≤
          2 * Real.exp (-(c * Fintype.card ι)) := by
  obtain ⟨K, hK1, hK⟩ := exists_forall_measureReal_halfspace_le_exp_of_hasSubgaussianMGF
    (d := R ^ 2 + 1) τ R V (by positivity) hθ (sub_pos.2 hκ) hρ hv
  obtain ⟨c, hc, h⟩ := exists_forall_measureReal_abs_log_max_sub_integral_le_exp_of_tail α hK1
    hκ0 hη
  refine ⟨c, hc, ?_⟩
  intro T _ ν _ ι _ J _ a μ _ w X hJ ha hbd hsep hsub hvar hw hw0 hw1 hwτ hX
  set n := Fintype.card ι with hn
  have hua (j : J) : Measurable fun z : T × (ι → ℝ) => a z.1 ⬝ᵥ z.2 := by
    unfold dotProduct
    fun_prop
  refine h (T := T) (ν := ν) (J := J) (Ω := fun _ => ι → ℝ) (P := fun j => Measure.pi (μ j))
    (u := fun _ t y => a t ⬝ᵥ y) (b := Real.exp (-(κ * n))) (τ := τ) (W := 1) (w := w) (X := X)
    (n := n) hJ hua (Real.exp_pos _)
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ0 n.cast_nonneg)))
    (by rw [Real.log_exp, neg_neg]) (fun j G _ hG l hl => ?_) hw hw0 hw1 hwτ measurable_const
    (fun _ => zero_le_one) (fun _ => le_rfl) fun x => by
      simpa only [Pi.one_apply, one_mul] using hX x
  -- the coordinates are truncated at `R / √n`, which changes no `a t`
  set r := |R / √n| with hr
  have hclamp (t : T) (i : ι) : max (-r) (min (a t i) r) = a t i := by
    have h := abs_le.1 ((hbd t i).trans (le_abs_self _))
    rw [min_eq_left h.2, max_eq_right h.1]
  have hmeas (I : Finset ι) : MeasurableSet
      {q : T × T | ∑ i ∈ I, (a q.1 i - a q.2 i) ^ 2 ≤ θ} :=
    measurableSet_le (by fun_prop) measurable_const
  refine hK (G := G) (ι := ι) (a := a) (μ := μ j)
    (g := fun _ y => max (-r) (min y r)) ha ?_
    (fun _ => (LipschitzWith.id.min_const _).const_max _) (fun i x y => ?_) (fun I hI => ?_)
    (hsub j) (hvar j) l hl
  · have he : {t : T | R ^ 2 + 1 < a t ⬝ᵥ a t} = ∅ :=
      eq_empty_of_forall_notMem fun t ht => ht.out.not_ge
        ((dotProduct_self_le_sq_of_abs_le_div_sqrt (hbd t)).trans
          (le_add_of_nonneg_right zero_le_one))
    rw [he, measureReal_empty]
    positivity
  · have hmem (z : ℝ) : max (-r) (min z r) ∈ Icc (-r) r :=
      ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg _)) (min_le_right _ _)⟩
    refine (Real.dist_le_of_mem_Icc (hmem x) (hmem y)).trans_eq ?_
    have := nonempty_of_isProbabilityMeasure ν
    rw [hr, abs_of_nonneg ((abs_nonneg _).trans (hbd (Classical.arbitrary T) i))]
    ring
  · simp only [hclamp]
    exact measureReal_prod_le_exp_of_forall_measureReal_le (hmeas I) (fun t => hsep t I hI) hG

end ProbabilityTheory
