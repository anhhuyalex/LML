/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Approximation.BarronNorm
public import LeanMachineLearning.ForMathlib.Probability.Moments.SampleMeanPi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Analysis.Convex.Integral

/-!
# Sampling from infinite-width networks: Maurey's lemma

This file formalizes Section 3.3 of the deep learning theory notes (Telgarsky 2021),
which develops the technique for converting an *infinite-width* representation into a
*finite-width* approximation by random sampling.

The core tool is **Maurey's sampling lemma** (attributed to Maurey; stated in Pisier 1980),
which in a Hilbert space H says:

  If X = 𝔼[V] and V is supported on S, then
  𝔼[‖X - (1/k) ∑ᵢ Vᵢ‖²] ≤ (sup_{U ∈ S} ‖U‖²) / k,

and therefore there *exist* deterministic u₁, …, uₖ in S achieving the same bound.

For signed measures this is extended via Jordan decomposition: given
  g(x) = ∫ g(x;w) dμ(w),
one normalizes μ into a probability by folding in the mass and a sign, samples k iid
weight vectors, and obtains:

  ‖g - (1/k) ∑ᵢ g_tilde(·; wᵢ, sᵢ)‖²_{L₂(P)} ≤ (‖μ‖₁² · sup_w ‖g(·;w)‖²_{L₂(P)}) / k.

## Main results

* `maureySampling` : Lemma 3.1 — Maurey's inequality in a Hilbert space.
* `maureySamplingExistence` : the deterministic version (existence of good uᵢ's), for a point of
  the *convex hull* of `S`.  Proved by an elementary greedy argument, with no measure theory.
* `maureySamplingExistence_iSup` : the same, phrased with `⨆ u ∈ S, ‖u‖ ^ 2` as in the notes.
* `maureySamplingExistence_of_iid` : the deterministic version for a point which is the *Bochner
  mean* `X = 𝔼 V` of an `S`-valued random variable (the form actually needed by Barron's theorem,
  where the representing measure is continuous and `X` need not lie in `convexHull ℝ S`).
* `maureySamplingSignedMeasure` : Lemma 3.2 — Maurey's inequality for signed measures.
* `exists_signs_integral_sq_le` : the same for the difference of two finite measures, with signs
  `±1` and a prescribed upper bound for the total mass.
* `univariateSamplingBound` : Example 3.1, item 1, for threshold networks in one variable.
* `barronSamplingBound` : combining Theorem 3.1 + Lemma 3.2 to get Barron's full result:
  a function with barronNorm ≤ C can be approximated to L₂(P) error ε by a threshold
  network with ≤ ⌈4C²/ε²⌉ nodes.

## Implementation notes

**Upper bounds are passed explicitly, not as `⨆`.**  The hypothesis carried around is
`hB : ∀ u ∈ S, ‖u‖ ^ 2 ≤ B` rather than `B = ⨆ u ∈ S, ‖u‖ ^ 2`.  This is both more general
(any upper bound will do) and safer: `Real.sSup` returns the junk value `0` on sets that are
unbounded above, so a statement phrased directly with `⨆` is *false* for unbounded `S`.
`maureySamplingExistence_iSup` recovers the `⨆`-form under an explicit `BddAbove` hypothesis.

**`convexHull`, not `closure (convexHull …)`.**  See the warning attached to
`maureySamplingExistence`: the closure version of the statement is genuinely false.

-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

namespace Approximation.Sampling

/-! ### Maurey's lemma in Hilbert spaces (Lemma 3.1) -/

theorem maureySampling
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob]
    {V : Ω → H}
    (hV_L2 : MemLp V 2 μ_prob)
    {k : ℕ} (hk : 0 < k)
    {Vᵢ : Fin k → Ω → H}
    (hVi_L2 : ∀ i, MemLp (Vᵢ i) 2 μ_prob)
    (hVi_indep : iIndepFun (m := fun _ => inferInstance) Vᵢ μ_prob)
    (hVi_map : ∀ i, Measure.map (Vᵢ i) μ_prob = Measure.map V μ_prob) :
    let X := ∫ ω, V ω ∂μ_prob
    ∫ ω, ‖X - (1 / k : ℝ) • ∑ i, Vᵢ i ω‖ ^ 2 ∂μ_prob ≤
      (∫ ω, ‖V ω‖ ^ 2 ∂μ_prob) / k := by
  intro X
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  -- Equal laws give equal means and equal second moments.
  have hid (i : Fin k) : IdentDistrib (Vᵢ i) V μ_prob μ_prob :=
    ⟨(hVi_L2 i).aestronglyMeasurable.aemeasurable, hV_L2.aestronglyMeasurable.aemeasurable,
      hVi_map i⟩
  have hγ (i : Fin k) : ∫ ω, ‖Vᵢ i ω - X‖ ^ 2 ∂μ_prob ≤ ∫ ω, ‖V ω‖ ^ 2 ∂μ_prob := by
    rw [← ((hid i).norm.pow (n := 2)).integral_eq]
    simp only [X, ← (hid i).integral_eq]
    exact integral_norm_sub_integral_sq_le (hVi_L2 i)
  have key := TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le (X := Vᵢ) (m := X) hVi_L2
    (fun i => (hid i).integral_eq) (fun _ _ hij => hVi_indep.indepFun hij) hγ
  simpa only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, one_div, norm_sub_rev X]
    using key

/-! ### The deterministic (existence) form of Maurey's lemma

The "moreover" clause of Lemma 3.1 says: *there exist* `(U₁, …, U_k)` in `S` with
`‖X - k⁻¹ ∑ᵢ Uᵢ‖² ≤ 𝔼‖X - k⁻¹ ∑ᵢ Vᵢ‖²`.  Telgarsky proves it by the probabilistic method.

We give two developments.

1. `maureySamplingExistence`, for `X ∈ convexHull ℝ S`.  Here the representing law is finitely
   supported, so *no measure theory is needed at all*: the whole statement follows from a single
   finite averaging step, iterated.  This is the Jones (1992) / Barron (1993) greedy argument, and
   it is the form used, e.g., for the matrix-sketching bound in §16 of the notes, where `S` is a
   finite set of rank-one matrices.

2. `maureySamplingExistence_of_iid`, for `X = ∫ V dμ` the Bochner mean of an `S`-valued random
   variable.  This is the form Barron's theorem needs (the representing measure there is
   absolutely continuous, so `X` need not be a *finite* convex combination of points of `S`), and
   it is obtained from `maureySampling` by `MeasureTheory.exists_le_integral`.

Both are strictly stronger than a `closure (convexHull ℝ S)` statement would be — see the
counterexample recorded on `maureySamplingExistence`.
-/

section Maurey

variable {ι : Type*} {t : Finset ι} {w : ι → ℝ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Weighted first-moment method.**  If `w` is a probability vector on a finite index set `t`
and the `w`-average of `a` is at most `c`, then `a i ≤ c` for some `i ∈ t`.

This is the elementary, finitely-supported counterpart of `MeasureTheory.exists_le_integral`;
it is the only "probabilistic" ingredient of the greedy proof of Maurey's lemma. -/
theorem exists_le_of_weighted_sum_le {a : ι → ℝ} {c : ℝ}
    (hw₀ : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1)
    (h : ∑ i ∈ t, w i * a i ≤ c) : ∃ i ∈ t, a i ≤ c := by
  by_contra hcon
  push Not at hcon
  -- The weights sum to `1`, so at least one of them is strictly positive.
  obtain ⟨j, hjt, hj⟩ : ∃ j ∈ t, 0 < w j := by
    by_contra hall
    push Not at hall
    have := Finset.sum_nonpos hall
    rw [hw₁] at this
    linarith
  have hlt : ∑ i ∈ t, w i * c < ∑ i ∈ t, w i * a i :=
    Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (hcon i hi).le (hw₀ i hi))
      ⟨j, hjt, mul_lt_mul_of_pos_left (hcon j hjt) hj⟩
  rw [← Finset.sum_mul, hw₁, one_mul] at hlt
  linarith

/-- The `w`-average of `⟪g, X - zᵢ⟫` vanishes when `X` is the `w`-barycentre of the `zᵢ`.

This is the statement that the centred variable `V - 𝔼 V` has mean zero, and it is what makes
the linear term of the greedy step free of charge. -/
theorem sum_weight_inner_barycenter_sub_eq_zero {z : ι → H} {X : H}
    (hw₁ : ∑ i ∈ t, w i = 1) (hX : X = ∑ i ∈ t, w i • z i) (g : H) :
    ∑ i ∈ t, w i * inner ℝ g (X - z i) = 0 := by
  calc ∑ i ∈ t, w i * inner ℝ g (X - z i)
      = ∑ i ∈ t, (w i * inner ℝ g X - inner ℝ g (w i • z i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sub_right, real_inner_smul_right]
        ring
    _ = (∑ i ∈ t, w i) * inner ℝ g X - inner ℝ g (∑ i ∈ t, w i • z i) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← inner_sum]
    _ = 0 := by rw [hw₁, ← hX, one_mul, sub_self]

/-- **Bias–variance (parallel axis) identity.**  If `X` is the `w`-barycentre of the `zᵢ`, then

  `∑ᵢ wᵢ ‖zᵢ - X‖² = ∑ᵢ wᵢ ‖zᵢ‖² - ‖X‖²`,

i.e. `𝔼‖V - 𝔼 V‖² = 𝔼‖V‖² - ‖𝔼 V‖²`, for a finitely supported law `w`. -/
theorem sum_weight_norm_sub_barycenter_sq {z : ι → H} {X : H}
    (hw₁ : ∑ i ∈ t, w i = 1) (hX : X = ∑ i ∈ t, w i • z i) :
    ∑ i ∈ t, w i * ‖z i - X‖ ^ 2 = (∑ i ∈ t, w i * ‖z i‖ ^ 2) - ‖X‖ ^ 2 := by
  have hinner : ∑ i ∈ t, w i * inner ℝ (z i) X = ‖X‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [hX]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).symm
  calc ∑ i ∈ t, w i * ‖z i - X‖ ^ 2
      = ∑ i ∈ t, (w i * ‖z i‖ ^ 2 - 2 * (w i * inner ℝ (z i) X) + w i * ‖X‖ ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_sub_sq_real]
        ring
    _ = (∑ i ∈ t, w i * ‖z i‖ ^ 2) - 2 * (∑ i ∈ t, w i * inner ℝ (z i) X)
          + (∑ i ∈ t, w i) * ‖X‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i ∈ t, w i * ‖z i‖ ^ 2) - ‖X‖ ^ 2 := by rw [hinner, hw₁]; ring

/-- **Maurey's greedy step.**  Let `X` lie in the convex hull of `S`, with `‖u‖ ^ 2 ≤ B` on `S`,
and let `g : H` be arbitrary (in the application, `g` is the current approximation error).  Then
there is a *single* `u ∈ S` which simultaneously controls the linear and the quadratic term:

  `2 ⟪g, X - u⟫ + ‖X - u‖ ^ 2 ≤ B - ‖X‖ ^ 2`.

**Proof.**  Write `X = ∑ᵢ wᵢ zᵢ` as a finite convex combination of points `zᵢ ∈ S`.  The
`w`-average of the left-hand side is
  `2 · 0 + (∑ᵢ wᵢ‖zᵢ‖² - ‖X‖²) ≤ B - ‖X‖²`
by `sum_weight_inner_barycenter_sub_eq_zero` and `sum_weight_norm_sub_barycenter_sq`; now apply
`exists_le_of_weighted_sum_le`.

This one lemma is the entire content of Maurey's lemma: iterating it `k` times gives the
`O(1/k)` rate, because the linear term absorbs exactly the accumulated error. -/
theorem exists_mem_maurey_step {S : Set H} {X : H} (hX : X ∈ convexHull ℝ S)
    {B : ℝ} (hB : ∀ u ∈ S, ‖u‖ ^ 2 ≤ B) (g : H) :
    ∃ u ∈ S, 2 * inner ℝ g (X - u) + ‖X - u‖ ^ 2 ≤ B - ‖X‖ ^ 2 := by
  rw [convexHull_eq] at hX
  obtain ⟨ι', t, w, z, hw₀, hw₁, hz, hcm⟩ := hX
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hcm
  have hXeq : X = ∑ i ∈ t, w i • z i := hcm.symm
  have key : ∑ i ∈ t, w i * (2 * inner ℝ g (X - z i) + ‖X - z i‖ ^ 2) ≤ B - ‖X‖ ^ 2 := by
    have hsplit : ∑ i ∈ t, w i * (2 * inner ℝ g (X - z i) + ‖X - z i‖ ^ 2)
        = 2 * (∑ i ∈ t, w i * inner ℝ g (X - z i)) + ∑ i ∈ t, w i * ‖z i - X‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_sub_rev]
      ring
    rw [hsplit, sum_weight_inner_barycenter_sub_eq_zero hw₁ hXeq g,
      sum_weight_norm_sub_barycenter_sq hw₁ hXeq]
    have hmoment : ∑ i ∈ t, w i * ‖z i‖ ^ 2 ≤ B := by
      calc ∑ i ∈ t, w i * ‖z i‖ ^ 2
          ≤ ∑ i ∈ t, w i * B :=
            Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hB _ (hz i hi)) (hw₀ i hi)
        _ = B := by rw [← Finset.sum_mul, hw₁, one_mul]
    linarith
  obtain ⟨i, hit, hi⟩ := exists_le_of_weighted_sum_le hw₀ hw₁ key
  exact ⟨z i, hz i hit, hi⟩

/-- Maurey's lemma in *unnormalised* form: there are `u₁, …, u_k ∈ S` with

  `‖k • X - ∑ᵢ uᵢ‖² ≤ k (B - ‖X‖²)`.

Stated this way it is division-free and holds for every `k : ℕ`, including `k = 0`, which makes
it a clean target for induction.  `maureySamplingExistence` is the normalised corollary.

**Proof.**  Induction on `k`.  For `k = 0` both sides are `0`.  For the step, let
`g := k • X - ∑ᵢ≤k uᵢ` be the current (unnormalised) error and pick `v ∈ S` from
`exists_mem_maurey_step` applied to this `g`.  Then

  `‖(k+1) • X - (∑ᵢ uᵢ + v)‖² = ‖g + (X - v)‖²`
      `= ‖g‖² + 2⟪g, X - v⟫ + ‖X - v‖²`
      `≤ k (B - ‖X‖²) + (B - ‖X‖²) = (k+1)(B - ‖X‖²)`,

the inequality being the induction hypothesis plus the greedy step.  Note how the cross term
`2⟪g, X - v⟫` — which is exactly the term that vanishes *in expectation* in the probabilistic
proof — is here absorbed by the greedy choice of `v`. -/
theorem exists_mem_norm_nsmul_sub_sum_sq_le {S : Set H} {X : H} (hX : X ∈ convexHull ℝ S)
    {B : ℝ} (hB : ∀ u ∈ S, ‖u‖ ^ 2 ≤ B) (k : ℕ) :
    ∃ u : Fin k → H, (∀ i, u i ∈ S) ∧
      ‖(k : ℝ) • X - ∑ i, u i‖ ^ 2 ≤ k * (B - ‖X‖ ^ 2) := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ k ih =>
      obtain ⟨u, hu, hbound⟩ := ih
      obtain ⟨v, hv, hstep⟩ :=
        exists_mem_maurey_step hX hB ((k : ℝ) • X - ∑ i, u i)
      refine ⟨Fin.snoc u v, ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => simpa using hv
        | cast i => simpa using hu i
      · have hsum : ∑ i, (Fin.snoc u v : Fin (k + 1) → H) i = (∑ i, u i) + v := by
          rw [Fin.sum_univ_castSucc]
          simp
        have hsplit : ((k : ℕ) + 1 : ℝ) • X - ∑ i, (Fin.snoc u v : Fin (k + 1) → H) i
            = ((k : ℝ) • X - ∑ i, u i) + (X - v) := by
          rw [hsum, add_smul, one_smul]
          abel
        rw [Nat.cast_succ, hsplit, norm_add_sq_real]
        linarith
end Maurey

section MaureyExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Lemma 3.1, existence form** (Maurey; Pisier 1980).
If `X` lies in the convex hull of `S` and `‖u‖ ^ 2 ≤ B` for every `u ∈ S`, then for every `k ≥ 1`
there exist `u₁, …, u_k ∈ S` with

  `‖X - (1/k) ∑ᵢ uᵢ‖² ≤ (B - ‖X‖²) / k ≤ B / k`.

The bound `(B - ‖X‖²)/k` is the sharp one produced by the proof (it is `𝔼‖V - X‖²/k`, cf. the
computation in the notes); `‖X‖² ≥ 0` gives the advertised `B/k`.

**Warning (do not weaken `convexHull` to `closure (convexHull …)`).**  The statement becomes
*false*.  In `ℓ²` with orthonormal basis `(eₙ)`, put `vₙ := (1/n) • e₀ + √(1 - 1/n²) • eₙ` for
`n ≥ 1` and `S := {vₙ}`.  Every `‖vₙ‖ = 1`, so `B = 1` is optimal.  The averages
`m⁻¹ ∑_{n ≤ m} vₙ` have squared norm `m⁻²(m + O(log² m)) → 0`, so `0 ∈ closure (convexHull ℝ S)`.
Yet `⟪vₙ, vₘ⟫ = 1/(nm) > 0` for all `n, m`, so for `k = 2` *every* choice gives
`‖2⁻¹(vₙ + vₘ)‖² = 1/2 + 1/(2nm) > 1/2 = B/k`.  (What is true for the closure is the same bound
with an arbitrary `ε > 0` slack, or the exact bound when `X` is a genuine Bochner mean of an
`S`-valued random variable — see `maureySamplingExistence_of_iid`.) -/
theorem maureySamplingExistence {S : Set H} {X : H} (hX : X ∈ convexHull ℝ S)
    {B : ℝ} (hB : ∀ u ∈ S, ‖u‖ ^ 2 ≤ B) {k : ℕ} (hk : 0 < k) :
    ∃ u : Fin k → H, (∀ i, u i ∈ S) ∧
      ‖X - (1 / k : ℝ) • ∑ i, u i‖ ^ 2 ≤ (B - ‖X‖ ^ 2) / k := by
  obtain ⟨u, hu, hbound⟩ := exists_mem_norm_nsmul_sub_sum_sq_le hX hB k
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨u, hu, ?_⟩
  have hfactor : X - (1 / k : ℝ) • ∑ i, u i = (1 / k : ℝ) • ((k : ℝ) • X - ∑ i, u i) := by
    rw [smul_sub, smul_smul, one_div, inv_mul_cancel₀ hkpos.ne', one_smul]
  rw [hfactor, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hkpos]
  nlinarith [mul_le_mul_of_nonneg_right hbound hkpos.le, hkpos]

/-- The version of `maureySamplingExistence` advertised in the notes: the bound is `B / k` with
`B = sup_{u ∈ S} ‖u‖²`. -/
theorem maureySamplingExistence_le_div {S : Set H} {X : H} (hX : X ∈ convexHull ℝ S)
    {B : ℝ} (hB : ∀ u ∈ S, ‖u‖ ^ 2 ≤ B) {k : ℕ} (hk : 0 < k) :
    ∃ u : Fin k → H, (∀ i, u i ∈ S) ∧ ‖X - (1 / k : ℝ) • ∑ i, u i‖ ^ 2 ≤ B / k := by
  obtain ⟨u, hu, hbound⟩ := maureySamplingExistence hX hB hk
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  refine ⟨u, hu, hbound.trans ?_⟩
  rw [div_le_div_iff₀ hkpos hkpos]
  nlinarith [sq_nonneg ‖X‖, hkpos]

omit [InnerProductSpace ℝ H] in
/-- `‖u‖ ^ 2 ≤ ⨆ v ∈ S, ‖v‖ ^ 2` for `u ∈ S`, provided the squared norms on `S` are bounded above.

The `BddAbove` hypothesis is genuinely needed: `Real.sSup` of a set unbounded above is the junk
value `0`. -/
theorem norm_sq_le_biSup {S : Set H} (hbdd : BddAbove ((fun u => ‖u‖ ^ 2) '' S))
    {u : H} (hu : u ∈ S) : ‖u‖ ^ 2 ≤ ⨆ v ∈ S, ‖v‖ ^ 2 := by
  obtain ⟨b, hb⟩ := hbdd
  have hbdd' : BddAbove (Set.range fun v : H => ⨆ _ : v ∈ S, ‖v‖ ^ 2) := by
    refine ⟨max b 0, ?_⟩
    rintro x ⟨v, rfl⟩
    dsimp only
    by_cases hv : v ∈ S
    · rw [ciSup_pos (f := fun _ : v ∈ S => ‖v‖ ^ 2) hv]
      exact le_max_of_le_left (hb ⟨v, hv, rfl⟩)
    · have : IsEmpty (v ∈ S) := ⟨hv⟩
      rw [Real.iSup_of_isEmpty (f := fun _ : v ∈ S => ‖v‖ ^ 2)]
      exact le_max_right _ _
  calc ‖u‖ ^ 2 = ⨆ _ : u ∈ S, ‖u‖ ^ 2 := (ciSup_pos (f := fun _ : u ∈ S => ‖u‖ ^ 2) hu).symm
    _ ≤ ⨆ v, ⨆ _ : v ∈ S, ‖v‖ ^ 2 := le_ciSup hbdd' u

/-- **Lemma 3.1, existence form, with the supremum spelled out** — the literal statement of the
"moreover" clause of Lemma 3.1 in Telgarsky's notes, for `X ∈ convexHull ℝ S`. -/
theorem maureySamplingExistence_iSup {S : Set H} {X : H} (hX : X ∈ convexHull ℝ S)
    (hbdd : BddAbove ((fun u => ‖u‖ ^ 2) '' S)) {k : ℕ} (hk : 0 < k) :
    ∃ u : Fin k → H, (∀ i, u i ∈ S) ∧
      ‖X - (1 / k : ℝ) • ∑ i, u i‖ ^ 2 ≤ (⨆ u ∈ S, ‖u‖ ^ 2) / k :=
  maureySamplingExistence_le_div hX (fun _ hu => norm_sq_le_biSup hbdd hu) hk

/-- **Lemma 3.1, existence form, for a Bochner mean.**
This is the form used by Barron's theorem: `X = 𝔼 V` where `V` is an `S`-valued random variable
whose law need not be finitely supported (so `X` need not lie in `convexHull ℝ S`, only in its
closure).  Here the probabilistic method really is needed, and it is exactly
`MeasureTheory.exists_le_integral`: an integrable function is `≤` its own mean somewhere.

**Proof.**  `maureySampling` bounds `𝔼‖X - k⁻¹ ∑ᵢ Vᵢ‖²` by `𝔼‖V‖² / k`.  The integrand is
integrable (it is `‖F‖²` for `F ∈ L²`), so some sample point `ω₀` realises a value at most the
mean; take `uᵢ := Vᵢ(ω₀)`, which lies in `S` by `hVi_mem`. -/
theorem maureySamplingExistence_of_iid
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
    {μ_prob : Measure Ω} [IsProbabilityMeasure μ_prob]
    {S : Set H} {V : Ω → H} (hV_L2 : MemLp V 2 μ_prob)
    {k : ℕ} (hk : 0 < k)
    {Vᵢ : Fin k → Ω → H}
    (hVi_mem : ∀ i ω, Vᵢ i ω ∈ S)
    (hVi_L2 : ∀ i, MemLp (Vᵢ i) 2 μ_prob)
    (hVi_indep : iIndepFun (m := fun _ => inferInstance) Vᵢ μ_prob)
    (hVi_map : ∀ i, Measure.map (Vᵢ i) μ_prob = Measure.map V μ_prob) :
    ∃ u : Fin k → H, (∀ i, u i ∈ S) ∧
      ‖(∫ ω, V ω ∂μ_prob) - (1 / k : ℝ) • ∑ i, u i‖ ^ 2 ≤ (∫ ω, ‖V ω‖ ^ 2 ∂μ_prob) / k := by
  set X : H := ∫ ω, V ω ∂μ_prob with hXdef
  -- The error process `ω ↦ X - k⁻¹ ∑ᵢ Vᵢ ω` lies in `L²`, hence its squared norm is integrable.
  have hF_L2 : MemLp (fun ω => X - (1 / k : ℝ) • ∑ i, Vᵢ i ω) 2 μ_prob := by
    have hsum : MemLp (fun ω => ∑ i, Vᵢ i ω) 2 μ_prob := by
      have hfun : (fun ω => ∑ i, Vᵢ i ω) = ∑ i, Vᵢ i := by ext ω; simp
      rw [hfun]
      exact memLp_finsetSum' Finset.univ fun i _ => hVi_L2 i
    exact (MeasureTheory.memLp_const X).sub (hsum.const_smul _)
  have hint : Integrable (fun ω => ‖X - (1 / k : ℝ) • ∑ i, Vᵢ i ω‖ ^ 2) μ_prob :=
    (memLp_two_iff_integrable_sq_norm hF_L2.aestronglyMeasurable).mp hF_L2
  obtain ⟨ω₀, hω₀⟩ := MeasureTheory.exists_le_integral hint
  exact ⟨fun i => Vᵢ i ω₀, fun i => hVi_mem i ω₀,
    hω₀.trans (maureySampling hV_L2 hk hVi_L2 hVi_indep hVi_map)⟩

end MaureyExistence

/-! ### Maurey in `L₂(P)`, stated with integrals

Issue 1 of the notes: "what is the appropriate Hilbert space?  We'll use `⟪f, g⟫ = ∫ f g dP`."

Formally one could take `H := MeasureTheory.Lp ℝ 2 P` and feed it to `maureySampling`.  We
deliberately do *not*: `Lp` elements are a.e.-equivalence classes, and turning a family
`F : Ω_w → Ω_x → ℝ` into a *measurable* map `Ω_w → Lp ℝ 2 P` is a substantial amount of
bookkeeping that contributes nothing mathematically.

Instead we state Maurey's lemma for `L₂(P)` directly in terms of integrals.  Fubini reduces the
whole statement to the *scalar* variance-of-the-sample-mean identity, applied separately at each
`x`, which is much cheaper: for fixed `x` the samples `F(wᵢ)(x)` are iid reals with mean `f x`.
-/

section L2Maurey

variable {Ω_w : Type*} [MeasurableSpace Ω_w] {Ω_x : Type*} [MeasurableSpace Ω_x]

/-- A jointly measurable family of atoms in `L²(P)` whose energy is a.e. bounded is in
`L²(ν × P)`. -/
private lemma memLp_uncurry_of_ae_integral_sq_le (ν : Measure Ω_w) [IsProbabilityMeasure ν]
    (P : Measure Ω_x) [IsFiniteMeasure P] {F : Ω_w → Ω_x → ℝ}
    (hF_meas : Measurable (Function.uncurry F)) (hF_L2 : ∀ w, MemLp (F w) 2 P)
    {C : ℝ} (hC : ∀ᵐ w ∂ν, ∫ x, F w x ^ 2 ∂P ≤ C) :
    MemLp (Function.uncurry F) 2 (ν.prod P) := by
  have h2 : Measurable fun p => Function.uncurry F p ^ 2 := hF_meas.pow_const 2
  rw [memLp_two_iff_integrable_sq hF_meas.aestronglyMeasurable,
    integrable_prod_iff h2.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun w => (hF_L2 w).integrable_sq, Integrable.of_bound
    h2.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable C ?_⟩
  filter_upwards [hC] with w hw
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simpa only [Function.uncurry_apply_pair, norm_pow, Real.norm_eq_abs, sq_abs] using hw

/-- If the atoms `F w` are in `L²(P)` with a.e. bounded energy, so is their mean `f`. -/
lemma L2_mean_of_L2 {Ω_w Ω_x : Type*} [MeasurableSpace Ω_w] [MeasurableSpace Ω_x]
    (ν : Measure Ω_w) [IsProbabilityMeasure ν] (P : Measure Ω_x) [IsFiniteMeasure P]
    (F : Ω_w → Ω_x → ℝ) (f : Ω_x → ℝ)
    (hF_meas : Measurable (Function.uncurry F))
    (hF_L2 : ∀ w, MemLp (F w) 2 P)
    (hmean : ∀ x, ∫ w, F w x ∂ν = f x)
    {C : ℝ} (hC : ∀ᵐ w ∂ν, ∫ x, F w x ^ 2 ∂P ≤ C) :
    MemLp f 2 P := by
  have h2 := (memLp_uncurry_of_ae_integral_sq_le ν P hF_meas hF_L2 hC).integrable_sq
  have hf : AEStronglyMeasurable f P := by
    rw [← funext hmean]
    exact (hF_meas.stronglyMeasurable.integral_prod_left' (μ := ν)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hf]
  refine h2.integral_prod_right.mono' (hf.pow 2) ?_
  filter_upwards [h2.prod_left_ae] with x hx
  have hx2 : MemLp (fun w => F w x) 2 ν := (memLp_two_iff_integrable_sq
    (hF_meas.comp measurable_prodMk_right).aestronglyMeasurable).2 hx
  have hvar := variance_nonneg (fun w => F w x) ν
  rw [variance_eq_sub hx2, hmean x] at hvar
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sub_nonneg.1 hvar

/-- **Maurey's bound at one point**: the mean squared error of an average of `k` independent atoms
evaluated at `x` is at most the second moment of one atom over `k`. -/
lemma pointwise_maurey_bound {Ω_w Ω_x : Type*} [MeasurableSpace Ω_w]
    (ν : Measure Ω_w) [IsProbabilityMeasure ν] (F : Ω_w → Ω_x → ℝ) (f : Ω_x → ℝ)
    (x : Ω_x) (hx : MemLp (fun w => F w x) 2 ν)
    (hmean : ∫ w, F w x ∂ν = f x)
    {k : ℕ} (hk : 0 < k) :
    let μ_prob := Measure.pi (fun _ : Fin k => ν)
    ∫ ω : Fin k → Ω_w, (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂μ_prob ≤
      (∫ w, F w x ^ 2 ∂ν) / k := by
  intro μ_prob
  have : NeZero k := ⟨hk.ne'⟩
  have key := integral_norm_sq_average_pi_sub_le (n := k) hx
  simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul, hmean] at key
  simpa only [one_div, sub_sq_comm] using key

/-- **Maurey's lemma in `L₂(P)`, existence form.**
Let `ν` be a probability measure on a parameter space `Ω_w`, let `F w : Ω_x → ℝ` be an `L₂(P)`
atom for each `w`, and let `f` be the mean of the atoms, `f x = ∫ F w x dν(w)`. If almost every
atom has `L₂(P)` energy at most `C`, then for each `k ≥ 1` there are `k` parameters, all avoiding
a prescribed `ν`-null set `N`, with `‖f - k⁻¹ ∑ᵢ F(wᵢ)‖²_{L₂(P)} ≤ C / k`.

The proof averages the error over `ν^k`, exchanges the integrals, applies
`pointwise_maurey_bound` at each `x`, and picks a sample at most as large as the average. -/
theorem exists_le_integral_sq_of_mean
    (ν : Measure Ω_w) [IsProbabilityMeasure ν] (P : Measure Ω_x) [IsFiniteMeasure P]
    (F : Ω_w → Ω_x → ℝ) (f : Ω_x → ℝ)
    (hF_meas : Measurable (Function.uncurry F))
    (hF_L2 : ∀ w, MemLp (F w) 2 P)
    (hmean : ∀ x, ∫ w, F w x ∂ν = f x)
    {C : ℝ} (hC : ∀ᵐ w ∂ν, ∫ x, F w x ^ 2 ∂P ≤ C)
    {N : Set Ω_w} (hN : ν N = 0)
    {k : ℕ} (hk : 0 < k) :
    ∃ w : Fin k → Ω_w, (∀ i, w i ∉ N) ∧
      ∫ x, (f x - (1 / k : ℝ) * ∑ i, F (w i) x) ^ 2 ∂P ≤ C / k := by
  have h := memLp_uncurry_of_ae_integral_sq_le ν P hF_meas hF_L2 hC
  have h2 := h.integrable_sq
  set μ := Measure.pi (fun _ : Fin k => ν) with hμ
  have hg : MemLp (fun p : (Fin k → Ω_w) × Ω_x => f p.2 - (1 / k : ℝ) * ∑ i, F (p.1 i) p.2) 2
      (μ.prod P) :=
    ((L2_mean_of_L2 ν P F f hF_meas hF_L2 hmean hC).comp_snd μ).sub
      ((memLp_finsetSum _ fun i _ => h.comp_measurePreserving
        ((measurePreserving_eval _ i).prod (MeasurePreserving.id P))).const_mul _)
  have hsq := hg.integrable_sq
  have hbound : ∫ ω, ∫ x, (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂P ∂μ ≤ C / k := by
    rw [integral_integral_swap hsq]
    calc ∫ x, ∫ ω, (f x - (1 / k : ℝ) * ∑ i, F (ω i) x) ^ 2 ∂μ ∂P
        ≤ ∫ x, (∫ w, F w x ^ 2 ∂ν) / k ∂P := by
          refine integral_mono_ae hsq.integral_prod_right (h2.integral_prod_right.div_const _) ?_
          filter_upwards [h2.prod_left_ae] with x hx
          exact pointwise_maurey_bound ν F f x ((memLp_two_iff_integrable_sq
            (hF_meas.comp measurable_prodMk_right).aestronglyMeasurable).2 hx) (hmean x) hk
      _ ≤ C / k := by
          rw [integral_div, ← integral_integral_swap (f := fun w x => F w x ^ 2) h2]
          gcongr
          exact (integral_mono_ae h2.integral_prod_left (integrable_const C) hC).trans_eq (by simp)
  have hgood : ∀ᵐ ω ∂μ, ∀ i, ω i ∉ N := ae_all_iff.2 fun i =>
    (measurePreserving_eval _ i).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 hN)
  obtain ⟨ω, hω, hle⟩ := exists_notMem_null_le_integral hsq.integral_prod_left (ae_iff.1 hgood)
  exact ⟨ω, not_not.1 hω, hle.trans hbound⟩

end L2Maurey

/-! ### Maurey for signed measures (Lemma 3.2)

Following the notes, a *signed sample* is a pair `(w, s)` consisting of a parameter `w` and a
sign `s ∈ {±1}`, drawn from the normalized measure `μ_tilde` built out of the Jordan decomposition
`μ = μ₊ - μ₋`:

  `Pr[s = +1] = ‖μ₊‖₁ / ‖μ‖₁`, then `w ∼ μ_s / ‖μ_s‖₁`, and output
  `g_tilde(·; w, s) = s ‖μ‖₁ g(·; w)`.

**Refactor note.**  The signed sample used to be a bespoke `structure SignedSample (p : ℕ)` with
`weight : Fin p → ℝ`.  It is replaced here by the plain product `W × Bool` over an *abstract*
measurable parameter space `W`, for three reasons.
* A bespoke structure carries no `MeasurableSpace` instance, so it cannot be the codomain of a
  `Measure.map` — and the whole construction of `μ_tilde` is a pushforward.  (This is also the trap
  recorded in `docs/lessons_learned.md` §12, "Set Mapping with Custom Structures".)
* `W × Bool` gets `MeasurableSpace`, `BorelSpace`, … for free by instance inference.
* Abstracting `Fin p → ℝ` to `W` costs nothing and matches the notes, which remark that the
  parameter space is `ℝᵖ` only "since we might bake in biases and other feature mappings".
-/

section SignedMaurey

open MeasureTheory.SignedMeasure

variable {W : Type*} [MeasurableSpace W]

/-- The `±1` value attached to the `Bool` half of a signed sample: `true ↦ 1`, `false ↦ -1`. -/
def signWeight (s : Bool) : ℝ := if s then 1 else -1

@[simp] lemma signWeight_true : signWeight true = 1 := rfl

@[simp] lemma signWeight_false : signWeight false = -1 := rfl

@[simp] lemma signWeight_sq (s : Bool) : signWeight s ^ 2 = 1 := by
  cases s <;> norm_num [signWeight]

lemma measurable_signWeight : Measurable signWeight := measurable_of_countable _

/-- The total mass `‖μ‖₁ = ‖μ₊‖₁ + ‖μ₋‖₁` of a signed measure, as a real number.

This is `μ.totalVariation Set.univ`, pushed to `ℝ`; `SignedMeasure.totalVariation` is by
definition `μ₊ + μ₋`, so this agrees with the notes' `‖μ‖₁`. -/
noncomputable def totalMass (μ : SignedMeasure W) : ℝ := (μ.totalVariation Set.univ).toReal

/-- `‖μ‖₁ = ‖μ₊‖₁ + ‖μ₋‖₁`: the notes' formula for the total mass. -/
lemma totalMass_eq_add (μ : SignedMeasure W) :
    totalMass μ = (μ.toJordanDecomposition.posPart Set.univ).toReal
      + (μ.toJordanDecomposition.negPart Set.univ).toReal := by
  have h := μ.toJordanDecomposition.posPart_finite
  have h' := μ.toJordanDecomposition.negPart_finite
  rw [totalMass, SignedMeasure.totalVariation, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

lemma totalMass_nonneg (μ : SignedMeasure W) : 0 ≤ totalMass μ := ENNReal.toReal_nonneg

/-- A nonzero signed measure has strictly positive total mass.

Proof: if `‖μ‖₁ = 0`, then by monotonicity `μ.totalVariation i = 0` for *every* measurable `i`,
so `μ i = 0` by `SignedMeasure.null_of_totalVariation_zero`, so `μ = 0`. -/
lemma totalMass_pos {μ : SignedMeasure W} (hμ : μ ≠ 0) : 0 < totalMass μ := by
  have := μ.toJordanDecomposition.posPart_finite
  have := μ.toJordanDecomposition.negPart_finite
  have hfin : μ.totalVariation Set.univ ≠ ⊤ := by
    rw [SignedMeasure.totalVariation]
    exact measure_ne_top _ _
  rw [totalMass, ENNReal.toReal_pos_iff]
  refine ⟨pos_iff_ne_zero.mpr ?_, lt_top_iff_ne_top.mpr hfin⟩
  intro h
  refine hμ (MeasureTheory.VectorMeasure.ext fun i hi => ?_)
  have hle : μ.totalVariation i ≤ μ.totalVariation Set.univ := measure_mono (Set.subset_univ i)
  have hzero : μ.totalVariation i = 0 := le_antisymm (h ▸ hle) zero_le
  simpa using SignedMeasure.null_of_totalVariation_zero μ hzero

/-- The normalized sampling distribution `μ_tilde` on signed samples `W × Bool`, obtained by pushing
`μ₊` forward along `w ↦ (w, true)`, `μ₋` forward along `w ↦ (w, false)`, and normalizing by the
total mass.

Marginalizing out the sign recovers `Pr[s = +1] = ‖μ₊‖₁ / ‖μ‖₁` and, conditionally on the sign,
`w ∼ μ_s / ‖μ_s‖₁`, exactly as in the notes. -/
noncomputable def jordanSample (μ : SignedMeasure W) : Measure (W × Bool) :=
  (μ.totalVariation Set.univ)⁻¹ •
    (μ.toJordanDecomposition.posPart.map (fun w => (w, true))
      + μ.toJordanDecomposition.negPart.map (fun w => (w, false)))

/-- `μ_tilde` is a probability measure (for `μ ≠ 0`).

Informal proof: the two pushforwards have total masses `‖μ₊‖₁` and `‖μ₋‖₁` (pushforward along a
measurable map preserves the mass of the whole space), so the unnormalized measure has mass
`‖μ‖₁ = μ.totalVariation univ`, which is nonzero (`totalMass_pos`) and finite; scaling by its
inverse gives mass `1`. -/
instance isProbabilityMeasure_jordanSample {μ : SignedMeasure W} [NeZero μ] :
    IsProbabilityMeasure (jordanSample μ) := by
  constructor
  have := μ.toJordanDecomposition.posPart_finite
  have := μ.toJordanDecomposition.negPart_finite
  have h_meas_true : Measurable (fun w : W => (w, true)) :=
    Measurable.prodMk measurable_id measurable_const
  have h_meas_false : Measurable (fun w : W => (w, false)) :=
    Measurable.prodMk measurable_id measurable_const
  have h_pos := μ.toJordanDecomposition.posPart.map_apply h_meas_true
    (MeasurableSet.univ : MeasurableSet Set.univ)
  have h_neg := μ.toJordanDecomposition.negPart.map_apply h_meas_false
    (MeasurableSet.univ : MeasurableSet Set.univ)
  dsimp [jordanSample]
  simp only [smul_apply, add_apply, smul_eq_mul]
  rw [h_pos, h_neg]
  simp only [Set.preimage_univ]
  change (μ.totalVariation Set.univ)⁻¹ * (μ.totalVariation Set.univ) = 1
  rw [ENNReal.inv_mul_cancel]
  · intro h_zero
    have hne : μ ≠ 0 := NeZero.ne μ
    have hpos : 0 < (μ.totalVariation Set.univ).toReal := totalMass_pos hne
    revert hpos
    rw [h_zero]
    simp
  · change μ.toJordanDecomposition.posPart Set.univ + μ.toJordanDecomposition.negPart Set.univ ≠ ⊤
    have h1 := measure_ne_top μ.toJordanDecomposition.posPart Set.univ
    have h2 := measure_ne_top μ.toJordanDecomposition.negPart Set.univ
    exact ENNReal.add_ne_top.mpr ⟨h1, h2⟩

/-- The `μ_tilde`-integral splits over the two parts of the Jordan decomposition:

  `∫ f dμ_tilde = ‖μ‖₁⁻¹ ( ∫ f(w, +1) dμ₊(w) + ∫ f(w, -1) dμ₋(w) )`.

Informal proof: `MeasureTheory.integral_smul_measure` peels off the scalar,
`MeasureTheory.integral_add_measure` splits the sum, and `MeasureTheory.integral_map` (with the
measurable embeddings `w ↦ (w, true)` and `w ↦ (w, false)`) rewrites each pushforward integral.
Note `ENNReal.toReal_inv` is needed to turn the `ℝ≥0∞` scalar into `(totalMass μ)⁻¹`. -/
lemma integral_jordanSample {μ : SignedMeasure W} (f : W × Bool → ℝ)
    (hf_pos : Integrable (fun w => f (w, true)) μ.toJordanDecomposition.posPart)
    (hf_neg : Integrable (fun w => f (w, false)) μ.toJordanDecomposition.negPart) :
    ∫ z, f z ∂(jordanSample μ)
      = (totalMass μ)⁻¹ * ((∫ w, f (w, true) ∂μ.toJordanDecomposition.posPart)
          + ∫ w, f (w, false) ∂μ.toJordanDecomposition.negPart) := by
  dsimp [jordanSample]
  rw [MeasureTheory.integral_smul_measure]
  rw [MeasureTheory.integral_add_measure]
  · congr 1
    · exact ENNReal.toReal_inv (μ.totalVariation Set.univ)
    · congr 1
      · exact (measurableEmbedding_prod_mk_right true).integral_map f
      · exact (measurableEmbedding_prod_mk_right false).integral_map f
  · exact ((measurableEmbedding_prod_mk_right true).integrable_map_iff).mpr hf_pos
  · exact ((measurableEmbedding_prod_mk_right false).integrable_map_iff).mpr hf_neg

/-- The integral of `g` against a *signed* measure, defined through the Jordan decomposition:
`∫ g dμ := ∫ g dμ₊ - ∫ g dμ₋`.

Mathlib has no Bochner integral against a `SignedMeasure` (only `VectorMeasure.withDensityᵥ`),
so we introduce it here.  Everything downstream is stated in terms of this. -/
noncomputable def signedIntegral (μ : SignedMeasure W) (g : W → ℝ) : ℝ :=
  (∫ w, g w ∂μ.toJordanDecomposition.posPart) - ∫ w, g w ∂μ.toJordanDecomposition.negPart

/-- The rescaled atom `g_tilde(·; w, s) = s · ‖μ‖₁ · g(w)` attached to a signed sample `z = (w, s)`.
This is the random element of `L₂(P)` that Maurey's lemma is applied to. -/
noncomputable def rescaled (μ : SignedMeasure W) (g : W → ℝ) (z : W × Bool) : ℝ :=
  signWeight z.2 * totalMass μ * g z.1

/-- **"This sampling procedure has the correct mean"** (the display just before Lemma 3.2).

  `𝔼_{(w,s) ∼ μ_tilde} [ s ‖μ‖₁ g(w) ] = ∫ g dμ₊ - ∫ g dμ₋ = ∫ g dμ`.

Informal proof.  By `integral_jordanSample` applied to `f = rescaled μ g`,

  `𝔼 g_tilde = ‖μ‖₁⁻¹ ( ∫ (+1)·‖μ‖₁·g dμ₊ + ∫ (-1)·‖μ‖₁·g dμ₋ )`
       `= ‖μ‖₁⁻¹ · ‖μ‖₁ · ( ∫ g dμ₊ - ∫ g dμ₋ )`
       `= signedIntegral μ g`,

using `integral_const_mul` on each piece and `‖μ‖₁ ≠ 0` (`totalMass_pos`) to cancel.
This is the *only* place the specific normalization of `μ_tilde` is used. -/
lemma integral_rescaled {μ : SignedMeasure W} (hμ : μ ≠ 0) (g : W → ℝ)
    (hg_pos : Integrable g μ.toJordanDecomposition.posPart)
    (hg_neg : Integrable g μ.toJordanDecomposition.negPart) :
    ∫ z, rescaled μ g z ∂(jordanSample μ) = signedIntegral μ g := by
  have Hpos : Integrable (fun w => rescaled μ g (w, true)) μ.toJordanDecomposition.posPart := by
    simp_rw [rescaled, signWeight_true, one_mul]
    exact hg_pos.const_mul (totalMass μ)
  have Hneg : Integrable (fun w => rescaled μ g (w, false)) μ.toJordanDecomposition.negPart := by
    simp_rw [rescaled, signWeight_false, neg_mul, one_mul]
    exact (hg_neg.const_mul (totalMass μ)).neg
  rw [integral_jordanSample (rescaled μ g) Hpos Hneg]
  simp_rw [rescaled, signWeight_true, signWeight_false, one_mul, neg_one_mul, neg_mul]
  rw [MeasureTheory.integral_neg]
  simp_rw [← smul_eq_mul]
  rw [MeasureTheory.integral_smul, MeasureTheory.integral_smul]
  simp_rw [smul_eq_mul]
  rw [← sub_eq_add_neg, ← mul_sub, ← mul_assoc]
  have Hmass : totalMass μ ≠ 0 := (totalMass_pos hμ).ne'
  rw [inv_mul_cancel₀ Hmass, one_mul]
  rfl

/-- The second moment of an atom is `‖μ‖₁²` times that of `g(w)`:
`(g_tilde(x; w, s))² = ‖μ‖₁² · g(w)(x)²`, since `s² = 1`. -/
lemma rescaled_sq (μ : SignedMeasure W) (g : W → ℝ) (z : W × Bool) :
    rescaled μ g z ^ 2 = totalMass μ ^ 2 * g z.1 ^ 2 := by
  simp only [rescaled, mul_pow, signWeight_sq]
  ring

/-- **Lemma 3.2** (Maurey for signed measures; Telgarsky 2021).
Let μ be a nonzero signed measure on S ⊆ ℝᵖ and write
  g(x) := ∫ g(x;w) dμ(w).
Let P be a probability measure on x and (w_tilde₁, …, w_tildeₖ) be iid draws from the
normalized distribution derived from the Jordan decomposition of μ. Then

  𝔼[‖g - (1/k) ∑ᵢ g_tilde(·; w_tildeᵢ)‖²_{L₂(P)}] ≤ ‖μ‖₁² · sup_{w ∈ S} ‖g(·;w)‖²_{L₂(P)} / k.

**Proof sketch.** The Jordan decomposition gives μ = μ₊ - μ₋. We define a probability
distribution on pairs (s, w) with s ∈ {±1} by:
  P[s = +1] = ‖μ₊‖₁ / ‖μ‖₁, then sample w ~ μ_s/‖μ_s‖₁.
Then g_tilde(x;(s,w)) = s‖μ‖₁g(x;w) has the correct mean 𝔼[g_tilde(x;(s,w))] = g(x),
and ‖g_tilde‖²_{L₂(P)} ≤ ‖μ‖₁² sup_w ‖g(·;w)‖²_{L₂(P)}.
Apply the standard Maurey lemma to the Hilbert space L₂(P). -/
theorem maureySamplingSignedMeasure
    {Ω_x : Type*} {mΩ_x : MeasurableSpace Ω_x}
    (P : Measure Ω_x) [IsFiniteMeasure P]
    {μ : SignedMeasure W} (hμ : μ ≠ 0)
    {S : Set W} (hS : MeasurableSet S) (hS_supp : μ.totalVariation Sᶜ = 0)
    (g : W → Ω_x → ℝ)
    (hg_meas : Measurable (Function.uncurry g))
    (hg_L2 : ∀ w, MemLp (g w) 2 P)
    (hg_int_pos : ∀ x, Integrable (fun w => g w x) μ.toJordanDecomposition.posPart)
    (hg_int_neg : ∀ x, Integrable (fun w => g w x) μ.toJordanDecomposition.negPart)
    {B : ℝ} (hB : ∀ w ∈ S, ∫ x, g w x ^ 2 ∂P ≤ B)
    {k : ℕ} (hk : 0 < k) :
    ∃ ws : Fin k → W × Bool, (∀ i, (ws i).1 ∈ S) ∧
      ∫ x, (signedIntegral μ (fun w => g w x)
              - (1 / k : ℝ) * ∑ i, rescaled μ (fun w => g w x) (ws i)) ^ 2 ∂P
        ≤ totalMass μ ^ 2 * B / k := by
  /-
  Lean plan (all the mathematical content is already isolated in the lemmas above):

  1. `haveI : NeZero μ := ⟨hμ⟩`, so `jordanSample μ` is a probability measure.
  2. Apply `exists_le_integral_sq_of_mean` with
       `ν := jordanSample μ`,
       `F := fun z x => rescaled μ (fun w => g w x) z`,
       `f := fun x => signedIntegral μ (fun w => g w x)`,
       `C := totalMass μ ^ 2 * B`,
       `N := (fun z => z.1) ⁻¹' Sᶜ`   (the samples landing outside `S`).
  3. Discharge its hypotheses:
     * `hmean` is `integral_rescaled hμ (fun w => g w x) (hg_int_pos x) (hg_int_neg x)`,
       applied for *every* `x` (so the `∀ᵐ` is trivial).
     * `hC`: for `ν`-a.e. `z = (w, s)` we have `w ∈ S` (that is exactly `hν_N` below), and then
         `∫ x, F z x ^ 2 ∂P = totalMass μ ^ 2 * ∫ x, g w x ^ 2 ∂P ≤ totalMass μ ^ 2 * B`
       by `rescaled_sq`, `integral_const_mul`, `hB`, and `sq_nonneg (totalMass μ)`.
     * `hν_N : jordanSample μ N = 0`.  Unfolding `jordanSample`, `N` pulls back to `Sᶜ` under
       both pushforwards, and `μ.totalVariation Sᶜ = 0` says exactly that `μ₊ Sᶜ = μ₋ Sᶜ = 0`
       (`SignedMeasure.totalVariation` is `μ₊ + μ₋`, and a sum of measures vanishes on a set iff
       both do).  Scaling by `‖μ‖₁⁻¹` preserves nullity.
  4. The returned `ws : Fin k → W × Bool` avoids `N`, i.e. `(ws i).1 ∈ S`, which is the first
     conjunct; the second is the returned bound.
  -/
  have : NeZero μ := ⟨hμ⟩
  let ν := jordanSample μ
  let F : W × Bool → Ω_x → ℝ := fun z x => rescaled μ (fun w => g w x) z
  let f_mean : Ω_x → ℝ := fun x => signedIntegral μ (fun w => g w x)
  let C := totalMass μ ^ 2 * B
  let N : Set (W × Bool) := (fun z => z.1) ⁻¹' Sᶜ
  have hmean : ∀ x, ∫ w, F w x ∂ν = f_mean x := by
    intro x
    exact integral_rescaled hμ (fun w => g w x) (hg_int_pos x) (hg_int_neg x)
  have hN : ν N = 0 := by
    change (μ.totalVariation Set.univ)⁻¹ *
      ((Measure.map (fun w ↦ (w, true)) μ.toJordanDecomposition.posPart) ((fun z ↦ z.1) ⁻¹' Sᶜ) +
      (Measure.map (fun w ↦ (w, false)) μ.toJordanDecomposition.negPart) ((fun z ↦ z.1) ⁻¹' Sᶜ)) = 0
    have hN_meas : MeasurableSet ((fun z : W × Bool ↦ z.1) ⁻¹' Sᶜ) := measurable_fst hS.compl
    rw [Measure.map_apply (measurableEmbedding_prod_mk_right true).measurable hN_meas]
    rw [Measure.map_apply (measurableEmbedding_prod_mk_right false).measurable hN_meas]
    have h_pre1 : (fun (w : W) ↦ (w, true)) ⁻¹' ((fun z : W × Bool ↦ z.1) ⁻¹' Sᶜ) = Sᶜ := rfl
    have h_pre2 : (fun (w : W) ↦ (w, false)) ⁻¹' ((fun z : W × Bool ↦ z.1) ⁻¹' Sᶜ) = Sᶜ := rfl
    rw [h_pre1, h_pre2]
    have h_tot : μ.toJordanDecomposition.posPart Sᶜ + μ.toJordanDecomposition.negPart Sᶜ = 0 := by
      exact hS_supp
    rw [h_tot, mul_zero]
  have hC : ∀ᵐ z ∂ν, ∫ x, F z x ^ 2 ∂P ≤ C := by
    have H1 : ∀ z : W × Bool, z.1 ∈ S → ∫ x, F z x ^ 2 ∂P ≤ C := by
      intro z hz_S
      simp_rw [F, rescaled_sq]
      simp_rw [← smul_eq_mul, MeasureTheory.integral_smul, smul_eq_mul]
      have h_le := hB z.1 hz_S
      have h_pos : 0 ≤ totalMass μ ^ 2 := sq_nonneg (totalMass μ)
      exact mul_le_mul_of_nonneg_left h_le h_pos
    exact (MeasureTheory.ae_iff.mpr hN).mono H1
  have hF_meas : Measurable (Function.uncurry F) := by
    dsimp [Function.uncurry, F, rescaled]
    have H1 : Measurable (fun p : (W × Bool) × Ω_x => signWeight p.1.2) :=
      measurable_signWeight.comp (measurable_snd.comp measurable_fst)
    have H2 : Measurable (fun p : (W × Bool) × Ω_x => totalMass μ) :=
      measurable_const
    have H3 : Measurable (fun p : (W × Bool) × Ω_x => g p.1.1 p.2) :=
      hg_meas.comp (Measurable.prodMk (measurable_fst.comp measurable_fst) measurable_snd)
    exact (H1.mul H2).mul H3
  have hF_L2 : ∀ z, MemLp (F z) 2 P := by
    intro z
    dsimp [F, rescaled]
    have H := hg_L2 z.1
    exact MemLp.const_mul H (signWeight z.2 * totalMass μ)
  rcases exists_le_integral_sq_of_mean ν P F f_mean hF_meas hF_L2
    hmean hC hN hk with ⟨ws, hws_N, hws_bound⟩
  use ws
  constructor
  · intro i
    have h_not : ws i ∉ N := hws_N i
    by_contra h
    exact h_not h
  · exact hws_bound

end SignedMaurey

/-! ### Barron's full sampling bound -/

/-- The integral against the measure with density `max f 0`. -/
private theorem integral_withDensity_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) (h : X → ℝ) :
    ∫ x, h x ∂μ.withDensity (fun x => ENNReal.ofReal (f x)) = ∫ x, max (f x) 0 * h x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

/-- The masses of the positive and the negative part of `f dμ` add up to `∫ |f| dμ`. -/
theorem measureReal_withDensity_ofReal_add_neg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) :
    (μ.withDensity fun x => ENNReal.ofReal (f x)).real Set.univ +
      (μ.withDensity fun x => ENNReal.ofReal (-f x)).real Set.univ = ∫ x, |f x| ∂μ := by
  have hr (ν : Measure X) : ν.real Set.univ = ∫ _x, (1 : ℝ) ∂ν := by simp
  have hfn : Integrable (fun x => -f x) μ := hf.neg
  rw [hr, hr, integral_withDensity_ofReal hf, integral_withDensity_ofReal hfn,
    ← integral_add (by simpa using hf.pos_part) (by simpa using hfn.pos_part)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  rcases le_total (f x) 0 with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos]

/-- The integral of a bounded function against the signed measure `f dμ`, written with the
positive and the negative part of `f`. -/
theorem integral_withDensity_ofReal_sub_neg {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f h : X → ℝ} (hf : Integrable f μ) (hh : AEStronglyMeasurable h μ) {c : ℝ}
    (hc : ∀ᵐ x ∂μ, ‖h x‖ ≤ c) :
    ∫ x, h x ∂μ.withDensity (fun x => ENNReal.ofReal (f x)) -
      ∫ x, h x ∂μ.withDensity (fun x => ENNReal.ofReal (-f x)) = ∫ x, f x * h x ∂μ := by
  have hfn : Integrable (fun x => -f x) μ := hf.neg
  rw [integral_withDensity_ofReal hf, integral_withDensity_ofReal hfn,
    ← integral_sub (hf.pos_part.mul_bdd hh hc) (hfn.pos_part.mul_bdd hh hc)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  rcases le_total (f x) 0 with h | h <;> simp [h]

/-- The case of `exists_signs_integral_sq_le` in which the two masses add up to exactly `A`. -/
private theorem exists_signs_integral_sq_le_of_eq {W : Type*} [MeasurableSpace W]
    {Ω_x : Type*} {mΩ_x : MeasurableSpace Ω_x}
    (P : Measure Ω_x) [IsFiniteMeasure P] (α β : Measure W) [IsFiniteMeasure α] [IsFiniteMeasure β]
    {A : ℝ} (hA : 0 < A) (hαβ : α.real Set.univ + β.real Set.univ = A) (g : W → Ω_x → ℝ)
    (hg_meas : Measurable (Function.uncurry g)) (hg_L2 : ∀ w, MemLp (g w) 2 P)
    (hα : ∀ x, Integrable (fun w => g w x) α) (hβ : ∀ x, Integrable (fun w => g w x) β)
    {B : ℝ} (hB : ∀ w, ∫ x, g w x ^ 2 ∂P ≤ B) {k : ℕ} (hk : 0 < k) :
    ∃ (w : Fin k → W) (s : Fin k → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧
      ∫ x, (∫ w, g w x ∂α - ∫ w, g w x ∂β - A / k * ∑ i, s i * g (w i) x) ^ 2 ∂P ≤
        A ^ 2 * B / k := by
  obtain ⟨ν, hν⟩ : ∃ ν : Measure (W × Bool), ν = (ENNReal.ofReal A)⁻¹ •
    (α.map (·, true) + β.map (·, false)) := ⟨_, rfl⟩
  have hνp : IsProbabilityMeasure ν := ⟨by
    rw [hν, smul_apply, add_apply, Measure.map_apply (by fun_prop) .univ,
      Measure.map_apply (by fun_prop) .univ, smul_eq_mul, Set.preimage_univ, Set.preimage_univ,
      ← ofReal_measureReal (measure_ne_top α _), ← ofReal_measureReal (measure_ne_top β _),
      ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, hαβ,
      ENNReal.inv_mul_cancel (by simpa using hA) ENNReal.ofReal_ne_top]⟩
  have hmean (x : Ω_x) : ∫ z, signWeight z.2 * A * g z.1 x ∂ν =
      ∫ w, g w x ∂α - ∫ w, g w x ∂β := by
    have ht := measurableEmbedding_prod_mk_right (β := W) true
    have hf := measurableEmbedding_prod_mk_right (β := W) false
    rw [hν, integral_smul_measure, integral_add_measure
      (ht.integrable_map_iff.2 (by simpa [Function.comp_def] using (hα x).const_mul (1 * A)))
      (hf.integrable_map_iff.2 (by simpa [Function.comp_def] using (hβ x).const_mul (-1 * A))),
      ht.integral_map, hf.integral_map]
    simp only [signWeight_true, signWeight_false, integral_const_mul]
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hA.le, smul_eq_mul]
    field_simp
    ring
  have hF : Measurable (Function.uncurry fun (z : W × Bool) x => signWeight z.2 * A * g z.1 x) :=
    ((measurable_signWeight.comp (measurable_snd.comp measurable_fst)).mul_const A).mul
      (hg_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  obtain ⟨z, -, hz⟩ := exists_le_integral_sq_of_mean ν P (fun z x => signWeight z.2 * A * g z.1 x)
    _ hF (fun z => (hg_L2 z.1).const_mul _) hmean (C := A ^ 2 * B) (.of_forall fun z => by
      simp only [mul_pow, signWeight_sq, one_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (sq_nonneg A)) (measure_empty (μ := ν)) hk
  refine ⟨fun i => (z i).1, fun i => signWeight (z i).2, fun i => ?_, le_of_eq_of_le ?_ hz⟩
  · rcases h : (z i).2 <;> simp [h]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- **Maurey sampling with signs `±1` and a prescribed total mass.** Let `g x = ∫ g(x; w) dα(w) -
∫ g(x; w) dβ(w)` for finite measures `α`, `β` whose masses add up to at most `A`. Then there are
parameters `w i` and signs `s i` with
`‖g - (A / k) ∑ i, s i * g(·; w i)‖² ≤ A² B / k` in `L²(P)`, where `B` bounds `‖g(·; w)‖²`. The
missing mass is given to one parameter with both signs in equal parts, which does not change the
mean. -/
theorem exists_signs_integral_sq_le {W : Type*} [MeasurableSpace W] [Nonempty W]
    {Ω_x : Type*} {mΩ_x : MeasurableSpace Ω_x}
    (P : Measure Ω_x) [IsFiniteMeasure P] (α β : Measure W) [IsFiniteMeasure α] [IsFiniteMeasure β]
    {A : ℝ} (hA : 0 < A) (hαβ : α.real Set.univ + β.real Set.univ ≤ A) (g : W → Ω_x → ℝ)
    (hg_meas : Measurable (Function.uncurry g)) (hg_L2 : ∀ w, MemLp (g w) 2 P)
    (hα : ∀ x, Integrable (fun w => g w x) α) (hβ : ∀ x, Integrable (fun w => g w x) β)
    {B : ℝ} (hB : ∀ w, ∫ x, g w x ^ 2 ∂P ≤ B) {k : ℕ} (hk : 0 < k) :
    ∃ (w : Fin k → W) (s : Fin k → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧
      ∫ x, (∫ w, g w x ∂α - ∫ w, g w x ∂β - A / k * ∑ i, s i * g (w i) x) ^ 2 ∂P ≤
        A ^ 2 * B / k := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  obtain ⟨r, hr⟩ : ∃ r, r = (A - (α.real Set.univ + β.real Set.univ)) / 2 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : Measure W, δ = ENNReal.ofReal r • Measure.dirac w₀ := ⟨_, rfl⟩
  have hδf : IsFiniteMeasure δ := hδ ▸ Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hδr : δ.real Set.univ = r := by simp [hδ, Measure.real, hr0]
  have hδi (x : Ω_x) : Integrable (fun w => g w x) δ :=
    hδ ▸ (integrable_dirac' (hg_meas.comp measurable_prodMk_right).stronglyMeasurable
      (by simp)).smul_measure ENNReal.ofReal_ne_top
  obtain ⟨w, s, hs, h⟩ := exists_signs_integral_sq_le_of_eq P (α + δ) (β + δ) hA
    (by rw [measureReal_add_apply, measureReal_add_apply, hδr]; linarith) g hg_meas hg_L2
    (fun x => (hα x).add_measure (hδi x)) (fun x => (hβ x).add_measure (hδi x)) hB hk
  refine ⟨w, s, hs, le_of_eq_of_le (integral_congr_ae (.of_forall fun x => ?_)) h⟩
  simp only [integral_add_measure (hα x) (hδi x), integral_add_measure (hβ x) (hδi x),
    add_sub_add_right_eq_sub]

open Approximation.InfiniteWidth

lemma thresholdActivation_meas : Measurable NeuralNetwork.threshold := by
  simp only [funext NeuralNetwork.threshold_def]
  apply Measurable.ite
  · exact measurableSet_Ici
  · exact measurable_const
  · exact measurable_const

lemma thresholdActivation_bound (x : ℝ) :
    0 ≤ NeuralNetwork.threshold x ∧ NeuralNetwork.threshold x ≤ 1 := by
  simp only [NeuralNetwork.threshold_def]
  split_ifs <;> norm_num

/-- Extract the first `d` coordinates of an augmented weight-bias vector as a weight vector. -/
noncomputable def extractWeights {d : ℕ} (w : Fin (d + 1) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j ↦ w j.castSucc)

/-- Extract the final coordinate of an augmented weight-bias vector as the bias term. -/
noncomputable def extractBias {d : ℕ} (w : Fin (d + 1) → ℝ) : ℝ :=
  w (Fin.last d)

private lemma continuous_extractWeights {d : ℕ} :
    Continuous (fun wb : Fin (d + 1) → ℝ => extractWeights wb) := by
  apply Continuous.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  apply continuous_pi
  intro j
  exact continuous_apply _

private lemma continuous_extractBias {d : ℕ} :
    Continuous (fun wb : Fin (d + 1) → ℝ => extractBias wb) :=
  continuous_apply _

lemma barronSamplingBound_measurability
    {d : ℕ} {Ω_x : Type*} [MeasurableSpace Ω_x]
    (x_embed : Ω_x → EuclideanSpace ℝ (Fin d)) (hx_meas : Measurable x_embed) :
    Measurable (fun (p : (Fin (d + 1) → ℝ) × Ω_x) =>
      NeuralNetwork.threshold (inner ℝ (extractWeights p.1) (x_embed p.2) - extractBias p.1)) := by
  apply thresholdActivation_meas.comp
  have hc : Continuous
      (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) =>
        inner ℝ p.1 p.2) :=
    continuous_inner
  have hm_inner : Measurable
      (fun p : (EuclideanSpace ℝ (Fin d)) × (EuclideanSpace ℝ (Fin d)) =>
        inner ℝ p.1 p.2) :=
    hc.measurable
  have h1 : Measurable
      (fun p : (Fin (d + 1) → ℝ) × Ω_x => (extractWeights p.1, x_embed p.2)) := by
    apply Measurable.prod
    · exact continuous_extractWeights.measurable.comp measurable_fst
    · exact hx_meas.comp measurable_snd
  have hm1 : Measurable
      (fun p : (Fin (d + 1) → ℝ) × Ω_x =>
        inner ℝ (extractWeights p.1) (x_embed p.2)) :=
    hm_inner.comp h1
  apply Measurable.sub
  · exact hm1
  · exact continuous_extractBias.measurable.comp measurable_fst

lemma barronSamplingBound_L2
    {d : ℕ} {Ω_x : Type*} [MeasurableSpace Ω_x]
    (x_embed : Ω_x → EuclideanSpace ℝ (Fin d)) (hx_meas : Measurable x_embed)
    (P : Measure Ω_x) [IsProbabilityMeasure P]
    (w : Fin (d + 1) → ℝ) :
    MemLp
      (fun (x : Ω_x) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w))
      2 P := by
  have h_meas_w : Measurable
      (fun (x : Ω_x) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)) := by
    have h1 : Continuous
        (fun x : EuclideanSpace ℝ (Fin d) =>
          inner ℝ (extractWeights w) x - extractBias w) := by
      exact (continuous_const.inner continuous_id).sub continuous_const
    exact (thresholdActivation_meas).comp (h1.measurable.comp hx_meas)
  have h_ae : AEStronglyMeasurable
      (fun (x : Ω_x) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)) P :=
    h_meas_w.aestronglyMeasurable
  have h_bound : ∀ᵐ (x : Ω_x) ∂P,
      ‖NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)‖ ≤ 1 := by
    filter_upwards [] with x
    have h_ta := thresholdActivation_bound (inner ℝ (extractWeights w) (x_embed x) - extractBias w)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  exact MemLp.of_bound
    (f := fun (x : Ω_x) =>
      NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w))
    (p := 2) (μ := P) (C := 1) h_ae h_bound

lemma barronSamplingBound_integrability_pos
    {d : ℕ} {Ω_x : Type*}
    (x_embed : Ω_x → EuclideanSpace ℝ (Fin d))
    (x : Ω_x) (μ : Measure (Fin (d + 1) → ℝ)) [IsFiniteMeasure μ] :
    Integrable
      (fun (w : Fin (d + 1) → ℝ) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w))
      μ := by
  have h_meas_x : Measurable
      (fun (w : Fin (d + 1) → ℝ) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)) := by
    have h1 : Continuous
        (fun wb : (Fin (d + 1) → ℝ) =>
          inner ℝ (extractWeights wb) (x_embed x) - extractBias wb) := by
      exact (continuous_extractWeights.inner continuous_const).sub continuous_extractBias
    exact thresholdActivation_meas.comp h1.measurable
  have h_ae : AEStronglyMeasurable
      (fun (w : Fin (d + 1) → ℝ) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)) μ :=
    h_meas_x.aestronglyMeasurable
  have h_bound : ∀ᵐ (w : Fin (d + 1) → ℝ) ∂μ,
      ‖NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)‖ ≤ 1 := by
    filter_upwards [] with w
    have h_ta := thresholdActivation_bound (inner ℝ (extractWeights w) (x_embed x) - extractBias w)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h_mem : MemLp
      (fun (w : Fin (d + 1) → ℝ) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w))
      1 μ :=
    MemLp.of_bound
      (f := fun (w : Fin (d + 1) → ℝ) =>
        NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w))
      (p := 1) (μ := μ) (C := 1) h_ae h_bound
  exact h_mem.integrable le_rfl

lemma barronSamplingBound_hB
    {d : ℕ} {Ω_x : Type*} [MeasurableSpace Ω_x]
    (x_embed : Ω_x → EuclideanSpace ℝ (Fin d)) (hx_meas : Measurable x_embed)
    (P : Measure Ω_x) [IsProbabilityMeasure P]
    (w : Fin (d + 1) → ℝ) :
    ∫ (x : Ω_x),
        (NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)) ^ 2 ∂P
      ≤ 1 := by
  have h_L2 := barronSamplingBound_L2 x_embed hx_meas P w
  have h_int_bound :
      ∫ (x : Ω_x),
          (NeuralNetwork.threshold (inner ℝ (extractWeights w) (x_embed x) - extractBias w)) ^ 2 ∂P
        ≤ ∫ (x : Ω_x), (1 : ℝ) ∂P := by
    apply integral_mono
    · exact MemLp.integrable_sq h_L2
    · exact integrable_const 1
    · intro x
      have h1 :=
        thresholdActivation_bound (inner ℝ (extractWeights w) (x_embed x) - extractBias w)
      nlinarith
  have h_int_1 : ∫ (x : Ω_x), (1 : ℝ) ∂P = 1 := by simp
  linarith

/-- **Barron's sampling bound** (combining Theorem 3.1 + Lemma 3.2).
If f has barronNorm f ≤ C and P is a probability measure supported on ‖x‖ ≤ 1, then
for any k ≥ 1 there exist (w₁, b₁, s₁), …, (wₖ, bₖ, sₖ) with signs sᵢ = ±1 such that the threshold
net

  f̂(x) := f(0) + (2C/k) ∑ᵢ sᵢ · 1[wᵢᵀx ≥ bᵢ]

satisfies the L₂(P) error bound

  ‖f - f̂‖²_{L₂(P)} ≤ 4C² / k.

In particular, to achieve error ε, it suffices to take k ≥ 4C²/ε². -/
theorem barronSamplingBound
    {d : ℕ}
    {f : (EuclideanSpace ℝ (Fin d)) → ℝ}
    {C : ℝ} (hC : 0 < C)
    (hf_cont : Continuous f)
    (hf : f ∈ BarronNorm.BarronClass C d)
    {Ω_x : Type*} {mΩ_x : MeasurableSpace Ω_x}
    (P : Measure Ω_x) [IsProbabilityMeasure P]
    (x_embed : Ω_x → EuclideanSpace ℝ (Fin d))
    (hx_meas : Measurable x_embed) (hx_unit : ∀ ω, ‖x_embed ω‖ ≤ 1)
    {k : ℕ} (hk : 0 < k) :
    ∃ (weights : Fin k → EuclideanSpace ℝ (Fin d)) (biases signs : Fin k → ℝ),
      (∀ i, signs i = 1 ∨ signs i = -1) ∧
      (∫ ω, (f (x_embed ω) - (f 0 + (2 * C / k) * ∑ i, signs i *
        NeuralNetwork.threshold (inner ℝ (weights i) (x_embed ω) - biases i))) ^ 2 ∂P)
          ≤ 4 * C ^ 2 / k := by
  obtain ⟨net, h_mass, h_eval⟩ := BarronNorm.barronTheorem hf_cont hf.1 hf.2.1
  have hmass : net.measure.toJordanDecomposition.posPart.real Set.univ +
      net.measure.toJordanDecomposition.negPart.real Set.univ ≤ 2 * C := by
    have h := h_mass.trans (mul_le_mul_of_nonneg_left hf.2.2 zero_le_two)
    rw [InfiniteWidthNetwork.mass] at h
    exact h
  obtain ⟨w, s, hs, h⟩ := exists_signs_integral_sq_le P _ _ (by positivity) hmass
    (fun wb ω => NeuralNetwork.threshold (inner ℝ (extractWeights wb) (x_embed ω) - extractBias wb))
    (barronSamplingBound_measurability x_embed hx_meas) (barronSamplingBound_L2 x_embed hx_meas P)
    (fun x => barronSamplingBound_integrability_pos x_embed x _)
    (fun x => barronSamplingBound_integrability_pos x_embed x _)
    (barronSamplingBound_hB x_embed hx_meas P) hk
  refine ⟨fun i => extractWeights (w i), fun i => extractBias (w i), s, hs,
    (le_of_eq ?_).trans (h.trans_eq (by ring))⟩
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have e := h_eval (x_embed ω) (hx_unit ω)
  rw [InfiniteWidthNetwork.eval] at e
  simp only [← sub_sub, e]
  rfl

/-- **Univariate sampling bound** (Example 3.1, item 1). Let `g` be continuous on `[0, 1]` with
derivative `g'` on `(0, 1)`, `g 0 = 0`, and let `V = ∫₀¹ |g'|`. For a probability measure on
`[0, 1]` there are `k` threshold nodes with signs `±1` such that the network
`(V / k) ∑ᵢ sᵢ 1[x ≥ bᵢ]` has the squared `L²` error at most `V² / k`. -/
theorem univariateSamplingBound {g g' : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x) (hg0 : g 0 = 0)
    (hg'_int : IntervalIntegrable g' MeasureTheory.volume 0 1)
    {Ω_x : Type*} {mΩ_x : MeasurableSpace Ω_x} (P : Measure Ω_x) [IsProbabilityMeasure P]
    {x_embed : Ω_x → ℝ} (hx_meas : Measurable x_embed)
    (hx_unit : ∀ ω, x_embed ω ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} (hk : 0 < k) :
    ∃ biases signs : Fin k → ℝ, (∀ i, signs i = 1 ∨ signs i = -1) ∧
      (∫ ω, (g (x_embed ω) - (totalVariationCost g' / k) *
          ∑ i, signs i * NeuralNetwork.threshold (x_embed ω - biases i)) ^ 2 ∂P)
        ≤ totalVariationCost g' ^ 2 / k := by
  have hi : Integrable g' (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hg'_int
  have hα := isFiniteMeasure_withDensity_ofReal hi.2
  have hβ := isFiniteMeasure_withDensity_ofReal hi.neg.2
  have hth (b x : ℝ) : |NeuralNetwork.threshold (x - b)| ≤ 1 := by
    have h := thresholdActivation_bound (x - b)
    exact abs_le.2 ⟨by linarith, h.2⟩
  have hm : Measurable
      (Function.uncurry fun (b : ℝ) ω => NeuralNetwork.threshold (x_embed ω - b)) :=
    thresholdActivation_meas.comp ((hx_meas.comp measurable_snd).sub measurable_fst)
  have hmb (x : ℝ) : Measurable fun b => NeuralNetwork.threshold (x - b) :=
    thresholdActivation_meas.comp (by fun_prop)
  have hmω (b : ℝ) : Measurable fun ω => NeuralNetwork.threshold (x_embed ω - b) :=
    thresholdActivation_meas.comp (hx_meas.sub_const b)
  have hrep (ω : Ω_x) : g (x_embed ω) =
      ∫ b in Set.Icc (0 : ℝ) 1, g' b * NeuralNetwork.threshold (x_embed ω - b) := by
    rw [univariateIntegralRep hg_cont hg_deriv hg0 hg'_int (hx_unit ω), univariateThresholdRep]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp [thresholdUnit, NeuralNetwork.threshold_def]
  have hV0 : 0 ≤ totalVariationCost g' := integral_nonneg fun _ => abs_nonneg _
  obtain hV | hV := hV0.eq_or_lt
  · refine ⟨0, 1, fun i => .inl rfl, ?_⟩
    have h0 : g' =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi.abs).1 hV.symm]
        with b hb using abs_eq_zero.1 hb
    have hg (ω : Ω_x) : g (x_embed ω) = 0 := by
      rw [hrep, integral_eq_zero_of_ae]
      filter_upwards [h0] with b hb
      simp [hb]
    simp [hg, ← hV]
  have hmass : ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        fun b => ENNReal.ofReal (g' b)).real Set.univ +
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
        fun b => ENNReal.ofReal (-g' b)).real Set.univ ≤ totalVariationCost g' :=
    (measureReal_withDensity_ofReal_add_neg hi).le
  have hB (b : ℝ) : ∫ ω, NeuralNetwork.threshold (x_embed ω - b) ^ 2 ∂P ≤ 1 := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const 1)
      (.of_forall fun ω => (sq_le_one_iff_abs_le_one _).2 (hth b _))).trans_eq ?_
    simp
  obtain ⟨b, s, hs, h⟩ := exists_signs_integral_sq_le P
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity fun b => ENNReal.ofReal (g' b))
    ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity fun b => ENNReal.ofReal (-g' b)) hV
    hmass (fun b ω => NeuralNetwork.threshold (x_embed ω - b)) hm
    (fun b => .of_bound (hmω b).aestronglyMeasurable 1 (.of_forall fun ω => hth b _))
    (fun ω => .of_bound (hmb _).aestronglyMeasurable 1 (.of_forall fun b => hth b _))
    (fun ω => .of_bound (hmb _).aestronglyMeasurable 1 (.of_forall fun b => hth b _)) hB hk
  refine ⟨b, s, hs, (integral_congr_ae (.of_forall fun ω => ?_)).trans_le (h.trans_eq (by ring))⟩
  rw [integral_withDensity_ofReal_sub_neg hi (hmb _).aestronglyMeasurable
    (.of_forall fun b => hth b _), hrep]

end Approximation.Sampling

end
