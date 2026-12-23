/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Subtype
public import LeanMachineLearning.ForMathlib.Analysis.Convex.LogSumExpNormSq
public import LeanMachineLearning.ForMathlib.Probability.Moments.RowGramConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalConvexity
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.RestrictedPartition
public import LeanMachineLearning.ForMathlib.Probability.Concentration.ConvexDistance.Median

/-!
# The restricted pressure of the Hopfield model as a function of the off-pivot disorder

Talagrand, Section 4.4, proof of Lemma 4.4.5 (reference [140], Theorem 6.8).
With the pivot column `k₀` equal to `1`, the magnetization
`σ ↦ N⁻¹ ∑ i, σ i • η i` is an affine function of the off-pivot entries `X`, indexed by
`{p : ι × κ // p.2 ≠ k₀}`.

* `SpinGlasses.pivotMagnetization`: this affine function.
* `SpinGlasses.pivotMagnetization_add_smul`: it preserves convex combinations.
* `SpinGlasses.norm_pivotMagnetization_sub_le`: it is `N^{-1/2}`-Lipschitz.
* `SpinGlasses.sum_norm_sq_offPivot_sub_eq`: the rows of `X - Y` have total squared norm
  `‖X - Y‖²` (shared with Lemma 4.5.1).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory ConvexDistance

namespace SpinGlasses

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **The magnetization as an affine function of the off-pivot entries.** For the off-pivot
entries `X`, the array has the entry `1` in the pivot column `k₀` and `X (i, k)` elsewhere;
the result is `N⁻¹ ∑ i, σ i • (row i of the array) ∈ ℝ^κ`. -/
noncomputable def pivotMagnetization (k₀ : κ) (σ : ι → ℤˣ)
    (X : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀}) : EuclideanSpace ℝ κ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
    (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else X ⟨(i, k), h⟩ :
      EuclideanSpace ℝ κ)

omit [Fintype κ] in
/-- The defining formula of `pivotMagnetization`, for rewriting. -/
theorem pivotMagnetization_def (k₀ : κ) (σ : ι → ℤˣ)
    (X : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀}) :
    pivotMagnetization k₀ σ X = (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
      (WithLp.toLp 2 fun k => if h : k = k₀ then (1 : ℝ) else X ⟨(i, k), h⟩ :
        EuclideanSpace ℝ κ) := rfl

omit [Fintype κ] in
/-- `pivotMagnetization` preserves convex combinations. -/
theorem pivotMagnetization_add_smul (k₀ : κ) (σ : ι → ℤˣ)
    (X Y : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀}) (p : ℝ) :
    pivotMagnetization k₀ σ (p • X + (1 - p) • Y) =
      p • pivotMagnetization k₀ σ X + (1 - p) • pivotMagnetization k₀ σ Y := by
  ext k
  simp only [pivotMagnetization_def, PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k = k₀
  · simp only [hk, dite_true, mul_one]
    ring
  · simp only [hk, dite_false]
    have : ∀ x : ι, ((σ x : ℤ) : ℝ) * (p * X.ofLp ⟨(x, k), hk⟩ + (1 - p) * Y.ofLp ⟨(x, k), hk⟩) =
        p * (((σ x : ℤ) : ℝ) * X.ofLp ⟨(x, k), hk⟩) +
          (1 - p) * (((σ x : ℤ) : ℝ) * Y.ofLp ⟨(x, k), hk⟩) := fun x => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

/-- **The off-pivot rows of the difference of two arrays** have total squared norm `‖X - Y‖²`. -/
theorem sum_norm_sq_offPivot_sub_eq (k₀ : κ)
    (X Y : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀}) :
    ∑ i, ‖(WithLp.toLp 2 fun k => if h : k = k₀ then (0 : ℝ) else X ⟨(i, k), h⟩ - Y ⟨(i, k), h⟩ :
      EuclideanSpace ℝ κ)‖ ^ 2 = ‖X - Y‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [← Fintype.sum_prod_type']
  have := Fintype.sum_dite_eq_sum_subtype (fun p : ι × κ => p.2 ≠ k₀) (fun q => (X q - Y q) ^ 2)
  simpa [apply_dite (fun t : ℝ => t ^ 2)] using this

/-- **`pivotMagnetization` is `N^{-1/2}`-Lipschitz** in the off-pivot entries, for the Euclidean
norm: `‖m_X σ - m_Y σ‖ ≤ N^{-1/2} ‖X - Y‖`. -/
theorem norm_pivotMagnetization_sub_le (k₀ : κ) (σ : ι → ℤˣ)
    (X Y : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀}) :
    ‖pivotMagnetization k₀ σ X - pivotMagnetization k₀ σ Y‖ ≤
      (Real.sqrt (Fintype.card ι))⁻¹ * ‖X - Y‖ := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  set w : ι → EuclideanSpace ℝ κ := fun i => WithLp.toLp 2 fun k =>
    if h : k = k₀ then (0 : ℝ) else X ⟨(i, k), h⟩ - Y ⟨(i, k), h⟩ with hw
  have hdiff : pivotMagnetization k₀ σ X - pivotMagnetization k₀ σ Y =
      N⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • w i := by
    ext k
    simp only [pivotMagnetization_def, hw, PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hk : k = k₀
    · simp [hk]
    · simp only [hk, dite_false]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
  have hsum : ∑ i, ‖w i‖ ^ 2 = ‖X - Y‖ ^ 2 := sum_norm_sq_offPivot_sub_eq k₀ X Y
  have hc : ∑ i, ((σ i : ℤ) : ℝ) ^ 2 ≤ N := by
    simp [hN, Int.cast_units_mul_self, sq]
  have hX : ∀ x : EuclideanSpace ℝ κ, ∑ i, inner ℝ (w i) x ^ 2 ≤ (∑ i, ‖w i‖ ^ 2) * ‖x‖ ^ 2 := by
    intro x
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (w i) x) 2
    rw [sq_abs, mul_pow] at this
    exact this
  have key := norm_sum_smul_sq_le_of_sum_sq_inner_le w
    (fun i => ((σ i : ℤ) : ℝ)) (Finset.sum_nonneg fun i _ => sq_nonneg _) hc hX
  rw [hsum] at key
  rw [hdiff, norm_smul, Real.norm_eq_abs]
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, inv_pow, Real.sq_sqrt hN0,
    sq_abs, inv_pow]
  rcases hN0.eq_or_lt with h0 | hpos
  · simp [← h0]
  · calc (N ^ 2)⁻¹ * ‖∑ i, ((σ i : ℤ) : ℝ) • w i‖ ^ 2 ≤ (N ^ 2)⁻¹ * (N * ‖X - Y‖ ^ 2) := by
          gcongr
        _ = N⁻¹ * ‖X - Y‖ ^ 2 := by field_simp

section Assembly

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype κ] in
/-- For an array with the pivot column equal to `1`, `pivotMagnetization` evaluated at the
off-pivot entries is the magnetization of the array. -/
theorem pivotMagnetization_valVec (k₀ : κ) (a : ι × κ → ℤˣ) (ha : ∀ i, a (i, k₀) = 1)
    (σ : ι → ℤˣ) :
    pivotMagnetization k₀ σ
        (valVec (fun (_ : {p : ι × κ // p.2 ≠ k₀}) (ε : ℤˣ) => ((ε : ℤ) : ℝ))
          fun q => a q.val) =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
        (WithLp.toLp 2 fun k => ((a (i, k) : ℤ) : ℝ) : EuclideanSpace ℝ κ) := by
  rw [pivotMagnetization_def]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  ext k
  by_cases hk : k = k₀
  · subst hk; simp [ha]
  · simp [hk, valVec_apply]

/-- The restricted pressure `X ↦ N⁻¹ log ∑ σ ∈ A, exp (β N ‖m_X σ‖² / 2)` has convex sublevel
sets, for `β ≥ 0` and a nonempty finite set `A` of spin configurations. -/
theorem convex_setOf_pressure_le (k₀ : κ) (A : Finset (ι → ℤˣ)) (hA : A.Nonempty) {β : ℝ}
    (hβ : 0 ≤ β) (hι : 0 < Fintype.card ι) (a : ℝ) :
    Convex ℝ {X : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀} |
      (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ ∈ A, Real.exp (β * Fintype.card ι / 2 *
        ‖pivotMagnetization k₀ σ X‖ ^ 2)) ≤ a} := by
  have : Nonempty A := hA.to_subtype
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hι
  have := convex_setOf_log_sum_exp_norm_sq_le (fun (s : A) X => pivotMagnetization k₀ s.val X)
    (fun s X Y p => pivotMagnetization_add_smul k₀ s.val X Y p)
    (γ := β * Fintype.card ι / 2) (by positivity) ((Fintype.card ι : ℝ) * a)
  convert this using 1
  ext X
  simp only [Set.mem_ofPred_eq]
  rw [Finset.sum_coe_sort A (fun σ => Real.exp (β * Fintype.card ι / 2 *
    ‖pivotMagnetization k₀ σ X‖ ^ 2)), inv_mul_le_iff₀ hN]

/-- The set of off-pivot entries for which every magnetization `m_X σ`, `σ ∈ A`, has norm at most
`R` is convex. -/
theorem convex_setOf_norm_pivotMagnetization_le (k₀ : κ) (A : Finset (ι → ℤˣ)) (R : ℝ) :
    Convex ℝ {X : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀} |
      ∀ σ ∈ A, ‖pivotMagnetization k₀ σ X‖ ≤ R} := by
  intro X hX Y hY p q hp hq hpq
  have hq' : q = 1 - p := by linarith
  subst hq'
  intro σ hσ
  rw [pivotMagnetization_add_smul]
  calc ‖p • pivotMagnetization k₀ σ X + (1 - p) • pivotMagnetization k₀ σ Y‖
      ≤ ‖p • pivotMagnetization k₀ σ X‖ + ‖(1 - p) • pivotMagnetization k₀ σ Y‖ :=
        norm_add_le _ _
    _ = p * ‖pivotMagnetization k₀ σ X‖ + (1 - p) * ‖pivotMagnetization k₀ σ Y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hp, Real.norm_of_nonneg (by linarith)]
    _ ≤ p * R + (1 - p) * R := by
        exact add_le_add (mul_le_mul_of_nonneg_left (hX σ hσ) hp)
          (mul_le_mul_of_nonneg_left (hY σ hσ) hq)
    _ = R := by ring

/-- **The restricted pressure is Lipschitz on the set where the magnetizations are bounded:**
`G X - G Y ≤ β R N^{-1/2} ‖X - Y‖`. -/
theorem pressure_sub_le (k₀ : κ) (A : Finset (ι → ℤˣ)) (hA : A.Nonempty) {β R : ℝ} (hβ : 0 ≤ β)
    (hι : 0 < Fintype.card ι)
    {X Y : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀}}
    (hX : ∀ σ ∈ A, ‖pivotMagnetization k₀ σ X‖ ≤ R)
    (hY : ∀ σ ∈ A, ‖pivotMagnetization k₀ σ Y‖ ≤ R) :
    (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ ∈ A, Real.exp (β * Fintype.card ι / 2 *
        ‖pivotMagnetization k₀ σ X‖ ^ 2)) -
      (Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ ∈ A, Real.exp (β * Fintype.card ι / 2 *
        ‖pivotMagnetization k₀ σ Y‖ ^ 2)) ≤
      β * R * (Real.sqrt (Fintype.card ι))⁻¹ * ‖X - Y‖ := by
  have : Nonempty A := hA.to_subtype
  have key := abs_log_sum_exp_norm_sq_sub_le (α := A)
    (fun s => pivotMagnetization k₀ s.val X) (fun s => pivotMagnetization k₀ s.val Y)
    (γ := β * Fintype.card ι / 2) (R := R) (δ := (Real.sqrt (Fintype.card ι))⁻¹ * ‖X - Y‖)
    (by positivity) (fun s => hX s.val s.property) (fun s => hY s.val s.property)
    (fun s => norm_pivotMagnetization_sub_le k₀ s.val X Y)
  rw [Finset.sum_coe_sort A (fun σ => Real.exp (β * Fintype.card ι / 2 *
      ‖pivotMagnetization k₀ σ X‖ ^ 2)),
    Finset.sum_coe_sort A (fun σ => Real.exp (β * Fintype.card ι / 2 *
      ‖pivotMagnetization k₀ σ Y‖ ^ 2))] at key
  rw [← mul_sub]
  calc (Fintype.card ι : ℝ)⁻¹ * (Real.log (∑ σ ∈ A, Real.exp (β * Fintype.card ι / 2 *
        ‖pivotMagnetization k₀ σ X‖ ^ 2)) - Real.log (∑ σ ∈ A, Real.exp (β * Fintype.card ι / 2 *
        ‖pivotMagnetization k₀ σ Y‖ ^ 2)))
      ≤ (Fintype.card ι : ℝ)⁻¹ * (2 * (β * Fintype.card ι / 2) * R *
        ((Real.sqrt (Fintype.card ι))⁻¹ * ‖X - Y‖)) :=
        mul_le_mul_of_nonneg_left (le_of_abs_le key) (by positivity)
    _ = β * R * (Real.sqrt (Fintype.card ι))⁻¹ * ‖X - Y‖ := by field_simp

/-- For `N ≥ 1`, `exp (-6 N) ≤ 1 / 7`, since `exp 6 ≥ 7`. -/
private theorem exp_neg_six_mul_le_one_seventh {N : ℝ} (hN : 1 ≤ N) :
    Real.exp (-(6 * N)) ≤ 1 / 7 := by
  have h7 : (7 : ℝ) ≤ Real.exp 6 := by linarith [Real.add_one_le_exp (6 : ℝ)]
  calc Real.exp (-(6 * N)) ≤ Real.exp (-6) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp 6)⁻¹ := Real.exp_neg 6
    _ ≤ 1 / 7 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h7

/-- The off-pivot arrays for which the magnetizations of all configurations in `A` have norm at most
`√(1281 B)` have uniform probability at least `1 - 4 e^{-6N}`, when `M ≤ B N` and `B ≥ 1`. -/
private theorem measureReal_forall_norm_pivotMagnetization_le_ge
    (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {B : ℝ} (hB : 1 ≤ B) (hload : (Fintype.card κ : ℝ) ≤ B * Fintype.card ι)
    (A : Finset (ι → ℤˣ)) :
    1 - 4 * Real.exp (-(6 * Fintype.card ι)) ≤
      (Measure.pi fun _ : {p : ι × κ // p.2 ≠ k₀} => uniformOn (Set.univ : Set ℤˣ)).real
        {x | ∀ σ ∈ A, ‖pivotMagnetization k₀ σ
          (valVec (fun _ (ε : ℤˣ) => ((ε : ℤ) : ℝ)) x)‖ ≤ √(1281 * B)} := by
  classical
  have hL := hind.hasLaw_pi hlaw
  have hB0 : 0 < B := by linarith
  have hexp : 4 * Real.exp (-(6 * (B * Fintype.card ι))) ≤
      4 * Real.exp (-(6 * Fintype.card ι)) := by
    linarith [Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Nat.cast_nonneg (Fintype.card ι)) hB) (by norm_num : (0 : ℝ) ≤ 6)))]
  have hbad := (measureReal_exists_norm_sq_magnetization_gt_le_of_load k₀ hpiv hind hlaw hB
    hload).trans hexp
  set S : Set ({p : ι × κ // p.2 ≠ k₀} → ℤˣ) := {x | ∀ σ ∈ A, ‖pivotMagnetization k₀ σ
    (valVec (fun _ (ε : ℤˣ) => ((ε : ℤ) : ℝ)) x)‖ ≤ √(1281 * B)} with hS
  have hcompl : (Measure.pi fun _ : {p : ι × κ // p.2 ≠ k₀} =>
      uniformOn (Set.univ : Set ℤˣ)).real Sᶜ ≤ 4 * Real.exp (-(6 * Fintype.card ι)) := by
    refine le_trans (le_of_eq (hL.measureReal_eq (p := fun x => x ∉ S) .of_discrete).symm)
      (le_trans (measureReal_mono fun ω hω => ?_) hbad)
    simp only [Set.mem_ofPred_eq, hS, not_forall, not_le] at hω
    obtain ⟨σ, -, hσ⟩ := hω
    refine ⟨σ, ?_⟩
    rw [pivotMagnetization_valVec k₀ (fun p => ζ p ω) (fun i => hpiv i ω) σ] at hσ
    have := pow_lt_pow_left₀ hσ (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at this
  rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet] at hcompl
  linarith

omit [DecidableEq κ] in
/-- **Lemma 4.4.5 for the pivot state (Talagrand, Section 4.4).** Let `ζ` have the pivot column `k₀`
equal to `1` and independent uniform signs elsewhere, with `M ≤ B N` and `B ≥ 1`. The book has
`B = 1`. For every nonempty finite set `A` of spin configurations and `β > 0` there is a center
`m` such that the restricted pressure `N⁻¹ log ∑ σ ∈ A, exp (β N ‖m_ζ σ‖² / 2)` satisfies, for all
`u ≥ 0`,
`ℙ (u ≤ |pressure - m|) ≤ 4 e^{-6N} + 4 / (1 - 4 e^{-6N}) · exp (-N u² / (16 · 1281 B β²))`. -/
theorem exists_median_measureReal_abs_pressure_sub_ge_le_of_load
    (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ} (hpiv : ∀ i ω, ζ (i, k₀) ω = 1)
    (hind : iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P)
    (hlaw : ∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P)
    {B : ℝ} (hB : 1 ≤ B)
    (hload : (Fintype.card κ : ℝ) ≤ B * Fintype.card ι) (hι : 0 < Fintype.card ι)
    {β : ℝ} (hβ : 0 < β) (A : Finset (ι → ℤˣ)) (hA : A.Nonempty) :
    ∃ m : ℝ, ∀ u : ℝ, 0 ≤ u →
      P.real {ω | u ≤ |(Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ ∈ A, Real.exp
          (β * Fintype.card ι / 2 * ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
            (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)‖ ^ 2)) - m|} ≤
        4 * Real.exp (-(6 * Fintype.card ι)) +
          4 / (1 - 4 * Real.exp (-(6 * Fintype.card ι))) *
            Real.exp (-(Fintype.card ι * u ^ 2 / (16 * (1281 * B) * β ^ 2))) := by
  classical
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hNpos : 0 < N := Nat.cast_pos.2 hι
  set ν : {p : ι × κ // p.2 ≠ k₀} → Measure ℤˣ := fun _ => uniformOn (Set.univ : Set ℤˣ) with hν
  set v : {p : ι × κ // p.2 ≠ k₀} → ℤˣ → ℝ := fun _ ε => ((ε : ℤ) : ℝ) with hv
  set R : ℝ := Real.sqrt (1281 * B) with hR
  set Ct : Set (EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀}) :=
    {X | ∀ σ ∈ A, ‖pivotMagnetization k₀ σ X‖ ≤ R} with hCt
  set G : EuclideanSpace ℝ {p : ι × κ // p.2 ≠ k₀} → ℝ := fun X =>
    N⁻¹ * Real.log (∑ σ ∈ A, Real.exp (β * Fintype.card ι / 2 *
      ‖pivotMagnetization k₀ σ X‖ ^ 2)) with hG
  have hL := hind.hasLaw_pi hlaw
  have hmag : ∀ ω σ, pivotMagnetization k₀ σ (valVec v fun q => ζ q.val ω) =
      N⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
        (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ) := fun ω σ =>
    pivotMagnetization_valVec k₀ (fun p => ζ p ω) (fun i => hpiv i ω) σ
  have hB0 : 0 < B := by linarith
  have hc : 1 - 4 * Real.exp (-(6 * N)) ≤ (Measure.pi ν).real {x | valVec v x ∈ Ct} :=
    measureReal_forall_norm_pivotMagnetization_le_ge k₀ hpiv hind hlaw hB hload A
  have hcpos : 0 < (Measure.pi ν).real {x | valVec v x ∈ Ct} := by
    linarith [exp_neg_six_mul_le_one_seventh (Nat.one_le_cast.2 hι : (1 : ℝ) ≤ N)]
  have hLpos : 0 < β * R * (Real.sqrt N)⁻¹ := by positivity
  obtain ⟨m, hm⟩ := exists_median_measureReal_abs_sub_ge_le ν (v := v) (D := 2) (by norm_num)
    (fun _ a b => Int.abs_units_cast_sub_le_two a b)
    (convex_setOf_norm_pivotMagnetization_le k₀ A R)
    (G := G) (fun a => convex_setOf_pressure_le k₀ A hA hβ.le hι a) hLpos
    (fun X hX Y hY => pressure_sub_le k₀ A hA hβ.le hι hX hY) hcpos
  refine ⟨m, fun u hu => ?_⟩
  have e := hL.measureReal_eq (p := fun x => u ≤ |G (valVec v x) - m|) .of_discrete
  have hrew : {ω | u ≤ |N⁻¹ * Real.log (∑ σ ∈ A, Real.exp (β * Fintype.card ι / 2 *
      ‖N⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) • (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) :
        EuclideanSpace ℝ κ)‖ ^ 2)) - m|} =
      {ω | u ≤ |G (valVec v fun q => ζ q.val ω) - m|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hG, hmag]
  rw [hrew, e]
  refine (hm u hu).trans ?_
  have hE : Real.exp (-(u ^ 2 / (4 * 2 ^ 2 * (β * R * (Real.sqrt N)⁻¹) ^ 2))) =
      Real.exp (-(N * u ^ 2 / (16 * (1281 * B) * β ^ 2))) := by
    congr 2
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hNpos.le, hR, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [hE]
  set c := (Measure.pi ν).real {x | valVec v x ∈ Ct}
  have hE0 := Real.exp_pos (-(N * u ^ 2 / (16 * (1281 * B) * β ^ 2)))
  have h1 : 4 / c ≤ 4 / (1 - 4 * Real.exp (-(6 * N))) :=
    div_le_div_of_nonneg_left (by norm_num)
      (by linarith [exp_neg_six_mul_le_one_seventh (Nat.one_le_cast.2 hι : (1 : ℝ) ≤ N)]) hc
  nlinarith [mul_le_mul_of_nonneg_right h1 hE0.le]

end Assembly

/-- **Lemma 4.4.5 in the form (4.122)** for the pivot state. For `β > 0` and `B ≥ 1` there is `K`,
uniform in the sizes `N`, `M ≤ B N`, the spin set `A` and the probability space, such that the
restricted pressure `N⁻¹ log ∑ σ ∈ A, exp (β N ‖m_ζ σ‖² / 2)` has a center `m` with
`ℙ (u ≤ |pressure - m|) ≤ K exp (-N u² / K)` for all `0 ≤ u ≤ 1`. -/
theorem exists_const_measureReal_abs_pressure_sub_ge_le_of_load {β B : ℝ} (hβ : 0 < β)
    (hB : 1 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {ι κ : Type*} [Fintype ι] [Fintype κ]
      (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      (Fintype.card κ : ℝ) ≤ B * Fintype.card ι → 0 < Fintype.card ι →
      ∀ A : Finset (ι → ℤˣ), ∃ m : ℝ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        P.real {ω | u ≤ |(Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ ∈ A, Real.exp
          (β * Fintype.card ι / 2 * ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
            (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)‖ ^ 2)) - m|} ≤
          K * Real.exp (-(Fintype.card ι * u ^ 2 / K)) := by
  set C₀ : ℝ := 16 * (1281 * B) * β ^ 2 with hC₀
  have hC₀pos : 0 < C₀ := by positivity
  refine ⟨max 16 C₀, lt_max_of_lt_left (by norm_num), ?_⟩
  intro Ω _ P _ ι κ _ _ k₀ ζ hpiv hind hlaw hload hι A
  rcases A.eq_empty_or_nonempty with rfl | hA
  · -- an empty spin set has pressure `0` identically
    refine ⟨0, fun u hu _ => ?_⟩
    simp only [Finset.sum_empty, Real.log_zero, mul_zero, zero_sub, abs_neg, abs_zero]
    rcases hu.eq_or_lt with rfl | hpos
    · simp
    · rw [show {ω : Ω | u ≤ 0} = ∅ from Set.eq_empty_of_forall_notMem fun ω h => by
        simp only [Set.mem_ofPred_eq] at h; linarith, measureReal_empty]
      have hK : (0 : ℝ) < max 16 C₀ := lt_max_of_lt_left (by norm_num)
      positivity
  obtain ⟨m, hm⟩ :=
    exists_median_measureReal_abs_pressure_sub_ge_le_of_load k₀ hpiv hind hlaw hB hload hι hβ A hA
  refine ⟨m, fun u hu hu1 => (hm u hu).trans ?_⟩
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by
    have h : 1 ≤ Fintype.card ι := hι
    rw [hN]; exact_mod_cast h
  set K : ℝ := max 16 C₀ with hK
  have hK16 : 16 ≤ K := le_max_left _ _
  have hKC : C₀ ≤ K := le_max_right _ _
  have hKpos : 0 < K := by linarith
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  -- the exponentials
  have hexp : Real.exp (-(N * u ^ 2 / C₀)) ≤ Real.exp (-(N * u ^ 2 / K)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (by positivity) hC₀pos hKC
  have hexp6 : Real.exp (-(6 * N)) ≤ Real.exp (-(N * u ^ 2 / K)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_iff₀ hKpos]
    nlinarith
  have hden : 1 / 3 ≤ 1 - 4 * Real.exp (-(6 * N)) := by
    linarith [exp_neg_six_mul_le_one_seventh (N := N) (by linarith)]
  have hcoef : 4 / (1 - 4 * Real.exp (-(6 * N))) ≤ 12 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hE := Real.exp_pos (-(N * u ^ 2 / K))
  have hE0 := Real.exp_pos (-(N * u ^ 2 / C₀))
  have e1 : 4 / (1 - 4 * Real.exp (-(6 * N))) *
      Real.exp (-(N * u ^ 2 / (16 * (1281 * B) * β ^ 2))) ≤ 12 * Real.exp (-(N * u ^ 2 / K)) := by
    rw [← hC₀]
    calc _ ≤ 12 * Real.exp (-(N * u ^ 2 / C₀)) := mul_le_mul hcoef le_rfl hE0.le (by norm_num)
      _ ≤ 12 * Real.exp (-(N * u ^ 2 / K)) := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right hK16 hE.le]

/-- **Lemma 4.4.5 in the form (4.122)** for the pivot state. For `β > 0` there is `K`, uniform in
the sizes `N, M ≤ N`, the spin set `A` and the probability space, such that the restricted
pressure `N⁻¹ log ∑ σ ∈ A, exp (β N ‖m_ζ σ‖² / 2)` has a center `m` with
`ℙ (u ≤ |pressure - m|) ≤ K exp (-N u² / K)` for all `0 ≤ u ≤ 1`. -/
theorem exists_const_measureReal_abs_pressure_sub_ge_le {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {ι κ : Type*} [Fintype ι] [Fintype κ]
      (k₀ : κ) {ζ : ι × κ → Ω → ℤˣ}, (∀ i ω, ζ (i, k₀) ω = 1) →
      iIndepFun (fun (q : {p : ι × κ // p.2 ≠ k₀}) => ζ q.val) P →
      (∀ q : {p : ι × κ // p.2 ≠ k₀}, HasLaw (ζ q.val) (uniformOn (Set.univ : Set ℤˣ)) P) →
      Fintype.card κ ≤ Fintype.card ι → 0 < Fintype.card ι →
      ∀ A : Finset (ι → ℤˣ), ∃ m : ℝ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
        P.real {ω | u ≤ |(Fintype.card ι : ℝ)⁻¹ * Real.log (∑ σ ∈ A, Real.exp
          (β * Fintype.card ι / 2 * ‖(Fintype.card ι : ℝ)⁻¹ • ∑ i, ((σ i : ℤ) : ℝ) •
            (WithLp.toLp 2 fun k => ((ζ (i, k) ω : ℤ) : ℝ) : EuclideanSpace ℝ κ)‖ ^ 2)) - m|} ≤
          K * Real.exp (-(Fintype.card ι * u ^ 2 / K)) := by
  obtain ⟨K, hK, H⟩ := exists_const_measureReal_abs_pressure_sub_ge_le_of_load hβ le_rfl
  refine ⟨K, hK, ?_⟩
  intro Ω _ P _ ι κ _ _ k₀ ζ hpiv hind hlaw hload hι A
  refine H k₀ hpiv hind hlaw ?_ hι A
  simpa using (Nat.cast_le (α := ℝ)).2 hload

end SpinGlasses
