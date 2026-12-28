/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Convex.LogSumExpNormSq
public import LeanMachineLearning.ForMathlib.Analysis.WeightedHolder
public import LeanMachineLearning.ForMathlib.Analysis.RatioBound
public import LeanMachineLearning.ForMathlib.Probability.Concentration.ConvexDistance.Numeric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Probability.Concentration.ConvexDistance
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance

/-!
# Talagrand's convex distance on a finite product

Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*
(arXiv:math/9406212), Section 4.1. For a finite family of coordinates `ι` with values in a type `Ω`,
a set `A ⊆ ι → Ω` and a point `x`, the *convex distance* is the Euclidean distance from `0` to the
convex hull of the mismatch vectors `i ↦ 1_{x i ≠ y i}`, `y ∈ A`.

## Main declarations

* `ConvexDistance.convexDist`: the convex distance `d (A, x)`, a real number.
* `ConvexDistance.ofReal_convexDist`: for nonempty `A` it agrees with Tau Ceti's
  `TauCeti.convexDistance`, a supremum of weighted Hamming distances with values in `ℝ≥0∞`.
* `ConvexDistance.prodMass`: the product mass `P (A) = ∑_{y ∈ A} ∏ i, p i (y i)` of a finite set.
* `ConvexDistance.convexDist_cons_sq_le`: the geometric step of the induction on the number of
  coordinates.
* `ConvexDistance.sum_mul_exp_convexDist_sq_le`: Talagrand's convex distance inequality
  `∑ x, P {x} exp (d (A, x)² / 4) ≤ 1 / P (A)` on `Ω ^ n`.
-/

@[expose] public section

open Finset Metric

namespace ConvexDistance

variable {ι Ω : Type*} [Fintype ι] [DecidableEq Ω]

/-- The mismatch vector `i ↦ 1_{x i ≠ y i}` of two points of a product. -/
noncomputable def mismatchVec (x y : ι → Ω) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => if x i = y i then 0 else 1

omit [Fintype ι] in
/-- The defining formula of `mismatchVec`, for rewriting. -/
theorem mismatchVec_apply (x y : ι → Ω) (i : ι) :
    mismatchVec x y i = if x i = y i then 0 else 1 := rfl

/-- **Talagrand's convex distance** of `x` to `A`: the distance from `0` to the convex hull of the
mismatch vectors of `x` with the points of `A`. -/
noncomputable def convexDist (A : Set (ι → Ω)) (x : ι → Ω) : ℝ :=
  Metric.infDist (0 : EuclideanSpace ℝ ι) (convexHull ℝ (mismatchVec x '' A))

/-- The defining formula of `convexDist`, for rewriting. -/
theorem convexDist_def (A : Set (ι → Ω)) (x : ι → Ω) :
    convexDist A x = Metric.infDist (0 : EuclideanSpace ℝ ι)
      (convexHull ℝ (mismatchVec x '' A)) := rfl

/-- **The two forms of the convex distance agree**: for nonempty `A`, the distance from `0` to the
convex hull of the mismatch vectors is the supremum of the weighted Hamming distances to `A` over
all nonnegative weights `a` with `∑ i, a i ^ 2 ≤ 1`, which defines `TauCeti.convexDistance`. -/
theorem ofReal_convexDist {A : Set (ι → Ω)} (hA : A.Nonempty) (x : ι → Ω) :
    ENNReal.ofReal (convexDist A x) = TauCeti.convexDistance A x :=
  (TauCeti.convexDistance_eq_infDist_convexHull hA x).symm

theorem convexDist_nonneg (A : Set (ι → Ω)) (x : ι → Ω) : 0 ≤ convexDist A x :=
  Metric.infDist_nonneg

/-- The convex distance is at most the norm of any point of the hull. -/
theorem convexDist_le_norm_of_mem {A : Set (ι → Ω)} {x : ι → Ω}
    {z : EuclideanSpace ℝ ι} (hz : z ∈ convexHull ℝ (mismatchVec x '' A)) :
    convexDist A x ≤ ‖z‖ := by
  rw [convexDist_def]
  have := Metric.infDist_le_dist_of_mem (x := (0 : EuclideanSpace ℝ ι)) hz
  simpa [dist_zero_left] using this

/-- For a nonempty finite set the convex distance is attained at a point of the hull. -/
theorem exists_mem_convexHull_norm_eq_convexDist {A : Set (ι → Ω)} (hA : A.Finite)
    (hne : A.Nonempty) (x : ι → Ω) :
    ∃ z ∈ convexHull ℝ (mismatchVec x '' A), ‖z‖ = convexDist A x := by
  have hc : IsCompact (convexHull ℝ (mismatchVec x '' A)) :=
    (hA.image _).isCompact_convexHull ℝ
  have hne' : (convexHull ℝ (mismatchVec x '' A)).Nonempty :=
    (convexHull_nonempty_iff (𝕜 := ℝ)).2 (hne.image _)
  obtain ⟨z, hz, hd⟩ := hc.exists_infDist_eq_dist hne' 0
  exact ⟨z, hz, by rw [convexDist_def, hd, dist_zero_left]⟩

section Cons

variable {n : ℕ}

/-- The vector `(c, v)` obtained by putting a new first coordinate `c` in front of `v`. -/
noncomputable def consVec (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons c (WithLp.ofLp v))

/-- The defining formula of `consVec` on coordinates. -/
theorem consVec_apply_zero (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) : consVec c v 0 = c := rfl

/-- The tail coordinates of `consVec`. -/
theorem consVec_apply_succ (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    consVec c v i.succ = v i := by
  simp [consVec]

/-- The squared norm of `consVec c v` is `c ^ 2 + ‖v‖ ^ 2`. -/
theorem norm_sq_consVec (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖consVec c v‖ ^ 2 = c ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [consVec_apply_zero, consVec_apply_succ]

/-- `consVec` is jointly linear in `(c, v)`. -/
theorem consVec_add_smul (a b : ℝ) (c₁ c₂ : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin n)) :
    a • consVec c₁ v₁ + b • consVec c₂ v₂ = consVec (a * c₁ + b * c₂) (a • v₁ + b • v₂) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [consVec_apply_zero]
  · simp [consVec_apply_succ]

/-- The mismatch vector of two prepended points. -/
theorem mismatchVec_cons (t s : Ω) (x y : Fin n → Ω) :
    mismatchVec (Fin.cons t x : Fin (n + 1) → Ω) (Fin.cons s y) =
      consVec (if t = s then 0 else 1) (mismatchVec x y) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [mismatchVec_apply, consVec_apply_zero]
  · simp [mismatchVec_apply, consVec_apply_succ]

end Cons

section Geometry

variable {n : ℕ}

/-- Let `z` be in the convex hull of the mismatch vectors of `x'` with the points of `B`. If every
point of `B` extends to a point of `A` by a first coordinate whose mismatch with `t` is in a convex
set `C`, then `(c, z)` is in the hull of the mismatch vectors of `(t, x')` for some `c ∈ C`. -/
private theorem exists_consVec_mem_convexHull {A : Set (Fin (n + 1) → Ω)} {C : Set ℝ}
    (hC : Convex ℝ C) (x' : Fin n → Ω) (t : Ω) {B : Set (Fin n → Ω)}
    (hB : ∀ y ∈ B, ∃ s, (Fin.cons s y : Fin (n + 1) → Ω) ∈ A ∧ (if t = s then (0 : ℝ) else 1) ∈ C)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ convexHull ℝ (mismatchVec x' '' B)) :
    ∃ c ∈ C, consVec c z ∈
      convexHull ℝ (mismatchVec (Fin.cons t x' : Fin (n + 1) → Ω) '' A) := by
  have hconv : Convex ℝ {v : EuclideanSpace ℝ (Fin n) | ∃ c ∈ C, consVec c v ∈
      convexHull ℝ (mismatchVec (Fin.cons t x' : Fin (n + 1) → Ω) '' A)} := by
    rintro v₁ ⟨c₁, hc₁, h₁⟩ v₂ ⟨c₂, hc₂, h₂⟩ a b ha hb hab
    refine ⟨a * c₁ + b * c₂, hC hc₁ hc₂ ha hb hab, ?_⟩
    rw [← consVec_add_smul]
    exact convex_convexHull ℝ _ h₁ h₂ ha hb hab
  refine convexHull_min ?_ hconv hz
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨s, hs, hsC⟩ := hB y hy
  exact ⟨_, hsC, subset_convexHull ℝ _ ⟨_, hs, mismatchVec_cons t s x' y⟩⟩

/-- **The geometric step of Talagrand's induction.** Split off the first coordinate `t` of
`x = (t, x')`. Let `A_t` be the slice of `A` at `t` and `B` the projection of `A`. For `λ ∈ [0, 1]`
(`λ = 0` unless `A_t` is nonempty),
`d(A, x)² ≤ λ d(A_t, x')² + (1 - λ) d(B, x')² + (1 - λ)²`. -/
theorem convexDist_cons_sq_le [Finite Ω] {A : Set (Fin (n + 1) → Ω)} (x' : Fin n → Ω) (t : Ω)
    {B At : Set (Fin n → Ω)}
    (hAt : ∀ y', y' ∈ At ↔ (Fin.cons t y' : Fin (n + 1) → Ω) ∈ A)
    (hB : ∀ y', y' ∈ B ↔ ∃ s, (Fin.cons s y' : Fin (n + 1) → Ω) ∈ A) (hBne : B.Nonempty)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hlam : lam = 0 ∨ At.Nonempty) :
    convexDist A (Fin.cons t x' : Fin (n + 1) → Ω) ^ 2 ≤
      lam * convexDist At x' ^ 2 + (1 - lam) * convexDist B x' ^ 2 + (1 - lam) ^ 2 := by
  obtain ⟨z₂, hz₂, hz₂n⟩ := exists_mem_convexHull_norm_eq_convexDist (Set.toFinite B) hBne x'
  obtain ⟨c, hc, hw⟩ := exists_consVec_mem_convexHull (convex_Icc (0 : ℝ) 1) x' t
    (fun y hy => ((hB y).1 hy).imp fun s hs => ⟨hs, by split_ifs <;> simp⟩) hz₂
  -- the point of the hull for the slice, which is not needed for `λ = 0`
  obtain ⟨z₁, hz₁n, hq⟩ : ∃ z₁, lam * ‖z₁‖ ^ 2 = lam * convexDist At x' ^ 2 ∧
      consVec ((1 - lam) * c) (lam • z₁ + (1 - lam) • z₂) ∈
        convexHull ℝ (mismatchVec (Fin.cons t x' : Fin (n + 1) → Ω) '' A) := by
    rcases hlam with rfl | hne
    · exact ⟨0, by simp, by simpa using hw⟩
    obtain ⟨z₁, hz₁, hz₁n⟩ := exists_mem_convexHull_norm_eq_convexDist (Set.toFinite At) hne x'
    obtain ⟨_, rfl, h⟩ := exists_consVec_mem_convexHull (convex_singleton (0 : ℝ)) x' t
      (fun y hy => ⟨t, (hAt y).1 hy, by simp⟩) hz₁
    refine ⟨z₁, by rw [hz₁n], ?_⟩
    have := convex_convexHull ℝ _ h hw h0 (sub_nonneg.2 h1) (add_sub_cancel _ _)
    rwa [consVec_add_smul, mul_zero, zero_add] at this
  have hd := pow_le_pow_left₀ (convexDist_nonneg _ _) (convexDist_le_norm_of_mem hq) 2
  rw [norm_sq_consVec] at hd
  have h3 := norm_add_smul_sq_le z₁ z₂ h0 h1
  rw [hz₁n, hz₂n] at h3
  have h4 : ((1 - lam) * c) ^ 2 ≤ (1 - lam) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 h1) hc.1)
      (mul_le_of_le_one_right (sub_nonneg.2 h1) hc.2) 2
  linarith

end Geometry


section Induction

variable [Fintype Ω]

/-- Real-power algebra for the slice bound: `a⁻¹^λ b⁻¹^(1-λ) = b⁻¹ (a/b)^(-λ)`. -/
theorem inv_rpow_mul_inv_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (l : ℝ) :
    a⁻¹ ^ l * b⁻¹ ^ (1 - l) = b⁻¹ * (a / b) ^ (-l) := by
  rw [Real.inv_rpow ha.le, Real.inv_rpow hb.le, Real.div_rpow ha.le hb.le, Real.rpow_neg ha.le,
    Real.rpow_neg hb.le, Real.rpow_sub hb]
  rw [Real.rpow_one]
  field_simp

end Induction

section Slices

variable {n : ℕ} [Fintype Ω]

omit [DecidableEq Ω] [Fintype Ω] in
/-- The product mass `∑_{y ∈ S} ∏ i, p i (y i)` of a finite set. -/
def prodMass {κ : Type*} [Fintype κ] (p : κ → Ω → ℝ) (S : Finset (κ → Ω)) : ℝ :=
  ∑ y ∈ S, ∏ i, p i (y i)

omit [DecidableEq Ω] [Fintype Ω] in
/-- The defining formula of `prodMass`, for rewriting. -/
theorem prodMass_def {κ : Type*} [Fintype κ] (p : κ → Ω → ℝ) (S : Finset (κ → Ω)) :
    prodMass p S = ∑ y ∈ S, ∏ i, p i (y i) := rfl

/-- The slice of `A` at the value `t` of the first coordinate. -/
noncomputable def prodSlice (A : Finset (Fin (n + 1) → Ω)) (t : Ω) : Finset (Fin n → Ω) :=
  Finset.univ.filter fun y => (Fin.cons t y : Fin (n + 1) → Ω) ∈ A

/-- The projection of `A` that forgets the first coordinate. -/
noncomputable def prodProj (A : Finset (Fin (n + 1) → Ω)) : Finset (Fin n → Ω) :=
  Finset.univ.filter fun y => ∃ s, (Fin.cons s y : Fin (n + 1) → Ω) ∈ A

/-- Membership in a slice. -/
theorem mem_prodSlice {A : Finset (Fin (n + 1) → Ω)} {t : Ω} {y : Fin n → Ω} :
    y ∈ prodSlice A t ↔ (Fin.cons t y : Fin (n + 1) → Ω) ∈ A := by
  simp [prodSlice]

/-- Membership in the projection. -/
theorem mem_prodProj {A : Finset (Fin (n + 1) → Ω)} {y : Fin n → Ω} :
    y ∈ prodProj A ↔ ∃ s, (Fin.cons s y : Fin (n + 1) → Ω) ∈ A := by
  simp [prodProj]

/-- A slice is contained in the projection. -/
theorem prodSlice_subset_prodProj (A : Finset (Fin (n + 1) → Ω)) (t : Ω) :
    prodSlice A t ⊆ prodProj A := fun _ hy => mem_prodProj.2 ⟨t, mem_prodSlice.1 hy⟩

end Slices

section SliceBound

variable {n : ℕ} [Fintype Ω]

/-- The geometric step and Hölder's inequality, for the integral over the last `n` coordinates. -/
private theorem sum_mul_exp_convexDist_cons_le (p : Fin n → Ω → ℝ) (hp0 : ∀ i ω, 0 ≤ p i ω)
    (A : Finset (Fin (n + 1) → Ω)) (t : Ω) (hB : (prodProj A).Nonempty) {lam : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hlam : lam = 0 ∨ (prodSlice A t).Nonempty) :
    ∑ x, (∏ i, p i (x i)) * Real.exp (convexDist (A : Set (Fin (n + 1) → Ω))
        (Fin.cons t x : Fin (n + 1) → Ω) ^ 2 / 4) ≤
      Real.exp ((1 - lam) ^ 2 / 4) *
        ((∑ x, (∏ i, p i (x i)) *
            Real.exp (convexDist (prodSlice A t : Set (Fin n → Ω)) x ^ 2 / 4)) ^ lam *
          (∑ x, (∏ i, p i (x i)) *
            Real.exp (convexDist (prodProj A : Set (Fin n → Ω)) x ^ 2 / 4)) ^ (1 - lam)) := by
  have hw0 (x : Fin n → Ω) : 0 ≤ ∏ i, p i (x i) := Finset.prod_nonneg fun i _ => hp0 i (x i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_mul_exp_add_le Finset.univ
    (fun x : Fin n → Ω => ∏ i, p i (x i)) _ _ (fun x _ => hw0 x) h0 h1) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hw0 x)
  have := convexDist_cons_sq_le (A := (A : Set (Fin (n + 1) → Ω))) x t
    (At := (prodSlice A t : Set (Fin n → Ω))) (B := (prodProj A : Set (Fin n → Ω)))
    (fun y => by simp only [Finset.mem_coe, mem_prodSlice])
    (fun y => by simp only [Finset.mem_coe, mem_prodProj]) (Finset.coe_nonempty.2 hB) h0 h1
    (hlam.imp_right Finset.coe_nonempty.2)
  linarith

omit [DecidableEq Ω] [Fintype Ω] in
/-- A set of positive product mass is nonempty. -/
private theorem nonempty_of_prodMass_pos {κ : Type*} [Fintype κ] {p : κ → Ω → ℝ}
    {S : Finset (κ → Ω)} (h : 0 < prodMass p S) : S.Nonempty :=
  Finset.nonempty_of_sum_ne_zero h.ne'

/-- **The slice bound of Talagrand's induction.** If the claim holds for products of `n`
coordinates, then for `A ⊆ Ω ^ (n + 1)`, any first coordinate `t` and `b = P' (B) > 0`,
`∫ exp (d (A, (t, x'))² / 4) dP' (x') ≤ (2 - P' (A_t) / b) / b`. The weights only have to be
nonnegative. -/
theorem slice_bound (p : Fin n → Ω → ℝ) (hp0 : ∀ i ω, 0 ≤ p i ω)
    (hIH : ∀ A' : Finset (Fin n → Ω), 0 < prodMass p A' →
      ∑ x, (∏ i, p i (x i)) * Real.exp (convexDist (A' : Set (Fin n → Ω)) x ^ 2 / 4) ≤
        (prodMass p A')⁻¹)
    (A : Finset (Fin (n + 1) → Ω)) (t : Ω) (hB : 0 < prodMass p (prodProj A)) :
    ∑ x, (∏ i, p i (x i)) * Real.exp (convexDist (A : Set (Fin (n + 1) → Ω))
        (Fin.cons t x : Fin (n + 1) → Ω) ^ 2 / 4) ≤
      (2 - prodMass p (prodSlice A t) / prodMass p (prodProj A)) / prodMass p (prodProj A) := by
  have hw0 (x : Fin n → Ω) : 0 ≤ ∏ i, p i (x i) := Finset.prod_nonneg fun i _ => hp0 i (x i)
  have hI0 (S : Finset (Fin n → Ω)) :
      0 ≤ ∑ x, (∏ i, p i (x i)) * Real.exp (convexDist (S : Set (Fin n → Ω)) x ^ 2 / 4) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw0 x) (Real.exp_pos _).le
  have hI₂ := hIH _ hB
  have hBne := nonempty_of_prodMass_pos hB
  set b := prodMass p (prodProj A)
  have ha : 0 ≤ prodMass p (prodSlice A t) := Finset.sum_nonneg fun y _ => hw0 y
  rcases ha.eq_or_lt with ha0 | hapos
  · refine (sum_mul_exp_convexDist_cons_le p hp0 A t hBne le_rfl zero_le_one (.inl rfl)).trans ?_
    simp only [← ha0, sub_zero, Real.rpow_zero, Real.rpow_one, one_mul, zero_div]
    rw [div_eq_mul_inv]
    refine mul_le_mul ?_ hI₂ (hI0 _) zero_le_two
    exact (one_pow (M := ℝ) 2).symm ▸ exp_quarter_le_four_thirds.trans (by norm_num)
  have hab : prodMass p (prodSlice A t) ≤ b :=
    Finset.sum_le_sum_of_subset_of_nonneg (prodSlice_subset_prodProj A t) fun y _ _ => hw0 y
  have hI₁ := hIH _ hapos
  have hAne := nonempty_of_prodMass_pos hapos
  set a := prodMass p (prodSlice A t)
  obtain ⟨lam, hl0, hl1, hlam⟩ :=
    exists_lambda_rpow_mul_exp_le_two_sub (div_pos hapos hB) ((div_le_one hB).2 hab)
  refine (sum_mul_exp_convexDist_cons_le p hp0 A t hBne hl0 hl1 (.inr hAne)).trans ?_
  calc _ ≤ Real.exp ((1 - lam) ^ 2 / 4) * (a⁻¹ ^ lam * b⁻¹ ^ (1 - lam)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (Real.rpow_le_rpow (hI0 _) hI₁ hl0)
          (Real.rpow_le_rpow (hI0 _) hI₂ (sub_nonneg.2 hl1)) (Real.rpow_nonneg (hI0 _) _)
          (Real.rpow_nonneg (inv_nonneg.2 ha) _)) (Real.exp_pos _).le
    _ = b⁻¹ * ((a / b) ^ (-lam) * Real.exp ((1 - lam) ^ 2 / 4)) := by
        rw [inv_rpow_mul_inv_rpow hapos hB]
        ring
    _ ≤ b⁻¹ * (2 - a / b) := mul_le_mul_of_nonneg_left hlam (inv_nonneg.2 hB.le)
    _ = (2 - a / b) / b := by ring

end SliceBound

section MainInduction

variable [Fintype Ω]

omit [DecidableEq Ω] in
/-- Splitting the first coordinate off a weighted sum over a product. -/
private theorem sum_prod_mul_eq_sum_cons {n : ℕ} (p : Fin (n + 1) → Ω → ℝ)
    (G : (Fin (n + 1) → Ω) → ℝ) : ∑ x, (∏ i, p i (x i)) * G x =
      ∑ t, p 0 t * ∑ x' : Fin n → Ω, (∏ i, p i.succ (x' i)) * G (Fin.cons t x') := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Ω).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, mul_assoc]

/-- The product mass of a set is the average of the masses of its slices. -/
private theorem prodMass_eq_sum_prodSlice {n : ℕ} (p : Fin (n + 1) → Ω → ℝ)
    (A : Finset (Fin (n + 1) → Ω)) :
    prodMass p A = ∑ t, p 0 t * prodMass (fun i => p i.succ) (prodSlice A t) := by
  have h := sum_prod_mul_eq_sum_cons p fun x => if x ∈ A then 1 else 0
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, prodMass_def,
    prodSlice, Finset.sum_filter] using h

/-- The induction start of the convex distance inequality: a product without coordinates. -/
private theorem sum_mul_exp_convexDist_sq_le_zero (p : Fin 0 → Ω → ℝ) {A : Finset (Fin 0 → Ω)}
    (hA : A.Nonempty) :
    ∑ x, (∏ i, p i (x i)) * Real.exp (convexDist (A : Set (Fin 0 → Ω)) x ^ 2 / 4) ≤
      (prodMass p A)⁻¹ := by
  obtain ⟨y, hy⟩ := hA
  have hAu : A = Finset.univ := Finset.eq_univ_of_forall fun z => Subsingleton.elim y z ▸ hy
  have hd (x : Fin 0 → Ω) : convexDist (A : Set (Fin 0 → Ω)) x = 0 := by
    refine le_antisymm ?_ (convexDist_nonneg _ _)
    exact (convexDist_le_norm_of_mem (subset_convexHull ℝ _ ⟨y, hy, rfl⟩)).trans_eq
      (norm_eq_zero.2 (Subsingleton.elim _ _))
  simp only [hd]
  simp [prodMass_def, hAu]

/-- **Talagrand's convex distance inequality on a finite product** (Talagrand, *Concentration
of measure and isoperimetric inequalities in product spaces*, arXiv:math/9406212, Theorem 4.1.1, for
a finite alphabet: `∫ exp (d (A, x)² / 4) dP ≤ 1 / P (A)`). For product weights
`p i : Ω → ℝ` (nonnegative, summing to one) and a finite set `A` of positive mass,
`∑ x, (∏ i, p i (x i)) exp (d (A, x)² / 4) ≤ 1 / P (A)`. -/
theorem sum_mul_exp_convexDist_sq_le :
    ∀ (n : ℕ) (p : Fin n → Ω → ℝ), (∀ i ω, 0 ≤ p i ω) → (∀ i, ∑ ω, p i ω = 1) →
      ∀ A : Finset (Fin n → Ω), 0 < prodMass p A →
        ∑ x, (∏ i, p i (x i)) * Real.exp (convexDist (A : Set (Fin n → Ω)) x ^ 2 / 4) ≤
          (prodMass p A)⁻¹ := by
  intro n
  induction n with
  | zero =>
    exact fun p _ _ A hA => sum_mul_exp_convexDist_sq_le_zero p (nonempty_of_prodMass_pos hA)
  | succ n ih =>
    intro p hp0 hp1 A hA
    have hPA := prodMass_eq_sum_prodSlice p A
    set p' : Fin n → Ω → ℝ := fun i => p i.succ
    set b := prodMass p' (prodProj A)
    -- the mass of `A` is at most the mass of its projection
    have hb : 0 < b := hA.trans_le <| calc
      prodMass p A ≤ ∑ t, p 0 t * b := hPA.trans_le <| Finset.sum_le_sum fun t _ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (prodSlice_subset_prodProj A t) fun y _ _ => Finset.prod_nonneg fun i _ => hp0 _ _)
          (hp0 0 t)
      _ = b := by rw [← Finset.sum_mul, hp1 0, one_mul]
    rw [sum_prod_mul_eq_sum_cons]
    calc _ ≤ ∑ t : Ω, p 0 t * ((2 - prodMass p' (prodSlice A t) / b) / b) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
            (slice_bound p' (fun i ω => hp0 _ _) (ih p' (fun i ω => hp0 _ _) fun i => hp1 _) A t hb)
            (hp0 0 t)
      _ = (2 * ∑ t : Ω, p 0 t - (∑ t : Ω, p 0 t * prodMass p' (prodSlice A t)) / b) / b := by
          rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ = (2 - prodMass p A / b) / b := by rw [← hPA, hp1 0, mul_one]
      _ ≤ (prodMass p A)⁻¹ := by
          rw [sub_div, div_div, ← sq]
          exact two_div_sub_div_sq_le_inv hA b

end MainInduction

end ConvexDistance
