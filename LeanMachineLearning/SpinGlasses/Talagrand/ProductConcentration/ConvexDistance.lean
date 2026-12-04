/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ProductConcentration.ConvexDistanceNumeric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Talagrand's convex distance on a finite product

Talagrand, *A new look at independence*, Section 4 and 6 (the proof of Theorem 6.8 there gives
Lemma 4.4.5 of *Spin Glasses*). For a finite family of coordinates `ι` with values in a type `Ω`, a
set `A ⊆ ι → Ω` and a point `x`, the *convex distance* is the Euclidean distance from `0` to the
convex hull of the mismatch vectors `i ↦ 1_{x i ≠ y i}`, `y ∈ A`.

* `SpinGlasses.convexDist`: the convex distance `d (A, x)`.
-/

@[expose] public section

open Finset Metric

namespace SpinGlasses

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

/-- The vector is recovered from its first coordinate and tail. -/
theorem consVec_eq (w : EuclideanSpace ℝ (Fin (n + 1))) :
    w = consVec (w 0) (WithLp.toLp 2 fun i => w i.succ) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [consVec_apply_zero]
  · simp [consVec_apply_succ]

/-- Dropping the first coordinate. -/
noncomputable def dropVec : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun w := WithLp.toLp 2 fun i => w i.succ
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Evaluating the first coordinate. -/
noncomputable def headVec : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ℝ where
  toFun w := w 0
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Prepending a fixed first coordinate `0`. -/
noncomputable def consZero : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun v := consVec 0 v
  map_add' _ _ := by ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [consVec_apply_zero,
    consVec_apply_succ]
  map_smul' _ _ := by ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [consVec_apply_zero,
    consVec_apply_succ]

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

variable {n : ℕ} [Fintype Ω]

/-- Convexity of the squared norm along a segment. -/
theorem norm_add_smul_sq_le (a b : EuclideanSpace ℝ (Fin n)) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    ‖l • a + (1 - l) • b‖ ^ 2 ≤ l * ‖a‖ ^ 2 + (1 - l) * ‖b‖ ^ 2 := by
  have h2 : ‖l • a + (1 - l) • b‖ ≤ l * ‖a‖ + (1 - l) * ‖b‖ := by
    calc ‖l • a + (1 - l) • b‖ ≤ ‖l • a‖ + ‖(1 - l) • b‖ := norm_add_le _ _
      _ = l * ‖a‖ + (1 - l) * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith)]
  have h3 : 0 ≤ ‖l • a + (1 - l) • b‖ := norm_nonneg _
  have h4 := sq_nonneg (‖a‖ - ‖b‖)
  have h5 : 0 ≤ l * (1 - l) := mul_nonneg h0 (by linarith)
  calc ‖l • a + (1 - l) • b‖ ^ 2 ≤ (l * ‖a‖ + (1 - l) * ‖b‖) ^ 2 :=
        pow_le_pow_left₀ h3 h2 2
    _ ≤ l * ‖a‖ ^ 2 + (1 - l) * ‖b‖ ^ 2 := by nlinarith [mul_nonneg h5 h4]

/-- **The geometric step of Talagrand's induction.** Split off the first coordinate `t` of
`x = (t, x')`. Let `A_t` be the slice of `A` at `t` and `B` the projection of `A`. For `λ ∈ [0, 1]`
(`λ = 0` unless `A_t` is nonempty),
`d(A, x)² ≤ λ d(A_t, x')² + (1 - λ) d(B, x')² + (1 - λ)²`. -/
theorem convexDist_cons_sq_le {A : Set (Fin (n + 1) → Ω)} (x' : Fin n → Ω) (t : Ω)
    {B At : Set (Fin n → Ω)}
    (hAt : ∀ y', y' ∈ At ↔ (Fin.cons t y' : Fin (n + 1) → Ω) ∈ A)
    (hB : ∀ y', y' ∈ B ↔ ∃ s, (Fin.cons s y' : Fin (n + 1) → Ω) ∈ A) (hBne : B.Nonempty)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hlam : lam = 0 ∨ At.Nonempty) :
    convexDist A (Fin.cons t x' : Fin (n + 1) → Ω) ^ 2 ≤
      lam * convexDist At x' ^ 2 + (1 - lam) * convexDist B x' ^ 2 + (1 - lam) ^ 2 := by
  classical
  set M := mismatchVec (Fin.cons t x' : Fin (n + 1) → Ω) '' A with hM
  set ωl : (Fin n → Ω) → Ω := fun y' =>
    if h : ∃ s, (Fin.cons s y' : Fin (n + 1) → Ω) ∈ A then h.choose else t with hωl_def
  have hωl : ∀ y' ∈ B, (Fin.cons (ωl y') y' : Fin (n + 1) → Ω) ∈ A := by
    intro y' hy'
    have h := (hB y').1 hy'
    simp only [hωl_def, h, ↓reduceDIte]
    exact h.choose_spec
  set g : (Fin n → Ω) → EuclideanSpace ℝ (Fin (n + 1)) := fun y' =>
    consVec (if t = ωl y' then 0 else 1) (mismatchVec x' y') with hg
  have hgM : g '' B ⊆ M := by
    rintro _ ⟨y', hy', rfl⟩
    exact ⟨Fin.cons (ωl y') y', hωl y' hy', by simp only [hg, mismatchVec_cons]⟩
  obtain ⟨z₂, hz₂, hz₂n⟩ :=
    exists_mem_convexHull_norm_eq_convexDist (Set.toFinite B) hBne x'
  have hpi : dropVec '' convexHull ℝ (g '' B) = convexHull ℝ (mismatchVec x' '' B) := by
    rw [LinearMap.image_convexHull, ← Set.image_comp]
    congr 2
  obtain ⟨w, hw, hwz⟩ : ∃ w ∈ convexHull ℝ (g '' B), dropVec w = z₂ := by
    have : z₂ ∈ dropVec '' convexHull ℝ (g '' B) := hpi ▸ hz₂
    exact this
  have hwhead : 0 ≤ w 0 ∧ w 0 ≤ 1 := by
    have hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin (n + 1)) | headVec w ∈ Set.Icc (0 : ℝ) 1} :=
      (convex_Icc (0 : ℝ) 1).linear_preimage headVec
    have hsub : g '' B ⊆ {w : EuclideanSpace ℝ (Fin (n + 1)) | headVec w ∈ Set.Icc (0 : ℝ) 1} := by
      rintro _ ⟨y', -, rfl⟩
      simp only [Set.mem_ofPred_eq, headVec, LinearMap.coe_mk, AddHom.coe_mk, hg, consVec_apply_zero]
      split_ifs <;> simp
    exact convexHull_min hsub hconv hw
  have hwM : w ∈ convexHull ℝ M := convexHull_mono hgM hw
  have hw_eq : w = consVec (w 0) z₂ := by
    rw [← hwz]; exact consVec_eq w
  by_cases hAtne : At.Nonempty
  · obtain ⟨z₁, hz₁, hz₁n⟩ :=
      exists_mem_convexHull_norm_eq_convexDist (Set.toFinite At) hAtne x'
    have hp₁ : consZero z₁ ∈ convexHull ℝ M := by
      have h1 : consZero z₁ ∈ consZero '' convexHull ℝ (mismatchVec x' '' At) := ⟨z₁, hz₁, rfl⟩
      rw [LinearMap.image_convexHull, ← Set.image_comp] at h1
      refine convexHull_mono ?_ h1
      rintro _ ⟨y', hy', rfl⟩
      refine ⟨Fin.cons t y', (hAt y').1 hy', ?_⟩
      simp [mismatchVec_cons, consZero]
    have hq : lam • consZero z₁ + (1 - lam) • w ∈ convexHull ℝ M :=
      (convex_convexHull ℝ M) hp₁ hwM h0 (by linarith) (by ring)
    have hqeq : lam • consZero z₁ + (1 - lam) • w =
        consVec ((1 - lam) * w 0) (lam • z₁ + (1 - lam) • z₂) := by
      conv_lhs => rw [hw_eq]
      simp only [consZero, LinearMap.coe_mk, AddHom.coe_mk]
      rw [consVec_add_smul]
      congr 1
      ring
    have hd := convexDist_le_norm_of_mem hq
    have hd2 : convexDist A (Fin.cons t x') ^ 2 ≤ ‖lam • consZero z₁ + (1 - lam) • w‖ ^ 2 :=
      pow_le_pow_left₀ (convexDist_nonneg _ _) hd 2
    rw [hqeq, norm_sq_consVec] at hd2
    have h3 := norm_add_smul_sq_le z₁ z₂ h0 h1
    rw [hz₁n, hz₂n] at h3
    have h4 : ((1 - lam) * w 0) ^ 2 ≤ (1 - lam) ^ 2 := by
      have h5 : 0 ≤ 1 - lam := by linarith
      have : (1 - lam) * w 0 ≤ (1 - lam) * 1 := mul_le_mul_of_nonneg_left hwhead.2 h5
      have h6 : 0 ≤ (1 - lam) * w 0 := mul_nonneg h5 hwhead.1
      nlinarith
    linarith
  · have hl0 : lam = 0 := hlam.resolve_right hAtne
    subst hl0
    have hd := convexDist_le_norm_of_mem hwM
    have hd2 : convexDist A (Fin.cons t x') ^ 2 ≤ ‖w‖ ^ 2 :=
      pow_le_pow_left₀ (convexDist_nonneg _ _) hd 2
    rw [hw_eq, norm_sq_consVec, hz₂n] at hd2
    have : w 0 ^ 2 ≤ 1 := by nlinarith [hwhead.1, hwhead.2]
    simp only [zero_mul, sub_zero, one_mul, zero_add, one_pow]
    linarith

end Geometry

section Holder

/-- **Hölder's inequality for exponentials, in finite form.** For nonnegative weights `w` and real
functions `f, g` with positive exponential moments, and `λ ∈ [0, 1]`,
`∑ w e^{λ f + (1-λ) g} ≤ (∑ w e^f)^λ (∑ w e^g)^(1-λ)`. -/
theorem sum_mul_exp_convex_le {α : Type*} [Fintype α] (w f g : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hI₁ : 0 < ∑ a, w a * Real.exp (f a)) (hI₂ : 0 < ∑ a, w a * Real.exp (g a)) {l : ℝ}
    (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    ∑ a, w a * Real.exp (l * f a + (1 - l) * g a) ≤
      (∑ a, w a * Real.exp (f a)) ^ l * (∑ a, w a * Real.exp (g a)) ^ (1 - l) := by
  set I₁ := ∑ a, w a * Real.exp (f a) with hI₁def
  set I₂ := ∑ a, w a * Real.exp (g a) with hI₂def
  have hK : 0 < I₁ ^ l * I₂ ^ (1 - l) := by positivity
  have key : ∀ a, w a * Real.exp (l * f a + (1 - l) * g a) ≤
      I₁ ^ l * I₂ ^ (1 - l) * (l * (w a * Real.exp (f a) / I₁) +
        (1 - l) * (w a * Real.exp (g a) / I₂)) := by
    intro a
    have hamgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := l) (w₂ := 1 - l) (p₁ :=
      Real.exp (f a) / I₁) (p₂ := Real.exp (g a) / I₂) h0 (by linarith) (by positivity)
      (by positivity) (by ring)
    have e1 : Real.exp (l * f a + (1 - l) * g a) =
        Real.exp (f a) ^ l * Real.exp (g a) ^ (1 - l) := by
      rw [Real.exp_add, mul_comm l, mul_comm (1 - l), Real.exp_mul, Real.exp_mul]
    have e2 : Real.exp (f a) ^ l * Real.exp (g a) ^ (1 - l) =
        I₁ ^ l * I₂ ^ (1 - l) * ((Real.exp (f a) / I₁) ^ l * (Real.exp (g a) / I₂) ^ (1 - l)) := by
      rw [Real.div_rpow (Real.exp_pos _).le hI₁.le, Real.div_rpow (Real.exp_pos _).le hI₂.le]
      field_simp
    rw [e1, e2]
    have hwa := hw a
    calc w a * (I₁ ^ l * I₂ ^ (1 - l) *
          ((Real.exp (f a) / I₁) ^ l * (Real.exp (g a) / I₂) ^ (1 - l)))
        = I₁ ^ l * I₂ ^ (1 - l) * (w a *
          ((Real.exp (f a) / I₁) ^ l * (Real.exp (g a) / I₂) ^ (1 - l))) := by ring
      _ ≤ I₁ ^ l * I₂ ^ (1 - l) * (w a * (l * (Real.exp (f a) / I₁) +
          (1 - l) * (Real.exp (g a) / I₂))) := by gcongr
      _ = _ := by ring
  calc ∑ a, w a * Real.exp (l * f a + (1 - l) * g a)
      ≤ ∑ a, I₁ ^ l * I₂ ^ (1 - l) * (l * (w a * Real.exp (f a) / I₁) +
        (1 - l) * (w a * Real.exp (g a) / I₂)) := Finset.sum_le_sum fun a _ => key a
    _ = I₁ ^ l * I₂ ^ (1 - l) * (l * (∑ a, w a * Real.exp (f a) / I₁) +
        (1 - l) * (∑ a, w a * Real.exp (g a) / I₂)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = I₁ ^ l * I₂ ^ (1 - l) := by
        rw [← Finset.sum_div, ← Finset.sum_div]
        have h1 : (∑ a, w a * Real.exp (f a)) / I₁ = 1 := div_self hI₁.ne'
        have h2 : (∑ a, w a * Real.exp (g a)) / I₂ = 1 := div_self hI₂.ne'
        rw [h1, h2]; ring

end Holder

section Induction

variable [Fintype Ω]

omit [DecidableEq Ω] in
/-- Product weights sum to one. -/
theorem sum_prod_weight_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ] (p : κ → Ω → ℝ)
    (hp1 : ∀ i, ∑ ω, p i ω = 1) : ∑ x : κ → Ω, ∏ i, p i (x i) = 1 := by
  have := Finset.prod_univ_sum (fun i => (Finset.univ : Finset Ω)) p
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  exact Finset.prod_eq_one fun i _ => hp1 i

omit [DecidableEq Ω] [Fintype Ω] in
/-- Product weights are nonnegative. -/
theorem prod_weight_nonneg {κ : Type*} [Fintype κ] (p : κ → Ω → ℝ) (hp0 : ∀ i ω, 0 ≤ p i ω)
    (x : κ → Ω) : 0 ≤ ∏ i, p i (x i) :=
  Finset.prod_nonneg fun i _ => hp0 i (x i)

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

open Classical in
/-- The slice of `A` at the value `t` of the first coordinate. -/
noncomputable def prodSlice (A : Finset (Fin (n + 1) → Ω)) (t : Ω) : Finset (Fin n → Ω) :=
  Finset.univ.filter fun y => (Fin.cons t y : Fin (n + 1) → Ω) ∈ A

open Classical in
/-- The projection of `A` that forgets the first coordinate. -/
noncomputable def prodProj (A : Finset (Fin (n + 1) → Ω)) : Finset (Fin n → Ω) :=
  Finset.univ.filter fun y => ∃ s, (Fin.cons s y : Fin (n + 1) → Ω) ∈ A

/-- Membership in a slice. -/
theorem mem_prodSlice {A : Finset (Fin (n + 1) → Ω)} {t : Ω} {y : Fin n → Ω} :
    y ∈ prodSlice A t ↔ (Fin.cons t y : Fin (n + 1) → Ω) ∈ A := by
  classical
  simp [prodSlice]

/-- Membership in the projection. -/
theorem mem_prodProj {A : Finset (Fin (n + 1) → Ω)} {y : Fin n → Ω} :
    y ∈ prodProj A ↔ ∃ s, (Fin.cons s y : Fin (n + 1) → Ω) ∈ A := by
  classical
  simp [prodProj]

/-- A slice is contained in the projection. -/
theorem prodSlice_subset_prodProj (A : Finset (Fin (n + 1) → Ω)) (t : Ω) :
    prodSlice A t ⊆ prodProj A := fun _ hy => mem_prodProj.2 ⟨t, mem_prodSlice.1 hy⟩

end Slices

section SliceBound

variable {n : ℕ} [Fintype Ω]

omit [Fintype ι] in
/-- `exp (1 / 4) ≤ 2`. -/
theorem exp_quarter_le_two : Real.exp (1 / 4 : ℝ) ≤ 2 := by
  have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 4) (by norm_num) (by norm_num)
  norm_num at this ⊢
  linarith

/-- **The slice bound of Talagrand's induction.** If the claim holds for products of `n`
coordinates, then for `A ⊆ Ω ^ (n + 1)`, any first coordinate `t` and `b = P' (B) > 0`,
`∫ exp (d (A, (t, x'))² / 4) dP' (x') ≤ (2 - P' (A_t) / b) / b`. -/
theorem slice_bound (p : Fin n → Ω → ℝ) (hp0 : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1)
    (hIH : ∀ A' : Finset (Fin n → Ω), 0 < prodMass p A' →
      ∑ x, (∏ i, p i (x i)) * Real.exp (convexDist (A' : Set (Fin n → Ω)) x ^ 2 / 4) ≤
        (prodMass p A')⁻¹)
    (A : Finset (Fin (n + 1) → Ω)) (t : Ω) (hB : 0 < prodMass p (prodProj A)) :
    ∑ x, (∏ i, p i (x i)) * Real.exp (convexDist (A : Set (Fin (n + 1) → Ω))
        (Fin.cons t x : Fin (n + 1) → Ω) ^ 2 / 4) ≤
      (2 - prodMass p (prodSlice A t) / prodMass p (prodProj A)) / prodMass p (prodProj A) := by
  classical
  set b := prodMass p (prodProj A) with hb
  set a := prodMass p (prodSlice A t) with ha
  have hw0 : ∀ x : Fin n → Ω, 0 ≤ ∏ i, p i (x i) := prod_weight_nonneg p hp0
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun y _ => hw0 y
  have hab : a ≤ b :=
    Finset.sum_le_sum_of_subset_of_nonneg (prodSlice_subset_prodProj A t) fun y _ _ => hw0 y
  have hBne : (prodProj A).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [hb, prodMass_def, h] at hB
  have hAt : ∀ y, y ∈ (↑(prodSlice A t) : Set (Fin n → Ω)) ↔
      (Fin.cons t y : Fin (n + 1) → Ω) ∈ (↑A : Set (Fin (n + 1) → Ω)) := fun y => by
    simp only [Finset.mem_coe, mem_prodSlice]
  have hBm : ∀ y, y ∈ (↑(prodProj A) : Set (Fin n → Ω)) ↔
      ∃ s, (Fin.cons s y : Fin (n + 1) → Ω) ∈ (↑A : Set (Fin (n + 1) → Ω)) := fun y => by
    simp only [Finset.mem_coe, mem_prodProj]
  have hI₂ := hIH (prodProj A) hB
  have hone : ∀ f : (Fin n → Ω) → ℝ, (∀ x, 0 ≤ f x) →
      1 ≤ ∑ x, (∏ i, p i (x i)) * Real.exp (f x) := by
    intro f hf
    calc (1 : ℝ) = ∑ x : Fin n → Ω, ∏ i, p i (x i) := (sum_prod_weight_eq_one p hp1).symm
      _ ≤ _ := Finset.sum_le_sum fun x _ => by
        calc ∏ i, p i (x i) = (∏ i, p i (x i)) * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_exp (hf x)) (hw0 x)
  by_cases hapos : 0 < a
  · have hAtne : (prodSlice A t).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [ha, prodMass_def, h] at hapos
    have hr0 : 0 < a / b := div_pos hapos hB
    have hr1 : a / b ≤ 1 := (div_le_one hB).2 hab
    obtain ⟨lam, hl0, hl1, hlam⟩ := exists_lambda_rpow_mul_exp_le_two_sub hr0 hr1
    have hI₁ := hIH (prodSlice A t) hapos
    set f : (Fin n → Ω) → ℝ := fun x => convexDist (↑(prodSlice A t) : Set (Fin n → Ω)) x ^ 2 / 4
    set g : (Fin n → Ω) → ℝ := fun x => convexDist (↑(prodProj A) : Set (Fin n → Ω)) x ^ 2 / 4
    have hf0 : ∀ x, 0 ≤ f x := fun x => by positivity
    have hg0 : ∀ x, 0 ≤ g x := fun x => by positivity
    have hpt : ∀ x : Fin n → Ω,
        Real.exp (convexDist (A : Set (Fin (n + 1) → Ω)) (Fin.cons t x : Fin (n + 1) → Ω) ^ 2 / 4)
          ≤ Real.exp ((1 - lam) ^ 2 / 4) * Real.exp (lam * f x + (1 - lam) * g x) := by
      intro x
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := convexDist_cons_sq_le (A := (↑A : Set (Fin (n + 1) → Ω))) x t hAt hBm
        ((Finset.coe_nonempty).2 hBne) hl0 hl1 (Or.inr ((Finset.coe_nonempty).2 hAtne))
      simp only [f, g]
      linarith
    have hJ₁ : 0 < ∑ x, (∏ i, p i (x i)) * Real.exp (f x) := lt_of_lt_of_le one_pos (hone f hf0)
    have hJ₂ : 0 < ∑ x, (∏ i, p i (x i)) * Real.exp (g x) := lt_of_lt_of_le one_pos (hone g hg0)
    have hH := sum_mul_exp_convex_le (fun x : Fin n → Ω => ∏ i, p i (x i)) f g hw0 hJ₁ hJ₂ hl0 hl1
    have hr1' : (∑ x, (∏ i, p i (x i)) * Real.exp (f x)) ^ lam ≤ a⁻¹ ^ lam :=
      Real.rpow_le_rpow hJ₁.le hI₁ hl0
    have hr2' : (∑ x, (∏ i, p i (x i)) * Real.exp (g x)) ^ (1 - lam) ≤ b⁻¹ ^ (1 - lam) :=
      Real.rpow_le_rpow hJ₂.le hI₂ (by linarith)
    calc ∑ x, (∏ i, p i (x i)) * Real.exp (convexDist (A : Set (Fin (n + 1) → Ω))
            (Fin.cons t x : Fin (n + 1) → Ω) ^ 2 / 4)
        ≤ ∑ x, (∏ i, p i (x i)) *
            (Real.exp ((1 - lam) ^ 2 / 4) * Real.exp (lam * f x + (1 - lam) * g x)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hw0 x)
      _ = Real.exp ((1 - lam) ^ 2 / 4) *
            ∑ x, (∏ i, p i (x i)) * Real.exp (lam * f x + (1 - lam) * g x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ Real.exp ((1 - lam) ^ 2 / 4) *
            ((∑ x, (∏ i, p i (x i)) * Real.exp (f x)) ^ lam *
              (∑ x, (∏ i, p i (x i)) * Real.exp (g x)) ^ (1 - lam)) :=
          mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le
      _ ≤ Real.exp ((1 - lam) ^ 2 / 4) * (a⁻¹ ^ lam * b⁻¹ ^ (1 - lam)) := by
          gcongr
      _ = b⁻¹ * ((a / b) ^ (-lam) * Real.exp ((1 - lam) ^ 2 / 4)) := by
          rw [inv_rpow_mul_inv_rpow hapos hB]; ring
      _ ≤ b⁻¹ * (2 - a / b) := mul_le_mul_of_nonneg_left hlam (inv_nonneg.2 hB.le)
      _ = (2 - a / b) / b := by ring
  · have ha00 : a = 0 := le_antisymm (not_lt.1 hapos) ha0
    have hpt : ∀ x : Fin n → Ω,
        Real.exp (convexDist (A : Set (Fin (n + 1) → Ω)) (Fin.cons t x : Fin (n + 1) → Ω) ^ 2 / 4)
          ≤ Real.exp (1 / 4) *
            Real.exp (convexDist (↑(prodProj A) : Set (Fin n → Ω)) x ^ 2 / 4) := by
      intro x
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := convexDist_cons_sq_le (A := (↑A : Set (Fin (n + 1) → Ω))) x t hAt hBm
        ((Finset.coe_nonempty).2 hBne) (le_refl (0 : ℝ)) zero_le_one (Or.inl rfl)
      linarith
    calc ∑ x, (∏ i, p i (x i)) * Real.exp (convexDist (A : Set (Fin (n + 1) → Ω))
            (Fin.cons t x : Fin (n + 1) → Ω) ^ 2 / 4)
        ≤ ∑ x, (∏ i, p i (x i)) * (Real.exp (1 / 4) *
            Real.exp (convexDist (↑(prodProj A) : Set (Fin n → Ω)) x ^ 2 / 4)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hw0 x)
      _ = Real.exp (1 / 4) * ∑ x, (∏ i, p i (x i)) *
            Real.exp (convexDist (↑(prodProj A) : Set (Fin n → Ω)) x ^ 2 / 4) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ 2 * b⁻¹ := mul_le_mul exp_quarter_le_two hI₂
          (Finset.sum_nonneg fun x _ => mul_nonneg (hw0 x) (Real.exp_pos _).le) (by norm_num)
      _ = (2 - a / b) / b := by rw [ha00]; simp [div_eq_inv_mul]; ring

end SliceBound

section MainInduction

variable [Fintype Ω]

/-- Elementary inequality closing the induction: `(2 - P / b) / b ≤ 1 / P`. -/
theorem two_sub_div_div_le_inv {P b : ℝ} (hP : 0 < P) (hb : 0 < b) : (2 - P / b) / b ≤ P⁻¹ := by
  rw [div_le_iff₀ hb, ← sub_nonneg]
  have : P⁻¹ * b - (2 - P / b) = (b - P) ^ 2 / (P * b) := by field_simp; ring
  rw [this]; positivity

/-- **Talagrand's convex distance inequality on a finite product** (Theorem 4.1.1 of *A new look
at independence*, in the form `∫ exp (d (A, x)² / 4) dP ≤ 1 / P (A)`). For product weights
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
    intro p hp0 hp1 A hA
    classical
    have hAne : A.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [prodMass_def, h] at hA
    obtain ⟨y, hy⟩ := hAne
    have hAu : A = Finset.univ := by
      refine Finset.eq_univ_of_forall fun z => ?_
      have : z = y := Subsingleton.elim _ _
      rw [this]; exact hy
    have hd : ∀ x : Fin 0 → Ω, convexDist (A : Set (Fin 0 → Ω)) x = 0 := by
      intro x
      refine le_antisymm ?_ (convexDist_nonneg _ _)
      have h1 : mismatchVec x y ∈ convexHull ℝ (mismatchVec x '' (A : Set (Fin 0 → Ω))) :=
        subset_convexHull ℝ _ ⟨y, hy, rfl⟩
      refine (convexDist_le_norm_of_mem h1).trans (le_of_eq ?_)
      exact norm_eq_zero.2 (Subsingleton.elim _ _)
    simp only [hd]
    simp [prodMass_def, hAu]
  | succ n ih =>
    intro p hp0 hp1 A hA
    classical
    set p' : Fin n → Ω → ℝ := fun i => p i.succ with hp'
    have hIH := ih p' (fun i ω => hp0 _ _) (fun i => hp1 _)
    have hdecomp : ∀ F : (Fin (n + 1) → Ω) → ℝ,
        ∑ x, F x = ∑ t : Ω, ∑ x' : Fin n → Ω, F (Fin.cons t x') := by
      intro F
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Ω).sum_comp F, Fintype.sum_prod_type]
      rfl
    have hW : ∀ (t : Ω) (x' : Fin n → Ω),
        ∏ i : Fin (n + 1), p i ((Fin.cons t x' : Fin (n + 1) → Ω) i) =
          p 0 t * ∏ i : Fin n, p' i (x' i) := by
      intro t x'
      rw [Fin.prod_univ_succ]
      simp [hp']
    have hPA : prodMass p A = ∑ t : Ω, p 0 t * prodMass p' (prodSlice A t) := by
      calc prodMass p A = ∑ x : Fin (n + 1) → Ω, if x ∈ A then ∏ i, p i (x i) else 0 := by
            rw [prodMass_def, Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ t : Ω, ∑ x' : Fin n → Ω,
              if (Fin.cons t x' : Fin (n + 1) → Ω) ∈ A then
                ∏ i : Fin (n + 1), p i ((Fin.cons t x' : Fin (n + 1) → Ω) i) else 0 :=
            hdecomp _
        _ = ∑ t : Ω, p 0 t * prodMass p' (prodSlice A t) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [prodMass_def, Finset.mul_sum]
            simp only [prodSlice, Finset.sum_filter, hW]
    have hw0 : ∀ x : Fin n → Ω, 0 ≤ ∏ i, p' i (x i) := prod_weight_nonneg p' fun i ω => hp0 _ _
    have hslice_nonneg : ∀ t, 0 ≤ prodMass p' (prodSlice A t) := fun t =>
      Finset.sum_nonneg fun y _ => hw0 y
    -- positivity of the projection mass
    have hBpos : 0 < prodMass p' (prodProj A) := by
      rw [hPA] at hA
      obtain ⟨t, -, ht⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
        (f := fun _ => (0 : ℝ)) (g := fun t => p 0 t * prodMass p' (prodSlice A t))
        (by simpa using hA)
      have h1 : 0 < prodMass p' (prodSlice A t) := by
        by_contra h
        have : prodMass p' (prodSlice A t) = 0 := le_antisymm (not_lt.1 h) (hslice_nonneg t)
        simp [this] at ht
      exact lt_of_lt_of_le h1
        (Finset.sum_le_sum_of_subset_of_nonneg (prodSlice_subset_prodProj A t)
          fun y _ _ => hw0 y)
    set b := prodMass p' (prodProj A) with hb
    calc ∑ x, (∏ i, p i (x i)) * Real.exp (convexDist (A : Set (Fin (n + 1) → Ω)) x ^ 2 / 4)
        = ∑ t : Ω, p 0 t * ∑ x' : Fin n → Ω, (∏ i, p' i (x' i)) *
            Real.exp (convexDist (A : Set (Fin (n + 1) → Ω))
              (Fin.cons t x' : Fin (n + 1) → Ω) ^ 2 / 4) := by
          rw [hdecomp]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [hW]; ring
      _ ≤ ∑ t : Ω, p 0 t * ((2 - prodMass p' (prodSlice A t) / b) / b) :=
          Finset.sum_le_sum fun t _ =>
            mul_le_mul_of_nonneg_left (slice_bound p' (fun i ω => hp0 _ _) (fun i => hp1 _) hIH A t
              hBpos) (hp0 0 t)
      _ = (2 - prodMass p A / b) / b := by
          have h1 : ∑ t : Ω, p 0 t * ((2 - prodMass p' (prodSlice A t) / b) / b) =
              (2 * ∑ t : Ω, p 0 t - (∑ t : Ω, p 0 t * prodMass p' (prodSlice A t)) / b) / b := by
            rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun t _ => ?_
            ring
          rw [h1, ← hPA, hp1 0]; ring_nf
      _ ≤ (prodMass p A)⁻¹ := two_sub_div_div_le_inv hA hBpos

end MainInduction

end SpinGlasses
