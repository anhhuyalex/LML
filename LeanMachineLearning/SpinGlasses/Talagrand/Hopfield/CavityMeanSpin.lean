/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.LocalizedCavity
public import LeanMachineLearning.SpinGlasses.Talagrand.Hopfield.OverlapFourthMoments

/-!
# The mean of one spin with an error of the order of the variance of the overlaps

The spin at the site `i₀` has the mean `⟨tanh (β ⟪x_{i₀}, z⟫ + h)⟩` for the localized Gibbs measure.
By the cavity formula this is a ratio of two averages without the row `x_{i₀}`, which is
independent of these averages. The expansion of `SignFieldCavity.lean` gives the mean of the first
and of the second power of the ratio over the row: it is `𝔼 tanh (β (μ + √r g) + h) ^ j` with
the means `μ` of the magnetization and `r` of the noise overlap, up to the mean square fluctuations
of the overlaps and the sum of the fourth moments of the magnetizations.

## Main results

* `SpinGlasses.exists_const_abs_integral_pivotRow_ratio_pow_sub_le`: the mean over one random row
  for an arbitrary probability measure.
* `SpinGlasses.exists_const_abs_integral_localizedGibbs_tanh_pow_sub_le`: the mean over all rows for
  the localized Gibbs measure.

## References

* M. Talagrand, *Mean Field Models for Spin Glasses*, Volume II, Sections 10.5 and 10.6. The book
  uses a smart path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace SpinGlasses

universe u v

/-- The four error terms as one integral over two replicas. -/
theorem integral_prod_fluctuations_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    {γ : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure γ] {R : ℝ} (hγ : ∀ᵐ z ∂γ, ‖z‖ ≤ R)
    (μ ρ r : ℝ) :
    ∫ p, ((p.1 k₀ - μ) ^ 2 + (‖offPivotProj k₀ p.1‖ ^ 2 - ρ) ^ 2 +
        (⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫ - r) ^ 2 + ∑ k, offPivotProj k₀ p.1 k ^ 4)
        ∂γ.prod γ =
      ∫ z, (z k₀ - μ) ^ 2 ∂γ + ∫ z, (‖offPivotProj k₀ z‖ ^ 2 - ρ) ^ 2 ∂γ +
        ∫ p, (⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫ - r) ^ 2 ∂γ.prod γ +
        ∫ z, ∑ k, offPivotProj k₀ z k ^ 4 ∂γ := by
  have hTc : Continuous (offPivotProj k₀) := (offPivotProj k₀).continuous_of_finiteDimensional
  have hi {f : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ} (hf : Continuous f) :
      Integrable f (γ.prod γ) := by
    refine integrable_comp_of_ae_mem_isCompact (Z := id) ((isCompact_closedBall
      (0 : EuclideanSpace ℝ κ) R).prod (isCompact_closedBall 0 R)) aemeasurable_id ?_ hf
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hγ,
      Measure.quasiMeasurePreserving_snd.ae hγ] with p h1 h2
    exact ⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩
  have hfst (f : EuclideanSpace ℝ κ → ℝ) : ∫ p, f p.1 ∂γ.prod γ = ∫ z, f z ∂γ := by
    simp [integral_fun_fst]
  have h1 := hi (f := fun p => (p.1 k₀ - μ) ^ 2) (by fun_prop)
  have h2 := hi (f := fun p => (‖offPivotProj k₀ p.1‖ ^ 2 - ρ) ^ 2) (by fun_prop)
  have h3 := hi (f := fun p => (⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫ - r) ^ 2) (by fun_prop)
  have h4 := hi (f := fun p => ∑ k, offPivotProj k₀ p.1 k ^ 4) (by fun_prop)
  rw [← hfst (fun z => (z k₀ - μ) ^ 2), ← hfst (fun z => (‖offPivotProj k₀ z‖ ^ 2 - ρ) ^ 2),
    ← hfst (fun z => ∑ k, offPivotProj k₀ z k ^ 4), ← integral_add' h1 h2,
    ← integral_add' (h1.add h2) h3, ← integral_add' ((h1.add h2).add h3) h4]
  rfl

/-- The field of a row at `z`, split into the pivot coordinate and the random signs. -/
theorem mul_inner_pivotRow_add_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (k₀ : κ) (β h : ℝ)
    (e : κ → ℤˣ) (z : EuclideanSpace ℝ κ) :
    β * ⟪pivotRow k₀ e, z⟫ + h =
      β * z k₀ + h + ∑ k, ((e k : ℤ) : ℝ) * (β * offPivotProj k₀ z k) := by
  have h1 : ⟪pivotRow k₀ e, z⟫ = z k₀ + ∑ k, ((e k : ℤ) : ℝ) * offPivotProj k₀ z k := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, pivotRow_apply,
      offPivotProj_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), ← Finset.add_sum_erase _
      (fun k => ((e k : ℤ) : ℝ) * if k = k₀ then 0 else z k) (Finset.mem_univ k₀)]
    simp only [ite_true, mul_one, mul_zero, zero_add]
    refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
    simp only [Finset.ne_of_mem_erase hk, ite_false]
    ring
  rw [h1, mul_add, Finset.mul_sum, add_right_comm]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)

private theorem sum_mul_apply_mul_mul_apply {κ : Type*} [Fintype κ] (β : ℝ)
    (y z : EuclideanSpace ℝ κ) : ∑ k, (β * y k) * (β * z k) = β ^ 2 * ⟪y, z⟫ := by
  simp only [PiLp.inner_apply, Finset.mul_sum, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem sum_mul_apply_sq {κ : Type*} [Fintype κ] (β : ℝ) (z : EuclideanSpace ℝ κ) :
    ∑ k, (β * z k) ^ 2 = β ^ 2 * ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, mul_pow]

/-- The comparison of constants in `exists_const_abs_integral_pivotRow_ratio_pow_sub_le`. -/
private theorem weighted_sum_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (β : ℝ) :
    β ^ 2 * a + β ^ 4 * b + β ^ 4 * c + β ^ 4 * d ≤ (β ^ 2 + β ^ 4 + 1) * (a + b + c + d) := by
  have b2 := sq_nonneg β
  have b4 : 0 ≤ β ^ 4 := by positivity
  linarith only [ha, hb, hc, hd, mul_nonneg b4 ha, mul_nonneg b2 hb, mul_nonneg b2 hc,
    mul_nonneg b2 hd]

/-- **The mean of one spin for a random row.** Let `γ` be a probability measure on a ball of radius
`R`, and let `x = pivotRow k₀ e` be a random row independent of `γ`. For `j = 1, 2` the mean over
`x` of the `j`-th power of `∫ sinh (β ⟪x, z⟫ + h) dγ / ∫ cosh (β ⟪x, z⟫ + h) dγ` is
`𝔼 tanh (β ∫ z k₀ dγ + h + β ‖∫ T dγ‖ g) ^ j`, where `T` removes the coordinate `k₀` and `g` is a
standard Gaussian variable. The error is a constant, which depends only on `β`, `h` and `R`, times
the mean square distances of `z k₀`, `‖T z‖²` and `⟪T z¹, T z²⟫` to arbitrary numbers `μ`, `ρ` and
`r`, plus the mean of `∑ k, (T z k) ^ 4`. -/
theorem exists_const_abs_integral_pivotRow_ratio_pow_sub_le (β h R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] (k₀ : κ)
      {γ : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure γ], (∀ᵐ z ∂γ, ‖z‖ ≤ R) →
      ∀ (μ ρ r : ℝ) (j : ℕ), (j = 1 ∨ j = 2) →
      |∫ e, ((∫ z, Real.sinh (β * ⟪pivotRow k₀ e, z⟫ + h) ∂γ) /
            ∫ z, Real.cosh (β * ⟪pivotRow k₀ e, z⟫ + h) ∂γ) ^ j
          ∂Measure.pi (fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) -
        ∫ g, Real.tanh (β * ∫ z, z k₀ ∂γ + h + √(β ^ 2 * ‖∫ z, offPivotProj k₀ z ∂γ‖ ^ 2) * g) ^ j
          ∂gaussianReal 0 1| ≤
      K * (∫ z, (z k₀ - μ) ^ 2 ∂γ + ∫ z, (‖offPivotProj k₀ z‖ ^ 2 - ρ) ^ 2 ∂γ +
        ∫ p, (⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫ - r) ^ 2 ∂γ.prod γ +
        ∫ z, ∑ k, offPivotProj k₀ z k ^ 4 ∂γ) := by
  obtain ⟨K, hK, H⟩ :=
    exists_const_abs_integral_pi_sign_pow_sub_integral_pow_tanh_le (2 * |β| * R)
  refine ⟨K * (β ^ 2 + β ^ 4 + 1), by positivity, ?_⟩
  intro κ _ _ k₀ γ _ hγ μ ρ r j hj
  obtain ⟨z₀, hz₀⟩ := hγ.exists
  have hR : 0 ≤ R := (norm_nonneg _).trans hz₀
  set T := offPivotProj k₀
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  have hid : Integrable (fun z : EuclideanSpace ℝ κ => z) γ :=
    .of_bound aestronglyMeasurable_id R hγ
  have hT : Integrable (fun z => T z) γ := .of_bound hTc.aestronglyMeasurable R
    (hγ.mono fun z hz => (norm_offPivotProj_le k₀ z).trans hz)
  have hcoord (k : κ) {f : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ} (hf : Integrable f γ) :
      ∫ z, f z k ∂γ = (∫ z, f z ∂γ) k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hf
  have hm : ‖∫ z, z ∂γ‖ ≤ R := by simpa using norm_integral_le_of_norm_le_const hγ
  have hz0 : Integrable (fun z => z k₀) γ := (EuclideanSpace.proj (𝕜 := ℝ) k₀).integrable_comp hid
  have hW : ∫ z, (β * z k₀ + h) ∂γ = β * ∫ z, z k₀ ∂γ + h := by
    rw [integral_add (hz0.const_mul β) (integrable_const h), integral_const_mul]
    simp
  have hfield (e) (z : EuclideanSpace ℝ κ) : β * ⟪pivotRow k₀ e, z⟫ + h =
    β * z k₀ + h + ∑ k, ((e k : ℤ) : ℝ) * (β * T z k) := mul_inner_pivotRow_add_eq k₀ β h e z
  have key := H (γ := γ) (W := fun z => β * z k₀ + h) (Z := fun z k => β * T z k)
    (Continuous.aemeasurable (by fun_prop)) (Continuous.aemeasurable (by fun_prop))
    (hγ.mono fun z hz => ?_) (hγ.mono fun z hz => ?_) (β * μ + h) (β ^ 2 * ρ) (β ^ 2 * r) j hj
  · simp only [sum_mul_apply_sq, sum_mul_apply_mul_mul_apply, hW, ← hfield, integral_const_mul,
      hcoord _ hT] at key
    have h2 (z : EuclideanSpace ℝ κ) : (β * z k₀ + h - (β * μ + h)) ^ 2 =
        β ^ 2 * (z k₀ - μ) ^ 2 := by ring
    have h3 (a b : ℝ) : (β ^ 2 * a - β ^ 2 * b) ^ 2 = β ^ 4 * (a - b) ^ 2 := by ring
    simp only [h2, h3, mul_pow, ← Finset.mul_sum, integral_const_mul] at key
    refine key.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    exact weighted_sum_le (integral_nonneg fun z => sq_nonneg _)
      (integral_nonneg fun z => sq_nonneg _) (integral_nonneg fun z => sq_nonneg _)
      (integral_nonneg fun z => Finset.sum_nonneg fun k _ => by positivity) β
  · have h1 : β * z k₀ + h - ∫ z, (β * z k₀ + h) ∂γ = β * (z - ∫ z, z ∂γ) k₀ := by
      rw [hW, hcoord k₀ hid, PiLp.sub_apply]
      ring
    rw [h1, abs_mul, mul_right_comm, mul_comm (2 * _)]
    have h2 := (PiLp.norm_apply_le (z - ∫ z, z ∂γ) k₀).trans ((norm_sub_le _ _).trans
      (add_le_add hz hm))
    rw [Real.norm_eq_abs] at h2
    calc |β| * |(z - ∫ z, z ∂γ) k₀| ≤ |β| * (R + R) := by gcongr
      _ = _ := by ring
  · rw [sum_mul_apply_sq, mul_pow, mul_pow, sq_abs]
    have h1 : ‖T z‖ ≤ R := (norm_offPivotProj_le k₀ z).trans hz
    have h2 : β ^ 2 * ‖T z‖ ^ 2 ≤ β ^ 2 * R ^ 2 := by gcongr
    nlinarith only [h2, sq_nonneg (β * R)]

/-- The mean of `z k₀` and the squared norm of the mean of `offPivotProj k₀ z` are as close to `μ`
and `r` as the four error terms allow. -/
private theorem sq_mean_sub_le_integral_prod_fluctuations {κ : Type*} [Fintype κ] [DecidableEq κ]
    (k₀ : κ) {γ : Measure (EuclideanSpace ℝ κ)} [IsProbabilityMeasure γ]
    (hi : ∀ f : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ, Continuous f →
      Integrable f (γ.prod γ))
    (hT : Integrable (fun z => offPivotProj k₀ z) γ) (μ ρ r : ℝ) :
    (∫ z, z k₀ ∂γ - μ) ^ 2 ≤
        ∫ p, ((p.1 k₀ - μ) ^ 2 + (‖offPivotProj k₀ p.1‖ ^ 2 - ρ) ^ 2 +
          (⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫ - r) ^ 2 +
          ∑ k, offPivotProj k₀ p.1 k ^ 4) ∂γ.prod γ ∧
      (‖∫ z, offPivotProj k₀ z ∂γ‖ ^ 2 - r) ^ 2 ≤
        ∫ p, ((p.1 k₀ - μ) ^ 2 + (‖offPivotProj k₀ p.1‖ ^ 2 - ρ) ^ 2 +
          (⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫ - r) ^ 2 +
          ∑ k, offPivotProj k₀ p.1 k ^ 4) ∂γ.prod γ := by
  have hTc : Continuous (offPivotProj k₀) := (offPivotProj k₀).continuous_of_finiteDimensional
  have h (f : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ) (hf : Continuous f) (c : ℝ) :
      (∫ p, f p ∂γ.prod γ - c) ^ 2 ≤ ∫ p, (f p - c) ^ 2 ∂γ.prod γ := by
    have h1 := pow_integral_le_integral_pow_of_even (P := γ.prod γ) even_two
      (f := fun p => f p - c) (hi _ (by fun_prop))
    rwa [integral_sub (hi f hf) (integrable_const _), integral_const, probReal_univ,
      one_smul] at h1
  have h4 (p : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ) : 0 ≤ ∑ k, offPivotProj k₀ p.1 k ^ 4 := by
    positivity
  constructor
  · have h1 := h (fun p => p.1 k₀) (by fun_prop) μ
    rw [integral_fun_fst (fun z : EuclideanSpace ℝ κ => z k₀)] at h1
    simp only [probReal_univ, one_smul] at h1
    refine h1.trans (integral_mono (hi _ (by fun_prop)) (hi _ (by fun_prop)) fun p => ?_)
    beta_reduce
    rw [add_assoc, add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  · have h1 := h (fun p => ⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫) (by fun_prop) r
    have h2 := integral_prod_inner_eq_norm_integral_sq (𝕜 := ℝ) hT
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h2
    rw [h2] at h1
    refine h1.trans (integral_mono (hi _ (by fun_prop)) (hi _ (by fun_prop)) fun p => ?_)
    have h3 : 0 ≤ (p.1 k₀ - μ) ^ 2 + (‖offPivotProj k₀ p.1‖ ^ 2 - ρ) ^ 2 := by positivity
    linarith only [h3, h4 p]

/-- The Gaussian mean of `tanh ^ j` at the random parameters `β X + h` and `β² Y`, compared with
the one at `β μ + h` and `β² r`. -/
private theorem abs_integral_gaussian_tanh_pow_sub_le {A : Type*} [MeasurableSpace A] [Finite A]
    [MeasurableSingletonClass A] {P : Measure A} [IsProbabilityMeasure P] {K : ℝ} (hK0 : 0 ≤ K)
    {j : ℕ} (hf : ContDiff ℝ 4 fun x => Real.tanh x ^ j)
    (hK : ∀ i ≤ 4, ∀ x, |iteratedDeriv i (fun x => Real.tanh x ^ j) x| ≤ K) (β h μ : ℝ) {r D : ℝ}
    (hr0 : 0 ≤ r) {X Y : A → ℝ} (hY0 : ∀ a, 0 ≤ Y a) (hX : ∫ a, (X a - μ) ^ 2 ∂P ≤ D)
    (hY : ∫ a, (Y a - r) ^ 2 ∂P ≤ D) :
    |∫ a, ∫ g, Real.tanh (β * X a + h + √(β ^ 2 * Y a) * g) ^ j ∂gaussianReal 0 1 ∂P -
        ∫ g, Real.tanh (β * μ + h + √(β ^ 2 * r) * g) ^ j ∂gaussianReal 0 1| ≤
      K * (|β| * |∫ a, X a ∂P - μ| + β ^ 2 * |∫ a, Y a ∂P - r| + β ^ 2 * D + β ^ 4 * D) := by
  have hBd := abs_integral_integral_comp_add_sqrt_sub_le hf hK (P := P)
    (U := fun a => β * X a + h) (S := fun a => β ^ 2 * Y a)
    .of_discrete .of_discrete (fun a => mul_nonneg (sq_nonneg β) (hY0 a)) (β * μ + h)
    (s₀ := β ^ 2 * r) (by positivity)
  have e1 (x : ℝ) : (β * x + h - (β * μ + h)) ^ 2 = β ^ 2 * (x - μ) ^ 2 := by ring
  have e2 (x : ℝ) : (β ^ 2 * (x - r)) ^ 2 = β ^ 4 * (x - r) ^ 2 := by ring
  have e3 : ∫ a, (β * X a + h) ∂P - (β * μ + h) = β * (∫ a, X a ∂P - μ) := by
    rw [integral_add .of_finite .of_finite, integral_const_mul]
    simp
    ring
  simp only [e1, e3, ← mul_sub, e2, integral_const_mul, abs_mul, abs_pow, sq_abs] at hBd
  exact hBd.trans (by gcongr)

/-- The comparison of constants in `exists_const_abs_integral_localizedGibbs_tanh_pow_sub_le`. -/
private theorem cavity_constants_le {K₁ K₂ C Q δ₁ δ₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (β : ℝ) :
    K₁ * (C * Q) + K₂ * (|β| * δ₁ + β ^ 2 * δ₂ + β ^ 2 * (C * Q) + β ^ 4 * (C * Q)) ≤
      (K₁ * C + K₂ * (|β| + β ^ 2 + β ^ 2 * C + β ^ 4 * C)) * (Q + δ₁ + δ₂) := by
  have h2 : 0 ≤ K₁ * C * (δ₁ + δ₂) := by positivity
  have h3 : 0 ≤ K₂ * (|β| * (Q + δ₂) + β ^ 2 * (Q + δ₁) + (β ^ 2 * C + β ^ 4 * C) * (δ₁ + δ₂)) := by
    positivity
  linarith only [h2, h3]

/-- **The mean of one spin for the localized Gibbs measure.** Let `⟨·⟩` be the average for the
localized Gibbs measure of independent rows on a compact set `B` in the ball of radius `R`. For
`j = 1, 2` the number `𝔼 ⟨tanh (β ⟪x i, z⟫ + h)⟩ ^ j` is `𝔼 tanh (β μ + h + β √r g) ^ j` with a
standard Gaussian `g`, up to a constant times the sum of the mean square distances of the overlaps
to `μ`, `ρ` and `r`, of the mean of `∑ k, (z k) ^ 4` over `k ≠ k₀`, and of the distances of `μ` and
`r` to the mean overlaps without the row `i`. The constant depends only on `β`, `h` and `R`. -/
theorem exists_const_abs_integral_localizedGibbs_tanh_pow_sub_le (β h R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ]
        [DecidableEq κ]
      (k₀ : κ) {B : Set (EuclideanSpace ℝ κ)}, IsCompact B → volume B ≠ 0 → (∀ z ∈ B, ‖z‖ ≤ R) →
      ∀ (a μ ρ : ℝ) {r : ℝ}, 0 ≤ r → ∀ (i : ι) (j : ℕ), (j = 1 ∨ j = 2) →
      |∫ e, (∫ z, Real.tanh (β * ⟪pivotRow k₀ (e i), z⟫ + h)
            ∂localizedGibbs B β a h Finset.univ (fun l => pivotRow k₀ (e l))) ^ j
          ∂signMatrixLaw[ι, κ] -
        ∫ g, Real.tanh (β * μ + h + √(β ^ 2 * r) * g) ^ j ∂gaussianReal 0 1| ≤
      K * (∫ e, ∫ p, ((p.1 k₀ - μ) ^ 2 + (‖offPivotProj k₀ p.1‖ ^ 2 - ρ) ^ 2 +
              (⟪offPivotProj k₀ p.1, offPivotProj k₀ p.2⟫ - r) ^ 2 +
              ∑ k, offPivotProj k₀ p.1 k ^ 4)
            ∂(localizedGibbs B β a h Finset.univ (fun l => pivotRow k₀ (e l))).prod
              (localizedGibbs B β a h Finset.univ (fun l => pivotRow k₀ (e l)))
          ∂signMatrixLaw[ι, κ] +
        |∫ e, ∫ z, z k₀ ∂localizedGibbs B β a h (Finset.univ.erase i) (fun l => pivotRow k₀ (e l))
          ∂signMatrixLaw[ι, κ] - μ| +
        |∫ e, ‖∫ z, offPivotProj k₀ z
            ∂localizedGibbs B β a h (Finset.univ.erase i) (fun l => pivotRow k₀ (e l))‖ ^ 2
          ∂signMatrixLaw[ι, κ] - r|) := by
  obtain ⟨K₁, hK₁, H₁⟩ := exists_const_abs_integral_pivotRow_ratio_pow_sub_le.{v} β h R
  obtain ⟨K₂, hK₂0, H₂⟩ := Real.exists_const_forall_iteratedDeriv_tanh_pow_le 4
  set C := (Real.exp |h| * Real.exp (|β| * R + (|β| * R) ^ 2 / 2)) ^ 2
  have hC : 0 < C := by positivity
  refine ⟨K₁ * C + K₂ * (|β| + β ^ 2 + β ^ 2 * C + β ^ 4 * C), by positivity, ?_⟩
  intro ι κ _ _ _ _ k₀ B hB hB0 hBR a μ ρ r hr0 i j hj
  set T := offPivotProj k₀
  have hTc : Continuous T := T.continuous_of_finiteDimensional
  set F : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ := fun p =>
    (p.1 k₀ - μ) ^ 2 + (‖T p.1‖ ^ 2 - ρ) ^ 2 + (⟪T p.1, T p.2⟫ - r) ^ 2 + ∑ k, T p.1 k ^ 4
  have hFc : Continuous F := by fun_prop
  have hF0 (p) : 0 ≤ F p := by positivity
  have herase := integral_prod_localizedGibbs_erase_le (β := β) (a := a) (h := h)
    (integral_exp_inner_pivotRow_le (κ := κ) k₀) hB hB0 hBR hFc hF0 i
  set Q := ∫ e, ∫ p, F p ∂(localizedGibbs B β a h Finset.univ (fun l => pivotRow k₀ (e l))).prod
    (localizedGibbs B β a h Finset.univ (fun l => pivotRow k₀ (e l))) ∂signMatrixLaw[ι, κ]
  have hQ0 : 0 ≤ Q := integral_nonneg fun e => integral_nonneg hF0
  set γ : (ι → κ → ℤˣ) → Measure (EuclideanSpace ℝ κ) := fun e =>
    localizedGibbs B β a h (Finset.univ.erase i) (fun l => pivotRow k₀ (e l))
  have hprob (e : ι → κ → ℤˣ) : IsProbabilityMeasure (γ e) :=
    isProbabilityMeasure_localizedGibbs hB hB0
  have hmem (e : ι → κ → ℤˣ) : ∀ᵐ z ∂γ e, ‖z‖ ≤ R :=
    (ae_mem_localizedGibbs hB).mono fun z hz => hBR z hz
  have i2 (e : ι → κ → ℤˣ) {f : EuclideanSpace ℝ κ × EuclideanSpace ℝ κ → ℝ}
      (hf : Continuous f) : Integrable f ((γ e).prod (γ e)) :=
    integrable_localizedGibbs_prod hB hB0 _ _ hf
  set Ψ : (ι → κ → ℤˣ) → ℝ := fun e => ∫ g, Real.tanh (β * ∫ z, z k₀ ∂γ e + h +
    √(β ^ 2 * ‖∫ z, T z ∂γ e‖ ^ 2) * g) ^ j ∂gaussianReal 0 1
  have hA : |∫ e, (∫ z, Real.tanh (β * ⟪pivotRow k₀ (e i), z⟫ + h)
        ∂localizedGibbs B β a h Finset.univ (fun l => pivotRow k₀ (e l))) ^ j
      ∂signMatrixLaw[ι, κ] - ∫ e, Ψ e ∂signMatrixLaw[ι, κ]| ≤ K₁ * (C * Q) := by
    refine (abs_integral_localizedGibbs_tanh_pow_sub_le_of_forall
      (ν := Measure.pi fun _ : κ => uniformOn (Set.univ : Set ℤˣ)) (r := pivotRow k₀) hB i j
      (Ψ := Ψ) (G := fun e => K₁ * ∫ p, F p ∂(γ e).prod (γ e)) fun e => ?_).trans ?_
    · have h1 := H₁ k₀ (hmem e) μ ρ r j hj
      rwa [← integral_prod_fluctuations_eq k₀ (hmem e)] at h1
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left herase hK₁.le
  have hT (e : ι → κ → ℤˣ) : Integrable (fun z => T z) (γ e) :=
    (memLp_localizedGibbs hB hB0 hTc 1).integrable le_rfl
  have hXY (e : ι → κ → ℤˣ) :=
    sq_mean_sub_le_integral_prod_fluctuations k₀ (fun _ hf => i2 e hf) (hT e) μ ρ r
  have hBd := abs_integral_gaussian_tanh_pow_sub_le (P := signMatrixLaw[ι, κ]) hK₂0.le (H₂ j hj).1
    (H₂ j hj).2 β h μ hr0 (X := fun e => ∫ z, z k₀ ∂γ e) (fun e => sq_nonneg ‖∫ z, T z ∂γ e‖)
    ((integral_mono .of_finite .of_finite fun e => (hXY e).1).trans herase)
    ((integral_mono .of_finite .of_finite fun e => (hXY e).2).trans herase)
  set δ₁ := |∫ e, ∫ z, z k₀ ∂γ e ∂signMatrixLaw[ι, κ] - μ|
  set δ₂ := |∫ e, ‖∫ z, T z ∂γ e‖ ^ 2 ∂signMatrixLaw[ι, κ] - r|
  exact (abs_sub_le _ (∫ e, Ψ e ∂signMatrixLaw[ι, κ]) _).trans ((add_le_add hA hBd).trans
    (cavity_constants_le hK₁.le hK₂0.le hC.le hQ0 (abs_nonneg _) (abs_nonneg _) β))

end SpinGlasses
