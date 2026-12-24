/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Smoothing.LogSmoothing
import LeanMachineLearning.ForMathlib.Probability.WeightedFieldCoefficients

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TiltedProd
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.GaussianFieldDecoupling

/-!
# One random Gaussian row on a Euclidean space

This file states the decoupling of one Gaussian constraint
(`LeanMachineLearning.ForMathlib.Probability.Gibbs.GaussianFieldDecoupling`) for the field
`s ∑ i, g i x i` on `EuclideanSpace ℝ ι`, where `g` has independent standard Gaussian entries. If
`s² ‖x‖²` and `s² ⟪x, y⟫` are close to the numbers `ρ` and `q` under a quadratically confined
measure `G`, then the field behaves in `n` replicas like `√q z + √(ρ - q) ξ` with one Gaussian `z`
for all replicas and one Gaussian `ξ` for each replica, also after a change of density
`exp (u (field))`.

## Main results

* `MeasureTheory.exists_abs_integral_pi_tilted_row_sub_le`: replica averages of functions of the
  field.
* `MeasureTheory.integral_integral_pi_tilted_row_le` and
  `MeasureTheory.abs_integral_pi_tilted_row_sub_self_le`: averages of an observable which does not
  contain the field.
* `MeasureTheory.abs_integral_log_integral_exp_row_sub_le`: the logarithm of the partition
  function.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Matrix RealInnerProductSpace

namespace MeasureTheory

/-- The factor of an exponential that depends on the center. -/
theorem _root_.Real.exp_sq_mul_add_div_two (a x ρ : ℝ) :
    Real.exp (a ^ 2 * (x + ρ) / 2) = Real.exp (a ^ 2 / 2 * ρ) * Real.exp (a ^ 2 / 2 * x) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The replica average of a product of functions of the second coordinate, for an energy that is a
sum of functions of the two coordinates. -/
theorem integral_pi_tilted_prod_add_prod_snd {A B R : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [Fintype R] {μ : Measure A} [SFinite μ] {ν : Measure B} [SFinite ν]
    {E₁ : A → ℝ} {E₂ : B → ℝ} [IsProbabilityMeasure (μ.tilted E₁)] (ψ : R → B → ℝ) :
    ∫ σ : R → A × B, ∏ r, ψ r (σ r).2
        ∂(Measure.pi fun _ : R => (μ.prod ν).tilted fun p => E₁ p.1 + E₂ p.2) =
      ∏ r, (∫ b, ψ r b * Real.exp (E₂ b) ∂ν) / ∫ b, Real.exp (E₂ b) ∂ν := by
  rw [← Measure.tilted_prod_tilted, integral_fintype_prod_eq_prod
    (fun r (p : A × B) => ψ r p.2)]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [integral_prod_fun_snd_of_isProbabilityMeasure (μ.tilted E₁) (ν.tilted E₂) (ψ r),
    integral_tilted_eq_div]

section Row

variable {ι : Type*} [Fintype ι]

/-- The mean distances of the overlaps from two numbers are finite under a confined measure. -/
theorem integrable_abs_overlap_sub_of_confining {κ B₀ : ℝ} (hκ : 0 < κ)
    {E₀ : EuclideanSpace ℝ ι → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) (s q ρ : ℝ) :
    Integrable (fun x => |s ^ 2 * ‖x‖ ^ 2 - ρ|) (volume.tilted E₀) ∧
      Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => |s ^ 2 * ⟪p.1, p.2⟫ - q|)
        ((volume.tilted E₀).prod (volume.tilted E₀)) := by
  have hconf (x : EuclideanSpace ℝ ι) : E₀ x ≤ 0 + B₀ * ‖x‖ - κ * ‖x‖ ^ 2 := by
    simpa only [zero_add] using hE₀_conf x
  have := isProbabilityMeasure_tilted_of_confining volume hκ hE₀m hconf
  have h2 : MemLp (fun x : EuclideanSpace ℝ ι => ‖x‖) 2 (volume.tilted E₀) :=
    memLp_of_poly_bound_of_confining hκ hE₀m.aestronglyMeasurable hconf (by fun_prop) (C := 1)
      (m := 1) (fun x => by rw [norm_norm, one_mul, pow_one]; linarith only) 2
  refine ⟨((h2.integrable_sq.const_mul _).sub (integrable_const ρ)).abs, ?_⟩
  have h1 := h2.integrable (by norm_num)
  refine (((h1.mul_prod h1).mono' (g := fun p => ‖p.1‖ * ‖p.2‖) (by fun_prop) (ae_of_all _
    fun p => ?_)).const_mul (s ^ 2) |>.sub (integrable_const q)).abs
  exact (Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm _ _)

/-- The Gaussian coordinates and the replica coordinates which do not enter the integrand can be
removed. -/
theorem integral_integral_pi_tilted_row_comp_fst_eq {R : Type*} [Fintype R]
    {E₀ : EuclideanSpace ℝ ι → ℝ} (hE₀m : Measurable E₀)
    (hE₀i : Integrable fun x => Real.exp (E₀ x)) (s : ℝ) {u : ℝ → ℝ} (hu : Measurable u)
    (hu0 : ∀ x, u x ≤ 0) {F : (ι → ℝ) → (R → EuclideanSpace ℝ ι) → ℝ}
    (hFm : Measurable fun p : (ι → ℝ) × (R → EuclideanSpace ℝ ι) => F p.1 p.2) :
    ∫ w : ι ⊕ Unit → ℝ, ∫ σ : R → EuclideanSpace ℝ ι × ℝ,
        F (fun i => w (Sum.inl i)) (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (volume.prod (gaussianReal 0 1)).tilted fun p =>
          E₀ p.1 + u (s * ∑ i, w (Sum.inl i) * p.1 i))
        ∂(Measure.pi fun _ : ι ⊕ Unit => gaussianReal 0 1) =
      ∫ g, ∫ σ, F g σ
        ∂(Measure.pi fun _ : R => volume.tilted fun x => E₀ x + u (s * ∑ i, g i * x i))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  let S (g : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ := s * ∑ i, g i * x i
  have hS : Measurable fun p : (ι → ℝ) × EuclideanSpace ℝ ι => S p.1 p.2 := by fun_prop
  let Φ (g : ι → ℝ) := ∫ σ, F g σ
    ∂(Measure.pi fun _ : R => volume.tilted fun x => E₀ x + u (S g x))
  have hΦ : Measurable Φ := measurable_integral_pi_tilted
    ((hE₀m.comp measurable_snd).add (hu.comp hS)) hFm
  have hi (g : ι → ℝ) : Integrable fun x => Real.exp (E₀ x + u (S g x)) := by
    refine hE₀i.mono' (hE₀m.add (hu.comp hS.of_uncurry_left)).exp.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (add_le_of_nonpos_right (hu0 _))
  have h (w : ι ⊕ Unit → ℝ) := integral_pi_tilted_prod_comp_fst (ν := gaussianReal 0 1) (R := R)
    (hi fun i => w (Sum.inl i)) (f := F fun i => w (Sum.inl i)) hFm.of_uncurry_left
  refine (integral_congr_ae (ae_of_all _ h)).trans ?_
  exact (measurePreserving_pi_comp_injective (gaussianReal 0 1)
    (Sum.inl_injective : Function.Injective (Sum.inl : ι → ι ⊕ Unit))
    ).integral_comp_of_aestronglyMeasurable (g := Φ) hΦ.aestronglyMeasurable

/-- **Removing a random row.** Let `F ≥ 0` be a function of the replicas. Averaged over the Gaussian
row `g`, the replica average of `F` after the change of density `exp (u (s ∑ i, g i x i))` is at
most a constant times the average without it, times an exponential moment of `s² ‖x‖²`. -/
theorem integral_integral_pi_tilted_row_le {R : Type*} [Fintype R]
    {E₀ : EuclideanSpace ℝ ι → ℝ} (hE₀i : Integrable fun x => Real.exp (E₀ x)) (s : ℝ)
    {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ x, u x ≤ 0) {D : ℝ} (hD : ∀ x, -D * (1 + |x|) ≤ u x)
    (hG : Integrable (fun x => Real.exp ((Fintype.card R * D) ^ 2 * (s ^ 2 * ‖x‖ ^ 2) / 2))
      (volume.tilted E₀)) {F : (R → EuclideanSpace ℝ ι) → ℝ} (hF0 : ∀ σ, 0 ≤ F σ)
    (hFm : Measurable F) (hF : Integrable F (Measure.pi fun _ : R => volume.tilted E₀)) :
    ∫ g, ∫ σ, F σ ∂(Measure.pi fun _ : R => volume.tilted fun x => E₀ x + u (s * ∑ i, g i * x i))
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) ≤
      2 * Real.exp (Fintype.card R * D) * (∫ σ, F σ ∂(Measure.pi fun _ : R => volume.tilted E₀)) *
        ∫ x, Real.exp ((Fintype.card R * D) ^ 2 * (s ^ 2 * ‖x‖ ^ 2) / 2)
          ∂(volume.tilted E₀) := by
  have : IsProbabilityMeasure (volume.tilted E₀) := isProbabilityMeasure_tilted hE₀i
  have hdot (x : EuclideanSpace ℝ ι) : (fun i => s * x i) ⬝ᵥ (fun i => s * x i) =
      s ^ 2 * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS (x : EuclideanSpace ℝ ι) (w : ι → ℝ) (ξ : ℝ) :
      (fun i => s * x i) ⬝ᵥ w + 0 * ξ = s * ∑ i, w i * x i := by
    rw [zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h := integral_integral_pi_tilted_comp_field_le (ι := R) (G := volume.tilted E₀)
    (A := fun x i => s * x i) (fun i => by fun_prop) 0 hu hu0 hD
    (by simpa only [hdot, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      using hG) hF0 hF
  simp only [hdot, hS, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun g => ?_)) h
  have hm : Measurable fun x : EuclideanSpace ℝ ι => u (s * ∑ i, g i * x i) :=
    hu.comp (by fun_prop)
  have hi : Integrable (fun x => Real.exp (u (s * ∑ i, g i * x i))) (volume.tilted E₀) :=
    (integrable_const (1 : ℝ)).mono' hm.exp.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.2 (hu0 _))
  have h1 := integral_pi_tilted_prod_comp_fst (ν := gaussianReal 0 1) (R := R) hi hFm
  have h2 := tilted_tilted hE₀i fun x => u (s * ∑ i, g i * x i)
  simp only [h2, Pi.add_def] at h1
  exact h1.symm

/-- **Adding a Gaussian row, for a general observable.** After the change of density
`exp (u (s ∑ i, g i x i))`, averaged over the row `g`, the replica average of an observable `F`
changes by at most a constant times the averages of `|F|` against the distances of the overlaps
`s² ⟪x, y⟫` from `ρ` and `q`, times an exponential moment of `s² ‖x‖²`. -/
theorem abs_integral_pi_tilted_row_sub_self_le {R : Type*} [Fintype R] [DecidableEq R]
    {κ B₀ c₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀) {E₀ : EuclideanSpace ℝ ι → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) (hE₀_low : ∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x)
    {s q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q ≤ ρ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu₂ : Differentiable ℝ (deriv u)) (hu0 : ∀ x, u x ≤ 0) {D D₁ D₂ : ℝ}
    (hD : ∀ x, -D * (1 + |x|) ≤ u x) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂) {F : (R → EuclideanSpace ℝ ι) → ℝ} (hFm : Measurable F)
    {C : ℝ} {m : ℕ} (hFb : ∀ σ, |F σ| ≤ C * ∏ r, (1 + ‖σ r‖) ^ m)
    (hJ : Integrable (fun x => Real.exp (((Fintype.card R + 2 : ℕ) * D) ^ 2 *
      (s ^ 2 * ‖x‖ ^ 2 + ρ) / 2)) (volume.tilted E₀))
    (hi : ∀ a b : Option (Option R), Integrable (fun σ : Option (Option R) → EuclideanSpace ℝ ι =>
      |F fun r => σ (some (some r))| * |s ^ 2 * ⟪σ a, σ b⟫ - if a = b then ρ else q|)
      (Measure.pi fun _ : Option (Option R) => volume.tilted E₀)) :
    |(∫ g, ∫ σ, F σ
          ∂(Measure.pi fun _ : R => volume.tilted fun x => E₀ x + u (s * ∑ i, g i * x i))
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) -
        ∫ σ, F σ ∂(Measure.pi fun _ : R => volume.tilted E₀)| ≤
      ((Fintype.card R : ℝ) + 1) ^ 2 * (2 + |D₁| + |D₂|) ^ (Fintype.card R + 2) *
        ∑ a : Option (Option R), ∑ b : Option (Option R),
          2 * Real.exp ((Fintype.card R + 2 : ℕ) * D) *
            (∫ σ : Option (Option R) → EuclideanSpace ℝ ι, |F fun r => σ (some (some r))| *
              |s ^ 2 * ⟪σ a, σ b⟫ - if a = b then ρ else q|
                ∂(Measure.pi fun _ : Option (Option R) => volume.tilted E₀)) *
            ∫ x, Real.exp (((Fintype.card R + 2 : ℕ) * D) ^ 2 * (s ^ 2 * ‖x‖ ^ 2 + ρ) / 2)
              ∂(volume.tilted E₀) := by
  obtain ⟨X, Y, hX, hY, horth, hYY, hXX, hXm, hXb, -, -⟩ :=
    exists_weighted_field_coefficients (fun _ : ι => s) (abs_nonneg s) (fun _ => le_rfl)
      (Real.sqrt q)
  have hYq : Y ⬝ᵥ Y = q := by rw [hYY, Real.mul_self_sqrt hq]
  have hρ : q + Real.sqrt (ρ - q) ^ 2 = ρ := by
    rw [Real.sq_sqrt (sub_nonneg.2 hqρ), add_sub_cancel]
  have hdot (x y : EuclideanSpace ℝ ι) : X x ⬝ᵥ X y = s ^ 2 * ⟪x, y⟫ := by
    rw [hXX, ← Finset.mul_sum, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hsq (x : EuclideanSpace ℝ ι) : X x ⬝ᵥ X x = s ^ 2 * ‖x‖ ^ 2 := by
    rw [hdot, real_inner_self_eq_norm_sq]
  have hif (a b : Option (Option R)) : (q + if a = b then Real.sqrt (ρ - q) ^ 2 else 0) =
      if a = b then ρ else q := by split <;> simp only [hρ, add_zero]
  have hXw (x : EuclideanSpace ℝ ι) (w : ι ⊕ Unit → ℝ) :
      X x ⬝ᵥ w = s * ∑ i, w (Sum.inl i) * x i := by
    rw [hX, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h := abs_integral_pi_tilted_field_sub_self_le volume hκ hB₀ hE₀m hE₀_conf hE₀_low hXm
    (L_X := |s|) (n_X := 1) (fun k x => by rw [pow_one]; exact hXb k x) horth (Real.sqrt (ρ - q))
    hu hu₂ hu0 hD hD₁ hD₂ hFm hFb (by simpa only [hYq, hρ, hsq] using hJ)
    (by simpa only [hYq, hif, hdot] using hi)
  simp only [hYq, hρ, hdot, real_inner_self_eq_norm_sq, hif] at h
  simp only [hXw] at h
  have hrow := integral_integral_pi_tilted_row_comp_fst_eq (R := R) hE₀m
    (integrable_exp_of_confining hκ hE₀m.aestronglyMeasurable (A := 0) (B := B₀)
      fun x => by simpa only [zero_add] using hE₀_conf x) s hu.continuous.measurable hu0
      (F := fun _ => F) (hFm.comp measurable_snd)
  rwa [hrow] at h

/-- At the scalar end of the comparison, the replicas are independent given the common Gaussian. -/
theorem integral_integral_pi_tilted_prod_scalar_eq {A R : Type*} [MeasurableSpace A] [Fintype R]
    {μ : Measure A} [SFinite μ] {E₀ : A → ℝ} [IsProbabilityMeasure (μ.tilted E₀)] (a c : ℝ)
    {u : ℝ → ℝ} (hu : Measurable u) {ψ : R → ℝ → ℝ}
    (hψ : ∀ r, Measurable (ψ r)) :
    ∫ w : ι ⊕ Unit → ℝ, ∫ σ : R → A × ℝ, ∏ r, ψ r (a * w (Sum.inr ()) + c * (σ r).2)
        ∂(Measure.pi fun _ : R => (μ.prod (gaussianReal 0 1)).tilted fun p =>
          E₀ p.1 + u (a * w (Sum.inr ()) + c * p.2))
        ∂(Measure.pi fun _ : ι ⊕ Unit => gaussianReal 0 1) =
      ∫ z, ∏ r, (∫ ξ, ψ r (a * z + c * ξ) * Real.exp (u (a * z + c * ξ)) ∂(gaussianReal 0 1)) /
        ∫ ξ, Real.exp (u (a * z + c * ξ)) ∂(gaussianReal 0 1) ∂(gaussianReal 0 1) := by
  let F (z : ℝ) := ∏ r, (∫ ξ, ψ r (a * z + c * ξ) * Real.exp (u (a * z + c * ξ))
    ∂(gaussianReal 0 1)) / ∫ ξ, Real.exp (u (a * z + c * ξ)) ∂(gaussianReal 0 1)
  have hF : Measurable F := Finset.measurable_prod _ fun r _ =>
    measurable_integral_mul_exp_comp_add_div hu (hψ r) (measurable_const_mul _) _
  have h (w : ι ⊕ Unit → ℝ) : ∫ σ : R → A × ℝ, ∏ r, ψ r (a * w (Sum.inr ()) + c * (σ r).2)
        ∂(Measure.pi fun _ : R => (μ.prod (gaussianReal 0 1)).tilted fun p =>
          E₀ p.1 + u (a * w (Sum.inr ()) + c * p.2)) = F (w (Sum.inr ())) :=
    integral_pi_tilted_prod_add_prod_snd (μ := μ) (E₁ := E₀)
      (E₂ := fun ξ => u (a * w (Sum.inr ()) + c * ξ)) fun r ξ => ψ r (a * w (Sum.inr ()) + c * ξ)
  refine (integral_congr_ae (ae_of_all _ h)).trans ?_
  exact (measurePreserving_eval (fun _ : ι ⊕ Unit => gaussianReal 0 1) (Sum.inr ())
      ).integral_comp_of_aestronglyMeasurable hF.aestronglyMeasurable

/-- **Decoupling of a Gaussian row: replica averages.** Let `G = volume.tilted E₀` be confined on
`EuclideanSpace ℝ ι`, and let `u ≤ 0` be a function with two bounded derivatives. After the change
of density `exp (u (s ∑ i, g i x i))`, averages over the row `g` of replica averages of
`∏ r, ψ r (s ∑ i, g i (x r) i)` are those of the one-dimensional problem with the field
`√q z + √(ρ - q) ξ`, up to a constant times the mean distances of the overlaps `s² ‖x‖²` and
`s² ⟪x, y⟫` from `ρ` and `q` and an exponential moment of `s² ‖x‖²`. The constants depend only on
the bounds for `u` and `ψ`. -/
theorem exists_abs_integral_pi_tilted_row_sub_le (R : Type*) [Fintype R]
    (D D₁ D₂ M₀ M₁ M₂ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] {κ B₀ c₀ : ℝ}, 0 < κ → 0 ≤ B₀ →
      ∀ {E₀ : EuclideanSpace ℝ ι → ℝ}, Measurable E₀ →
      (∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) → (∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x) →
      ∀ {s q ρ : ℝ}, 0 ≤ q → q ≤ ρ → ∀ {u : ℝ → ℝ}, Differentiable ℝ u →
      Differentiable ℝ (deriv u) → (∀ x, u x ≤ 0) → (∀ x, -D * (1 + |x|) ≤ u x) →
      (∀ x, |deriv u x| ≤ D₁) → (∀ x, |deriv (deriv u) x| ≤ D₂) →
      ∀ {ψ : R → ℝ → ℝ}, (∀ r, Differentiable ℝ (ψ r)) → (∀ r, Differentiable ℝ (deriv (ψ r))) →
      (∀ r x, |ψ r x| ≤ M₀) → (∀ r x, |deriv (ψ r) x| ≤ M₁) →
      (∀ r x, |deriv (deriv (ψ r)) x| ≤ M₂) →
      Integrable (fun x => Real.exp (((Fintype.card R + 2 : ℕ) * D) ^ 2 *
        (s ^ 2 * ‖x‖ ^ 2 + ρ) / 2)) (volume.tilted E₀) →
      |(∫ g, ∫ σ : R → EuclideanSpace ℝ ι, ∏ r, ψ r (s * ∑ i, g i * σ r i)
            ∂(Measure.pi fun _ : R => volume.tilted fun x => E₀ x + u (s * ∑ i, g i * x i))
            ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) -
          ∫ z, ∏ r, (∫ ξ, ψ r (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ) *
              Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)) /
            ∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ)) ∂(gaussianReal 0 1)
            ∂(gaussianReal 0 1)| ≤
        C * (((∫ x, |s ^ 2 * ‖x‖ ^ 2 - ρ| ∂(volume.tilted E₀)) +
            ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, |s ^ 2 * ⟪p.1, p.2⟫ - q|
              ∂((volume.tilted E₀).prod (volume.tilted E₀))) *
          ∫ x, Real.exp (((Fintype.card R + 2 : ℕ) * D) ^ 2 * (s ^ 2 * ‖x‖ ^ 2 + ρ) / 2)
            ∂(volume.tilted E₀)) := by
  refine ⟨((Fintype.card R : ℝ) + 1) ^ 2 *
    (1 + |M₀| + |M₁| + |M₂| + |D₁| + |D₂|) ^ (Fintype.card R + 2) *
      ((Fintype.card R + 2 : ℕ) ^ 2 * (2 * Real.exp ((Fintype.card R + 2 : ℕ) * D))),
    by positivity, ?_⟩
  intro ι _ κ B₀ c₀ hκ hB₀ E₀ hE₀m hconf hlow s q ρ hq hqρ u hu hu₂ hu0 hD hD₁ hD₂ ψ hψ hψ₂ hM₀ hM₁
    hM₂ hJ
  obtain ⟨X, Y, hX, hY, horth, hYY, hXX, hXm, hXb, -, -⟩ :=
    exists_weighted_field_coefficients (fun _ : ι => s) (abs_nonneg s) (fun _ => le_rfl)
      (Real.sqrt q)
  have hYc : Y ⬝ᵥ Y + Real.sqrt (ρ - q) ^ 2 = ρ := by
    rw [hYY, Real.mul_self_sqrt hq, Real.sq_sqrt (sub_nonneg.2 hqρ), add_sub_cancel]
  have hYq : Y ⬝ᵥ Y = q := by rw [hYY, Real.mul_self_sqrt hq]
  have hdot (x y : EuclideanSpace ℝ ι) : X x ⬝ᵥ X y = s ^ 2 * ⟪x, y⟫ := by
    rw [hXX, ← Finset.mul_sum, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hsq (x : EuclideanSpace ℝ ι) : X x ⬝ᵥ X x = s ^ 2 * ‖x‖ ^ 2 := by
    rw [hdot, real_inner_self_eq_norm_sq]
  obtain ⟨h₁, h₂⟩ := integrable_abs_overlap_sub_of_confining hκ hE₀m hconf s q ρ
  have h := abs_integral_pi_tilted_field_sub_le volume hκ hB₀ hE₀m hconf hlow hXm
    (L_X := |s|) (n_X := 1) (fun k x => by rw [pow_one]; exact hXb k x) horth (Real.sqrt (ρ - q))
    hu hu₂ hu0 hD hD₁ hD₂ hψ hψ₂ hM₀ hM₁ hM₂ (by simpa only [hYc, hsq] using hJ)
    (by simpa only [hYc, hsq] using h₁) (by simpa only [hYq, hdot] using h₂)
  have hρ : q + Real.sqrt (ρ - q) ^ 2 = ρ := by
    rw [Real.sq_sqrt (sub_nonneg.2 hqρ), add_sub_cancel]
  simp only [hYq, hρ, hsq, hdot] at h
  have hXw (x : EuclideanSpace ℝ ι) (w : ι ⊕ Unit → ℝ) :
      X x ⬝ᵥ w = s * ∑ i, w (Sum.inl i) * x i := by
    rw [hX, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hconf' (x : EuclideanSpace ℝ ι) : E₀ x ≤ 0 + B₀ * ‖x‖ - κ * ‖x‖ ^ 2 := by
    simpa only [zero_add] using hconf x
  have := isProbabilityMeasure_tilted_of_confining volume hκ hE₀m hconf'
  simp only [hXw, hY] at h
  rw [integral_integral_pi_tilted_row_comp_fst_eq (R := R)
      (F := fun g σ => ∏ r, ψ r (s * ∑ i, g i * σ r i)) hE₀m
      (integrable_exp_of_confining hκ hE₀m.aestronglyMeasurable hconf') s
      hu.continuous.measurable hu0 (Finset.measurable_prod _ fun r _ =>
        (hψ r).continuous.measurable.comp (by fun_prop)),
    integral_integral_pi_tilted_prod_scalar_eq _ _ hu.continuous.measurable
      fun r => (hψ r).continuous.measurable] at h
  refine h.trans_eq ?_
  ring

/-- **Decoupling of a Gaussian row: the partition function.** In the setting of
`exists_abs_integral_pi_tilted_row_sub_le`, the expected logarithm of `G(exp (u (s ∑ i, g i x i)))`
is that of `𝔼_ξ exp (u (√q z + √(ρ - q) ξ))`, up to the same kind of error. -/
theorem abs_integral_log_integral_exp_row_sub_le {κ B₀ c₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀)
    {E₀ : EuclideanSpace ℝ ι → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) (hE₀_low : ∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x)
    {s q ρ : ℝ} (hq : 0 ≤ q) (hqρ : q ≤ ρ) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu₂ : Differentiable ℝ (deriv u)) (hu0 : ∀ x, u x ≤ 0) {D D₁ D₂ : ℝ}
    (hD : ∀ x, -D * (1 + |x|) ≤ u x) (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (hD₂ : ∀ x, |deriv (deriv u) x| ≤ D₂)
    (hJ : Integrable (fun x => Real.exp ((2 * D) ^ 2 * (s ^ 2 * ‖x‖ ^ 2 + ρ) / 2))
      (volume.tilted E₀)) :
    |(∫ g, Real.log (∫ x, Real.exp (u (s * ∑ i, g i * x i)) ∂(volume.tilted E₀))
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) -
        ∫ z, Real.log (∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ))
          ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1)| ≤
      (D₂ + D₁ ^ 2) * (2 * Real.exp (2 * D) *
        ((∫ x, |s ^ 2 * ‖x‖ ^ 2 - ρ| ∂(volume.tilted E₀)) +
          ∫ p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, |s ^ 2 * ⟪p.1, p.2⟫ - q|
            ∂((volume.tilted E₀).prod (volume.tilted E₀))) *
        ∫ x, Real.exp ((2 * D) ^ 2 * (s ^ 2 * ‖x‖ ^ 2 + ρ) / 2) ∂(volume.tilted E₀)) := by
  obtain ⟨X, Y, hX, hY, horth, hYY, hXX, hXm, hXb, -, -⟩ :=
    exists_weighted_field_coefficients (fun _ : ι => s) (abs_nonneg s) (fun _ => le_rfl)
      (Real.sqrt q)
  have hYq : Y ⬝ᵥ Y = q := by rw [hYY, Real.mul_self_sqrt hq]
  have hρ : q + Real.sqrt (ρ - q) ^ 2 = ρ := by
    rw [Real.sq_sqrt (sub_nonneg.2 hqρ), add_sub_cancel]
  have hdot (x y : EuclideanSpace ℝ ι) : X x ⬝ᵥ X y = s ^ 2 * ⟪x, y⟫ := by
    rw [hXX, ← Finset.mul_sum, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  have hsq (x : EuclideanSpace ℝ ι) : X x ⬝ᵥ X x = s ^ 2 * ‖x‖ ^ 2 := by
    rw [hdot, real_inner_self_eq_norm_sq]
  have hXw (x : EuclideanSpace ℝ ι) (w : ι ⊕ Unit → ℝ) :
      X x ⬝ᵥ w = s * ∑ i, w (Sum.inl i) * x i := by
    rw [hX, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hum := hu.continuous.measurable
  have h := abs_integral_log_integral_exp_field_sub_le volume hκ hB₀ hE₀m hE₀_conf hE₀_low hXm
    (L_X := |s|) (n_X := 1) (fun k x => by rw [pow_one]; exact hXb k x) horth (Real.sqrt (ρ - q))
    hu hu₂ hu0 hD hD₁ hD₂ (by simpa only [hYq, hρ, hsq] using hJ)
    (by simpa only [hYq, hdot] using (integrable_abs_overlap_sub_of_confining hκ hE₀m hE₀_conf
      s q ρ).2)
  simp only [hYq, hρ, hsq, hdot, hXw, hY] at h
  let F₁ (g : ι → ℝ) := Real.log (∫ x, Real.exp (u (s * ∑ i, g i * x i)) ∂(volume.tilted E₀))
  let F₀ (z : ℝ) := Real.log (∫ ξ, Real.exp (u (Real.sqrt q * z + Real.sqrt (ρ - q) * ξ))
    ∂(gaussianReal 0 1))
  have hE : Measurable fun p : (ι → ℝ) × EuclideanSpace ℝ ι => u (s * ∑ i, p.1 i * p.2 i) := by
    fun_prop
  have hF₁ : Measurable F₁ :=
    Real.measurable_log.comp hE.exp.stronglyMeasurable.integral_prod_right'.measurable
  have hF₀ : Measurable F₀ := by
    refine Real.measurable_log.comp ?_
    simpa only [one_mul] using measurable_integral_mul_exp_comp_add_gaussianReal hum
      (f := fun _ => (1 : ℝ)) measurable_const (measurable_const_mul (Real.sqrt q))
      (Real.sqrt (ρ - q))
  have h₁ := (measurePreserving_pi_comp_injective (gaussianReal 0 1)
    (Sum.inl_injective : Function.Injective (Sum.inl : ι → ι ⊕ Unit))
    ).integral_comp_of_aestronglyMeasurable hF₁.aestronglyMeasurable
  have h₀ := (measurePreserving_eval (fun _ : ι ⊕ Unit => gaussianReal 0 1) (Sum.inr ())
    ).integral_comp_of_aestronglyMeasurable hF₀.aestronglyMeasurable
  exact h₁ ▸ h₀ ▸ h

end Row

end MeasureTheory
