/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.HalfspacePartitionConcentration
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HardConstraint
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# Concentration of the number of solutions on the cube, explicit in the threshold

For `M` Gaussian half-space constraints on `{-1, 1} ^ N`, the logarithm `X` of the share of
solutions, truncated at `exp (-N / 112)`, satisfies
`P (|X - E X| ≥ s) ≤ 2 exp (-min (s ^ 2 / (M (1 + τ ^ 2) ^ 2)) (s / (1 + τ ^ 2)) / L)` with a
universal constant `L`. This is Proposition 9.2.6, inequality (9.21), of Talagrand, *Mean Field
Models for Spin Glasses*, Volume II. The book truncates at `exp (-N / 32)`; the level here is the
one of `IsGaussianProcess.integral_max_integral_prod_rpow_neg_le`, the book's Theorem 9.2.3.

## Main results

* `SpinGlasses.exists_forall_measureReal_le_abs_log_max_cube_sub_le`
-/

public section

open MeasureTheory ProbabilityTheory Set WithLp
open scoped RealInnerProductSpace

namespace SpinGlasses

/-- Two uniform configurations of the cube are separated: for every `t`, the configurations with an
inner product above `N / 2` with `t` have a uniform mass of at most `exp (-N / 8)`. -/
private theorem measureReal_uniformOn_lt_inner_le (N : ℕ) (t : Fin N → ℤˣ) :
    (uniformOn (univ : Set (Fin N → ℤˣ))).real {s | 1 / 2 * (N : ℝ) <
        ⟪toLp 2 fun i => ((s i : ℤ) : ℝ), toLp 2 fun i => ((t i : ℤ) : ℝ)⟫} ≤
      Real.exp (-(1 / 8 * N)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  refine (measureReal_mono fun s hs => ?_).trans
    ((measureReal_uniformOn_le_overlap_le hN (by norm_num : (0 : ℝ) ≤ 1 / 2) t).trans_eq
      (by ring_nf))
  simp only [mem_ofPred_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hs ⊢
  rw [le_inv_mul_iff₀ hN0, mul_comm]
  exact hs.le

/-- **Bernstein's inequality for the truncated logarithm of the share of solutions** (Talagrand,
Volume II, (9.21)). The weights `w j` are between `0` and `1` and equal to `1` on `[τ, ∞)`, for
example the indicator of a half-line. The number `L` is universal. -/
theorem exists_forall_measureReal_le_abs_log_max_cube_sub_le : ∃ L : ℝ, 0 < L ∧
    ∀ (N M : ℕ) (τ s : ℝ) (w : Fin M → ℝ → ℝ) (X : (Fin M → Fin N → ℝ) → ℝ),
      (∀ j, Measurable (w j)) → (∀ j x, 0 ≤ w j x) → (∀ j x, w j x ≤ 1) →
      (∀ j x, τ ≤ x → w j x = 1) →
      (∀ g, X g = Real.log (max (Real.exp (-(1 / 112 * N)))
        (∫ σ, ∏ j, w j ((√N)⁻¹ * ∑ i, g j i * ((σ i : ℤ) : ℝ))
          ∂uniformOn (univ : Set (Fin N → ℤˣ))))) → 0 ≤ s →
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).real
          {g | s ≤ |X g - ∫ h, X h ∂Measure.pi fun _ : Fin M =>
            Measure.pi fun _ : Fin N => gaussianReal 0 1|} ≤
        2 * Real.exp (-(min (s ^ 2 / (M * (1 + τ ^ 2) ^ 2)) (s / (1 + τ ^ 2)) / L)) := by
  obtain ⟨L, hL, h⟩ := exists_forall_measureReal_le_abs_log_max_integral_sub_le_gaussian.{0}
    (b := 1) (c := 1 / 2) (d := 1) (δ := 1 / 8) (κ := 1 / 112) (by norm_num) (by norm_num) le_rfl
    (by norm_num) (by norm_num)
  refine ⟨L, hL, fun N M τ s w X hw hw0 hw1 hwτ hX hs => ?_⟩
  set σv : (Fin N → ℤˣ) → EuclideanSpace ℝ (Fin N) := fun σ => toLp 2 fun i => ((σ i : ℤ) : ℝ)
    with hσv
  have hnorm (σ : Fin N → ℤˣ) : ‖σv σ‖ ^ 2 = N := by
    simp [hσv, EuclideanSpace.real_norm_sq_eq, ← Int.cast_pow, ← Units.val_pow_eq_pow_val,
      Int.units_sq]
  have hinner (σ : Fin N → ℤˣ) (y : Fin N → ℝ) :
      ⟪σv σ, toLp 2 y⟫ = ∑ i, y i * ((σ i : ℤ) : ℝ) := by
    simp [hσv, PiLp.inner_apply]
  have he : MeasurePreserving (fun g : Fin M → Fin N → ℝ => fun j => toLp 2 (g j))
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (Measure.pi fun _ : Fin M => stdGaussian (EuclideanSpace ℝ (Fin N))) :=
    measurePreserving_pi _ _ fun _ => ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  set e : (Fin M → Fin N → ℝ) ≃ᵐ (Fin M → EuclideanSpace ℝ (Fin N)) :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.toLp 2 (Fin N → ℝ) with hedef
  have heco : (fun g : Fin M → Fin N → ℝ => fun j => toLp 2 (g j)) = e := rfl
  rw [heco] at he
  set Y : (Fin M → EuclideanSpace ℝ (Fin N)) → ℝ := fun x => X fun j => ofLp (x j) with hY
  have hYX (g : Fin M → Fin N → ℝ) : Y (fun j => toLp 2 (g j)) = X g := rfl
  have key := h (EuclideanSpace ℝ (Fin N)) (Fin N → ℤˣ) (uniformOn univ) (Fin M) σv N τ s 1 w Y
    (measurable_of_finite _) N.cast_nonneg (fun σ => by rw [hnorm, one_mul]; exact ⟨le_rfl, le_rfl⟩)
    (measureReal_uniformOn_lt_inner_le N) measurable_const (fun _ => zero_le_one)
    (fun _ => le_rfl) hw hw0 hw1 hwτ (fun x => by
      simp only [hY, hX, Pi.one_apply, one_mul, ← hinner, toLp_ofLp]) hs
  rw [Fintype.card_fin, ← he.map_eq, measureReal_def, e.map_apply, ← measureReal_def,
    integral_map_equiv] at key
  exact key

end SpinGlasses
