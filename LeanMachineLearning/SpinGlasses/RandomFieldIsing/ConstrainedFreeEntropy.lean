/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import LeanMachineLearning.ForMathlib.Probability.GartnerEllisFinite
public import LeanMachineLearning.ForMathlib.Probability.LogCoshStrongLaw

/-!
# The free entropy at fixed magnetization

Krzakala--Zdeborová, Section 2.3.1: the sum over the configurations with magnetization
`S̄ = N⁻¹ ∑ᵢ σᵢ` in a window around `m`. If `N⁻¹ ∑ᵢ log (2 cosh (β hᵢ + y)) → Λ y` with `Λ`
differentiable, then the logarithm of this sum per spin is, in the limit `N → ∞` followed by window
width `→ 0`, `inf_y (Λ y - y m) + β m² / 2`.

## Main results

* `SpinGlasses.eventually_rfimWindowPartition_le_exp`: the upper bound (Chernoff).
* `SpinGlasses.eventually_exp_le_rfimWindowPartition`: the lower bound (Gärtner--Ellis).
* `SpinGlasses.ae_rfimWindowPartition_bounds`: both, almost surely for i.i.d. fields.

## References

* F. Krzakala and L. Zdeborová, *Statistical Physics Methods in Optimization and Machine
  Learning*, Section 2.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace SpinGlasses

variable {β m c : ℝ} {Λ : ℝ → ℝ}

open scoped Classical in
/-- The partition function of the random field Ising model restricted to the configurations with
`|S̄ - m| < ε`. -/
noncomputable def rfimWindowPartition (β m ε : ℝ) {N : ℕ} (h : Fin N → ℝ) : ℝ :=
  ∑ σ : Fin N → ℤˣ with |(N : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) - m| < ε,
    Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * h i + β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2)

open scoped Classical in
/-- The definition of `rfimWindowPartition` as a sum. -/
theorem rfimWindowPartition_def (β m ε : ℝ) {N : ℕ} (h : Fin N → ℝ) :
    rfimWindowPartition β m ε h =
      ∑ σ : Fin N → ℤˣ with |(N : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) - m| < ε,
        Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * h i +
          β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2) := (rfl)

/-- On the window, the mean field interaction is `β N m² / 2` up to `|β| N ε (2 |m| + ε) / 2`. -/
theorem abs_interaction_sub_le_of_abs_inv_mul_sub_lt {N : ℕ} (hN : N ≠ 0) {S ε : ℝ}
    (hS : |(N : ℝ)⁻¹ * S - m| < ε) :
    |β / (2 * N) * S ^ 2 - N * (β * m ^ 2 / 2)| ≤ N * (|β| * ε * (2 * |m| + ε) / 2) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set d := (N : ℝ)⁻¹ * S - m with hd
  have hSd : S = N * (m + d) := by
    rw [hd]
    field_simp
    ring
  have h1 : β / (2 * N) * S ^ 2 - N * (β * m ^ 2 / 2) = N * (β * (d * (2 * m + d)) / 2) := by
    rw [hSd]
    field_simp
    ring
  have h2 : |2 * m + d| ≤ 2 * |m| + ε := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hS.le)
    rw [abs_mul, abs_two]
  have hε : 0 ≤ ε := (abs_nonneg _).trans hS.le
  rw [h1, abs_mul, Nat.abs_cast, abs_div, abs_mul, abs_mul, abs_two, mul_assoc |β|]
  gcongr

/-- The sum of the field weights with the shift `y` factorises over the sites. -/
private theorem sum_exp_mul_add_shift {N : ℕ} (h : Fin N → ℝ) (β y : ℝ) :
    ∑ σ : Fin N → ℤˣ, Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * h i + y * ∑ i, ((σ i : ℤ) : ℝ)) =
      ∏ i, 2 * Real.cosh (β * h i + y) := by
  rw [← Real.sum_exp_sum_units_mul_eq_prod (fun i => β * h i + y)]
  refine sum_congr rfl fun σ _ => congrArg Real.exp ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- **Chernoff upper bound on a magnetization window**, for every shift `y`. -/
theorem rfimWindowPartition_le {N : ℕ} (hN : N ≠ 0) (h : Fin N → ℝ) (ε y : ℝ) :
    rfimWindowPartition β m ε h ≤
      Real.exp (N * (β * m ^ 2 / 2 - y * m + |β| * ε * (2 * |m| + ε) / 2 + |y| * ε)) *
        ∏ i, 2 * Real.cosh (β * h i + y) := by
  classical
  rw [← sum_exp_mul_add_shift h β y, mul_sum, rfimWindowPartition_def]
  refine (sum_le_sum fun σ hσ => ?_).trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) fun _ _ _ => by positivity)
  have hw := (mem_filter.1 hσ).2
  set S := ∑ i, ((σ i : ℤ) : ℝ)
  have h1 := (abs_le.1 (abs_interaction_sub_le_of_abs_inv_mul_sub_lt (β := β) hN hw)).2
  have h2 : y * (N * m) - y * S ≤ N * (|y| * ε) := by
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have : y * (N * m) - y * S = N * (-y * ((N : ℝ)⁻¹ * S - m)) := by
      field_simp
      ring
    rw [this]
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) N.cast_nonneg
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hw.le (abs_nonneg _)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linear_combination h1 + h2)

/-- **Upper bound for the constrained free entropy.** If `Λ y - y m + β m² / 2 < c` for one `y`,
then for a small enough window, eventually `Z_N^{window} ≤ exp (N c)`. -/
theorem eventually_rfimWindowPartition_le_exp (h : ∀ N : ℕ, Fin N → ℝ) {y : ℝ}
    (hΛ : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ i, Real.log (2 * Real.cosh (β * h N i + y)))
      atTop (𝓝 (Λ y)))
    (hc : Λ y - y * m + β * m ^ 2 / 2 < c) :
    ∃ ε > 0, ∀ᶠ N : ℕ in atTop, rfimWindowPartition β m ε (h N) ≤ Real.exp (N * c) := by
  set η := c - (Λ y - y * m + β * m ^ 2 / 2) with hη
  have hη0 : 0 < η := by linarith
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), |β| * ε * (2 * |m| + ε) / 2 + |y| * ε < η / 2 := by
    refine Tendsto.eventually_lt_const (half_pos hη0) ?_
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨ε, h1, hε⟩ := ((hsmall.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hΛ.eventually_lt_const (show Λ y < Λ y + η / 2 by linarith),
    eventually_ne_atTop 0] with N h2 hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have h3 : ∑ i, Real.log (2 * Real.cosh (β * h N i + y)) ≤ N * (Λ y + η / 2) := by
    have := mul_le_mul_of_nonneg_left h2.le hN'.le
    rwa [mul_inv_cancel_left₀ hN'.ne'] at this
  have h4 : ∏ i, 2 * Real.cosh (β * h N i + y) =
      Real.exp (∑ i, Real.log (2 * Real.cosh (β * h N i + y))) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun i _ => (Real.exp_log (by positivity)).symm
  refine (rfimWindowPartition_le hN (h N) ε y).trans ?_
  rw [h4, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h5 := mul_le_mul_of_nonneg_left h1.le hN'.le
  linear_combination h3 + h5 + (N : ℝ) * hη

/-- **Lower bound for the constrained free entropy** (the Gärtner--Ellis step). If
`c < c' ≤ Λ y - y m + β m² / 2` for every `y`, then for every window, eventually
`exp (N c) ≤ Z_N^{window}`. -/
theorem eventually_exp_le_rfimWindowPartition (h : ∀ N : ℕ, Fin N → ℝ)
    (hΛ : ∀ y, Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ i, Real.log (2 * Real.cosh (β * h N i + y)))
      atTop (𝓝 (Λ y)))
    (hd : Differentiable ℝ Λ) {c' : ℝ} (hc : c < c')
    (hinf : ∀ y, c' ≤ Λ y - y * m + β * m ^ 2 / 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Real.exp (N * c) ≤ rfimWindowPartition β m ε (h N) := by
  classical
  set η := c' - c with hη
  have hη0 : 0 < η := by linarith
  -- shrink the window until the interaction is nearly constant on it
  have hsmall : ∀ᶠ δ in 𝓝 (0 : ℝ), |β| * δ * (2 * |m| + δ) / 2 < η / 2 ∧ δ < ε := by
    refine (Tendsto.eventually_lt_const (half_pos hη0) ?_).and (eventually_lt_nhds hε)
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨δ, ⟨h1, h1ε⟩, hδ⟩ := ((hsmall.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hlow := eventually_exp_le_sum_exp_filter_of_tendsto_log_sum_exp
    (a := fun N : ℕ => (N : ℝ)) tendsto_natCast_atTop_atTop (K := fun N => Fin N → ℤˣ)
    (fun N σ => β * ∑ i, ((σ i : ℤ) : ℝ) * h N i)
    (fun N σ => (N : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ)) hd (fun t => ?_)
    (G := Set.Ioo (m - δ) (m + δ)) isOpen_Ioo (x := m) ⟨by simpa using hδ, by simpa using hδ⟩
    (c := c - β * m ^ 2 / 2 + η / 2) (c' := c' - β * m ^ 2 / 2) (by linarith)
    (fun t => by linarith [hinf t])
  · filter_upwards [hlow, eventually_ne_atTop 0] with N h2 hN
    have h3 : Real.exp (N * (c - β * m ^ 2 / 2 + η / 2)) *
        Real.exp (N * (β * m ^ 2 / 2 - η / 2)) = Real.exp (N * c) := by
      rw [← Real.exp_add]
      ring_nf
    rw [← h3]
    refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
    rw [sum_mul, rfimWindowPartition_def]
    refine (sum_le_sum fun σ hσ => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (fun σ hσ => ?_) fun _ _ _ => (Real.exp_pos _).le)
    all_goals
      have hw : |(N : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) - m| < δ := by
        have := (mem_filter.1 hσ).2
        rw [abs_sub_lt_iff]
        exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h4 := (abs_le.1 (abs_interaction_sub_le_of_abs_inv_mul_sub_lt (β := β) hN hw)).1
      have h5 := mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg (α := ℝ) N)
      linear_combination h4 + h5
    · exact mem_filter.2 ⟨mem_univ _, hw.trans h1ε⟩
  · refine (hΛ t).congr' ((eventually_ne_atTop 0).mono fun N hN => ?_)
    have h2 : ∑ σ : Fin N → ℤˣ, Real.exp (β * ∑ i, ((σ i : ℤ) : ℝ) * h N i +
          N * t * ((N : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ))) =
        ∏ i, 2 * Real.cosh (β * h N i + t) := by
      rw [← sum_exp_mul_add_shift (h N) β t]
      refine sum_congr rfl fun σ _ => ?_
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
      congr 2
      field_simp
    beta_reduce
    rw [h2, Real.log_prod fun i _ => by positivity]

/-- **The constrained free entropy of the random field Ising model**, almost surely. For pairwise
independent, identically distributed, integrable fields, with `Λ y = 𝔼 log (2 cosh (β H₀ + y))`,
almost surely for all `m` and `c` at once: if `Λ y - y m + β m² / 2 < c` for some
`y` then small windows have `Z ≤ exp (N c)` eventually, and if `c < c' ≤ Λ y - y m + β m² / 2` for
every `y` then every window has `exp (N c) ≤ Z` eventually. -/
theorem ae_rfimWindowPartition_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → ℝ} (hint : Integrable (H 0) P)
    (hindep : Pairwise (Function.onFun (fun X Y => X ⟂ᵢ[P] Y) H))
    (hident : ∀ i, IdentDistrib (H i) (H 0) P P) (β : ℝ) :
    ∀ᵐ ω ∂P, ∀ m c : ℝ,
      (∀ y, ∫ ω, Real.log (2 * Real.cosh (β * H 0 ω + y)) ∂P - y * m + β * m ^ 2 / 2 < c →
        ∃ ε > 0, ∀ᶠ N : ℕ in atTop,
          rfimWindowPartition β m ε (fun i : Fin N => H i ω) ≤ Real.exp (N * c)) ∧
      (∀ c', c < c' →
        (∀ y, c' ≤ ∫ ω, Real.log (2 * Real.cosh (β * H 0 ω + y)) ∂P - y * m + β * m ^ 2 / 2) →
        ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
          Real.exp (N * c) ≤ rfimWindowPartition β m ε (fun i : Fin N => H i ω)) := by
  have hd : Differentiable ℝ fun y => ∫ ω, Real.log (2 * Real.cosh (β * H 0 ω + y)) ∂P :=
    fun y => (hasDerivAt_integral_log_two_mul_cosh_add (hint.const_mul β) y).differentiableAt
  filter_upwards [ae_forall_tendsto_inv_mul_sum_log_two_mul_cosh_add (G := fun i ω => β * H i ω)
    (hint.const_mul β) (fun i j hij => (hindep hij).comp (measurable_const_mul β)
      (measurable_const_mul β)) fun i => (hident i).comp (measurable_const_mul β)] with ω hω m c
  exact ⟨fun y hy => eventually_rfimWindowPartition_le_exp
    (Λ := fun y => ∫ ω, Real.log (2 * Real.cosh (β * H 0 ω + y)) ∂P) (fun N i => H i ω) (hω y) hy,
    fun c' hc hinf ε hε =>
      eventually_exp_le_rfimWindowPartition (fun N i => H i ω) hω hd hc hinf hε⟩

end SpinGlasses
