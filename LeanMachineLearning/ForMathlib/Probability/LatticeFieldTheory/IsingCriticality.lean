/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingOnsager
public import LeanMachineLearning.ForMathlib.Analysis.Complex.AnalyticIntegralLog
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.LogSingularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.NearestNeighbour
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# The phase transition of the square-lattice Ising model

For couplings `K₀, K₁ > 0`, the free energy `β ↦ p (β K)` of the two-dimensional Ising model is
not twice continuously differentiable at the point where `sinh (2 β K₀) * sinh (2 β K₁) = 1`,
equal couplings or not. The argument of the logarithm in Onsager's formula is
`t β + B β * (1 - cos θ) + C β * (1 - cos φ)` with `B = sinh (2 β K₁)`, `C = sinh (2 β K₀)` and
`t = (1 - B C)² / (cosh (2 β K₀) cosh (2 β K₁) + B + C)`, which vanishes to second order exactly
at that point.

## Main results

* `Ising.tendsto_deriv_deriv_onsager_integral_atTop`: the second derivative of the free energy tends
  to `+∞` at the critical point.
* `Ising.exists_sinh_mul_sinh_eq_one`: the critical point exists.
* `Ising.not_contDiffAt_two_of_tendsto_pressure`: the free energy is not `C²` there.
* `Ising.analyticAt_of_tendsto_pressure`: the free energy is analytic wherever
  `|sinh (2 β K₀) * sinh (2 β K₁)| ≠ 1`, for couplings of either sign.

## References

* L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder
  transition*, Phys. Rev. 65 (1944), 117–149.
-/

@[expose] public section

open Real Filter Set MeasureTheory
open scoped Topology

namespace Ising

variable {K : Fin 2 → ℝ} {β₀ : ℝ}

/-- There is an inverse temperature with `sinh (2 β K₀) * sinh (2 β K₁) = 1`. -/
theorem exists_sinh_mul_sinh_eq_one (hK : ∀ i, 0 < K i) :
    ∃ β : ℝ, 0 < β ∧ sinh (2 * (β * K 0)) * sinh (2 * (β * K 1)) = 1 := by
  set f : ℝ → ℝ := fun β ↦ sinh (2 * (β * K 0)) * sinh (2 * (β * K 1)) with hf
  set b := max (K 0)⁻¹ (K 1)⁻¹ with hb
  have hb0 : 0 < b := lt_max_of_lt_left (inv_pos.2 (hK 0))
  have h1 (i : Fin 2) (hi : (K i)⁻¹ ≤ b) : 1 ≤ sinh (2 * (b * K i)) := by
    have : 1 ≤ b * K i := by
      rw [← inv_mul_cancel₀ (hK i).ne']
      exact mul_le_mul_of_nonneg_right hi (hK i).le
    exact (by linarith : (1 : ℝ) ≤ 2 * (b * K i)).trans
      (self_le_sinh_iff.2 (by linarith))
  have hfb : 1 ≤ f b := one_le_mul_of_one_le_of_one_le (h1 0 (le_max_left _ _))
    (h1 1 (le_max_right _ _))
  have hf0 : f 0 = 0 := by simp [hf]
  obtain ⟨β, hβ, h⟩ := intermediate_value_Icc hb0.le
    (by fun_prop : Continuous f).continuousOn ⟨hf0.trans_le zero_le_one, hfb⟩
  refine ⟨β, hβ.1.lt_of_ne' fun h0 ↦ ?_, h⟩
  rw [h0, hf0] at h
  exact zero_ne_one h

/-- The minimum of the argument of the logarithm in Onsager's formula. -/
local notation "gap[" K ", " β "]" =>
  cosh (2 * (β * K (0 : Fin 2))) * cosh (2 * (β * K (1 : Fin 2))) -
    sinh (2 * (β * K (1 : Fin 2))) - sinh (2 * (β * K (0 : Fin 2)))

private lemma cosh_mul_cosh_sub_sinh_sub_sinh (x y : ℝ)
    (h : cosh x * cosh y + sinh y + sinh x ≠ 0) :
    cosh x * cosh y - sinh y - sinh x =
      (1 - sinh x * sinh y) ^ 2 * (cosh x * cosh y + sinh y + sinh x)⁻¹ := by
  rw [← div_eq_mul_inv, eq_div_iff h]
  linear_combination (cosh y ^ 2) * cosh_sq x + (sinh x ^ 2 + 1) * cosh_sq y

/-- `g² h` with `g β₀ = 0 ≠ g' β₀` and `h β₀ > 0` has a nondegenerate zero at `β₀`. -/
private lemma nondegenerate_zero_sq_mul {g g' h : ℝ → ℝ} {g'' β₀ : ℝ}
    (hg : ∀ᶠ β in 𝓝 β₀, HasDerivAt g (g' β) β) (hg' : HasDerivAt g' g'' β₀) (h0 : g β₀ = 0)
    (h1 : g' β₀ ≠ 0) (hh : ContDiffAt ℝ 2 h β₀) (hh0 : 0 < h β₀) :
    g β₀ ^ 2 * h β₀ = 0 ∧ deriv (fun β ↦ g β ^ 2 * h β) β₀ = 0 ∧
      0 < deriv (deriv fun β ↦ g β ^ 2 * h β) β₀ := by
  have hd1 : deriv (fun β ↦ g β ^ 2 * h β) =ᶠ[𝓝 β₀]
      fun β ↦ 2 * g β * g' β * h β + g β ^ 2 * deriv h β := by
    filter_upwards [hg, hh.eventually (by decide)] with β hβg hβh
    refine ((hβg.pow 2).mul (hβh.differentiableAt (by norm_num)).hasDerivAt).deriv.trans ?_
    simp
  have hdh : HasDerivAt h (deriv h β₀) β₀ := (hh.differentiableAt (by norm_num)).hasDerivAt
  have hdh' : HasDerivAt (deriv h) (deriv (deriv h) β₀) β₀ :=
    ((hh.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hdg := hg.self_of_nhds
  have h2 : HasDerivAt (fun β ↦ 2 * g β * g' β * h β + g β ^ 2 * deriv h β) _ β₀ :=
    (((hdg.const_mul 2).mul hg').mul hdh).add ((hdg.pow 2).mul hdh')
  refine ⟨by rw [h0]; ring, hd1.self_of_nhds.trans (by simp [h0]), ?_⟩
  rw [hd1.deriv_eq, h2.deriv]
  norm_num [h0]
  have := mul_pos (mul_self_pos.2 h1) hh0
  nlinarith

/-- The gap has a nondegenerate zero at the critical point. -/
private lemma gap_critical (hK : ∀ i, 0 < K i) (hβ : 0 < β₀)
    (hc : sinh (2 * (β₀ * K 0)) * sinh (2 * (β₀ * K 1)) = 1) :
    gap[K, β₀] = 0 ∧ deriv (fun β ↦ gap[K, β]) β₀ = 0 ∧
      0 < deriv (deriv fun β ↦ gap[K, β]) β₀ := by
  set g : ℝ → ℝ := fun β ↦ 1 - sinh (2 * (β * K 0)) * sinh (2 * (β * K 1)) with hg
  set h : ℝ → ℝ := fun β ↦ (cosh (2 * (β * K 0)) * cosh (2 * (β * K 1)) +
    sinh (2 * (β * K 1)) + sinh (2 * (β * K 0)))⁻¹ with hh
  set g' : ℝ → ℝ := fun β ↦ -(cosh (2 * (β * K 0)) * (2 * K 0) * sinh (2 * (β * K 1)) +
    sinh (2 * (β * K 0)) * (cosh (2 * (β * K 1)) * (2 * K 1))) with hg'
  have hden : ∀ᶠ β in 𝓝 β₀, 0 < cosh (2 * (β * K 0)) * cosh (2 * (β * K 1)) +
      sinh (2 * (β * K 1)) + sinh (2 * (β * K 0)) := by
    filter_upwards [eventually_gt_nhds hβ] with β h
    have h0 := sinh_pos_iff.2 (mul_pos two_pos (mul_pos h (hK 0)))
    have h1 := sinh_pos_iff.2 (mul_pos two_pos (mul_pos h (hK 1)))
    have := mul_pos (cosh_pos (2 * (β * K 0))) (cosh_pos (2 * (β * K 1)))
    positivity
  have heq : (fun β ↦ gap[K, β]) =ᶠ[𝓝 β₀] fun β ↦ g β ^ 2 * h β := by
    filter_upwards [hden] with β hd
    exact cosh_mul_cosh_sub_sinh_sub_sinh _ _ hd.ne'
  have hlin (i : Fin 2) (β : ℝ) : HasDerivAt (fun β ↦ 2 * (β * K i)) (2 * K i) β := by
    simpa using ((hasDerivAt_id β).mul_const (K i)).const_mul 2
  have hdg (β : ℝ) : HasDerivAt g (g' β) β :=
    ((hlin 0 β).sinh.mul (hlin 1 β).sinh).const_sub 1
  have hg'd : Differentiable ℝ g' := by fun_prop
  have hhc : ContDiffAt ℝ 2 h β₀ :=
    (by fun_prop : ContDiffAt ℝ 2 (fun β ↦ cosh (2 * (β * K 0)) * cosh (2 * (β * K 1)) +
      sinh (2 * (β * K 1)) + sinh (2 * (β * K 0))) β₀).inv hden.self_of_nhds.ne'
  have hg0 : g β₀ = 0 := by simp [hg, hc]
  have hg'0 : g' β₀ < 0 := by
    have h0 := sinh_pos_iff.2 (mul_pos two_pos (mul_pos hβ (hK 0)))
    have h1 := sinh_pos_iff.2 (mul_pos two_pos (mul_pos hβ (hK 1)))
    have := hK 0
    have := hK 1
    have := cosh_pos (2 * (β₀ * K 0))
    have := cosh_pos (2 * (β₀ * K 1))
    exact neg_lt_zero.2 (by positivity)
  obtain ⟨e0, e1, e2⟩ := nondegenerate_zero_sq_mul (Eventually.of_forall hdg)
    (hg'd β₀).hasDerivAt hg0 hg'0.ne hhc (inv_pos.2 hden.self_of_nhds)
  exact ⟨heq.self_of_nhds.trans e0, heq.deriv_eq.trans e1, heq.deriv.deriv_eq ▸ e2⟩

/-- Both integrals in Onsager's formula may be taken over `[-π, π]`. -/
private lemma integral_cos_cos_shift (f : ℝ → ℝ → ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π, f (cos θ) (cos φ) =
      ∫ θ in (-π)..π, ∫ φ in (-π)..π, f (cos θ) (cos φ) := by
  have h (g : ℝ → ℝ) : ∫ x in (0 : ℝ)..2 * π, g (cos x) = ∫ x in (-π)..π, g (cos x) := by
    have hp : Function.Periodic (fun x ↦ g (cos x)) (2 * π) := fun x ↦ by simp
    have := hp.intervalIntegral_add_eq 0 (-π)
    rwa [zero_add, show -π + 2 * π = π by ring] at this
  rw [h fun c ↦ ∫ φ in (0 : ℝ)..2 * π, f c (cos φ)]
  simp_rw [h (f _)]

/-- **The second derivative of Onsager's integral diverges at the critical point.** -/
theorem tendsto_deriv_deriv_onsager_integral_atTop (hK : ∀ i, 0 < K i) (hβ : 0 < β₀)
    (hc : sinh (2 * (β₀ * K 0)) * sinh (2 * (β₀ * K 1)) = 1) :
    Tendsto (deriv (deriv fun β ↦ (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π,
      log (cosh (2 * (β * K 0)) * cosh (2 * (β * K 1)) - sinh (2 * (β * K 1)) * cos θ -
        sinh (2 * (β * K 0)) * cos φ)) / (8 * π ^ 2))) (𝓝[≠] β₀) atTop := by
  obtain ⟨h0, h1, h2⟩ := gap_critical hK hβ hc
  have key := tendsto_deriv_deriv_integral_integral_log_atTop (u := fun x ↦ 1 - cos x) (r := π)
    (κ := 2 / π ^ 2) (M := 1 / 2) (t := fun β ↦ gap[K, β]) (B := fun β ↦ sinh (2 * (β * K 1)))
    (C := fun β ↦ sinh (2 * (β * K 0))) (by fun_prop) pi_pos (by positivity)
    (fun x hx ↦ ?_) (fun x _ ↦ ?_) (by fun_prop) (by fun_prop) (by fun_prop) h0 h1 h2
    (sinh_pos_iff.2 (mul_pos two_pos (mul_pos hβ (hK 1))))
    (sinh_pos_iff.2 (mul_pos two_pos (mul_pos hβ (hK 0))))
  swap
  · linarith [cos_le_one_sub_mul_cos_sq (abs_le.2 hx)]
  swap
  · linarith [one_sub_sq_div_two_le_cos (x := x)]
  have heq (β : ℝ) : (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π,
      log (cosh (2 * (β * K 0)) * cosh (2 * (β * K 1)) - sinh (2 * (β * K 1)) * cos θ -
        sinh (2 * (β * K 0)) * cos φ)) = ∫ x in (-π)..π, ∫ y in (-π)..π,
      log (gap[K, β] + sinh (2 * (β * K 1)) * (1 - cos x) +
        sinh (2 * (β * K 0)) * (1 - cos y)) := by
    rw [integral_cos_cos_shift fun a b ↦
      log (cosh (2 * (β * K 0)) * cosh (2 * (β * K 1)) - sinh (2 * (β * K 1)) * a -
        sinh (2 * (β * K 0)) * b)]
    refine intervalIntegral.integral_congr fun x _ ↦
      intervalIntegral.integral_congr fun y _ ↦ ?_
    ring_nf
  have hfun := funext fun β ↦ congrArg (· / (8 * π ^ 2)) (heq β)
  rw [hfun]
  have h8 : (0 : ℝ) < (8 * π ^ 2)⁻¹ := by positivity
  refine (key.atTop_mul_const h8).congr fun β ↦ ?_
  simp only [div_eq_mul_inv]
  rw [show deriv (fun β ↦ (∫ x in (-π)..π, ∫ y in (-π)..π,
      log (gap[K, β] + sinh (2 * (β * K 1)) * (1 - cos x) +
        sinh (2 * (β * K 0)) * (1 - cos y))) * (8 * π ^ 2)⁻¹) = fun β ↦ deriv (fun β ↦
      ∫ x in (-π)..π, ∫ y in (-π)..π,
      log (gap[K, β] + sinh (2 * (β * K 1)) * (1 - cos x) +
        sinh (2 * (β * K 0)) * (1 - cos y))) β * (8 * π ^ 2)⁻¹ from
    funext fun _ ↦ deriv_mul_const_field _, deriv_mul_const_field]

/-- **Onsager's integral is not twice continuously differentiable at the critical point.** -/
theorem not_contDiffAt_two_onsager_integral (hK : ∀ i, 0 < K i) (hβ : 0 < β₀)
    (hc : sinh (2 * (β₀ * K 0)) * sinh (2 * (β₀ * K 1)) = 1) :
    ¬ContDiffAt ℝ 2 (fun β ↦ (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π,
      log (cosh (2 * (β * K 0)) * cosh (2 * (β * K 1)) - sinh (2 * (β * K 1)) * cos θ -
        sinh (2 * (β * K 0)) * cos φ)) / (8 * π ^ 2)) β₀ := fun h ↦
  not_tendsto_atTop_of_tendsto_nhds
    (((h.derivWithin (m := 1) (by norm_num)).derivWithin (m := 0) (by norm_num)).continuousAt
      |>.tendsto.mono_left nhdsWithin_le_nhds)
    (by simpa only [derivWithin_univ] using
      tendsto_deriv_deriv_onsager_integral_atTop hK hβ hc)

/-- **The phase transition of the square-lattice Ising model**: the free energy of free boxes,
as a function of the inverse temperature, is not `C²` where
`sinh (2 β K₀) * sinh (2 β K₁) = 1`. -/
theorem not_contDiffAt_two_of_tendsto_pressure (hK : ∀ i, 0 < K i) (hβ : 0 < β₀)
    (hc : sinh (2 * (β₀ * K 0)) * sinh (2 * (β₀ * K 1)) = 1) {p : ℝ → ℝ}
    (hp : ∀ β, Tendsto (fun n : Fin 2 → ℕ ↦
      log (TauCeti.LatticeFieldTheory.partitionFunction
        (TauCeti.LatticeFieldTheory.nearestNeighbourCoupling (fun i ↦ β * K i) ∘ Sym2.map
          ((↑) : Fintype.piFinset (fun i ↦ Finset.Ico (0 : ℤ) (n i)) → Fin 2 → ℤ))
        (TauCeti.Probability.rademacherMeasure)).toReal / ∏ i, (n i : ℝ)) atTop
      (𝓝 (p β))) :
    ¬ContDiffAt ℝ 2 p β₀ := fun h ↦
  not_contDiffAt_two_onsager_integral hK hβ hc <| h.congr_of_eventuallyEq <|
    Eventually.of_forall fun β ↦ tendsto_nhds_unique
      (tendsto_log_partitionFunction_square_div fun i ↦ β * K i) (hp β)

/-- The argument of the logarithm in Onsager's formula is positive away from the critical
surface `|sinh (2 β K₀) sinh (2 β K₁)| = 1`, for couplings of either sign. -/
private lemma onsager_argument_pos {a b x y : ℝ} (h : |sinh a * sinh b| ≠ 1) (hx : |x| ≤ 1)
    (hy : |y| ≤ 1) : 0 < cosh a * cosh b - sinh b * x - sinh a * y := by
  have hbound {c z : ℝ} (hz : |z| ≤ 1) : sinh c * z ≤ |sinh c| :=
    (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hz
  have hsq : (cosh a * cosh b) ^ 2 - (|sinh a| + |sinh b|) ^ 2 = (1 - |sinh a * sinh b|) ^ 2 := by
    rw [mul_pow, cosh_sq, cosh_sq, abs_mul, ← sq_abs (sinh a), ← sq_abs (sinh b)]
    ring
  have hlt : |sinh a| + |sinh b| < cosh a * cosh b := by
    refine lt_of_pow_lt_pow_left₀ 2 (mul_pos (cosh_pos a) (cosh_pos b)).le ?_
    have := sq_pos_of_ne_zero (sub_ne_zero.2 h.symm)
    linarith
  linarith [hbound (c := b) hx, hbound (c := a) hy]

/-- **Onsager's integral is analytic away from the critical surface**
`|sinh (2 β K₀) sinh (2 β K₁)| = 1`, for couplings and inverse temperatures of either sign. -/
theorem analyticAt_onsager_integral (hc : |sinh (2 * (β₀ * K 0)) * sinh (2 * (β₀ * K 1))| ≠ 1) :
    AnalyticAt ℝ (fun β ↦ (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π,
      log (cosh (2 * (β * K 0)) * cosh (2 * (β * K 1)) - sinh (2 * (β * K 1)) * cos θ -
        sinh (2 * (β * K 0)) * cos φ)) / (8 * π ^ 2)) β₀ := by
  set ν := volume.restrict (Ioc (0 : ℝ) (2 * π))
  set f : ℝ → ℝ × ℝ → ℝ := fun β a ↦ cosh (2 * (β * K 0)) * cosh (2 * (β * K 1)) -
    sinh (2 * (β * K 1)) * cos a.1 - sinh (2 * (β * K 0)) * cos a.2 with hf
  set s : Set (ℝ × ℝ) := Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)
  have hs : IsCompact s := isCompact_Icc.prod isCompact_Icc
  have hμ : ∀ᵐ a ∂ν.prod ν, a ∈ s := by
    rw [show ν.prod ν = volume.restrict (Ioc 0 (2 * π) ×ˢ Ioc 0 (2 * π)) from
      Measure.prod_restrict _ _]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with a ha
    exact ⟨Ioc_subset_Icc_self ha.1, Ioc_subset_Icc_self ha.2⟩
  have hpos {β : ℝ} (hβ : |sinh (2 * (β * K 0)) * sinh (2 * (β * K 1))| ≠ 1) (a : ℝ × ℝ) :
      0 < f β a := onsager_argument_pos hβ (abs_cos_le_one _) (abs_cos_le_one _)
  have han : AnalyticAt ℝ (fun β ↦ ∫ a, log (f β a) ∂ν.prod ν) β₀ :=
    analyticAt_integral_log hs hμ (F := fun z a ↦
      Complex.cosh (2 * (z * K 0)) * Complex.cosh (2 * (z * K 1)) -
        Complex.sinh (2 * (z * K 1)) * Complex.cos a.1 -
        Complex.sinh (2 * (z * K 0)) * Complex.cos a.2)
      (by fun_prop) (fun a ↦ by fun_prop) (fun x a ↦ by simp [hf]) (fun a _ ↦ hpos hc a)
  refine (han.div_const (c := 8 * π ^ 2)).congr ?_
  have hev : ∀ᶠ β in 𝓝 β₀, |sinh (2 * (β * K 0)) * sinh (2 * (β * K 1))| ≠ 1 :=
    (Continuous.continuousAt (by fun_prop)).eventually_ne hc
  filter_upwards [hev] with β hβ
  have hint : Integrable (fun a ↦ log (f β a)) (ν.prod ν) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hμ]
    exact (ContinuousOn.log (by fun_prop) fun a _ ↦ (hpos hβ a).ne').integrableOn_compact hs
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  rw [integral_prod _ hint]
  simp only [intervalIntegral.integral_of_le h2π, hf, ν]

/-- **The free energy of the square-lattice Ising model is analytic away from the critical
surface**: the limit of the free energies of free boxes, as a function of the inverse
temperature. -/
theorem analyticAt_of_tendsto_pressure
    (hc : |sinh (2 * (β₀ * K 0)) * sinh (2 * (β₀ * K 1))| ≠ 1) {p : ℝ → ℝ}
    (hp : ∀ β, Tendsto (fun n : Fin 2 → ℕ ↦
      log (TauCeti.LatticeFieldTheory.partitionFunction
        (TauCeti.LatticeFieldTheory.nearestNeighbourCoupling (fun i ↦ β * K i) ∘ Sym2.map
          ((↑) : Fintype.piFinset (fun i ↦ Finset.Ico (0 : ℤ) (n i)) → Fin 2 → ℤ))
        (TauCeti.Probability.rademacherMeasure)).toReal / ∏ i, (n i : ℝ)) atTop
      (𝓝 (p β))) :
    AnalyticAt ℝ p β₀ :=
  (analyticAt_onsager_integral hc).congr <| Eventually.of_forall fun β ↦
    tendsto_nhds_unique (tendsto_log_partitionFunction_square_div fun i ↦ β * K i) (hp β)

end Ising
