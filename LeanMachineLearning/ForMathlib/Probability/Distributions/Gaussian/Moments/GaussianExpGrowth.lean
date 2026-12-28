/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianStein
import LeanMachineLearning.ForMathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian integrals of functions of exponential growth

For a Gaussian `N(m, v)`, any function bounded by `C * exp (c * |y|)` is integrable
(`integrable_of_le_exp_abs_gaussianReal`), so derivatives of Gaussian integrals can be taken under
the integral sign with such a bound (`hasDerivAt_integral_gaussianReal_of_le_exp_abs`) and Stein's
lemma applies (`integral_id_mul_sub_gaussianReal_eq`).

`IsExpBdd Λ g` records that `g t y` has at most exponential growth in `|y|` uniformly for the
parameter `t ∈ Λ`. It is closed under sums, products, powers and division by constants, so the
bounds needed for differentiating a composite expression follow by composition.

## Main results

* `ProbabilityTheory.integrable_of_le_exp_abs_gaussianReal`
* `ProbabilityTheory.hasDerivAt_integral_gaussianReal_of_le_exp_abs`
* `ProbabilityTheory.integral_id_mul_sub_gaussianReal_eq`
* `ProbabilityTheory.IsExpBdd`: the growth class and its closure properties
-/

@[expose] public section

open MeasureTheory Filter Topology Real
open scoped NNReal

namespace ProbabilityTheory

/-- Functions bounded by `C * exp (c * |y|)` are integrable against any real Gaussian. -/
theorem integrable_of_le_exp_abs_gaussianReal {m : ℝ} {v : ℝ≥0} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal m v)) {C c : ℝ}
    (hb : ∀ y, |f y| ≤ C * Real.exp (c * |y|)) : Integrable f (gaussianReal m v) :=
  ((integrable_exp_mul_abs_gaussianReal (m := m) (v := v) c).const_mul C).mono' hf
    (Eventually.of_forall fun y => by simpa using hb y)

/-- **Differentiation under a Gaussian integral:** if the `t`-derivative of the integrand is
bounded by `C * exp (c * |y|)` uniformly for `t` near `t₀`, then it can be taken inside. -/
theorem hasDerivAt_integral_gaussianReal_of_le_exp_abs {m : ℝ} {v : ℝ≥0}
    {G G' : ℝ → ℝ → ℝ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hGm : ∀ t ∈ Metric.ball t₀ δ, AEStronglyMeasurable (G t) (gaussianReal m v))
    (hG₀ : Integrable (G t₀) (gaussianReal m v))
    (hd : ∀ y, ∀ t ∈ Metric.ball t₀ δ, HasDerivAt (fun s => G s y) (G' t y) t) {C c : ℝ}
    (hb : ∀ y, ∀ t ∈ Metric.ball t₀ δ, |G' t y| ≤ C * Real.exp (c * |y|)) :
    HasDerivAt (fun t => ∫ y, G t y ∂gaussianReal m v) (∫ y, G' t₀ y ∂gaussianReal m v) t₀ :=
  hasDerivAt_integral_of_dominated_loc_of_hasDerivAt (Metric.ball_mem_nhds t₀ hδ)
    (Filter.mem_of_superset (Metric.ball_mem_nhds t₀ hδ) hGm) hG₀
    (Eventually.of_forall fun y t ht => by simpa using hb y t ht)
    ((integrable_exp_mul_abs_gaussianReal (m := m) (v := v) c).const_mul C)
    (Eventually.of_forall hd)

/-- **Stein's lemma in the form used for derivatives of Gaussian integrals:** if `H` has derivative
`H'` and `H, H', K` grow at most exponentially, then
`∫ (y H(y) - K(y)) = ∫ (H'(y) - K(y))` against `N(0, 1)`. -/
theorem integral_id_mul_sub_gaussianReal_eq {H H' K : ℝ → ℝ}
    (hd : ∀ y, HasDerivAt H (H' y) y) (hK : Continuous K) {C₁ c₁ C₂ c₂ C₃ c₃ : ℝ}
    (hb₁ : ∀ y, |H y| ≤ C₁ * Real.exp (c₁ * |y|)) (hb₂ : ∀ y, |H' y| ≤ C₂ * Real.exp (c₂ * |y|))
    (hb₃ : ∀ y, |K y| ≤ C₃ * Real.exp (c₃ * |y|)) :
    ∫ y, (y * H y - K y) ∂gaussianReal 0 1 = ∫ y, (H' y - K y) ∂gaussianReal 0 1 := by
  have hc : Continuous H := continuous_iff_continuousAt.2 fun y => (hd y).continuousAt
  have hm' : Measurable H' := by
    have : H' = deriv H := funext fun y => (hd y).deriv.symm
    exact this ▸ measurable_deriv H
  have iH : Integrable (fun y => y * H y) (gaussianReal 0 1) := by
    refine integrable_of_le_exp_abs_gaussianReal (C := C₁) (c := c₁ + 1)
      (by fun_prop : Continuous fun y => y * H y).aestronglyMeasurable fun y => ?_
    calc |y * H y| = |y| * |H y| := abs_mul _ _
      _ ≤ Real.exp |y| * (C₁ * Real.exp (c₁ * |y|)) :=
          mul_le_mul (by linarith [Real.add_one_le_exp |y|]) (hb₁ y) (abs_nonneg _)
            (Real.exp_pos _).le
      _ = C₁ * Real.exp ((c₁ + 1) * |y|) := by rw [add_mul, one_mul, Real.exp_add]; ring
  have iH' : Integrable H' (gaussianReal 0 1) :=
    integrable_of_le_exp_abs_gaussianReal hm'.aestronglyMeasurable hb₂
  have iK : Integrable K (gaussianReal 0 1) :=
    integrable_of_le_exp_abs_gaussianReal hK.aestronglyMeasurable hb₃
  rw [integral_sub iH iK, integral_sub iH' iK]
  congr 1
  simpa using integral_id_smul_gaussianReal_eq 1 hd iH iH'

/-! ### A uniform growth class -/

/-- `g t y` has at most exponential growth in `|y|`, uniformly for the parameter `t ∈ Λ`. -/
def IsExpBdd (Λ : Set ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ t ∈ Λ, ∀ y, |g t y| ≤ C * exp (c * |y|)

theorem isExpBdd_def (Λ : Set ℝ) (g : ℝ → ℝ → ℝ) :
    IsExpBdd Λ g ↔ ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ t ∈ Λ, ∀ y, |g t y| ≤ C * exp (c * |y|) :=
  Iff.rfl

namespace IsExpBdd

variable {Λ : Set ℝ} {g h : ℝ → ℝ → ℝ}

theorem const (a : ℝ) : IsExpBdd Λ (fun _ _ => a) :=
  ⟨|a|, 0, abs_nonneg _, le_rfl, fun _ _ y => by simp⟩

theorem id_y : IsExpBdd Λ (fun _ y => y) :=
  ⟨1, 1, zero_le_one, zero_le_one, fun _ _ y => by
    simpa using (by linarith [add_one_le_exp |y|] : |y| ≤ exp |y|)⟩

theorem add (hg : IsExpBdd Λ g) (hh : IsExpBdd Λ h) : IsExpBdd Λ (fun t y => g t y + h t y) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := hg
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := hh
  refine ⟨C₁ + C₂, max c₁ c₂, by positivity, le_max_of_le_left hc₁, fun t ht y => ?_⟩
  calc |g t y + h t y| ≤ |g t y| + |h t y| := abs_add_le _ _
    _ ≤ C₁ * exp (c₁ * |y|) + C₂ * exp (c₂ * |y|) := add_le_add (h₁ t ht y) (h₂ t ht y)
    _ ≤ (C₁ + C₂) * exp (max c₁ c₂ * |y|) := by
        rw [add_mul]
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _

theorem mul (hg : IsExpBdd Λ g) (hh : IsExpBdd Λ h) : IsExpBdd Λ (fun t y => g t y * h t y) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := hg
  obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := hh
  refine ⟨C₁ * C₂, c₁ + c₂, by positivity, by positivity, fun t ht y => ?_⟩
  calc |g t y * h t y| = |g t y| * |h t y| := abs_mul _ _
    _ ≤ C₁ * exp (c₁ * |y|) * (C₂ * exp (c₂ * |y|)) :=
        mul_le_mul (h₁ t ht y) (h₂ t ht y) (abs_nonneg _) (by positivity)
    _ = C₁ * C₂ * exp ((c₁ + c₂) * |y|) := by rw [add_mul, exp_add]; ring

theorem neg (hg : IsExpBdd Λ g) : IsExpBdd Λ (fun t y => -g t y) := by
  obtain ⟨C, c, hC, hc, h⟩ := hg
  exact ⟨C, c, hC, hc, fun t ht y => by simpa using h t ht y⟩

theorem sub (hg : IsExpBdd Λ g) (hh : IsExpBdd Λ h) : IsExpBdd Λ (fun t y => g t y - h t y) := by
  simpa [sub_eq_add_neg] using hg.add hh.neg

theorem div_const (hg : IsExpBdd Λ g) (a : ℝ) : IsExpBdd Λ (fun t y => g t y / a) := by
  simpa [div_eq_mul_inv] using hg.mul (const (Λ := Λ) a⁻¹)

theorem pow (hg : IsExpBdd Λ g) (n : ℕ) : IsExpBdd Λ (fun t y => g t y ^ n) := by
  induction n with
  | zero => simpa using const (Λ := Λ) 1
  | succ n ih => simpa [pow_succ] using ih.mul hg

theorem congr (hg : IsExpBdd Λ g) (hgh : ∀ t y, g t y = h t y) : IsExpBdd Λ h := by
  obtain ⟨C, c, hC, hc, hb⟩ := hg
  exact ⟨C, c, hC, hc, fun t ht y => hgh t y ▸ hb t ht y⟩

theorem mono {Λ' : Set ℝ} (hg : IsExpBdd Λ g) (h : Λ' ⊆ Λ) : IsExpBdd Λ' g := by
  obtain ⟨C, c, hC, hc, hb⟩ := hg
  exact ⟨C, c, hC, hc, fun t ht y => hb t (h ht) y⟩

end IsExpBdd

end ProbabilityTheory
