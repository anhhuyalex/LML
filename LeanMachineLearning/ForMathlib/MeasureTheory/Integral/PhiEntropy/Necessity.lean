/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.JointlyConvexBregmanTFAE
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IndicatorConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Product
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Real

/-!
# When is the `Φ`-entropy convex?

For a strictly convex and twice differentiable function `Φ`, convexity of the `Φ`-entropy as a
function on bounded random variables forces `Φ'' > 0` and `1 / Φ''` concave. So this condition,
which is sufficient for the subadditivity of the `Φ`-entropy, is also necessary.

For `1 < p < 2` the function `|x| ^ p` satisfies the condition on `[0, ∞)` but not on `ℝ`, since
`1 / Φ''` is a multiple of `|x| ^ (2 - p)`. For a sum of two independent signs the subadditivity
fails: its `Φ`-entropy is `2 ^ (p - 1)`, and the sum of the two mean entropies is `2 ^ p - 2`.

## Main results

* `MeasureTheory.concaveOn_inv_of_convexOn_phiEntropy`: convexity of the `Φ`-entropy on functions
  with finitely many values is enough.
* `not_hasJointlyConvexBregman_abs_rpow`: `|x| ^ p` for `1 < p < 2` on the real line.
* `MeasureTheory.integral_deriv_sq_lt_phiEntropy_sq`: a counterexample to a modified `Φ`-Sobolev
  inequality with the weight at a point above `Z`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Proposition 14.3, Remark 14.6 and Theorem 14.7.
-/

public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The `Φ`-entropy of a function with two values. -/
theorem phiEntropy_piecewise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Φ : E → ℝ) {A : Set Ω} [∀ ω, Decidable (ω ∈ A)] (hA : MeasurableSet A) (x y : E) :
    phiEntropy Φ μ (A.piecewise (fun _ => x) fun _ => y) =
      μ.real A * Φ x + (1 - μ.real A) * Φ y - Φ (μ.real A • x + (1 - μ.real A) • y) := by
  simp only [phiEntropy_def, A.apply_piecewise _ _ fun _ => Φ, integral_piecewise_const hA,
    probReal_compl_eq_one_sub hA, smul_eq_mul]

/-- **Convexity of the `Φ`-entropy needs a concave `1 / Φ''`** (Boucheron, Lugosi and Massart,
Proposition 14.3). Let `μ` take every value in `(0, 1)`. If the `Φ`-entropy is convex on the
functions with finitely many values in the open interval `S`, then `Φ'' > 0` and `1 / Φ''` is
concave on `S`. -/
theorem concaveOn_inv_of_convexOn_phiEntropy {Φ Φ' Φ'' : ℝ → ℝ} {S : Set ℝ} (hSo : IsOpen S)
    (hΦ : StrictConvexOn ℝ S Φ) (h1 : ∀ x ∈ S, HasDerivAt Φ (Φ' x) x)
    (h2 : ∀ x ∈ S, HasDerivAt Φ' (Φ'' x) x)
    (hμ : ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ A, MeasurableSet A ∧ μ.real A = θ)
    (h : ConvexOn ℝ {f : Ω → ℝ | Measurable f ∧ (range f).Finite ∧ ∀ ω, f ω ∈ S}
      (phiEntropy Φ μ)) : (∀ x ∈ S, 0 < Φ'' x) ∧ ConcaveOn ℝ S fun x => (Φ'' x)⁻¹ := by
  classical
  refine concaveOn_inv_of_convexOn_jensenGap hSo hΦ h1 h2 fun l hl =>
    convexOn_iff_forall_pos.2 ⟨hΦ.1.prod hΦ.1, fun p hp q hq a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  obtain ⟨A, hA, rfl⟩ := hμ a ⟨ha, by linarith⟩
  have hmem {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : A.piecewise (fun _ => x) (fun _ => y) ∈
      {f : Ω → ℝ | Measurable f ∧ (range f).Finite ∧ ∀ ω, f ω ∈ S} := by
    refine ⟨measurable_const.piecewise hA measurable_const, (Set.toFinite {x, y}).subset ?_, ?_⟩
    · rintro _ ⟨ω, rfl⟩
      by_cases hω : ω ∈ A <;> simp [hω]
    · intro ω
      by_cases hω : ω ∈ A <;> simp [hω, hx, hy]
  have key := h.2 (hmem hp.1 hq.1) (hmem hp.2 hq.2) hl.1.le (sub_pos.2 hl.2).le (add_sub_cancel l 1)
  have e : l • A.piecewise (fun _ => p.1) (fun _ => q.1) +
      (1 - l) • A.piecewise (fun _ => p.2) (fun _ => q.2) =
      A.piecewise (fun _ => l * p.1 + (1 - l) * p.2) fun _ => l * q.1 + (1 - l) * q.2 := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [e] at key
  simp only [phiEntropy_piecewise _ hA, smul_eq_mul] at key
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show l * (μ.real A * p.1 + (1 - μ.real A) * q.1) +
    (1 - l) * (μ.real A * p.2 + (1 - μ.real A) * q.2) = μ.real A * (l * p.1 + (1 - l) * p.2) +
      (1 - μ.real A) * (l * q.1 + (1 - l) * q.2) by ring]
  linarith

section Sign

open TauCeti.Probability

/-- Integration of a function of the sum of two independent signs. -/
private theorem integral_comp_add_rademacherMeasure {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun q : ℝ × ℝ => g (q.1 + q.2)) (rademacherMeasure.prod rademacherMeasure) ∧
      ∫ q, g (q.1 + q.2) ∂rademacherMeasure.prod rademacherMeasure =
        g (-2) / 4 + g 0 / 2 + g 2 / 4 := by
  have hi (a : ℝ) (c : NNReal) : Integrable g (c • Measure.dirac a) :=
    (integrable_dirac (by finiteness)).smul_measure_nnreal
  have hm : AEMeasurable (fun q : ℝ × ℝ => q.1 + q.2) (rademacherMeasure.prod rademacherMeasure) :=
    measurable_add.aemeasurable
  have hsum := ((hi (-2) (1 / 4)).add_measure (hi 0 (1 / 2))).add_measure (hi 2 (1 / 4))
  have hconv : Integrable g (rademacherMeasure ∗ rademacherMeasure) :=
    rademacherMeasure_conv_rademacherMeasure ▸ hsum
  refine ⟨(integrable_map_measure hg.aestronglyMeasurable hm).1 hconv,
    (integral_map hm hg.aestronglyMeasurable).symm.trans ?_⟩
  refine (congrArg (fun m => ∫ x, g x ∂m) rademacherMeasure_conv_rademacherMeasure).trans ?_
  rw [integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul]
  norm_num
  ring

/-- **The `Φ`-entropy for `|x| ^ p` is not subadditive on the real line if `1 < p < 2`.** For the
sum of two independent signs the `Φ`-entropy is `2 ^ (p - 1)`, and the sum of the two mean entropies
is `2 ^ p - 2`. This is a counterexample to the example `Φ x = |x| ^ p` in Remark 14.6 of Boucheron,
Lugosi and Massart: `1 / Φ''` is a multiple of `|x| ^ (2 - p)`, which is not concave on `ℝ`. -/
theorem sum_integral_phiEntropy_lt_phiEntropy_abs_rpow {p : ℝ} (h1 : 1 < p) (h2 : p < 2) :
    ∫ a, phiEntropy (fun x : ℝ => |x| ^ p) rademacherMeasure (fun b => a + b) ∂rademacherMeasure +
        ∫ b, phiEntropy (fun x : ℝ => |x| ^ p) rademacherMeasure (fun a => a + b)
          ∂rademacherMeasure <
      phiEntropy (fun x : ℝ => |x| ^ p) (rademacherMeasure.prod rademacherMeasure)
        fun q => q.1 + q.2 := by
  have hp : p ≠ 0 := (one_pos.trans h1).ne'
  have hc : Continuous fun x : ℝ => |x| ^ p :=
    continuous_abs.rpow_const fun _ => Or.inr (one_pos.trans h1).le
  have hsec (a : ℝ) (ha : a = -1 ∨ a = 1) :
      phiEntropy (fun x : ℝ => |x| ^ p) rademacherMeasure (fun b => a + b) = 2 ^ p / 2 - 1 := by
    rw [phiEntropy_def, integral_rademacherMeasure, integral_rademacherMeasure]
    rcases ha with rfl | rfl <;> norm_num [Real.zero_rpow hp] <;> ring
  have hsum : phiEntropy (fun x : ℝ => |x| ^ p) (rademacherMeasure.prod rademacherMeasure)
      (fun q => q.1 + q.2) = 2 ^ p / 2 := by
    rw [phiEntropy_def, (integral_comp_add_rademacherMeasure hc).2,
      (integral_comp_add_rademacherMeasure (g := fun x => x) continuous_id).2]
    norm_num [Real.zero_rpow hp]
    ring
  have h4 : (2 : ℝ) ^ p < 4 := by
    have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h2
    norm_num at this
    exact this
  have hsec' (b : ℝ) (hb : b = -1 ∨ b = 1) :
      phiEntropy (fun x : ℝ => |x| ^ p) rademacherMeasure (fun a => a + b) = 2 ^ p / 2 - 1 := by
    simpa only [add_comm] using hsec b hb
  simp only [hsum, integral_rademacherMeasure, hsec _ (.inl rfl), hsec _ (.inr rfl),
    hsec' _ (.inl rfl), hsec' _ (.inr rfl), smul_eq_mul]
  linarith

/-- The function `|x| ^ p` on the real line does not have a jointly convex Bregman divergence if
`1 < p < 2`, although `x ^ p` has one on `[0, ∞)`. -/
theorem _root_.not_hasJointlyConvexBregman_abs_rpow {p : ℝ} (h1 : 1 < p) (h2 : p < 2) :
    ¬ HasJointlyConvexBregman (fun x : ℝ => |x| ^ p) univ := fun h =>
  (sum_integral_phiEntropy_lt_phiEntropy_abs_rpow h1 h2).not_ge
    (h.phiEntropy_prod_le
    (integral_comp_add_rademacherMeasure continuous_id).1 (.of_forall fun _ => mem_univ _)
    (integral_comp_add_rademacherMeasure (continuous_abs.rpow_const fun _ =>
      Or.inr (one_pos.trans h1).le)).1)

/-- **The weight in the modified `Φ`-Sobolev inequality for a nonincreasing function must be taken
below `Z`.** Theorem 14.7 of Boucheron, Lugosi and Massart asks only that `Z̃ ≤ Z_i` for all `i`.
For `Φ x = x ^ 2`, `η z = z ^ 2` on `(-∞, 0]`, one variable, `Z ∈ {-2, 0}` and `Z_1 = Z̃ = 0`, the
right side `E[(Z - Z_1) ^ 2 * η'(Z̃) ^ 2 * Φ''(η(Z̃))] / 2` vanishes, and the `Φ`-entropy of `η(Z)`
is the variance `4`. -/
theorem integral_deriv_sq_lt_phiEntropy_sq :
    2⁻¹ * ∫ x, ((x - 1) - 0) ^ 2 * (deriv (fun z : ℝ => z ^ 2) 0 ^ 2 * 2) ∂rademacherMeasure <
      phiEntropy (fun x : ℝ => x ^ 2) rademacherMeasure fun x => (x - 1) ^ 2 := by
  simp only [phiEntropy_def, integral_rademacherMeasure]
  norm_num

end Sign

end MeasureTheory
