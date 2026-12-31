/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Independence.SignAveraging
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.MaximumSecondMoment
import LeanMachineLearning.ForMathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Nemirovski's inequality

Let `x i` be random vectors in `ℝ^d`. Nemirovski's inequality bounds the second moment of the
largest coordinate of `∑ i, x i` by the weak variance `Σ² = 𝔼 max_j ∑ i, x i j ^ 2`, up to a factor
of the order `log d`. For fixed vectors with random signs, this is the bound for the maximum of `d`
sub-Gaussian variables. All integrals have values in `[0, ∞]`, and no moment is assumed.

## Main results

* `ProbabilityTheory.lintegral_iSup_sq_sum_le_of_measurePreserving_zsmul`: the factor is
  `2 (1 + log (2 d))` for laws that are invariant under changes of the signs of the vectors.
* `ProbabilityTheory.lintegral_iSup_sq_sum_pi_le`: the factor is `8 (1 + log (2 d))` for independent
  centered vectors.
* `ProbabilityTheory.lintegral_iSup_sum_le_and_sum_lintegral_iSup_le`: the strong variance
  `V = ∑ i, 𝔼 max_j x i j ^ 2` satisfies `Σ² ≤ V ≤ min(n, d) Σ²`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Theorem 11.2 and Section 11.2.
-/

public section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω κ ι : Type*} [MeasurableSpace Ω] [Fintype κ] [Fintype ι]

private theorem one_add_log_two_mul_card_nonneg : 0 ≤ 1 + log (2 * Fintype.card κ) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  have hd : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  linarith [log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Fintype.card κ)]

/-- The second moment of the largest coordinate of a sum of fixed vectors with random signs. -/
private theorem lintegral_iSup_sq_sum_rademacher_le (a : ι → κ → ℝ) :
    ∫⁻ ε : ι → ℝ, ⨆ j, ENNReal.ofReal ((∑ i, ε i * a i j) ^ 2)
        ∂Measure.pi (fun _ ↦ TauCeti.Probability.rademacherMeasure) ≤
      ENNReal.ofReal (2 * (1 + log (2 * Fintype.card κ))) *
        ⨆ j, ENNReal.ofReal (∑ i, a i j ^ 2) := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  set P := Measure.pi fun _ : ι ↦ TauCeti.Probability.rademacherMeasure
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = ⨆ j, ∑ i, a i j ^ 2 :=
    ⟨⟨_, Real.iSup_nonneg fun j ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i j)⟩, rfl⟩
  have hle (j : κ) : ∑ i, a i j ^ 2 ≤ c :=
    hc ▸ le_ciSup (f := fun j ↦ ∑ i, a i j ^ 2) (Set.finite_range _).bddAbove j
  have hX (j : κ) : HasSubgaussianMGF (fun ε : ι → ℝ ↦ ∑ i, ε i * a i j) c P := by
    have hind : iIndepFun (fun i (ε : ι → ℝ) ↦ a i j * ε i) P :=
      iIndepFun_pi (μ := fun _ : ι ↦ TauCeti.Probability.rademacherMeasure)
        (X := fun i (x : ℝ) ↦ a i j * x) fun i ↦ (measurable_const_mul _).aemeasurable
    have h1 := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ) fun i _ ↦
      (HasSubgaussianMGF.of_map (measurable_pi_apply i).aemeasurable (by
        rw [(measurePreserving_eval
          (fun _ : ι ↦ TauCeti.Probability.rademacherMeasure) i).map_eq]
        exact TauCeti.Probability.hasSubgaussianMGF_id_rademacherMeasure)).const_mul (a i j)
    simp only [mul_comm _ (a _ j)]
    refine ⟨h1.integrable_exp_mul, fun t ↦ (h1.mgf_le t).trans (exp_le_exp.2 ?_)⟩
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_trans (le_of_eq ?_) (hle j)) (sq_nonneg t)) zero_le_two
    rw [NNReal.coe_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (NNReal.coe_mul _ _).trans (mul_one _)
  refine (lintegral_iSup_sq_le_of_hasSubgaussianMGF hX).trans_eq ?_
  rw [mul_right_comm, ENNReal.ofReal_mul (mul_nonneg zero_le_two one_add_log_two_mul_card_nonneg),
    hc]
  rw [ENNReal.iSup_ofReal_of_bddAbove (Set.finite_range _).bddAbove]

/-- **Nemirovski's inequality for symmetric vectors.** Let `x i` be random vectors in `ℝ^d` whose
joint law does not change if some of the `x i` are replaced by `-x i`; for example, independent
vectors with symmetric laws. Then
`𝔼 ‖∑ i, x i‖∞ ^ 2 ≤ 2 (1 + log (2 d)) 𝔼 max_j ∑ i, x i j ^ 2`. -/
theorem lintegral_iSup_sq_sum_le_of_measurePreserving_zsmul {Q : Measure (ι → κ → ℝ)} [SFinite Q]
    (hQ : ∀ s : ι → ℤˣ, MeasurePreserving (fun x i ↦ (s i : ℤ) • x i) Q Q) :
    ∫⁻ x, ⨆ j, ENNReal.ofReal ((∑ i, x i j) ^ 2) ∂Q ≤
      ENNReal.ofReal (2 * (1 + log (2 * Fintype.card κ))) *
        ∫⁻ x, ⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2) ∂Q := by
  refine lintegral_le_mul_lintegral_of_measurePreserving_zsmul hQ (by fun_prop)
    ENNReal.ofReal_ne_top (ae_of_all _ fun x ↦ ?_)
  simpa only [Pi.smul_apply, smul_eq_mul] using lintegral_iSup_sq_sum_rademacher_le x

variable (μ : ι → Measure (κ → ℝ)) [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype κ] in
/-- Jensen's inequality for a sum of independent centered variables. -/
private theorem ofReal_sq_sum_le_lintegral {j : κ} (hL : ∀ i, MemLp (fun y ↦ y j) 2 (μ i))
    (h0 : ∀ i, ∫ y, y j ∂μ i = 0) (x : ι → κ → ℝ) :
    ENNReal.ofReal ((∑ i, x i j) ^ 2) ≤
      ∫⁻ w, ENNReal.ofReal ((∑ i, (x i j - w i j)) ^ 2) ∂Measure.pi μ := by
  have hw (i : ι) : Integrable (fun w : ι → κ → ℝ ↦ w i j) (Measure.pi μ) :=
    ((hL i).comp_measurePreserving (measurePreserving_eval μ i)).integrable one_le_two
  have h := enorm_pow_le_lintegral_enorm_sub_pow (integrable_finsetSum Finset.univ fun i _ ↦ hw i)
    (by
      rw [integral_finsetSum _ fun i _ ↦ hw i]
      exact Finset.sum_eq_zero fun i _ ↦ (integral_comp_eval (μ := μ) (i := i) (f := fun y ↦ y j)
        (hL i).aestronglyMeasurable).trans (h0 i)) (∑ i, x i j) two_ne_zero
  simpa only [← Finset.sum_sub_distrib, Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] using h

omit [Fintype κ] in
/-- If the weak variance is finite, then all coordinates are square integrable. -/
private theorem memLp_two_eval_of_lintegral_iSup_ne_top
    (h : ∫⁻ x, ⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2) ∂Measure.pi μ ≠ ∞) (i : ι) (j : κ) :
    MemLp (fun y : κ → ℝ ↦ y j) 2 (μ i) := by
  refine (memLp_two_iff_integrable_sq (measurable_pi_apply j).aestronglyMeasurable).2
    ⟨((measurable_pi_apply j).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← (measurePreserving_eval μ i).lintegral_comp (by fun_prop)]
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (lt_top_iff_ne_top.2 h)
  exact (ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun i ↦ x i j ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))).trans
      (le_iSup (fun j ↦ ENNReal.ofReal (∑ i, x i j ^ 2)) j)

omit [Fintype κ] in
private theorem iSup_ofReal_sum_sub_sq_le (x w : ι → κ → ℝ) :
    ⨆ j, ENNReal.ofReal (∑ i, (x - w) i j ^ 2) ≤
      2 * (⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2)) + 2 * ⨆ j, ENNReal.ofReal (∑ i, w i j ^ 2) := by
  refine iSup_le fun j ↦ le_trans ?_ (add_le_add
    (mul_le_mul_right (le_iSup (fun j ↦ ENNReal.ofReal (∑ i, x i j ^ 2)) j) 2)
    (mul_le_mul_right (le_iSup (fun j ↦ ENNReal.ofReal (∑ i, w i j ^ 2)) j) 2))
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    simp only [Pi.sub_apply]; linarith [sq_nonneg (x i j + w i j)]

/-- **Nemirovski's inequality for centered vectors.** For independent centered random vectors `x i`
in `ℝ^d`, `𝔼 ‖∑ i, x i‖∞ ^ 2 ≤ 8 (1 + log (2 d)) 𝔼 max_j ∑ i, x i j ^ 2`. -/
theorem lintegral_iSup_sq_sum_pi_le (h0 : ∀ i j, ∫ y, y j ∂μ i = 0) :
    ∫⁻ x, ⨆ j, ENNReal.ofReal ((∑ i, x i j) ^ 2) ∂Measure.pi μ ≤
      ENNReal.ofReal (8 * (1 + log (2 * Fintype.card κ))) *
        ∫⁻ x, ⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2) ∂Measure.pi μ := by
  set P := Measure.pi μ
  set S : (ι → κ → ℝ) → ℝ≥0∞ := fun x ↦ ⨆ j, ENNReal.ofReal (∑ i, x i j ^ 2)
  set C := ENNReal.ofReal (2 * (1 + log (2 * Fintype.card κ)))
  have hSm : Measurable S := by fun_prop
  have hC : ENNReal.ofReal (8 * (1 + log (2 * Fintype.card κ))) = C * 4 := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul' zero_le_four]
    ring_nf
  rw [hC]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  rcases eq_or_ne (∫⁻ x, S x ∂P) ∞ with htop | htop
  · have hC0 : C ≠ 0 := by
      have hd : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
      have := log_nonneg (by linarith : (1 : ℝ) ≤ 2 * Fintype.card κ)
      exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
    rw [htop, ENNReal.mul_top (mul_ne_zero hC0 four_ne_zero)]
    exact le_top
  have hL (i : ι) (j : κ) := memLp_two_eval_of_lintegral_iSup_ne_top μ htop i j
  rw [mul_comm C]
  refine lintegral_pi_le_mul_lintegral_of_forall_rademacher μ (by fun_prop) hSm
    ENNReal.ofReal_ne_top (ae_of_all _ fun x ↦ ?_)
    (ae_of_all _ fun p ↦ iSup_ofReal_sum_sub_sq_le p.1 p.2) (ae_of_all _ fun p ↦ ?_)
  · exact iSup_le fun j ↦ (ofReal_sq_sum_le_lintegral μ (hL · j) (h0 · j) x).trans
      (lintegral_mono fun w ↦ le_iSup (fun j ↦ ENNReal.ofReal ((∑ i, (x - w) i j) ^ 2)) j)
  · simpa only [Pi.smul_apply, smul_eq_mul] using lintegral_iSup_sq_sum_rademacher_le (p.1 - p.2)

/-- **The strong and the weak variance**: `Σ² ≤ V ≤ n Σ²` and `V ≤ d Σ²`, where
`Σ² = 𝔼 max_j ∑ i, g j i` and `V = ∑ i, 𝔼 max_j g j i`, for `n` indices `i` and `d` indices `j`. -/
theorem lintegral_iSup_sum_le_and_sum_lintegral_iSup_le {P : Measure Ω} {g : κ → ι → Ω → ℝ≥0∞}
    (hg : ∀ j i, Measurable (g j i)) :
    ∫⁻ ω, ⨆ j, ∑ i, g j i ω ∂P ≤ ∑ i, ∫⁻ ω, ⨆ j, g j i ω ∂P ∧
      ∑ i, ∫⁻ ω, ⨆ j, g j i ω ∂P ≤
        (min (Fintype.card ι) (Fintype.card κ) : ℕ) * ∫⁻ ω, ⨆ j, ∑ i, g j i ω ∂P := by
  have h1 : ∑ i, ∫⁻ ω, ⨆ j, g j i ω ∂P = ∫⁻ ω, ∑ i, ⨆ j, g j i ω ∂P :=
    (lintegral_finsetSum _ fun i _ ↦ .iSup fun j ↦ hg j i).symm
  refine ⟨h1 ▸ lintegral_mono fun ω ↦ iSup_le fun j ↦ Finset.sum_le_sum fun i _ ↦
    le_iSup (fun j ↦ g j i ω) j, ?_⟩
  rw [h1, ← lintegral_const_mul _ (.iSup fun j ↦ Finset.measurable_fun_sum _ fun i _ ↦ hg j i)]
  refine lintegral_mono fun ω ↦ ?_
  have hi : ∑ i, ⨆ j, g j i ω ≤ Fintype.card ι * ⨆ j, ∑ i, g j i ω :=
    (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ iSup_mono fun j ↦
      Finset.single_le_sum (f := fun i ↦ g j i ω) (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans_eq
        (by rw [nsmul_eq_mul, Finset.card_univ])
  have hj : ∑ i, ⨆ j, g j i ω ≤ Fintype.card κ * ⨆ j, ∑ i, g j i ω := calc
    ∑ i, ⨆ j, g j i ω ≤ ∑ i, ∑ j, g j i ω := Finset.sum_le_sum fun i _ ↦ iSup_le fun j ↦
        Finset.single_le_sum (f := fun j ↦ g j i ω) (fun _ _ ↦ zero_le) (Finset.mem_univ j)
    _ = ∑ j, ∑ i, g j i ω := Finset.sum_comm
    _ ≤ _ := (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ le_iSup (fun j ↦ ∑ i, g j i ω) j).trans_eq
        (by rw [nsmul_eq_mul, Finset.card_univ])
  rcases min_choice (Fintype.card ι) (Fintype.card κ) with h | h <;> rwa [h]

end ProbabilityTheory
