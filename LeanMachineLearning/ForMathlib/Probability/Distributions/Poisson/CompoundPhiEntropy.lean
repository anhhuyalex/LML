/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Basic
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.PhiEntropy.Product
import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
import Mathlib.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ContinuousOn
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# `Φ`-Sobolev inequalities for compound Poisson laws

Let `Φ` be a convex function with a jointly convex Bregman divergence `D_Φ`, and let `X` have the
compound Poisson law with rate `r` and jump law `μ`, in a commutative monoid. If `f` has values in a
compact subset of the interior of the domain of `Φ`, then the `Φ`-entropy of `f(X)` is at most
`r 𝔼 D_Φ(f(X + Y), f(X))`, where the jump `Y` with the law `μ` is independent of `X`.

For `Φ x = ‖x‖ ^ 2` this is the Poincaré inequality, and for `Φ x = x * log x` it is the modified
logarithmic Sobolev inequality of L. Wu.

The proof writes `X` as a sum of `n` independent variables with the rate `r / n`. The `Φ`-entropy is
subadditive, so it is enough to consider a small rate `t`. Then there is at most one jump, up to an
event of probability `O(t²)`, and the `Φ`-entropy is at most the mean divergence to the value
`f 0`.

## Main results

* `ProbabilityTheory.compoundPoissonMeasure_dirac_one`: the Poisson law as a compound Poisson law.
* `HasJointlyConvexBregman.phiEntropy_conv_le`: subadditivity of the `Φ`-entropy for a function of a
  sum of two independent variables.
* `HasJointlyConvexBregman.ofReal_phiEntropy_compoundPoissonMeasure_le`: the inequality.

## References

* L. Wu, *A new modified logarithmic Sobolev inequality for Poisson point processes and several
  applications*, Probability Theory and Related Fields 118 (2000), 427–438.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Section 6.10, for the approximation by rare events.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology TauCeti TauCeti.Probability
open scoped NNReal ENNReal MeasureTheory

variable {E V : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E]
  {μ : Measure E} [IsProbabilityMeasure μ]

/-- The Poisson law is the compound Poisson law with jumps of size one. -/
theorem ProbabilityTheory.compoundPoissonMeasure_dirac_one (r : ℝ≥0) :
    compoundPoissonMeasure r (.dirac 1) = poissonMeasure r := by
  simp [compoundPoissonMeasure_dirac]

/-- A function that vanishes at `0` has a mean of order `t` under a compound Poisson law with a
small rate `t`. -/
private theorem lintegral_compoundPoissonMeasure_le {F : E → ℝ≥0∞} (hF : Measurable F)
    (hF0 : F 0 = 0) {C : ℝ≥0∞} (hC : ∀ x, F x ≤ C) (t : ℝ≥0) :
    ∫⁻ x, F x ∂compoundPoissonMeasure t μ ≤ t * (∫⁻ x, F x ∂μ + C * t) := by
  have hn (n : ℕ) : ∫⁻ x, F x ∂μ.convolutionPower n ≤
      n * (∫⁻ x, F x ∂μ + C * (n - 1 : ℕ)) := by
    rcases n with _ | _ | n
    · simp [lintegral_dirac' _ hF, hF0]
    · simp
    · refine (lintegral_mono hC).trans ?_
      rw [lintegral_const, measure_univ, mul_one, Nat.add_sub_cancel]
      calc C ≤ 1 * (C * (n + 1 : ℕ)) := by
            rw [one_mul]
            exact le_mul_of_one_le_right' (by exact_mod_cast n.succ_pos)
        _ ≤ _ := mul_le_mul' (by exact_mod_cast (n + 1).succ_pos) le_add_self
  have h1 : ∫⁻ n, (n : ℝ≥0∞) ∂poissonMeasure t = t := by
    simpa only [mul_one, lintegral_const, measure_univ] using
      lintegral_mul_poissonMeasure t fun _ ↦ 1
  rw [lintegral_compoundPoissonMeasure]
  refine (lintegral_mono hn).trans_eq ?_
  rw [lintegral_mul_poissonMeasure]
  simp only [Nat.add_sub_cancel]
  rw [lintegral_add_left .of_discrete, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ .of_discrete, h1]

omit [MeasurableAdd₂ E] [IsProbabilityMeasure μ] in
/-- The value at `0` is at most the mean under a compound Poisson law with a small rate `t`, up to
an error of order `t`. -/
private theorem apply_zero_le_lintegral_compoundPoissonMeasure_add {G : E → ℝ≥0∞}
    (hG : Measurable G) {C : ℝ≥0∞} (hC : ∀ x, G x ≤ C) (t : ℝ≥0) :
    G 0 ≤ ∫⁻ x, G x ∂compoundPoissonMeasure t μ + C * t := by
  have hn (n : ℕ) : G 0 ≤ ∫⁻ x, G x ∂μ.convolutionPower n + C * n := by
    rcases n with _ | n
    · simp [lintegral_dirac' _ hG]
    · exact ((hC 0).trans (le_mul_of_one_le_right' (by exact_mod_cast n.succ_pos))).trans
        le_add_self
  have h1 : ∫⁻ n, (n : ℝ≥0∞) ∂poissonMeasure t = t := by
    simpa only [mul_one, lintegral_const, measure_univ] using
      lintegral_mul_poissonMeasure t fun _ ↦ 1
  calc G 0 = ∫⁻ _, G 0 ∂poissonMeasure t := by simp
    _ ≤ ∫⁻ n, (∫⁻ x, G x ∂μ.convolutionPower n + C * n) ∂poissonMeasure t := lintegral_mono hn
    _ = _ := by
      rw [lintegral_add_left .of_discrete, lintegral_const_mul _ .of_discrete, h1,
        lintegral_compoundPoissonMeasure]

namespace HasJointlyConvexBregman

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {Φ : V → ℝ} {s K : Set V}
  {f : E → V}

omit [IsProbabilityMeasure μ] in
/-- **Subadditivity of the `Φ`-entropy for a function of a sum** of two independent variables. -/
theorem phiEntropy_conv_le (h : HasJointlyConvexBregman Φ s) {ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hf : Integrable f (μ ∗ ν))
    (hfs : ∀ᵐ x ∂μ ∗ ν, f x ∈ s) (hΦf : Integrable (fun x ↦ Φ (f x)) (μ ∗ ν)) :
    phiEntropy Φ (μ ∗ ν) f ≤ ∫ x, phiEntropy Φ ν (fun y ↦ f (x + y)) ∂μ +
      ∫ y, phiEntropy Φ μ (fun x ↦ f (x + y)) ∂ν := by
  have ha : AEMeasurable (fun p : E × E ↦ p.1 + p.2) (μ.prod ν) := measurable_add.aemeasurable
  have h1 : phiEntropy Φ (μ ∗ ν) f = phiEntropy Φ (μ.prod ν) fun p ↦ f (p.1 + p.2) := by
    simp only [phiEntropy_def]
    rw [Measure.conv, integral_map ha hf.1, integral_map ha hΦf.1]
  rw [h1]
  exact h.phiEntropy_prod_le (f := fun p ↦ f (p.1 + p.2)) (hf.comp_aemeasurable ha)
    (ae_of_ae_map ha hfs) (hΦf.comp_aemeasurable ha)

omit [AddCommMonoid E] [MeasurableAdd₂ E] [IsProbabilityMeasure μ] [CompleteSpace V] in
private theorem integrable_and_integrable_comp (h : HasJointlyConvexBregman Φ s)
    (hf : StronglyMeasurable f) (hK : IsCompact K) (hKs : K ⊆ interior s) (hfK : ∀ x, f x ∈ K)
    (ν : Measure E) [IsFiniteMeasure ν] :
    Integrable f ν ∧ Integrable (fun x ↦ Φ (f x)) ν := by
  have hc := h.continuousOn.mono (hKs.trans interior_subset)
  exact ⟨continuousOn_id.integrable_comp_of_isCompact hK hf.aestronglyMeasurable (ae_of_all _ hfK),
    hc.integrable_comp_of_isCompact hK hf.aestronglyMeasurable (ae_of_all _ hfK)⟩

omit [AddCommMonoid E] [MeasurableAdd₂ E] [CompleteSpace V] in
private theorem measurable_ofReal_bregmanDiv (h : HasJointlyConvexBregman Φ s)
    (hf : StronglyMeasurable f) (hfs : ∀ x, f x ∈ interior s) :
    Measurable fun p : E × E ↦ ENNReal.ofReal (bregmanDiv Φ (f p.1) (f p.2)) :=
  (h.continuousOn_bregmanDiv.comp_stronglyMeasurable
    ((hf.comp_measurable measurable_fst).prodMk (hf.comp_measurable measurable_snd))
    fun _ ↦ ⟨interior_subset (hfs _), hfs _⟩).measurable.ennreal_ofReal

/-- The inequality with an error of the second order in the rate. -/
private theorem ofReal_phiEntropy_compoundPoissonMeasure_le_add (h : HasJointlyConvexBregman Φ s)
    (hf : StronglyMeasurable f) (hK : IsCompact K) (hKs : K ⊆ interior s) (hfK : ∀ x, f x ∈ K)
    {C : ℝ≥0∞} (hC : ∀ x y, ENNReal.ofReal (bregmanDiv Φ (f x) (f y)) ≤ C) (t : ℝ≥0) :
    ENNReal.ofReal (phiEntropy Φ (compoundPoissonMeasure t μ) f) ≤
      t * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (bregmanDiv Φ (f (x + y)) (f x)) ∂μ
        ∂compoundPoissonMeasure t μ + t * (2 * C * t) := by
  have hm := h.measurable_ofReal_bregmanDiv hf fun x ↦ hKs (hfK x)
  obtain ⟨h1, h2⟩ := h.integrable_and_integrable_comp hf hK hKs hfK (compoundPoissonMeasure t μ)
  have hG : Measurable fun x ↦ ∫⁻ y, ENNReal.ofReal (bregmanDiv Φ (f (x + y)) (f x)) ∂μ :=
    (hm.comp (measurable_add.prodMk measurable_fst)).lintegral_prod_right'
  calc ENNReal.ofReal (phiEntropy Φ (compoundPoissonMeasure t μ) f)
      ≤ ENNReal.ofReal (∫ x, bregmanDiv Φ (f x) (f 0) ∂compoundPoissonMeasure t μ) :=
        ENNReal.ofReal_le_ofReal (phiEntropy_le_integral_bregmanDiv h.convexOn h1 h2
          (h.convexOn.1.integral_mem h.isClosed (ae_of_all _ fun x ↦ interior_subset (hKs (hfK x)))
            h1) (interior_subset (hKs (hfK 0))) (h.differentiableAt (hKs (hfK 0))))
    _ ≤ ∫⁻ x, ENNReal.ofReal (bregmanDiv Φ (f x) (f 0)) ∂compoundPoissonMeasure t μ :=
        TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal
    _ ≤ t * (∫⁻ x, ENNReal.ofReal (bregmanDiv Φ (f x) (f 0)) ∂μ + C * t) :=
        lintegral_compoundPoissonMeasure_le (hm.comp measurable_prodMk_right) (by simp)
          (fun x ↦ hC _ _) t
    _ ≤ t * (∫⁻ x, ∫⁻ y, ENNReal.ofReal (bregmanDiv Φ (f (x + y)) (f x)) ∂μ
          ∂compoundPoissonMeasure t μ + C * t + C * t) := by
        gcongr
        simpa only [zero_add] using apply_zero_le_lintegral_compoundPoissonMeasure_add (μ := μ) hG
          (fun x ↦ (lintegral_mono fun y ↦ hC _ _).trans_eq (by simp)) t
    _ = _ := by ring

/-- The inequality with an error term for a multiple of the rate. -/
private theorem ofReal_phiEntropy_compoundPoissonMeasure_nsmul_le (h : HasJointlyConvexBregman Φ s)
    (hf : StronglyMeasurable f) (hK : IsCompact K) (hKs : K ⊆ interior s) (hfK : ∀ x, f x ∈ K)
    {C : ℝ≥0∞} (hC : ∀ x y, ENNReal.ofReal (bregmanDiv Φ (f x) (f y)) ≤ C) (t : ℝ≥0) (n : ℕ) :
    ENNReal.ofReal (phiEntropy Φ (compoundPoissonMeasure (n • t) μ) f) ≤
      (n • t : ℝ≥0) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (bregmanDiv Φ (f (x + y)) (f x)) ∂μ
        ∂compoundPoissonMeasure (n • t) μ + n * (t * (2 * C * t)) := by
  induction n generalizing f with
  | zero => simp [phiEntropy_def, integral_dirac' _ _ hf,
      integral_dirac' _ _ ((h.continuousOn.mono (hKs.trans interior_subset)).comp_stronglyMeasurable
        hf hfK)]
  | succ n ih =>
    set ρ := compoundPoissonMeasure (n • t) μ
    set ν := compoundPoissonMeasure t μ
    have hm := h.measurable_ofReal_bregmanDiv hf fun x ↦ hKs (hfK x)
    have hG : Measurable fun x ↦ ∫⁻ y, ENNReal.ofReal (bregmanDiv Φ (f (x + y)) (f x)) ∂μ :=
      (hm.comp (measurable_add.prodMk measurable_fst)).lintegral_prod_right'
    have hl (x : E) : StronglyMeasurable fun y ↦ f (x + y) := hf.comp_measurable (by fun_prop)
    have hr (y : E) : StronglyMeasurable fun x ↦ f (x + y) := hf.comp_measurable (by fun_prop)
    have hconv : compoundPoissonMeasure ((n + 1) • t) μ = ρ ∗ ν := by
      rw [compoundPoissonMeasure_conv_compoundPoissonMeasure, succ_nsmul]
    obtain ⟨h1, h2⟩ := h.integrable_and_integrable_comp hf hK hKs hfK (ρ ∗ ν)
    rw [hconv]
    refine (ENNReal.ofReal_le_ofReal (h.phiEntropy_conv_le h1
      (ae_of_all _ fun x ↦ interior_subset (hKs (hfK x))) h2)).trans
      (ENNReal.ofReal_add_le.trans ?_)
    refine (add_le_add
      ((TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal).trans (lintegral_mono fun x ↦
        h.ofReal_phiEntropy_compoundPoissonMeasure_le_add (hl x) hK hKs (fun y ↦ hfK _)
          (fun _ _ ↦ hC _ _) t))
      ((TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal).trans (lintegral_mono fun y ↦
        ih (hr y) (fun x ↦ hfK _) fun _ _ ↦ hC _ _))).trans_eq ?_
    set B : E → ℝ≥0∞ := fun x ↦ ∫⁻ y, ENNReal.ofReal (bregmanDiv Φ (f (x + y)) (f x)) ∂μ
    have hB1 (x : E) : Measurable fun y ↦ B (x + y) := hG.comp (by fun_prop)
    have hB2 : Measurable fun p : E × E ↦ B (p.1 + p.2) := hG.comp measurable_add
    have hc : ∫⁻ y, ∫⁻ x, B (x + y) ∂ρ ∂ν = ∫⁻ x, B x ∂(ρ ∗ ν) := by
      rw [Measure.lintegral_conv hG]
      exact lintegral_lintegral_swap (hB2.comp measurable_swap).aemeasurable
    have e1 (x y z : E) : x + (y + z) = x + y + z := (add_assoc x y z).symm
    have e2 (x y z : E) : x + z + y = x + y + z := add_right_comm x z y
    have h3 : ∀ x y, ∫⁻ z, ENNReal.ofReal (bregmanDiv Φ (f (x + (y + z))) (f (x + y))) ∂μ =
        B (x + y) := fun x y ↦ by simp only [e1, B]
    have h4 : ∀ y x, ∫⁻ z, ENNReal.ofReal (bregmanDiv Φ (f (x + z + y)) (f (x + y))) ∂μ =
        B (x + y) := fun y x ↦ by simp only [e2 x y, B]
    simp only [h3, h4]
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
      lintegral_const_mul _ hB2.lintegral_prod_right',
      lintegral_const_mul _ hB2.lintegral_prod_left', hc]
    rw [← Measure.lintegral_conv hG]
    simp only [lintegral_const, measure_univ, mul_one, succ_nsmul, ENNReal.coe_add,
      Nat.cast_add_one]
    ring

/-- **The `Φ`-Sobolev inequality for compound Poisson laws.** Let `X` have the compound Poisson law
with rate `r` and jump law `μ`, and let `f` have values in a compact subset of the interior of the
domain of `Φ`. Then the `Φ`-entropy of `f(X)` is at most `r 𝔼 D_Φ(f(X + Y), f(X))`, where `Y` has
the law `μ` and is independent of `X`. -/
theorem ofReal_phiEntropy_compoundPoissonMeasure_le (h : HasJointlyConvexBregman Φ s)
    (hf : StronglyMeasurable f) (hK : IsCompact K) (hKs : K ⊆ interior s) (hfK : ∀ x, f x ∈ K)
    (r : ℝ≥0) :
    ENNReal.ofReal (phiEntropy Φ (compoundPoissonMeasure r μ) f) ≤
      r * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (bregmanDiv Φ (f (x + y)) (f x)) ∂μ
        ∂compoundPoissonMeasure r μ := by
  obtain ⟨C, hC⟩ := (hK.prod hK).exists_bound_of_continuousOn
    (h.continuousOn_bregmanDiv.mono (Set.prod_mono (hKs.trans interior_subset) hKs))
  have hn (n : ℕ) : ENNReal.ofReal (phiEntropy Φ (compoundPoissonMeasure r μ) f) ≤
      r * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (bregmanDiv Φ (f (x + y)) (f x)) ∂μ
        ∂compoundPoissonMeasure r μ + ENNReal.ofReal (2 * C * r ^ 2 / (n + 1)) := by
    have hr : (n + 1) • (r / (n + 1)) = r := by
      rw [nsmul_eq_mul, Nat.cast_add_one, mul_div_cancel₀ _ n.cast_add_one_ne_zero]
    have key := h.ofReal_phiEntropy_compoundPoissonMeasure_nsmul_le (μ := μ) hf hK hKs hfK
      (C := ENNReal.ofReal C) (fun x y ↦ ENNReal.ofReal_le_ofReal
        ((le_abs_self _).trans (hC (f x, f y) ⟨hfK x, hfK y⟩))) (r / (n + 1)) (n + 1)
    rw [hr] at key
    refine key.trans_eq (congrArg _ ?_)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (f 0, f 0) ⟨hfK 0, hfK 0⟩)
    have ht : ((r / (n + 1) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (r / (n + 1)) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      push_cast
      rfl
    rw [ht, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_natCast (n + 1),
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (2 * C * r ^ 2 / (n + 1))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 2 * C * (r : ℝ) ^ 2)).div_atTop
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa using ENNReal.tendsto_ofReal h
  have h1 := h0.const_add (r * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (bregmanDiv Φ (f (x + y)) (f x)) ∂μ
    ∂compoundPoissonMeasure r μ)
  rw [add_zero] at h1
  exact ge_of_tendsto' h1 hn

end HasJointlyConvexBregman
