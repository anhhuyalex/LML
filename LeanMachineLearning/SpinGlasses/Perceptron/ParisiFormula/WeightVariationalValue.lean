/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.RecursionDominatedConvergence
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MonotonePathFormula
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Tail.HazardLipschitz
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.IntegrableRecursion

/-!
# The variational value of the Ising perceptron for a weight with zeros

The variational value `perceptronParisiValue f α` belongs to the weight `exp f` of one pattern. Here
the weight is a measurable function `w ≥ 0` that may be zero, for example the indicator function of
a set `C`, which stands for the constraint that all fields lie in `C`. The activation `log w` is
`-∞` at the zeros of `w`, so it is not a real function. But the last level of the Parisi recursion
takes `f` to `x ↦ log 𝔼 exp f(x + √(T - q k) G)`, and `log 𝔼 w(x + √(T - q k) G)` is a real number
if `q k < T` and `w` is positive on a half-line.

The value is an infimum in `[-∞, ∞]`. For a weight `1_[τ, ∞) ≤ w ≤ 1` it is the limit of the values
for any weights `w ≤ w i ≤ 1` that converge pointwise to `w`.

## Main declarations

* `SpinGlasses.stepPathWeightRecursion`, `SpinGlasses.perceptronWeightParisiValue`: the value of a
  path and the variational value for the weight `w`.
* `SpinGlasses.perceptronWeightParisiValue_exp`: for `w = exp f` it is the variational value of `f`.
* `SpinGlasses.tendsto_perceptronWeightParisiValue`: convergence for weights above `w`.
* `SpinGlasses.perceptronWeightParisiValue_le`: the annealed bound `α log 𝔼 w(G)`.
* `SpinGlasses.mul_perceptronWeightParisiValue_le`: the value lies above its chords from `0`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 2.
* D. Fu, Y. Sohn, *Parisi formula for Ising and spherical perceptrons*, 2026,
  Theorem 1.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

/-- **The value of the recursion of a step path** for the weight `w` and the total variance `T`: the
recursion with the `k` levels of the path, started from `x ↦ log 𝔼 w(x + √(T - q k) G)`. -/
noncomputable def stepPathWeightRecursion (w : ℝ → ℝ) (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) : ℝ :=
  parisiRecursion (fun x => Real.log (∫ y, w (x + √(T - q k) * y) ∂gaussianReal 0 1)) k ζ
    (fun p => √(q (p + 1) - q p)) 0

/-- **The variational value** of the Ising perceptron for the weight `w`: the infimum in `[-∞, ∞]`,
over the step paths `q` with values in `[0, 1)`, of `α V(q) + S(q)`, where `V` is the value of the
recursion for `w` and `S` is the Ising entropy. -/
noncomputable def perceptronWeightParisiValue (w : ℝ → ℝ) (α : ℝ) : EReal :=
  ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k < 1),
    ((α * stepPathWeightRecursion w 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)

variable {f w v : ℝ → ℝ} {α T τ : ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

theorem stepPathWeightRecursion_def (w : ℝ → ℝ) (T : ℝ) (k : ℕ) (ζ q : ℕ → ℝ) :
    stepPathWeightRecursion w T k ζ q = parisiRecursion
      (fun x => Real.log (∫ y, w (x + √(T - q k) * y) ∂gaussianReal 0 1)) k ζ
        (fun p => √(q (p + 1) - q p)) 0 := rfl

theorem perceptronWeightParisiValue_def (w : ℝ → ℝ) (α : ℝ) : perceptronWeightParisiValue w α =
    ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k < 1),
      ((α * stepPathWeightRecursion w 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := rfl

/-- For the weight `exp f` the value of a path is the value for the activation `f`. -/
theorem stepPathWeightRecursion_exp (f : ℝ → ℝ) (T : ℝ) (h : IsStepPath k ζ q) :
    stepPathWeightRecursion (fun y => Real.exp (f y)) T k ζ q = stepPathRecursion f T k ζ q :=
  (stepPathRecursion_eq_parisiRecursion f T h).symm

/-- **For the weight `exp f` the variational value is that of the activation `f`.** -/
theorem perceptronWeightParisiValue_exp (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hα : 0 ≤ α) :
    perceptronWeightParisiValue (fun y => Real.exp (f y)) α = perceptronParisiValue f α := by
  have hi := integrable_and_integrable_exp_of_isBigO hf hO
  rw [coe_perceptronParisiValue hf hO hα, ← iInf_isStepPath_lt_one_eq hf hi.1 hi.2,
    perceptronWeightParisiValue_def]
  exact iInf_congr fun k => iInf_congr fun ζ => iInf_congr fun q => iInf_congr fun h => by
    rw [stepPathWeightRecursion_exp f 1 h]

/-! ### Weights between the indicator function of a half-line and one -/

/-- A Gaussian average of the indicator function of `[τ, ∞)`. -/
private theorem integral_indicator_Ici_comp {c : ℝ} (hc : 0 < c) (τ x : ℝ) :
    ∫ y, (Ici τ).indicator 1 (x + c * y) ∂gaussianReal 0 1 =
      cdf (gaussianReal 0 1) (c⁻¹ * x + -(c⁻¹ * τ)) := by
  have e (y : ℝ) : (Ici τ).indicator (1 : ℝ → ℝ) (x + c * y) =
      (Ici (-(c⁻¹ * x + -(c⁻¹ * τ)))).indicator 1 y := by
    refine congrArg (fun p : Prop => @ite ℝ p (Classical.dec p) 1 0) (propext ?_)
    rw [mem_Ici, mem_Ici, ← sub_le_iff_le_add', ← inv_mul_le_iff₀ hc]
    ring_nf
  simp only [e]
  rw [integral_indicator_one measurableSet_Ici, measureReal_gaussianReal_Ici_neg]

/-- The Gaussian averages of a weight `1_[τ, ∞) ≤ w ≤ 1` are between those of the bounds. -/
private theorem integral_weight_mem_Icc (hw : Measurable w) (hτ : (Ici τ).indicator 1 ≤ w)
    (hw1 : w ≤ 1) {c : ℝ} (hc : 0 < c) (x : ℝ) : ∫ y, w (x + c * y) ∂gaussianReal 0 1 ∈
      Icc (cdf (gaussianReal 0 1) (c⁻¹ * x + -(c⁻¹ * τ))) 1 := by
  have h0 (y : ℝ) : 0 ≤ w y := (indicator_nonneg (fun _ _ => zero_le_one) y).trans (hτ y)
  have hi : Integrable (fun y => w (x + c * y)) (gaussianReal 0 1) :=
    .of_bound (hw.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (h0 _)]; exact hw1 _)
  constructor
  · rw [← integral_indicator_Ici_comp hc]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
      hi (ae_of_all _ fun y => hτ _)
  · exact (integral_mono hi (integrable_const 1) fun y => hw1 _).trans_eq (by simp)

/-- The function that starts the recursion for a weight is measurable. -/
private theorem measurable_log_integral_weight (hw : Measurable w) (c : ℝ) :
    Measurable fun x => Real.log (∫ y, w (x + c * y) ∂gaussianReal 0 1) :=
  ((hw.comp (by fun_prop : Measurable fun z : ℝ × ℝ => z.1 + c * z.2)
    ).stronglyMeasurable.integral_prod_right').measurable.log

/-- The lower bound of the starting functions is integrable for the Gaussian law of the levels of
the recursion. -/
private theorem integrable_log_cdf_levels (c τ s : ℝ) : Integrable (fun y => Real.log
    (cdf (gaussianReal 0 1) (c⁻¹ * (0 + s * y) + -(c⁻¹ * τ)))) (gaussianReal 0 1) := by
  simpa only [zero_add, ← mul_assoc] using integrable_log_cdf_affine_gaussianReal (c⁻¹ * s) _

/-- **Convergence of the value of a path.** If the weights `1_[τ, ∞) ≤ w i ≤ 1` converge pointwise
to `v`, then the values of a path with `q k < T` converge to the value for `v`. -/
theorem tendsto_stepPathWeightRecursion {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {w : ι → ℝ → ℝ} (hw : ∀ i, Measurable (w i)) (hτ : ∀ i, (Ici τ).indicator 1 ≤ w i)
    (hw1 : ∀ i, w i ≤ 1) (hv : Measurable v) (hvτ : (Ici τ).indicator 1 ≤ v) (hv1 : v ≤ 1)
    (hlim : ∀ y, Tendsto (fun i => w i y) l (𝓝 (v y))) (h : IsStepPath k ζ q) (hT : q k < T) :
    Tendsto (fun i => stepPathWeightRecursion (w i) T k ζ q) l
      (𝓝 (stepPathWeightRecursion v T k ζ q)) := by
  have hc := Real.sqrt_pos.2 (sub_pos.2 hT)
  have hpos (x : ℝ) := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x
  have hmono := monotone_cdf (gaussianReal 0 1)
  refine tendsto_parisiRecursion_of_dominated (g := fun _ => 0)
    (h := fun x => Real.log (cdf (gaussianReal 0 1) ((√(T - q k))⁻¹ * x + -((√(T - q k))⁻¹ * τ))))
    (fun i => measurable_log_integral_weight (hw i) _) (measurable_log_integral_weight hv _)
    measurable_const (hmono.measurable.comp (by fun_prop)).log
    (fun i x => Real.log_le_log (hpos _) (integral_weight_mem_Icc (hw i) (hτ i) (hw1 i) hc x).1)
    (fun i x => ?_) (fun x => ?_) _ (fun p hp => h.weight_mem_Icc p (hp.trans k.lt_succ_self))
    (integrable_log_cdf_levels _ _ _) (integrable_const _) (integrable_const _)
  · have h1 := integral_weight_mem_Icc (hw i) (hτ i) (hw1 i) hc x
    exact Real.log_nonpos ((hpos _).le.trans h1.1) h1.2
  · refine Tendsto.log ?_ ((hpos _).trans_le (integral_weight_mem_Icc hv hvτ hv1 hc x).1).ne'
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (.of_forall fun i => ((hw i).comp (by fun_prop)).aestronglyMeasurable)
      (.of_forall fun i => ae_of_all _ fun y => ?_) (integrable_const _)
      (ae_of_all _ fun y => hlim _)
    rw [Real.norm_of_nonneg ((indicator_nonneg (fun _ _ => zero_le_one) _).trans (hτ i _))]
    exact hw1 i _

/-- The value of a path is nondecreasing in the weight. -/
theorem stepPathWeightRecursion_mono (hv : Measurable v) (hvτ : (Ici τ).indicator 1 ≤ v)
    (hw : Measurable w) (hw1 : w ≤ 1) (hvw : v ≤ w) (h : IsStepPath k ζ q) (hT : q k < T) :
    stepPathWeightRecursion v T k ζ q ≤ stepPathWeightRecursion w T k ζ q := by
  have hc := Real.sqrt_pos.2 (sub_pos.2 hT)
  have hpos (x : ℝ) := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x
  have hv' := integral_weight_mem_Icc hv hvτ (hvw.trans hw1) hc
  have hw' := integral_weight_mem_Icc hw (hvτ.trans hvw) hw1 hc
  have hi {u : ℝ → ℝ} (hu : Measurable u) (hu' : ∀ x, ∫ y, u (x + √(T - q k) * y) ∂gaussianReal 0 1
      ∈ Icc (cdf (gaussianReal 0 1) ((√(T - q k))⁻¹ * x + -((√(T - q k))⁻¹ * τ))) 1) (s : ℝ) :
      Integrable (fun z => Real.log (∫ y, u (0 + s * z + √(T - q k) * y) ∂gaussianReal 0 1))
        (gaussianReal 0 1) :=
    integrable_of_le_of_le
      ((measurable_log_integral_weight hu _).comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun z => Real.log_le_log (hpos _) (hu' _).1)
      (ae_of_all _ fun z => Real.log_nonpos ((hpos _).le.trans (hu' _).1) (hu' _).2)
      (integrable_log_cdf_levels _ _ s) (integrable_const 0)
  refine parisiRecursion_le_parisiRecursion_of_integrable (measurable_log_integral_weight hv _)
    (measurable_log_integral_weight hw _) (fun x => Real.log_le_log ((hpos _).trans_le (hv' x).1)
      ?_) _ (fun p hp => h.weight_mem_Icc p (hp.trans k.lt_succ_self)) (hi hv hv' _)
    (hi hw hw' _) ?_
  · have h0 (y : ℝ) : 0 ≤ v y := (indicator_nonneg (fun _ _ => zero_le_one) y).trans (hvτ y)
    refine integral_mono_of_nonneg (ae_of_all _ fun y => h0 _) (.of_bound
      (hw.comp (by fun_prop)).aestronglyMeasurable 1 (ae_of_all _ fun y => ?_))
      (ae_of_all _ fun y => hvw _)
    rw [Real.norm_of_nonneg ((h0 _).trans (hvw _))]
    exact hw1 _
  · refine .of_bound ((measurable_log_integral_weight hw _).comp (by fun_prop)
      ).exp.aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact Real.log_nonpos ((hpos _).le.trans (hw' _).1) (hw' _).2

/-- The value of a path is not positive for a weight `w ≤ 1`. -/
theorem stepPathWeightRecursion_nonpos (hw : Measurable w) (hτ : (Ici τ).indicator 1 ≤ w)
    (hw1 : w ≤ 1) (h : IsStepPath k ζ q) (hT : q k < T) :
    stepPathWeightRecursion w T k ζ q ≤ 0 := by
  refine (stepPathWeightRecursion_mono hw hτ measurable_one le_rfl hw1 h hT).trans ?_
  have e : (1 : ℝ → ℝ) = fun y => Real.exp ((fun _ => 0) y) := by ext; simp
  rw [e, stepPathWeightRecursion_exp _ _ h]
  exact (le_abs_self _).trans (abs_stepPathRecursion_le measurable_const (by simp) T k ζ q)

/-- **The variational value is nondecreasing in the weight.** -/
theorem perceptronWeightParisiValue_mono (hv : Measurable v) (hvτ : (Ici τ).indicator 1 ≤ v)
    (hw : Measurable w) (hw1 : w ≤ 1) (hvw : v ≤ w) (hα : 0 ≤ α) :
    perceptronWeightParisiValue v α ≤ perceptronWeightParisiValue w α :=
  iInf₂_mono fun k ζ => iInf₂_mono fun q h => iInf_mono fun hq => by
    gcongr
    exact stepPathWeightRecursion_mono hv hvτ hw hw1 hvw h hq

/-- **Convergence of the variational values.** If the weights `w i ≤ 1` are at least
`v ≥ 1_[τ, ∞)` and converge pointwise to `v`, then the variational values converge to the value for
`v`, which may be `-∞`. -/
theorem tendsto_perceptronWeightParisiValue {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {w : ι → ℝ → ℝ} (hw : ∀ i, Measurable (w i)) (hvw : ∀ i, v ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (hv : Measurable v) (hvτ : (Ici τ).indicator 1 ≤ v) (hv1 : v ≤ 1)
    (hlim : ∀ y, Tendsto (fun i => w i y) l (𝓝 (v y))) (hα : 0 ≤ α) :
    Tendsto (fun i => perceptronWeightParisiValue (w i) α) l
      (𝓝 (perceptronWeightParisiValue v α)) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le
    (perceptronWeightParisiValue_mono hv hvτ (hw i) (hw1 i) (hvw i) hα), fun a ha => ?_⟩
  simp only [perceptronWeightParisiValue_def, iInf_lt_iff] at ha
  obtain ⟨k, ζ, q, h, hq, ha⟩ := ha
  have h1 := (EReal.continuousAt_add (p := (((α * stepPathWeightRecursion v 1 k ζ q : ℝ) : EReal),
    isingEntropy (stepPath k ζ q))) (.inl (EReal.coe_ne_top _))
      (.inl (EReal.coe_ne_bot _))).tendsto.comp
        ((((continuous_coe_real_ereal.tendsto _).comp ((tendsto_stepPathWeightRecursion hw
          (fun i => hvτ.trans (hvw i)) hw1 hv hvτ hv1 hlim h hq).const_mul α))).prodMk_nhds
            (tendsto_const_nhds (x := isingEntropy (stepPath k ζ q))))
  filter_upwards [h1.eventually_lt_const ha] with i hi
  exact lt_of_le_of_lt (iInf₂_le_of_le k ζ (iInf₂_le_of_le q h (iInf_le_of_le hq le_rfl))) hi

/-- **The annealed bound:** the variational value is at most `α log 𝔼 w(G)`. -/
theorem perceptronWeightParisiValue_le (w : ℝ → ℝ) (α : ℝ) : perceptronWeightParisiValue w α ≤
    ((α * Real.log (∫ y, w y ∂gaussianReal 0 1) : ℝ) : EReal) := by
  refine iInf₂_le_of_le 1 (fun p => p) (iInf₂_le_of_le (fun _ => 0) isStepPath_zero
    (iInf_le_of_le zero_lt_one (le_of_eq ?_)))
  rw [stepPath_const_zero, isingEntropy_zero, add_zero, stepPathWeightRecursion_def]
  simp [parisiRecursion_succ, parisiRecursion_zero, logMeanExp_zero]

/-- The variational value is not positive for a weight with `𝔼 w(G) ≤ 1`. -/
theorem perceptronWeightParisiValue_nonpos (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hα : 0 ≤ α) :
    perceptronWeightParisiValue w α ≤ 0 := by
  refine (perceptronWeightParisiValue_le w α).trans (EReal.coe_nonpos.2
    (mul_nonpos_of_nonneg_of_nonpos hα (Real.log_nonpos (integral_nonneg hw0) ?_)))
  simpa using integral_mono_of_nonneg (μ := gaussianReal 0 1) (ae_of_all _ hw0)
    (integrable_const (1 : ℝ)) (ae_of_all _ hw1)

/-- Without patterns the variational value is zero. -/
theorem perceptronWeightParisiValue_zero (w : ℝ → ℝ) : perceptronWeightParisiValue w 0 = 0 := by
  refine le_antisymm ((perceptronWeightParisiValue_le w 0).trans_eq (by simp)) ?_
  refine le_iInf₂ fun k ζ => le_iInf₂ fun q h => le_iInf fun hq => ?_
  simpa using isingEntropy_nonneg _

/-- **The variational value lies above its chords from the density `0`:** `θ 𝒫(α) ≤ 𝒫(θ α)` for
`θ ∈ [0, 1]`, because the entropy is nonnegative. -/
theorem mul_perceptronWeightParisiValue_le (w : ℝ → ℝ) (α : ℝ) {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) 1) :
    (θ : EReal) * perceptronWeightParisiValue w α ≤ perceptronWeightParisiValue w (θ * α) := by
  refine le_iInf₂ fun k ζ => le_iInf₂ fun q h => le_iInf fun hq => ?_
  have hθ0 : (0 : EReal) ≤ θ := EReal.coe_nonneg.2 hθ.1.le
  calc (θ : EReal) * perceptronWeightParisiValue w α
      ≤ θ * (((α * stepPathWeightRecursion w 1 k ζ q : ℝ) : EReal) +
          isingEntropy (stepPath k ζ q)) := by
        gcongr
        exact iInf₂_le_of_le k ζ (iInf₂_le_of_le q h (iInf_le_of_le hq le_rfl))
    _ = ((θ * α * stepPathWeightRecursion w 1 k ζ q : ℝ) : EReal) +
          θ * isingEntropy (stepPath k ζ q) := by
        rw [EReal.left_distrib_of_nonneg_of_ne_top hθ0 (EReal.coe_ne_top _), ← EReal.coe_mul,
          mul_assoc]
    _ ≤ _ := by
        gcongr
        exact mul_le_of_le_one_left (isingEntropy_nonneg _) (EReal.coe_le_coe_iff.2 hθ.2)

/-- **The variational value is nonincreasing in the density** for a weight `w ≤ 1`. -/
theorem perceptronWeightParisiValue_anti (hw : Measurable w) (hτ : (Ici τ).indicator 1 ≤ w)
    (hw1 : w ≤ 1) : Antitone (perceptronWeightParisiValue w) := fun _ _ hαβ =>
  iInf₂_mono fun _ _ => iInf₂_mono fun _ h => iInf_mono fun hq =>
    add_le_add_left (EReal.coe_le_coe_iff.2 (mul_le_mul_of_nonpos_right hαβ
      (stepPathWeightRecursion_nonpos hw hτ hw1 h hq))) _

end SpinGlasses
