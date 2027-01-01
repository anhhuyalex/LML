/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
public import TauCeti.Probability.Moments.SubGamma
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SqrtSub
import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponentialWeightedSum

/-!
# Moments of sub-exponential variables

If `X` is sub-exponential with the parameters `V` and `b`, then `‖X‖_p ≤ √(p V) + p b` for all real
`p ≥ 2`. For a sum `∑ i, s i * X i` of independent variables this gives a Gaussian term with the
`ℓ²` norm of the weights and an exponential term with their maximum.

## Main results

* `ProbabilityTheory.HasSubexponentialMGF.eLpNorm_le`: the moments of one variable.
* `TauCeti.HasSubgammaMGF.hasSubexponentialMGF`, `TauCeti.HasSubgammaMGF.eLpNorm_le`: a variable
  that is sub-gamma on both sides is sub-exponential, and its moments.
* `ProbabilityTheory.HasSubgaussianMGF.eLpNorm_le`: the bound `√(p c)` for sub-Gaussian variables.
* `ProbabilityTheory.HasSubexponentialMGF.eLpNorm_sum_mul_le_of_iIndepFun`: weighted sums.
* `ProbabilityTheory.HasSubexponentialMGF.eLpNorm_sum_mul_le_sum_add_sqrt_of_iIndepFun`: a form in
  which the large weights only enter through their sum.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 15.7.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ} {V b p : ℝ}

/-- The bound for the scale `a`, if the parameters are at most `p a²` and `a`. -/
private theorem HasSubexponentialMGF.eLpNorm_le_mul {a : ℝ} (h : HasSubexponentialMGF X V b P)
    (hp : 2 ≤ p) (ha : 0 < a) (hb : b ≤ a) (hV : V ≤ p * a ^ 2) :
    eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (p * a) := by
  have hp0 : 0 < p := by linarith
  have ht : b * |a⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.2 ha), mul_inv_le_iff₀ ha, one_mul]
    exact hb
  obtain ⟨hi, hle⟩ := h.integral_exp_mul_abs_le ht
  have hX : MemLp X (ENNReal.ofReal p) P := h.memLp p.toNNReal
  have hpt (ω : Ω) : |X ω| ^ p ≤ (p * a) ^ p * Real.exp (-p) * Real.exp (a⁻¹ * |X ω|) := by
    have h1 : |X ω| ≤ p * a * Real.exp (a⁻¹ * |X ω| / p - 1) := by
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a⁻¹ * |X ω| / p - 1))
        (by positivity : 0 ≤ p * a)
      refine le_of_eq_of_le ?_ this
      field
    refine (Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
      ← Real.exp_add]
    congr 2
    field
  rw [hX.eLpNorm_eq_integral_rpow_norm (by simpa using hp0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le]
  refine ENNReal.ofReal_le_ofReal ((Real.rpow_inv_le_iff_of_pos ?_ (by positivity) hp0).2 ?_)
  · positivity
  have hexp : 2 * Real.exp (V * a⁻¹ ^ 2 / 2) ≤ Real.exp p := by
    have h1 : V * a⁻¹ ^ 2 / 2 ≤ p / 2 := by
      rw [inv_pow, ← div_eq_mul_inv]
      gcongr
      exact (div_le_iff₀ (by positivity)).2 hV
    have h2 : 2 ≤ Real.exp (p / 2) := by linarith [Real.add_one_le_exp (p / 2)]
    calc 2 * Real.exp (V * a⁻¹ ^ 2 / 2) ≤ Real.exp (p / 2) * Real.exp (p / 2) := by gcongr
      _ = Real.exp p := by rw [← Real.exp_add, add_halves]
  calc ∫ ω, ‖X ω‖ ^ p ∂P
      ≤ ∫ ω, (p * a) ^ p * Real.exp (-p) * Real.exp (a⁻¹ * |X ω|) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω ↦ by positivity) (hi.const_mul _)
          (ae_of_all _ hpt)
    _ ≤ (p * a) ^ p * Real.exp (-p) * Real.exp p := by
        rw [integral_const_mul]
        gcongr
        exact hle.trans hexp
    _ = (p * a) ^ p := by rw [Real.exp_neg, inv_mul_cancel_right₀ (Real.exp_pos p).ne']

/-- **Moments of a sub-exponential variable.** If `X` is sub-exponential with the parameters `V`
and `b`, then `‖X‖_p ≤ √(p V) + p b` for all real `p ≥ 2`. -/
theorem HasSubexponentialMGF.eLpNorm_le (h : HasSubexponentialMGF X V b P) (hb : 0 ≤ b)
    (hp : 2 ≤ p) :
    eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (√(p * V) + p * b) := by
  have hp0 : 0 < p := by linarith
  have hs : p * √(V / p) = √(p * V) := by
    rw [← Real.sqrt_sq hp0.le, ← Real.sqrt_mul (sq_nonneg p), Real.sqrt_sq hp0.le]
    congr 1
    field
  have hlim : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (p * (b + √(V / p) + ε))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (√(p * V) + p * b))) := by
    have hc : Continuous fun ε : ℝ ↦ ENNReal.ofReal (p * (b + √(V / p) + ε)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 3
    rw [add_zero, mul_add, hs, add_comm]
  refine ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_)
  have hε : 0 < ε := hε
  have h0 := Real.sqrt_nonneg (V / p)
  refine h.eLpNorm_le_mul hp (by positivity) (by linarith) ?_
  rw [← div_le_iff₀' hp0]
  refine ((le_max_left _ 0).trans_eq (Real.sq_sqrt' (x := V / p)).symm).trans ?_
  gcongr
  linarith

/-- **Two-sided sub-gamma variables are sub-exponential.** If `X` and `-X` are sub-gamma with the
variance factor `v` and the scale `c`, then `X` is sub-exponential with the parameters `2 v` and
`2 c`. -/
theorem _root_.TauCeti.HasSubgammaMGF.hasSubexponentialMGF {v c : ℝ≥0}
    (h : TauCeti.HasSubgammaMGF X v c P)
    (h' : TauCeti.HasSubgammaMGF (fun ω ↦ -X ω) v c P) :
    HasSubexponentialMGF X (2 * v) (2 * c) P := by
  have key {Y : Ω → ℝ} (hY : TauCeti.HasSubgammaMGF Y v c P) {t : ℝ} (ht : 0 ≤ t)
      (hct : 2 * c * t ≤ 1) : Integrable (fun ω ↦ Real.exp (t * Y ω)) P ∧
        mgf Y P t ≤ Real.exp (2 * v * t ^ 2 / 2) := by
    have h1 : c * t < 1 := by linarith
    refine ⟨hY.integrable_exp_mul ht h1, (hY.mgf_le ht h1).trans (Real.exp_le_exp.2 ?_)⟩
    rw [div_le_div_iff₀ (by linarith) two_pos]
    nlinarith [mul_nonneg v.coe_nonneg (sq_nonneg t)]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩ <;> rcases le_total 0 t with h0 | h0
  · exact (key h h0 (by rwa [abs_of_nonneg h0] at ht)).1
  · simpa using (key h' (neg_nonneg.2 h0) (by rwa [abs_of_nonpos h0] at ht)).1
  · exact (key h h0 (by rwa [abs_of_nonneg h0] at ht)).2
  · have h2 := (key h' (neg_nonneg.2 h0) (by rwa [abs_of_nonpos h0] at ht)).2
    rw [neg_sq] at h2
    simpa [mgf] using h2

/-- **The moments of a two-sided sub-gamma variable:** if `X` and `-X` are sub-gamma with the
variance factor `v` and the scale `c`, then `‖X‖_p ≤ √(2 p v) + 2 p c` for all real `p ≥ 2`. -/
theorem _root_.TauCeti.HasSubgammaMGF.eLpNorm_le {v c : ℝ≥0} (h : TauCeti.HasSubgammaMGF X v c P)
    (h' : TauCeti.HasSubgammaMGF (fun ω ↦ -X ω) v c P) (hp : 2 ≤ p) :
    eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal (√(2 * p * v) + 2 * p * c) := by
  refine ((h.hasSubexponentialMGF h').eLpNorm_le (by positivity) hp).trans_eq ?_
  congr 2 <;> ring_nf

/-- **Moments of a sub-Gaussian variable.** If `X` is sub-Gaussian with the variance proxy `c`, then
`‖X‖_p ≤ √(p c)` for all real `p ≥ 2`. -/
theorem HasSubgaussianMGF.eLpNorm_le {c : ℝ≥0} (h : HasSubgaussianMGF X c P) (hp : 2 ≤ p) :
    eLpNorm X (ENNReal.ofReal p) P ≤ ENNReal.ofReal √(p * c) := by
  simpa using (h.toHasSubexponentialMGF (b := 0)).eLpNorm_le le_rfl hp

variable {ι : Type*} [Fintype ι] {Y : ι → Ω → ℝ} {s : ι → ℝ} {M : ℝ}

/-- **Moments of a weighted sum of independent sub-exponential variables.** If the `Y i` are
independent and sub-exponential with the parameters `V` and `b`, and `|s i| ≤ M`, then
`‖∑ s i Y i‖_p ≤ √(p V ∑ (s i)²) + p M b` for `p ≥ 2`. -/
theorem HasSubexponentialMGF.eLpNorm_sum_mul_le_of_iIndepFun (hind : iIndepFun Y P)
    (h : ∀ i, HasSubexponentialMGF (Y i) V b P) (hb : 0 ≤ b) (hM : 0 ≤ M) (hs : ∀ i, |s i| ≤ M)
    (hp : 2 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i, s i * Y i ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (√(p * V * ∑ i, s i ^ 2) + p * (M * b)) := by
  refine ((HasSubexponentialMGF.fun_sum_mul_of_iIndepFun hind hb h hs).eLpNorm_le
    (mul_nonneg hM hb) hp).trans_eq ?_
  rw [← Finset.sum_mul, mul_comm (∑ i, s i ^ 2), mul_assoc]

/-- **Large and small weights** (Boucheron, Lugosi and Massart, Exercise 15.7). Let `J` be a set of
indices such that no weight is larger than the sum of the absolute weights in `J`. Then
`‖∑ s i Y i‖_p ≤ (√(p V) + p b) ∑_J |s i| + √(p V ∑_{Jᶜ} (s i)²)` for `p ≥ 2`. In the exercise `J`
contains the `p` largest weights. -/
theorem HasSubexponentialMGF.eLpNorm_sum_mul_le_sum_add_sqrt_of_iIndepFun [DecidableEq ι]
    (hind : iIndepFun Y P) (h : ∀ i, HasSubexponentialMGF (Y i) V b P) (hb : 0 ≤ b) {J : Finset ι}
    (hs : ∀ i, |s i| ≤ ∑ j ∈ J, |s j|) (hp : 2 ≤ p) :
    eLpNorm (fun ω ↦ ∑ i, s i * Y i ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal ((√(p * V) + p * b) * ∑ i ∈ J, |s i| + √(p * V * ∑ i ∈ Jᶜ, s i ^ 2)) := by
  have hJ : 0 ≤ ∑ i ∈ J, |s i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  refine (HasSubexponentialMGF.eLpNorm_sum_mul_le_of_iIndepFun hind h hb hJ hs hp).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 : √(∑ i ∈ J, s i ^ 2) ≤ ∑ i ∈ J, |s i| := Real.sqrt_le_iff.2 ⟨hJ, by
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (s i)⟩
  have h2 := Real.sqrt_add_le_add_sqrt (p * V * ∑ i ∈ J, s i ^ 2) (p * V * ∑ i ∈ Jᶜ, s i ^ 2)
  have h3 := Real.sqrt_mul' (p * V) (Finset.sum_nonneg fun i (_ : i ∈ J) ↦ sq_nonneg (s i))
  rw [← mul_add, Finset.sum_add_sum_compl] at h2
  linarith only [h2, h3, mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (p * V))]

end ProbabilityTheory
