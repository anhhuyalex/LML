/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Parametric.DerivUnderIntegralPath
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The log-partition function of a Gibbs measure with a linear energy

For bounded measurable data and a finite measure `μ ≠ 0`, `z ↦ log ∫ e^{D + ∑ zₖ Xₖ} dμ` is
Fréchet differentiable, and its derivative is `∑ₗ ⟨Xₗ⟩ dzₗ`, where `⟨·⟩` is the average under
`μ.tilted (D + ∑ zₖ Xₖ)`. The derivative and the continuity of the expected log-partition function
along a random path of parameters follow. This gives the `β`-derivative of the free energy used in
Eq. (1.393) of Talagrand's book. The derivatives of the Gibbs averages themselves are in
`Gibbs/IBPLinear.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset
open scoped BigOperators

namespace MeasureTheory

variable {α K : Type*} [MeasurableSpace α] [Fintype K] {μ : Measure α} [IsFiniteMeasure μ]
  {D Y : α → ℝ} {X : K → α → ℝ} {Eb B M : ℝ}

/-- The `l`-th coordinate, as a continuous linear form on `ℝᴷ`. -/
local notation "π[" l "]" => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K => ℝ) l

/-- The energy `D + ∑ₖ zₖ Xₖ`. -/
local notation "E[" z ", " a "]" => D a + Finset.sum Finset.univ fun k => z k * X k a

/-- The `l`-th partial derivative of a linear form is its `l`-th coefficient. -/
theorem sum_smul_proj_apply_single [DecidableEq K] (c : K → ℝ) (i : K) :
    (∑ l, c l • π[l]) (Pi.single i 1) = c i := by
  simp [Pi.single_apply]

/-- A linear form with coefficients bounded by `C` has norm at most `|K| C` for the sup norm. -/
theorem norm_sum_smul_proj_le {c : K → ℝ} {C : ℝ} (hc : ∀ l, |c l| ≤ C) :
    ‖∑ l, c l • π[l]‖ ≤ Fintype.card K * C := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ C fun l _ => ?_).trans_eq
    (by rw [nsmul_eq_mul, Finset.card_univ]))
  rw [norm_smul, Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hc l)
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
    (one_mul ‖v‖).symm ▸ norm_le_pi_norm v l

/-- The derivative of the expectation of a function of finitely many variables along a random path,
when the partial derivatives `c l` are bounded. -/
theorem hasDerivAt_integral_comp_pi_path {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : (K → ℝ) → ℝ} {c : (K → ℝ) → K → ℝ}
    (hΦ : ∀ w, HasFDerivAt Φ (∑ l, c w l • π[l]) w)
    {C : ℝ} (hC : ∀ w l, |c w l| ≤ C) {z z' : ℝ → Ω → K → ℝ} {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hz : ∀ ω, ∀ r ∈ s, HasDerivAt (fun q => z q ω) (z' r ω) r)
    (hzm : ∀ r, AEMeasurable (z r) P) (hi : Integrable (fun ω => Φ (z t ω)) P)
    {g : Ω → ℝ} (hg : Integrable g P) (hgb : ∀ ω, ∀ r ∈ s, ∀ l, |z' r ω l| ≤ g ω) :
    HasDerivAt (fun r => ∫ ω, Φ (z r ω) ∂P) (∫ ω, ∑ l, z' t ω l * c (z t ω) l ∂P) t := by
  refine (hasDerivAt_integral_comp_path hΦ (fun w => norm_sum_smul_proj_le (hC w)) hs
    (ae_of_all _ hz) (fun r => (hzm r).aestronglyMeasurable) hi hg.abs
    (ae_of_all _ fun ω r hr => (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun l =>
      (hgb ω r hr l).trans (le_abs_self _))).congr_deriv ?_
  simp [mul_comm]

/-- The exponential of the bounded linear energy is integrable. -/
theorem integrable_exp_linear (hD : Measurable D) (hX : ∀ k, Measurable (X k))
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (z : K → ℝ) :
    Integrable (fun a => Real.exp (D a + ∑ k, z k * X k a)) μ :=
  integrable_exp_of_ae_le
    (hD.add (Finset.measurable_sum _ fun k _ => (hX k).const_mul _)).aemeasurable
    (Filter.Eventually.of_forall fun a => (le_abs_self _).trans
      (abs_add_sum_mul_le (D a) z (fun k => X k a) (hDb a) (fun k => hXb k a)))

omit [MeasurableSpace α] in
/-- On the unit ball around `z₀` the weighted observable is bounded by a constant. -/
private theorem abs_mul_exp_linear_le (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B)
    (hYb : ∀ a, |Y a| ≤ M) {z₀ z : K → ℝ} (hz : z ∈ Metric.ball z₀ 1) (a : α) :
    |Y a * Real.exp E[z, a]| ≤ M * Real.exp (Eb + ∑ k, (|z₀ k| + 1) * |B|) := by
  have hzk (k : K) : |z k| ≤ |z₀ k| + 1 := by
    have h : |z k - z₀ k| < 1 := (dist_le_pi_dist z z₀ k).trans_lt hz
    linarith [abs_sub_abs_le_abs_sub (z k) (z₀ k)]
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (hYb a) (Real.exp_le_exp.2 ((le_abs_self _).trans
    ((abs_add_sum_mul_le (D a) z (fun k => X k a) (hDb a)
      fun k => (hXb k a).trans (le_abs_self B)).trans ?_)))
    (Real.exp_pos _).le ((abs_nonneg _).trans (hYb a))
  gcongr with k
  exact hzk k

/-- The Laplace-type integral `z ↦ ∫ Y e^{D + ∑ zₖ Xₖ} dμ` of bounded measurable functions is
Fréchet differentiable, with partial derivatives `∫ Y Xₗ e^{D + ∑ zₖ Xₖ} dμ`. -/
theorem hasFDerivAt_integral_mul_exp_linear
    (hD : Measurable D) (hX : ∀ k, Measurable (X k)) (hY : Measurable Y)
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (hYb : ∀ a, |Y a| ≤ M) (z₀ : K → ℝ) :
    HasFDerivAt (fun z : K → ℝ => ∫ a, Y a * Real.exp (D a + ∑ k, z k * X k a) ∂μ)
      (∑ l, (∫ a, Y a * X l a * Real.exp (D a + ∑ k, z₀ k * X k a) ∂μ) •
        π[l]) z₀ := by
  have hE (z : K → ℝ) : Measurable fun a => Real.exp E[z, a] :=
    (hD.add (Finset.measurable_sum _ fun k _ => (hX k).const_mul _)).exp
  have hYX (l : K) (a : α) : |Y a * X l a| ≤ M * B := abs_mul_le_mul_of_abs_le (hYb a) (hXb l a)
  have hz₀ : z₀ ∈ Metric.ball z₀ 1 := Metric.mem_ball_self one_pos
  have hint {Y' : α → ℝ} {M' : ℝ} (hY' : Measurable Y') (hb : ∀ a, |Y' a| ≤ M') :
      Integrable (fun a => Y' a * Real.exp E[z₀, a]) μ :=
    .of_bound (hY'.mul (hE z₀)).aestronglyMeasurable _
      (ae_of_all _ (abs_mul_exp_linear_le hDb hXb hb hz₀))
  refine hasFDerivAt_integral_of_dominated_of_sum_smul (Metric.ball_mem_nhds z₀ one_pos)
    (F := fun z a => Y a * Real.exp E[z, a]) (p := fun l => π[l])
    (g := fun _ => M * B * Real.exp (Eb + ∑ k, (|z₀ k| + 1) * |B|))
    (c := fun z a l => Y a * X l a * Real.exp E[z, a])
    (.of_forall fun z => (hY.mul (hE z)).aestronglyMeasurable) (hint hY hYb)
    (fun l => hint (hY.mul (hX l)) (hYX l)) (integrable_const _)
    (ae_of_all _ fun a z hz l => abs_mul_exp_linear_le hDb hXb (hYX l) hz a)
    (ae_of_all _ fun a z _ => ?_)
  refine (((HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_apply (𝕜 := ℝ) k z).mul_const
    (X k a)).const_add (D a)).exp.const_mul (Y a)).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The log-partition function is smooth** with partial derivatives the Gibbs averages. -/
theorem hasFDerivAt_log_partition_linear [NeZero μ]
    (hD : Measurable D) (hX : ∀ k, Measurable (X k))
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (z₀ : K → ℝ) :
    HasFDerivAt (fun z : K → ℝ => Real.log (∫ a, Real.exp (D a + ∑ k, z k * X k a) ∂μ))
      (∑ l, (∫ a, X l a ∂μ.tilted fun a => D a + ∑ k, z₀ k * X k a) •
        π[l]) z₀ := by
  have h := hasFDerivAt_integral_mul_exp_linear (μ := μ) (Y := fun _ => 1) (M := 1) hD hX
    measurable_const hDb hXb (fun _ => by simp) z₀
  simp only [one_mul] at h
  refine (h.log (integral_exp_pos (integrable_exp_linear hD hX hDb hXb z₀)).ne').congr_fderiv ?_
  simp only [integral_tilted_eq_div, Finset.smul_sum, smul_smul, div_eq_inv_mul]

/-- **A uniform bound for the log-partition function**: `|log ∫ e^{D + ∑ zₖ Xₖ} dμ|` is at most
`|log μ(univ)| + Eb + B ∑ |zₖ|`. -/
theorem abs_log_partition_le [NeZero μ] (hD : Measurable D) (hX : ∀ k, Measurable (X k))
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (z : K → ℝ) :
    |Real.log (∫ a, Real.exp (D a + ∑ k, z k * X k a) ∂μ)| ≤
      |Real.log (μ.real univ)| + (Eb + ∑ k, |z k| * B) := by
  have hm : Measurable (fun a => D a + ∑ k, z k * X k a) :=
    hD.add (Finset.measurable_sum _ fun k _ => (hX k).const_mul (z k))
  have hb := abs_log_integral_exp_sub_log_measureReal_le (μ := μ) hm.aemeasurable
    (ae_of_all _ fun a => abs_add_sum_mul_le (D a) z (fun k => X k a) (hDb a) (fun k => hXb k a))
  exact (abs_le.2 ⟨by linarith only [(abs_le.1 hb).1, neg_abs_le (Real.log (μ.real univ))],
    by linarith only [(abs_le.1 hb).2, le_abs_self (Real.log (μ.real univ))]⟩)

/-- **Derivative of the expected log-partition function along a random path of parameters.**
If `z s ω` is differentiable in `s` near `t` with derivative `z' s ω` dominated by an integrable
function, and `z t · ` is integrable, then
`s ↦ 𝔼 log ∫ e^{D + ∑ₖ z_k(s) Xₖ} dμ` has derivative `𝔼 ∑ₗ z'ₗ ⟨Xₗ⟩` at `t`. -/
theorem hasDerivAt_integral_log_partition_path [NeZero μ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    (hD : Measurable D) (hX : ∀ k, Measurable (X k))
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B)
    {z z' : ℝ → Ω → K → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ ω, ∀ s ∈ Metric.ball t δ, HasDerivAt (fun r => z r ω) (z' s ω) s)
    (hzm : ∀ s, AEMeasurable (z s) P) (hzi : ∀ l, Integrable (fun ω => z t ω l) P)
    {g : Ω → ℝ} (hg : Integrable g P)
    (hgb : ∀ ω, ∀ s ∈ Metric.ball t δ, ∀ l, |z' s ω l| ≤ g ω) :
    HasDerivAt (fun s => ∫ ω, Real.log (∫ a, Real.exp (D a + ∑ k, z s ω k * X k a) ∂μ) ∂P)
      (∫ ω, ∑ l, z' t ω l * ∫ a, X l a ∂μ.tilted (fun a => D a + ∑ k, z t ω k * X k a) ∂P) t := by
  have hd := hasFDerivAt_log_partition_linear (μ := μ) hD hX hDb hXb
  have hc := continuous_iff_continuousAt.2 fun w => (hd w).continuousAt
  have hdom : Integrable (fun ω => |Real.log (μ.real univ)| + (Eb + ∑ l, |z t ω l| * B)) P :=
    (integrable_const _).add ((integrable_const Eb).add
      (integrable_finsetSum _ fun l _ => (hzi l).abs.mul_const B))
  obtain ⟨a₀⟩ := Measure.nonempty_of_neZero μ
  refine hasDerivAt_integral_comp_pi_path hd (C := B) (fun w l => ?_) (Metric.ball_mem_nhds t hδ)
    hz hzm
    (hdom.mono' (hc.measurable.comp_aemeasurable (hzm t)).aestronglyMeasurable
      (ae_of_all _ fun ω => abs_log_partition_le hD hX hDb hXb (z t ω))) hg hgb
  exact abs_integral_tilted_le_of_forall_abs_le ((abs_nonneg _).trans (hXb l a₀)) (hXb l)

/-- **Continuity of the expected log-partition function along a random path of parameters** that is
continuous for each `ω` and, near each parameter, dominated by an integrable function. -/
theorem continuous_integral_log_partition_path [NeZero μ] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hD : Measurable D) (hX : ∀ k, Measurable (X k))
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B)
    {z : ℝ → Ω → K → ℝ} (hzc : ∀ ω, Continuous fun s => z s ω) (hzm : ∀ s, AEMeasurable (z s) P)
    (hzb : ∀ s₀, ∃ g : Ω → ℝ, Integrable g P ∧ ∀ᶠ s in 𝓝 s₀, ∀ ω l, |z s ω l| ≤ g ω) :
    Continuous fun s => ∫ ω, Real.log (∫ a, Real.exp (D a + ∑ k, z s ω k * X k a) ∂μ) ∂P := by
  have hc : Continuous fun w : K → ℝ => Real.log (∫ a, Real.exp E[w, a] ∂μ) :=
    continuous_iff_continuousAt.2 fun w =>
      (hasFDerivAt_log_partition_linear hD hX hDb hXb w).continuousAt
  obtain ⟨a₀⟩ := Measure.nonempty_of_neZero μ
  refine continuous_iff_continuousAt.2 fun s₀ => ?_
  obtain ⟨g, hg, hgb⟩ := hzb s₀
  refine continuousAt_of_dominated
    (bound := fun ω => |Real.log (μ.real univ)| + (Eb + ∑ _k : K, g ω * B))
    (.of_forall fun s => (hc.measurable.comp_aemeasurable (hzm s)).aestronglyMeasurable)
    (hgb.mono fun s hs => ae_of_all _ fun ω =>
      (abs_log_partition_le hD hX hDb hXb (z s ω)).trans ?_)
    ((integrable_const _).add ((integrable_const _).add (integrable_finsetSum _ fun k _ =>
      hg.mul_const B))) (ae_of_all _ fun ω => (hc.comp (hzc ω)).continuousAt)
  gcongr with k
  exacts [(abs_nonneg _).trans (hXb k a₀), hs ω k]

end MeasureTheory
