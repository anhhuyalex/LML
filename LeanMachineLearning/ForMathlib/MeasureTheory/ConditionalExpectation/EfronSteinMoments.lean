/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.MomentHolder
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.FiniteProduct
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# The central moments of a function of independent variables

Let `φ` be a function on a finite product of probability spaces, and let the reset of the coordinate
`i` to a fixed point change `φ` by at most `D i (ω i)`. The Efron-Stein inequality bounds the
variance of `φ` by `V = ∑ i, 𝔼 (D i) ^ 2`. This file bounds the central moment of every real order
`p ≥ 2` by a constant times `V ^ (p / 2) + ∑ i, 𝔼 (D i) ^ p`. The constant depends only on `p`, and
the increments need no exponential moments.

The proof applies the Efron-Stein inequality a second time, to the power `|H| ^ (p / 2)` of
`H = φ - 𝔼 φ`. The variance of this power and the square of its mean are both bounded by
`V 𝔼 |H| ^ (p - 2)`, up to a constant and the sum of the moments `𝔼 (D i) ^ p`. For the mean this is
the inequality of Cauchy and Schwarz. Since `𝔼 |H| ^ (p - 2)` is at most a power of `𝔼 |H| ^ p` with
an exponent less than `1`, it can be absorbed. So one step is enough for every `p`.

## Main results

* `MeasureTheory.integrable_pi_mul_of_update_eq`: a function of the coordinate `i` and a function
  that does not depend on this coordinate have an integrable product.
* `MeasureTheory.integral_abs_sub_integral_rpow_le_mul_add`: the central moment of the order `p`,
  bounded by the moment of the order `p - 2`.
* `MeasureTheory.integral_abs_sub_integral_rpow_le`: the central moments of all orders `p ≥ 2`, and
  `MeasureTheory.integral_abs_sub_integral_rpow_le_of_le_four` with a smaller constant for `p ≤ 4`.
* `MeasureTheory.integral_abs_dotProduct_rpow_le`,
  `MeasureTheory.integral_abs_dotProduct_rpow_le_of_le_four`,
  `MeasureTheory.integral_abs_dotProduct_pow_three_le`: the moments of a linear form of independent
  centered variables.
-/

public section

open MeasureTheory ProbabilityTheory Function
open scoped Matrix

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **A function of the coordinate `i` and a function that does not depend on it** have an
integrable product, if both are integrable. The integral of the product is
`MeasureTheory.integral_pi_mul_of_update_eq`. -/
theorem integrable_pi_mul_of_update_eq {𝕜 : Type*} [RCLike 𝕜] (i : ι) {f : Ω i → 𝕜}
    {g : (∀ i, Ω i) → 𝕜} (hf : Integrable f (μ i)) (hg : Integrable g (Measure.pi μ))
    (hgi : ∀ ω t, g (update ω i t) = g ω) :
    Integrable (fun ω => f (ω i) * g ω) (Measure.pi μ) := by
  have hm : AEStronglyMeasurable (fun ω => f (ω i) * g ω) (Measure.pi μ) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (measurePreserving_eval μ i).quasiMeasurePreserving).mul hg.aestronglyMeasurable
  refine ((TauCeti.measurePreserving_update_prod_pi μ i).integrable_comp hm).1 ?_
  refine (hg.mul_prod hf).congr (.of_forall fun p => ?_)
  simp only [comp_apply, update_self, hgi]
  ring

/-- **The moments after the reset of one coordinate.** If the reset of the coordinate `i` to the
point `c` changes `H` by at most `D (ω i)`, and `|H| ^ r` and `D ^ r` are integrable for `r ≥ 0`,
then the function with the reset coordinate has an integrable power `r` as well. -/
private theorem integrable_and_integral_abs_rpow_update_le {r : ℝ} (hr : 0 ≤ r)
    {H : (∀ i, Ω i) → ℝ} (hHm : Measurable H)
    (hH : Integrable (fun ω => |H ω| ^ r) (Measure.pi μ)) (i : ι) (c : Ω i) {D : Ω i → ℝ}
    (hD : ∀ ω, |H ω - H (update ω i c)| ≤ D (ω i)) (hD0 : ∀ t, 0 ≤ D t)
    (hDr : Integrable (fun t => D t ^ r) (μ i)) :
    Integrable (fun ω => |H (update ω i c)| ^ r) (Measure.pi μ) ∧
      ∫ ω, |H (update ω i c)| ^ r ∂Measure.pi μ ≤
        2 ^ r * (∫ ω, |H ω| ^ r ∂Measure.pi μ + ∫ t, D t ^ r ∂μ i) := by
  have hle (ω : ∀ i, Ω i) : |H (update ω i c)| ^ r ≤ 2 ^ r * (|H ω| ^ r + D (ω i) ^ r) :=
    (Real.rpow_le_rpow (abs_nonneg _) ((norm_le_insert (H ω) _).trans
      (add_le_add_right (hD ω) _)) hr).trans
      (Real.add_rpow_le_two_rpow_mul (abs_nonneg _) (hD0 _) hr)
  have hDe : Integrable (fun ω : ∀ i, Ω i => D (ω i) ^ r) (Measure.pi μ) :=
    (measurePreserving_eval μ i).integrable_comp_of_integrable hDr
  have hB := (hH.add hDe).const_mul (2 ^ r)
  have hm : Measurable fun ω => |H (update ω i c)| ^ r :=
    (continuous_abs.measurable.comp (hHm.comp measurable_update_left)).pow_const r
  have hI : Integrable (fun ω => |H (update ω i c)| ^ r) (Measure.pi μ) :=
    hB.mono' hm.aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r)]
      exact hle ω)
  refine ⟨hI, (integral_mono hI hB hle).trans_eq ?_⟩
  rw [integral_const_mul, integral_add' hH hDe]
  congr 2
  exact integral_comp_eval (μ := μ) (i := i) (f := fun t => D t ^ r) hDr.aestronglyMeasurable

/-- **One term of the Efron-Stein inequality for the power** `|H| ^ (p / 2)`. The factor `D ^ 2` and
the function with a reset coordinate are independent. -/
private theorem integral_sq_abs_rpow_half_sub_update_le {p : ℝ} (hp : 2 ≤ p)
    {H : (∀ i, Ω i) → ℝ} (hHm : Measurable H)
    (hH : Integrable (fun ω => |H ω| ^ p) (Measure.pi μ)) (i : ι) (c : Ω i) {D : Ω i → ℝ}
    (hD : ∀ ω, |H ω - H (update ω i c)| ≤ D (ω i)) (hD0 : ∀ t, 0 ≤ D t)
    (hDp : Integrable (fun t => D t ^ p) (μ i)) :
    ∫ ω, (|H ω| ^ (p / 2) - |H (update ω i c)| ^ (p / 2)) ^ 2 ∂Measure.pi μ ≤
      p ^ 2 / 2 * 4 ^ (p - 2) * ((∫ t, D t ^ 2 ∂μ i) * ∫ ω, |H ω| ^ (p - 2) ∂Measure.pi μ +
        ∫ t, D t ^ p ∂μ i) := by
  have hq : 0 ≤ p - 2 := sub_nonneg.2 hp
  have hD2 : Integrable (fun t => D t ^ 2) (μ i) := by
    simpa only [Real.rpow_two] using
      (integral_rpow_le_integral_rpow_rpow zero_le_two hp (.of_forall hD0) hDp).1
  obtain ⟨hI, hY⟩ := integrable_and_integral_abs_rpow_update_le μ hq hHm
    (integral_rpow_le_integral_rpow_rpow hq (by linarith) (.of_forall fun ω => abs_nonneg _) hH).1
    i c hD hD0 (integral_rpow_le_integral_rpow_rpow hq (by linarith) (.of_forall hD0) hDp).1
  have hup (ω : ∀ i, Ω i) (t : Ω i) :
      |H (update (update ω i t) i c)| ^ (p - 2) = |H (update ω i c)| ^ (p - 2) := by
    rw [update_idem]
  have h2 := integrable_pi_mul_of_update_eq μ i hD2 hI hup
  have h3 := integral_pi_mul_of_update_eq μ i (fun t => D t ^ 2)
    (g := fun ω => |H (update ω i c)| ^ (p - 2)) hup
  have hDe : Integrable (fun ω : ∀ i, Ω i => D (ω i) ^ p) (Measure.pi μ) :=
    (measurePreserving_eval μ i).integrable_comp_of_integrable hDp
  have e : ∫ ω, D (ω i) ^ p ∂Measure.pi μ = ∫ t, D t ^ p ∂μ i :=
    integral_comp_eval (μ := μ) (i := i) (f := fun t => D t ^ p) hDp.aestronglyMeasurable
  refine (integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _) ((h2.add hDe).const_mul _)
    (.of_forall fun ω => Real.sq_abs_rpow_half_sub_le hp (hD ω))).trans ?_
  rw [integral_const_mul, integral_add' h2 hDe, h3, e]
  have h4 := integral_sq_mul_integral_rpow_sub_two_le hp hD0 hDp
  have h0 : 0 ≤ ∫ t, D t ^ 2 ∂μ i := integral_nonneg fun t => sq_nonneg (D t)
  have hT : 0 ≤ ∫ t, D t ^ p ∂μ i := integral_nonneg fun t => Real.rpow_nonneg (hD0 t) p
  have h5 : (4 : ℝ) ^ (p - 2) = 2 ^ (p - 2) * 2 ^ (p - 2) := by
    rw [← Real.mul_rpow zero_le_two zero_le_two]
    norm_num
  have h6 : 1 ≤ (2 : ℝ) ^ (p - 2) := Real.one_le_rpow one_le_two hq
  have hY0 : 0 ≤ ∫ ω, |H ω| ^ (p - 2) ∂Measure.pi μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  rw [h5]
  generalize (2 : ℝ) ^ (p - 2) = A at *
  generalize ∫ ω, |H ω| ^ (p - 2) ∂Measure.pi μ = Y at *
  generalize ∫ t, D t ^ p ∂μ i = T at *
  generalize ∫ t, D t ^ 2 ∂μ i = V at *
  generalize ∫ t, D t ^ (p - 2) ∂μ i = W at *
  calc _ ≤ p ^ 2 / 4 * A * (V * (A * (Y + W)) + T) := by gcongr
    _ = p ^ 2 / 4 * A * (A * (V * Y) + A * (V * W) + T) := by ring
    _ ≤ p ^ 2 / 4 * A * (A * (V * Y) + A * T + A * T) := by
        gcongr
        exact le_mul_of_one_le_left hT h6
    _ ≤ p ^ 2 / 4 * A * (A * (V * Y) + A * T + A * T) + p ^ 2 / 4 * A * (A * (V * Y)) :=
        le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (mul_nonneg h0 hY0)))
    _ = _ := by ring

/-- **A moment bounded by a lower moment.** Let `p ≥ 2`, let `φ` be measurable, and let `φ` and all
`D i` be in `L ^ p`. If the reset of the coordinate `i` to the point `c i` changes `φ` by at most `D
i (ω i)`, then with `V = ∑ i, 𝔼 (D i) ^ 2` and `K = (p ^ 2 / 2) 4 ^ (p - 2) + 1` the central moment
of the order `p` is at most `K (V 𝔼 |φ - 𝔼 φ| ^ (p - 2) + ∑ i, 𝔼 (D i) ^ p)`. The proof applies the
Efron-Stein inequality to `|φ - 𝔼 φ| ^ (p / 2)`. -/
theorem integral_abs_sub_integral_rpow_le_mul_add {p : ℝ} (hp : 2 ≤ p) {φ : (∀ i, Ω i) → ℝ}
    (hφ : Measurable φ) (hφp : MemLp φ (ENNReal.ofReal p) (Measure.pi μ)) (c : ∀ i, Ω i)
    {D : ∀ i, Ω i → ℝ} (hD : ∀ i ω, |φ ω - φ (update ω i (c i))| ≤ D i (ω i))
    (hDp : ∀ i, MemLp (D i) (ENNReal.ofReal p) (μ i)) :
    ∫ ω, |φ ω - ∫ x, φ x ∂Measure.pi μ| ^ p ∂Measure.pi μ ≤ (p ^ 2 / 2 * 4 ^ (p - 2) + 1) *
      ((∑ i, ∫ t, D i t ^ 2 ∂μ i) *
        ∫ ω, |φ ω - ∫ x, φ x ∂Measure.pi μ| ^ (p - 2) ∂Measure.pi μ +
          ∑ i, ∫ t, D i t ^ p ∂μ i) := by
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have h2p : (2 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  set P := Measure.pi μ with hP
  set H : (∀ i, Ω i) → ℝ := fun ω => φ ω - ∫ x, φ x ∂P with hH
  have hD0 (i : ι) (t : Ω i) : 0 ≤ D i t := by
    simpa using (abs_nonneg _).trans (hD i (update c i t))
  have hHm : Measurable H := hφ.sub_const _
  have hHL : MemLp H (ENNReal.ofReal p) P := hφp.sub (memLp_const _)
  have hHp : Integrable (fun ω => |H ω| ^ p) P := by
    simpa [ENNReal.toReal_ofReal hp0] using hHL.integrable_norm_rpow'
  have hDi (i : ι) : Integrable (fun t => D i t ^ p) (μ i) := by
    simpa [ENNReal.toReal_ofReal hp0, abs_of_nonneg (hD0 i _)] using (hDp i).integrable_norm_rpow'
  have hHi (i : ι) (ω : ∀ i, Ω i) : |H ω - H (update ω i (c i))| ≤ D i (ω i) := by
    simpa only [hH, sub_sub_sub_cancel_right] using hD i ω
  have hsq {X : (∀ i, Ω i) → ℝ} (ω : ∀ i, Ω i) : (|X ω| ^ (p / 2)) ^ 2 = |X ω| ^ p := by
    rw [← Real.rpow_mul_natCast (abs_nonneg _), Nat.cast_two, div_mul_cancel₀ p two_ne_zero]
  have hmem {X : (∀ i, Ω i) → ℝ} (hX : Measurable X) (hXp : Integrable (fun ω => |X ω| ^ p) P) :
      MemLp (fun ω => |X ω| ^ (p / 2)) 2 P := by
    have hm : Measurable fun ω => |X ω| ^ (p / 2) :=
      (continuous_abs.measurable.comp hX).pow_const _
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 (by simpa only [hsq] using hXp)
  have hF := hmem hHm hHp
  have h1 := (integral_sq_sub_integral_le_sum_of_update_eq μ hF
    (ψ := fun i ω => |H (update ω i (c i))| ^ (p / 2))
    (fun i => hmem (hHm.comp measurable_update_left)
      (integrable_and_integral_abs_rpow_update_le μ hp0 hHm hHp i (c i) (hHi i) (hD0 i) (hDi i)).1)
    fun i ω t => by rw [update_idem]).trans (Finset.sum_le_sum fun i _ =>
      integral_sq_abs_rpow_half_sub_update_le μ hp hHm hHp i (c i) (hHi i) (hD0 i) (hDi i))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul] at h1
  have h2 : ∫ ω, H ω ^ 2 ∂P ≤ ∑ i, ∫ t, D i t ^ 2 ∂μ i :=
    integral_sq_sub_integral_le_sum_of_abs_sub_update_le μ hφ (hφp.mono_exponent h2p) c hD
      fun i => (hDp i).mono_exponent h2p
  have h5 : ∫ ω, (|H ω| ^ (p / 2) - ∫ x, |H x| ^ (p / 2) ∂P) ^ 2 ∂P =
      ∫ ω, |H ω| ^ p ∂P - (∫ ω, |H ω| ^ (p / 2) ∂P) ^ 2 := by
    rw [← variance_eq_integral hF.aestronglyMeasurable.aemeasurable, variance_eq_sub hF]
    simp only [Pi.pow_apply, hsq]
  have h6 := sq_integral_abs_rpow_half_le hp (hHL.mono_exponent h2p)
    (integral_rpow_le_integral_rpow_rpow (sub_nonneg.2 hp) (by linarith)
      (.of_forall fun ω => abs_nonneg _) hHp).1
  have hY0 : 0 ≤ ∫ ω, |H ω| ^ (p - 2) ∂P :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hT : 0 ≤ ∑ i, ∫ t, D i t ^ p ∂μ i := Finset.sum_nonneg fun i _ =>
    integral_nonneg fun t => Real.rpow_nonneg (hD0 i t) p
  linarith [mul_le_mul_of_nonneg_right h2 hY0]

/-- **The moments of a function of independent variables.** Let `p ≥ 2`, let `φ` be measurable, and
let `φ` and all `D i` be in `L ^ p`. If the reset of the coordinate `i` to the point `c i` changes
`φ` by at most `D i (ω i)`, then with `V = ∑ i, 𝔼 (D i) ^ 2` and `K = p ^ 2 4 ^ (p - 2) + 2` the
central moment of the order `p` is at most `(K V) ^ (p / 2) + K ∑ i, 𝔼 (D i) ^ p`. -/
theorem integral_abs_sub_integral_rpow_le {p : ℝ} (hp : 2 ≤ p) {φ : (∀ i, Ω i) → ℝ}
    (hφ : Measurable φ) (hφp : MemLp φ (ENNReal.ofReal p) (Measure.pi μ)) (c : ∀ i, Ω i)
    {D : ∀ i, Ω i → ℝ} (hD : ∀ i ω, |φ ω - φ (update ω i (c i))| ≤ D i (ω i))
    (hDp : ∀ i, MemLp (D i) (ENNReal.ofReal p) (μ i)) :
    ∫ ω, |φ ω - ∫ x, φ x ∂Measure.pi μ| ^ p ∂Measure.pi μ ≤
      (p ^ 2 * 4 ^ (p - 2) + 2) ^ (p / 2) * (∑ i, ∫ t, D i t ^ 2 ∂μ i) ^ (p / 2) +
        (p ^ 2 * 4 ^ (p - 2) + 2) * ∑ i, ∫ t, D i t ^ p ∂μ i := by
  have hp0 : 0 < p := by linarith
  have h1 := integral_abs_sub_integral_rpow_le_mul_add μ hp hφ hφp c hD hDp
  have hHp : Integrable (fun ω => |φ ω - ∫ x, φ x ∂Measure.pi μ| ^ p) (Measure.pi μ) := by
    simpa [ENNReal.toReal_ofReal hp0.le] using (hφp.sub (memLp_const _)).integrable_norm_rpow'
  have h2 := (integral_rpow_le_integral_rpow_rpow (sub_nonneg.2 hp) (by linarith)
    (.of_forall fun ω => abs_nonneg _) hHp).2
  have hX0 : 0 ≤ ∫ ω, |φ ω - ∫ x, φ x ∂Measure.pi μ| ^ p ∂Measure.pi μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hV : 0 ≤ ∑ i, ∫ t, D i t ^ 2 ∂μ i :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun t => sq_nonneg _
  have hT : 0 ≤ ∑ i, ∫ t, D i t ^ p ∂μ i := Finset.sum_nonneg fun i _ =>
    integral_nonneg fun t => Real.rpow_nonneg
      (by simpa using (abs_nonneg _).trans (hD i (update c i t))) p
  have hK : p ^ 2 / 2 * 4 ^ (p - 2) + 1 = (p ^ 2 * 4 ^ (p - 2) + 2) / 2 := by ring
  have hK0 : 0 < p ^ 2 * (4 : ℝ) ^ (p - 2) + 2 := by positivity
  rw [hK] at h1
  exact Real.le_rpow_add_of_le_mul_rpow_add hp hK0.le hX0 hV hT
    (h1.trans (by gcongr))

/-- **Moments of an order `p` between `2` and `4`,** with a smaller constant than in
`integral_abs_sub_integral_rpow_le`. Let `φ` be measurable, and let `φ` and all `D i` be in `L ^ p`.
If the reset of the coordinate `i` to the point `c i` changes `φ` by at most `D i (ω i)`, then with
`V = ∑ i, 𝔼 (D i) ^ 2` the central moment of the order `p` is at most
`((p ^ 2 / 2) 4 ^ (p - 2) + 1) (V ^ (p / 2) + ∑ i, 𝔼 (D i) ^ p)`. -/
theorem integral_abs_sub_integral_rpow_le_of_le_four {p : ℝ} (hp : 2 ≤ p) (hp4 : p ≤ 4)
    {φ : (∀ i, Ω i) → ℝ} (hφ : Measurable φ)
    (hφp : MemLp φ (ENNReal.ofReal p) (Measure.pi μ)) (c : ∀ i, Ω i)
    {D : ∀ i, Ω i → ℝ} (hD : ∀ i ω, |φ ω - φ (update ω i (c i))| ≤ D i (ω i))
    (hDp : ∀ i, MemLp (D i) (ENNReal.ofReal p) (μ i)) :
    ∫ ω, |φ ω - ∫ x, φ x ∂Measure.pi μ| ^ p ∂Measure.pi μ ≤ (p ^ 2 / 2 * 4 ^ (p - 2) + 1) *
      ((∑ i, ∫ t, D i t ^ 2 ∂μ i) ^ (p / 2) + ∑ i, ∫ t, D i t ^ p ∂μ i) := by
  have h2p : (2 : ENNReal) ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  refine (integral_abs_sub_integral_rpow_le_mul_add μ hp hφ hφp c hD hDp).trans ?_
  have h2 := integral_sq_sub_integral_le_sum_of_abs_sub_update_le μ hφ (hφp.mono_exponent h2p) c hD
    fun i => (hDp i).mono_exponent h2p
  have hH := (hφp.sub (memLp_const (∫ x, φ x ∂Measure.pi μ))).mono_exponent h2p
  have h3 := (integral_rpow_le_integral_rpow_rpow (sub_nonneg.2 hp) (by linarith : p - 2 ≤ 2)
    (.of_forall fun ω => abs_nonneg (φ ω - ∫ x, φ x ∂Measure.pi μ))
    (by simpa only [Real.rpow_two, sq_abs, Pi.sub_apply] using hH.integrable_sq)).2
  simp only [Real.rpow_two, sq_abs] at h3
  have hV : 0 ≤ ∑ i, ∫ t, D i t ^ 2 ∂μ i :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun t => sq_nonneg _
  have h4 := h3.trans (Real.rpow_le_rpow (integral_nonneg fun ω => sq_nonneg _) h2
    (by linarith : 0 ≤ (p - 2) / 2))
  have h5 := mul_le_mul_of_nonneg_left h4 hV
  rw [← Real.rpow_one_add' hV (by linarith), show 1 + (p - 2) / 2 = p / 2 by ring] at h5
  gcongr

section LinearForm

variable {ι : Type*} [Fintype ι] {κ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (κ i)]
  {x : ι → ℝ} {d m p : ℝ}

/-- The sum of the powers `|x i| ^ p` is at most `d ^ (p / 2)`, if `|x| ^ 2 ≤ d` and `p ≥ 2`. -/
theorem sum_abs_rpow_le_of_dotProduct_self_le (hp : 2 ≤ p) (hx : x ⬝ᵥ x ≤ d) :
    ∑ i, |x i| ^ p ≤ d ^ (p / 2) := by
  have h (i : ι) : |x i| ^ p = (x i * x i) ^ (p / 2) := by
    have e : p = (2 : ℕ) * (p / 2) := by
      push_cast
      ring
    rw [← abs_mul_abs_self (x i), ← sq, ← Real.rpow_natCast_mul (abs_nonneg _), ← e]
  simp only [h]
  exact (Real.sum_rpow_le_rpow_sum _ (fun i _ => mul_self_nonneg (x i)) (by linarith)).trans
    (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => mul_self_nonneg _) hx (by linarith))

omit [∀ i, IsProbabilityMeasure (κ i)] in
/-- The increments of a linear form of independent centered variables. -/
private theorem sum_integral_increment_dotProduct_le (hp : 2 ≤ p) (hx : x ⬝ᵥ x ≤ d) (hm : 0 ≤ m)
    (hκ2 : ∀ i, ∫ z, z ^ 2 ∂κ i ≤ 1) (hκp : ∀ i, ∫ z, |z| ^ p ∂κ i ≤ m) :
    ∑ i, ∫ t, (|x i| * |t|) ^ 2 ∂κ i ≤ d ∧
      ∑ i, ∫ t, (|x i| * |t|) ^ p ∂κ i ≤ m * d ^ (p / 2) := by
  constructor
  · simp only [mul_pow, sq_abs, integral_const_mul]
    exact (Finset.sum_le_sum fun i _ => (mul_le_of_le_one_right (sq_nonneg _) (hκ2 i)).trans_eq
      (sq _)).trans hx
  · simp only [Real.mul_rpow (abs_nonneg _) (abs_nonneg _), integral_const_mul]
    calc _ ≤ ∑ i, |x i| ^ p * m := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hκp i) (Real.rpow_nonneg (abs_nonneg _) p)
      _ = m * ∑ i, |x i| ^ p := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_abs_rpow_le_of_dotProduct_self_le hp hx) hm

/-- A linear form of independent centered variables has the mean `0`, is in `L ^ q`, and changes by
`|x i| |z i|` if the variable `i` is set to `0`. -/
private theorem dotProduct_centered [DecidableEq ι] {q : ENNReal} (hq : 1 ≤ q)
    (hκ : ∀ i, MemLp (fun z => z) q (κ i)) (hκ1 : ∀ i, ∫ z, z ∂κ i = 0) :
    MemLp (fun z => x ⬝ᵥ z) q (Measure.pi κ) ∧ ∫ z, x ⬝ᵥ z ∂Measure.pi κ = 0 ∧
      ∀ i (z : ι → ℝ), |x ⬝ᵥ z - x ⬝ᵥ update z i 0| ≤ |x i| * |z i| := by
  have hL (i : ι) : MemLp (fun z : ι → ℝ => x i * z i) q (Measure.pi κ) :=
    ((hκ i).comp_measurePreserving (measurePreserving_eval κ i)).const_mul (x i)
  refine ⟨memLp_finsetSum _ fun i _ => hL i, ?_, fun i z => le_of_eq ?_⟩
  · simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => (hL i).integrable hq]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := integral_comp_eval (μ := κ) (i := i) (f := fun z : ℝ => z) aestronglyMeasurable_id
    rw [integral_const_mul, h, hκ1, mul_zero]
  · rw [← dotProduct_sub, dotProduct, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      (by simp), ← abs_mul]
    simp

/-- **The moments of a linear form** of independent variables with mean `0`, second moment at most
`1` and absolute moment of the order `p ≥ 2` at most `m`. If `|x| ^ 2 ≤ d`, then the moment of the
order `p` of `x ⬝ᵥ z` is at most `(K ^ (p / 2) + K m) d ^ (p / 2)` with
`K = p ^ 2 4 ^ (p - 2) + 2`. -/
theorem integral_abs_dotProduct_rpow_le (hp : 2 ≤ p) (hx : x ⬝ᵥ x ≤ d) (hm : 0 ≤ m)
    (hκ : ∀ i, MemLp (fun z => z) (ENNReal.ofReal p) (κ i)) (hκ1 : ∀ i, ∫ z, z ∂κ i = 0)
    (hκ2 : ∀ i, ∫ z, z ^ 2 ∂κ i ≤ 1) (hκp : ∀ i, ∫ z, |z| ^ p ∂κ i ≤ m) :
    ∫ z, |x ⬝ᵥ z| ^ p ∂Measure.pi κ ≤ ((p ^ 2 * 4 ^ (p - 2) + 2) ^ (p / 2) +
      (p ^ 2 * 4 ^ (p - 2) + 2) * m) * d ^ (p / 2) := by
  classical
  obtain ⟨h1, h2, h3⟩ := dotProduct_centered (x := x)
    (ENNReal.one_le_ofReal.2 (one_le_two.trans hp)) hκ hκ1
  obtain ⟨h4, h5⟩ := sum_integral_increment_dotProduct_le hp hx hm hκ2 hκp
  have key := integral_abs_sub_integral_rpow_le κ hp (by simp only [dotProduct]; fun_prop) h1
    (fun _ => 0) (D := fun i t => |x i| * |t|) h3 fun i => (hκ i).abs.const_mul |x i|
  simp only [h2, sub_zero] at key
  refine key.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
    integral_nonneg fun t => sq_nonneg _) h4 (by linarith)) (by positivity))
      (mul_le_mul_of_nonneg_left h5 (by positivity))).trans_eq (by ring)

/-- **The moments of a linear form,** of an order `p` between `2` and `4`, with a smaller constant
than in `integral_abs_dotProduct_rpow_le`. The variables are independent with mean `0`, second
moment at most `1` and absolute moment of the order `p` at most `m`, and `|x| ^ 2 ≤ d`. -/
theorem integral_abs_dotProduct_rpow_le_of_le_four (hp : 2 ≤ p) (hp4 : p ≤ 4) (hx : x ⬝ᵥ x ≤ d)
    (hm : 0 ≤ m) (hκ : ∀ i, MemLp (fun z => z) (ENNReal.ofReal p) (κ i))
    (hκ1 : ∀ i, ∫ z, z ∂κ i = 0) (hκ2 : ∀ i, ∫ z, z ^ 2 ∂κ i ≤ 1)
    (hκp : ∀ i, ∫ z, |z| ^ p ∂κ i ≤ m) :
    ∫ z, |x ⬝ᵥ z| ^ p ∂Measure.pi κ ≤
      (p ^ 2 / 2 * 4 ^ (p - 2) + 1) * ((1 + m) * d ^ (p / 2)) := by
  classical
  obtain ⟨h1, h2, h3⟩ := dotProduct_centered (x := x)
    (ENNReal.one_le_ofReal.2 (one_le_two.trans hp)) hκ hκ1
  obtain ⟨h4, h5⟩ := sum_integral_increment_dotProduct_le hp hx hm hκ2 hκp
  have key := integral_abs_sub_integral_rpow_le_of_le_four κ hp hp4
    (by simp only [dotProduct]; fun_prop) h1
    (fun _ => 0) (D := fun i t => |x i| * |t|) h3 fun i => (hκ i).abs.const_mul |x i|
  simp only [h2, sub_zero] at key
  refine key.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (add_le_add (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
    integral_nonneg fun t => sq_nonneg _) h4 (by linarith)) h5).trans_eq (by ring)

/-- **The third absolute moment of a linear form** of independent variables with mean `0`, second
moment at most `1` and third absolute moment at most `m`. If `|x| ^ 2 ≤ d`, it is at most
`19 (1 + m) √d ^ 3`. -/
theorem integral_abs_dotProduct_pow_three_le (hx : x ⬝ᵥ x ≤ d) (hm : 0 ≤ m)
    (hκ : ∀ i, MemLp (fun z => z) 3 (κ i)) (hκ1 : ∀ i, ∫ z, z ∂κ i = 0)
    (hκ2 : ∀ i, ∫ z, z ^ 2 ∂κ i ≤ 1) (hκ3 : ∀ i, ∫ z, |z| ^ 3 ∂κ i ≤ m) :
    ∫ z, |x ⬝ᵥ z| ^ 3 ∂Measure.pi κ ≤ 19 * (1 + m) * √d ^ 3 := by
  have h := integral_abs_dotProduct_rpow_le_of_le_four (p := 3) (by norm_num) (by norm_num) hx hm
    (by simpa using hκ) hκ1 hκ2 (by simpa only [Real.rpow_ofNat] using hκ3)
  have h3 : d ^ (3 / 2 : ℝ) = √d ^ 3 := by
    have hd : 0 ≤ d := (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)).trans hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hd]
    norm_num
  rw [h3] at h
  simp only [Real.rpow_ofNat] at h
  norm_num at h
  linarith

end LinearForm

end MeasureTheory
