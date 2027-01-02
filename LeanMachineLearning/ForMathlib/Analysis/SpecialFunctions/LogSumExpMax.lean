/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Log-sum-exp and the maximum

For `f : α → ℝ` on a finite nonempty type and `β > 0`,
`max f ≤ β⁻¹ log ∑ₐ exp (β f a) ≤ β⁻¹ log |α| + max f`: the log-partition function at inverse
temperature `β` approximates the maximum (the ground-state energy) up to `β⁻¹ log |α|`. The second
part integrates this sandwich for a random function with integrable coordinates.

## Main declarations

* `max_le_inv_mul_log_sum_exp`, `inv_mul_log_sum_exp_le`, `abs_inv_mul_log_sum_exp_sub_max_le`.
* `MeasureTheory.integral_max_add_le_integral_max_prod`: an independent term with means at least
  `c` increases the mean maximum by at least `c`.
* `MeasureTheory.integrable_max`, `MeasureTheory.integrable_log_sum_exp`,
  `MeasureTheory.integrable_log_sum_exp_add_of_integrable`,
  `MeasureTheory.integral_max_le_inv_mul_integral_log_sum_exp`,
  `MeasureTheory.exists_integral_log_sum_exp_add_le`,
  `MeasureTheory.integral_log_sum_exp_le_inv_mul`,
  `MeasureTheory.inv_mul_integral_log_sum_exp_le`,
  `MeasureTheory.abs_inv_mul_integral_log_sum_exp_sub_integral_max_le`.
* `MeasureTheory.exists_integral_log_sum_exp_add_le`: a family of additional energies.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Eq. (1.7).
-/

@[expose] public section

open MeasureTheory Finset

section Deterministic

variable {α : Type*} [Fintype α] [Nonempty α] {β : ℝ}

/-- **Log-sum-exp, lower bound:** `max_a f a ≤ β⁻¹ log ∑ₐ exp (β f a)` for `β > 0`. -/
theorem max_le_inv_mul_log_sum_exp (hβ : 0 < β) (f : α → ℝ) :
    f.max ≤ β⁻¹ * Real.log (∑ a, Real.exp (β * f a)) := by
  obtain ⟨a, ha⟩ := exists_argmax f
  rw [le_inv_mul_iff₀ hβ, ← ha, mul_comm, ← Real.log_exp (f a * β)]
  exact Real.log_le_log (Real.exp_pos _)
    (Finset.single_le_sum (f := fun a => Real.exp (β * f a)) (fun _ _ => (Real.exp_pos _).le)
      (mem_univ a) |>.trans_eq' (by rw [mul_comm]))

/-- **Log-sum-exp, upper bound:** `β⁻¹ log ∑ₐ exp (β f a) ≤ β⁻¹ log |α| + max_a f a` for `β > 0`. -/
theorem inv_mul_log_sum_exp_le (hβ : 0 < β) (f : α → ℝ) :
    β⁻¹ * Real.log (∑ a, Real.exp (β * f a)) ≤ β⁻¹ * Real.log (Fintype.card α) + f.max := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hsum : ∑ a, Real.exp (β * f a) ≤ Fintype.card α * Real.exp (β * f.max) := by
    calc ∑ a, Real.exp (β * f a) ≤ ∑ _a : α, Real.exp (β * f.max) :=
          Finset.sum_le_sum fun a _ =>
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (f.le_max a) hβ.le)
      _ = Fintype.card α * Real.exp (β * f.max) := by simp
  have hpos : 0 < ∑ a, Real.exp (β * f a) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  calc β⁻¹ * Real.log (∑ a, Real.exp (β * f a))
      ≤ β⁻¹ * Real.log (Fintype.card α * Real.exp (β * f.max)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hpos hsum) (inv_nonneg.2 hβ.le)
    _ = β⁻¹ * Real.log (Fintype.card α) + f.max := by
        rw [Real.log_mul hcard (Real.exp_pos _).ne', Real.log_exp, mul_add,
          inv_mul_cancel_left₀ hβ.ne']

/-- The smooth approximation error: `|β⁻¹ log ∑ₐ exp (β f a) - max_a f a| ≤ β⁻¹ log |α|`. -/
theorem abs_inv_mul_log_sum_exp_sub_max_le (hβ : 0 < β) (f : α → ℝ) :
    |β⁻¹ * Real.log (∑ a, Real.exp (β * f a)) - f.max| ≤ β⁻¹ * Real.log (Fintype.card α) := by
  have hlog : 0 ≤ β⁻¹ * Real.log (Fintype.card α) :=
    mul_nonneg (inv_nonneg.2 hβ.le) (Real.log_natCast_nonneg _)
  exact abs_le.2 ⟨by linarith [max_le_inv_mul_log_sum_exp hβ f],
    by linarith [inv_mul_log_sum_exp_le hβ f]⟩

end Deterministic

namespace MeasureTheory

section Random

variable {α : Type*} [Fintype α] [Nonempty α] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {H : Ω → α → ℝ} {β : ℝ}

/-- The maximum of a random energy landscape with integrable coordinates is integrable, since
`|max_a H a| ≤ ∑ₐ |H a|`. No separate measurability hypothesis is needed. -/
theorem integrable_max (hint : ∀ a, Integrable (fun ω => H ω a) μ) :
    Integrable (fun ω => (H ω).max) μ := by
  have hm : AEStronglyMeasurable (fun ω => (H ω).max) μ :=
    (measurable_max.comp_aemeasurable
      (AEMeasurable.of_eval fun a => (hint a).aemeasurable)).aestronglyMeasurable
  refine Integrable.mono' (g := fun ω => ∑ b, |H ω b|)
    (integrable_finsetSum univ fun a _ => (hint a).abs) hm
    (ae_of_all _ fun ω => ?_)
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hle : ∀ a, |H ω a| ≤ ∑ b, |H ω b| := fun a =>
    Finset.single_le_sum (f := fun b => |H ω b|) (fun _ _ => abs_nonneg _) (mem_univ a)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [neg_abs_le (H ω a₀), (H ω).le_max a₀, hle a₀],
    Finset.sup'_le _ _ fun a _ => (le_abs_self _).trans (hle a)⟩

/-- **An independent term increases the mean maximum by at least its smallest mean** (Jensen's
inequality for the maximum): if `c ≤ 𝔼 G a` for all `a`, and `H` and `G` are independent, then
`𝔼 max H + c ≤ 𝔼 max (H + G)`. -/
theorem integral_max_add_le_integral_max_prod [IsProbabilityMeasure μ] {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν] {G : Ω' → α → ℝ} {c : ℝ}
    (hH : ∀ a, Integrable (fun ω => H ω a) μ) (hG : ∀ a, Integrable (fun ω => G ω a) ν)
    (hc : ∀ a, c ≤ ∫ ω, G ω a ∂ν) :
    ∫ ω, (H ω).max ∂μ + c ≤ ∫ p, Function.max (H p.1 + G p.2) ∂μ.prod ν := by
  have hi : Integrable (fun p : Ω × Ω' => Function.max (H p.1 + G p.2)) (μ.prod ν) :=
    integrable_max fun a => ((hH a).comp_fst ν).add ((hG a).comp_snd μ)
  have h1 : ∫ ω, ((H ω).max + c) ∂μ = ∫ ω, (H ω).max ∂μ + c := by
    rw [integral_add (integrable_max hH) (integrable_const c)]
    simp
  rw [integral_prod _ hi, ← h1]
  refine integral_mono_ae ((integrable_max hH).add (integrable_const c)) hi.integral_prod_left
    (hi.prod_right_ae.mono fun ω hω => ?_)
  refine le_sub_iff_add_le.1 (Finset.sup'_le _ _ fun a _ => le_sub_iff_add_le.2 ?_)
  calc H ω a + c ≤ ∫ ω', (H ω a + G ω' a) ∂ν := by
        rw [integral_add (integrable_const _) (hG a)]
        simpa using hc a
    _ ≤ _ := integral_mono ((integrable_const _).add (hG a)) hω fun ω' =>
        (H ω + G ω').le_max a

omit [Nonempty α] in
/-- The log-partition function of a random energy landscape with integrable coordinates is
integrable, using the integrable envelope `∑ a, |H ω a|`. No separate measurability hypothesis is
needed. At inverse temperature `β`, apply it to `fun a => (hint a).const_mul β`. -/
theorem integrable_log_sum_exp [IsFiniteMeasure μ]
    (hint : ∀ a, Integrable (fun ω => H ω a) μ) :
    Integrable (fun ω => Real.log (∑ a, Real.exp (H ω a))) μ :=
  integrable_log_sum_exp_of_abs_le (fun a => (hint a).aemeasurable)
    (integrable_finsetSum _ fun a _ => (hint a).abs)
    (ae_of_all _ fun ω a => Finset.single_le_sum (f := fun a => |H ω a|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a))

omit [Nonempty α] in
/-- **The mean free energy at a higher temperature is an upper bound.** For integrable functions
`H · a` and `0 < t ≤ 1` we have `𝔼 log ∑ a, exp (H a) ≤ t⁻¹ 𝔼 log ∑ a, exp (t H a)`. -/
theorem integral_log_sum_exp_le_inv_mul [IsFiniteMeasure μ]
    (hH : ∀ a, Integrable (fun ω => H ω a) μ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ ω, Real.log (∑ a, Real.exp (H ω a)) ∂μ ≤
      t⁻¹ * ∫ ω, Real.log (∑ a, Real.exp (t * H ω a)) ∂μ := by
  rcases isEmpty_or_nonempty α with hι | hι
  · simp
  rw [← integral_const_mul]
  exact integral_mono (integrable_log_sum_exp hH)
    ((integrable_log_sum_exp fun a => (hH a).const_mul t).const_mul _)
    fun ω => Finset.univ.log_sum_exp_le_inv_mul_log_sum_exp_mul (H ω) ht0 ht1

omit [Nonempty α] in
/-- Adding integrable functions `b a` to a random energy `H` keeps the log-partition function
integrable. Only `log ∑ₐ exp (H a)`, and not the energy `H`, has to be integrable. -/
theorem integrable_log_sum_exp_add_of_integrable {b : Ω → α → ℝ}
    (hH : ∀ a, AEMeasurable (fun ω => H ω a) μ)
    (hZ : Integrable (fun ω => Real.log (∑ a, Real.exp (H ω a))) μ)
    (hb : ∀ a, Integrable (fun ω => b ω a) μ) :
    Integrable (fun ω => Real.log (∑ a, Real.exp (H ω a + b ω a))) μ := by
  refine (hZ.abs.add (integrable_finsetSum univ fun a _ => (hb a).abs)).mono'
    (Finset.aemeasurable_fun_sum _ fun a _ =>
      ((hH a).add (hb a).aemeasurable).exp).log.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  simpa only [add_comm, Real.norm_eq_abs, Pi.add_apply] using abs_log_sum_exp_le (H ω) (b ω)

/-- **Smooth approximation, lower bound, in expectation:**
`𝔼 max_a H a ≤ β⁻¹ 𝔼 log ∑ₐ exp (β H a)` for `β > 0`. This is a pointwise comparison, so any
finite measure works. -/
theorem integral_max_le_inv_mul_integral_log_sum_exp [IsFiniteMeasure μ] (hβ : 0 < β)
    (hint : ∀ a, Integrable (fun ω => H ω a) μ) :
    ∫ ω, (H ω).max ∂μ ≤ β⁻¹ * ∫ ω, Real.log (∑ a, Real.exp (β * H ω a)) ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_max hint)
    ((integrable_log_sum_exp fun a => (hint a).const_mul β).const_mul _)
    fun ω => max_le_inv_mul_log_sum_exp hβ (H ω)

variable [IsProbabilityMeasure μ]

/-- **Smooth approximation, upper bound, in expectation:**
`β⁻¹ 𝔼 log ∑ₐ exp (β H a) ≤ β⁻¹ log |α| + 𝔼 max_a H a` for `β > 0`. -/
theorem inv_mul_integral_log_sum_exp_le (hβ : 0 < β)
    (hint : ∀ a, Integrable (fun ω => H ω a) μ) :
    β⁻¹ * ∫ ω, Real.log (∑ a, Real.exp (β * H ω a)) ∂μ ≤
      β⁻¹ * Real.log (Fintype.card α) + ∫ ω, (H ω).max ∂μ := by
  rw [← integral_const_mul]
  calc _ ≤ ∫ ω, (β⁻¹ * Real.log (Fintype.card α) + (H ω).max) ∂μ :=
        integral_mono ((integrable_log_sum_exp fun a => (hint a).const_mul β).const_mul _)
          ((integrable_const _).add (integrable_max hint))
          fun ω => inv_mul_log_sum_exp_le hβ (H ω)
    _ = _ := by rw [integral_add (integrable_const _) (integrable_max hint)]; simp

/-- **Smooth approximation error in expectation:**
`|β⁻¹ 𝔼 log ∑ₐ exp (β H a) - 𝔼 max_a H a| ≤ β⁻¹ log |α|`. -/
theorem abs_inv_mul_integral_log_sum_exp_sub_integral_max_le (hβ : 0 < β)
    (hint : ∀ a, Integrable (fun ω => H ω a) μ) :
    |β⁻¹ * ∫ ω, Real.log (∑ a, Real.exp (β * H ω a)) ∂μ - ∫ ω, (H ω).max ∂μ| ≤
      β⁻¹ * Real.log (Fintype.card α) := by
  have hlog : 0 ≤ β⁻¹ * Real.log (Fintype.card α) :=
    mul_nonneg (inv_nonneg.2 hβ.le) (Real.log_natCast_nonneg _)
  exact abs_le.2 ⟨by linarith [integral_max_le_inv_mul_integral_log_sum_exp hβ hint],
    by linarith [inv_mul_integral_log_sum_exp_le hβ hint]⟩

omit [Nonempty α] [IsProbabilityMeasure μ] in
/-- **Fewer configurations give a smaller expected log-partition function.**  If `ι : β → α` is
injective, then `𝔼 log ∑_b exp (H (ι b)) ≤ 𝔼 log ∑ₐ exp (H a)`. -/
theorem integral_log_sum_exp_comp_le_of_injective [IsFiniteMeasure μ] {β : Type*} [Fintype β]
    [Nonempty β] (hint : ∀ a, Integrable (fun ω => H ω a) μ) {ι : β → α}
    (hι : Function.Injective ι) :
    ∫ ω, Real.log (∑ b, Real.exp (H ω (ι b))) ∂μ ≤ ∫ ω, Real.log (∑ a, Real.exp (H ω a)) ∂μ := by
  refine integral_mono (integrable_log_sum_exp fun b => hint (ι b)) (integrable_log_sum_exp hint)
    fun ω => Real.log_le_log (Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty) ?_
  exact (Finset.sum_map univ ⟨ι, hι⟩ fun a => Real.exp (H ω a)).symm.trans_le
    (Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le)

/-- **Some member of a family of additional energies increases the expected log-partition
function by at most the annealed amount.** Let `g t`, `t ∈ T`, be finitely many
functions on the configurations such that the average over `t` of `exp (g t a)` is at most `C` for
every `a`. Then
`𝔼 log ∑ₐ exp (g t a + H a) ≤ 𝔼 log ∑ₐ exp (H a) + log C` for some `t`. -/
theorem exists_integral_log_sum_exp_add_le {T : Type*} [Fintype T] [Nonempty T] {g : T → α → ℝ}
    {C : ℝ} (hg : ∀ a, ∑ t, Real.exp (g t a) ≤ Fintype.card T * C)
    (hint : ∀ a, Integrable (fun ω => H ω a) μ) :
    ∃ t, ∫ ω, Real.log (∑ a, Real.exp (g t a + H ω a)) ∂μ ≤
      ∫ ω, Real.log (∑ a, Real.exp (H ω a)) ∂μ + Real.log C := by
  have hT : (0 : ℝ) < Fintype.card T := Nat.cast_pos.2 Fintype.card_pos
  have hC : 0 < C := pos_of_mul_pos_right ((Finset.sum_pos (fun _ _ => Real.exp_pos _)
    univ_nonempty).trans_le (hg (Classical.arbitrary α))) hT.le
  have hi (t : T) : Integrable (fun ω => Real.log (∑ a, Real.exp (g t a + H ω a))) μ :=
    integrable_log_sum_exp fun a => (integrable_const _).add (hint a)
  have hpt (ω : Ω) : ∑ t, Real.log (∑ a, Real.exp (g t a + H ω a)) ≤
      Fintype.card T * (Real.log (∑ a, Real.exp (H ω a)) + Real.log C) := by
    have hZ : 0 < ∑ a, Real.exp (H ω a) := Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
    have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ)
      (w := fun _ : T => (Fintype.card T : ℝ)⁻¹) (p := fun t => ∑ a, Real.exp (g t a + H ω a))
      (fun _ _ => by positivity) (by simp) fun t _ => Finset.sum_pos (fun _ _ => Real.exp_pos _)
        univ_nonempty
    simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
    rw [inv_mul_le_iff₀ hT] at hJ
    refine hJ.trans (mul_le_mul_of_nonneg_left ?_ hT.le)
    rw [← Real.log_mul hZ.ne' hC.ne', Finset.sum_comm]
    refine Real.log_le_log (mul_pos (by positivity) (Finset.sum_pos (fun a _ => Finset.sum_pos
      (fun _ _ => Real.exp_pos _) univ_nonempty) univ_nonempty)) ?_
    rw [inv_mul_le_iff₀ hT, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [Real.exp_add, ← Finset.sum_mul]
    linarith [mul_le_mul_of_nonneg_right (hg a) (Real.exp_pos (H ω a)).le]
  have h := integral_mono (integrable_finsetSum univ fun t _ => hi t)
    (((integrable_log_sum_exp hint).add (integrable_const _)).const_mul _) hpt
  simp only [Pi.add_apply] at h
  rw [integral_finsetSum _ fun t _ => hi t, integral_const_mul,
    integral_add (integrable_log_sum_exp hint) (integrable_const _), integral_const,
    probReal_univ, one_smul] at h
  obtain ⟨t, -, ht⟩ := Finset.exists_le_of_sum_le (s := univ) univ_nonempty
    (h.trans_eq (by simp [mul_add] : _ = ∑ _t : T,
      (∫ ω, Real.log (∑ a, Real.exp (H ω a)) ∂μ + Real.log C)))
  exact ⟨t, ht⟩

end Random

end MeasureTheory
