/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RademacherSmoothShift
import TauCeti.Probability.CentralLimitTheorem.Lindeberg
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.LocalLimit.DeMoivreLaplace

/-!
# Joint width–load limits of a Hebbian committee machine

In the Hebbian treelike committee machine with `K` branches, `r = N / K` inputs per branch and `P`
patterns, the preactivation of a branch on a stored pattern with label `y` is
`Sₙ / √(P r) + y √(r / P)`, where `Sₙ` is a sum of `n = (P - 1) r` independent signs (thesis
(7.14)–(7.15)). We study the joint limit in which `K → ∞` with `P / (K r) → α`.

* For activations with a bounded fourth derivative, the signal has the limit `y E g'(Z) / √α` for
  every `r ≥ 1`, that is, whenever `K ≤ N`: the thesis' claim holds in this class.
* With `K = N = P` and the Heaviside activation it has no limit, so the claim fails for general
  activations.

## Main results

* `ProbabilityTheory.tendsto_hebbianCommittee_signal_joint`: the joint limit for one branch.
* `ProbabilityTheory.tendsto_hebbianCommittee_signal_joint_readout`: the thesis (7.23) in the joint
  limit, `y ‖v‖₁ E g'(Z) / (K √α)`.
* `ProbabilityTheory.tendstoInDistribution_hebbianCommittee_joint`: the law of the internal field in
  the joint limit, for bounded activations with bounded derivatives.
* `ProbabilityTheory.tendsto_measureReal_hebbianCommittee_margin_joint`: the probability that a
  stored pattern is classified with margin `κ`, in the joint limit.
* `ProbabilityTheory.tendsto_hebbianCommittee_signal_two_mul`: the Heaviside limit is `1 / √(2π)`
  for odd `P`.
* `ProbabilityTheory.tendsto_hebbianCommittee_signal_two_mul_add_one`: it is `√(2 / π)` for even
  `P`.
* `ProbabilityTheory.not_exists_tendsto_hebbianCommittee_signal`: there is no limit.

## References

* J. A. Zavatone-Veth, *Exactly solvable models of neural networks*, PhD thesis, Harvard
  University, 2024, Section 7.3. The smoothness condition and the counterexample are not in the
  thesis.
-/

public section

open Filter MeasureTheory Real TauCeti.Probability
open scoped Topology Nat unitInterval

namespace ProbabilityTheory

private lemma tendsto_sqrt_div_of_tendsto_div_mul {ι : Type*} {l : Filter ι} {K r P : ι → ℕ}
    {α : ℝ} (hK : Tendsto K l atTop) (hr : ∀ᶠ i in l, r i ≠ 0)
    (hP : Tendsto (fun i => (P i : ℝ) / (K i * r i)) l (𝓝 α)) (hα : α ≠ 0) :
    Tendsto (fun i => √(K i) / P i) l (𝓝 0) := by
  have hK' : Tendsto (fun i => (√(K i))⁻¹) l (𝓝 0) :=
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hK)).inv_tendsto_atTop
  have hb := (hP.inv₀ hα).mul hK'
  rw [mul_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hb
  filter_upwards [hr, hK.eventually_ne_atTop 0] with i hri hKi
  have hK0 : (0 : ℝ) < K i := by positivity
  have hsq : √(K i) * √(K i) = (K i : ℝ) := mul_self_sqrt (by positivity)
  have h1 : (1 : ℝ) ≤ r i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hri
  have heq : ((P i : ℝ) / (K i * r i))⁻¹ * (√(K i))⁻¹ = √(K i) * r i / P i := by
    rw [inv_div, ← div_eq_mul_inv, div_right_comm]
    congr 1
    rw [div_eq_iff (sqrt_pos.2 hK0).ne', mul_right_comm, hsq]
  rw [heq]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1) (by positivity)

private lemma tendsto_patterns_atTop {ι : Type*} {l : Filter ι} {K r P : ι → ℕ} {α : ℝ}
    (hK : Tendsto K l atTop) (hr : ∀ᶠ i in l, r i ≠ 0)
    (hP : Tendsto (fun i => (P i : ℝ) / (K i * r i)) l (𝓝 α)) (hα : 0 < α) :
    Tendsto (fun i => (P i : ℝ)) l atTop := by
  have hKr : Tendsto (fun i => (K i : ℝ) * r i) l atTop := by
    refine tendsto_atTop_mono' l ?_ (tendsto_natCast_atTop_atTop.comp hK)
    filter_upwards [hr] with i hri
    exact le_mul_of_one_le_right (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hri)
  refine (hP.pos_mul_atTop hα hKr).congr' ?_
  filter_upwards [hKr.eventually_gt_atTop 0] with i hi
  exact div_mul_cancel₀ _ hi.ne'

/-- The exact crosstalk normalisation: `√((P - 1) / P) Sₙ / √n = Sₙ / √(P r)` for
`n = (P - 1) r`. -/
private lemma sqrt_mul_div_sqrt_pred_mul {P r : ℕ} (hP : 2 ≤ P) (hr : r ≠ 0) (S : ℝ) :
    √(1 - (P : ℝ)⁻¹) * (S / √(((P - 1) * r : ℕ) : ℝ)) = S / √(P * r) := by
  have h2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have h1 : (0 : ℝ) < (P : ℝ) - 1 := by linarith
  have hr0 : (0 : ℝ) < r := by positivity
  have hc : √(1 - (P : ℝ)⁻¹) / √(((P - 1) * r : ℕ) : ℝ) = (√(P * r))⁻¹ := by
    rw [← sqrt_div (sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))), ← sqrt_inv]
    congr 1
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    have : (P : ℝ) ≠ 0 := by positivity
    field_simp
  rw [mul_div_left_comm, hc, ← div_eq_mul_inv]

private lemma abs_sqrt_one_sub_inv_sub_one_le {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1) :
    |√(1 - u) - 1| ≤ u := by
  have h1 : 1 - u ≤ √(1 - u) := le_sqrt_of_sq_le (by nlinarith)
  have h3 : √(1 - u) ≤ 1 := sqrt_le_one.2 (by linarith)
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith

/-- **The signal of a branch in the joint limit**, for activations with `|g⁽⁴⁾| ≤ M` and `g'` of
polynomial growth: with `K → ∞`, `r ≥ 1` inputs per branch and `P / (K r) → α > 0`,
`√K (E g(Sₙ / √(P r) + y √(r / P)) - E g(Z)) → y E g'(Z) / √α` where `n = (P - 1) r`. -/
theorem tendsto_hebbianCommittee_signal_joint {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) {A M : ℝ} {p : ℕ}
    (hA : ∀ x, |deriv g x| ≤ A * (1 + |x|) ^ p) (hM : ∀ x, |iteratedDeriv 4 g x| ≤ M)
    {K r P : ι → ℕ} {α : ℝ} (hα : 0 < α) (hK : Tendsto K l atTop) (hr : ∀ᶠ i in l, r i ≠ 0)
    (hP : Tendsto (fun i => (P i : ℝ) / (K i * r i)) l (𝓝 α)) (y : ℝ) :
    Tendsto (fun i => √(K i) *
      ((∫ ω, g ((∑ j, ω j) / √(P i * r i) + y * √(r i / P i))
          ∂(Measure.pi fun _ : Fin ((P i - 1) * r i) => rademacherMeasure)) -
        ∫ x, g x ∂(gaussianReal 0 1))) l
      (𝓝 (y / √α * ∫ x, deriv g x ∂(gaussianReal 0 1))) := by
  have hPr := tendsto_patterns_atTop hK hr hP hα
  have h2 : ∀ᶠ i in l, 2 ≤ P i :=
    (hPr.eventually_ge_atTop 2).mono fun i hi => by exact_mod_cast hi
  have hPinv : Tendsto (fun i => ((P i : ℝ))⁻¹) l (𝓝 0) := hPr.inv_tendsto_atTop
  have hsq := tendsto_sqrt_div_of_tendsto_div_mul hK hr hP hα.ne'
  have hrP : Tendsto (fun i => (r i : ℝ) / P i) l (𝓝 0) := by
    have := (hP.inv₀ hα.ne').mul
      (tendsto_natCast_atTop_atTop.comp hK : Tendsto (fun i => (K i : ℝ)) l atTop).inv_tendsto_atTop
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hK.eventually_ne_atTop 0] with i hi
    have : (K i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hi
    simp only [Function.comp_apply, Pi.inv_apply, inv_div]
    field_simp
  have hc : Tendsto (fun i => √(1 - (P i : ℝ)⁻¹)) l (𝓝 1) := by
    simpa using (hPinv.const_sub 1).sqrt
  have hkd : Tendsto (fun i => √(K i) * (y * √(r i / P i))) l (𝓝 (y / √α)) := by
    have := ((hP.inv₀ hα.ne').sqrt).const_mul y
    rw [sqrt_inv, ← div_eq_mul_inv] at this
    refine this.congr fun i => ?_
    rw [inv_div, mul_left_comm, ← sqrt_mul (Nat.cast_nonneg _), mul_div_assoc]
  have hkc : Tendsto (fun i => √(K i) * (√(1 - (P i : ℝ)⁻¹) - 1)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsq
    filter_upwards [h2] with i hi
    have hu : (P i : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast le_of_lt hi)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sqrt_nonneg _), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (abs_sqrt_one_sub_inv_sub_one_le (by positivity) hu)
      (sqrt_nonneg _)
  have hkn : Tendsto (fun i => √(K i) / (((P i - 1) * r i : ℕ) : ℝ)) l (𝓝 0) := by
    have := hsq.const_mul 2
    rw [mul_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ this
    filter_upwards [h2, hr] with i hi hri
    have h1 : (1 : ℝ) ≤ r i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hri
    have h2' : (2 : ℝ) ≤ P i := by exact_mod_cast hi
    have hcast : (((P i - 1) * r i : ℕ) : ℝ) = ((P i : ℝ) - 1) * r i := by
      simp only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ P i by omega), Nat.cast_one]
    have h4 : (P i : ℝ) ≤ 2 * ((P i - 1) * r i) := by nlinarith
    rw [hcast, ← mul_div_assoc, div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 (sqrt_nonneg (K i : ℝ))]
  have hn : ∀ᶠ i in l, (P i - 1) * r i ≠ 0 := by
    filter_upwards [h2, hr] with i hi hri
    exact mul_ne_zero (by omega) hri
  refine (tendsto_mul_integral_comp_sum_rademacher_sub hg hA hM hn hc
    (by simpa using hrP.sqrt.const_mul y) hkd hkc hkn).congr' ?_
  filter_upwards [h2, hr] with i hi hri
  congr 2
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [sqrt_mul_div_sqrt_pred_mul hi hri]

/-- **The mean internal field in the joint limit** (thesis (7.23)): for bounded readouts `v`,
`∑ⱼ vⱼ / √K (E g(Cⱼ + sⱼ y √(r / P)) - E g(Z))` differs from `y ‖v‖₁ E g'(Z) / (K √α)` by `o(1)`,
where `sⱼ` is the sign of `vⱼ` and the law of the crosstalk `Cⱼ` is symmetric. -/
theorem tendsto_hebbianCommittee_signal_joint_readout {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) {A M B : ℝ} {p : ℕ}
    (hA : ∀ x, |deriv g x| ≤ A * (1 + |x|) ^ p) (hM : ∀ x, |iteratedDeriv 4 g x| ≤ M)
    {K r P : ι → ℕ} {α : ℝ} (hα : 0 < α) (hK : Tendsto K l atTop) (hr : ∀ᶠ i in l, r i ≠ 0)
    (hP : Tendsto (fun i => (P i : ℝ) / (K i * r i)) l (𝓝 α)) (y : ℝ)
    (v : ∀ i, Fin (K i) → ℝ) (hv : ∀ i j, |v i j| ≤ B) :
    Tendsto (fun i => (∑ j, v i j / √(K i) *
      ((∫ ω, g ((∑ m, ω m) / √(P i * r i) + (if 0 ≤ v i j then y else -y) * √(r i / P i))
          ∂(Measure.pi fun _ : Fin ((P i - 1) * r i) => rademacherMeasure)) -
        ∫ x, g x ∂(gaussianReal 0 1))) -
      y / √α * (∫ x, deriv g x ∂(gaussianReal 0 1)) * ((∑ j, |v i j|) / K i)) l (𝓝 0) := by
  set F : ι → ℝ → ℝ := fun i z => √(K i) *
    ((∫ ω, g ((∑ m, ω m) / √(P i * r i) + z * √(r i / P i))
        ∂(Measure.pi fun _ : Fin ((P i - 1) * r i) => rademacherMeasure)) -
      ∫ x, g x ∂(gaussianReal 0 1)) with hF
  set b := y / √α * ∫ x, deriv g x ∂(gaussianReal 0 1) with hb
  have hp : Tendsto (fun i => |F i y - b|) l (𝓝 0) := by
    have h : Tendsto (fun i => F i y) l (𝓝 b) :=
      tendsto_hebbianCommittee_signal_joint hg hA hM hα hK hr hP y
    have := (h.sub_const b).abs
    rwa [sub_self, abs_zero] at this
  have hm : Tendsto (fun i => |F i (-y) + b|) l (𝓝 0) := by
    have h : Tendsto (fun i => F i (-y)) l (𝓝 (-y / √α * ∫ x, deriv g x ∂(gaussianReal 0 1))) :=
      tendsto_hebbianCommittee_signal_joint hg hA hM hα hK hr hP (-y)
    rw [neg_div, neg_mul, ← hb] at h
    have := (h.add_const b).abs
    rwa [neg_add_cancel, abs_zero] at this
  refine squeeze_zero_norm' ?_ (mul_zero B ▸ add_zero (0 : ℝ) ▸ (hp.add hm).const_mul B)
  filter_upwards [hK.eventually_ne_atTop 0] with i hi
  have hK0 : (0 : ℝ) < K i := by positivity
  have hB : 0 ≤ B := (abs_nonneg _).trans (hv i ⟨0, Nat.pos_of_ne_zero hi⟩)
  have hterm (j : Fin (K i)) :
      |v i j / √(K i) * ((∫ ω, g ((∑ m, ω m) / √(P i * r i) +
          (if 0 ≤ v i j then y else -y) * √(r i / P i))
            ∂(Measure.pi fun _ : Fin ((P i - 1) * r i) => rademacherMeasure)) -
          ∫ x, g x ∂(gaussianReal 0 1)) - b * (|v i j| / K i)| ≤
        B * (|F i y - b| + |F i (-y) + b|) / K i := by
    have heq (z : ℝ) : v i j / √(K i) * ((∫ ω, g ((∑ m, ω m) / √(P i * r i) + z * √(r i / P i))
        ∂(Measure.pi fun _ : Fin ((P i - 1) * r i) => rademacherMeasure)) -
          ∫ x, g x ∂(gaussianReal 0 1)) = v i j * F i z / K i := by
      have hX (X : ℝ) : v i j / √(K i) * X * K i = v i j * (√(K i) * X) := by
        calc v i j / √(K i) * X * K i = v i j * ((K i : ℝ) / √(K i)) * X := by ring
          _ = v i j * (√(K i) * X) := by rw [div_sqrt, mul_assoc]
      rw [eq_div_iff hK0.ne']
      simp only [hF, hX]
    simp only [heq, mul_div_assoc', ← sub_div, abs_div, abs_of_pos hK0]
    refine div_le_div_of_nonneg_right ?_ hK0.le
    split_ifs with h
    · simp only [abs_of_nonneg h,
        show v i j * F i y - b * v i j = v i j * (F i y - b) by ring, abs_mul]
      exact mul_le_mul ((le_abs_self _).trans (hv i j)) (le_add_of_nonneg_right (abs_nonneg _))
        (abs_nonneg _) hB
    · rw [abs_of_neg (not_le.1 h),
        show v i j * F i (-y) - b * -v i j = v i j * (F i (-y) + b) by ring, abs_mul]
      exact mul_le_mul (hv i j) (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _) hB
  simp only [Real.norm_eq_abs]
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hterm j).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ hK0.ne']

private lemma abs_iteratedDeriv_sq_le {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) {M : ℝ}
    (hM : ∀ k ≤ 4, ∀ x, |iteratedDeriv k g x| ≤ M) (x : ℝ) :
    |iteratedDeriv 4 (g * g) x| ≤ 16 * M ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by norm_num) 0)
  have hg' : ContDiffAt ℝ (4 : ℕ) g x := hg.contDiffAt
  rw [iteratedDeriv_mul hg' hg']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (i : ℕ) (hi : i ∈ Finset.range (4 + 1)) :
      |((4 : ℕ).choose i : ℝ) * iteratedDeriv i g x * iteratedDeriv (4 - i) g x| ≤
        ((4 : ℕ).choose i : ℝ) * M ^ 2 := by
    rw [Finset.mem_range] at hi
    simp only [abs_mul, Nat.abs_cast]
    rw [mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hM i (by omega) x) (hM _ (by omega) x)
      (abs_nonneg _) hM0) (by positivity)
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  norm_num

/-- The variance of the branch output converges to the Gaussian variance. -/
private lemma tendsto_variance_hebbianBranch {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) {M : ℝ}
    (hM : ∀ k ≤ 4, ∀ x, |iteratedDeriv k g x| ≤ M) {K r P : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hK : Tendsto K atTop atTop) (hr : ∀ᶠ i in atTop, r i ≠ 0)
    (hP : Tendsto (fun i => (P i : ℝ) / (K i * r i)) atTop (𝓝 α)) (y : ℝ) :
    Tendsto (fun i => Var[fun ω => g ((∑ m, ω m) / √(P i * r i) + y * √(r i / P i));
        Measure.pi fun _ : Fin ((P i - 1) * r i) => rademacherMeasure]) atTop
      (𝓝 Var[g; gaussianReal 0 1]) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by norm_num) 0)
  have h0 (x : ℝ) : |g x| ≤ M := by simpa using hM 0 (by norm_num) x
  have h1 (x : ℝ) : |deriv g x| ≤ M := by simpa using hM 1 (by norm_num) x
  have hgd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hsqrt : Tendsto (fun i => (√(K i))⁻¹) atTop (𝓝 0) :=
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hK)).inv_tendsto_atTop
  have hconv {h : ℝ → ℝ} (hh : ContDiff ℝ 4 h) {A M' : ℝ}
      (hA : ∀ x, |deriv h x| ≤ A * (1 + |x|) ^ 0) (hM' : ∀ x, |iteratedDeriv 4 h x| ≤ M') :
      Tendsto (fun i => ∫ ω, h ((∑ m, ω m) / √(P i * r i) + y * √(r i / P i))
          ∂(Measure.pi fun _ : Fin ((P i - 1) * r i) => rademacherMeasure)) atTop
        (𝓝 (∫ x, h x ∂(gaussianReal 0 1))) := by
    have := (tendsto_hebbianCommittee_signal_joint hh hA hM' hα hK hr hP y).mul hsqrt
    rw [mul_zero] at this
    refine tendsto_sub_nhds_zero_iff.1 (this.congr' ?_)
    filter_upwards [hK.eventually_ne_atTop 0] with i hi
    have : √(K i) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    field_simp
  have hmean := hconv hg (A := M) (M' := M) (by simpa using h1) (hM 4 le_rfl)
  have hsq := hconv (hg.mul hg) (A := 2 * M ^ 2) (M' := 16 * M ^ 2) (fun x => by
    rw [pow_zero, mul_one, deriv_fun_mul (hgd x) (hgd x)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul (h1 x) (h0 x) (abs_nonneg _) hM0]) (abs_iteratedDeriv_sq_le hg hM)
  have hvar {Ω₀ : Type} [MeasurableSpace Ω₀] (ρ : Measure Ω₀) [IsProbabilityMeasure ρ]
      {X : Ω₀ → ℝ} (hX : Measurable X) : Var[fun ω => g (X ω); ρ] =
        ∫ ω, (g * g) (X ω) ∂ρ - (∫ ω, g (X ω) ∂ρ) ^ 2 := by
    have := hg.continuous
    rw [variance_eq_sub (MemLp.of_bound (by fun_prop) M (ae_of_all _ fun ω => h0 _))]
    simp only [Pi.pow_apply, Pi.mul_apply, sq]
  have hlim : Var[g; gaussianReal 0 1] =
      ∫ x, (g * g) x ∂(gaussianReal 0 1) - (∫ x, g x ∂(gaussianReal 0 1)) ^ 2 :=
    hvar (gaussianReal 0 1) measurable_id
  rw [hlim]
  exact (hsq.sub (hmean.pow 2)).congr fun i => (hvar _ (by fun_prop)).symm

/-- A weighted average of two-valued quantities that both converge to `V`. -/
private lemma tendsto_sum_sq_mul_ite_div {K : ℕ → ℕ} {v : ∀ i, Fin (K i) → ℝ} {B τ V : ℝ}
    (hK : Tendsto K atTop atTop) (hv : ∀ i j, |v i j| ≤ B)
    (hτ : Tendsto (fun i => (∑ j, v i j ^ 2) / K i) atTop (𝓝 τ)) {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 V)) (hb : Tendsto b atTop (𝓝 V)) :
    Tendsto (fun i => (∑ j, v i j ^ 2 * if 0 ≤ v i j then a i else b i) / K i) atTop
      (𝓝 (τ * V)) := by
  have h0 : Tendsto (fun i => (∑ j, v i j ^ 2 * ((if 0 ≤ v i j then a i else b i) - V)) / K i)
      atTop (𝓝 0) := by
    have hbound : Tendsto (fun i => B ^ 2 * (|a i - V| + |b i - V|)) atTop (𝓝 0) := by
      have h := ((ha.sub_const V).abs.add (hb.sub_const V).abs).const_mul (B ^ 2)
      simpa using h
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [hK.eventually_ne_atTop 0] with i hi
    have hK0 : (0 : ℝ) < K i := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hK0, div_le_iff₀ hK0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans_eq
      (show ∑ _j : Fin (K i), B ^ 2 * (|a i - V| + |b i - V|) = _ by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_comm]))
    rw [abs_mul, abs_pow]
    refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hv i j) 2) ?_ (abs_nonneg _)
      (sq_nonneg _)
    split_ifs
    exacts [le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_left (abs_nonneg _)]
  have := h0.add (hτ.mul_const V)
  rw [zero_add] at this
  refine this.congr fun i => ?_
  rw [div_mul_eq_mul_div, Finset.sum_mul, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The variance of the internal field, divided by the width, tends to `τ² Var g(Z)`. -/
private lemma tendsto_variance_hebbianField_div {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) {M B τ : ℝ}
    (hM : ∀ k ≤ 4, ∀ x, |iteratedDeriv k g x| ≤ M) {K r P : ℕ → ℕ} {α : ℝ} (hα : 0 < α)
    (hK : Tendsto K atTop atTop) (hr : ∀ᶠ i in atTop, r i ≠ 0)
    (hP : Tendsto (fun i => (P i : ℝ) / (K i * r i)) atTop (𝓝 α)) (y : ℝ)
    {v : ∀ i, Fin (K i) → ℝ} (hv : ∀ i j, |v i j| ≤ B)
    (hτ : Tendsto (fun i => (∑ j, v i j ^ 2) / K i) atTop (𝓝 τ)) :
    Tendsto (fun i => (∑ j, Var[fun ω : Fin (K i) → Fin ((P i - 1) * r i) → ℝ =>
          v i j * g ((∑ m, ω j m) / √(P i * r i) +
            (if 0 ≤ v i j then y else -y) * √(r i / P i));
        Measure.pi fun _ : Fin (K i) =>
          Measure.pi fun _ : Fin ((P i - 1) * r i) => rademacherMeasure]) / K i) atTop
      (𝓝 (τ * Var[g; gaussianReal 0 1])) := by
  have hgc := hg.continuous
  refine (tendsto_sum_sq_mul_ite_div hK hv hτ (tendsto_variance_hebbianBranch hg hM hα hK hr hP y)
    (tendsto_variance_hebbianBranch hg hM hα hK hr hP (-y))).congr fun i => ?_
  refine congrArg (· / (K i : ℝ)) (Finset.sum_congr rfl fun j _ => ?_)
  set z := if 0 ≤ v i j then y else -y with hz
  set G : (Fin ((P i - 1) * r i) → ℝ) → ℝ := fun η =>
    g ((∑ m, η m) / √(P i * r i) + z * √(r i / P i)) with hG
  have hGm : Measurable G := by fun_prop
  have hcomp := (measurePreserving_eval (fun _ : Fin (K i) =>
    Measure.pi fun _ : Fin ((P i - 1) * r i) => rademacherMeasure) j).variance_fun_comp
      hGm.aemeasurable
  have hfun : (fun ω : Fin (K i) → Fin ((P i - 1) * r i) → ℝ =>
      g ((∑ m, ω j m) / √(P i * r i) + z * √(r i / P i))) = fun ω => G (ω j) := rfl
  simp only [variance_const_mul, hfun, hcomp]
  simp only [hG, hz]
  split_ifs <;> rfl

/-- Recombining the standardised sum: `√(s / K) (∑ⱼ (vⱼ Xⱼ - vⱼ mⱼ) / √s) + μ`. -/
private lemma sum_div_sqrt_mul_sub_eq {κ : Type*} [Fintype κ] {s K c : ℝ} (hs : 0 < s)
    (v X m : κ → ℝ) :
    ∑ j, v j / √K * (X j - c) =
      √(s / K) * ((∑ j, (v j * X j - v j * m j)) / √s) + ∑ j, v j / √K * (m j - c) := by
  have : √s ≠ 0 := (sqrt_pos.2 hs).ne'
  have hscale : √(s / K) * ((∑ j, (v j * X j - v j * m j)) / √s) =
      (∑ j, (v j * X j - v j * m j)) / √K := by
    rw [sqrt_div hs.le]
    field_simp
  rw [hscale, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The standardised sum of independent bounded functions of the blocks of a product space, whose
variances add up to infinity, is asymptotically standard Gaussian. -/
private lemma tendstoInDistribution_sum_comp_eval_div_sqrt {κ : ℕ → Type*} [∀ i, Fintype (κ i)]
    {Ω : ℕ → Type*} [∀ i, MeasurableSpace (Ω i)] (ρ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (ρ i)] {G : ∀ i, κ i → Ω i → ℝ} (hG : ∀ i j, Measurable (G i j))
    {C : ℝ} (hC : ∀ i j η, |G i j η| ≤ C)
    (hvar : Tendsto (fun i => ∑ j, Var[fun ω : κ i → Ω i => G i j (ω j);
      Measure.pi fun _ => ρ i]) atTop atTop) :
    TendstoInDistribution
      (fun i (ω : κ i → Ω i) => (∑ j, (G i j (ω j) - ∫ η, G i j η ∂ρ i)) /
        √(∑ j, Var[fun ω : κ i → Ω i => G i j (ω j); Measure.pi fun _ => ρ i])) atTop id
      (fun i => Measure.pi fun _ : κ i => ρ i) (gaussianReal 0 1) := by
  have hE (i : ℕ) (j : κ i) : ∫ ω : κ i → Ω i, G i j (ω j) ∂(Measure.pi fun _ => ρ i) =
      ∫ η, G i j η ∂ρ i :=
    integral_comp_eval (μ := fun _ : κ i => ρ i) (hG i j).aestronglyMeasurable
  have h := HasLaw.tendstoInDistribution_sum_sub_div_sqrt_of_abs_sub_le (ι := κ)
    (X := fun i j (ω : κ i → Ω i) => G i j (ω j)) (P := fun i => Measure.pi fun _ : κ i => ρ i)
    (Y := id) (HasLaw.id (μ := gaussianReal 0 1))
    (fun i => iIndepFun_pi (X := G i) fun j => (hG i j).aemeasurable)
    (fun i j => ((hG i j).comp (measurable_pi_apply j)).aemeasurable)
    (C := 2 * C) (fun i j => ae_of_all _ fun ω => ?_) hvar
  · simpa only [hE] using h
  · rw [hE, two_mul]
    refine (abs_sub _ _).trans (add_le_add (hC _ _ _) ?_)
    have := norm_integral_le_of_norm_le_const (μ := ρ i) (f := G i j) (C := C)
      (ae_of_all _ fun η => by rw [Real.norm_eq_abs]; exact hC i j η)
    simpa using this

/-- **The internal field of the Hebbian committee in the joint limit** (thesis, Section 7.3): for
`g` with bounded derivatives up to order four, `‖v‖₁ / K → a`, `‖v‖² / K → τ²` and
`τ² Var g(Z) > 0`, the field `∑ⱼ vⱼ / √K (g(Cⱼ + sⱼ y √(r / P)) - E g(Z))` converges in
distribution to `N(y a E g'(Z) / √α, τ² Var g(Z))`, for every `r = N / K ≥ 1`. -/
theorem tendstoInDistribution_hebbianCommittee_joint {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g)
    {M B α τ a : ℝ} (hM : ∀ k ≤ 4, ∀ x, |iteratedDeriv k g x| ≤ M) {K r P : ℕ → ℕ}
    (hα : 0 < α) (hK : Tendsto K atTop atTop) (hr : ∀ᶠ i in atTop, r i ≠ 0)
    (hP : Tendsto (fun i => (P i : ℝ) / (K i * r i)) atTop (𝓝 α)) (y : ℝ)
    (v : ∀ i, Fin (K i) → ℝ) (hv : ∀ i j, |v i j| ≤ B)
    (ha : Tendsto (fun i => (∑ j, |v i j|) / K i) atTop (𝓝 a))
    (hτ : Tendsto (fun i => (∑ j, v i j ^ 2) / K i) atTop (𝓝 τ))
    (hpos : 0 < τ * Var[g; gaussianReal 0 1]) :
    TendstoInDistribution
      (fun i (ω : Fin (K i) → Fin ((P i - 1) * r i) → ℝ) => ∑ j, v i j / √(K i) *
        (g ((∑ m, ω j m) / √(P i * r i) + (if 0 ≤ v i j then y else -y) * √(r i / P i)) -
          ∫ x, g x ∂(gaussianReal 0 1))) atTop
      (fun x => √(τ * Var[g; gaussianReal 0 1]) * x +
        y / √α * (∫ x, deriv g x ∂(gaussianReal 0 1)) * a)
      (fun i => Measure.pi fun _ : Fin (K i) =>
        Measure.pi fun _ : Fin ((P i - 1) * r i) => rademacherMeasure)
      (gaussianReal 0 1) := by
  have h0 (x : ℝ) : |g x| ≤ M := by simpa using hM 0 (by norm_num) x
  have h1 (x : ℝ) : |deriv g x| ≤ M * (1 + |x|) ^ 0 := by simpa using hM 1 (by norm_num) x
  have hgc := hg.continuous
  set G : ∀ i, Fin (K i) → (Fin ((P i - 1) * r i) → ℝ) → ℝ := fun i j η =>
    g ((∑ m, η m) / √(P i * r i) + (if 0 ≤ v i j then y else -y) * √(r i / P i)) with hG
  set ρ : ∀ i, Measure (Fin ((P i - 1) * r i) → ℝ) := fun i =>
    Measure.pi fun _ => rademacherMeasure with hρ
  have hρp (i : ℕ) : IsProbabilityMeasure (ρ i) := by rw [hρ]; infer_instance
  have hGm (i : ℕ) (j : Fin (K i)) : Measurable (G i j) := by
    rw [hG]
    fun_prop
  have hGb (i : ℕ) (j : Fin (K i)) (η : Fin ((P i - 1) * r i) → ℝ) : |v i j * G i j η| ≤ B * M := by
    rw [abs_mul]
    exact mul_le_mul (hv i j) (h0 _) (abs_nonneg _) ((abs_nonneg _).trans (hv i j))
  set s2 : ℕ → ℝ := fun i => ∑ j, Var[fun ω => v i j * G i j (ω j);
    Measure.pi fun _ : Fin (K i) => ρ i] with hs2
  have hs2K : Tendsto (fun i => s2 i / K i) atTop (𝓝 (τ * Var[g; gaussianReal 0 1])) :=
    tendsto_variance_hebbianField_div hg hM hα hK hr hP y hv hτ
  have hs2top : Tendsto s2 atTop atTop := by
    refine (hs2K.pos_mul_atTop hpos (tendsto_natCast_atTop_atTop.comp hK)).congr' ?_
    filter_upwards [hK.eventually_ne_atTop 0] with i hi
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hi)
  have hclt := tendstoInDistribution_sum_comp_eval_div_sqrt ρ (G := fun i j η => v i j * G i j η)
    (fun i j => (hGm i j).const_mul _) hGb hs2top
  have hsK : Tendsto (fun i => √(s2 i / K i)) atTop (𝓝 (√(τ * Var[g; gaussianReal 0 1]))) :=
    hs2K.sqrt
  set μm : ℕ → ℝ := fun i => ∑ j, v i j / √(K i) *
    ((∫ η, G i j η ∂ρ i) - ∫ x, g x ∂(gaussianReal 0 1)) with hμm
  have hμ : Tendsto μm atTop (𝓝 (y / √α * (∫ x, deriv g x ∂(gaussianReal 0 1)) * a)) := by
    have := (tendsto_hebbianCommittee_signal_joint_readout hg h1 (hM 4 le_rfl) hα hK hr hP y v
      hv).add (ha.const_mul (y / √α * ∫ x, deriv g x ∂(gaussianReal 0 1)))
    rw [zero_add] at this
    exact this.congr fun i => sub_add_cancel _ _
  have hW : TauCeti.TendstoInProbability
      (fun i => Measure.pi fun _ : Fin (K i) => ρ i)
      (fun i (_ : Fin (K i) → Fin ((P i - 1) * r i) → ℝ) => (√(s2 i / K i), μm i)) atTop
      (√(τ * Var[g; gaussianReal 0 1]),
        y / √α * (∫ x, deriv g x ∂(gaussianReal 0 1)) * a) :=
    TauCeti.TendstoInProbability.of_tendsto_center (hsK.prodMk_nhds hμ) fun ε hε => by
      simp [hε.not_ge]
  have hslutsky := (hclt.prodMk_of_tendstoInProbability (fun i => aemeasurable_const)
    hW).continuous_comp (g := fun q : ℝ × ℝ × ℝ => q.2.1 * q.1 + q.2.2) (by fun_prop)
  refine ⟨fun i => (by fun_prop : Measurable _).aemeasurable, hslutsky.aemeasurable_limit,
    hslutsky.tendsto.congr' ?_⟩
  filter_upwards [hs2top.eventually_gt_atTop 0, hK.eventually_ne_atTop 0] with i hi hKi
  refine Subtype.ext (Measure.map_congr (ae_of_all _ fun ω => ?_))
  simp only [integral_const_mul]
  exact (sum_div_sqrt_mul_sub_eq hi (v i) (fun j => G i j (ω j))
    (fun j => ∫ η, G i j η ∂ρ i)).symm

/-- **The margin probability in the joint limit** (thesis (7.9)): for a label `y = ±1`, the limit
of the probability of margin at least `κ` does not depend on `y`. -/
theorem tendsto_measureReal_hebbianCommittee_margin_joint {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g)
    {M B α τ a y : ℝ} (hM : ∀ k ≤ 4, ∀ x, |iteratedDeriv k g x| ≤ M) {K r P : ℕ → ℕ}
    (hα : 0 < α) (hK : Tendsto K atTop atTop) (hr : ∀ᶠ i in atTop, r i ≠ 0)
    (hP : Tendsto (fun i => (P i : ℝ) / (K i * r i)) atTop (𝓝 α)) (hy : y = 1 ∨ y = -1)
    (v : ∀ i, Fin (K i) → ℝ) (hv : ∀ i j, |v i j| ≤ B)
    (ha : Tendsto (fun i => (∑ j, |v i j|) / K i) atTop (𝓝 a))
    (hτ : Tendsto (fun i => (∑ j, v i j ^ 2) / K i) atTop (𝓝 τ))
    (hpos : 0 < τ * Var[g; gaussianReal 0 1]) (κ : ℝ) :
    Tendsto (fun i => (Measure.pi fun _ : Fin (K i) =>
        Measure.pi fun _ : Fin ((P i - 1) * r i) => rademacherMeasure).real
        {ω | κ ≤ y * ∑ j, v i j / √(K i) *
          (g ((∑ m, ω j m) / √(P i * r i) + (if 0 ≤ v i j then y else -y) * √(r i / P i)) -
            ∫ x, g x ∂(gaussianReal 0 1))}) atTop
      (𝓝 ((gaussianReal (a / √α * ∫ x, deriv g x ∂(gaussianReal 0 1))
        (τ * Var[g; gaussianReal 0 1]).toNNReal).real (Set.Ici κ))) := by
  have hy2 : y * y = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hw := (tendstoInDistribution_hebbianCommittee_joint hg hM hα hK hr hP y v hv ha hτ hpos
    ).continuous_comp (continuous_const_mul y)
  set c := y / √α * (∫ x, deriv g x ∂(gaussianReal 0 1)) * a with hc
  set V := τ * Var[g; gaussianReal 0 1]
  have hlaw : HasLaw (fun x => y * (√V * x + c))
      (gaussianReal (a / √α * ∫ x, deriv g x ∂(gaussianReal 0 1)) V.toNNReal)
      (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    have hf : (fun x => y * (√V * x + c)) = (· + y * c) ∘ (y * √V * ·) := by
      funext x
      simp only [Function.comp_apply]
      ring
    rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    congr 1
    · rw [hc]
      linear_combination (a / √α * ∫ x, deriv g x ∂(gaussianReal 0 1)) * hy2
    · ext
      simp [mul_pow, sq_sqrt hpos.le, hpos.le, sq y, hy2]
  refine hw.tendsto_measureReal_preimage_of_hasLaw hlaw measurableSet_Ici ?_
  rw [frontier_Ici]
  exact (nullSingletonClass_gaussianReal (Real.toNNReal_pos.2 hpos).ne').measure_singleton κ

/-- The number of positive signs among `n` independent Rademacher signs is binomial. -/
private lemma hasLaw_card_pos_rademacher (n : ℕ) :
    HasLaw (fun ω : Fin n → ℝ => ∑ i, if ω i = 1 then 1 else 0)
      Bin(n, ⟨1 / 2, by norm_num, by norm_num⟩)
      (Measure.pi fun _ : Fin n => rademacherMeasure) := by
  set f : ℝ → ℕ := fun x => if x = 1 then 1 else 0 with hf
  have hfm : Measurable f := Measurable.ite (measurableSet_singleton 1) (by fun_prop) (by fun_prop)
  have hber : HasLaw f Ber((1 : ℕ), 0, ⟨1 / 2, by norm_num, by norm_num⟩) rademacherMeasure := by
    refine ⟨hfm.aemeasurable, ?_⟩
    have h1 : f 1 = 1 := ite_eq_left rfl
    have h2 : f (-1) = 0 := ite_eq_right (by norm_num)
    simp only [rademacherMeasure_eq, Measure.map_add _ _ hfm,
      Measure.map_smul _ hfm.aemeasurable, Measure.map_dirac' hfm, h1, h2]
    rw [bernoulliMeasure_def, add_comm]
    congr 2
    exact NNReal.eq (by norm_num)
  have h := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    (P := Measure.pi fun _ : Fin n => rademacherMeasure) (X := fun i ω => f (ω i))
    (iIndepFun_pi fun _ => hfm.aemeasurable)
    fun i => hber.comp
      (measurePreserving_eval (fun _ : Fin n => rademacherMeasure) i).hasLaw
  rwa [Fintype.card_fin] at h

/-- The upper half of the `n`-th row of Pascal's triangle gives the probability that a sum of `n`
independent signs is at least `-1`. -/
private lemma measureReal_neg_one_le_sum_rademacher (m n : ℕ) (hn : n = 2 * m ∨ n = 2 * m + 1) :
    (Measure.pi fun _ : Fin n => rademacherMeasure).real {ω | -1 ≤ ∑ i, ω i} =
      (∑ k ∈ Finset.Ico m (n + 1), (n.choose k : ℝ)) / 2 ^ n := by
  set q : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hB := hasLaw_card_pos_rademacher n
  have hae : ∀ᵐ ω ∂(Measure.pi fun _ : Fin n => rademacherMeasure), ∀ i, ω i = 1 ∨ ω i = -1 :=
    ae_all_iff.2 fun i => (measurePreserving_eval
      (fun _ : Fin n => rademacherMeasure) i).quasiMeasurePreserving.ae
      (ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id)
  have h1 : (Measure.pi fun _ : Fin n => rademacherMeasure).real {ω | -1 ≤ ∑ i, ω i} =
      Bin(n, q).real {k | n ≤ 2 * k + 1} := by
    rw [← hB.map_eq, map_measureReal_apply_of_aemeasurable hB.aemeasurable .of_discrete]
    refine measureReal_congr ?_
    filter_upwards [hae] with ω hω
    have hsum : ∑ i, ω i = 2 * ((∑ i, if ω i = 1 then 1 else 0 : ℕ) : ℝ) - n := by
      have hi (i : Fin n) : ω i = 2 * (((if ω i = 1 then 1 else 0 : ℕ)) : ℝ) - 1 := by
        rcases hω i with h | h <;> rw [h] <;> norm_num
      rw [Finset.sum_congr rfl fun i _ => hi i]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_one]
    change -1 ≤ ∑ i, ω i ↔ n ≤ 2 * (∑ i, if ω i = 1 then 1 else 0) + 1
    rw [hsum, ← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  have h2 : Bin(n, q).real {k | n ≤ 2 * k + 1} =
      Bin(n, q).real (Finset.Ico m (n + 1) : Set ℕ) := by
    refine measureReal_congr ?_
    filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, q)))] with k hk
    change n ≤ 2 * k + 1 ↔ k ∈ Finset.Ico m (n + 1)
    simp only [id_eq] at hk
    rw [Finset.mem_Ico]
    omega
  rw [h1, h2, ← sum_measureReal_singleton, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := by
    rw [Finset.mem_Ico] at hk
    omega
  have hq : (q : ℝ) = 1 / 2 := rfl
  have hpow : (1 / 2 : ℝ) ^ k * (1 / 2) ^ (n - k) = 1 / 2 ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hkn, one_div_pow]
  simp only [binomial_real_singleton, hq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc,
    hpow, mul_one_div]

private lemma sum_Ico_choose_two_mul (m : ℕ) :
    2 * ∑ k ∈ Finset.Ico m (2 * m + 1), (2 * m).choose k = 4 ^ m + m.centralBinom := by
  have htail : ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), (2 * m).choose k =
      ∑ k ∈ Finset.range m, (2 * m).choose k := by
    rw [Finset.sum_Ico_eq_sum_range, show 2 * m + 1 - (m + 1) = m by omega,
      ← Finset.sum_range_reflect (fun k => (2 * m).choose k) m]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact Nat.choose_symm_of_eq_add (by omega)
  have htot := Nat.sum_range_choose (2 * m)
  rw [← Finset.sum_range_add_sum_Ico _ (show m ≤ 2 * m + 1 by omega), pow_mul] at htot
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at htot
  rw [Finset.sum_eq_sum_Ico_succ_bot (show m < 2 * m + 1 by omega), htail] at htot ⊢
  rw [Nat.centralBinom_eq_two_mul_choose]
  omega

private lemma sum_Ico_choose_two_mul_add_one (m : ℕ) :
    2 * ∑ k ∈ Finset.Ico m (2 * m + 1 + 1), (2 * m + 1).choose k =
      2 * 4 ^ m + (m + 1).centralBinom := by
  have htot := Nat.sum_range_choose (2 * m + 1)
  rw [← Finset.sum_range_add_sum_Ico _ (show m ≤ 2 * m + 1 + 1 by omega), pow_succ, pow_mul]
    at htot
  have hhalf := Nat.sum_range_choose_halfway m
  rw [Finset.sum_range_succ] at hhalf
  have hc : (m + 1).centralBinom = 2 * (2 * m + 1).choose m := by
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      Nat.choose_succ_succ', Nat.choose_symm_half]
    ring
  norm_num at htot
  omega

/-- `√(π n) C(2n, n) / 4ⁿ → 1`, the central case of the de Moivre–Laplace theorem. -/
private lemma tendsto_sqrt_pi_mul_centralBinom :
    Tendsto (fun n : ℕ => √(π * n) * ((n.centralBinom : ℝ) / 4 ^ n)) atTop (𝓝 1) := by
  have h := tendsto_sqrt_mul_map_cast_binomial_two_mul (k := fun _ => 0) (x := 0) (by simp)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero] at h
  refine h.congr fun n => ?_
  have hmass : Bin(ℤ, 2 * n, ⟨1 / 2, by norm_num, by norm_num⟩).real {(n : ℤ) + 0} =
      (n.centralBinom : ℝ) / 4 ^ n := by
    have hpow : (1 / 2 : ℝ) ^ n * (1 - 1 / 2) ^ (2 * n - n) = 1 / 4 ^ n := by
      rw [show 2 * n - n = n by omega, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← mul_pow]
      norm_num [one_div_pow]
    rw [add_zero, map_cast_binomial_real_singleton, mul_assoc]
    change _ * ((1 / 2 : ℝ) ^ n * (1 - 1 / 2) ^ (2 * n - n)) = _
    rw [hpow, mul_one_div, Nat.centralBinom_eq_two_mul_choose]
  rw [hmass]

private lemma setOf_zero_le_shifted_div (n : ℕ) :
    {ω : Fin n → ℝ | 0 ≤ (∑ i, ω i + 1) / √(n + 1)} = {ω | -1 ≤ ∑ i, ω i} := by
  ext ω
  simp only [Set.mem_ofPred_eq, le_div_iff₀ (show (0 : ℝ) < √(n + 1) by positivity), zero_mul,
    neg_le_iff_add_nonneg]

/-- **Odd `P`** (`n = P - 1 = 2m`): the signal of the Heaviside committee with one input per branch
tends to `1 / √(2π)`, the value predicted by the thesis (7.23). -/
theorem tendsto_hebbianCommittee_signal_two_mul :
    Tendsto (fun m : ℕ => √((2 * m : ℕ) + 1) *
      ((Measure.pi fun _ : Fin (2 * m) => rademacherMeasure).real
        {ω | 0 ≤ (∑ i, ω i + 1) / √((2 * m : ℕ) + 1)} - 1 / 2)) atTop (𝓝 (√(2 * π))⁻¹) := by
  have h0 : Tendsto (fun m : ℕ => √((2 + (m : ℝ)⁻¹) / π) / 2) atTop (𝓝 (√((2 + 0) / π) / 2)) :=
    (((tendsto_inv_atTop_nhds_zero_nat.const_add 2).div_const π).sqrt).div_const 2
  have hlim : √((2 + 0) / π) / 2 * 1 = (√(2 * π))⁻¹ := by
    rw [add_zero, mul_one, sqrt_div (by norm_num), sqrt_mul (by norm_num)]
    field_simp
    rw [sq_sqrt (by norm_num)]
  rw [← hlim]
  refine (h0.mul tendsto_sqrt_pi_mul_centralBinom).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hp : (Measure.pi fun _ : Fin (2 * m) => rademacherMeasure).real {ω | -1 ≤ ∑ i, ω i} -
      1 / 2 = (m.centralBinom : ℝ) / 4 ^ m / 2 := by
    rw [measureReal_neg_one_le_sum_rademacher m _ (.inl rfl),
      show (2 : ℝ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
    have h := congrArg (Nat.cast (R := ℝ)) (sum_Ico_choose_two_mul m)
    push_cast at h
    norm_num only
    field_simp
    linear_combination h
  have hs : √((2 + (m : ℝ)⁻¹) / π) * √(π * m) = √((2 * m : ℕ) + 1) := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  rw [setOf_zero_le_shifted_div, hp, ← hs]
  ring

/-- **Even `P`** (`n = P - 1 = 2m + 1`): the signal tends to `√(2 / π)`, twice the value along odd
`P`. -/
theorem tendsto_hebbianCommittee_signal_two_mul_add_one :
    Tendsto (fun m : ℕ => √((2 * m + 1 : ℕ) + 1) *
      ((Measure.pi fun _ : Fin (2 * m + 1) => rademacherMeasure).real
        {ω | 0 ≤ (∑ i, ω i + 1) / √((2 * m + 1 : ℕ) + 1)} - 1 / 2)) atTop (𝓝 (√(2 / π))) := by
  have h := (tendsto_sqrt_pi_mul_centralBinom.comp (tendsto_add_atTop_nat 1)).const_mul (√(2 / π))
  rw [mul_one] at h
  refine h.congr fun m => ?_
  have hp : (Measure.pi fun _ : Fin (2 * m + 1) => rademacherMeasure).real
      {ω | -1 ≤ ∑ i, ω i} - 1 / 2 = ((m + 1).centralBinom : ℝ) / 4 ^ (m + 1) := by
    rw [measureReal_neg_one_le_sum_rademacher m _ (.inr rfl),
      show (2 : ℝ) ^ (2 * m + 1) = 4 ^ m * 2 by rw [pow_succ, pow_mul]; norm_num,
      pow_succ (4 : ℝ)]
    have h := congrArg (Nat.cast (R := ℝ)) (sum_Ico_choose_two_mul_add_one m)
    push_cast at h
    norm_num only
    field_simp
    linear_combination 2 * h
  have hs : √(2 / π) * √(π * (m + 1 : ℕ)) = √((2 * m + 1 : ℕ) + 1) := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  rw [setOf_zero_le_shifted_div, hp, ← hs]
  simp only [Function.comp_apply]
  ring

/-- **The joint limit does not exist**: with `K = N = P` and Heaviside branches, the mean signal of
the Hebbian committee machine has no limit as `P → ∞`. -/
theorem not_exists_tendsto_hebbianCommittee_signal :
    ¬ ∃ L, Tendsto (fun n : ℕ => √(n + 1) *
      ((Measure.pi fun _ : Fin n => rademacherMeasure).real
        {ω | 0 ≤ (∑ i, ω i + 1) / √(n + 1)} - 1 / 2)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have he := tendsto_nhds_unique (hL.comp (tendsto_id.const_mul_atTop' two_pos))
    tendsto_hebbianCommittee_signal_two_mul
  have ho := tendsto_nhds_unique (hL.comp ((tendsto_add_atTop_nat 1).comp
    (tendsto_id.const_mul_atTop' two_pos))) tendsto_hebbianCommittee_signal_two_mul_add_one
  have h := he.symm.trans ho
  rw [sqrt_div (by norm_num), sqrt_mul (by norm_num)] at h
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  field_simp at h
  nlinarith

end ProbabilityTheory
