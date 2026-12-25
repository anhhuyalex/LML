/-
Copyright (c) 2026 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.RademacherSmoothShift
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
