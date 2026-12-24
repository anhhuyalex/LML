/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPRectangular

/-!
# State evolution for approximate message passing in compressed sensing

One observes `y = A x₀ + w`, where `A` is `n × d` with i.i.d. centred Gaussian entries of variance
`1 / n`.  Approximate message passing with denoisers `η t` starts at `x^0 = 0`, `z^0 = y` and
iterates `x^(t+1) = η t (Aᵀ z^t + x^t)`,
`z^(t+1) = y - A x^(t+1) + (n⁻¹ ∑ j, η t' ((Aᵀ z^t + x^t) j)) z^t`.
When `d / n → α`, the *effective observation* `Aᵀ z^t + x^t` behaves coordinatewise like
`X + τ t Z`, where `τ` solves the state evolution recursion.

The proof is the change of variables of Bayati and Montanari: `u^(2t+1) = w - z^t` and
`v^(2t+2) = x₀ - (Aᵀ z^t + x^t)` form one chain of rectangular message passing whose denoisers
depend on the signal and on the noise.

## Main definitions

* `ProbabilityTheory.csAmp`: the iteration.
* `ProbabilityTheory.csStateEvolution`: the variances `τ t ^ 2`.

## Main results

* `ProbabilityTheory.tendsto_measureReal_csAmp`: state evolution.

The denoisers have bounded Lipschitz derivatives, so soft thresholding is not covered, and the
signal and the noise are bounded.

## References

* D. Donoho, A. Maleki and A. Montanari, *Message-passing algorithms for compressed sensing*,
  PNAS 106, 2009.
* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57, 2011, Theorem 2 and Section 3.
* S. Mei, *Mean field asymptotics in high-dimensional statistics*, STAT 260 lecture notes,
  UC Berkeley, 2021, Lecture 22.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped NNReal

namespace ProbabilityTheory

section Iteration

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Approximate message passing for compressed sensing: the estimate `x^t` and the residual
`z^t`. -/
def csAmp (A : Matrix ι κ ℝ) (y : ι → ℝ) (η η' : ℕ → ℝ → ℝ) : ℕ → (κ → ℝ) × (ι → ℝ)
  | 0 => (0, y)
  | t + 1 =>
    let p := csAmp A y η η' t
    let r := Aᵀ *ᵥ p.2 + p.1
    let x := fun j => η t (r j)
    (x, y - A *ᵥ x + ((Fintype.card ι : ℝ)⁻¹ * ∑ j, η' t (r j)) • p.2)

/-- The effective observation `Aᵀ z^t + x^t`, to which the next denoiser is applied. -/
def csAmpObservation (A : Matrix ι κ ℝ) (y : ι → ℝ) (η η' : ℕ → ℝ → ℝ) (t : ℕ) : κ → ℝ :=
  Aᵀ *ᵥ (csAmp A y η η' t).2 + (csAmp A y η η' t).1

variable (A : Matrix ι κ ℝ) (y : ι → ℝ) (η η' : ℕ → ℝ → ℝ)

theorem csAmp_zero : csAmp A y η η' 0 = (0, y) := (rfl)

theorem csAmp_succ_fst (t : ℕ) :
    (csAmp A y η η' (t + 1)).1 = fun j => η t (csAmpObservation A y η η' t j) := (rfl)

theorem csAmp_succ_snd (t : ℕ) : (csAmp A y η η' (t + 1)).2 =
    y - A *ᵥ (csAmp A y η η' (t + 1)).1 +
      ((Fintype.card ι : ℝ)⁻¹ * ∑ j, η' t (csAmpObservation A y η η' t j)) •
        (csAmp A y η η' t).2 := (rfl)

theorem csAmpObservation_def (t : ℕ) : csAmpObservation A y η η' t =
    Aᵀ *ᵥ (csAmp A y η η' t).2 + (csAmp A y η η' t).1 := (rfl)

end Iteration

/-- The variances `τ t ^ 2` of state evolution, for the signal law `μx`, the noise variance `v` and
the ratio `α = d / n`. -/
def csStateEvolution (μx : Measure ℝ) (v α : ℝ) (η : ℕ → ℝ → ℝ) : ℕ → ℝ
  | 0 => v + α * ∫ x, x ^ 2 ∂μx
  | t + 1 => v + α * ∫ q, (η t (q.1 + √(csStateEvolution μx v α η t) * q.2) - q.1) ^ 2
      ∂μx.prod (gaussianReal 0 1)

theorem csStateEvolution_zero (μx : Measure ℝ) (v α : ℝ) (η : ℕ → ℝ → ℝ) :
    csStateEvolution μx v α η 0 = v + α * ∫ x, x ^ 2 ∂μx := (rfl)

theorem csStateEvolution_succ (μx : Measure ℝ) (v α : ℝ) (η : ℕ → ℝ → ℝ) (t : ℕ) :
    csStateEvolution μx v α η (t + 1) =
      v + α * ∫ q, (η t (q.1 + √(csStateEvolution μx v α η t) * q.2) - q.1) ^ 2
        ∂μx.prod (gaussianReal 0 1) := (rfl)

/-- The variances of state evolution are at least that of the measurement noise. -/
theorem le_csStateEvolution (μx : Measure ℝ) (v : ℝ) {α : ℝ} (hα : 0 ≤ α) (η : ℕ → ℝ → ℝ) :
    ∀ t, v ≤ csStateEvolution μx v α η t
  | 0 => le_add_of_nonneg_right (mul_nonneg hα (integral_nonneg fun _ => sq_nonneg _))
  | _ + 1 => le_add_of_nonneg_right (mul_nonneg hα (integral_nonneg fun _ => sq_nonneg _))

/-- The variances of state evolution are nonnegative. -/
theorem csStateEvolution_nonneg (μx : Measure ℝ) {v α : ℝ} (hv : 0 ≤ v) (hα : 0 ≤ α)
    (η : ℕ → ℝ → ℝ) (t : ℕ) : 0 ≤ csStateEvolution μx v α η t :=
  hv.trans (le_csStateEvolution μx v hα η t)

/-! ### The change of variables -/

section Reduction

/-- Truncation to `[-|R|, |R|]`, which changes nothing on bounded signals and noise. -/
local notation "𝐜[" R ", " s "]" => max (-|R|) (min |R| s)

/-- The denoisers on the side of the signal. -/
local notation "𝐟[" R ", " η "]" => fun (k : ℕ) (s p : ℝ) =>
  ite (k = 0) (-𝐜[R, s]) (η (k / 2 - 1) (𝐜[R, s] - p) - 𝐜[R, s])

local notation "𝐟'[" R ", " η' "]" => fun (k : ℕ) (s p : ℝ) =>
  ite (k = 0) 0 (-η' (k / 2 - 1) (𝐜[R, s] - p))

/-- The denoiser on the side of the measurements. -/
local notation "𝐠[" R "]" => fun (_ : ℕ) (s q : ℝ) => q - 𝐜[R, s]

private theorem abs_clamp_le (R s : ℝ) : |𝐜[R, s]| ≤ |R| :=
  abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg R)) (min_le_left _ _)⟩

private theorem clamp_eq {R s : ℝ} (hs : |s| ≤ R) : 𝐜[R, s] = s := by
  have h := abs_le.1 (hs.trans (le_abs_self R))
  rw [min_eq_right h.2, max_eq_right h.1]

/-- The common constants of the denoisers of the two sides. -/
private theorem isAmpSideDenoiser_cs (R : ℝ) {η η' : ℕ → ℝ → ℝ} {L M : ℕ → ℝ≥0}
    (h : IsAmpDenoiser η η' L M) :
    letI B := fun k => ‖η (k / 2 - 1) 0‖₊ + (L (k / 2 - 1) + 1) * ‖R‖₊
    letI L₁ := fun k => max 1 (L (k / 2 - 1))
    letI M₁ := fun k => M (k / 2 - 1)
    IsAmpSideDenoiser 𝐠[R] (fun _ _ _ => 1) B L₁ M₁ ∧
      IsAmpSideDenoiser 𝐟[R, η] 𝐟'[R, η'] B L₁ M₁ := by
  have hη (k : ℕ) : Measurable (η k) := h.measurable k
  refine ⟨⟨fun s => ⟨fun k q => (hasDerivAt_id q).sub_const _, fun k q => by simp,
      fun k => LipschitzWith.const' 1⟩, fun k => by fun_prop, fun k s => ?_⟩,
    ⟨fun s => ⟨fun k p => ?_, fun k p => ?_, fun k => ?_⟩, fun k => ?_, fun k s => ?_⟩⟩
  · rw [zero_sub, abs_neg]
    refine (abs_clamp_le R s).trans ?_
    push_cast [Real.norm_eq_abs]
    nlinarith [abs_nonneg R, abs_nonneg (η (k / 2 - 1) 0), (L (k / 2 - 1)).coe_nonneg]
  · rcases eq_or_ne k 0 with rfl | hk
    · simpa using hasDerivAt_const p _
    simp only [ite_eq_right hk]
    exact (((h.hasDerivAt _ _).comp p ((hasDerivAt_id p).const_sub _)).sub_const _).congr_deriv
      (by simp)
  · rcases eq_or_ne k 0 with rfl | hk
    · simp
    simp only [ite_eq_right hk, abs_neg, NNReal.coe_max]
    exact (h.abs_deriv_le _ _).trans (le_max_right _ _)
  · rcases eq_or_ne k 0 with rfl | hk
    · exact LipschitzWith.const' 0
    simp only [ite_eq_right hk]
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have := (h.lipschitzWith_deriv (k / 2 - 1)).dist_le_mul (𝐜[R, s] - a) (𝐜[R, s] - b)
    simpa only [dist_neg_neg, dist_sub_left] using this
  · rcases eq_or_ne k 0 with rfl | hk
    · simp only [↓reduceIte]
      fun_prop
    simp only [ite_eq_right hk]
    fun_prop
  · have hc := abs_clamp_le R s
    push_cast [Real.norm_eq_abs]
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [↓reduceIte, abs_neg]
      refine hc.trans ?_
      nlinarith [abs_nonneg R, abs_nonneg (η (0 / 2 - 1) 0), (L (0 / 2 - 1)).coe_nonneg]
    simp only [ite_eq_right hk, sub_zero]
    have hd := (h.lipschitzWith (k / 2 - 1)).dist_le_mul (𝐜[R, s]) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    have h1 := abs_sub_abs_le_abs_sub (η (k / 2 - 1) (𝐜[R, s])) (η (k / 2 - 1) 0)
    have h2 := abs_sub (η (k / 2 - 1) (𝐜[R, s])) (𝐜[R, s])
    have h3 := mul_le_mul_of_nonneg_left hc (L (k / 2 - 1)).coe_nonneg
    linarith

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem rectAmpMulVec_zero_lam (A : ι → κ → ℝ) (w : ι → ℝ) (x : κ → ℝ) (p : κ → ℝ) :
    rectAmpMulVec (Fintype.card ι) 0 w x A p =
      (Matrix.of fun i j => A i j / √(Fintype.card ι)) *ᵥ p := by
  funext i
  simp only [zero_div, Real.sqrt_zero, zero_mul, zero_add, mulVec, dotProduct, of_apply, sum_div,
    div_mul_eq_mul_div]

omit [Fintype κ] in
private theorem rectAmpVecMul_zero_lam (A : ι → κ → ℝ) (w : ι → ℝ) (x : κ → ℝ) (p : ι → ℝ) :
    rectAmpVecMul (Fintype.card ι) 0 w x A p =
      (Matrix.of fun i j => A i j / √(Fintype.card ι))ᵀ *ᵥ p := by
  funext j
  simp only [zero_div, Real.sqrt_zero, zero_mul, zero_add, mulVec, dotProduct, transpose_apply,
    of_apply, sum_div, div_mul_eq_mul_div]

/-- The recursion on the first side without a spike. -/
private theorem rectAmpField_add_two_fst_zero_lam (A : ι → κ → ℝ) (w : ι → ℝ) (x : κ → ℝ)
    (gu gv gu' gv' : ℕ → ℝ → ℝ → ℝ) (k : ℕ) :
    letI q := rectAmpField 0 gu gv gu' gv' w x A
    (q (k + 2)).1 = (Matrix.of fun i j => A i j / √(Fintype.card ι)) *ᵥ
        (fun j => gv (k + 1) (x j) ((q (k + 1)).2 j)) -
      ((Fintype.card ι : ℝ)⁻¹ * ∑ j, gv' (k + 1) (x j) ((q (k + 1)).2 j)) •
        fun i => gu k (w i) ((q k).1 i) := by
  funext i
  rw [rectAmpField_add_two]
  exact congrArg (· - _) (congrFun (rectAmpMulVec_zero_lam A w x _) i)

/-- The recursion on the second side without a spike. -/
private theorem rectAmpField_add_two_snd_zero_lam (A : ι → κ → ℝ) (w : ι → ℝ) (x : κ → ℝ)
    (gu gv gu' gv' : ℕ → ℝ → ℝ → ℝ) (k : ℕ) :
    letI q := rectAmpField 0 gu gv gu' gv' w x A
    (q (k + 2)).2 = (Matrix.of fun i j => A i j / √(Fintype.card ι))ᵀ *ᵥ
        (fun i => gu (k + 1) (w i) ((q (k + 1)).1 i)) -
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i, gu' (k + 1) (w i) ((q (k + 1)).1 i)) •
        fun j => gv k (x j) ((q k).2 j) := by
  funext j
  rw [rectAmpField_add_two]
  exact congrArg (· - _) (congrFun (rectAmpVecMul_zero_lam A w x _) j)

/-- One step on the side of the signal: if the residual and the estimate are right at the times
`k` and `k + 1`, then the chain carries the effective observation at the time `k + 2`. -/
private theorem rectAmpField_cs_even (hn : 0 < Fintype.card ι) {R : ℝ} (A : ι → κ → ℝ) {w : ι → ℝ}
    (hw : ∀ i, |w i| ≤ R) (x : κ → ℝ) (η η' : ℕ → ℝ → ℝ) (k : ℕ) :
    letI W := Matrix.of fun i j => A i j / √(Fintype.card ι)
    letI q := rectAmpField 0 𝐠[R] 𝐟[R, η] (fun _ _ _ => 1) 𝐟'[R, η'] w x A
    letI y := W *ᵥ x + w
    (fun j => 𝐟[R, η] k (x j) ((q k).2 j)) = (csAmp W y η η' (k / 2)).1 - x →
      (q (k + 1)).1 = w - (csAmp W y η η' (k / 2)).2 →
        (q (k + 2)).2 = x - csAmpObservation W y η η' (k / 2) := by
  intro hk hz
  have hcw (i : ι) : 𝐜[R, w i] = w i := clamp_eq (hw i)
  have hn' : (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (1 : ℝ) = 1 := by
    rw [sum_const, card_univ, nsmul_one, inv_mul_cancel₀ (by positivity)]
  have h := rectAmpField_add_two_snd_zero_lam A w x 𝐠[R] 𝐟[R, η] (fun _ _ _ => 1) 𝐟'[R, η'] k
  have hg : (fun i => 𝐠[R] (k + 1) (w i)
        ((rectAmpField 0 𝐠[R] 𝐟[R, η] (fun _ _ _ => 1) 𝐟'[R, η'] w x A (k + 1)).1 i)) =
      -(csAmp (Matrix.of fun i j => A i j / √(Fintype.card ι))
        ((Matrix.of fun i j => A i j / √(Fintype.card ι)) *ᵥ x + w) η η' (k / 2)).2 := by
    funext i
    simp only [hz, hcw, Pi.sub_apply, Pi.neg_apply]
    ring
  rw [h, hg, hn', one_smul, hk, mulVec_neg, csAmpObservation_def]
  abel

/-- **The change of variables**: for bounded signal and noise, the odd steps of one chain of
rectangular message passing carry the residuals and the even steps the effective observations. -/
private theorem rectAmpField_cs (hn : 0 < Fintype.card ι) {R : ℝ} (A : ι → κ → ℝ) {w : ι → ℝ}
    {x : κ → ℝ} (hw : ∀ i, |w i| ≤ R) (hx : ∀ j, |x j| ≤ R) (η η' : ℕ → ℝ → ℝ) (t : ℕ) :
    letI W := Matrix.of fun i j => A i j / √(Fintype.card ι)
    letI q := rectAmpField 0 𝐠[R] 𝐟[R, η] (fun _ _ _ => 1) 𝐟'[R, η'] w x A
    letI y := W *ᵥ x + w
    (q (2 * t + 1)).1 = w - (csAmp W y η η' t).2 ∧
      (q (2 * t + 2)).2 = x - csAmpObservation W y η η' t ∧
      (fun j => 𝐟[R, η] (2 * t) (x j) ((q (2 * t)).2 j)) = (csAmp W y η η' t).1 - x := by
  set W := Matrix.of fun i j => A i j / √(Fintype.card ι) with hW
  set q := rectAmpField 0 𝐠[R] 𝐟[R, η] (fun _ _ _ => 1) 𝐟'[R, η'] w x A with hq
  set y := W *ᵥ x + w with hy
  have hcw (i : ι) : 𝐜[R, w i] = w i := clamp_eq (hw i)
  have hcx (j : κ) : 𝐜[R, x j] = x j := clamp_eq (hx j)
  have hn' : (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (1 : ℝ) = 1 := by
    rw [sum_const, card_univ, nsmul_one, inv_mul_cancel₀ (by positivity)]
  have hv := rectAmpField_cs_even hn A hw x η η'
  induction t with
  | zero =>
    have h0 : (fun j => 𝐟[R, η] 0 (x j) ((q 0).2 j)) = (csAmp W y η η' 0).1 - x :=
      funext fun j => by simp [hcx, csAmp_zero]
    have h1 : (q 1).1 = w - (csAmp W y η η' 0).2 := by
      have h := congrArg Prod.fst
        (rectAmpField_one 0 𝐠[R] 𝐟[R, η] (fun _ _ _ => 1) 𝐟'[R, η'] w x A)
      rw [← hq] at h
      have hf : (fun j => 𝐟[R, η] 0 (x j) (x j)) = -x := by
        funext j
        simp [hcx]
      rw [h, rectAmpMulVec_zero_lam, ← hW, hf, csAmp_zero, mulVec_neg]
      exact (sub_add_cancel_right w _).symm
    exact ⟨h1, hv 0 h0 h1, h0⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have ht : (2 * t + 2) / 2 - 1 = t := by omega
    have hf : (fun j => 𝐟[R, η] (2 * t + 2) (x j) ((q (2 * t + 2)).2 j)) =
        (csAmp W y η η' (t + 1)).1 - x := by
      funext j
      simp only [ite_eq_right (Nat.succ_ne_zero (2 * t + 1)), ht, h2, hcx, Pi.sub_apply,
        sub_sub_cancel, csAmp_succ_fst]
    have hf' (j : κ) : 𝐟'[R, η'] (2 * t + 2) (x j) ((q (2 * t + 2)).2 j) =
        -η' t (csAmpObservation W y η η' t j) := by
      simp only [ite_eq_right (Nat.succ_ne_zero (2 * t + 1)), ht, h2, hcx, Pi.sub_apply,
        sub_sub_cancel]
    have hz : (q (2 * t + 3)).1 = w - (csAmp W y η η' (t + 1)).2 := by
      have h := rectAmpField_add_two_fst_zero_lam A w x 𝐠[R] 𝐟[R, η] (fun _ _ _ => 1) 𝐟'[R, η']
        (2 * t + 1)
      rw [← hq, ← hW, show 2 * t + 1 + 1 = 2 * t + 2 from rfl, hf] at h
      rw [show 2 * t + 3 = 2 * t + 1 + 2 from rfl, h]
      funext i
      have hsum : ∑ j, 𝐟'[R, η'] (2 * t + 2) (x j) ((q (2 * t + 2)).2 j) =
          -∑ j, η' t (csAmpObservation W y η η' t j) :=
        (sum_congr rfl fun j _ => hf' j).trans (sum_neg_distrib _)
      rw [hsum, mulVec_sub, csAmp_succ_snd, hy]
      simp only [h1, hcw, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hk : (2 * t + 2) / 2 = t + 1 := by omega
    have h4 := hv (2 * t + 2) (by rw [hk]; exact hf) (by rw [hk]; exact hz)
    rw [hk] at h4
    exact ⟨hz, h4, hf⟩

end Reduction

/-! ### State evolution -/

section Limit

variable {μx μw : Measure ℝ} [IsProbabilityMeasure μx] [IsProbabilityMeasure μw] {α R : ℝ}
  {η η' : ℕ → ℝ → ℝ} {L M : ℕ → ℝ≥0}

/-- The sign of an independent standard Gaussian does not matter. -/
private theorem integral_prod_gaussian_neg (μ : Measure ℝ) [SFinite μ] (F : ℝ × ℝ → ℝ) :
    ∫ q, F (q.1, -q.2) ∂μ.prod (gaussianReal 0 1) = ∫ q, F q ∂μ.prod (gaussianReal 0 1) := by
  have hneg : MeasurePreserving (MeasurableEquiv.neg ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg, by
      rw [show ⇑(MeasurableEquiv.neg ℝ) = fun z : ℝ => -z from rfl, gaussianReal_map_neg, neg_zero]⟩
  exact ((MeasurePreserving.id μ).prod hneg).integral_comp
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)).measurableEmbedding F

/-- The second moment of a Gaussian of variance `τ ^ 2` minus an independent bounded variable. -/
private theorem integral_sq_gaussian_sub (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (τ : ℝ) :
    ∫ q, (τ * q.2 - q.1) ^ 2 ∂μw.prod (gaussianReal 0 1) = τ ^ 2 + ∫ x, x ^ 2 ∂μw := by
  have hw : MemLp (fun x : ℝ => x) 2 μw :=
    MemLp.of_bound measurable_id.aestronglyMeasurable R hμw
  have hz : MemLp (fun z : ℝ => z) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have h2 : ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero measurable_id.aemeasurable integral_id_gaussianReal] at h
    simpa using h
  have i1 : Integrable (fun q : ℝ × ℝ => τ ^ 2 * q.2 ^ 2) (μw.prod (gaussianReal 0 1)) :=
    (hz.integrable_sq.comp_snd μw).const_mul _
  have i2 : Integrable (fun q : ℝ × ℝ => 2 * τ * (q.1 * q.2)) (μw.prod (gaussianReal 0 1)) :=
    ((hw.integrable one_le_two).mul_prod (hz.integrable one_le_two)).const_mul _
  have i3 : Integrable (fun q : ℝ × ℝ => q.1 ^ 2) (μw.prod (gaussianReal 0 1)) :=
    hw.integrable_sq.comp_fst _
  have e : (fun q : ℝ × ℝ => (τ * q.2 - q.1) ^ 2) =
      fun q => τ ^ 2 * q.2 ^ 2 - 2 * τ * (q.1 * q.2) + q.1 ^ 2 := by
    funext q
    ring
  rw [e, integral_add (i1.sub' i2) i3, integral_sub i1 i2, integral_const_mul,
    integral_const_mul, integral_fun_snd (fun z : ℝ => z ^ 2),
    integral_fun_fst (fun x : ℝ => x ^ 2), integral_prod_mul (fun x : ℝ => x) fun z : ℝ => z,
    integral_id_gaussianReal, h2]
  simp

omit [IsProbabilityMeasure μx] in
/-- The variance on the side of the signal is the variance on the side of the measurements plus
that of the noise. -/
private theorem rectAmpStateEvolution_cs_snd (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (α : ℝ) (η : ℕ → ℝ → ℝ)
    (k : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    letI c := fun s : ℝ => max (-|R|) (min |R| s)
    letI S := rectAmpStateEvolution μw μx 0 α (fun _ s q => q - c s)
      (fun k s p => ite (k = 0) (-c s) (η (k / 2 - 1) (c s - p) - c s))
    (S (k + 1)).1 = (0, √a) → (S (k + 2)).2 = (0, √(a + ∫ x, x ^ 2 ∂μw)) := by
  intro h
  rw [rectAmpStateEvolution_succ]
  dsimp only
  rw [h, Real.sqrt_zero, zero_mul]
  dsimp only
  refine congrArg (Prod.mk 0) (congrArg Real.sqrt ?_)
  refine (integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae hμw).mono
    fun q hq => ?_)).trans ((integral_sq_gaussian_sub hμw √a).trans (by rw [Real.sq_sqrt ha]))
  simp only [zero_mul, zero_add]
  rw [min_eq_right (abs_le.1 (hq.trans (le_abs_self R))).2,
    max_eq_right (abs_le.1 (hq.trans (le_abs_self R))).1]

/-- State evolution of the chain at the even times is that of compressed sensing. -/
private theorem rectAmpStateEvolution_cs (hα : 0 ≤ α) (hμx : ∀ᵐ x ∂μx, |x| ≤ R)
    (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (t : ℕ) :
    (rectAmpStateEvolution μw μx 0 α (fun _ s q => q - max (-|R|) (min |R| s))
        (fun k s p => ite (k = 0) (-max (-|R|) (min |R| s))
          (η (k / 2 - 1) (max (-|R|) (min |R| s) - p) - max (-|R|) (min |R| s))) (2 * t + 2)).2 =
      (0, √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t)) := by
  set τ := csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η with hτ
  set S := rectAmpStateEvolution μw μx 0 α (fun _ s q => q - max (-|R|) (min |R| s))
    (fun k s p => ite (k = 0) (-max (-|R|) (min |R| s))
      (η (k / 2 - 1) (max (-|R|) (min |R| s) - p) - max (-|R|) (min |R| s))) with hS
  have h0 (t : ℕ) : 0 ≤ τ t :=
    csStateEvolution_nonneg μx (integral_nonneg fun _ => sq_nonneg _) hα η t
  have hmean (k : ℕ) : (S (k + 1)).1.1 = 0 ∧ (S (k + 1)).2.1 = 0 := by
    rw [hS, rectAmpStateEvolution_succ]
    simp
  have hv := rectAmpStateEvolution_cs_snd (μx := μx) hμw α η
  have hu (k : ℕ) (F : ℝ × ℝ → ℝ) (a : ℝ)
      (h : ∫ q, (ite (k = 0) (-max (-|R|) (min |R| q.1))
        (η (k / 2 - 1) (max (-|R|) (min |R| q.1) - ((S k).2.1 * q.1 + (S k).2.2 * q.2)) -
          max (-|R|) (min |R| q.1))) ^ 2 ∂μx.prod (gaussianReal 0 1) = a) :
      (S (k + 1)).1 = (0, √(α * a)) := by
    rw [hS, rectAmpStateEvolution_succ, ← hS]
    dsimp only
    rw [Real.sqrt_zero, zero_mul, zero_mul, h]
  have key : (S (2 * t + 2)).2 = (0, √(τ t)) := by
    induction t with
    | zero =>
      have h1 : (S 1).1 = (0, √(α * ∫ x, x ^ 2 ∂μx)) := by
        refine hu 0 (fun _ => 0) _ ?_
        refine (integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae hμx).mono
          fun q hq => ?_)).trans ((integral_fun_fst (fun x : ℝ => x ^ 2)).trans (by simp))
        simp only [↓reduceIte, clamp_eq hq, neg_sq]
      have h2 := hv 0 _ (mul_nonneg hα (integral_nonneg fun _ => sq_nonneg _)) h1
      rwa [hτ, csStateEvolution_zero, add_comm (∫ x, x ^ 2 ∂μw)]
    | succ t ih =>
      have h1 : (S (2 * t + 3)).1 = (0, √(α * ∫ q, (η t (q.1 + √(τ t) * q.2) - q.1) ^ 2
          ∂μx.prod (gaussianReal 0 1))) := by
        refine hu (2 * t + 2) (fun _ => 0) _ ?_
        rw [← integral_prod_gaussian_neg μx fun q => (η t (q.1 + √(τ t) * q.2) - q.1) ^ 2]
        refine integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae hμx).mono fun q hq => ?_)
        have hk : (2 * t + 2) / 2 - 1 = t := by omega
        simp only [ite_eq_right (Nat.succ_ne_zero (2 * t + 1)), hk, clamp_eq hq, ih, zero_mul,
          zero_add, mul_neg, sub_eq_add_neg]
      have h2 := hv (2 * t + 2) _ (mul_nonneg hα (integral_nonneg fun _ => sq_nonneg _)) h1
      rwa [show 2 * (t + 1) + 2 = 2 * t + 2 + 2 by ring, hτ, csStateEvolution_succ,
        add_comm (∫ x, x ^ 2 ∂μw)]
  exact key

/-- A pseudo-Lipschitz test function of the effective observation, read on the chain. -/
private theorem pseudoLipschitz_cs (R : ℝ) {ψ : ℝ × ℝ → ℝ} {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + x ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + |x| + |x'|) * |x - x'|)
    {c p p' : ℝ} (hc : |c| ≤ |R|) :
    |ψ (c - p, c)| ≤ Cψ * (2 + 2 * R ^ 2) * (1 + p ^ 2) ∧
      |ψ (c - p, c) - ψ (c - p', c)| ≤
        Lψ * (1 + 2 * |R|) * (1 + |p| + |p'|) * |p - p'| := by
  have hc2 : c ^ 2 ≤ R ^ 2 := sq_le_sq.2 hc
  constructor
  · refine (hψC _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    nlinarith [sq_nonneg (c + p), sq_nonneg p, sq_nonneg R, mul_nonneg (sq_nonneg R) (sq_nonneg p)]
  · refine (hψL _ _ _).trans ?_
    have h1 : |c - p - (c - p')| = |p - p'| := by
      rw [abs_sub_comm p]
      congr 1
      ring
    have h2 (a : ℝ) : |c - a| ≤ |R| + |a| := (abs_sub _ _).trans (by gcongr)
    rw [h1, mul_assoc (Lψ : ℝ) (1 + 2 * |R|)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ Lψ.coe_nonneg) (abs_nonneg _)
    nlinarith [h2 p, h2 p', abs_nonneg p, abs_nonneg p', abs_nonneg R,
      mul_nonneg (abs_nonneg R) (abs_nonneg p), mul_nonneg (abs_nonneg R) (abs_nonneg p')]

/-- **State evolution for compressed sensing** (Donoho, Maleki and Montanari; Bayati and
Montanari, Theorem 2): when `d / n → α > 0`, the empirical average of a pseudo-Lipschitz function
of the effective observation `Aᵀ z^t + x^t` and the signal `x₀` converges in probability to its
expectation under `(X + τ t Z, X)`. Here `n = card (ι N)`, `d = card (κ N)`, `A = ξ / √n` and
`y = A x₀ + w`. -/
theorem tendsto_measureReal_csAmp (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hη : IsAmpDenoiser η η' L M) (t : ℕ)
    {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + x ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + |x| + |x'|) * |x - x'|)
    {ε : ℝ} (hε : 0 < ε) :
    letI τ := √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t)
    letI W := fun (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) =>
      Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ j, ψ (csAmpObservation (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' t j, p.1.2 j) -
        ∫ q, ψ (q.1 + τ * q.2, q.1) ∂μx.prod (gaussianReal 0 1)|}) atTop (𝓝 0) := by
  set c : ℝ → ℝ := fun s => max (-|R|) (min |R| s) with hcdef
  set τ := √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t) with hτ
  obtain ⟨hg, hf⟩ := isAmpSideDenoiser_cs R hη
  have hcm : Measurable c := by fun_prop
  have h := tendsto_measureReal_rectAmpField_snd (μu := μw) (μv := μx) (lam := 0) hα hn hmn
    hμw hμx hg hf (2 * t + 2) (ψ := fun q => ψ (c q.2 - q.1, c q.2))
    (hψm.comp (by fun_prop)) (Cψ := Cψ * (2 + 2 * R ^ 2)) (by positivity)
    (fun p s => (pseudoLipschitz_cs R hC hψC hψL (p := p) (p' := p) (abs_clamp_le R s)).1)
    (Lψ := Lψ * (1 + 2 * ‖R‖₊))
    (fun p p' s => by
      push_cast [Real.norm_eq_abs]
      exact (pseudoLipschitz_cs R hC hψC hψL (abs_clamp_le R s)).2) hε
  rw [rectAmpStateEvolution_cs hα.le hμx hμw t, ← hτ] at h
  have hI : ∫ q, ψ (c q.1 - (0 * q.1 + τ * q.2), c q.1) ∂μx.prod (gaussianReal 0 1) =
      ∫ q, ψ (q.1 + τ * q.2, q.1) ∂μx.prod (gaussianReal 0 1) := by
    rw [← integral_prod_gaussian_neg μx fun q => ψ (q.1 + τ * q.2, q.1)]
    refine integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae hμx).mono fun q hq => ?_)
    simp only [hcdef, clamp_eq hq, zero_mul, zero_add, mul_neg, sub_eq_add_neg]
  rw [hI] at h
  refine h.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with N hN
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  have hwR : ∀ᵐ f ∂Measure.pi fun _ : ι N => μw, ∀ i, |f i| ≤ R :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (μ := fun _ : ι N => μw) i).ae hμw
  have hxR : ∀ᵐ f ∂Measure.pi fun _ : κ N => μx, ∀ j, |f j| ≤ R :=
    ae_all_iff.2 fun j => (Measure.quasiMeasurePreserving_eval (μ := fun _ : κ N => μx) j).ae hμx
  have hdata : ∀ᵐ p ∂(Measure.pi fun _ : ι N => μw).prod (Measure.pi fun _ : κ N => μx),
      (∀ i, |p.1 i| ≤ R) ∧ ∀ j, |p.2 j| ≤ R :=
    (Measure.quasiMeasurePreserving_fst.ae hwR).and (Measure.quasiMeasurePreserving_snd.ae hxR)
  filter_upwards [(Measure.quasiMeasurePreserving_fst
    (ν := stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).ae hdata] with p hp
  have key := (rectAmpField_cs hN (fun i j => p.2 (i, j)) hp.1 hp.2 η η' t).2.1
  have e : (Fintype.card (κ N) : ℝ)⁻¹ * ∑ j, ψ (c (p.1.2 j) -
        (rectAmpField 0 (fun _ s q => q - c s)
          (fun k s p => ite (k = 0) (-c s) (η (k / 2 - 1) (c s - p) - c s)) (fun _ _ _ => 1)
          (fun k s p => ite (k = 0) 0 (-η' (k / 2 - 1) (c s - p))) p.1.1 p.1.2
          (fun i j => p.2 (i, j)) (2 * t + 2)).2 j, c (p.1.2 j)) =
      (Fintype.card (κ N) : ℝ)⁻¹ * ∑ j, ψ (csAmpObservation
        (Matrix.of fun i j => p.2 (i, j) / √(Fintype.card (ι N)))
        ((Matrix.of fun i j => p.2 (i, j) / √(Fintype.card (ι N))) *ᵥ p.1.2 + p.1.1) η η' t j,
          p.1.2 j) := by
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    rw [show c (p.1.2 j) = p.1.2 j from clamp_eq (hp.2 j), key]
    simp only [Pi.sub_apply, sub_sub_cancel]
  exact iff_of_eq (congrArg (fun z => ε ≤ |z - ∫ q, ψ (q.1 + τ * q.2, q.1)
    ∂μx.prod (gaussianReal 0 1)|) e)

end Limit

end ProbabilityTheory
