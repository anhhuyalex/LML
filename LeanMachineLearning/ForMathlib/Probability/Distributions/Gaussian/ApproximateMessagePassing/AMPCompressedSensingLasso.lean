/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingResidual
import LeanMachineLearning.ForMathlib.Statistics.LassoMessagePassing
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianRIP
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingChain
public import TauCeti.Analysis.Matrix.RestrictedIsometry
public import TauCeti.Analysis.SpecialFunctions.SoftThreshold
import LeanMachineLearning.ForMathlib.Analysis.Convex.Subgradient.SoftThreshold
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingFrequency
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingSoftThreshold
import LeanMachineLearning.ForMathlib.Statistics.LassoStability

/-!
# The lasso solution is close to the message passing iterate

With thresholds proportional to the noise level of state evolution, and the penalty calibrated to
them, approximate message passing almost solves the lasso at large times. If the design has the
restricted isometry property of an order above the number of nearly saturated coordinates, this
puts every lasso solution close to the iterate.

This is Theorem 1.8 of Bayati and Montanari in the regime where restricted isometry applies, that
is, where the limiting fraction of saturated coordinates is small. Their Lemmas 3.2–3.4, which
remove this restriction, are not formalized.

## Main results

* `ProbabilityTheory.tendsto_measureReal_lasso_sub_csAmp`: every lasso solution is within `ε` of
  the iterate, in mean square, with probability tending to `1`, for a design with the restricted
  isometry property.
* `ProbabilityTheory.exists_tendsto_measureReal_lasso_sub_csAmp_gaussian`: the same for the
  Gaussian design, when the saturated fraction is small.

## References

* M. Bayati and A. Montanari, *The LASSO risk for Gaussian matrices*, IEEE Trans. Inform.
  Theory 58 (2012), Theorem 1.8 and Section 3.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix TauCeti
open scoped NNReal Matrix.Norms.L2Operator RealInnerProductSpace

namespace ProbabilityTheory

/-- The observation minus the estimate is the adjoint of the design applied to the residual. -/
private theorem inner_csAmpObservation_sub {m d : Type*} [Fintype m] [Fintype d] [DecidableEq d]
    (W : Matrix m d ℝ) (y : m → ℝ) (η η' : ℕ → ℝ → ℝ) (t : ℕ) (v : EuclideanSpace ℝ d) :
    ⟪WithLp.toLp 2 (csAmpObservation W y η η' t) - WithLp.toLp 2 (csAmp W y η η' t).1, v⟫ =
      ⟪WithLp.toLp 2 (csAmp W y η η' t).2, W.toEuclideanLin v⟫ := by
  classical
  have e : WithLp.toLp 2 (csAmpObservation W y η η' t) - WithLp.toLp 2 (csAmp W y η η' t).1 =
      W.toEuclideanLin.adjoint (WithLp.toLp 2 (csAmp W y η η' t).2) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      csAmpObservation_def, WithLp.toLp_add, add_sub_cancel_right]
    rfl
  rw [e, LinearMap.adjoint_inner_left]

/-- The three error terms of a message passing step, per measurement. -/
private theorem amp_error_le {r q m A B d₁ d₂ μ η a b c : ℝ} (hr : 0 < r) (hq : q ≤ 2)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hx : a / r ≤ d₁) (hz : b / r ≤ d₂) (hz' : c / r ≤ B)
    (hc : 0 ≤ c) (hμ : |m| ≤ μ) (hη : 2 * d₁ + A * d₂ + μ * (A * B) ≤ η) :
    q * a + A * b + |m| * (A * c) ≤ r * η := by
  have hdiv {a b : ℝ} (h : a / r ≤ b) : a ≤ r * b := by
    rw [div_le_iff₀ hr] at h
    linarith
  have h := add_le_add (add_le_add (mul_le_mul hq (hdiv hx) ha zero_le_two)
    (mul_le_mul_of_nonneg_left (hdiv hz) hA))
    (mul_le_mul hμ (mul_le_mul_of_nonneg_left (hdiv hz') hA) (mul_nonneg hA hc)
      ((abs_nonneg _).trans hμ))
  refine h.trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hη hr.le))
  ring

/-- A tolerance small enough for both conclusions of the one-instance bound. -/
private theorem exists_tolerance {δ ε A c : ℝ} (hδ : δ < 1) (hε : 0 < ε) (hA : 0 ≤ A)
    (hc : 0 < c) :
    ∃ e : ℝ, 0 < e ∧ 8 * e / (1 - δ) < ε ∧ 2 * ((A + √(1 - δ)) * e) ≤ √(1 - δ) * c := by
  have hδ' : 0 < 1 - δ := sub_pos.2 hδ
  have hs : 0 < √(1 - δ) := Real.sqrt_pos.2 hδ'
  refine ⟨min ((1 - δ) * ε / 16) (√(1 - δ) * c / (2 * (A + √(1 - δ)))),
    lt_min (by positivity) (by positivity), ?_, ?_⟩
  · rw [div_lt_iff₀ hδ']
    have := min_le_left ((1 - δ) * ε / 16) (√(1 - δ) * c / (2 * (A + √(1 - δ))))
    nlinarith [mul_pos hδ' hε]
  · have h := min_le_right ((1 - δ) * ε / 16) (√(1 - δ) * c / (2 * (A + √(1 - δ))))
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]

/-- **One instance**: if the successive iterates at the time `t + 1` are close, the penalty nearly
matches the Onsager coefficient, and the design has the restricted isometry property of an order
above the number of nearly saturated coordinates, then every lasso solution is close to the
iterate. Norms are per measurement. -/
private theorem norm_sub_csAmp_le_of_lasso_minimizer {m d : Type*} [Fintype m] [Fintype d]
    [DecidableEq d] (W : Matrix m d ℝ) (y : m → ℝ) (lam : ℕ → ℝ) (t : ℕ)
    {lamP κ δ γ A d₁ d₂ B μ η : ℝ} {s k : ℕ} (xhat : EuclideanSpace ℝ d)
    (hm : 0 < Fintype.card m) (hlamP : 0 < lamP) (hθ : 0 < lam (t + 1)) (hA : ‖W‖ ≤ A)
    (hκ : 0 < κ) (hδ : δ < 1) (hRIP : W.HasRIP s δ) (hk : 1 ≤ k)
    (hγ : γ * Fintype.card m ≤ k)
    (hratio : lamP / lam (t + 1) ≤ 2) (hη : 2 * d₁ + A * d₂ + μ * (A * B) ≤ η)
    (hsmall : 2 * ((A + √(1 - δ)) * η) ≤ √(1 - δ) * (lamP * κ * √γ)) :
    letI η₀ := fun t => softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    letI x := fun t => WithLp.toLp 2 (csAmp W y η₀ η' t).1
    letI z := fun t => WithLp.toLp 2 (csAmp W y η₀ η' t).2
    ‖x (t + 2) - x (t + 1)‖ / √(Fintype.card m) ≤ d₁ →
    ‖z (t + 2) - z (t + 1)‖ / √(Fintype.card m) ≤ d₂ →
    ‖z (t + 1)‖ / √(Fintype.card m) ≤ B →
    |lamP / lam (t + 1) - (1 - (Fintype.card m : ℝ)⁻¹ *
      ∑ j, η' (t + 1) (csAmpObservation W y η₀ η' (t + 1) j))| ≤ μ →
    #{j | (1 - κ) * lam (t + 1) ≤ |csAmpObservation W y η₀ η' (t + 1) j|} + k ≤ s →
    (∀ v : EuclideanSpace ℝ d,
      ‖WithLp.toLp 2 y - W.toEuclideanLin xhat‖ ^ 2 / 2 + lamP * ∑ j, |xhat j| ≤
        ‖WithLp.toLp 2 y - W.toEuclideanLin v‖ ^ 2 / 2 + lamP * ∑ j, |v j|) →
    ‖xhat - x (t + 2)‖ / √(Fintype.card m) ≤ 8 * η / (1 - δ) := by
  classical
  intro hx hz hz' hμ hsat hmin
  set η₀ : ℕ → ℝ → ℝ := fun t => softThreshold (lam t) with hη₀
  set η' : ℕ → ℝ → ℝ := fun t x => if lam t < |x| then (1 : ℝ) else 0 with hη'
  set u := csAmpObservation W y η₀ η' (t + 1) with hu
  set r := √(Fintype.card m : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hm)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  have hδ' : 0 < 1 - δ := sub_pos.2 hδ
  have hop (v : EuclideanSpace ℝ d) : ‖W.toEuclideanLin v‖ ≤ A * ‖v‖ :=
    (l2_opNorm_mulVec W v).trans (by gcongr)
  have hxj (j : d) : (csAmp W y η₀ η' (t + 2)).1 j = softThreshold (lam (t + 1)) (u j) := by
    rw [csAmp_succ_fst, hu, csAmpObservation_def]
  have hres : WithLp.toLp 2 (csAmp W y η₀ η' (t + 2)).2 =
      WithLp.toLp 2 y - W.toEuclideanLin (WithLp.toLp 2 (csAmp W y η₀ η' (t + 2)).1) +
        ((Fintype.card m : ℝ)⁻¹ * ∑ j, η' (t + 1) (u j)) •
          WithLp.toLp 2 (csAmp W y η₀ η' (t + 1)).2 := by
    rw [csAmp_succ_snd, csAmp_succ_fst, hu, csAmpObservation_def, WithLp.toLp_add,
      WithLp.toLp_sub, WithLp.toLp_smul]
    rfl
  have hε : lamP / lam (t + 1) * ‖WithLp.toLp 2 (csAmp W y η₀ η' (t + 2)).1 -
        WithLp.toLp 2 (csAmp W y η₀ η' (t + 1)).1‖ +
      A * ‖WithLp.toLp 2 (csAmp W y η₀ η' (t + 2)).2 -
        WithLp.toLp 2 (csAmp W y η₀ η' (t + 1)).2‖ +
      |lamP / lam (t + 1) - (1 - (Fintype.card m : ℝ)⁻¹ * ∑ j, η' (t + 1) (u j))| *
        (A * ‖WithLp.toLp 2 (csAmp W y η₀ η' (t + 1)).2‖) ≤ r * η :=
    amp_error_le hr0 hratio hA0 (norm_nonneg _) hx hz hz' (norm_nonneg _) hμ hη
  have hsqk : √γ * r ≤ √(k : ℝ) := by
    rw [hr, ← Real.sqrt_mul' _ (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt hγ
  have h := norm_sub_le_of_amp_of_lasso_minimizer (W.toEuclideanLin) (WithLp.toLp 2 y)
    (c := √(1 - δ)) (ε := r * η) (k := k) (u := WithLp.toLp 2 u) (xhat := xhat) hlamP hθ hA0 hop
    (inner_csAmpObservation_sub W y η₀ η' (t + 1)) hxj hres hε hκ (Real.sqrt_pos.2 hδ') hk (fun T
      hT v hv => ?_) ?_ (hmin _)
  · rw [Real.sq_sqrt hδ'.le] at h
    rw [div_le_iff₀ hr0]
    exact h.trans_eq (by ring)
  · refine hRIP.sqrt_mul_norm_le_of_card hδ hsat hT v fun j hjT hj => hv j hjT ?_
    rw [mem_filter, not_and, not_le] at hj
    have h := (le_abs_div_sub_softThreshold_iff (u := u j) hθ
      (show 1 - κ ≤ 1 by linarith)).not.2 (not_le.2 (hj (mem_univ _)))
    rw [show (WithLp.toLp 2 u) j = u j from rfl,
      show (WithLp.toLp 2 (csAmp W y η₀ η' (t + 2)).1) j = softThreshold (lam (t + 1)) (u j) from
        hxj j]
    exact not_le.1 h
  · have h1 := mul_le_mul_of_nonneg_left hsmall hr0.le
    have h2 : 0 ≤ √(1 - δ) * (lamP * κ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hsqk h2
    linarith only [h1, h3]

/-- The bookkeeping of the three error terms. -/
private theorem two_mul_add_add_le {A B e : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 ≤ e) :
    2 * (e / 6) + A * (e / (3 * (A + 1))) + e / (3 * (A + 1) * (B + 1)) * (A * B) ≤ e := by
  have h1 : A * (e / (3 * (A + 1))) ≤ e / 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : e / (3 * (A + 1) * (B + 1)) * (A * B) ≤ e / 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg he (add_nonneg hA (add_nonneg hB zero_le_one))]
  linarith

/-- Rounding: the saturated coordinates and `⌈γ n⌉` more fit below `⌊ρ n⌋`. -/
private theorem card_add_ceil_le_floor {c : ℕ} {γ ρ₁ ρ n : ℝ} (hγ : 0 ≤ γ) (h1 : 1 ≤ γ * n)
    (hρ : ρ₁ + γ + 2 * γ ≤ ρ) (hn : 0 ≤ n) (hc : (c : ℝ) ≤ (ρ₁ + γ) * n) :
    c + ⌈γ * n⌉₊ ≤ ⌊ρ * n⌋₊ := by
  refine Nat.le_floor ?_
  have h2 := Nat.ceil_lt_add_one (mul_nonneg hγ hn)
  have h3 := mul_le_mul_of_nonneg_right hρ hn
  push_cast
  nlinarith

variable {μx μw : Measure ℝ} [IsProbabilityMeasure μx] [IsProbabilityMeasure μw] {α R : ℝ}
  {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]

local notation "ℙ" => fun N => Measure.prod (Measure.prod (Measure.pi fun _ : ι N => μw)
  (Measure.pi fun _ : κ N => μx)) (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))
local notation "𝐖[" N ", " p "]" =>
  Matrix.of fun i j => Prod.snd p (i, j) / √(Fintype.card (ι N))
local notation "𝐲[" N ", " p "]" =>
  𝐖[N, p] *ᵥ Prod.snd (Prod.fst p) + Prod.fst (Prod.fst p)
local notation "𝕊" => Sigma fun N => ((ι N → ℝ) × (κ N → ℝ)) × EuclideanSpace ℝ (ι N × κ N)
local notation "𝕃" => asymptoticallyLikely atTop ℙ

/-- The probability, under a product with a probability measure, of an event on the second
factor. -/
private theorem measureReal_prod_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [SFinite ν] (S : Set Y) :
    (μ.prod ν).real (Prod.snd ⁻¹' S) = ν.real S := by
  rw [← Set.univ_prod, measureReal_prod_prod, probReal_univ, one_mul]

/-- The cutoff in the definition of a saturated coordinate can be lowered a little without
crossing the level `ρ`. -/
private theorem exists_cutoff {a τ ρ : ℝ} (hτ : 0 < τ)
    (h : α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|} < ρ) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ κ₀ < 1 ∧
      α * (μx.prod (gaussianReal 0 1)).real {q | (1 - κ₀) * (a * τ) ≤ |q.1 + τ * q.2|} < ρ := by
  have hc : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1)) * (a * τ)) atTop (𝓝 (a * τ)) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1).mul_const (a * τ)
  have hlim := (tendsto_measureReal_abs_add_mul_ge (μx := μx) (tendsto_const_nhds (x := τ)) hc
    hτ.ne').const_mul α
  obtain ⟨n, h1, hn⟩ := ((hlim.eventually_lt_const h).and (eventually_ge_atTop 1)).exists
  have h2 : (1 : ℝ) < (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact ⟨1 / ((n : ℝ) + 1), by positivity, (div_lt_one (by positivity)).2 h2, h1⟩

omit [IsProbabilityMeasure μw] in
/-- The deterministic limits along the calibrated iteration: the saturated fraction stays below
a level above its limit, and the penalty matches the Onsager coefficient. -/
private theorem eventually_calibrated_limits {a τ lamP κ₀ ρ e : ℝ} (hα : 0 < α)
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hw : 0 < ∫ x, x ^ 2 ∂μw) (ha : 0 < a) (hτ : 0 < τ)
    (hfix : ∫ x, x ^ 2 ∂μw + α * ∫ x, ∫ z, (softThreshold (a * τ) (x + τ * z) - x) ^ 2
      ∂gaussianReal 0 1 ∂μx = τ ^ 2)
    {lam : ℕ → ℝ} (hlam : ∀ t, lam t = a * √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun t => softThreshold (lam t)) t))
    (hlamP : lamP =
      a * τ * (1 - α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|}))
    (hρ : α * (μx.prod (gaussianReal 0 1)).real
      {q | (1 - κ₀) * (a * τ) ≤ |q.1 + τ * q.2|} < ρ) (he : 0 < e) :
    letI σ := fun t => √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun t => softThreshold (lam t)) t)
    (∀ᶠ t in atTop, α * (μx.prod (gaussianReal 0 1)).real
        {q | (1 - κ₀) * lam (t + 1) ≤ |q.1 + σ (t + 1) * q.2|} < ρ) ∧
      (∀ᶠ t in atTop, |lamP / lam (t + 1) - (1 - α * (μx.prod (gaussianReal 0 1)).real
        {q | lam (t + 1) ≤ |q.1 + σ (t + 1) * q.2|})| ≤ e) ∧
      ∀ᶠ t in atTop, lamP / lam (t + 1) ≤ 2 := by
  have hT := (tendsto_csStateEvolution_softThreshold hμx hw hα.le ha.le hτ hfix hlam).sqrt
  rw [Real.sqrt_sq hτ.le] at hT
  have hlamθ : Tendsto lam atTop (𝓝 (a * τ)) := (hT.const_mul a).congr fun t => (hlam t).symm
  have hshift := tendsto_add_atTop_nat 1
  have hsat := (tendsto_measureReal_abs_add_mul_ge (μx := μx) hT (hlamθ.const_mul (1 - κ₀))
    hτ.ne').const_mul α
  have hb := tendsto_measureReal_saturated_stateEvolution (r := 1) hμx hw hα.le ha.le hτ hfix hlam
  simp only [one_mul] at hb
  set b := α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|} with hbdef
  have hratio : Tendsto (fun t => lamP / lam t) atTop (𝓝 (1 - b)) := by
    have h := (tendsto_const_nhds (x := lamP)).div hlamθ (mul_pos ha hτ).ne'
    rwa [show lamP / (a * τ) = 1 - b by
      rw [hlamP, mul_div_cancel_left₀ _ (mul_pos ha hτ).ne']] at h
  have hmis := (hratio.sub ((hb.const_mul α).const_sub 1)).abs
  rw [← hbdef, sub_self, abs_zero] at hmis
  have hb0 : 0 ≤ b := mul_nonneg hα.le measureReal_nonneg
  exact ⟨hshift.eventually (hsat.eventually_lt_const hρ),
    hshift.eventually (hmis.eventually_le_const he),
    hshift.eventually (hratio.eventually_le_const (by linarith))⟩

/-- The fraction of nearly saturated coordinates, per measurement, at a fixed time. -/
private theorem eventually_card_saturated_le (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hw : 0 < ∫ x, x ^ 2 ∂μw)
    {lam : ℕ → ℝ} (hlam : ∀ t, 0 ≤ lam t) (t : ℕ) (c : ℝ) {ρ : ℝ}
    (hρ : α * (μx.prod (gaussianReal 0 1)).real {q | c ≤ |q.1 +
      √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α (fun t => softThreshold (lam t)) t) * q.2|} < ρ) :
    letI η := fun t => softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    ∀ᶠ s : 𝕊 in 𝕃,
      (#{j | c ≤ |csAmpObservation 𝐖[s.1, s.2] 𝐲[s.1, s.2] η η' t j|} : ℝ) ≤
        ρ * Fintype.card (ι s.1) := by
  classical
  set η : ℕ → ℝ → ℝ := fun u => softThreshold (lam u) with hη
  set η' : ℕ → ℝ → ℝ := fun u x => if lam u < |x| then (1 : ℝ) else 0 with hη'
  set τ := √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t) with hτ
  have h := (tendsto_asymptoticallyLikely_iff_measureReal (P := ℙ)
    (X := fun N p => (Fintype.card (κ N) : ℝ)⁻¹ *
      ∑ j, if c ≤ |csAmpObservation 𝐖[N, p] 𝐲[N, p] η η' t j| then (1 : ℝ) else 0)).2
    fun ε hε => tendsto_measureReal_csAmp_abs_ge_frequency_of_approximation hα hn hmn hμx hμw
      (isAmpApproximation_softThreshold hlam) t
      (fun u _ => hw.trans_le (le_csStateEvolution μx _ hα.le _ u)) c hε
  rw [show ((μx.prod (gaussianReal 0 1)).map fun q => q.1 + τ * q.2).real {x | c ≤ |x|} =
      (μx.prod (gaussianReal 0 1)).real {q | c ≤ |q.1 + τ * q.2|} from
    map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))] at h
  have hr := (hmn.comp (tendsto_fst_asymptoticallyLikely (P := ℙ))).mul h
  have hn0 : ∀ᶠ s : 𝕊 in 𝕃, 0 < Fintype.card (ι s.1) :=
    (tendsto_fst_asymptoticallyLikely (P := ℙ)).eventually (hn.eventually_gt_atTop 0)
  filter_upwards [hr.eventually_le_const hρ, hn0] with s hs h0
  rw [Function.comp_apply, div_card_mul_average, sum_boole,
    div_le_iff₀ (by exact_mod_cast h0)] at hs
  exact hs

/-- The asymptotically likely form of `tendsto_measureReal_lasso_sub_csAmp`: for large `t`, on
asymptotically likely events every lasso solution is close to the iterate. -/
private theorem eventually_forall_lasso_minimizer_norm_sub_lt [∀ N, DecidableEq (κ N)] (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hw : 0 < ∫ x, x ^ 2 ∂μw)
    {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ)
    (hfix : ∫ x, x ^ 2 ∂μw + α * ∫ x, ∫ z, (softThreshold (a * τ) (x + τ * z) - x) ^ 2
      ∂gaussianReal 0 1 ∂μx = τ ^ 2)
    (hcontr : α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|} < 1)
    {lam : ℕ → ℝ} (hlam : ∀ t, lam t = a * √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun t => softThreshold (lam t)) t))
    {lamP : ℝ} (hlamP : lamP =
      a * τ * (1 - α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|}))
    {δ ρ : ℝ} (hδ : δ < 1)
    (hρ : α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|} < ρ)
    (hRIP : Tendsto (fun N => (ℙ N).real
      {p | ¬ (𝐖[N, p]).HasRIP ⌊ρ * Fintype.card (ι N)⌋₊ δ}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    letI η := fun t => softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    ∀ᶠ t in atTop, ∀ᶠ s : 𝕊 in 𝕃, ∀ xhat : EuclideanSpace ℝ (κ s.1),
      (∀ v : EuclideanSpace ℝ (κ s.1),
        ‖WithLp.toLp 2 𝐲[s.1, s.2] - (𝐖[s.1, s.2]).toEuclideanLin xhat‖ ^ 2 / 2 +
            lamP * ∑ j, |xhat j| ≤
          ‖WithLp.toLp 2 𝐲[s.1, s.2] - (𝐖[s.1, s.2]).toEuclideanLin v‖ ^ 2 / 2 +
            lamP * ∑ j, |v j|) →
      ‖xhat - WithLp.toLp 2 (csAmp 𝐖[s.1, s.2] 𝐲[s.1, s.2] η η' (t + 2)).1‖ /
        √(Fintype.card (ι s.1)) < ε := by
  set η : ℕ → ℝ → ℝ := fun u => softThreshold (lam u) with hη
  set η' : ℕ → ℝ → ℝ := fun u x => if lam u < |x| then (1 : ℝ) else 0 with hη'
  have hθ (t : ℕ) : 0 < lam t := (hlam t).symm ▸
    mul_pos ha (Real.sqrt_pos.2 (hw.trans_le (le_csStateEvolution μx _ hα.le _ t)))
  have hlamP0 : 0 < lamP := hlamP ▸ mul_pos (mul_pos ha hτ) (sub_pos.2 hcontr)
  obtain ⟨κ₀, hκ0, hκ1, hρ1⟩ := exists_cutoff (μx := μx) (a := a) hτ hρ
  set ρ₁ := α * (μx.prod (gaussianReal 0 1)).real
    {q | (1 - κ₀) * (a * τ) ≤ |q.1 + τ * q.2|} with hρ₁
  set γ := (ρ - ρ₁) / 4 with hγdef
  have hγ : 0 < γ := by linarith
  obtain ⟨A, hA, hdata⟩ := eventually_data (μx := μx) (μw := μw) (κ := κ) hα hn hmn hμx hμw
  obtain ⟨B, hB0, hB⟩ :=
    exists_eventually_norm_residual_le hα hn hmn hμx hμw hw ha.le hτ hfix hcontr hlam
  obtain ⟨e, he0, hfin, hsmall⟩ := exists_tolerance hδ hε hA.le
    (mul_pos (mul_pos hlamP0 hκ0) (Real.sqrt_pos.2 hγ))
  obtain ⟨hsat, hmis, hratio⟩ := eventually_calibrated_limits hα hμx hw ha hτ hfix hlam hlamP
    (κ₀ := κ₀) (show ρ₁ < ρ₁ + γ by linarith) (show 0 < e / (6 * (A + 1) * (B + 1)) by positivity)
  obtain ⟨-, -, D, -, -, -, -, -, -, hD0, -, -, hdx⟩ :=
    exists_lasso_limits hα hn hmn hμx hμw hw ha.le hτ hfix hcontr hlam
  have hshift := tendsto_add_atTop_nat 1
  filter_upwards [hD0.eventually_lt_const (div_pos he0 (by norm_num : (0 : ℝ) < 6)),
    hshift.eventually (eventually_residual_increment_lt hα hn hmn hμx hμw hw ha.le hτ hfix hcontr
      hlam (show 0 < e / (3 * (A + 1)) by positivity)),
    hshift.eventually hB, hsat, hmis, hratio] with t hDt hz hzB hsatt hmist hratiot
  have hc := tendsto_onsager_softThreshold hα hn hmn hμx hμw hw (fun t => (hθ t).le) (t + 1)
  have hγn : ∀ᶠ s : 𝕊 in 𝕃, 1 ≤ γ * Fintype.card (ι s.1) :=
    (tendsto_fst_asymptoticallyLikely (P := ℙ)).eventually
      (((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop hγ).eventually_ge_atTop 1)
  have hR : ∀ᶠ s : 𝕊 in 𝕃, (𝐖[s.1, s.2]).HasRIP ⌊ρ * Fintype.card (ι s.1)⌋₊ δ :=
    eventually_asymptoticallyLikely_iff_measureReal.2 hRIP
  filter_upwards [hdata, (hdx t).eventually_le_const hDt, hz, hzB,
    hc.eventually (Metric.closedBall_mem_nhds _
      (show 0 < e / (6 * (A + 1) * (B + 1)) by positivity)),
    eventually_card_saturated_le hα hn hmn hμx hμw hw (fun t => (hθ t).le) (t + 1)
      ((1 - κ₀) * lam (t + 1)) hsatt, hγn, hR]
    with s ⟨⟨h0, _⟩, hop, _, _⟩ hxs hzs hzBs hcs hsats h1 hRs xhat hmin
  have h := norm_sub_csAmp_le_of_lasso_minimizer (κ := κ₀) (γ := γ) (A := A) (B := B) (η := e)
    (d₁ := e / 6) (d₂ := e / (3 * (A + 1))) (μ := e / (3 * (A + 1) * (B + 1)))
    (δ := δ) (s := ⌊ρ * Fintype.card (ι s.1)⌋₊) (k := ⌈γ * Fintype.card (ι s.1)⌉₊)
    𝐖[s.1, s.2] 𝐲[s.1, s.2] lam t xhat h0 hlamP0 (hθ _) hop hκ0 hδ hRs
    (Nat.one_le_ceil_iff.2 (lt_of_lt_of_le one_pos h1)) (Nat.le_ceil _) hratiot
    (two_mul_add_add_le hA.le hB0 he0.le) hsmall (hxs.trans (by linarith)) hzs.le hzBs ?_ ?_ hmin
  · exact h.trans_lt hfin
  · have h4 : e / (6 * (A + 1) * (B + 1)) + e / (6 * (A + 1) * (B + 1)) =
        e / (3 * (A + 1) * (B + 1)) := by
      field_simp
      ring
    refine (abs_sub_le _ _ _).trans ((add_le_add hmist ?_).trans_eq h4)
    rwa [sub_sub_sub_cancel_left, ← Real.dist_eq]
  · exact card_add_ceil_le_floor hγ.le h1 (by rw [hγdef]; linarith) (Nat.cast_nonneg _) hsats

/-- **Every lasso solution is close to the message passing iterate** (Bayati and Montanari, lasso
risk, Theorem 1.8, in the regime of restricted isometry). The thresholds are `a τ_t`, where `τ > 0`
solves the state evolution equation, the penalty is `a τ (1 - b)` with
`b = α P(a τ ≤ |X + τ Z|) < 1`, and the design has with high probability the restricted isometry
property of order `ρ n` for some `ρ > b`. Then for every `ε > 0` and large `t`, the probability
that some lasso solution is at mean squared distance `ε` or more from the iterate tends to `0`. -/
theorem tendsto_measureReal_lasso_sub_csAmp [∀ N, DecidableEq (κ N)] (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hw : 0 < ∫ x, x ^ 2 ∂μw)
    {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ)
    (hfix : ∫ x, x ^ 2 ∂μw + α * ∫ x, ∫ z, (softThreshold (a * τ) (x + τ * z) - x) ^ 2
      ∂gaussianReal 0 1 ∂μx = τ ^ 2)
    (hcontr : α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|} < 1)
    {lam : ℕ → ℝ} (hlam : ∀ t, lam t = a * √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun t => softThreshold (lam t)) t))
    {lamP : ℝ} (hlamP : lamP =
      a * τ * (1 - α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|}))
    {δ ρ : ℝ} (hδ : δ < 1)
    (hρ : α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|} < ρ)
    (hRIP : Tendsto (fun N => (ℙ N).real
      {p | ¬ (𝐖[N, p]).HasRIP ⌊ρ * Fintype.card (ι N)⌋₊ δ}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    letI η := fun t => softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    ∀ᶠ t in atTop, Tendsto (fun N => (ℙ N).real
      {p | ∃ xhat : EuclideanSpace ℝ (κ N),
        (∀ v : EuclideanSpace ℝ (κ N),
          ‖WithLp.toLp 2 𝐲[N, p] - (𝐖[N, p]).toEuclideanLin xhat‖ ^ 2 / 2 +
              lamP * ∑ j, |xhat j| ≤
            ‖WithLp.toLp 2 𝐲[N, p] - (𝐖[N, p]).toEuclideanLin v‖ ^ 2 / 2 + lamP * ∑ j, |v j|) ∧
        ε ≤ (Fintype.card (ι N) : ℝ)⁻¹ *
          ‖xhat - WithLp.toLp 2 (csAmp 𝐖[N, p] 𝐲[N, p] η η' (t + 2)).1‖ ^ 2}) atTop (𝓝 0) := by
  set η : ℕ → ℝ → ℝ := fun u => softThreshold (lam u) with hη
  set η' : ℕ → ℝ → ℝ := fun u x => if lam u < |x| then (1 : ℝ) else 0 with hη'
  have key : ∀ᶠ t in atTop, ∀ᶠ s : 𝕊 in 𝕃, ∀ xhat : EuclideanSpace ℝ (κ s.1),
      (∀ v : EuclideanSpace ℝ (κ s.1),
        ‖WithLp.toLp 2 𝐲[s.1, s.2] - (𝐖[s.1, s.2]).toEuclideanLin xhat‖ ^ 2 / 2 +
            lamP * ∑ j, |xhat j| ≤
          ‖WithLp.toLp 2 𝐲[s.1, s.2] - (𝐖[s.1, s.2]).toEuclideanLin v‖ ^ 2 / 2 +
            lamP * ∑ j, |v j|) →
      ‖xhat - WithLp.toLp 2 (csAmp 𝐖[s.1, s.2] 𝐲[s.1, s.2] η η' (t + 2)).1‖ /
        √(Fintype.card (ι s.1)) < √ε :=
    eventually_forall_lasso_minimizer_norm_sub_lt hα hn hmn hμx hμw hw ha hτ hfix hcontr hlam
      hlamP hδ hρ hRIP (Real.sqrt_pos.2 hε)
  filter_upwards [key] with t ht
  rw [eventually_asymptoticallyLikely_iff_measureReal] at ht
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun N => ?_) ht
  refine measureReal_mono fun p hp h => ?_
  obtain ⟨xhat, hmin, hfar⟩ := hp
  refine hfar.not_gt ?_
  have h' := h xhat hmin
  rw [Real.lt_sqrt (by positivity), div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h'
  rwa [inv_mul_eq_div]

universe u v in
/-- **The lasso solution for a Gaussian design** (Bayati and Montanari, lasso risk, Theorem 1.8,
for sparse enough saturation). There is a universal `C` such that the conclusion of
`tendsto_measureReal_lasso_sub_csAmp` holds with no hypothesis on the design as soon as the limiting
saturated fraction is below some `ρ < α` with `C ρ log (e α / ρ) < 1`. -/
theorem exists_tendsto_measureReal_lasso_sub_csAmp_gaussian :
    ∃ C : ℝ, 0 < C ∧ ∀ {μx μw : Measure ℝ} [IsProbabilityMeasure μx] [IsProbabilityMeasure μw]
      {α R : ℝ} {ι : ℕ → Type u} {κ : ℕ → Type v} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
      [∀ N, DecidableEq (κ N)] (_hα : 0 < α)
    (_hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (_hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (_hμx : ∀ᵐ x ∂μx, |x| ≤ R) (_hμw : ∀ᵐ x ∂μw, |x| ≤ R) (_hw : 0 < ∫ x, x ^ 2 ∂μw)
    {a τ : ℝ} (_ha : 0 < a) (_hτ : 0 < τ)
    (_hfix : ∫ x, x ^ 2 ∂μw + α * ∫ x, ∫ z, (softThreshold (a * τ) (x + τ * z) - x) ^ 2
      ∂gaussianReal 0 1 ∂μx = τ ^ 2)
    (_hcontr : α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|} < 1)
    {lam : ℕ → ℝ} (_hlam : ∀ t, lam t = a * √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun t => softThreshold (lam t)) t))
    {lamP : ℝ} (_hlamP : lamP =
      a * τ * (1 - α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|}))
    {ρ : ℝ} (_hρα : ρ < α) (_hC : C * ρ * Real.log (Real.exp 1 * α / ρ) < 1)
    (_hρ : α * (μx.prod (gaussianReal 0 1)).real {q | a * τ ≤ |q.1 + τ * q.2|} < ρ)
    {ε : ℝ} (_hε : 0 < ε),
    letI η := fun t => softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    letI W := fun (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) =>
      Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
    letI y := fun (N : ℕ) (p : ((ι N → ℝ) × (κ N → ℝ)) × EuclideanSpace ℝ (ι N × κ N)) =>
      W N p.2 *ᵥ p.1.2 + p.1.1
    ∀ᶠ t in atTop, Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ∃ xhat : EuclideanSpace ℝ (κ N),
        (∀ v : EuclideanSpace ℝ (κ N),
          ‖WithLp.toLp 2 (y N p) - (W N p.2).toEuclideanLin xhat‖ ^ 2 / 2 +
              lamP * ∑ j, |xhat j| ≤
            ‖WithLp.toLp 2 (y N p) - (W N p.2).toEuclideanLin v‖ ^ 2 / 2 + lamP * ∑ j, |v j|) ∧
        ε ≤ (Fintype.card (ι N) : ℝ)⁻¹ *
          ‖xhat - WithLp.toLp 2 (csAmp (W N p.2) (y N p) η η' (t + 2)).1‖ ^ 2}) atTop (𝓝 0) := by
  obtain ⟨C, hC0, h⟩ := exists_tendsto_measureReal_not_hasRIP_gaussian.{u, v}
  refine ⟨4 * C, by positivity, ?_⟩
  intro μx μw _ _ α R ι κ _ _ _ hα hn hmn hμx hμw hw a τ ha hτ hfix hcontr lam hlam lamP hlamP
    ρ hρα hC hρ ε hε
  have hρ0 : 0 < ρ := lt_of_le_of_lt (mul_nonneg hα.le measureReal_nonneg) hρ
  have hdes : Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
      (Measure.pi fun _ : κ N => μx)).prod
        (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ¬(Matrix.of fun i j => p.2 (i, j) / √(Fintype.card (ι N))).HasRIP
        ⌊ρ * Fintype.card (ι N)⌋₊ (1 / 2)}) atTop (𝓝 0) :=
    (h hn hmn hρ0 hρα (δ := 1 / 2) (by norm_num) (by norm_num) (by linarith)).congr fun N =>
      (measureReal_prod_snd _ _ _).symm
  exact tendsto_measureReal_lasso_sub_csAmp (μx := μx) (μw := μw) (ι := ι) (κ := κ) (α := α)
    (R := R) hα hn hmn hμx hμw hw ha hτ hfix hcontr hlam hlamP (δ := 1 / 2) (ρ := ρ)
    (by norm_num) hρ hdes hε

end ProbabilityTheory
