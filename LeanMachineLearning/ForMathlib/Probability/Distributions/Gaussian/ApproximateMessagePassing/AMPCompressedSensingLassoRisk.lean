/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingLasso
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingChain
public import TauCeti.Analysis.Matrix.RestrictedIsometry
public import TauCeti.Analysis.SpecialFunctions.SoftThreshold
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SmoothedPosPart
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingResidual
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingSoftThreshold
import LeanMachineLearning.ForMathlib.Probability.Moments.PseudoLipschitzAverage

/-!
# The risk of the lasso in compressed sensing

Averages of pseudo-Lipschitz test functions over any lasso solution and the signal converge to the
corresponding Gaussian average of the soft thresholded scalar channel.

## Main results

* `ProbabilityTheory.tendsto_measureReal_lasso_risk`.

## References

* M. Bayati and A. Montanari, *The LASSO risk for Gaussian matrices*, IEEE Trans. Inform. Theory
  58 (2012), Theorem 1.5.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix TauCeti
open scoped NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- The soft thresholded field composed with a pseudo-Lipschitz test function is again a test
function for state evolution. -/
private theorem comp_softThreshold_growth {θ : ℝ} (hθ : 0 ≤ θ) {ψ : ℝ × ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hψC : ∀ x v, |ψ (x, v)| ≤ C * (1 + x ^ 2)) {L : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ L * (1 + |x| + |x'|) * |x - x'|) :
    (∀ x v, |ψ (softThreshold θ x, v)| ≤ C * (1 + x ^ 2)) ∧
      ∀ x x' v, |ψ (softThreshold θ x, v) - ψ (softThreshold θ x', v)| ≤
        L * (1 + |x| + |x'|) * |x - x'| := by
  have h0 (x : ℝ) : |softThreshold θ x| ≤ |x| := by
    simpa [softThreshold_zero_right θ] using (lipschitzWith_softThreshold hθ).dist_le_mul x 0
  have h1 (x x' : ℝ) : |softThreshold θ x - softThreshold θ x'| ≤ |x - x'| := by
    simpa [Real.dist_eq] using (lipschitzWith_softThreshold hθ).dist_le_mul x x'
  refine ⟨fun x v => (hψC _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (sq_le_sq.2 (h0 x)) 1) hC), fun x x' v => (hψL _ _ _).trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right (h0 x) 1) (h0 x'))
    L.coe_nonneg) (h1 x x') (abs_nonneg _) (by positivity)

/-- A positive radius at most `1` whose multiple by `K` is below `c`. -/
private theorem exists_le_one_mul_lt (K : ℝ) {c : ℝ} (hc : 0 < c) (hK : 0 ≤ K := by positivity) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ K * d < c :=
  let ⟨d, hd0, hd⟩ := exists_pos_mul_lt hc K
  ⟨min 1 d, lt_min one_pos hd0, min_le_left _ _,
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hK).trans_lt hd⟩

/-- The square is a test function for state evolution. -/
private theorem sq_fst_growth :
    (∀ x v : ℝ, |(fun q : ℝ × ℝ => q.1 ^ 2) (x, v)| ≤ 1 * (1 + x ^ 2)) ∧
      ∀ x x' v : ℝ, |(fun q : ℝ × ℝ => q.1 ^ 2) (x, v) - (fun q : ℝ × ℝ => q.1 ^ 2) (x', v)| ≤
        (1 : ℝ≥0) * (1 + |x| + |x'|) * |x - x'| := by
  refine ⟨fun x _ => by rw [abs_of_nonneg (sq_nonneg x), one_mul]; linarith, fun x x' _ => ?_⟩
  rw [sq_sub_sq, abs_mul, NNReal.coe_one, one_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)

/-- Averages over two families which are close in mean square per measurement are close per
coordinate, when there are at least `α / 2` coordinates per measurement. -/
private theorem abs_average_sub_lt_of_norm_sub {d : Type*} [Fintype d] {n α B δ : ℝ}
    {ψ : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ L * (1 + |x| + |x'|) * |x - x'|)
    (x y : EuclideanSpace ℝ d) (v : d → ℝ) (hα : 0 < α) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hn : 0 < n) (hd : α / 2 ≤ Fintype.card d / n)
    (hy : (Fintype.card d : ℝ)⁻¹ * ∑ j, y j ^ 2 ≤ B)
    (hxy : n⁻¹ * ‖x - y‖ ^ 2 ≤ α * δ ^ 2 / 2) :
    |(Fintype.card d : ℝ)⁻¹ * ∑ j, ψ (x j, v j) - (Fintype.card d : ℝ)⁻¹ * ∑ j, ψ (y j, v j)| ≤
      L * √(3 * (2 + 4 * B)) * δ := by
  have hcard : (0 : ℝ) < Fintype.card d := by
    have h := (div_pos hα zero_lt_two).trans_le hd
    exact (div_pos_iff_of_pos_right hn).1 h
  refine abs_average_sub_le_of_pseudoLipschitz (ψ := ψ) hψL (x := x) (y := y) v hB hδ hδ1
    (by simpa only [Real.norm_eq_abs, sq_abs] using hy) ?_
  simp only [Real.norm_eq_abs, sq_abs]
  have hsum : ∑ j, (x j - y j) ^ 2 = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hsum, inv_mul_le_iff₀ hcard]
  rw [inv_mul_le_iff₀ hn] at hxy
  rw [le_div_iff₀ hn] at hd
  nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg δ)]

/-- **One instance of the risk bound**: if the averages of `ψ` and of the square over the iterate
are close to their state evolution values, these are close to their limits, and `xhat` is close to
the iterate in mean square, then the average of `ψ` over `xhat` is close to its limit. -/
private theorem abs_average_sub_lt_of_state_evolution {d : Type*} [Fintype d]
    {n α d₀ ε E Eₜ M Mₜ : ℝ} {ψ : ℝ × ℝ → ℝ} {L : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ L * (1 + |x| + |x'|) * |x - x'|)
    (xhat x : EuclideanSpace ℝ d) (v : d → ℝ) (hα : 0 < α) (hM : 0 ≤ M) (hd₀ : 0 ≤ d₀)
    (hd1 : d₀ ≤ 1) (hn : 0 < n) (hd : α / 2 ≤ Fintype.card d / n)
    (hL : L * √(3 * (2 + 4 * (M + 1))) * d₀ < ε / 3)
    (hsq : |(Fintype.card d : ℝ)⁻¹ * ∑ j, x j ^ 2 - Mₜ| < 1 / 2) (hMt : |Mₜ - M| < 1 / 2)
    (hψx : |(Fintype.card d : ℝ)⁻¹ * ∑ j, ψ (x j, v j) - Eₜ| < ε / 3) (hEt : |Eₜ - E| < ε / 3)
    (hxy : n⁻¹ * ‖xhat - x‖ ^ 2 ≤ α * d₀ ^ 2 / 2) :
    |(Fintype.card d : ℝ)⁻¹ * ∑ j, ψ (xhat j, v j) - E| < ε := by
  have hsqM : (Fintype.card d : ℝ)⁻¹ * ∑ j, x j ^ 2 ≤ M + 1 := by
    linarith [(abs_sub_lt_iff.1 hsq).1, (abs_sub_lt_iff.1 hMt).1]
  have h := abs_average_sub_lt_of_norm_sub hψL xhat x v hα (by positivity) hd₀ hd1 hn hd hsqM hxy
  refine (abs_sub_le _ _ _).trans_lt (lt_of_le_of_lt (add_le_add h
    ((abs_sub_le _ Eₜ _).trans (add_le_add hψx.le hEt.le))) ?_)
  linarith

variable {μx μw : Measure ℝ} [IsProbabilityMeasure μx] [IsProbabilityMeasure μw] {α R : ℝ}
  {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]

local notation "ℙ" => fun N => Measure.prod (Measure.prod (Measure.pi fun _ : ι N => μw)
  (Measure.pi fun _ : κ N => μx)) (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))
local notation "𝐖[" N ", " p "]" =>
  Matrix.of fun i j => Prod.snd p (i, j) / √(Fintype.card (ι N))
local notation "𝐲[" N ", " p "]" =>
  𝐖[N, p] *ᵥ Prod.snd (Prod.fst p) + Prod.fst (Prod.fst p)

/-- State evolution for the average of `φ` over the estimate after the soft threshold. -/
private theorem tendsto_measureReal_average_estimate (hα : 0 < α)
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hw : 0 < ∫ x, x ^ 2 ∂μw)
    {lam : ℕ → ℝ} (hlam : ∀ t, 0 ≤ lam t) (t : ℕ) {φ : ℝ × ℝ → ℝ} (hφm : Measurable φ)
    {C : ℝ} (hC : 0 ≤ C) (hφC : ∀ x v, |φ (x, v)| ≤ C * (1 + x ^ 2)) {L : ℝ≥0}
    (hφL : ∀ x x' v, |φ (x, v) - φ (x', v)| ≤ L * (1 + |x| + |x'|) * |x - x'|)
    {e : ℝ} (he : 0 < e) :
    letI η := fun t => softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    letI σ := √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t)
    Tendsto (fun N => (ℙ N).real
      {p | e ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ j, φ (softThreshold (lam t) (csAmpObservation 𝐖[N, p] 𝐲[N, p] η η' t j), p.1.2 j) -
        ∫ q, φ (softThreshold (lam t) (q.1 + σ * q.2), q.1) ∂μx.prod (gaussianReal 0 1)|})
      atTop (𝓝 0) :=
  tendsto_measureReal_csAmp_softThreshold (ι := ι) (κ := κ) hα hn hmn hμx hμw hlam t
    (fun s _ => hw.trans_le (le_csStateEvolution μx _ hα.le _ s))
    (ψ := fun q => φ (softThreshold (lam t) q.1, q.2))
    (hφm.comp (((continuous_softThreshold (hlam _)).measurable.comp measurable_fst).prodMk
      measurable_snd)) hC (comp_softThreshold_growth (hlam _) hC hφC hφL).1
    (comp_softThreshold_growth (hlam _) hC hφC hφL).2 he

/-- **The lasso risk** (Bayati and Montanari, lasso risk, Theorem 1.5, in the regime of restricted
isometry). In the setting of `tendsto_measureReal_lasso_sub_csAmp`, for every pseudo-Lipschitz
test function `ψ` with quadratic growth and every `ε > 0`, the probability that some lasso
solution `xhat` has `|p⁻¹ Σ_j ψ(xhat_j, x_j) - E ψ(η(X + τ Z), X)| ≥ ε` tends to `0`, where `η`
is soft thresholding at `a τ`. The convergence is in probability; the source proves it almost
surely. -/
theorem tendsto_measureReal_lasso_risk [∀ N, DecidableEq (κ N)] (hα : 0 < α)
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
    {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + x ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + |x| + |x'|) * |x - x'|)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => (ℙ N).real
      {p | ∃ xhat : EuclideanSpace ℝ (κ N),
        (∀ v : EuclideanSpace ℝ (κ N),
          ‖WithLp.toLp 2 (𝐲[N, p]) - (𝐖[N, p]).toEuclideanLin xhat‖ ^ 2 / 2 +
              lamP * ∑ j, |xhat j| ≤
            ‖WithLp.toLp 2 (𝐲[N, p]) - (𝐖[N, p]).toEuclideanLin v‖ ^ 2 / 2 +
              lamP * ∑ j, |v j|) ∧
        ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ * ∑ j, ψ (xhat j, p.1.2 j) -
          ∫ q, ψ (softThreshold (a * τ) (q.1 + τ * q.2), q.1) ∂μx.prod (gaussianReal 0 1)|})
      atTop (𝓝 0) := by
  set η : ℕ → ℝ → ℝ := fun u => softThreshold (lam u) with hη
  set η' : ℕ → ℝ → ℝ := fun u x => if lam u < |x| then (1 : ℝ) else 0 with hη'
  set σ : ℕ → ℝ := fun t => √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t) with hσ
  have hlam0 (t : ℕ) : 0 ≤ lam t := by rw [hlam t]; positivity
  have hsT : Tendsto σ atTop (𝓝 τ) := by
    have h := (tendsto_csStateEvolution_softThreshold hμx hw hα.le ha.le hτ hfix hlam).sqrt
    rwa [Real.sqrt_sq hτ.le] at h
  have hlamθ : Tendsto lam atTop (𝓝 (a * τ)) := (hsT.const_mul a).congr fun t => (hlam t).symm
  set E := ∫ q, ψ (softThreshold (a * τ) (q.1 + τ * q.2), q.1) ∂μx.prod (gaussianReal 0 1) with hE
  set M := ∫ q, softThreshold (a * τ) (q.1 + τ * q.2) ^ 2 ∂μx.prod (gaussianReal 0 1) with hM
  obtain ⟨d, hd0, hd1, hLd⟩ := exists_le_one_mul_lt (Lψ * √(3 * (2 + 4 * (M + 1))))
    (show 0 < ε / 3 by positivity)
  have hclose := tendsto_measureReal_lasso_sub_csAmp (ι := ι) (κ := κ) hα hn hmn hμx hμw hw ha
    hτ hfix hcontr hlam hlamP hδ hρ hRIP (ε := α * d ^ 2 / 2) (by positivity)
  have hshift := tendsto_add_atTop_nat 1
  have hψlim := tendsto_integral_comp_softThreshold hμx hlam0 hlamθ hsT hψm hC hψC hψL
  have hMlim := tendsto_integral_comp_softThreshold hμx hlam0 hlamθ hsT
    (ψ := fun q => q.1 ^ 2) (by fun_prop) zero_le_one sq_fst_growth.1 sq_fst_growth.2
  obtain ⟨t, ht, htψ, htM⟩ := (hclose.and
    ((hshift.eventually (Metric.tendsto_nhds.1 hψlim (ε / 3) (by positivity))).and
      (hshift.eventually (Metric.tendsto_nhds.1 hMlim (1 / 2) one_half_pos)))).exists
  have h1 := tendsto_measureReal_average_estimate (ι := ι) (κ := κ) hα hn hmn hμx hμw hw hlam0
    (t + 1) hψm hC hψC hψL (e := ε / 3) (by positivity)
  have h2 := tendsto_measureReal_average_estimate (ι := ι) (κ := κ) hα hn hmn hμx hμw hw hlam0
    (t + 1) (φ := fun q => q.1 ^ 2) (by fun_prop) zero_le_one sq_fst_growth.1 sq_fst_growth.2
    (e := 1 / 2) one_half_pos
  have hsum := (ht.add h1).add h2
  rw [add_zero, add_zero] at hsum
  have hsize : ∀ᶠ N in atTop, 0 < Fintype.card (ι N) ∧
      α / 2 ≤ (Fintype.card (κ N) : ℝ) / Fintype.card (ι N) :=
    (hn.eventually_gt_atTop 0).and (hmn.eventually (eventually_ge_nhds (by linarith)))
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hsum
  filter_upwards [hsize] with N hN
  refine (measureReal_mono fun p hp => ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) le_rfl))
  obtain ⟨xhat, hmin, hfar⟩ := hp
  by_contra hbad
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hbad
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hbad
  set x := WithLp.toLp 2 (fun j => softThreshold (lam (t + 1))
    (csAmpObservation 𝐖[N, p] 𝐲[N, p] η η' (t + 1) j)) with hx
  have hxx : WithLp.toLp 2 (csAmp 𝐖[N, p] 𝐲[N, p] η η' (t + 2)).1 = x := by
    rw [hx, csAmpObservation_def]
    exact congrArg _ (csAmp_succ_fst _ _ _ _ _)
  have hb := hb1 xhat hmin
  rw [hxx] at hb
  rw [Real.dist_eq] at htψ htM
  exact hfar.not_gt (abs_average_sub_lt_of_state_evolution hψL xhat x p.1.2 hα
    (integral_nonneg fun _ => sq_nonneg _) hd0.le hd1
    (Nat.cast_pos.2 hN.1) hN.2 hLd hb3 htM hb2 htψ hb.le)

end ProbabilityTheory
