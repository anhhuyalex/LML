/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SmoothedPosPart
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingLipschitz
public import TauCeti.Analysis.SpecialFunctions.SoftThreshold
import LeanMachineLearning.ForMathlib.Probability.Moments.PseudoLipschitzAverage

/-!
# State evolution of the lasso iteration

Approximate message passing with soft thresholding is the iteration used to analyse the lasso.
Soft thresholding is not differentiable at the thresholds; it is a limit of smooth denoisers in the
sense of `IsAmpApproximation`, so state evolution applies to it.

## Main results

* `ProbabilityTheory.isAmpApproximation_softThreshold`
* `ProbabilityTheory.tendsto_measureReal_csAmp_softThreshold`: state evolution.
* `ProbabilityTheory.tendsto_measureReal_csAmp_joint_softThreshold`: state evolution at several
  times.
* `ProbabilityTheory.tendsto_measureReal_csAmp_increment_softThreshold`: the limit of
  `‖x^(s+1) - x^(t+1)‖²`.

## References

* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57 (2011), Theorem 2.
* D. Donoho, A. Maleki and A. Montanari, *Message-passing algorithms for compressed sensing*,
  PNAS 106 (2009).
* S. Mei, *STAT 260: Mean field asymptotics in statistical learning*, Lecture 22.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-- The smoothed positive part. -/
local notation "𝐏[" ε ", " u "]" => (max (u + ε) 0 ^ 2 - max (u - ε) 0 ^ 2) / (4 * ε)

/-- The derivative of the smoothed positive part. -/
local notation "𝐏'[" ε ", " u "]" => (max (u + ε) 0 - max (u - ε) 0) / (2 * ε)

/-- A point of a two-point set `{lam, -lam}` lies between any two points on which `lam < |·|`
differs. -/
private theorem mem_thickening_of_lt_abs_ne {lam r x y : ℝ} (hxy : |x - y| < r)
    (h : ¬ (lam < |x| ↔ lam < |y|)) : y ∈ Metric.thickening r ({lam, -lam} : Set ℝ) := by
  rw [Metric.mem_thickening_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Real.dist_eq, sub_neg_eq_add]
  rw [abs_lt] at hxy
  by_contra hc
  rw [not_or, not_lt, not_lt] at hc
  refine h ?_
  obtain ⟨h1, h2⟩ := hc
  rcases le_abs.1 h1 with h1 | h1 <;> rcases le_abs.1 h2 with h2 | h2 <;>
    simp only [lt_abs] <;> constructor <;> rintro (h3 | h3) <;>
    first | (left; linarith) | (right; linarith)

/-- The derivative of the smoothed soft thresholding is exact away from the thresholds. -/
private theorem deriv_smoothedSoftThreshold_eq {ε lam x : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    (h1 : ε ≤ |x - lam|) (h2 : ε ≤ |x + lam|) :
    𝐏'[ε, x - lam] + 𝐏'[ε, -x - lam] = if lam < |x| then 1 else 0 := by
  have hhi (u : ℝ) (hu : ε ≤ u) : 𝐏'[ε, u] = 1 := by
    rw [max_eq_left (by linarith : 0 ≤ u + ε), max_eq_left (by linarith : 0 ≤ u - ε),
      div_eq_one_iff_eq (by positivity)]
    ring
  have hlo (u : ℝ) (hu : u ≤ -ε) : 𝐏'[ε, u] = 0 := by
    rw [max_eq_right (by linarith : u + ε ≤ 0), max_eq_right (by linarith : u - ε ≤ 0),
      sub_self, zero_div]
  rcases le_abs.1 h1 with h1 | h1 <;> rcases le_abs.1 h2 with h2 | h2
  · rw [hhi _ h1, hlo _ (by linarith), ite_eq_left (lt_abs.2 (Or.inl (by linarith))), add_zero]
  · exact absurd h2 (by linarith)
  · rw [hlo _ (by linarith), hlo _ (by linarith),
      ite_eq_right (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩)), add_zero]
  · rw [hlo _ (by linarith), hhi _ (by linarith),
      ite_eq_left (lt_abs.2 (Or.inr (by linarith))), zero_add]

/-- The derivative of the smoothed soft thresholding. -/
private theorem hasDerivAt_smoothedSoftThreshold {ε : ℝ} (hε : ε ≠ 0) (lam x : ℝ) :
    HasDerivAt (fun x => 𝐏[ε, x - lam] - 𝐏[ε, -x - lam])
      (𝐏'[ε, x - lam] + 𝐏'[ε, -x - lam]) x := by
  have h1 := (Real.hasDerivAt_smoothedPosPart hε (x - lam)).comp_sub_const x lam
  have h2 := (Real.hasDerivAt_smoothedPosPart hε (-x - lam)).comp x
    ((hasDerivAt_neg x).sub_const lam)
  exact (h1.sub h2).congr_deriv (by ring)

/-- The derivative of the smoothed soft thresholding is bounded by `1`. -/
private theorem abs_deriv_smoothedSoftThreshold_le {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    (x : ℝ) : |𝐏'[ε, x - lam] + 𝐏'[ε, -x - lam]| ≤ 1 := by
  rw [abs_of_nonneg (add_nonneg (Real.smoothedPosPartDeriv_nonneg hε _)
    (Real.smoothedPosPartDeriv_nonneg hε _))]
  refine (add_le_add_right (Real.monotone_smoothedPosPartDeriv hε
    (show -x - lam ≤ -(x - lam) by linarith)) _).trans_eq ?_
  exact Real.smoothedPosPartDeriv_add_neg hε _

/-- The smoothed soft thresholding is uniformly close to soft thresholding. -/
private theorem abs_smoothedSoftThreshold_sub_le {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam)
    (x : ℝ) : |𝐏[ε, x - lam] - 𝐏[ε, -x - lam] - TauCeti.softThreshold lam x| ≤ ε := by
  rw [TauCeti.softThreshold_eq_max_sub_max hlam, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (Real.abs_smoothedPosPart_sub_max_le hε _)
    (Real.abs_smoothedPosPart_sub_max_le hε _)).trans ?_)
  linarith

/-- The jumps of the derivative of soft thresholding. -/
private theorem abs_ite_sub_ite_le {lam r : ℝ} (x y : ℝ) :
    |(if lam < |x| then (1 : ℝ) else 0) - if lam < |y| then 1 else 0| ≤
      Set.indicator (Metric.thickening r ({lam, -lam} : Set ℝ)) 1 y +
        Set.indicator {z | r ≤ |x - z|} 1 y := by
  have h0 (s : Set ℝ) (z : ℝ) : (0 : ℝ) ≤ s.indicator 1 z :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  by_cases h : (lam < |x| ↔ lam < |y|)
  · rw [if_congr h rfl rfl, sub_self, abs_zero]
    exact add_nonneg (h0 _ _) (h0 _ _)
  have h1 : |(if lam < |x| then (1 : ℝ) else 0) - if lam < |y| then 1 else 0| ≤ 1 := by
    split_ifs <;> norm_num
  refine h1.trans ?_
  by_cases hxy : |x - y| < r
  · rw [Set.indicator_of_mem (mem_thickening_of_lt_abs_ne hxy h)]
    exact le_add_of_nonneg_right (h0 _ _)
  · rw [Set.indicator_of_mem (s := {z | r ≤ |x - z|}) (not_lt.1 hxy)]
    exact le_add_of_nonneg_left (h0 _ _)

/-- **Soft thresholding is a limit of denoisers with a Lipschitz derivative**, with the derivative
jumping at the two thresholds. -/
theorem isAmpApproximation_softThreshold {lam : ℕ → ℝ} (hlam : ∀ t, 0 ≤ lam t) :
    IsAmpApproximation (fun t => TauCeti.softThreshold (lam t))
      (fun t x => if lam t < |x| then 1 else 0) (fun t => {lam t, -lam t})
      (fun m t x => 𝐏[1 / (m + 1 : ℝ), x - lam t] - 𝐏[1 / (m + 1 : ℝ), -x - lam t])
      (fun m t x => 𝐏'[1 / (m + 1 : ℝ), x - lam t] + 𝐏'[1 / (m + 1 : ℝ), -x - lam t])
      1 1 0 (fun m => (1 / (1 / (m + 1 : ℝ))).toNNReal + (1 / (1 / (m + 1 : ℝ))).toNNReal)
      (fun m => 1 / (m + 1 : ℝ)) (fun m => 1 / (m + 1 : ℝ)) := by
  have hε (m : ℕ) : (0 : ℝ) < 1 / (m + 1 : ℝ) := Nat.one_div_pos_of_nat
  have hlim : Tendsto (fun m : ℕ => 1 / (m + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine
    { isAmpDenoiser := fun m =>
        ⟨fun t x => hasDerivAt_smoothedSoftThreshold (hε m).ne' (lam t) x,
          fun t x => by simpa using abs_deriv_smoothedSoftThreshold_le (hε m) (hlam t) x,
          fun t => ?_⟩
      lipschitzWith := fun t => TauCeti.lipschitzWith_softThreshold (hlam t)
      abs_deriv_le := fun t x => by split <;> simp
      abs_deriv_sub_le_jump := fun r _ t x y => by simpa using abs_ite_sub_ite_le x y
      isClosed_jumps := fun t => (Set.toFinite _).isClosed
      volume_jumps := fun t => (Set.toFinite _).measure_zero _
      tendsto_error := hlim
      error_nonneg := fun m => (hε m).le
      tendsto_radius := hlim
      radius_pos := hε
      abs_sub_le := fun m t x => abs_smoothedSoftThreshold_sub_le (hε m) (hlam t) x
      abs_deriv_sub_le := fun m t x hx => ?_ }
  · exact (((Real.lipschitzWith_smoothedPosPartDeriv (hε m)).comp
      (LipschitzWith.id.sub (LipschitzWith.const (lam t)))).add
      ((Real.lipschitzWith_smoothedPosPartDeriv (hε m)).comp
        ((LipschitzWith.id.neg).sub (LipschitzWith.const (lam t))))).weaken (by simp)
  · simp only [Metric.mem_thickening_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left, Real.dist_eq, sub_neg_eq_add, not_or, not_lt] at hx
    rw [deriv_smoothedSoftThreshold_eq (hε m) (hlam t) hx.1 hx.2, sub_self, abs_zero]
    exact (hε m).le

/-- **State evolution of the lasso iteration** (Bayati and Montanari 2011, Theorem 2; the AMP
iteration with soft thresholding of Donoho, Maleki and Montanari). The effective observation of
approximate message passing with soft thresholding at the levels `lam t` behaves like the signal
plus Gaussian noise whose variance solves the state evolution recursion. -/
theorem tendsto_measureReal_csAmp_softThreshold {μx μw : Measure ℝ} [IsProbabilityMeasure μx]
    [IsProbabilityMeasure μw] {α R : ℝ} (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R)
    {lam : ℕ → ℝ} (hlam : ∀ t, 0 ≤ lam t) (t : ℕ)
    (hv : ∀ s < t, 0 < csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun t => TauCeti.softThreshold (lam t)) s)
    {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + x ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + |x| + |x'|) * |x - x'|)
    {ε : ℝ} (hε : 0 < ε) :
    letI η := fun t => TauCeti.softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    letI τ := √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t)
    letI W := fun (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) =>
      Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ j, ψ (csAmpObservation (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' t j, p.1.2 j) -
        ∫ q, ψ (q.1 + τ * q.2, q.1) ∂μx.prod (gaussianReal 0 1)|}) atTop (𝓝 0) :=
  tendsto_measureReal_csAmp_of_approximation hα hn hmn hμx hμw
    (isAmpApproximation_softThreshold hlam) t hv hψm hC hψC hψL hε

/-- **State evolution of the lasso iteration at several times** (Bayati and Montanari, lasso risk,
Theorem 4.2, which treats two times). -/
theorem tendsto_measureReal_csAmp_joint_softThreshold {μx μw : Measure ℝ}
    [IsProbabilityMeasure μx] [IsProbabilityMeasure μw] {α R : ℝ} (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R)
    {lam : ℕ → ℝ} (hlam : ∀ t, 0 ≤ lam t) {A : Type*} [Fintype A] [DecidableEq A] (k : A → ℕ)
    (hv : ∀ a, ∀ s < k a, 0 < csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun t => TauCeti.softThreshold (lam t)) s)
    {ψ : (A → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖)
    {ε : ℝ} (hε : 0 < ε) :
    letI η := fun t => TauCeti.softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    letI W := fun (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) =>
      Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
    letI Γ := Matrix.of fun a a' =>
      csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η (k a + 1) (k a' + 1)
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ j, ψ (fun a => csAmpObservation (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' (k a) j,
            p.1.2 j) -
        ∫ q, ψ (fun a => q.1 + q.2 a, q.1)
          ∂μx.prod (multivariateGaussian 0 Γ)|}) atTop (𝓝 0) :=
  tendsto_measureReal_csAmp_joint_of_approximation hα hn hmn hμx hμw
    (isAmpApproximation_softThreshold hlam) k hv hψm hC hψC hψL hε

/-- **The increments of the lasso iteration**: `d⁻¹ ‖x^(s+1) - x^(t+1)‖²` converges in probability
to its expectation under the Gaussian pair given by state evolution. -/
theorem tendsto_measureReal_csAmp_increment_softThreshold {μx μw : Measure ℝ}
    [IsProbabilityMeasure μx] [IsProbabilityMeasure μw] {α R : ℝ} (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R)
    {lam : ℕ → ℝ} (hlam : ∀ t, 0 ≤ lam t) (s t : ℕ)
    (hv : ∀ u < max s t, 0 < csStateEvolution μx (∫ x, x ^ 2 ∂μw) α
      (fun t => TauCeti.softThreshold (lam t)) u)
    {ε : ℝ} (hε : 0 < ε) :
    letI η := fun t => TauCeti.softThreshold (lam t)
    letI η' := fun t (x : ℝ) => if lam t < |x| then (1 : ℝ) else 0
    letI W := fun (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) =>
      Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
    letI Γ := Matrix.of fun a a' : Fin 2 =>
      csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η (![s, t] a + 1) (![s, t] a' + 1)
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ j, ((csAmp (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' (s + 1)).1 j -
            (csAmp (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' (t + 1)).1 j) ^ 2 -
        ∫ q, (η s (q.1 + q.2 0) - η t (q.1 + q.2 1)) ^ 2
          ∂μx.prod (multivariateGaussian 0 Γ)|}) atTop (𝓝 0) := by
  have hL (u : ℕ) := TauCeti.lipschitzWith_softThreshold (hlam u)
  obtain ⟨C, hC, K, hg, hl⟩ := exists_pseudoLipschitz_sq_sub_apply (S := ℝ) (hL s) (hL t)
    (0 : Fin 2) 1
  have hm (u : ℕ) := (hL u).continuous.measurable
  have h := tendsto_measureReal_csAmp_joint_softThreshold hα hn hmn hμx hμw hlam ![s, t]
    (fun a u hu => hv u (hu.trans_le (by fin_cases a <;> simp)))
    (ψ := fun q => (TauCeti.softThreshold (lam s) (q.1 0) -
      TauCeti.softThreshold (lam t) (q.1 1)) ^ 2)
    ((((hm s).comp (by fun_prop)).sub ((hm t).comp (by fun_prop))).pow_const 2) hC hg hl hε
  simpa only [csAmp_succ_fst, cons_val_zero, cons_val_one, cons_val_fin_one] using h

end ProbabilityTheory
