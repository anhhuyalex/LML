/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPLipschitzStability
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPTruncation
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import LeanMachineLearning.ForMathlib.Probability.Moments.PseudoLipschitzAverage

/-!
# Approximate message passing with self-tuned parameters

Message passing algorithms choose the parameters of their denoisers from the run itself: the
denoiser at time `k` is `f k (θ̂ k)`, where `θ̂ k` is an empirical average over the coordinates of a
function of the first `k` iterates, of the side information and of the earlier parameters. This is
the case of the covariances `V_t` and `A_t` of generalised approximate message passing.

The parameters converge in probability to the values predicted by state evolution, and the
iteration satisfies the state evolution of the denoisers with the limiting parameters. The proof is
an induction on `k`: the parameters before `k` converge, so the iterates up to time `k` satisfy the
limiting state evolution, and hence the parameter at time `k` converges.

## Main results

* `ProbabilityTheory.tendstoInProbability_ampAdaptiveParameter`: the parameters converge.
* `ProbabilityTheory.tendsto_measureReal_ampMemField_goeAction_of_adaptive`: state evolution for the
  self-tuned iteration.

## References

* A. Javanmard and A. Montanari, *State evolution for general approximate message passing
  algorithms, with applications to spatial coupling*, Information and Inference 2 (2013).
* B. Loureiro, habilitation thesis, equations (4.4)-(4.7).

The induction on the parameters is carried out here from the stability of the iteration in random
denoisers.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace NNReal Matrix

namespace ProbabilityTheory

/-- On probability spaces, the real valued probabilities of the deviations give convergence in
probability. -/
private theorem tendstoInProbability_of_measureReal {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsFiniteMeasure (μ n)] {X : ∀ n, Ω n → ℝ} {c : ℝ}
    (h : ∀ ε, 0 < ε → Tendsto (fun n => (μ n).real {p | ε ≤ |X n p - c|}) atTop (𝓝 0)) :
    TauCeti.TendstoInProbability μ X atTop c :=
  TauCeti.tendstoInProbability_iff_dist.2 fun ε hε =>
    (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).1 (h ε hε)

section Evolution

variable {J S : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [MeasurableSpace S]
  {κ : ℕ → Type*} [∀ k, Fintype (κ k)]
  {ν : J → Measure S} [∀ j, IsProbabilityMeasure (ν j)] {σ : S → ℝ} {R : ℝ}
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {b : ∀ n, ι n → J} {c : J → ℝ≥0}
  {lam : ℝ} {lamSeq : ℕ → ℝ} {f : ∀ k, (κ k → ℝ) → S → (Fin k → ℝ) → ℝ}
  {f' : ∀ k, (κ k → ℝ) → S → (Fin k → ℝ) → Fin k → ℝ} {C L M Λ : ℕ → ℝ≥0} {θs : ∀ k, κ k → ℝ}

/-- The law of the side information and the noise at size `n`. -/
local notation "μ[" n "]" => Measure.prod (Measure.pi fun i => ν (b n i))
  (stdGaussian (EuclideanSpace ℝ (ι n × ι n)))

/-- `ampAdaptiveHist lam f f' σ p θ k i` is the list of the first `k` iterates of the coordinate
`i` for the parameters `θ`, the side information and the noise `p`. -/
local macro "ampAdaptiveHist " lam:term:max ppSpace f:term:max ppSpace f':term:max ppSpace
    σ:term:max ppSpace p:term:max ppSpace θ:term:max ppSpace k:term:max ppSpace i:term:max : term =>
  `(fun a : Fin $k => ampMemField $lam (fun j i => $f j ($θ j) (Prod.fst $p i))
    (fun j i => $f' j ($θ j) (Prod.fst $p i)) (goeAction (Prod.snd $p))
    (WithLp.toLp 2 fun i => $σ (Prod.fst $p i)) (Fin.val a + 1) $i)

/-- The expectation under state evolution with the limiting parameters. -/
local notation "𝔼[" k ", " ψ "]" =>
  ∫ q, ψ (fun a : Fin k => ampMemMean (∑ j, c j • ν j) σ lam (fun j => f j (θs j)) a *
      σ (Prod.fst q) + (Prod.snd q) a, Prod.fst q)
    ∂Measure.prod (∑ j, c j • ν j) (multivariateGaussian 0 (Matrix.of fun a a' : Fin k =>
      ampMemCov (∑ j, c j • ν j) σ lam (fun j => f j (θs j)) a a'))

/-- If the parameters before `k` converge, then empirical averages over the first `k` iterates of
the self-tuned iteration converge as for the limiting parameters, when its parameters are replaced
by the limiting ones from time `k` on. -/
private theorem tendstoInProbability_average_truncated (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hlam : Tendsto lamSeq atTop (𝓝 lam))
    (hf : ∀ θ : ∀ k, κ k → ℝ, IsAmpLipschitzDenoisers (fun k => f k (θ k))
      (fun k => f' k (θ k)) C L M)
    (hfθ : ∀ k θ s x, |f k θ s x - f k (θs k) s x| ≤ Λ k * ‖θ - θs k‖ * (1 + ‖x‖))
    (hfθ' : ∀ k θ s x a, |f' k θ s x a - f' k (θs k) s x a| ≤ Λ k * ‖θ - θs k‖)
    {θh : ∀ n, (ι n → S) × EuclideanSpace ℝ (ι n × ι n) → ∀ j, κ j → ℝ} {k : ℕ}
    (hθ : ∀ j < k, TauCeti.TendstoInProbability (fun n => μ[n]) (fun n p => θh n p j) atTop
      (θs j))
    {ψ : (Fin k → ℝ) × S → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) :
    TauCeti.TendstoInProbability (fun n => μ[n])
      (fun n p => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (ampAdaptiveHist (lamSeq n) f f' σ p
        (θh n p) k i, p.1 i)) atTop
      (𝔼[k, ψ]) := by
  let θT := fun n p j => if j < k then θh n p j else θs j
  have hE (j : ℕ) : TauCeti.TendstoInProbability (fun n => μ[n])
      (fun n p => (Λ j : ℝ) * ‖θT n p j - θs j‖) atTop 0 := by
    by_cases hj : j < k
    · have := (hθ j hj).continuousAt_comp (g := fun v => (Λ j : ℝ) * ‖v - θs j‖)
        (by fun_prop)
      simpa only [θT, ite_eq_left hj, sub_self, norm_zero, mul_zero] using this
    · refine TauCeti.tendstoInProbability_iff_dist.2 fun ε hε => ?_
      simp only [θT, ite_eq_right hj, sub_self, norm_zero, mul_zero, dist_self, not_le.2 hε,
        Set.ofPred_false, measure_empty, tendsto_const_nhds]
  have h : TauCeti.TendstoInProbability (fun n => μ[n])
      (fun n p => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, ψ (ampAdaptiveHist (lamSeq n) f f' σ p
        (θT n p) k i, p.1 i)) atTop
      (𝔼[k, ψ]) :=
    tendstoInProbability_of_measureReal fun ε hε =>
      tendsto_measureReal_ampMemField_goeAction_of_tendsto_random_lipschitz (ν := ν) (b := b)
        (c := c) hσ hR hcard hc (hf θs) hlam (g := fun n p j => f j (θT n p j))
        (g' := fun n p j => f' j (θT n p j)) (fun n p => hf (θT n p))
        (E := fun n p j => (Λ j : ℝ) * ‖θT n p j - θs j‖) hE (fun n p j => hfθ j _)
        (fun n p j => hfθ' j _) hψm hC hψC hψL hε
  have heq (n : ℕ) (p : (ι n → S) × EuclideanSpace ℝ (ι n × ι n)) (i : ι n) :
      ampAdaptiveHist (lamSeq n) f f' σ p (θT n p) k i = ampAdaptiveHist (lamSeq n) f f' σ p
        (θh n p) k i := by
    funext a
    have hT (j : ℕ) (hj : j < k) : θT n p j = θh n p j := ite_eq_left hj
    rw [ampMemField_congr_denoiser (g := fun j i => f j (θh n p j) (p.1 i))
      (g' := fun j i => f' j (θh n p j) (p.1 i)) (n := k) (fun j hj => by simp only [hT j hj])
      (fun j hj => by simp only [hT j hj]) _ a.isLt]
  simpa only [heq] using h

/-- **The self-tuned parameters converge** in probability to the values given by state evolution.
The parameter `θh n p k` is the empirical average over the coordinates of `φ k`, a function of the
first `k` iterates and of the side information which depends continuously on the earlier
parameters, and `θs` solves the corresponding equations of state evolution. -/
theorem tendstoInProbability_ampAdaptiveParameter (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hlam : Tendsto lamSeq atTop (𝓝 lam))
    (hf : ∀ θ : ∀ k, κ k → ℝ, IsAmpLipschitzDenoisers (fun k => f k (θ k))
      (fun k => f' k (θ k)) C L M)
    (hfθ : ∀ k θ s x, |f k θ s x - f k (θs k) s x| ≤ Λ k * ‖θ - θs k‖ * (1 + ‖x‖))
    (hfθ' : ∀ k θ s x a, |f' k θ s x a - f' k (θs k) s x a| ≤ Λ k * ‖θ - θs k‖)
    {φ : ∀ k, κ k → (∀ j, κ j → ℝ) → (Fin k → ℝ) × S → ℝ}
    (hφm : ∀ k r, Measurable (φ k r θs)) {Cφ Lφ : ℕ → ℝ≥0}
    (hφC : ∀ k r x v, |φ k r θs (x, v)| ≤ Cφ k * (1 + ∑ a, x a ^ 2))
    (hφL : ∀ k r x x' v, |φ k r θs (x, v) - φ k r θs (x', v)| ≤
      Lφ k * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖)
    (hφθ : ∀ k r θ q, |φ k r θ q - φ k r θs q| ≤
      Λ k * (∑ j : Fin k, ‖θ j - θs j‖) * (∑ a, q.1 a ^ 2 + 1))
    {θh : ∀ n, (ι n → S) × EuclideanSpace ℝ (ι n × ι n) → ∀ j, κ j → ℝ}
    (hθh : ∀ n p k r, θh n p k r =
      (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, φ k r (θh n p) (ampAdaptiveHist (lamSeq n) f f' σ p
        (θh n p) k i, p.1 i))
    (hθs : ∀ k r, θs k r = 𝔼[k, φ k r θs]) (k : ℕ) :
    TauCeti.TendstoInProbability (fun n => μ[n]) (fun n p => θh n p k) atTop (θs k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    refine TauCeti.tendstoInProbability_pi_iff.2 fun r => ?_
    have htr := fun (ψ : (Fin k → ℝ) × S → ℝ) hψm (Cψ : ℝ) hC hψC (Lψ : ℝ≥0) hψL =>
      tendstoInProbability_average_truncated (ν := ν) (b := b) (c := c) (ψ := ψ) (Cψ := Cψ)
        (Lψ := Lψ) hσ hR hcard hc hlam hf hfθ hfθ' (θh := θh) ih hψm hC hψC hψL
    have hX := htr (φ k r θs) (hφm k r) (Cφ k) (Cφ k).coe_nonneg (hφC k r) (Lφ k) (hφL k r)
    rw [← hθs k r] at hX
    have hY := htr (fun q => ∑ a, q.1 a ^ 2 + 1) (by fun_prop) 2 zero_le_two
      (fun x _ => (abs_sum_sq_add_le (x := x) (u := 1) (C := 1)
        (by rw [abs_one, one_mul]
            exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))).trans_eq
        (by norm_num))
      (Fintype.card (Fin k) + 0 : ℝ≥0)
      (fun x x' _ => abs_sum_sq_add_sub_le (L := 0) (by simp))
    have hδ := (TauCeti.tendstoInProbability_pi_iff (c := fun j : Fin k => θs j).2 fun j =>
      ih j j.isLt).continuousAt_comp
        (g := fun v : ∀ j : Fin k, κ j → ℝ => ∑ j : Fin k, ‖v j - θs j‖)
      (by exact (continuous_finsetSum _ fun j _ => by fun_prop).continuousAt)
    simp only [sub_self, norm_zero, sum_const_zero] at hδ
    have hW := (hδ.prodMk (hY.prodMk hX)).continuousAt_comp
      (g := fun v => (Λ k : ℝ) * v.1 * v.2.1 + |v.2.2 - θs k r|) (by fun_prop)
    simp only [mul_zero, zero_mul, sub_self, abs_zero, add_zero] at hW
    refine TauCeti.tendstoInProbability_iff_dist.2 fun ε hε =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (TauCeti.tendstoInProbability_iff_dist.1 hW ε hε) (fun _ => bot_le)
      fun n => measure_mono fun p (hp : ε ≤ _) => show ε ≤ dist _ _ from hp.trans ?_
    rw [Real.dist_eq, Real.dist_0_eq_abs, hθh n p k r]
    refine le_trans ?_ (le_abs_self _)
    refine (abs_sub_le _ ((Fintype.card (ι n) : ℝ)⁻¹ * ∑ i,
      φ k r θs (ampAdaptiveHist (lamSeq n) f f' σ p (θh n p) k i, p.1 i)) _).trans
        (add_le_add ?_ le_rfl)
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity),
      mul_left_comm ((Λ k : ℝ) * _)]
    exact mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum fun i _ => hφθ k r _ _).trans_eq (mul_sum _ _ _).symm)) (by positivity)

/-- **State evolution for approximate message passing with self-tuned parameters**: the iteration
satisfies the state evolution of the denoisers with the limiting parameters. -/
theorem tendsto_measureReal_ampMemField_goeAction_of_adaptive (hσ : Measurable σ)
    (hR : ∀ j, ∀ᵐ s ∂ν j, |σ s| ≤ R)
    (hcard : ∀ j, Tendsto (fun n => Fintype.card {i // b n i = j}) atTop atTop)
    (hc : ∀ j, Tendsto (fun n => (Fintype.card {i // b n i = j} : ℝ) / Fintype.card (ι n))
      atTop (𝓝 (c j)))
    (hlam : Tendsto lamSeq atTop (𝓝 lam))
    (hf : ∀ θ : ∀ k, κ k → ℝ, IsAmpLipschitzDenoisers (fun k => f k (θ k))
      (fun k => f' k (θ k)) C L M)
    (hfθ : ∀ k θ s x, |f k θ s x - f k (θs k) s x| ≤ Λ k * ‖θ - θs k‖ * (1 + ‖x‖))
    (hfθ' : ∀ k θ s x a, |f' k θ s x a - f' k (θs k) s x a| ≤ Λ k * ‖θ - θs k‖)
    {θh : ∀ n, (ι n → S) × EuclideanSpace ℝ (ι n × ι n) → ∀ j, κ j → ℝ}
    (hθ : ∀ k, TauCeti.TendstoInProbability (fun n => μ[n]) (fun n p => θh n p k) atTop (θs k))
    {K : ℕ} {ψ : (Fin K → ℝ) × S → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n => μ[n].real {p | ε ≤ |(Fintype.card (ι n) : ℝ)⁻¹ * ∑ i,
      ψ (ampAdaptiveHist (lamSeq n) f f' σ p (θh n p) K i, p.1 i) - 𝔼[K, ψ]|}) atTop (𝓝 0) := by
  refine tendsto_measureReal_ampMemField_goeAction_of_tendsto_random_lipschitz (ν := ν) (b := b)
    (c := c) hσ hR hcard hc (hf θs) hlam (g := fun n p j => f j (θh n p j))
    (g' := fun n p j => f' j (θh n p j)) (fun n p => hf (θh n p))
    (E := fun n p j => (Λ j : ℝ) * ‖θh n p j - θs j‖) (fun j => ?_) (fun n p j => hfθ j _)
    (fun n p j => hfθ' j _) hψm hC hψC hψL hε
  have := (hθ j).continuousAt_comp (g := fun v => (Λ j : ℝ) * ‖v - θs j‖) (by fun_prop)
  simpa only [sub_self, norm_zero, mul_zero] using this

end Evolution

end ProbabilityTheory
