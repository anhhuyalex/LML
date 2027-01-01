/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.RidgeRootStatistic
public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.LatentTeacherRidge

/-!
# The learning curve of ridge regression from the first trace of the feature Gram matrix

Samples have latent variables `g ∼ N(0, I)`, features `M g` and labels `g · w`, with
`G = Mᵀ M` random and independent of the samples. If `tr (G (G + t)⁻¹) / dim → h t` in probability
for `t` near `ν`, where `ν (1 - α h ν) = λ`, `α h ν < 1` and `h` is differentiable at `ν`, then the
ridge error averaged over an isotropic `w` tends to `(1 - 2 m + σ) / (1 - α σ)`, with `m = h ν` and
`σ = m + ν h' ν`. The whole curve is determined by the limit of one trace.

## Main results

* `LinearRegression.DoubleDescent.tendsto_lintegral_ridge_latentTeacher_of_trace`

## References

* The formula is that of the effective ridge equivalent, see F. Bach, *High-dimensional analysis
  of double descent for linear regression with random projections*, SIAM Journal on Mathematics of
  Data Science 6 (2024). J. Zavatone-Veth, *Statistical mechanics of Bayesian inference and learning
  in neural networks*, PhD thesis, Harvard University, 2024, Proposition 12.3.1, derives the case
  of deep linear Gaussian features with replicas.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix.Norms.L2Operator Topology ENNReal

namespace LinearRegression.DoubleDescent

set_option quotPrecheck false

local notation "𝐅[" M ", " t "]" => (M * (M + t • 1)⁻¹)

universe u

set_option hygiene false in
local notation "γ[" k "]" => Measure.pi fun _ : ι k => Measure.pi fun _ : e k => gaussianReal 0 1
set_option hygiene false in
local notation "Σ̂[" k ", " x "]" => ((Fintype.card (ι k) : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i))

/-- **Ridge regression with a teacher on the latent variables, from one trace.** Let `G` be random
positive semidefinite matrices with `‖G‖ ≤ s` with probability tending to one,
`dim / samples → α > 0`, and `tr (G (G + t)⁻¹) / dim → h t` in probability for `t` near `ν`, where
`ν (1 - α h ν) = λ`. Then the error `λ² tr (Pᵀ P) / dim`, `P = (G Σ̂ + λ)⁻¹`, tends in probability
to `(1 - 2 h ν + σ) / (1 - α σ)` with `σ = h ν + ν h'`. -/
theorem tendsto_lintegral_ridge_latentTeacher_of_trace {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {e ι : ℕ → Type u} [∀ k, Fintype (e k)] [∀ k, DecidableEq (e k)] [∀ k, Fintype (ι k)]
    [∀ k, Nonempty (e k)] [∀ k, Nonempty (ι k)]
    {G : ∀ k, Ω k → Matrix (e k) (e k) ℝ} {s α lam : ℝ} (hG : ∀ k ω, (G k ω).PosSemidef)
    (hbad : Tendsto (fun k => μ k {ω | ‖G k ω‖ ≤ s}ᶜ) atTop (𝓝 0))
    (hlam : 0 < lam) (hα : 0 < α) (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (e k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    {h : ℝ → ℝ} {h' ν ε : ℝ} (hν : 0 < ν) (hαh : α * h ν < 1) (hνlam : ν * (1 - α * h ν) = lam)
    (hh : HasDerivAt h h' ν)
    (hfirst : ∀ᶠ t in 𝓝 ν, ∀ τ, 0 < τ → Tendsto (fun k => (μ k).real
      {ω | τ ≤ |𝐅[G k ω, t].trace / Fintype.card (e k) - h t|}) atTop (𝓝 0))
    (hslope : α * (h ν + ν * h') ≠ 1) (hε : 0 < ε) :
    Tendsto (fun k => ∫⁻ ω, γ[k] {x | ε ≤
      |lam ^ 2 * ((((G k ω * Σ̂[k, x] + lam • 1)⁻¹)ᵀ * (G k ω * Σ̂[k, x] + lam • 1)⁻¹).trace /
          Fintype.card (e k)) -
        (1 - 2 * h ν + (h ν + ν * h')) / (1 - α * (h ν + ν * h'))|} ∂μ k) atTop (𝓝 0) := by
  have hΨ : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
      (1 - 2 * q.2.2.1 + q.2.2.2) / (1 - q.2.1 * q.2.2.2)) (ν, α, h ν, h ν + ν * h') :=
    ContinuousAt.div (Continuous.continuousAt (by fun_prop))
      (Continuous.continuousAt (by fun_prop)) (sub_ne_zero.2 hslope.symm)
  have hstat := ENNReal.tendsto_ofReal (tendsto_measureReal_ridgeRoot_statistic μ hG
    (N := fun k => (Fintype.card (ι k) : ℝ)) (.of_forall fun _ => Nat.cast_pos.2 Fintype.card_pos)
    hα hratio hlam hν hαh hνlam hh hfirst hΨ (half_pos hε))
  replace hstat := hstat.congr fun _ => ofReal_measureReal
  rw [ENNReal.ofReal_zero] at hstat
  refine tendsto_lintegral_of_root (fun k ω B => prob_le_one)
    (R := fun k ω t => 0 < t ∧ t - lam = t * 𝐅[G k ω, t].trace / Fintype.card (ι k))
    (fun k ω => ((hG k ω).existsUnique_ridge_selfConsistent
      (Nat.cast_pos.2 Fintype.card_pos) hlam).exists)
    (e := fun k ω t => (1 - 2 * (𝐅[G k ω, t].trace / Fintype.card (e k)) +
        (𝐅[G k ω, t] ^ 2).trace / Fintype.card (e k)) /
      (1 - (𝐅[G k ω, t] ^ 2).trace / Fintype.card (ι k)))
    (tendsto_lintegral_ridge_latentTeacher (μ := μ) (G := G) (ι := ι) hG hbad hlam hα hn hratio
      (half_pos hε)) ?_
  have hid (k : ℕ) (y : ℝ) : (Fintype.card (e k) : ℝ) / Fintype.card (ι k) *
      (y / Fintype.card (e k)) = y / Fintype.card (ι k) := by
    have : (Fintype.card (e k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    field_simp
  simpa only [and_assoc, hid] using hstat

end LinearRegression.DoubleDescent
