/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.IBPLinear
public import Mathlib.Analysis.Calculus.Deriv.Prod
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

/-!
# The derivative of an interpolating Gibbs average (the abstract form of Talagrand's (1.376))

Consider a Gibbs measure on an arbitrary base space with energy
`∑ₖ sₖ(t) Zₖ Xₖ + ∑ⱼ cⱼ(t) X'ⱼ`, where `Z` is a centered jointly Gaussian vector (singular
covariance allowed), `sₖ`, `cⱼ` are differentiable scalar functions and the features are bounded.
Then `d/dt 𝔼 ⟨f⟩_t` is the sum over `k, l` of `sₖ'(t) sₗ(t) 𝔼[ZₖZₗ]` times the expectation of the
Gibbs covariance derivative `⟨Yₖ Xₗ⟩ - ⟨Yₖ⟩⟨Xₗ⟩`, where `⟨Yₖ⟩ = ⟨f Xₖ⟩ - ⟨f⟩⟨Xₖ⟩`, plus the
deterministic part `∑ⱼ cⱼ'(t) 𝔼[⟨f X'ⱼ⟩ - ⟨f⟩⟨X'ⱼ⟩]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open scoped BigOperators

namespace MeasureTheory

variable {α K Ks : Type*} [MeasurableSpace α] [Fintype K] [Fintype Ks]
  {μ : Measure α} [IsFiniteMeasure μ] [NeZero μ]

/-- Path derivative along the Gaussian interpolation `Sum.elim (s · Z) c`. -/
theorem hasDerivAt_cavity_path {K Ks : Type*}
    {s s' : K → ℝ → ℝ} {c c' : Ks → ℝ → ℝ} {t δ : ℝ}
    (hs : ∀ k, ∀ r ∈ Metric.ball t δ, HasDerivAt (s k) (s' k r) r)
    (hc : ∀ j, ∀ r ∈ Metric.ball t δ, HasDerivAt (c j) (c' j r) r)
    (Z : K → ℝ) {r : ℝ} (hr : r ∈ Metric.ball t δ) :
    HasDerivAt (fun r' => Sum.elim (fun k => s k r' * Z k) (fun j => c j r'))
      (Sum.elim (fun k => s' k r * Z k) (fun j => c' j r)) r := by
  rw [hasDerivAt_pi]
  intro l
  rcases l with k | j
  · simpa using (hs k r hr).mul_const (Z k)
  · simpa using hc j r hr

/-- The interpolation path `ω ↦ (aₖ Zₖ(ω))ₖ ⊕ (bⱼ)ⱼ` is a.e.-measurable as soon as the vector
`Z` is (for instance when `Z` has a Gaussian law). -/
theorem aemeasurable_cavity_path {Ω K Ks : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : K → Ω → ℝ} (hZ : AEMeasurable (fun ω k => Z k ω) P) (a : K → ℝ) (b : Ks → ℝ) :
    AEMeasurable (fun ω => Sum.elim (fun k => a k * Z k ω) (fun j => b j)) P := by
  have hm : Measurable fun z : K → ℝ => Sum.elim (fun k => a k * z k) (fun j => b j) := by
    refine measurable_pi_iff.2 fun l => ?_
    rcases l with k | j
    · simpa using (measurable_pi_apply k : Measurable fun z : K → ℝ => z k).const_mul (a k)
    · simp
  exact hm.comp_aemeasurable hZ

/-- Integrable bound for the velocity of the interpolation path: `C (1 + ∑ |Z_k|)` is integrable
under a finite measure as soon as every `Z_k` is (for instance when `Z` is Gaussian). -/
theorem integrable_cavity_path_bound {Ω K : Type*} [Fintype K] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : K → Ω → ℝ} (hZ : ∀ k, Integrable (Z k) P) (C : ℝ) :
    Integrable (fun ω => C * (1 + ∑ k, |Z k ω|)) P :=
  ((integrable_const 1).add (integrable_finsetSum _ fun k _ => (hZ k).abs)).const_mul C

/-- Uniform bound on the velocity of the interpolation path by `C (1 + ∑ |Z_k|)`. -/
theorem abs_cavity_path_deriv_le {K Ks : Type*} [Fintype K]
    {s' : K → ℝ → ℝ} {c' : Ks → ℝ → ℝ} {t δ C : ℝ}
    (hsC : ∀ k, ∀ r ∈ Metric.ball t δ, |s' k r| ≤ C)
    (hcC : ∀ j, ∀ r ∈ Metric.ball t δ, |c' j r| ≤ C)
    {r : ℝ} (hr : r ∈ Metric.ball t δ) (Z : K → ℝ) (l : K ⊕ Ks) :
    |Sum.elim (fun k => s' k r * Z k) (fun j => c' j r) l| ≤ C * (1 + ∑ k, |Z k|) := by
  rcases l with k | j
  · simp only [Sum.elim_inl, abs_mul]
    calc |s' k r| * |Z k| ≤ C * |Z k| :=
          mul_le_mul_of_nonneg_right (hsC k r hr) (abs_nonneg _)
      _ ≤ C * (1 + ∑ k, |Z k|) := by
          have hC0 : 0 ≤ C := (abs_nonneg _).trans (hsC k r hr)
          refine mul_le_mul_of_nonneg_left ?_ hC0
          have := Finset.single_le_sum (f := fun k => |Z k|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ k)
          linarith
  · simp only [Sum.elim_inr]
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hcC j r hr)
    calc |c' j r| ≤ C := hcC j r hr
      _ ≤ C * (1 + ∑ k, |Z k|) := by
          have : 0 ≤ ∑ k, |Z k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith

/-- **Splitting the cavity-path derivative,** for observables valued in a real normed space.
For bounded a.e.-strongly measurable observables `g l` and integrable `Z k`, the integral of
`∑ₗ ż ₗ(ω) • g ₗ(ω)`, where `ż = (aₖ Zₖ)ₖ ⊕ (bⱼ)ⱼ`, splits into the `K` part (carrying the
Gaussian `Zₖ`) and the `Ks` part (deterministic coefficients). -/
theorem integral_sum_elim_smul_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Z : K → Ω → ℝ} (hint : ∀ k, Integrable (Z k) P) (a : K → ℝ) (b : Ks → ℝ)
    {g : K ⊕ Ks → Ω → V} (hgm : ∀ l, AEStronglyMeasurable (g l) P) {G : ℝ}
    (hgb : ∀ l ω, ‖g l ω‖ ≤ G) :
    ∫ ω, ∑ l : K ⊕ Ks, Sum.elim (fun k => a k * Z k ω) (fun j => b j) l • g l ω ∂P =
      ∑ k, ∫ ω, (a k * Z k ω) • g (Sum.inl k) ω ∂P + ∑ j, ∫ ω, b j • g (Sum.inr j) ω ∂P := by
  have hintk : ∀ k, Integrable (fun ω => (a k * Z k ω) • g (Sum.inl k) ω) P := by
    intro k
    refine ((hint k).norm.const_mul (|a k| * G)).mono'
      (((hint k).aestronglyMeasurable.const_mul (a k)).smul (hgm _)) (ae_of_all _ fun ω => ?_)
    rw [norm_smul, norm_mul, Real.norm_eq_abs (a k)]
    calc |a k| * ‖Z k ω‖ * ‖g (Sum.inl k) ω‖ ≤ |a k| * ‖Z k ω‖ * G :=
          mul_le_mul_of_nonneg_left (hgb _ _) (by positivity)
      _ = |a k| * G * ‖Z k ω‖ := by ring
  have hintj : ∀ j, Integrable (fun ω => b j • g (Sum.inr j) ω) P := by
    intro j
    refine (integrable_const (|b j| * G)).mono' ((hgm _).const_smul (b j))
      (ae_of_all _ fun ω => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hgb _ _) (abs_nonneg _)
  have hsplit : ∀ ω, ∑ l : K ⊕ Ks, Sum.elim (fun k => a k * Z k ω) (fun j => b j) l • g l ω =
      ∑ k, (a k * Z k ω) • g (Sum.inl k) ω + ∑ j, b j • g (Sum.inr j) ω := by
    intro ω
    rw [Fintype.sum_sum_type]
    rfl
  rw [integral_congr_ae (ae_of_all _ hsplit),
    integral_add (integrable_finsetSum _ fun k _ => hintk k)
      (integrable_finsetSum _ fun j _ => hintj j),
    integral_finsetSum _ fun k _ => hintk k, integral_finsetSum _ fun j _ => hintj j]

/-- **Splitting the cavity-path derivative** for real observables: the case `V = ℝ` of
`integral_sum_elim_smul_eq`, written with products. -/
theorem integral_sum_elim_mul_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z : K → Ω → ℝ} (hint : ∀ k, Integrable (Z k) P) (a : K → ℝ)
    (b : Ks → ℝ) {g : K ⊕ Ks → Ω → ℝ} (hgm : ∀ l, AEStronglyMeasurable (g l) P) {G : ℝ}
    (hgb : ∀ l ω, |g l ω| ≤ G) :
    ∫ ω, ∑ l : K ⊕ Ks, Sum.elim (fun k => a k * Z k ω) (fun j => b j) l * g l ω ∂P =
      ∑ k, ∫ ω, a k * Z k ω * g (Sum.inl k) ω ∂P + ∑ j, ∫ ω, b j * g (Sum.inr j) ω ∂P := by
  simpa only [smul_eq_mul] using integral_sum_elim_smul_eq hint a b hgm (G := G) hgb

variable {D : α → ℝ} {X : K → α → ℝ} {Xs : Ks → α → ℝ} {Eb B : ℝ}

/-- The Gibbs law with energy `D + ∑ₗ zₗ X̃ₗ`, where `X̃ = X ⊕ Xs` collects the features. -/
local notation "ν[" z "]" =>
  μ.tilted fun a => D a + Finset.sum Finset.univ fun l => z l * Sum.elim X Xs l a

/-- Gaussian integration by parts for a cavity path observable at frozen parameters `s`, `c`. No
condition on the coefficients is needed: the scalings `sₗ` are absorbed into the features `sₗ Xₗ`,
so the identity holds even when `sₖ = 0`. -/
theorem integral_mul_cavity_path_ibp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : α → ℝ} {M : ℝ}
    (hD : Measurable D) (hX : ∀ k, Measurable (X k)) (hXs : ∀ j, Measurable (Xs j))
    (hY : Measurable Y)
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (hXsb : ∀ j a, |Xs j a| ≤ B)
    (hYb : ∀ a, |Y a| ≤ M)
    {Z : K → Ω → ℝ} (hZ : HasGaussianLaw (fun ω k => Z k ω) P)
    (hmean : ∀ k, ∫ ω, Z k ω ∂P = 0) (s : K → ℝ) (c : Ks → ℝ) (k : K) :
    ∫ ω, Z k ω * ∫ a, Y a ∂ν[Sum.elim (fun k => s k * Z k ω) c] ∂P =
      ∑ l, s l * (∫ ω, Z k ω * Z l ω ∂P) *
        ∫ ω, (∫ a, Y a * X l a ∂ν[Sum.elim (fun k => s k * Z k ω) c] -
          (∫ a, Y a ∂ν[Sum.elim (fun k => s k * Z k ω) c]) *
            ∫ a, X l a ∂ν[Sum.elim (fun k => s k * Z k ω) c]) ∂P := by
  -- absorb the deterministic part into the external energy and the scalings into the features
  have hE (ω : Ω) (a : α) :
      D a + ∑ l, Sum.elim (fun k => s k * Z k ω) c l * Sum.elim X Xs l a =
        D a + ∑ j, c j * Xs j a + ∑ l, Z l ω * (s l * X l a) := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [add_assoc, add_comm (∑ j, c j * Xs j a)]
    simp only [mul_left_comm, mul_assoc]
  have hXb' (l : K) (a : α) : |s l * X l a| ≤ (∑ l, |s l|) * B :=
    abs_mul_le_mul_of_abs_le (Finset.single_le_sum (f := fun l => |s l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l)) (hXb l a)
  simp only [hE]
  rw [integral_mul_integral_tilted_linear_eq_sum (μ := μ) (D := fun a => D a + ∑ j, c j * Xs j a)
    (X := fun l a => s l * X l a) hZ hmean k
    (hD.add (Finset.measurable_sum _ fun j _ => (hXs j).const_mul (c j)))
    (fun l => (hX l).const_mul (s l)) hY
    (fun a => abs_add_sum_mul_le _ c _ (hDb a) fun j => hXsb j a) hXb' hYb]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [mul_left_comm _ (s l), integral_const_mul, ← mul_sub]
  ring

/-- **The abstract cavity derivative** (the shape of Proposition 1.12.4 before the replica
bookkeeping). The path of parameters is `(sₖ(r) Zₖ)ₖ ⊕ (cⱼ(r))ⱼ`, and `Yₖ` is any bounded observable
whose Gibbs average is the covariance of `f` and `Xₖ`. -/
theorem hasDerivAt_integral_gibbs_cavity_path {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : α → ℝ} {Y : K → α → ℝ} {M M' : ℝ}
    (hD : Measurable D) (hX : ∀ k, Measurable (X k)) (hXs : ∀ j, Measurable (Xs j))
    (hf : Measurable f) (hY : ∀ k, Measurable (Y k))
    (hDb : ∀ a, |D a| ≤ Eb) (hXb : ∀ k a, |X k a| ≤ B) (hXsb : ∀ j a, |Xs j a| ≤ B)
    (hfb : ∀ a, |f a| ≤ M) (hYb : ∀ k a, |Y k a| ≤ M')
    (hYk : ∀ k (z : K ⊕ Ks → ℝ), ∫ a, Y k a ∂ν[z] =
      ∫ a, f a * X k a ∂ν[z] - (∫ a, f a ∂ν[z]) * ∫ a, X k a ∂ν[z])
    {Z : K → Ω → ℝ} (hZ : HasGaussianLaw (fun ω k => Z k ω) P)
    (hmean : ∀ k, ∫ ω, Z k ω ∂P = 0)
    {s s' : K → ℝ → ℝ} {c c' : Ks → ℝ → ℝ} {t δ C : ℝ} (hδ : 0 < δ)
    (hs : ∀ k, ∀ r ∈ Metric.ball t δ, HasDerivAt (s k) (s' k r) r)
    (hc : ∀ j, ∀ r ∈ Metric.ball t δ, HasDerivAt (c j) (c' j r) r)
    (hsC : ∀ k, ∀ r ∈ Metric.ball t δ, |s' k r| ≤ C)
    (hcC : ∀ j, ∀ r ∈ Metric.ball t δ, |c' j r| ≤ C) :
    HasDerivAt (fun r => ∫ ω, ∫ a, f a ∂ν[Sum.elim (fun k => s k r * Z k ω) fun j => c j r] ∂P)
      (∑ k, ∑ l, s' k t * s l t * (∫ ω, Z k ω * Z l ω ∂P) *
          ∫ ω, (∫ a, Y k a * X l a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t] -
            (∫ a, Y k a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t]) *
              ∫ a, X l a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t]) ∂P +
        ∑ j, c' j t * ∫ ω,
          (∫ a, f a * Xs j a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t] -
            (∫ a, f a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t]) *
              ∫ a, Xs j a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t]) ∂P) t := by
  have := hZ.isProbabilityMeasure
  obtain ⟨a₀⟩ := Measure.nonempty_of_neZero μ
  have hXm : ∀ l, Measurable (Sum.elim X Xs l) := Sum.forall.2 ⟨hX, hXs⟩
  have hXb' : ∀ l a, |Sum.elim X Xs l a| ≤ B := Sum.forall.2 ⟨hXb, hXsb⟩
  have hzm (r : ℝ) := aemeasurable_cavity_path hZ.aemeasurable (fun k => s k r) fun j => c j r
  have hm {Y' : α → ℝ} {M' : ℝ} (hY' : Measurable Y') (hb : ∀ a, |Y' a| ≤ M') :
      AEStronglyMeasurable
        (fun ω => ∫ a, Y' a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t]) P :=
    ((continuous_integral_tilted_linear (μ := μ) hD hXm hY' hDb hXb'
      hb).measurable.comp_aemeasurable (hzm t)).aestronglyMeasurable
  refine (hasDerivAt_integral_integral_tilted_linear_path (μ := μ) hD hXm hf hDb hXb' hfb hδ
    (fun ω r hr => hasDerivAt_cavity_path hs hc (fun k => Z k ω) hr) hzm
    (integrable_cavity_path_bound (fun k => (hZ.eval k).integrable) C)
    (fun ω r hr => abs_cavity_path_deriv_le hsC hcC hr fun k => Z k ω)).congr_deriv ?_
  refine (integral_sum_elim_mul_eq (fun k => (hZ.eval k).integrable) (fun k => s' k t)
    (fun j => c' j t)
    (g := fun l ω =>
      ∫ a, f a * Sum.elim X Xs l a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t] -
        (∫ a, f a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t]) *
          ∫ a, Sum.elim X Xs l a ∂ν[Sum.elim (fun k => s k t * Z k ω) fun j => c j t])
    (fun l => (hm (hf.mul (hXm l)) fun a => abs_mul_le_mul_of_abs_le (hfb a) (hXb' l a)).sub
      ((hm hf hfb).mul (hm (hXm l) (hXb' l))))
    fun l ω => abs_integral_mul_sub_integral_mul_le_of_abs_le ((abs_nonneg _).trans (hfb a₀))
      ((abs_nonneg _).trans (hXb' l a₀)) hfb (hXb' l)).trans ?_
  simp only [Sum.elim_inl, Sum.elim_inr, ← hYk, mul_assoc, integral_const_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_cavity_path_ibp hD hX hXs (hY k) hDb hXb hXsb (hYb k) hZ hmean,
    Finset.mul_sum]
  simp only [mul_assoc]

end MeasureTheory
