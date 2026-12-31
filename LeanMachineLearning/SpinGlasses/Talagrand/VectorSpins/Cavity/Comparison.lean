/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.GronwallBackward
import LeanMachineLearning.ForMathlib.Probability.Gibbs.GaussianFieldDecoupling
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.FixedPoint.Bounds
public import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Cavity.Derivative
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaCavity
import LeanMachineLearning.SpinGlasses.Talagrand.VectorSpins.Cavity.Bounds
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# Comparison along the cavity path (Talagrand, proof of Theorem 1.12.1)

Along the interpolation `t ∈ [0, 1]` the expectation `ν_t(f)` is continuous (also at the
endpoints, where `√t` and `√(1-t)` are not differentiable), differentiable on `(0, 1)` by
Proposition 1.12.4, and by Eq. (1.379) its derivative is controlled by `ν_t(f)` itself when
`f ≥ 0`.  This gives the comparison `ν_t(f) ≤ e^{c(1-t)} ν_1(f)` and the mean-value form
`ν_1(f) ≤ ν_0(f) + |ν_ξ'(f)|`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators
namespace SpinGlasses

variable {α : Type*} [MeasurableSpace α]

/-- **Continuity of `ν_t(f)` on the whole line** (in particular at the endpoints `t = 0, 1`). -/
theorem continuous_skVectorCavityAverage {d N : ℕ} {Ω R : Type*} [MeasurableSpace Ω] [Fintype R]
    (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → Fin d → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ)
    (ρ q : Fin d → Fin d → ℝ) (F : (R → Fin (N + 1) → α) → ℝ) (hF : Measurable F) {M : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M) {P : Measure Ω}
    {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : Fin d → Ω → ℝ}
    (hn : SKVectorCavityGaussianData P N β q g g' Y) :
    Continuous (fun s => ∫ ω, ∫ σ : R → Fin (N + 1) → α, F σ ∂(Measure.pi fun _ : R =>
        (Measure.pi fun _ : Fin (N + 1) => μ).tilted (skVectorCavityEnergy ξ N β ρ q
          (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) s)) ∂P) := by
  have := hn.hasGaussianLaw.isProbabilityMeasure
  refine continuous_integral_gibbs_replica_path (μ := Measure.pi fun _ : Fin (N + 1) => μ)
    (X := skVectorCavityFeature ξ N β) (Xs := fun _ : Unit => skVectorCavityCompensation ξ N β ρ q)
    (measurable_skVectorCavityFeature hξ N β)
    (fun _ => measurable_skVectorCavityCompensation hξ N β ρ q)
    (exists_abs_skVectorCavityFeature_le hbound N β)
    (fun _ => exists_abs_skVectorCavityCompensation_le hbound N β ρ q) hF hFb
    (Z := fun k ω => Sum.elim (Sum.elim (fun p => g p ω) fun i => g' i ω) (fun u => Y u ω) k)
    (Sum.rec (Sum.rec (fun p => (hn.measurable_old_coupling p).aemeasurable)
      fun i => (hn.measurable_new_coupling i).aemeasurable)
      fun u => (hn.measurable_field u).aemeasurable)
    (s := Sum.elim (Sum.elim (fun _ _ => 1) fun _ r => √r) fun _ r => √(1 - r))
    (c := fun _ r => 1 - r) ?_ (fun _ => by fun_prop) fun r ω a => ?_
  · rintro ((p | i) | u)
    · exact continuous_const
    · exact Real.continuous_sqrt
    · exact Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  · rw [skVectorCavityEnergy_eq_features]
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]

/-- For `f ≥ 0` the expectation `φ(s) = ν_s(f)` is differentiable on `(0, 1)` with
`|φ'(s)| ≤ c φ(s)`, `c = 2n(2n+1)β²d²` (Proposition 1.12.4 and Eq. (1.379)). -/
theorem exists_hasDerivAt_skVectorCavityAverage_abs_le_mul_self {d N : ℕ} {Ω R : Type*}
    [MeasurableSpace Ω] [Fintype R] (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → Fin d → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ)
    (ρ q : Fin d → Fin d → ℝ) (hq : ∀ u v, q u v = q v u)
    (hq2 : ∑ u, ∑ v, q u v ^ 2 ≤ (d : ℝ) ^ 2) (hρ2 : ∑ u, ∑ v, ρ u v ^ 2 ≤ (d : ℝ) ^ 2)
    (F : (R → Fin (N + 1) → α) → ℝ) (hF : Measurable F) {M : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M) (hF0 : ∀ σ, 0 ≤ F σ) {P : Measure Ω}
    {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : Fin d → Ω → ℝ}
    (hn : SKVectorCavityGaussianData P N β q g g' Y) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ D, HasDerivAt (fun s => ∫ ω, ∫ σ : R → Fin (N + 1) → α, F σ ∂(Measure.pi fun _ : R =>
        (Measure.pi fun _ : Fin (N + 1) => μ).tilted (skVectorCavityEnergy ξ N β ρ q
          (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) s)) ∂P) D s ∧ |D| ≤
      2 * Fintype.card R * (2 * Fintype.card R + 1) * β ^ 2 * (d : ℝ) ^ 2 *
        ∫ ω, ∫ σ : R → Fin (N + 1) → α, F σ ∂(Measure.pi fun _ : R =>
        (Measure.pi fun _ : Fin (N + 1) => μ).tilted (skVectorCavityEnergy ξ N β ρ q
          (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) s)) ∂P := by
  have := hn.hasGaussianLaw.isProbabilityMeasure
  classical
  have hd := hasDerivAt_skVectorCavityAverage μ ξ hξ hbound N β ρ q hq F hF hFb hn hs.1 hs.2
  refine ⟨_, hd.differentiableAt.hasDerivAt, (abs_deriv_skVectorCavityAverage_le μ ξ hξ hbound β ρ
    q hq hq2 hρ2 F hF hFb hn hs.1 hs.2).trans_eq ?_⟩
  simp only [abs_of_nonneg (hF0 _), skVectorCavityAverage_old μ ξ hξ hbound β ρ q F hF s]

/-- **The comparison `ν_t(f) ≤ e^{c(1-t)} ν_1(f)` for `f ≥ 0`** used in the proof of
Theorem 1.12.1, with `c = 2n(2n+1)β²d²` from Eq. (1.379). -/
theorem skVectorCavityAverage_le_exp_mul_endpoint {d N : ℕ} {Ω R : Type*} [MeasurableSpace Ω]
    [Fintype R] (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → Fin d → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ)
    (ρ q : Fin d → Fin d → ℝ) (hq : ∀ u v, q u v = q v u)
    (hq2 : ∑ u, ∑ v, q u v ^ 2 ≤ (d : ℝ) ^ 2) (hρ2 : ∑ u, ∑ v, ρ u v ^ 2 ≤ (d : ℝ) ^ 2)
    (F : (R → Fin (N + 1) → α) → ℝ) (hF : Measurable F) {M : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M) (hF0 : ∀ σ, 0 ≤ F σ) {P : Measure Ω}
    {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : Fin d → Ω → ℝ}
    (hn : SKVectorCavityGaussianData P N β q g g' Y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    skVectorCavityAverage μ ξ N β ρ q P g g' Y t
        (fun σ : Option (Option R) → Fin (N + 1) → α => F fun c => σ (some (some c))) ≤
      Real.exp (2 * Fintype.card R * (2 * Fintype.card R + 1) * β ^ 2 * (d : ℝ) ^ 2 * (1 - t)) *
        skVectorCavityAverage μ ξ N β ρ q P g g' Y 1
          (fun σ : Option (Option R) → Fin (N + 1) → α => F fun c => σ (some (some c))) := by
  have := hn.hasGaussianLaw.isProbabilityMeasure
  set c : ℝ := 2 * Fintype.card R * (2 * Fintype.card R + 1) * β ^ 2 * (d : ℝ) ^ 2 with hc
  set φ : ℝ → ℝ := fun s => ∫ ω, ∫ σ : R → Fin (N + 1) → α, F σ ∂(Measure.pi fun _ : R =>
        (Measure.pi fun _ : Fin (N + 1) => μ).tilted (skVectorCavityEnergy ξ N β ρ q
          (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) s)) ∂P with hφ
  have hold : ∀ s, skVectorCavityAverage μ ξ N β ρ q P g g' Y s
      (fun σ : Option (Option R) → Fin (N + 1) → α => F fun c => σ (some (some c))) = φ s :=
    fun s => skVectorCavityAverage_old μ ξ hξ hbound β ρ q F hF s
  rw [hold, hold]
  have hcont : Continuous φ := continuous_skVectorCavityAverage μ ξ hξ hbound β ρ q F hF hFb hn
  refine le_exp_mul_endpoint_of_exists_hasDerivAt hcont.continuousOn (fun s hs => ?_) ⟨ht0, ht1⟩
  obtain ⟨D, hD, hDb⟩ := exists_hasDerivAt_skVectorCavityAverage_abs_le_mul_self μ ξ hξ hbound β ρ q
    hq hq2 hρ2 F hF hFb hF0 hn hs
  exact ⟨D, hD, (abs_le.1 hDb).1⟩

/-- **The endpoint inequality of the smart path**: for `f ≥ 0`,
`ν_1(f) ≤ ν_0(f) + c e^{c} ν_1(f)` with `c = 2n(2n+1)β²d²` (the integrated form of Eq. (1.379),
via the mean value theorem and the comparison `ν_ξ(f) ≤ e^{c} ν_1(f)`). -/
theorem skVectorCavityAverage_one_le_zero_add {d N : ℕ} {Ω R : Type*} [MeasurableSpace Ω]
    [Fintype R] (μ : Measure α) [IsProbabilityMeasure μ] (ξ : α → Fin d → ℝ)
    (hξ : ∀ u, Measurable (fun a => ξ a u)) (hbound : ∀ a, ∑ u, ξ a u ^ 2 ≤ d) (β : ℝ)
    (ρ q : Fin d → Fin d → ℝ) (hq : ∀ u v, q u v = q v u)
    (hq2 : ∑ u, ∑ v, q u v ^ 2 ≤ (d : ℝ) ^ 2) (hρ2 : ∑ u, ∑ v, ρ u v ^ 2 ≤ (d : ℝ) ^ 2)
    (F : (R → Fin (N + 1) → α) → ℝ) (hF : Measurable F) {M : ℝ}
    (hFb : ∀ σ, |F σ| ≤ M) (hF0 : ∀ σ, 0 ≤ F σ) {P : Measure Ω}
    {g : FinPairs N → Ω → ℝ} {g' : Fin N → Ω → ℝ} {Y : Fin d → Ω → ℝ}
    (hn : SKVectorCavityGaussianData P N β q g g' Y) :
    skVectorCavityAverage μ ξ N β ρ q P g g' Y 1
        (fun σ : Option (Option R) → Fin (N + 1) → α => F fun c => σ (some (some c))) ≤
      skVectorCavityAverage μ ξ N β ρ q P g g' Y 0
        (fun σ : Option (Option R) → Fin (N + 1) → α => F fun c => σ (some (some c))) +
      2 * Fintype.card R * (2 * Fintype.card R + 1) * β ^ 2 * (d : ℝ) ^ 2 *
        Real.exp (2 * Fintype.card R * (2 * Fintype.card R + 1) * β ^ 2 * (d : ℝ) ^ 2) *
        skVectorCavityAverage μ ξ N β ρ q P g g' Y 1
          (fun σ : Option (Option R) → Fin (N + 1) → α => F fun c => σ (some (some c))) := by
  have := hn.hasGaussianLaw.isProbabilityMeasure
  set c : ℝ := 2 * Fintype.card R * (2 * Fintype.card R + 1) * β ^ 2 * (d : ℝ) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  set φ : ℝ → ℝ := fun s => ∫ ω, ∫ σ : R → Fin (N + 1) → α, F σ ∂(Measure.pi fun _ : R =>
        (Measure.pi fun _ : Fin (N + 1) => μ).tilted (skVectorCavityEnergy ξ N β ρ q
          (fun p => g p ω) (fun i => g' i ω) (fun u => Y u ω) s)) ∂P with hφ
  have hold : ∀ s, skVectorCavityAverage μ ξ N β ρ q P g g' Y s
      (fun σ : Option (Option R) → Fin (N + 1) → α => F fun c => σ (some (some c))) = φ s :=
    fun s => skVectorCavityAverage_old μ ξ hξ hbound β ρ q F hF s
  rw [hold, hold]
  have hcont : Continuous φ := continuous_skVectorCavityAverage μ ξ hξ hbound β ρ q F hF hFb hn
  have hφ1 : 0 ≤ φ 1 := integral_nonneg fun _ => integral_nonneg fun σ => hF0 σ
  refine sub_le_iff_le_add'.1 ((le_abs_self _).trans
    (abs_sub_le_of_forall_Ioo_exists_hasDerivAt hcont.continuousOn fun x hx => ?_))
  obtain ⟨D, hD, hDb⟩ := exists_hasDerivAt_skVectorCavityAverage_abs_le_mul_self μ ξ hξ hbound β ρ q
    hq hq2 hρ2 F hF hFb hF0 hn hx
  have hcmp := skVectorCavityAverage_le_exp_mul_endpoint μ ξ hξ hbound β ρ q hq hq2 hρ2 F hF hFb
    hF0 hn hx.1.le hx.2.le
  rw [hold, hold, ← hc] at hcmp
  refine ⟨D, hD, hDb.trans ?_⟩
  calc c * φ x ≤ c * (Real.exp (c * (1 - x)) * φ 1) := by gcongr
    _ ≤ c * (Real.exp c * φ 1) := by
        gcongr
        exact mul_le_of_le_one_right hc0 (by linarith [hx.1])
    _ = c * Real.exp c * φ 1 := by ring

end SpinGlasses
