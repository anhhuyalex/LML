/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.IntegrationByParts
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Gaussian integration by parts with an independent random bias

The energy of a Gibbs measure on a finite set is `X + t g`. The random function `X` is arbitrary.
The centered Gaussian field `g` is independent of `X`. Independence is expressed by a product of
probability spaces. The formulas of `GaussianIBP.lean`, which have a deterministic bias, are
integrated over the randomness of `X`.

## Main declarations

* `ProbabilityTheory.integral_prod_gibbs_replica_average_gaussian`: several replicas.
* `ProbabilityTheory.integral_prod_gibbs_average_gaussian`: one replica.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 1.2.
-/

@[expose] public section

open MeasureTheory Finset

namespace ProbabilityTheory

variable {α R Ω₀ Ω : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α] [Fintype R] [MeasurableSpace Ω₀] [MeasurableSpace Ω]
  {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {P : Measure Ω} {X : Ω₀ → α → ℝ} {g : α → Ω → ℝ}

/-- A replica average of `Φ σ * b (σ r₀)` is integrable if the random function `b` is. -/
theorem integrable_integral_pi_count_tilted_mul_apply {μ : Measure Ω}
    {E b : Ω → α → ℝ} (hE : ∀ a, AEMeasurable (fun ω => E ω a) μ)
    (hb : ∀ a, Integrable (fun ω => b ω a) μ) (Φ : (R → α) → ℝ) (r₀ : R) :
    Integrable (fun ω => ∫ σ, Φ σ * b ω (σ r₀)
      ∂(Measure.pi fun _ : R => Measure.count.tilted (E ω))) μ := by
  have := Fintype.ofFinite α
  classical
  have hi : Integrable (fun ω => (∑ σ, |Φ σ|) * ∑ a, |b ω a|) μ :=
    (integrable_finsetSum _ fun a _ => (hb a).abs).const_mul _
  refine memLp_one_iff_integrable.1 (memLp_integral_pi_count_tilted_of_dominated _ hE
    (fun ω σ => Φ σ * b ω (σ r₀)) (fun σ => (hb _).aemeasurable.const_mul _)
    (memLp_one_iff_integrable.2 hi) (ae_of_all _ fun ω σ => ?_))
  exact abs_mul_le_mul_of_abs_le
    (single_le_sum (f := fun σ => |Φ σ|) (fun _ _ => abs_nonneg _) (mem_univ σ))
    (single_le_sum (f := fun a => |b ω a|) (fun _ _ => abs_nonneg _) (mem_univ _))

/-- **Gaussian integration by parts for replicas, with an independent random bias** (Panchenko,
Eq. (1.29)).  Let `⟨·⟩` be the Gibbs average for the energy `X + t g`, where the centered Gaussian
field `g` has the covariance `C` and is independent of `X`. Then, for `n = |R|` replicas,
`𝔼⟨Φ g(σ^{r₀})⟩ = t 𝔼⟨Φ (∑ᵣ C(σ^{r₀}, σʳ) - n C(σ^{r₀}, σ^{n+1}))⟩`.  The new replica is
`none : Option R`. -/
theorem integral_prod_gibbs_replica_average_gaussian (hX : ∀ a, AEMeasurable (fun ω => X ω a) P₀)
    (hg : HasGaussianLaw (fun ω a => g a ω) P) (hg0 : ∀ a, ∫ ω, g a ω ∂P = 0) {C : α → α → ℝ}
    (hC : ∀ a b, C a b = ∫ ω, g a ω * g b ω ∂P) (t : ℝ) (r₀ : R) (Φ : (R → α) → ℝ) :
    ∫ ω, ∫ σ, Φ σ * g (σ r₀) ω.2 ∂(Measure.pi fun _ : R =>
        Measure.count.tilted fun a => X ω.1 a + t * g a ω.2) ∂(P₀.prod P) =
      t * ∫ ω, ∫ τ, Φ (fun r => τ (some r)) * (∑ r, C (τ (some r₀)) (τ (some r)) -
          Fintype.card R * C (τ (some r₀)) (τ none))
        ∂(Measure.pi fun _ : Option R => Measure.count.tilted fun a => X ω.1 a + t * g a ω.2)
          ∂(P₀.prod P) := by
  have := Fintype.ofFinite α
  have hP := hg.isProbabilityMeasure
  have hgm : ∀ a, AEMeasurable (g a) P := fun a => hg.aemeasurable.eval a
  have hE : ∀ a, AEMeasurable (fun ω : Ω₀ × Ω => X ω.1 a + t * g a ω.2) (P₀.prod P) := fun a =>
    (hX a).comp_fst.add ((hgm a).comp_snd.const_mul t)
  have hxy : HasGaussianLaw (fun ω s => Sum.elim g (fun a ω => t * g a ω) s ω) P :=
    (hg.map_fun (ContinuousLinearMap.pi fun s : α ⊕ α => Sum.elim
      (fun a => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) a)
      (fun a => t • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α => ℝ) a) s)).congr
      (ae_of_all _ fun ω => funext fun s => by cases s <;> simp)
  have hL : Integrable (fun ω : Ω₀ × Ω => ∫ σ, Φ σ * g (σ r₀) ω.2 ∂(Measure.pi fun _ : R =>
      Measure.count.tilted fun a => X ω.1 a + t * g a ω.2)) (P₀.prod P) :=
    integrable_integral_pi_count_tilted_mul_apply hE
      (fun a => (hg.eval a).integrable.comp_snd P₀) Φ r₀
  have hR := integrable_integral_pi_count_tilted_det (R := Option R) hE fun τ =>
    Φ (fun r => τ (some r)) * (∑ r, C (τ (some r₀)) (τ (some r)) -
          Fintype.card R * C (τ (some r₀)) (τ none))
  rw [integral_prod _ hL, integral_prod _ hR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω₀ => ?_)
  have key := ProbabilityTheory.integral_gibbs_replica_average_gaussian_option (R := R) g
    (fun a ω => t * g a ω) hxy
    hg0 (fun a b => t * C a b) (fun a b => by
      rw [hC, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun ω => by ring)) (X ω₀) r₀ Φ
  simp only [add_comm (t * _)] at key
  refine key.trans ?_
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  simp only [← mul_sum]
  ring

/-- The case of one replica and `Φ = 1` (Panchenko, Eq. (1.28)):
`𝔼⟨g(σ)⟩ = t 𝔼⟨C(σ¹, σ¹) - C(σ¹, σ²)⟩`. -/
theorem integral_prod_gibbs_average_gaussian (hX : ∀ a, AEMeasurable (fun ω => X ω a) P₀)
    (hg : HasGaussianLaw (fun ω a => g a ω) P) (hg0 : ∀ a, ∫ ω, g a ω ∂P = 0) {C : α → α → ℝ}
    (hC : ∀ a b, C a b = ∫ ω, g a ω * g b ω ∂P) (t : ℝ) :
    ∫ ω, ∫ a, g a ω.2 ∂(Measure.count.tilted fun a => X ω.1 a + t * g a ω.2) ∂(P₀.prod P) =
      t * ∫ ω, ∫ τ, (C (τ 0) (τ 0) - C (τ 0) (τ 1)) ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun a => X ω.1 a + t * g a ω.2) ∂(P₀.prod P) := by
  have h := integral_prod_gibbs_replica_average_gaussian (R := Unit) hX hg hg0 hC t () fun _ => 1
  have e1 : ∀ ω : Ω₀ × Ω, ∫ σ : Unit → α, 1 * g (σ ()) ω.2 ∂(Measure.pi fun _ : Unit =>
      Measure.count.tilted fun a => X ω.1 a + t * g a ω.2) =
      ∫ a, g a ω.2 ∂(Measure.count.tilted fun a => X ω.1 a + t * g a ω.2) := fun ω => by
    simp only [one_mul]
    exact integral_comp_eval (μ := fun _ : Unit => Measure.count.tilted fun a =>
      X ω.1 a + t * g a ω.2) (i := ()) (f := fun a => g a ω.2) (by fun_prop)
  let e : Option Unit ≃ Fin 2 :=
    { toFun := fun o => o.elim 1 fun _ => 0
      invFun := fun i => if i = 0 then some () else none
      left_inv := fun o => by cases o <;> simp
      right_inv := fun i => by fin_cases i <;> simp }
  have e2 : ∀ ω : Ω₀ × Ω, ∫ τ : Option Unit → α, 1 * (∑ r : Unit, C (τ (some ())) (τ (some r)) -
      Fintype.card Unit * C (τ (some ())) (τ none)) ∂(Measure.pi fun _ : Option Unit =>
        Measure.count.tilted fun a => X ω.1 a + t * g a ω.2) =
      ∫ τ, (C (τ 0) (τ 0) - C (τ 0) (τ 1)) ∂(Measure.pi fun _ : Fin 2 =>
        Measure.count.tilted fun a => X ω.1 a + t * g a ω.2) := fun ω => by
    have := (measurePreserving_piCongrLeft (fun _ : Fin 2 => Measure.count.tilted fun a =>
      X ω.1 a + t * g a ω.2) e)
    rw [← this.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    simp
    rfl
  simp only [e1, e2] at h
  exact h

end ProbabilityTheory
