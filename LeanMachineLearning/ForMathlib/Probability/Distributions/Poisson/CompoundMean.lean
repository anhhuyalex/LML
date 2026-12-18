/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Poisson.Moments
public import Mathlib.Probability.ProductMeasure

/-!
# Mean of a compound Poisson sum (Campbell's formula for one block)

For `(n, t) ~ Po(lam) ⊗ ν^{⊗ℕ}` and a measurable `ν`-integrable `b : T → ℝ` (of any sign), the sum
`∑_{k < n} b (t k)` is integrable with mean `lam ∫ b dν`
(`integrable_and_integral_sum_range_poisson_infinitePi`). This is Wald's identity for the
Poisson number of terms; it is the bound on the cavity energy `E |H|` of Talagrand's Lemma 6.7.10.

## Main declaration

* `ProbabilityTheory.integrable_and_integral_sum_range_poisson_infinitePi`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]

/-- **Wald's identity for a Poisson number of i.i.d. terms.** For `(n, t) ~ Po(lam) ⊗ ν^{⊗ℕ}` and a
measurable `ν`-integrable `b`, the sum `∑_{k < n} b (t k)` is integrable with mean
`lam ∫ b dν`. -/
theorem integrable_and_integral_sum_range_poisson_infinitePi {b : T → ℝ} (hbm : Measurable b)
    (hb : Integrable b ν) (lam : ℝ≥0) :
    Integrable (fun z : ℕ × (ℕ → T) => ∑ k ∈ range z.1, b (z.2 k))
        ((poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)) ∧
      ∫ z : ℕ × (ℕ → T), ∑ k ∈ range z.1, b (z.2 k)
        ∂(poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) = lam * ∫ y, b y ∂ν := by
  set Pn : Measure (ℕ → T) := Measure.infinitePi fun _ : ℕ => ν with hPn
  have hcoord : ∀ k : ℕ, Integrable (fun t : ℕ → T => b (t k)) Pn := fun k =>
    (measurePreserving_eval_infinitePi (fun _ : ℕ => ν) k).integrable_comp_of_integrable hb
  have hcoord' : ∀ k : ℕ, ∫ t, b (t k) ∂Pn = ∫ y, b y ∂ν := fun k => by
    have := integral_map (μ := Pn) (f := b) (measurable_pi_apply k).aemeasurable
      hbm.aestronglyMeasurable
    rw [hPn, Measure.infinitePi_map_eval] at this
    exact this.symm
  have hcoordabs : ∀ k : ℕ, ∫ t, |b (t k)| ∂Pn = ∫ y, |b y| ∂ν := fun k => by
    have := integral_map (μ := Pn) (f := fun y => |b y|) (measurable_pi_apply k).aemeasurable
      (continuous_abs.measurable.comp hbm).aestronglyMeasurable
    rw [hPn, Measure.infinitePi_map_eval] at this
    exact this.symm
  have hmeas : Measurable fun z : ℕ × (ℕ → T) => ∑ k ∈ range z.1, b (z.2 k) := by
    refine measurable_from_prod_countable_right fun n => ?_
    change Measurable fun y : ℕ → T => ∑ k ∈ range n, b (y k)
    exact Finset.measurable_sum _ fun k _ => hbm.comp (measurable_pi_apply k)
  have hfib : ∀ n : ℕ, Integrable (fun t : ℕ → T => ∑ k ∈ range n, b (t k)) Pn := fun n =>
    integrable_finsetSum _ fun k _ => hcoord k
  have hfibint : ∀ n : ℕ, ∫ t, ∑ k ∈ range n, b (t k) ∂Pn = n * ∫ y, b y ∂ν := fun n => by
    rw [integral_finsetSum _ fun k _ => hcoord k]
    simp [hcoord']
  have hfibabs : ∀ n : ℕ, ∫ t, ‖∑ k ∈ range n, b (t k)‖ ∂Pn ≤ n * ∫ y, |b y| ∂ν := fun n => by
    calc ∫ t, ‖∑ k ∈ range n, b (t k)‖ ∂Pn ≤ ∫ t, ∑ k ∈ range n, |b (t k)| ∂Pn :=
          integral_mono (hfib n).norm (integrable_finsetSum _ fun k _ => (hcoord k).abs)
            fun t => by simpa using Finset.abs_sum_le_sum_abs (fun k => b (t k)) (range n)
      _ = n * ∫ y, |b y| ∂ν := by
          rw [integral_finsetSum _ fun k _ => (hcoord k).abs]
          simp [hcoordabs]
  have hint : Integrable (fun z : ℕ × (ℕ → T) => ∑ k ∈ range z.1, b (z.2 k))
      ((poissonMeasure lam).prod Pn) := by
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).2 ⟨ae_of_all _ fun n => hfib n, ?_⟩
    refine ((integrable_natCast_poissonMeasure lam).mul_const (∫ y, |b y| ∂ν)).mono'
      (measurable_from_nat.aestronglyMeasurable) (ae_of_all _ fun n => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hfibabs n
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  simp_rw [hfibint]
  rw [integral_mul_const, integral_natCast_poissonMeasure]

variable {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]

/-- **Mean of the sum over independent compound Poisson blocks of an affine functional, against an
independent factor.** Let `(n_I, t_I)_{I ∈ J}` be independent with `n_I ~ Po(lam)` and i.i.d.
marks `t_I k ~ ν`, independent of `ω ~ P₀`. For a measurable `ν`-integrable `b` and integrable
`c_I : Ω → ℝ`, `∑_I ∑_{k < n_I} (b (t_I k) + c_I ω)` is integrable with mean
`∑_I lam (∫ b dν + ∫ c_I dP₀)`. For a diluted model, `n_I` is the count of the clause `I`,
`b = |θ (·) 0|` and `c_I = L ∑_{i ∈ I} ⟨|σ_i|⟩`. -/
theorem integrable_and_integral_sum_pi_sum_range_add (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {b : T → ℝ} (hbm : Measurable b) (hb : Integrable b ν) (lam : ℝ≥0) (c : J → Ω → ℝ)
    (hc : ∀ I, Integrable (c I) P₀) :
    Integrable (fun z : (J → ℕ × (ℕ → T)) × Ω =>
        ∑ I, ∑ k ∈ range (z.1 I).1, (b ((z.1 I).2 k) + c I z.2))
      ((Measure.pi fun _ : J => (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν)).prod
        P₀) ∧
      ∫ z : (J → ℕ × (ℕ → T)) × Ω, ∑ I, ∑ k ∈ range (z.1 I).1, (b ((z.1 I).2 k) + c I z.2)
        ∂(Measure.pi fun _ : J => (poissonMeasure lam).prod
          (Measure.infinitePi fun _ : ℕ => ν)).prod P₀ =
      ∑ I, lam * (∫ y, b y ∂ν + ∫ ω, c I ω ∂P₀) := by
  set μ₀ : Measure (ℕ × (ℕ → T)) :=
    (poissonMeasure lam).prod (Measure.infinitePi fun _ : ℕ => ν) with hμ₀
  set P₁ : Measure (J → ℕ × (ℕ → T)) := Measure.pi fun _ : J => μ₀ with hP₁
  obtain ⟨hFi, hFe⟩ := integrable_and_integral_sum_range_poisson_infinitePi ν hbm hb lam
  have hFm : Measurable fun w : ℕ × (ℕ → T) => ∑ k ∈ range w.1, b (w.2 k) := by
    refine measurable_from_prod_countable_right fun n => ?_
    change Measurable fun y : ℕ → T => ∑ k ∈ range n, b (y k)
    exact Finset.measurable_sum _ fun k _ => hbm.comp (measurable_pi_apply k)
  have hnm : Measurable fun w : ℕ × (ℕ → T) => (w.1 : ℝ) :=
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp measurable_fst
  have hni : Integrable (fun w : ℕ × (ℕ → T) => (w.1 : ℝ)) μ₀ := by
    have hmp := measurePreserving_fst (μ := poissonMeasure lam)
      (ν := Measure.infinitePi fun _ : ℕ => ν)
    exact hmp.integrable_comp_of_integrable (g := fun n : ℕ => (n : ℝ))
      (integrable_natCast_poissonMeasure lam)
  have hne : ∫ w : ℕ × (ℕ → T), (w.1 : ℝ) ∂μ₀ = lam := by
    rw [hμ₀, integral_fun_fst]
    simp [integral_natCast_poissonMeasure]
  -- the pieces
  have hFI : ∀ I : J, Integrable (fun z : (J → ℕ × (ℕ → T)) × Ω =>
      ∑ k ∈ range (z.1 I).1, b ((z.1 I).2 k)) (P₁.prod P₀) := fun I => by
    have h1 : Integrable (fun ω₁ : J → ℕ × (ℕ → T) =>
        ∑ k ∈ range (ω₁ I).1, b ((ω₁ I).2 k)) P₁ :=
      (measurePreserving_eval (fun _ : J => μ₀) I).integrable_comp_of_integrable hFi
    exact (measurePreserving_fst (μ := P₁) (ν := P₀)).integrable_comp_of_integrable h1
  have hNI : ∀ I : J, Integrable (fun z : (J → ℕ × (ℕ → T)) × Ω => ((z.1 I).1 : ℝ) * c I z.2)
      (P₁.prod P₀) := fun I => by
    have h1 : Integrable (fun ω₁ : J → ℕ × (ℕ → T) => ((ω₁ I).1 : ℝ)) P₁ :=
      (measurePreserving_eval (fun _ : J => μ₀) I).integrable_comp_of_integrable hni
    exact h1.mul_prod (hc I)
  have hsplit : ∀ z : (J → ℕ × (ℕ → T)) × Ω,
      ∑ I, ∑ k ∈ range (z.1 I).1, (b ((z.1 I).2 k) + c I z.2) =
        ∑ I, (∑ k ∈ range (z.1 I).1, b ((z.1 I).2 k) + ((z.1 I).1 : ℝ) * c I z.2) :=
    fun z => Finset.sum_congr rfl fun I _ => by
      rw [Finset.sum_add_distrib]
      simp
  simp_rw [hsplit]
  have hI : ∀ I : J, Integrable (fun z : (J → ℕ × (ℕ → T)) × Ω =>
      ∑ k ∈ range (z.1 I).1, b ((z.1 I).2 k) + ((z.1 I).1 : ℝ) * c I z.2) (P₁.prod P₀) :=
    fun I => (hFI I).add (hNI I)
  refine ⟨integrable_finsetSum _ fun I _ => hI I, ?_⟩
  rw [integral_finsetSum _ fun I _ => hI I]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [integral_add (hFI I) (hNI I)]
  have h1 : ∫ z : (J → ℕ × (ℕ → T)) × Ω, ∑ k ∈ range (z.1 I).1, b ((z.1 I).2 k)
      ∂(P₁.prod P₀) = lam * ∫ y, b y ∂ν := by
    rw [integral_fun_fst (fun ω₁ : J → ℕ × (ℕ → T) => ∑ k ∈ range (ω₁ I).1, b ((ω₁ I).2 k))]
    simp only [probReal_univ, one_smul]
    rw [integral_comp_eval (μ := fun _ : J => μ₀) (i := I) (f := fun w : ℕ × (ℕ → T) =>
      ∑ k ∈ range w.1, b (w.2 k)) hFm.aestronglyMeasurable, hFe]
  have h2 : ∫ z : (J → ℕ × (ℕ → T)) × Ω, ((z.1 I).1 : ℝ) * c I z.2 ∂(P₁.prod P₀) =
      lam * ∫ ω, c I ω ∂P₀ := by
    rw [integral_prod_mul (fun ω₁ : J → ℕ × (ℕ → T) => ((ω₁ I).1 : ℝ)) (c I)]
    rw [integral_comp_eval (μ := fun _ : J => μ₀) (i := I)
      (f := fun w : ℕ × (ℕ → T) => (w.1 : ℝ)) hnm.aestronglyMeasurable, hne]
  rw [h1, h2]
  ring

end ProbabilityTheory
