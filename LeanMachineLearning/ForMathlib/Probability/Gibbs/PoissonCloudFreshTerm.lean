/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.PoissonCloudLogPartition
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePiResample

/-!
# The Poisson cloud with independent marks: the new term is a fresh copy

In the Poisson cloud of `PoissonCloudLogPartition.lean`, take the terms
`ε a j τ σ = g a (τ (a, j)) σ` of the source `a` to be a function of independent marks
`τ (a, j) ~ ν (a, j)` (the marks form the infinite product `⊗ ν`). The mark of the term added to the
source `a` after `n a` terms, `τ (a, n a)`, is independent of the marks used by `Z(n, ·)`, so the
increment `E[log Z(n + e_a) - log Z(n)]` is the expected log of the Gibbs average of a *fresh*
term `x ~ ν (a, n a)`:

`E ∫ (log ∑_σ exp (E(n, τ, σ) + g a x σ) - log ∑_σ exp E(n, τ, σ)) dν(a, n a)(x)`.

This is the form used in Talagrand's Lemma 6.5.4 (a new clause `θ` independent of the rest).

## Main declarations

* `MeasureTheory.hasDerivAt_integral_log_sum_exp_cloudEnergy_marks`: the derivative of the expected
  log-partition function in the means, with fresh terms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal Nat

namespace MeasureTheory

variable {Λ A T : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype A] [Nonempty A] [MeasurableSpace T]

omit [Fintype A] [Nonempty A] [MeasurableSpace T] in
/-- The cloud energy does not see the mark of the next term of the source `a`. -/
theorem cloudEnergy_update_next (g : Λ → T → A → ℝ) (n : Λ → ℕ) (a : Λ) (τ : Λ × ℕ → T) (s : T)
    (σ : A) :
    cloudEnergy (fun b j (τ : Λ × ℕ → T) => g b (τ (b, j))) n (Function.update τ (a, n a) s) σ =
      cloudEnergy (fun b j (τ : Λ × ℕ → T) => g b (τ (b, j))) n τ σ := by
  refine sum_congr rfl fun b _ => sum_congr rfl fun j hj => ?_
  have : (b, j) ≠ (a, n a) := fun h => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact lt_irrefl _ (mem_range.1 hj)
  simp only [Function.update_of_ne this]

section Marks

variable (ν : Λ × ℕ → Measure T) [∀ i, IsProbabilityMeasure (ν i)] (g : Λ → T → A → ℝ)
  (hg : ∀ a σ, Measurable fun x => g a x σ)
  (hint : ∀ a j, Integrable (fun x => ∑ σ, |g a x σ|) (ν (a, j)))
  {M : Λ → ℝ} (hM : ∀ a j, ∫ x, ∑ σ, |g a x σ| ∂ν (a, j) ≤ M a) (α c : Λ → ℝ)

omit [DecidableEq Λ] [Nonempty A] [Fintype Λ] in
include hg hint hM in
/-- The terms `g a (τ (a, j))` of the cloud with independent marks are measurable and their sizes
are integrable with the bound `M a`. -/
theorem measurable_and_integrable_marks_cloud_terms :
    (∀ (b : Λ) (j : ℕ) (σ : A), Measurable fun τ : Λ × ℕ → T => g b (τ (b, j)) σ) ∧
    (∀ (b : Λ) (j : ℕ), Integrable (fun τ : Λ × ℕ → T => ∑ σ, |g b (τ (b, j)) σ|)
      (Measure.infinitePi ν)) ∧
    (∀ (b : Λ) (j : ℕ), ∫ τ : Λ × ℕ → T, ∑ σ, |g b (τ (b, j)) σ| ∂Measure.infinitePi ν ≤ M b) := by
  refine ⟨fun b j σ => (hg b σ).comp (measurable_pi_apply (b, j)), fun b j =>
    (measurePreserving_eval_infinitePi ν (b, j)).integrable_comp_of_integrable (hint b j),
    fun b j => ?_⟩
  have hm : Measurable fun x => ∑ σ, |g b x σ| :=
    Finset.measurable_sum _ fun σ _ => continuous_abs.measurable.comp (hg b σ)
  have h := integral_map (μ := Measure.infinitePi ν) (measurable_pi_apply (b, j)).aemeasurable
    hm.aestronglyMeasurable
  rw [Measure.infinitePi_map_eval] at h
  exact h.symm.trans_le (hM b j)

omit [DecidableEq Λ] in
include hg hint hM in
/-- **Derivative of the expected log-partition function of a Poisson cloud with independent marks,
fresh-term form.** The terms of the source `a` are `g a (τ (a, j))` for independent marks
`τ (a, j) ~ ν (a, j)`. At every `t` with all means `α_a + t c_a` positive,
`d/ds E log Z = ∑_a c_a E ∫ (log ∑_σ exp (E(n, τ, σ) + g_a(x, σ)) - log ∑_σ exp E(n, τ, σ))
dν(a, n_a)(x)`. -/
theorem hasDerivAt_integral_log_sum_exp_cloudEnergy_marks (t : ℝ) (ht : ∀ a, 0 < α a + t * c a) :
    HasDerivAt
      (fun s : ℝ => ∫ n, ∫ τ, log (∑ σ, exp (cloudEnergy
          (fun b j (τ : Λ × ℕ → T) => g b (τ (b, j))) n τ σ)) ∂Measure.infinitePi ν
        ∂Measure.pi fun a => poissonMeasure (α a + s * c a).toNNReal)
      (∑ a, c a * ∫ n, ∫ τ, ∫ x, (log (∑ σ, exp (cloudEnergy
            (fun b j (τ : Λ × ℕ → T) => g b (τ (b, j))) n τ σ + g a x σ)) -
          log (∑ σ, exp (cloudEnergy (fun b j (τ : Λ × ℕ → T) => g b (τ (b, j))) n τ σ)))
          ∂ν (a, n a) ∂Measure.infinitePi ν
        ∂Measure.pi fun b => poissonMeasure (α b + t * c b).toNNReal) t := by
  classical
  set P := Measure.infinitePi ν with hP
  set ε : Λ → ℕ → (Λ × ℕ → T) → A → ℝ := fun b j τ => g b (τ (b, j)) with hε
  obtain ⟨hmeas, hint', hM'⟩ := measurable_and_integrable_marks_cloud_terms ν g hg hint hM
  refine (hasDerivAt_integral_log_sum_exp_cloudEnergy (ε := ε) hmeas P hint' hM' α c t
    ht).congr_deriv ?_
  refine sum_congr rfl fun a _ => ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun n => ?_)
  set Φ : (Λ × ℕ → T) → T → ℝ := fun τ x =>
    log (∑ σ, exp (cloudEnergy ε n τ σ + g a x σ)) - log (∑ σ, exp (cloudEnergy ε n τ σ))
    with hΦ
  have hEm : ∀ σ, Measurable fun τ : Λ × ℕ → T => cloudEnergy ε n τ σ := fun σ =>
    Finset.measurable_sum _ fun b _ => Finset.measurable_sum _ fun j _ => hmeas b j σ
  have hΦm : Measurable (Function.uncurry Φ) := by
    refine Measurable.sub ?_ ?_
    · refine Real.measurable_log.comp (Finset.measurable_sum _ fun σ _ =>
        Real.measurable_exp.comp ?_)
      exact ((hEm σ).comp measurable_fst).add ((hg a σ).comp measurable_snd)
    · exact (measurable_log_sum_exp_cloudEnergy hmeas n).comp measurable_fst
  have hΦu : ∀ τ s x, Φ (Function.update τ (a, n a) s) x = Φ τ x := fun τ s x => by
    simp only [hΦ, hε, cloudEnergy_update_next]
  have hΦk : ∀ τ, Φ τ (τ (a, n a)) = log (∑ σ, exp (cloudEnergy ε (n + Pi.single a 1) τ σ)) -
      log (∑ σ, exp (cloudEnergy ε n τ σ)) := fun τ => by
    simp only [hΦ, cloudEnergy_add_single, hε]
  have hΦi : Integrable (fun τ => Φ τ (τ (a, n a))) P := by
    simp_rw [hΦk]
    exact (integrable_log_sum_exp_cloudEnergy hmeas P hint' _).sub
      (integrable_log_sum_exp_cloudEnergy hmeas P hint' _)
  simp_rw [← hΦk]
  exact integral_apply_coord_eq_integral_integral_infinitePi ν (a, n a) Φ hΦu hΦm hΦi

omit [DecidableEq Λ] in
include hg hint hM in
/-- **Mean value step for the cloud with independent marks.** If every source has a positive mean
at one end of the path (`α_a > 0` or `α_a + c_a > 0`, both nonnegative) and at every time in
`(0, 1)` the derivative of `s ↦ E log Z` is at most `B`, then `E log Z` at time `1` is at most
`E log Z` at time `0` plus `B`. (Any derivative bound, for instance the fresh-term form of
`hasDerivAt_integral_log_sum_exp_cloudEnergy_marks`, can be used.) -/
theorem integral_log_sum_exp_cloudEnergy_marks_le_of_derivative_le (h0 : ∀ a, 0 ≤ α a)
    (h1 : ∀ a, 0 ≤ α a + c a) (hpos : ∀ a, 0 < α a ∨ 0 < α a + c a) {B : ℝ}
    (hB : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt
      (fun s : ℝ => ∫ n, ∫ τ, log (∑ σ, exp (cloudEnergy
          (fun b j (τ : Λ × ℕ → T) => g b (τ (b, j))) n τ σ)) ∂Measure.infinitePi ν
        ∂Measure.pi fun a => poissonMeasure (α a + s * c a).toNNReal) d t ∧ d ≤ B) :
    ∫ n, ∫ τ, log (∑ σ, exp (cloudEnergy (fun b j (τ : Λ × ℕ → T) => g b (τ (b, j))) n τ σ))
        ∂Measure.infinitePi ν ∂Measure.pi (fun a => poissonMeasure (α a + 1 * c a).toNNReal) ≤
      ∫ n, ∫ τ, log (∑ σ, exp (cloudEnergy (fun b j (τ : Λ × ℕ → T) => g b (τ (b, j))) n τ σ))
        ∂Measure.infinitePi ν ∂Measure.pi (fun a => poissonMeasure (α a + 0 * c a).toNNReal) +
        B := by
  classical
  obtain ⟨hmeas, hint', hM'⟩ := measurable_and_integrable_marks_cloud_terms ν g hg hint hM
  refine integral_log_sum_exp_cloudEnergy_le_of_derivative_le hmeas (Measure.infinitePi ν) hint'
    hM' α c h0 h1 fun t ht => ?_
  have hp : ∀ a, 0 < α a + t * c a := fun a => by
    have e : α a + t * c a = (1 - t) * α a + t * (α a + c a) := by ring
    rw [e]
    rcases hpos a with h | h
    · have := mul_pos (sub_pos.2 ht.2) h
      have := mul_nonneg ht.1.le (h1 a)
      linarith
    · have := mul_pos ht.1 h
      have := mul_nonneg (sub_pos.2 ht.2).le (h0 a)
      linarith
  obtain ⟨d, hd, hdB⟩ := hB t ht
  have hD := hasDerivAt_integral_log_sum_exp_cloudEnergy (ε := fun b j τ => g b (τ (b, j)))
    hmeas (Measure.infinitePi ν) hint' hM' α c t hp
  have hu := hD.unique hd
  rw [hu]
  exact hdB

end Marks

end MeasureTheory
