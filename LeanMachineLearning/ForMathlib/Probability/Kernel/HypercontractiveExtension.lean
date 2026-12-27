/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Kernel.Invariance

/-!
# Norm bounds for a Markov kernel, from bounded functions to all functions

Let `μ` be a probability measure invariant under the Markov kernel `κ`. A bound
`‖∫ g dκ‖_q ≤ ‖g‖_p`, `p ≥ 1`, which holds for the measurable functions `g` with values in a compact
subinterval of `(0, ∞)`, holds for every function with values in a normed space. The proof applies
it to `min ‖f‖ n + 1 / (n + 1)` and passes to the limit with Fatou's lemma. This is the last step in
the proofs of hypercontractivity, which differentiate `‖P_t f‖_{q(t)}` and need `f` bounded and
bounded away from `0`.

## Main results

* `ProbabilityTheory.Kernel.Invariant.eLpNorm_integral_le_of_forall_mem_Icc`: the extension.

## References

* R. van Handel, *Probability in High Dimension*, proof of Theorem 8.9.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace ProbabilityTheory.Kernel

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {κ : Kernel α α} [IsMarkovKernel κ] {μ : Measure α} [IsProbabilityMeasure μ] {p q : ℝ≥0∞}

omit [IsProbabilityMeasure μ] in
/-- **Fatou's lemma for truncated averages.** If `φ` is almost everywhere integrable for the
kernel, the averages of `|φ|` are controlled by those of `min |φ| n + 1 / (n + 1)`. -/
private theorem eLpNorm_integral_abs_le_liminf {φ : α → ℝ} (hφ : StronglyMeasurable φ)
    (hint : ∀ᵐ x ∂μ, Integrable φ (κ x)) :
    eLpNorm (fun x ↦ ∫ y, |φ y| ∂κ x) q μ ≤
      atTop.liminf fun n : ℕ ↦
        eLpNorm (fun x ↦ ∫ y, (min |φ y| n + 1 / ((n : ℝ) + 1)) ∂κ x) q μ := by
  have hgm (n : ℕ) : StronglyMeasurable fun y ↦ min |φ y| n + 1 / ((n : ℝ) + 1) :=
    (hφ.norm.inf stronglyMeasurable_const).add stronglyMeasurable_const
  refine Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun n ↦ ((hgm n).integral_kernel).aestronglyMeasurable) _
    (hφ.norm.integral_kernel).aestronglyMeasurable ?_
  filter_upwards [hint] with x hx
  refine tendsto_integral_of_dominated_convergence (fun y ↦ |φ y| + 1)
    (fun n ↦ (hgm n).aestronglyMeasurable) (hx.abs.add (integrable_const 1))
    (fun n ↦ .of_forall fun y ↦ ?_) (.of_forall fun y ↦ ?_)
  · rw [Real.norm_of_nonneg (by positivity)]
    exact add_le_add (min_le_left _ _) (div_le_one_of_le₀ (by simp) (by positivity))
  · have h1 : Tendsto (fun n : ℕ ↦ min |φ y| n) atTop (𝓝 |φ y|) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |φ y|] with n hn
      exact (min_eq_left hn).symm
    simpa using h1.add tendsto_one_div_add_atTop_nhds_zero_nat

/-- **Norm bounds pass from bounded positive functions to all functions.** Let `μ` be invariant
under the Markov kernel `κ` and `p ≥ 1`. If `‖∫ g dκ‖_q ≤ ‖g‖_p` for every measurable `g` with
values in some `[m, M]`, `m > 0`, then `‖∫ f dκ‖_q ≤ ‖f‖_p` for every `f`. -/
theorem Invariant.eLpNorm_integral_le_of_forall_mem_Icc (hκ : κ.Invariant μ) (hp : 1 ≤ p)
    (h : ∀ (g : α → ℝ) (m M : ℝ), StronglyMeasurable g → 0 < m → (∀ x, g x ∈ Icc m M) →
      eLpNorm (fun x ↦ ∫ y, g y ∂κ x) q μ ≤ eLpNorm g p μ) (f : α → F) :
    eLpNorm (fun x ↦ ∫ y, f y ∂κ x) q μ ≤ eLpNorm f p μ := by
  by_cases hf : eLpNorm f p μ = ∞
  · simp [hf]
  have hmem {G : Type _} [NormedAddCommGroup G] {g : α → G} (hg : eLpNorm g p μ < ∞) :
      MemLp g p μ := (memLp_iff_eLpNorm_of_ne_zero (one_pos.trans_le hp).ne').2 hg
  have hfp : MemLp f p μ := hmem (lt_top_iff_ne_top.2 hf)
  obtain ⟨φ, hφ, hfφ⟩ := hfp.aestronglyMeasurable.norm
  have hφp : eLpNorm φ p μ = eLpNorm f p μ := by
    rw [← eLpNorm_congr_ae hfφ, eLpNorm_norm f hfp.aestronglyMeasurable]
  have hφ1 : Integrable φ μ := (hfp.norm.integrable hp).congr hfφ
  have hae : ∀ᵐ x ∂μ, ∀ᵐ y ∂κ x, ‖f y‖ = φ y :=
    Measure.ae_ae_of_ae_bind κ.aemeasurable (by rwa [hκ.def])
  have hint : ∀ᵐ x ∂μ, Integrable φ (κ x) :=
    Measure.ae_integrable_of_integrable_comp (by rwa [hκ.def])
  have hFm : AEStronglyMeasurable (fun x ↦ ∫ y, f y ∂κ x) μ :=
    (hmem ((hκ.eLpNorm_integral_le_eLpNorm hp).trans_lt
      (lt_top_iff_ne_top.2 hf))).aestronglyMeasurable
  set g : ℕ → α → ℝ := fun n y ↦ min |φ y| n + 1 / ((n : ℝ) + 1) with hg
  have hgm (n : ℕ) : StronglyMeasurable (g n) :=
    (hφ.norm.inf stronglyMeasurable_const).add stronglyMeasurable_const
  have hn (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hbound (n : ℕ) : eLpNorm (fun x ↦ ∫ y, g n y ∂κ x) q μ ≤
      eLpNorm f p μ + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    refine (h (g n) _ (n + 1 / ((n : ℝ) + 1)) (hgm n) (hn n) fun y ↦ ⟨?_, ?_⟩).trans ?_
    iterate 2 simp [hg]
    · refine (eLpNorm_add_le (f := fun y ↦ min |φ y| n) hp).trans (add_le_add ?_ ?_)
      · rw [← hφp]
        refine eLpNorm_mono_ae (hφ.norm.inf stronglyMeasurable_const).aestronglyMeasurable
          (.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact min_le_left _ _
      · rw [eLpNorm_const _ (one_pos.trans_le hp).ne' (IsProbabilityMeasure.ne_zero μ),
          Real.eNorm_of_nonneg (hn n).le]
        simp
  calc eLpNorm (fun x ↦ ∫ y, f y ∂κ x) q μ
      ≤ eLpNorm (fun x ↦ ∫ y, |φ y| ∂κ x) q μ := by
        refine eLpNorm_mono_ae hFm ?_
        filter_upwards [hae] with x hx
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
        filter_upwards [hx] with y hy
        rw [← hy, abs_norm]
    _ ≤ atTop.liminf fun n ↦ eLpNorm (fun x ↦ ∫ y, g n y ∂κ x) q μ :=
        eLpNorm_integral_abs_le_liminf hφ hint
    _ ≤ atTop.liminf fun n : ℕ ↦ eLpNorm f p μ + ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
        liminf_le_liminf (.of_forall hbound)
    _ = eLpNorm f p μ := by
        refine Tendsto.liminf_eq ?_
        simpa using tendsto_const_nhds.add
          (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)

end ProbabilityTheory.Kernel
