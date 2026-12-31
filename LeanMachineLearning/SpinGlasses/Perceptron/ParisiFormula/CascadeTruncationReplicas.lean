/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedDominatedConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeasurePreservingSymmetry
import LeanMachineLearning.ForMathlib.Probability.Gibbs.Gaussian.IntegrationByPartsCountable
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FullTreeLeafWeights
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.TiltedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FullTreeDisorder
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FiniteReplicaTilted

/-!
# Convergence of the finite-leaf replica averages to the full cascade

As the finite leaf set `L ⊆ Fin r → ℕ` increases to the whole tree, the expected Gibbs average of a
bounded observable `Φ` of finitely many replicas of the finite-leaf enriched model converges to its
value for the full cascade:

* `SpinGlasses.integral_pi_enrichedGibbs_eq_integral_tsum`: on the disorder space of the full tree,
  the average for `L` is a series over all configurations and leaves with truncated weights;
* `SpinGlasses.tendsto_integral_gibbs_replica_truncatedCascadeWeight` for fixed cascade weights;
* `SpinGlasses.tendsto_cascade_integral_gibbs_replica` for the average over the cascade and over a
  Poisson number of patterns.

They cover the integrand of the derivative in the field path, the law of the tree overlap, and all
finite-replica observables of the joint overlap array `(R, T)`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1–5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

variable {r N : ℕ}
  {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]

/-- **A finite-leaf Gibbs average on the disorder space of the full tree**: it is the series over
all configurations and leaves in which the cascade weights are truncated to `L` and normalized. -/
theorem integral_pi_enrichedGibbs_eq_integral_tsum
    {J : Type*} [Fintype J]
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ))
    {m₀ : (Fin N → ℤˣ) → ℝ} (hm₀ : ∀ σ, 0 < m₀ σ) (h : Fin (r + 1) → ℝ) (b u : ℕ × ℕ → ℝ) (n : ℕ)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (Φ : (J → (Fin N → ℤˣ) × (Fin r → ℕ)) → ℝ)
    {L : Finset (Fin r → ℕ)} (hL : L.Nonempty) :
    ∫ ω, ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.val))
        ∂(Measure.pi fun _ : J => enrichedGibbs[N, f, configWeight[m₀, L, u_c], h, b, u, n, ω])
        ∂enrichedLaw[N, L, ρ] =
    ∫ ω, ∑' τ : J → (Fin N → ℤˣ) × (Fin r → ℕ),
        (∏ j : J, if τ j ∈ (Finset.univ ×ˢ L) then
            cascadeWeight(r, u_c; (τ j).2) * Real.exp (fullLeafEnergy f m₀ h b u n ω (τ j)) /
              ∑ x ∈ Finset.univ ×ˢ L,
                cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f m₀ h b u n ω x)
            else 0) * Φ τ ∂fullEnrichedLaw[r, N, ρ] := by
  have hLne : Nonempty L := Finset.nonempty_coe_sort.2 hL
  have hS : 0 < ∑ β ∈ L, cascadeWeight(r, u_c; β) := Finset.sum_pos (fun β _ => hpos β) hL
  have hmp := measurePreserving_restrictDisorder_prod (N := N) L patternSeqLaw[ρ]
  have hmeas := (measurable_integral_pi_count_tilted (R := J) (measurable_enrichedEnergy_uncurry
    (N := N) hf (measurable_configWeight m₀ L) h b u) (Θ := fun _ (τ : J → _ × L) =>
      Φ fun j => ((τ j).1, (τ j).2.val)) fun _ => measurable_const).comp
    (measurable_prodMk_left (x := u_c) |>.comp (measurable_prodMk_left (x := n)))
  refine (hmp.integral_comp_of_aestronglyMeasurable hmeas.aestronglyMeasurable).symm.trans
    (integral_congr_ae (ae_of_all _ fun ω => ?_))
  refine integral_pi_count_tilted_comp_eq_tsum (e := fun x : (Fin N → ℤˣ) × L => (x.1, x.2.val))
    (g := fun x => cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f m₀ h b u n ω x))
    (Function.injective_id.prodMap Subtype.val_injective) (fun a => ?_) hS.ne' (fun x => ?_) Φ
  · simp [Prod.ext_iff]
  · refine (congrArg _ (exp_enrichedEnergy_restrict f h b u n ω x (hm₀ _)
      (truncatedCascadeWeight_pos hpos x.2))).trans ?_
    rw [truncatedCascadeWeight_of_pos hS, ← mul_assoc, mul_div_cancel₀ _ hS.ne']

/-- **Convergence of expected Gibbs averages of any bounded observable `Φ` of `J` replicas**
for fixed cascade weights `u_c` and fixed pattern count `n`, as `L → atTop` in `Finset (Fin r → ℕ)`.
-/
theorem tendsto_integral_gibbs_replica_truncatedCascadeWeight
    {J : Type*} [Fintype J]
    (hN : N ≠ 0) {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0}
    (hC : ∀ σ y, |f σ y| ≤ C) {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K) (n : ℕ)
    {u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞} (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u_c; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u_c; α)) 1)
    {Φ : (J → (Fin N → ℤˣ) × (Fin r → ℕ)) → ℝ} {M : ℝ} (hΦ : ∀ τ, |Φ τ| ≤ M) :
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ ω, ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.val))
          ∂(Measure.pi fun _ : J =>
              enrichedGibbs[N, f, configWeight[m₀, L, u_c], h, b, u, n, ω])
          ∂enrichedLaw[N, L, ρ])
      atTop (𝓝 (∫ ω, ∑' τ : J → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : J, cascadeWeight(r, u_c; (τ j).2) *
              Real.exp (fullLeafEnergy f m₀ h b u n ω (τ j)) /
            ∑' x, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f m₀ h b u n ω x)) *
            Φ τ ∂fullEnrichedLaw[r, N, ρ])) := by
  have hsumm := (Measure.quasiMeasurePreserving_fst (ν := patternSeqLaw[ρ])).ae
    (ae_forall_summable_mul_exp_fullLeafEnergy hN (fun σ y => (le_abs_self _).trans (hC σ y)) hm₀ h0
      hm
      hb hb0 hu (fun α => (hpos α).le) hsum.summable)
  have hlim := tendsto_integral_truncated_replica_average_of_abs_le (P := fullEnrichedLaw[r, N, ρ])
    (J := J) (w := fun x ω => cascadeWeight(r, u_c; x.2) * Real.exp
      (fullLeafEnergy f m₀ h b u n ω x))
    (fun x ω => mul_pos (hpos _) (Real.exp_pos _))
    (fun x => (measurable_const.mul (Real.measurable_exp.comp
      (measurable_fullLeafEnergy hf m₀ h b u n x))).aemeasurable)
    (hsumm.mono fun ω hω => hω n ω.2) hΦ
  have hprod : Tendsto (fun L : Finset (Fin r → ℕ) => (Finset.univ : Finset (Fin N → ℤˣ)) ×ˢ L)
      atTop atTop := tendsto_atTop.2 fun A => by
    filter_upwards [eventually_ge_atTop (A.image Prod.snd)] with L hL x hx
    exact Finset.mem_product.2 ⟨Finset.mem_univ _, hL (Finset.mem_image_of_mem _ hx)⟩
  refine (hlim.comp hprod).congr' ?_
  filter_upwards [eventually_finset_mem_atTop (fun _ : Fin r => (0 : ℕ))] with L hL
  exact (integral_pi_enrichedGibbs_eq_integral_tsum hf hm₀.1 h b u n hpos Φ ⟨fun _ => 0, hL⟩).symm

/-- **Convergence of cascade-averaged Poisson-mean Gibbs replica averages** as `L → atTop` in
`Finset (Fin r → ℕ)`. This covers simultaneously:
- the `h`-derivative (`J = Fin 2`, `Φ(τ) = (σ⁰ · σ¹) λ(γ⁰ ∧ γ¹)`),
- the tree-overlap law (`J = Fin 2`, `Φ(τ) = 1{γ⁰ ∧ γ¹ ≥ k}`),
- any finite-replica observable in the joint overlap array `(R, T)`. -/
theorem tendsto_cascade_integral_gibbs_replica
    {J : Type*} [Fintype J]
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r))
    {f : (Fin N → ℤˣ) → 𝒳 → ℝ} (hf : ∀ σ, Measurable (f σ)) {C : ℝ≥0} (hC : ∀ σ y, |f σ y| ≤ C)
    {m₀ : (Fin N → ℤˣ) → ℝ}
    (hm₀ : (∀ σ, 0 < m₀ σ) ∧ ∑ σ, m₀ σ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ)
    {Φ : (J → (Fin N → ℤˣ) × (Fin r → ℕ)) → ℝ} {M : ℝ} (hΦ : ∀ τ, |Φ τ| ≤ M) :
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ u_c, ∫ n : ℕ, ∫ ω, ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.val))
          ∂(Measure.pi fun _ : J =>
              enrichedGibbs[N, f, configWeight[m₀, L, u_c], h, b, u, n, ω])
          ∂enrichedLaw[N, L, ρ]
          ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ))
      atTop (𝓝 (∫ u_c, ∫ n : ℕ, ∫ ω, ∑' τ : J → (Fin N → ℤˣ) × (Fin r → ℕ),
          (∏ j : J, (cascadeWeight(r, u_c; (τ j).2) * Real.exp
    (fullLeafEnergy f m₀ h b u n ω (τ j))) /
            ∑' x, cascadeWeight(r, u_c; x.2) * Real.exp (fullLeafEnergy f m₀ h b u n ω x)) * Φ τ
        ∂fullEnrichedLaw[r, N, ρ] ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ))) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hΦ fun _ => (fun _ => 1, fun _ => 0))
  refine tendsto_integral_integral_of_dominated_convergence
    (F := fun L p => ∫ ω, ∫ τ : J → (Fin N → ℤˣ) × L, Φ (fun j => ((τ j).1, (τ j).2.val))
      ∂(Measure.pi fun _ : J =>
        enrichedGibbs[N, f, configWeight[m₀, L, p.1], h, b, u, p.2, ω]) ∂enrichedLaw[N, L, ρ])
    (f := fun p => ∫ ω, ∑' τ : J → (Fin N → ℤˣ) × (Fin r → ℕ),
      (∏ j : J, (cascadeWeight(r, p.1; (τ j).2) * Real.exp (fullLeafEnergy f m₀ h b u p.2 ω (τ j)))
        /
        ∑' x, cascadeWeight(r, p.1; x.2) * Real.exp (fullLeafEnergy f m₀ h b u p.2 ω x)) * Φ τ
      ∂fullEnrichedLaw[r, N, ρ])
    (fun _ => M) (.of_forall fun L => (stronglyMeasurable_integral_pi_enrichedGibbs_uncurry hf
      (measurable_configWeight m₀ L) h b u _).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · filter_upwards [eventually_finset_mem_atTop (fun _ : Fin r => (0 : ℕ))] with L hL
    have : Nonempty L := ⟨⟨fun _ => 0, hL⟩⟩
    exact ae_of_all _ fun p => norm_integral_le_of_forall_norm_le hM0 fun ω =>
      abs_integral_pi_count_tilted_le _ fun τ => hΦ _
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_cascadeLaw_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono)] with p ⟨hpos, hsum⟩
    exact tendsto_integral_gibbs_replica_truncatedCascadeWeight hN hf hC hm₀ h0 hm hb hb0 hu p.2
      hpos hsum hΦ

end SpinGlasses
