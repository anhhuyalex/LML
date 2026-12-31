/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.BoundedReweighting
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AverageLipschitz
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPerturbation
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Topology.TietzeExtension

/-!
# Reweighting by square-integrable functions of Gaussian fields

`BoundedReweighting.lean` shows that the replica averages of a random measure, tilted by a bounded
function `A` of fresh Gaussian fields, are continuous functionals of the law of the overlap array.
This file removes the upper bound of `A`: a uniform bound for the second moments of `A` under the
field is enough. The weight is truncated at the level `c + n`; the normalized averages change by at
most a constant times `1 / (c + n)`, uniformly in the random measure.

The main example is the weight `cosh` of one new Ising spin in a Gaussian field.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Function Set

universe u u' v

namespace ProbabilityTheory

/-- **Truncation of the weight of normalized replica averages.** Let `W ω s ≥ c > 0` be a random
weight on a probability space `(S, G)` whose second moments in `ω` are at most `B` for every `s`. If
the weight is replaced by its minimum with `L ≥ c`, then the mean of the normalized average of
bounded functions `F ω` of `r` replicas changes by at most `M r (2 / c) B / L`. -/
private theorem norm_integral_normalized_average_sub_min_le {R S Ω : Type*} [Fintype R]
    [MeasurableSpace S] [MeasurableSpace Ω] {G : Measure S} [IsProbabilityMeasure G]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → S → ℝ} (hW : Measurable (uncurry W))
    {c L B M : ℝ} (hc : 0 < c) (hcL : c ≤ L) (hWc : ∀ ω s, c ≤ W ω s)
    (hWi : ∀ s, Integrable (fun ω => W ω s ^ 2) P) (hWB : ∀ s, ∫ ω, W ω s ^ 2 ∂P ≤ B)
    {F : Ω → (R → S) → ℝ} (hM : ∀ ω σ, |F ω σ| ≤ M)
    (hF : ∀ ω, AEStronglyMeasurable (F ω) (Measure.pi fun _ => G))
    (hX : Integrable (fun ω => (∫ s, W ω s ∂G)⁻¹ ^ Fintype.card R *
      ∫ σ, F ω σ * ∏ r, W ω (σ r) ∂(Measure.pi fun _ => G)) P)
    (hXL : Integrable (fun ω => (∫ s, min (W ω s) L ∂G)⁻¹ ^ Fintype.card R *
      ∫ σ, F ω σ * ∏ r, min (W ω (σ r)) L ∂(Measure.pi fun _ => G)) P) :
    ‖∫ ω, (∫ s, W ω s ∂G)⁻¹ ^ Fintype.card R *
          ∫ σ, F ω σ * ∏ r, W ω (σ r) ∂(Measure.pi fun _ => G) ∂P -
        ∫ ω, (∫ s, min (W ω s) L ∂G)⁻¹ ^ Fintype.card R *
          ∫ σ, F ω σ * ∏ r, min (W ω (σ r)) L ∂(Measure.pi fun _ => G) ∂P‖ ≤
      M * (Fintype.card R * (2 / c * B)) / L := by
  obtain ⟨h1, h2⟩ := integrable_prod_and_integral_le_of_integral_le (P := G) (Q := P)
    (H := fun x : S × Ω => W x.2 x.1 ^ 2)
    ((hW.comp measurable_swap).pow_const 2).aestronglyMeasurable
    (fun _ => sq_nonneg _) (ae_of_all _ hWi) (integrable_const B) (ae_of_all _ hWB)
  rw [integral_const, probReal_univ, one_smul] at h2
  have hL := hc.trans_le hcL
  have hM0 : 0 ≤ M := by
    have := nonempty_of_isProbabilityMeasure P
    have := nonempty_of_isProbabilityMeasure G
    exact (abs_nonneg _).trans (hM (Classical.arbitrary Ω) fun _ => Classical.arbitrary S)
  rw [← integral_sub hX hXL]
  refine (norm_integral_le_of_norm_le (h1.integral_prod_right.const_mul
    (M * (Fintype.card R * (2 / c)) / L)) (h1.prod_left_ae.mono fun ω h => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_sub_comm]
    exact abs_inv_pow_mul_integral_pi_min_sub_le ((memLp_two_iff_integrable_sq
      (hW.comp measurable_prodMk_left).aestronglyMeasurable).2 h) hc hcL (hWc ω) (hF ω) (hM ω)
  · rw [integral_const_mul, ← integral_prod_symm _ h1]
    calc _ ≤ M * (Fintype.card R * (2 / c)) / L * B := by gcongr
      _ = _ := by ring

variable {X O κ : Type*} [Finite κ]
  [MeasurableSpace κ]
  [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace O] [TopologicalSpace.MetrizableSpace O] [SecondCountableTopology O]
  [MeasurableSpace O] [BorelSpace O]

omit [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
  [TopologicalSpace.MetrizableSpace O] [SecondCountableTopology O] in
/-- The normalized replica averages are measurable in the random measure and the fields. -/
private theorem stronglyMeasurable_normalized_replicaAverage {R S D Ω : Type*} [Fintype R]
    [MeasurableSpace S] [MeasurableSpace D] [MeasurableSpace Ω] {obs : X → O}
    (hobs : Continuous obs) {A : (κ → ℝ) → ℝ} (hA : Continuous A)
    {F : (R → R → O) × (R → κ → ℝ) → ℝ} (hF : Measurable F) {q : S → S → X}
    (hq : Measurable (uncurry q)) {G : D → Measure S} [∀ d, IsProbabilityMeasure (G d)]
    (hG : Measurable G) {g : S × κ → Ω → ℝ} (hgm : Measurable (uncurry g)) :
    StronglyMeasurable fun p : D × Ω => (∫ s, A (fun i => g (s, i) p.2) ∂G p.1)⁻¹ ^ Fintype.card R *
      ∫ σ : R → S, F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) p.2) *
        ∏ r : R, A (fun i => g (σ r, i) p.2) ∂(Measure.pi fun _ => G p.1) := by
  obtain ⟨h1, h2⟩ := stronglyMeasurable_normalizer_replicaAverage
    (A := fun _ : Unit => A) (F := fun _ => F) hobs (hA.measurable.comp measurable_snd)
    (hF.comp measurable_snd) hq hG hgm
  exact ((h1.measurable.inv.pow_const _).mul h2.measurable).stronglyMeasurable.comp_measurable
    (g := fun p : D × Ω => (((), p.1), p.2)) (by fun_prop)

/-- **Reweighting with an unbounded weight.** This is
`exists_continuousMap_integral_tilted_pi_gaussian` for a weight `A ≥ c > 0` that is not bounded
from above. Instead, its second moments under the Gaussian field are bounded by a fixed constant
`B`. -/
theorem exists_continuousMap_integral_tilted_pi_gaussian_of_integral_sq_le {R : Type*} [Fintype R]
    {obs : X → O} (hobs : Continuous obs) {covK : X → κ → κ → ℝ}
    (hcovK : Continuous covK) {A : (κ → ℝ) → ℝ} (hA : Continuous A) {c : ℝ} (hc : 0 < c)
    (hAc : ∀ x, c ≤ A x) (B : ℝ)
    {F : (R → R → O) × (R → κ → ℝ) → ℝ} (hF : Continuous F) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p, |F p| ≤ M) :
    ∃ Ψ : C(ProbabilityMeasure (ℕ → ℕ → X), ℝ),
      ∀ (S : Type u) [MeasurableSpace S] (q : S → S → X), Measurable (uncurry q) →
        ∀ (D : Type v) [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
          (G : D → Measure S) [∀ d, IsProbabilityMeasure (G d)], Measurable G →
        ∀ (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (g : S × κ → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P →
        (∀ x, ∫ ω, g x ω ∂P = 0) →
        (∀ s s' i j, ∫ ω, g (s, i) ω * g (s', j) ω ∂P = covK (q s s') i j) →
        (∀ s, Integrable (fun ω => A (fun i => g (s, i) ω) ^ 2) P) →
        (∀ s, ∫ ω, A (fun i => g (s, i) ω) ^ 2 ∂P ≤ B) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → X),
          (Λ : Measure (ℕ → ℕ → X)) =
            (μ.bind fun d => Measure.infinitePi fun _ : ℕ => G d).map
              (fun σ l l' => q (σ l) (σ l')) →
          Ψ Λ = ∫ d, ∫ ω,
            (∫ s, A (fun i => g (s, i) ω) ∂G d)⁻¹ ^ Fintype.card R *
              ∫ σ : R → S, F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω) *
                ∏ r : R, A (fun i => g (σ r, i) ω) ∂(Measure.pi fun _ => G d) ∂P ∂μ := by
  -- the truncated weights
  let An : ℕ → (κ → ℝ) → ℝ := fun n y => min (A y) (c + n)
  have hAn (n : ℕ) : Continuous (An n) := hA.min continuous_const
  have hAnc (n : ℕ) (y) : c ≤ An n y := le_min (hAc y) (by linarith [n.cast_nonneg (α := ℝ)])
  have hA0 (y) : 0 < A y := hc.trans_le (hAc y)
  choose Ψn hΨn using fun n : ℕ => exists_continuousMap_integral_tilted_pi_gaussian.{u, u', v}
    (R := R) (Measure.dirac ()) hobs hcovK (A := fun _ => An n) (F := fun _ => F)
    ((hAn n).measurable.comp measurable_snd) (fun _ => hAn n) hc (fun _ => hAnc n)
    (fun _ y => min_le_right _ _) (hF.measurable.comp measurable_snd) (fun _ => hF) hM0 fun _ => hM
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℕ → X))
  obtain ⟨Ψ, hΨ⟩ := exists_continuousMap_forall_eq_of_dist_le Ψn
    (ε := fun n => M * (Fintype.card R * (2 / c * B)) / (c + n))
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))
  refine ⟨Ψ, fun S _ q hq D _ μ _ G _ hG Ω _ P g hgm hg hg0 hgK hAi hAB Λ hΛ =>
    hΨ _ _ fun n => ?_⟩
  have hP := hg.isProbabilityMeasure
  rw [hΨn n S q hq D μ G hG Ω P g hgm hg hg0 hgK Λ hΛ, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left ()).integral_map]
  -- the normalized averages, as functions of `(d, ω)`
  let X : ((κ → ℝ) → ℝ) → D × Ω → ℝ := fun A p =>
    (∫ s, A (fun i => g (s, i) p.2) ∂G p.1)⁻¹ ^ Fintype.card R *
      ∫ σ : R → S, F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) p.2) *
        ∏ r : R, A (fun i => g (σ r, i) p.2) ∂(Measure.pi fun _ => G p.1)
  have hXm {A : (κ → ℝ) → ℝ} (hA : Continuous A) : StronglyMeasurable (X A) :=
    stronglyMeasurable_normalized_replicaAverage hobs hA hF.measurable hq hG hgm
  have hXb (d : D) (ω : Ω) : ‖X A (d, ω)‖ ≤ M :=
    abs_inv_pow_mul_integral_pi_le (fun _ => (hA0 _).le) hM0 fun _ => hM _
  have hXnb (d : D) (ω : Ω) : ‖X (An n) (d, ω)‖ ≤ M :=
    abs_inv_pow_mul_integral_pi_le (fun _ => hc.le.trans (hAnc n _)) hM0 fun _ => hM _
  have hFm (ω : Ω) (d : D) : AEStronglyMeasurable (fun σ : R → S =>
      F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω)) (Measure.pi fun _ => G d) :=
    (hF.measurable.comp ((measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun r' =>
      hobs.measurable.comp (hq.comp (f := fun σ : R → S => (σ r, σ r')) (by fun_prop))).prodMk
        (by fun_prop))).aestronglyMeasurable
  have hXi {A : (κ → ℝ) → ℝ} (hA : Continuous A) (hb : ∀ d ω, ‖X A (d, ω)‖ ≤ M) (d : D) :
      Integrable (fun ω => X A (d, ω)) P :=
    .of_bound ((hXm hA).comp_measurable measurable_prodMk_left).aestronglyMeasurable M
      (ae_of_all _ (hb d))
  -- the comparison for one random measure
  have hd (d : D) : ‖∫ ω, X A (d, ω) ∂P - ∫ ω, X (An n) (d, ω) ∂P‖ ≤
      M * (Fintype.card R * (2 / c * B)) / (c + n) :=
    norm_integral_normalized_average_sub_min_le (W := fun ω s => A fun i => g (s, i) ω)
      (hA.measurable.comp (by fun_prop)) hc (by linarith [n.cast_nonneg (α := ℝ)])
      (fun _ _ => hAc _) hAi hAB (fun _ _ => hM _) (hFm · d) (hXi hA hXb d) (hXi (hAn n) hXnb d)
  have hI {A : (κ → ℝ) → ℝ} (hA : Continuous A) (hb : ∀ d ω, ‖X A (d, ω)‖ ≤ M) :
      Integrable (fun d => ∫ ω, X A (d, ω) ∂P) μ :=
    .of_bound (hXm hA).integral_prod_right'.aestronglyMeasurable M <| ae_of_all _ fun d => by
      simpa using norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ (hb d))
  rw [dist_eq_norm, ← integral_sub (hI hA hXb) (hI (hAn n) hXnb)]
  simpa using norm_integral_le_of_norm_le_const (ae_of_all μ hd)

end ProbabilityTheory
