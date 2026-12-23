/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.BoundedReweighting
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AverageLipschitz
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPerturbation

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

variable {X O κ : Type*} [Finite κ]
  [MeasurableSpace κ]
  [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace O] [TopologicalSpace.MetrizableSpace O] [SecondCountableTopology O]
  [MeasurableSpace O] [BorelSpace O]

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
  have hCn (n : ℕ) : 0 < c + n := by positivity
  let An : ℕ → (κ → ℝ) → ℝ := fun n y => min (A y) (c + n)
  have hAn (n : ℕ) : Continuous (An n) := hA.min continuous_const
  have hAnc (n : ℕ) (y) : c ≤ An n y := le_min (hAc y) (by linarith [n.cast_nonneg (α := ℝ)])
  have hA0 (y) : 0 < A y := hc.trans_le (hAc y)
  choose Ψn hΨn using fun n : ℕ => exists_continuousMap_integral_tilted_pi_gaussian.{u, u', v}
    (R := R) hobs hcovK (hAn n) hc (hAnc n) (fun y => min_le_right _ _) hF hM0 hM
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℕ → X))
  obtain ⟨Ψ, hΨ⟩ := exists_continuousMap_forall_eq_of_dist_le Ψn
    (ε := fun n => M * (Fintype.card R * (2 / c * B)) / (c + n))
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))
  refine ⟨Ψ, fun S _ q hq D _ μ _ G _ hG Ω _ P g hgm hg hg0 hgK hAi hAB Λ hΛ =>
    hΨ _ _ fun n => ?_⟩
  have hP := hg.isProbabilityMeasure
  rw [hΨn n S q hq D μ G hG Ω P g hgm hg hg0 hgK Λ hΛ]
  -- the normalized averages, as functions of `(d, ω)`
  let X : ((κ → ℝ) → ℝ) → D × Ω → ℝ := fun A p =>
    (∫ s, A (fun i => g (s, i) p.2) ∂G p.1)⁻¹ ^ Fintype.card R *
      ∫ σ : R → S, F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) p.2) *
        ∏ r : R, A (fun i => g (σ r, i) p.2) ∂(Measure.pi fun _ => G p.1)
  have hXm {A : (κ → ℝ) → ℝ} (hA : Continuous A) : StronglyMeasurable (X A) := by
    obtain ⟨h1, h2⟩ := stronglyMeasurable_normalizer_replicaAverage hobs hA hF hq hG hgm
    exact ((h1.measurable.inv.pow_const _).mul h2.measurable).stronglyMeasurable
  have hgs : Measurable fun x : Ω × S => fun i => g (x.2, i) x.1 := measurable_pi_iff.2 fun i =>
    hgm.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
  have hsq (d : D) := integrable_prod_and_integral_le_of_integral_le (P := G d) (Q := P)
    (H := fun x : S × Ω => A (fun i => g (x.1, i) x.2) ^ 2)
    ((hA.measurable.comp (hgs.comp measurable_swap)).pow_const 2).aestronglyMeasurable
    (fun _ => sq_nonneg _) (ae_of_all _ hAi) (integrable_const B) (ae_of_all _ hAB)
  have hgd (ω : Ω) : Measurable fun s => fun i => g (s, i) ω :=
    hgs.comp (measurable_const.prodMk measurable_id)
  have hXb (d : D) (ω : Ω) : ‖X A (d, ω)‖ ≤ M :=
    abs_inv_pow_mul_integral_pi_le (fun _ => (hA0 _).le) hM0 fun _ => hM _
  have hXnb (d : D) (ω : Ω) : ‖X (An n) (d, ω)‖ ≤ M :=
    abs_inv_pow_mul_integral_pi_le (fun _ => hc.le.trans (hAnc n _)) hM0 fun _ => hM _
  have hFm (ω : Ω) (d : D) : AEStronglyMeasurable (fun σ : R → S =>
      F (fun r r' => obs (q (σ r) (σ r')), fun r i => g (σ r, i) ω)) (Measure.pi fun _ => G d) := by
    refine (hF.measurable.comp ((measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun r' =>
      hobs.measurable.comp (hq.comp (f := fun σ : R → S => (σ r, σ r')) (by fun_prop))).prodMk
        (measurable_pi_iff.2 fun r => (hgd ω).comp (measurable_pi_apply r)))).aestronglyMeasurable
  -- the comparison for one random measure
  have hd (d : D) : ‖∫ ω, X A (d, ω) ∂P - ∫ ω, X (An n) (d, ω) ∂P‖ ≤
      M * (Fintype.card R * (2 / c * B)) / (c + n) := by
    have hm {A : (κ → ℝ) → ℝ} (hA : Continuous A) :
        AEStronglyMeasurable (fun ω => X A (d, ω)) P :=
      ((hXm hA).comp_measurable measurable_prodMk_left).aestronglyMeasurable
    rw [← integral_sub (.of_bound (hm hA) M (ae_of_all _ (hXb d))) (.of_bound (hm (hAn n)) M
      (ae_of_all _ (hXnb d)))]
    refine (norm_integral_le_of_norm_le ((hsq d).1.integral_prod_right.const_mul
      (M * (Fintype.card R * (2 / c)) / (c + n))) ((hsq d).1.prod_left_ae.mono fun ω h => ?_)).trans
        ?_
    · rw [Real.norm_eq_abs, abs_sub_comm]
      exact abs_inv_pow_mul_integral_pi_min_sub_le ((memLp_two_iff_integrable_sq
        (hA.measurable.comp (hgd ω)).aestronglyMeasurable).2 h) hc
          (by linarith [n.cast_nonneg (α := ℝ)]) (fun _ => hAc _) (hFm ω d) fun _ => hM _
    · rw [integral_const_mul, ← integral_prod_symm _ (hsq d).1]
      have hs := (hsq d).2
      rw [integral_const, probReal_univ, one_smul] at hs
      have := hCn n
      calc _ ≤ M * (Fintype.card R * (2 / c)) / (c + n) * B := by gcongr
        _ = _ := by ring
  have hI {A : (κ → ℝ) → ℝ} (hA : Continuous A) (hb : ∀ d ω, ‖X A (d, ω)‖ ≤ M) :
      Integrable (fun d => ∫ ω, X A (d, ω) ∂P) μ :=
    .of_bound (hXm hA).integral_prod_right'.aestronglyMeasurable M <| ae_of_all _ fun d => by
      simpa using norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ (hb d))
  rw [dist_eq_norm]
  change ‖∫ d, ∫ ω, X A (d, ω) ∂P ∂μ - ∫ d, ∫ ω, X (An n) (d, ω) ∂P ∂μ‖ ≤ _
  rw [← integral_sub (hI hA hXb) (hI (hAn n) hXnb)]
  simpa using norm_integral_le_of_norm_le_const (ae_of_all μ hd)

end ProbabilityTheory
