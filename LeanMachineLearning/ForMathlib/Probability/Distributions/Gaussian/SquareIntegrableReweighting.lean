/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.BoundedReweighting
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
  have hdiff (n : ℕ) (y) : |An n y - A y| ≤ A y ^ 2 / (c + n) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (min_le_left _ _)), le_div_iff₀ (hCn n)]
    rcases le_total (A y) (c + n) with h | h
    · simp only [An, min_eq_left h, sub_self, zero_mul]; positivity
    · simp only [An, min_eq_right h]
      nlinarith [hCn n, hA0 y]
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
  have hsq (d : D) : Integrable (fun x : Ω × S => A (fun i => g (x.2, i) x.1) ^ 2)
        (P.prod (G d)) ∧ ∫ x, A (fun i => g (x.2, i) x.1) ^ 2 ∂(P.prod (G d)) ≤ B := by
    have hi : Integrable (fun x : Ω × S => A (fun i => g (x.2, i) x.1) ^ 2) (P.prod (G d)) := by
      refine (integrable_prod_iff' ((hA.measurable.comp hgs).pow_const 2).aestronglyMeasurable).2
        ⟨ae_of_all _ hAi, .of_bound (StronglyMeasurable.integral_prod_left'
          (((hA.measurable.comp hgs).pow_const 2).norm.stronglyMeasurable)).aestronglyMeasurable B
            (ae_of_all _ fun s => ?_)⟩
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simpa using hAB s
    refine ⟨hi, ?_⟩
    rw [integral_prod_symm _ hi]
    exact (integral_mono hi.integral_prod_right (integrable_const B) hAB).trans_eq (by simp)
  have hgd (ω : Ω) : Measurable fun s => fun i => g (s, i) ω :=
    hgs.comp (measurable_const.prodMk measurable_id)
  have hae (d : D) : ∀ᵐ ω ∂P, Integrable (fun s => A (fun i => g (s, i) ω)) (G d) ∧
      Integrable (fun s => A (fun i => g (s, i) ω) ^ 2) (G d) :=
    (hsq d).1.prod_right_ae.mono fun ω h => ⟨((memLp_two_iff_integrable_sq
      (hA.measurable.comp (hgd ω)).aestronglyMeasurable).2 h).integrable one_le_two, h⟩
  have hAni (d : D) (ω : Ω) : Integrable (fun s => An n (fun i => g (s, i) ω)) (G d) :=
    .of_bound ((hAn n).measurable.comp (hgd ω)).aestronglyMeasurable (c + n) <|
      ae_of_all _ fun s => by
        rw [Real.norm_of_nonneg (hc.le.trans (hAnc n _))]; exact min_le_right _ _
  have hpos {w : (κ → ℝ) → ℝ} (hw : ∀ y, c ≤ w y) {d : D} {ω : Ω}
      (hi : Integrable (fun s => w (fun i => g (s, i) ω)) (G d)) :
      c ≤ ∫ s, w (fun i => g (s, i) ω) ∂G d := by
    simpa using integral_mono (integrable_const c) hi fun s => hw _
  have hXb (d : D) : ∀ᵐ ω ∂P, ‖X A (d, ω)‖ ≤ M := (hae d).mono fun ω h =>
    abs_inv_pow_mul_integral_pi_le h.1 (fun _ => (hA0 _).le) (hc.trans_le (hpos hAc h.1))
      fun _ => hM _
  have hXnb (d : D) (ω : Ω) : ‖X (An n) (d, ω)‖ ≤ M :=
    abs_inv_pow_mul_integral_pi_le (hAni d ω) (fun _ => hc.le.trans (hAnc n _))
      (hc.trans_le (hpos (hAnc n) (hAni d ω))) fun _ => hM _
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
    rw [← integral_sub (.of_bound (hm hA) M (hXb d)) (.of_bound (hm (hAn n)) M
      (ae_of_all _ (hXnb d)))]
    refine (norm_integral_le_of_norm_le ((hsq d).1.integral_prod_left.const_mul
      (M * (Fintype.card R * (2 / c)) / (c + n))) ((hae d).mono fun ω h => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_sub_comm]
      refine (abs_inv_pow_mul_integral_pi_sub_le (hAni d ω) h.1 (fun _ => hc.le.trans (hAnc n _))
        (fun _ => (hA0 _).le) (hc.trans_le (hpos (hAnc n) (hAni d ω)))
        (hc.trans_le (hpos hAc h.1)) (hFm ω d) fun _ => hM _).trans ?_
      have h1 : ∫ s, |An n (fun i => g (s, i) ω) - A (fun i => g (s, i) ω)| ∂G d ≤
          (∫ s, A (fun i => g (s, i) ω) ^ 2 ∂G d) / (c + n) := by
        rw [← integral_div]
        exact integral_mono ((hAni d ω).sub h.1).abs (h.2.div_const _) fun s => hdiff n _
      have h2 := hpos hAc h.1
      have h3 : 0 ≤ ∫ s, |An n (fun i => g (s, i) ω) - A (fun i => g (s, i) ω)| ∂G d :=
        integral_nonneg fun _ => abs_nonneg _
      calc _ ≤ M * (Fintype.card R * (2 * ((∫ s, A (fun i => g (s, i) ω) ^ 2 ∂G d) / (c + n)) /
            c)) := by gcongr
        _ = _ := by ring
    · rw [integral_const_mul, ← integral_prod _ (hsq d).1]
      have hs := (hsq d).2
      have := hCn n
      calc _ ≤ M * (Fintype.card R * (2 / c)) / (c + n) * B := by gcongr
        _ = _ := by ring
  have hI {A : (κ → ℝ) → ℝ} (hA : Continuous A) (hb : ∀ d, ∀ᵐ ω ∂P, ‖X A (d, ω)‖ ≤ M) :
      Integrable (fun d => ∫ ω, X A (d, ω) ∂P) μ :=
    .of_bound (hXm hA).integral_prod_right'.aestronglyMeasurable M <| ae_of_all _ fun d => by
      simpa using norm_integral_le_of_norm_le_const (hb d)
  rw [dist_eq_norm]
  change ‖∫ d, ∫ ω, X A (d, ω) ∂P ∂μ - ∫ d, ∫ ω, X (An n) (d, ω) ∂P ∂μ‖ ≤ _
  rw [← integral_sub (hI hA hXb) (hI (hAn n) fun d => ae_of_all _ (hXnb d))]
  simpa using norm_integral_le_of_norm_le_const (ae_of_all μ hd)

end ProbabilityTheory
