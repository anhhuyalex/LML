/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedConfinedContinuity
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedProductError
import TauCeti.MeasureTheory.Measure.Tilted

/-!
# The derivative in a sum rule for confined energies

This file applies `LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedProductError` to the
Gibbs measures of energies `e t ω` which are confined up to a random linear term. The observables
`S₁₂` and `S₁₁` are bounded, and the overlaps `R₁₂` and `R₁₁` grow at most quadratically. The
integrability hypotheses then hold, and the derivative is continuous in the parameter `t` of the
energy and in the slopes.

## Main results

* `ProbabilityTheory.continuousOn_integral_sum_rule`: continuity of the derivative.
* `ProbabilityTheory.abs_integral_sum_rule_sub_product_le_of_confining`: the product error.
-/

@[expose] public section

open MeasureTheory Function Set

namespace ProbabilityTheory

variable {Ω E T : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure] {P : Measure Ω} {κ C B : ℝ} {S : Ω → ℝ} {s : Set T}
  {e : T → Ω → E → ℝ} {S₁₂ : T → Ω → E × E → ℝ} {S₁₁ : T → Ω → E → ℝ} {R₁₂ : E × E → ℝ}
  {R₁₁ : E → ℝ}

/-- The observables of the sum rule grow at most quadratically. -/
private theorem abs_mul_le_of_abs_le {F : Type*} [NormedAddCommGroup F] {f g : F → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ (1 + ‖x‖) ^ 2) (x : F) :
    ‖f x * g x‖ ≤ B * (1 + ‖x‖) ^ 2 ∧ ‖f x‖ ≤ B * (1 + ‖x‖) ^ 2 ∧ ‖g x‖ ≤ 1 * (1 + ‖x‖) ^ 2 := by
  have h1 : 1 ≤ (1 + ‖x‖) ^ 2 := one_le_pow₀ (by linarith only [norm_nonneg x])
  refine ⟨?_, (hf x).trans (le_mul_of_one_le_right hB h1), (hg x).trans_eq (one_mul _).symm⟩
  rw [norm_mul]
  exact mul_le_mul (hf x) (hg x) (abs_nonneg _) hB

/-- The six averages of the sum rule are finite. -/
private theorem integrable_sum_rule (hκ : 0 < κ) (hC : 0 ≤ C) (hS1 : ∀ ω, 1 ≤ S ω)
    (hSm : Integrable (fun ω => S ω ^ 2) P) (he : ∀ t ∈ s, Measurable (uncurry (e t)))
    (hconf : ∀ t ∈ s, ∀ ω x, e t ω x ≤ C * S ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hlow : ∀ t ∈ s, ∀ ω x, ‖x‖ ≤ 1 → -(C * S ω) ≤ e t ω x) (hB : 0 ≤ B)
    (hS₁₂ : ∀ t ∈ s, Measurable (uncurry (S₁₂ t))) (hS₁₂B : ∀ t ω z, |S₁₂ t ω z| ≤ B)
    (hS₁₁ : ∀ t ∈ s, Measurable (uncurry (S₁₁ t))) (hS₁₁B : ∀ t ω x, |S₁₁ t ω x| ≤ B)
    (hR₁₂ : Measurable R₁₂) (hR₁₂B : ∀ z, |R₁₂ z| ≤ (1 + ‖z‖) ^ 2)
    (hR₁₁ : Measurable R₁₁) (hR₁₁B : ∀ x, |R₁₁ x| ≤ (1 + ‖x‖) ^ 2) {t : T} (ht : t ∈ s)
    {G : Ω → Measure E} (hG : ∀ ω, G ω = μ.tilted (e t ω)) :
    ((∀ ω, Integrable (fun z => S₁₂ t ω z * R₁₂ z) ((G ω).prod (G ω))) ∧
      Integrable (fun ω => ∫ z, S₁₂ t ω z * R₁₂ z ∂(G ω).prod (G ω)) P) ∧
    ((∀ ω, Integrable (S₁₂ t ω) ((G ω).prod (G ω))) ∧
      Integrable (fun ω => ∫ z, S₁₂ t ω z ∂(G ω).prod (G ω)) P) ∧
    ((∀ ω, Integrable R₁₂ ((G ω).prod (G ω))) ∧
      Integrable (fun ω => ∫ z, R₁₂ z ∂(G ω).prod (G ω)) P) ∧
    ((∀ ω, Integrable (fun x => S₁₁ t ω x * R₁₁ x) (G ω)) ∧
      Integrable (fun ω => ∫ x, S₁₁ t ω x * R₁₁ x ∂G ω) P) ∧
    ((∀ ω, Integrable (S₁₁ t ω) (G ω)) ∧ Integrable (fun ω => ∫ x, S₁₁ t ω x ∂G ω) P) ∧
    ((∀ ω, Integrable R₁₁ (G ω)) ∧ Integrable (fun ω => ∫ x, R₁₁ x ∂G ω) P) := by
  simp only [hG]
  have m₁₂ : Measurable fun p : Ω × E × E => R₁₂ p.2 := hR₁₂.comp measurable_snd
  have m₁₁ : Measurable fun p : Ω × E => R₁₁ p.2 := hR₁₁.comp measurable_snd
  have b₂ (ω) := abs_mul_le_of_abs_le hB (hS₁₂B t ω) hR₁₂B
  have b₁ (ω) := abs_mul_le_of_abs_le hB (hS₁₁B t ω) hR₁₁B
  have I₂ {L : ℝ} {Y : Ω → E × E → ℝ} (hY : Measurable (uncurry Y))
      (hYL : ∀ ω z, ‖Y ω z‖ ≤ L * (1 + ‖z‖) ^ 2) :=
    integrable_integral_prod_tilted_of_confining (μ := μ) hκ hC hS1 hSm (he t ht) (hconf t ht)
      (hlow t ht) hY.stronglyMeasurable hYL
  have I₁ {L : ℝ} {Y : Ω → E → ℝ} (hY : Measurable (uncurry Y))
      (hYL : ∀ ω x, ‖Y ω x‖ ≤ L * (1 + ‖x‖) ^ 2) :
      (∀ ω, Integrable (Y ω) (μ.tilted (e t ω))) ∧
        Integrable (fun ω => ∫ x, Y ω x ∂μ.tilted (e t ω)) P :=
    ⟨fun ω => integrable_tilted_of_confining hκ (he t ht).of_uncurry_left (hconf t ht ω)
      hY.of_uncurry_left.aestronglyMeasurable (hYL ω),
      integrable_integral_tilted_of_confining hκ hC hS1 hSm (he t ht) (hconf t ht) (hlow t ht)
        hY.stronglyMeasurable hYL⟩
  exact ⟨I₂ ((hS₁₂ t ht).mul m₁₂) fun ω z => (b₂ ω z).1, I₂ (hS₁₂ t ht) fun ω z => (b₂ ω z).2.1,
    I₂ m₁₂ fun ω z => (b₂ ω z).2.2, I₁ ((hS₁₁ t ht).mul m₁₁) fun ω x => (b₁ ω x).1,
    I₁ (hS₁₁ t ht) fun ω x => (b₁ ω x).2.1, I₁ m₁₁ fun ω x => (b₁ ω x).2.2⟩

variable [IsProbabilityMeasure P]

/-- The Gibbs measures of confined energies are probability measures. -/
private theorem isProbabilityMeasure_tilted_of_confining (hκ : 0 < κ) {B : ℝ} {e : E → ℝ}
    (he : Measurable e) (hconf : ∀ x, e x ≤ B * ‖x‖ - κ * ‖x‖ ^ 2) :
    IsProbabilityMeasure (μ.tilted e) :=
  isProbabilityMeasure_tilted (integrable_exp_of_confining hκ he.aestronglyMeasurable (A := 0)
    (by simpa only [zero_add] using hconf))

/-- **The derivative in the sum rule is continuous** in the parameter `t ∈ s` of the energy and in
the slopes `q` and `r`. The energies are confined uniformly in `t ∈ s`. The observables `S₁₂` and
`S₁₁` are bounded and continuous in `t`, and the overlaps `R₁₂` and `R₁₁` grow at most
quadratically. -/
theorem continuousOn_integral_sum_rule [TopologicalSpace T] [FirstCountableTopology T] (hκ : 0 < κ)
    (hC : 0 ≤ C) (hS1 : ∀ ω, 1 ≤ S ω) (hSm : Integrable (fun ω => S ω ^ 2) P)
    (he : ∀ t ∈ s, Measurable (uncurry (e t)))
    (hconf : ∀ t ∈ s, ∀ ω x, e t ω x ≤ C * S ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hlow : ∀ t ∈ s, ∀ ω x, ‖x‖ ≤ 1 → -(C * S ω) ≤ e t ω x)
    (hec : ∀ ω x, ContinuousOn (fun t => e t ω x) s) (hB : 0 ≤ B)
    (hS₁₂ : ∀ t ∈ s, Measurable (uncurry (S₁₂ t))) (hS₁₂B : ∀ t ω z, |S₁₂ t ω z| ≤ B)
    (hS₁₂c : ∀ ω z, ContinuousOn (fun t => S₁₂ t ω z) s)
    (hS₁₁ : ∀ t ∈ s, Measurable (uncurry (S₁₁ t))) (hS₁₁B : ∀ t ω x, |S₁₁ t ω x| ≤ B)
    (hS₁₁c : ∀ ω x, ContinuousOn (fun t => S₁₁ t ω x) s)
    (hR₁₂ : Measurable R₁₂) (hR₁₂B : ∀ z, |R₁₂ z| ≤ (1 + ‖z‖) ^ 2)
    (hR₁₁ : Measurable R₁₁) (hR₁₁B : ∀ x, |R₁₁ x| ≤ (1 + ‖x‖) ^ 2)
    {G : T → Ω → Measure E} (hG : ∀ t ω, G t ω = μ.tilted (e t ω)) (ρ : ℝ) :
    ContinuousOn (fun p : T × ℝ × ℝ => ∫ ω, (p.2.2 * (ρ - p.2.1) / 2 +
      (1 / 2 * (∫ z, (S₁₂ p.1 ω z - p.2.2) * (R₁₂ z - p.2.1) ∂(G p.1 ω).prod (G p.1 ω)) -
        1 / 2 * (∫ x, S₁₁ p.1 ω x * (R₁₁ x - ρ) ∂G p.1 ω) +
        p.2.2 / 2 * ((∫ x, R₁₁ x ∂G p.1 ω) - ρ))) ∂P) (s ×ˢ univ) := by
  have m₁₂ : Measurable fun p : Ω × E × E => R₁₂ p.2 := hR₁₂.comp measurable_snd
  have m₁₁ : Measurable fun p : Ω × E => R₁₁ p.2 := hR₁₁.comp measurable_snd
  have b₂ (t ω) := abs_mul_le_of_abs_le hB (hS₁₂B t ω) hR₁₂B
  have b₁ (t ω) := abs_mul_le_of_abs_le hB (hS₁₁B t ω) hR₁₁B
  have J₂ {L : ℝ} {Y : T → Ω → E × E → ℝ} (hY : ∀ t ∈ s, Measurable (uncurry (Y t)))
      (hYL : ∀ t ω z, ‖Y t ω z‖ ≤ L * (1 + ‖z‖) ^ 2)
      (hYc : ∀ ω z, ContinuousOn (fun t => Y t ω z) s) :
      ContinuousOn (fun p : T × ℝ × ℝ => ∫ ω, ∫ z, Y p.1 ω z ∂(G p.1 ω).prod (G p.1 ω) ∂P)
        (s ×ˢ univ) := by
    simp only [hG]
    exact (continuousOn_integral_integral_prod_tilted_of_confining hκ hC hS1 hSm he hconf hlow hec
      (fun t ht => (hY t ht).stronglyMeasurable) (fun t _ => hYL t) hYc).comp continuousOn_fst
        fun p hp => hp.1
  have J₁ {L : ℝ} {Y : T → Ω → E → ℝ} (hY : ∀ t ∈ s, Measurable (uncurry (Y t)))
      (hYL : ∀ t ω x, ‖Y t ω x‖ ≤ L * (1 + ‖x‖) ^ 2)
      (hYc : ∀ ω x, ContinuousOn (fun t => Y t ω x) s) :
      ContinuousOn (fun p : T × ℝ × ℝ => ∫ ω, ∫ x, Y p.1 ω x ∂G p.1 ω ∂P) (s ×ˢ univ) := by
    simp only [hG]
    exact (continuousOn_integral_integral_tilted_of_confining hκ hC hS1 hSm he hconf hlow hec
      (fun t ht => (hY t ht).stronglyMeasurable) (fun t _ => hYL t) hYc).comp continuousOn_fst
        fun p hp => hp.1
  have c1 := J₂ (Y := fun t ω z => S₁₂ t ω z * R₁₂ z) (fun t ht => (hS₁₂ t ht).mul m₁₂)
    (fun t ω z => (b₂ t ω z).1) fun ω z => (hS₁₂c ω z).mul continuousOn_const
  have c2 := J₂ hS₁₂ (fun t ω z => (b₂ t ω z).2.1) hS₁₂c
  have c3 := J₂ (Y := fun _ _ z => R₁₂ z) (fun _ _ => m₁₂) (fun t ω z => (b₂ t ω z).2.2)
    fun _ _ => continuousOn_const
  have c4 := J₁ (Y := fun t ω x => S₁₁ t ω x * R₁₁ x) (fun t ht => (hS₁₁ t ht).mul m₁₁)
    (fun t ω x => (b₁ t ω x).1) fun ω x => (hS₁₁c ω x).mul continuousOn_const
  have c5 := J₁ hS₁₁ (fun t ω x => (b₁ t ω x).2.1) hS₁₁c
  have c6 := J₁ (Y := fun _ _ x => R₁₁ x) (fun _ _ => m₁₁) (fun t ω x => (b₁ t ω x).2.2)
    fun _ _ => continuousOn_const
  have hq : ContinuousOn (fun p : T × ℝ × ℝ => p.2.1) (s ×ˢ univ) := by fun_prop
  have hr : ContinuousOn (fun p : T × ℝ × ℝ => p.2.2) (s ×ˢ univ) := by fun_prop
  have hc (c : ℝ) : ContinuousOn (fun _ : T × ℝ × ℝ => c) (s ×ˢ univ) := continuousOn_const
  refine (((hr.mul ((hc ρ).sub hq)).div_const 2).add ((((hc (1 / 2)).mul (((c1.sub (hq.mul c2)).sub
    (hr.mul c3)).add (hr.mul hq))).sub ((hc (1 / 2)).mul (c4.sub ((hc ρ).mul c5)))).add
      ((hr.div_const 2).mul (c6.sub (hc ρ))))).congr fun p (hp : p ∈ s ×ˢ univ) => ?_
  have hν (ω : Ω) : IsProbabilityMeasure (G p.1 ω) := by
    rw [hG]
    exact isProbabilityMeasure_tilted_of_confining hκ (he _ hp.1).of_uncurry_left (hconf _ hp.1 ω)
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := integrable_sum_rule hκ hC hS1 hSm he hconf hlow hB hS₁₂ hS₁₂B
    hS₁₁ hS₁₁B hR₁₂ hR₁₂B hR₁₁ hR₁₁B hp.1 (hG p.1)
  exact integral_sum_rule_eq i1 i2 i3 i4 i5 i6 p.2.1 p.2.2 ρ

/-- **The product error for confined energies.** This is `abs_integral_sum_rule_sub_product_le` for
the Gibbs measures `G ω` of `e t ω`, `t ∈ s`. -/
theorem abs_integral_sum_rule_sub_product_le_of_confining (hκ : 0 < κ) (hC : 0 ≤ C)
    (hS1 : ∀ ω, 1 ≤ S ω) (hSm : Integrable (fun ω => S ω ^ 2) P)
    (he : ∀ t ∈ s, Measurable (uncurry (e t)))
    (hconf : ∀ t ∈ s, ∀ ω x, e t ω x ≤ C * S ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hlow : ∀ t ∈ s, ∀ ω x, ‖x‖ ≤ 1 → -(C * S ω) ≤ e t ω x) (hB : 0 ≤ B)
    (hS₁₂ : ∀ t ∈ s, Measurable (uncurry (S₁₂ t))) (hS₁₂B : ∀ t ω z, |S₁₂ t ω z| ≤ B)
    (hS₁₁ : ∀ t ∈ s, Measurable (uncurry (S₁₁ t))) (hS₁₁B : ∀ t ω x, |S₁₁ t ω x| ≤ B)
    (hR₁₂ : Measurable R₁₂) (hR₁₂B : ∀ z, |R₁₂ z| ≤ (1 + ‖z‖) ^ 2)
    (hR₁₁ : Measurable R₁₁) (hR₁₁B : ∀ x, |R₁₁ x| ≤ (1 + ‖x‖) ^ 2) {t : T} (ht : t ∈ s)
    {G : Ω → Measure E} (hG : ∀ ω, G ω = μ.tilted (e t ω)) {ρ R δ : ℝ}
    (hρ : ∫ ω, ∫ x, R₁₁ x ∂G ω ∂P = ρ) (hR : ∫ ω, ∫ z, R₁₂ z ∂(G ω).prod (G ω) ∂P = R)
    (h₁i : Integrable (fun ω => ∫ x, (R₁₁ x - ρ) ^ 2 ∂G ω) P)
    (h₁ : ∫ ω, ∫ x, (R₁₁ x - ρ) ^ 2 ∂G ω ∂P ≤ δ)
    (h₂i : Integrable (fun ω => ∫ z, (R₁₂ z - R) ^ 2 ∂(G ω).prod (G ω)) P)
    (h₂ : ∫ ω, ∫ z, (R₁₂ z - R) ^ 2 ∂(G ω).prod (G ω) ∂P ≤ δ) (q r : ℝ) :
    |(∫ ω, (r * (ρ - q) / 2 + (1 / 2 * (∫ z, (S₁₂ t ω z - r) * (R₁₂ z - q) ∂(G ω).prod (G ω)) -
        1 / 2 * (∫ x, S₁₁ t ω x * (R₁₁ x - ρ) ∂G ω) + r / 2 * ((∫ x, R₁₁ x ∂G ω) - ρ))) ∂P) -
      (1 / 2 * r * (ρ - q) +
        1 / 2 * ((∫ ω, ∫ z, S₁₂ t ω z ∂(G ω).prod (G ω) ∂P) - r) * (R - q))| ≤ B * √δ := by
  have hν (ω : Ω) : IsProbabilityMeasure (G ω) := by
    rw [hG]
    exact isProbabilityMeasure_tilted_of_confining hκ (he t ht).of_uncurry_left (hconf t ht ω)
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := integrable_sum_rule hκ hC hS1 hSm he hconf hlow hB hS₁₂ hS₁₂B
    hS₁₁ hS₁₁B hR₁₂ hR₁₂B hR₁₁ hR₁₁B ht hG
  have L₁ (ω) : MemLp R₁₁ 2 (G ω) := by
    rw [hG]
    exact memLp_of_poly_bound_of_confining hκ (he t ht).of_uncurry_left.aestronglyMeasurable
      (A := 0) (by simpa only [zero_add] using hconf t ht ω) hR₁₁.aestronglyMeasurable (C := 1)
      (m := 2) (fun x => (hR₁₁B x).trans_eq (one_mul _).symm) 2
  have L₂ (ω) : MemLp R₁₂ 2 ((G ω).prod (G ω)) := by
    have h := confining_prod hκ.le (mul_nonneg hC (zero_le_one.trans (hS1 ω))) (hconf t ht ω)
      (hlow t ht ω)
    have hm : Measurable (e t ω) := (he t ht).of_uncurry_left
    rw [hG, Measure.prod_tilted]
    exact memLp_of_poly_bound_of_confining hκ
      ((hm.comp measurable_fst).add (hm.comp measurable_snd)).aestronglyMeasurable (A := 0)
      (fun z => (h z).1.trans_eq (by rw [zero_add])) hR₁₂.aestronglyMeasurable (C := 1) (m := 2)
      (fun z => (hR₁₂B z).trans_eq (one_mul _).symm) 2
  exact abs_integral_sum_rule_sub_product_le hB (hS₁₂B t) (hS₁₁B t) i1 i2 i3 i4 i5 i6 hρ hR
    (fun ω => (L₁ ω).sub (memLp_const ρ)) h₁i h₁ (fun ω => (L₂ ω).sub (memLp_const R)) h₂i h₂ q r

end ProbabilityTheory
