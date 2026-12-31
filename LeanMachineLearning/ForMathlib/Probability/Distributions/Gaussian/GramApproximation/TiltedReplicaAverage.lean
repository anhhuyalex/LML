/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.UniformLimit
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.OverlapLaw
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IndependentCoordinates
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaAverageLogDerivative
import LeanMachineLearning.ForMathlib.Probability.InfinitePiZip
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiSum
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GramApproximation.LogAverageTruncation
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.GaussianExp
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Topology.TietzeExtension
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Statlib.ForMathlib.MeasureTheory.Constructions.Pi

/-!
# Replica averages for a Gaussian energy as functionals of the law of the overlap array

A random probability measure `G` with an overlap is tilted by a Gaussian process whose covariance is
a function of the overlap and of independent marks of the points. The mean averages of bounded
functions of the marks of finitely many replicas depend only on the law of the overlap array of `G`,
and the dependence is continuous for the weak topology. For marks that are signs and the energy
`∑ i, ε i * z i s` this is the key step for Theorem 4.2 in Panchenko's book: there the marks are
the cavity coordinates of a system of spins.

## Main results

* `ProbabilityTheory.exists_continuousMap_map_bind_infinitePi_pi_prod`: the law of the array of a
  sample of blocks of replicas is a continuous function of the law of the array.
* `ProbabilityTheory.exists_continuousMap_integral_pi_tilted`: the continuous functional.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 4.3, proof of
  Theorem 4.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Filter Topology
open scoped NNReal

universe u u' v w w'

namespace ProbabilityTheory

/-- **Arrays of blocks.** Let `R(l, l') = q (σ l) (σ l')` be the array of a sample `σ` from a
random measure `G`. Take a sample from `G^R ⊗ ρ`, and for every two of its points a continuous
function `j` of the values `q` for all pairs in the two blocks and of the two components with the
law `ρ`. The law of this array is a continuous function of the law of `R`. -/
theorem exists_continuousMap_map_bind_infinitePi_pi_prod {X Y Z R : Type*} [Fintype R]
    [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z] (ρ : Measure Y)
    [IsProbabilityMeasure ρ] {j : (R → R → X) × Y × Y → Z} (hj : Continuous j) :
    ∃ T : C(ProbabilityMeasure (ℕ → ℕ → X), ProbabilityMeasure (ℕ → ℕ → Z)),
      ∀ (S : Type u) [MeasurableSpace S] (q : S → S → X), Measurable (uncurry q) →
        ∀ (A : Type v) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → X),
          (Λ : Measure (ℕ → ℕ → X)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          (T Λ : Measure (ℕ → ℕ → Z)) =
            (μ.bind fun a => Measure.infinitePi fun _ : ℕ =>
              (Measure.pi fun _ : R => G a).prod ρ).map
              fun σ l l' => j (fun r r' => q ((σ l).1 r) ((σ l').1 r'), (σ l).2, (σ l').2) := by
  obtain ⟨e, he⟩ := exists_injective_nat (ℕ × R)
  let Θ : (ℕ → ℕ → X) × (ℕ → Y) → ℕ → ℕ → Z := fun p l l' =>
    j (fun r r' => p.1 (e (l, r)) (e (l', r')), p.2 l, p.2 l')
  have hΘ : Continuous Θ := continuous_pi fun l => continuous_pi fun l' =>
    hj.comp (f := fun p : (ℕ → ℕ → X) × (ℕ → Y) =>
      ((fun r r' => p.1 (e (l, r)) (e (l', r')), p.2 l, p.2 l') : (R → R → X) × Y × Y))
      (by fun_prop)
  let ρ' : ProbabilityMeasure (ℕ → Y) := ⟨Measure.infinitePi fun _ : ℕ => ρ, inferInstance⟩
  have h2 : Continuous fun Λ : ProbabilityMeasure (ℕ → ℕ → X) => Λ.prod ρ' := by fun_prop
  refine ⟨⟨_, (ProbabilityMeasure.continuous_map hΘ).comp h2⟩,
    fun S _ q hq A _ μ _ G _ hG Λ hΛ => ?_⟩
  have hm : Measurable fun (σ : ℕ → S) (l l' : ℕ) => q (σ l) (σ l') :=
    measurable_array_of_uncurry hq
  have hm' : Measurable fun (σ : ℕ → (R → S) × Y) (l l' : ℕ) =>
      j (fun r r' => q ((σ l).1 r) ((σ l').1 r'), (σ l).2, (σ l').2) := by
    refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun l' => hj.measurable.comp ?_
    refine (measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun r' => hq.comp
      (f := fun σ : ℕ → (R → S) × Y => ((σ l).1 r, (σ l').1 r')) ?_).prodMk ?_ <;> fun_prop
  have hb : Measurable fun (p : (ℕ → S) × (ℕ → Y)) (l : ℕ) =>
      ((fun r : R => p.1 (e (l, r)), p.2 l) : (R → S) × Y) := by fun_prop
  have hG' := Measure.measurable_infinitePi_const (ι := ℕ) hG
  change ((Λ : Measure (ℕ → ℕ → X)).prod (Measure.infinitePi fun _ : ℕ => ρ)).map Θ = _
  have h3 := Measure.map_prod_map (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a)
    (Measure.infinitePi fun _ : ℕ => ρ) hm measurable_id
  rw [Measure.map_id, ← hΛ] at h3
  have hGp := Measure.measurable_prod_const hG' (Measure.infinitePi fun _ : ℕ => ρ)
  simp only [← fun a => Measure.infinitePi_prod_map_blocks (ι := ℕ) (G a) ρ he]
  rw [h3, Measure.map_map hΘ.measurable (hm.prodMap measurable_id), Measure.bind_prod μ hG',
    ← Measure.map_bind hGp.aemeasurable hb.aemeasurable, Measure.map_map hm' hb]
  rfl

section Deterministic

variable {E R : Type*} [Fintype R] [MeasurableSpace E]

private theorem integral_sub_add_const_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f₁ f₂ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (k t : ℝ) : ∫ x, (f₁ x - f₂ x + k) / t ∂μ = (∫ x, f₁ x ∂μ - ∫ x, f₂ x ∂μ + k) / t := by
  rw [integral_div, integral_add (f := fun x => f₁ x - f₂ x) (h₁.sub h₂) (integrable_const _),
    integral_sub h₁ h₂]
  simp

/-- The density `exp (t F)` of the marks, for a bounded function `F`, has a finite mean. -/
private theorem integrable_exp_mul_pi {ν : Measure E} [IsProbabilityMeasure ν] {F : (R → E) → ℝ}
    (hF : Measurable F) {B : ℝ} (hB : ∀ e, |F e| ≤ B) (t : ℝ) :
    Integrable (fun e => Real.exp (t * F e)) (Measure.pi fun _ : R => ν) :=
  integrable_exp_of_ae_le (hF.const_mul t).aemeasurable (C := |t| * B) (ae_of_all _ fun e =>
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hB e) (abs_nonneg t))))

/-- The approximation of a mean replica average by mean logarithms of partition functions, for a
deterministic measure `G`. -/
private theorem norm_integral_integral_pi_tilted_sub_le {ν : Measure E} [IsProbabilityMeasure ν]
    {F : (R → E) → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ e, |F e| ≤ B) {S Ω : Type*}
    [MeasurableSpace S] [MeasurableSpace Ω] (G : Measure S) [IsProbabilityMeasure G]
    {P : Measure Ω} {g : S × E → Ω → ℝ} (hgm : Measurable (uncurry g)) (hg : IsGaussianProcess g P)
    (h0 : ∀ x, ∫ ω, g x ω ∂P = 0) {v : ℝ} (hv : ∀ x, ∫ ω, g x ω ^ 2 ∂P ≤ v) {t : ℕ → ℝ}
    (ht : ∀ n, 0 < t n ∧ t n ≤ 1)
    (hlim : Tendsto (fun n => Real.exp B / 2 * B ^ 2 * t n) atTop (𝓝 0)) (n : ℕ) :
    ‖∫ ω, ∫ τ : R → S × E, F (fun r => (τ r).2)
        ∂(Measure.pi fun _ => (G.prod ν).tilted fun x => g x ω) ∂P -
      (∫ ω, Real.log (∫ x : (R → S) × (R → E), Real.exp (∑ r, g (x.1 r, x.2 r) ω)
          ∂((Measure.pi fun _ => G).prod ((Measure.pi fun _ => ν).tilted fun e => t n * F e))) ∂P -
        ∫ ω, Real.log (∫ x : (R → S) × (R → E), Real.exp (∑ r, g (x.1 r, x.2 r) ω)
          ∂((Measure.pi fun _ => G).prod ((Measure.pi fun _ => ν).tilted fun e => 0 * F e))) ∂P +
        Real.log (∫ e, Real.exp (t n * F e) ∂Measure.pi fun _ : R => ν)) / t n‖ ≤
      Real.exp B / 2 * B ^ 2 * t n := by
  have hP := hg.isProbabilityMeasure
  have hHm : Measurable (uncurry fun (x : (R → S) × (R → E)) ω => ∑ r, g (x.1 r, x.2 r) ω) :=
    Finset.measurable_sum _ fun r _ => hgm.comp
      (f := fun p : ((R → S) × (R → E)) × Ω => ((p.1.1 r, p.1.2 r), p.2)) (by fun_prop)
  obtain ⟨hHg, hH0, -, hHv⟩ := hg.sum_comp_of_centered h0
    fun (x : (R → S) × (R → E)) (r : R) => (x.1 r, x.2 r)
  have hlog := fun t : ℝ =>
    have := isProbabilityMeasure_tilted (integrable_exp_mul_pi (ν := ν) hF hB t)
    (integrable_log_integral_comp (P := P)
      (G := (Measure.pi fun _ : R => G).prod ((Measure.pi fun _ => ν).tilted fun e => t * F e))
      hHm.aemeasurable (fun x =>
        (hHg.hasGaussianLaw_eval x).hasSubgaussianMGF_of_integral_sq_le (hH0 x) (hHv hv x))
      Real.measurable_exp Real.exp_pos exp_le_exp_abs_mul inv_exp_le_exp_abs_mul).2.2.2
  have hi := (integrable_log_integral_comp (G := G.prod ν) (P := P) (g := g) hgm.aemeasurable
    (fun x => (hg.hasGaussianLaw_eval x).hasSubgaussianMGF_of_integral_sq_le (h0 x) (hv x))
    Real.measurable_exp Real.exp_pos exp_le_exp_abs_mul inv_exp_le_exp_abs_mul).1
  let L : ℝ → Ω → ℝ := fun t ω => Real.log (∫ x : (R → S) × (R → E),
    Real.exp (∑ r, g (x.1 r, x.2 r) ω)
      ∂((Measure.pi fun _ => G).prod ((Measure.pi fun _ => ν).tilted fun e => t * F e)))
  rw [← integral_sub_add_const_div (hlog _) (hlog _)]
  refine norm_integral_sub_le_of_forall_norm_sub_le (f := fun n ω => (L (t n) ω - L 0 ω +
    Real.log (∫ e, Real.exp (t n * F e) ∂Measure.pi fun _ : R => ν)) / t n) hlim (fun n =>
    (((hlog (t n)).sub (hlog 0)).add (integrable_const _)).div_const _) (fun n => ?_) n
  filter_upwards [hi] with ω hω
  have h0' : (Measure.pi fun _ : R => ν).tilted (fun e => 0 * F e) = Measure.pi fun _ => ν := by
    simp
  simp only [L, h0']
  exact abs_integral_pi_tilted_prod_sub_le hF hB hω.1 (ht n).1 (ht n).2

end Deterministic

variable {X : Type*} {E : Type w} {R : Type w'} [Fintype R] [TopologicalSpace X]
  [TopologicalSpace.MetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- **Replica averages for a Gaussian energy are continuous functionals of the law of the overlap
array.** Let `G` be a random probability measure on a space `S` with an overlap `q : S → S → X`, and
attach to the points of `S` independent marks with the law `ν` on a space `E`. Let the energy `g` be
a centered Gaussian process on `S × E`, independent of `G`, with the covariance
`C (q s s') e e'`. For every bounded function `F` of the marks of finitely many replicas, the mean
of its average for the Gibbs measure with the density `exp g` is the value of a continuous function
`Φ` at the law of the array `q (σ l) (σ l')`, where `σ` is a sample from `G`. The function `Φ`
depends only on `C`, `ν`, `F` and a bound for the variances.

The average is a derivative of the logarithm of a partition function
(`MeasureTheory.abs_integral_pi_tilted_prod_sub_le`), so this follows from the same statement for
the mean of a logarithm, applied on the space of finitely many replicas. The book approximates a
quotient by polynomials in the proof of its Theorem 4.2. -/
theorem exists_continuousMap_integral_pi_tilted {ν : Measure E} [IsProbabilityMeasure ν]
    {C : X → E → E → ℝ} (hC : Continuous fun p : X × E × E => C p.1 p.2.1 p.2.2) (v : ℝ≥0)
    {F : (R → E) → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ e, |F e| ≤ B) :
    ∃ Φ : C(ProbabilityMeasure (ℕ → ℕ → X), ℝ),
      ∀ (S : Type u) [MeasurableSpace S] (q : S → S → X), Measurable (uncurry q) →
        ∀ (A : Type v) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
          (G : A → Measure S) [∀ a, IsProbabilityMeasure (G a)], Measurable G →
        ∀ (Ω : Type u') [MeasurableSpace Ω] (P : Measure Ω) (g : S × E → Ω → ℝ),
        Measurable (uncurry g) → IsGaussianProcess g P →
        (∀ x, ∫ ω, g x ω ∂P = 0) → (∀ x, ∫ ω, g x ω ^ 2 ∂P ≤ v) →
        (∀ x y, ∫ ω, g x ω * g y ω ∂P = C (q x.1 y.1) x.2 y.2) →
        ∀ Λ : ProbabilityMeasure (ℕ → ℕ → X),
          (Λ : Measure (ℕ → ℕ → X)) = (μ.bind fun a => Measure.infinitePi fun _ : ℕ => G a).map
            (fun σ l l' => q (σ l) (σ l')) →
          Φ Λ = ∫ a, ∫ ω, ∫ τ : R → S × E, F (fun r => (τ r).2)
            ∂(Measure.pi fun _ => ((G a).prod ν).tilted fun x => g x ω) ∂P ∂μ := by
  -- the laws of the marks with the density `exp (t F)`
  let ρ : ℝ → Measure (R → E) := fun t => (Measure.pi fun _ => ν).tilted fun e => t * F e
  have hρ : ∀ t, IsProbabilityMeasure (ρ t) := fun t =>
    isProbabilityMeasure_tilted (integrable_exp_mul_pi hF hB t)
  let C' : (R → R → X) × (R → E) × (R → E) → ℝ := fun p =>
    ∑ r, ∑ r', C (p.1 r r') (p.2.1 r) (p.2.2 r')
  have hC' : Continuous C' := continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun r' _ =>
    hC.comp (f := fun p : (R → R → X) × (R → E) × (R → E) => (p.1 r r', p.2.1 r, p.2.2 r'))
      (by fun_prop)
  have hBX : BorelSpace ((R → R → X) × (R → E) × (R → E)) := inferInstance
  obtain ⟨Ψ, hΨ⟩ := exists_continuousMap_integral_log_integral_comp.{max u w w', u', v} hC'
    ((Fintype.card R : ℝ≥0) ^ 2 * v) (K := 1) (K' := 1) (c := 1) Real.continuous_exp Real.exp_pos
    (by simpa only [one_mul] using exp_le_exp_abs_mul)
    (by simpa only [one_mul] using inv_exp_le_exp_abs_mul)
  choose T hT using fun t => exists_continuousMap_map_bind_infinitePi_pi_prod.{u, v} (X := X)
    (R := R) (ρ t) (j := id) continuous_id
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let Φ : ℕ → C(ProbabilityMeasure (ℕ → ℕ → X), ℝ) := fun n =>
    ⟨fun Λ => (Ψ (T (t n) Λ) - Ψ (T 0 Λ) +
      Real.log (∫ e, Real.exp (t n * F e) ∂Measure.pi fun _ : R => ν)) / t n, by fun_prop⟩
  have hlim : Tendsto (fun n => Real.exp B / 2 * B ^ 2 * t n) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Real.exp B / 2 * B ^ 2)
    rwa [mul_zero] at this
  have ht : ∀ n, 0 < t n ∧ t n ≤ 1 := fun n =>
    ⟨Nat.one_div_pos_of_nat, (div_le_one (by positivity)).2 (by simp)⟩
  let := TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure (ℕ → ℕ → X))
  obtain ⟨Φ', hΦ'⟩ := exists_continuousMap_forall_eq_of_dist_le Φ hlim
  refine ⟨Φ', fun S _ q hq A _ μ _ G _ hG Ω _ P g hgm hg h0 hv hc Λ hΛ => hΦ' _ _ fun n => ?_⟩
  -- the sum of the field over the replicas
  let H : (R → S) × (R → E) → Ω → ℝ := fun x ω => ∑ r, g (x.1 r, x.2 r) ω
  have hHm : Measurable (uncurry H) := Finset.measurable_sum _ fun r _ => hgm.comp
    (f := fun p : ((R → S) × (R → E)) × Ω => ((p.1.1 r, p.1.2 r), p.2)) (by fun_prop)
  obtain ⟨hHg, hH0, hHc, hHv⟩ := hg.sum_comp_of_centered h0
    fun (x : (R → S) × (R → E)) (r : R) => (x.1 r, x.2 r)
  have hq' : Measurable (uncurry fun x y : (R → S) × (R → E) =>
      ((fun r r' => q (x.1 r) (y.1 r'), x.2, y.2) : (R → R → X) × (R → E) × (R → E))) := by
    refine (measurable_pi_iff.2 fun r => measurable_pi_iff.2 fun r' => hq.comp
      (f := fun p : ((R → S) × (R → E)) × (R → S) × (R → E) => (p.1.1 r, p.2.1 r')) ?_).prodMk ?_
      <;> fun_prop
  have hV := fun t => hΨ ((R → S) × (R → E)) _ hq' A μ
    (fun a => (Measure.pi fun _ : R => G a).prod (ρ t))
    (Measure.measurable_prod_const (Measure.measurable_pi_family fun _ => hG) _) Ω P H hHm hHg hH0
    (by simpa using hHv hv) fun x y => (hHc x y).trans (by simp only [hc, C'])
  have hVT := fun t => (hV t).2 _ (hT t S q hq A μ G hG Λ hΛ)
  have h := norm_integral_sub_le_of_forall_norm_sub_le hlim (fun n =>
    (((hV (t n)).1.sub (hV 0).1).add (integrable_const _)).div_const (t n)) (fun n => ae_of_all μ
      fun a => norm_integral_integral_pi_tilted_sub_le hF hB (G a) hgm hg h0 hv ht hlim n) n
  rw [dist_eq_norm]
  change ‖_ - (Ψ (T (t n) Λ) - Ψ (T 0 Λ) + _) / t n‖ ≤ _
  rwa [hVT, hVT, ← integral_sub_add_const_div (hV _).1 (hV _).1]

end ProbabilityTheory
