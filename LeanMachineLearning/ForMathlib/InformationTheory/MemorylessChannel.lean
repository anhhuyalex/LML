/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LeanMachineLearning.ForMathlib.InformationTheory.NoisyCueRetrieval
import LeanMachineLearning.ForMathlib.Probability.SampleMeanL1
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Retrieval of a pattern from the output of a memoryless channel

The entries of a pattern `x₀` are independent of law `q`, and each entry is sent through the same
channel. So the pairs (entry, output) are independent with one law `τ`, which has a density `k` with
respect to `q ⊗ ρ`. Let `p y = ∫ k (x, y) dq(x)` be the density of an output. By the weak law of
large numbers the information density divided by the length `N` of the pattern converges to the
*mutual information* `I = ∫ log (k (x, y) / p y) dτ(x, y)`. The theorems of `NoisyCueRetrieval`
then give the threshold `exp (I N)` for the number of patterns among which `x₀` can be retrieved:

* `InformationTheory.exists_tendsto_measureReal_pi_lt_one_sub_weight`: below it the weight of `x₀`
  is exponentially close to `1`, for every power `r ≥ 1`;
* `InformationTheory.exists_tendsto_measureReal_pi_lt_weight`: above it the weight of `x₀` is
  exponentially small, for every power `r ≥ 0`.

The only assumption on the channel is that `log (k / p)` is integrable. The threshold is the one of
C. E. Shannon, *A mathematical theory of communication* (1948), for random codes. The statements for
the weights are not taken from a source.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology

namespace InformationTheory

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {q : Measure A}
  [IsProbabilityMeasure q] {ρ : Measure B} [SigmaFinite ρ] {τ : Measure (A × B)}
  [IsProbabilityMeasure τ] {k : A × B → ℝ}

private theorem lt_abs_sub_mul_of_lt_sub_mul {x s ε N : ℝ} (h : x < (s - ε) * N) :
    ε * N < |x - s * N| :=
  lt_abs.2 (.inr (by linarith))

/-- The joint law of the pattern and the output has the product density. -/
private theorem map_arrowProdEquivProdArrow_pi (hk : Measurable k) (hk0 : ∀ z, 0 ≤ k z)
    (hτ : τ = (q.prod ρ).withDensity fun z => ENNReal.ofReal (k z)) (J : Type*) [Fintype J] :
    (Measure.pi fun _ : J => τ).map (MeasurableEquiv.arrowProdEquivProdArrow A B J) =
      ((Measure.pi fun _ : J => q).prod (Measure.pi fun _ : J => ρ)).withDensity
        fun p => ENNReal.ofReal (∏ j, k (p.1 j, p.2 j)) := by
  have : SigmaFinite ((q.prod ρ).withDensity fun z => ENNReal.ofReal (k z)) := hτ ▸ inferInstance
  rw [hτ, TauCeti.pi_withDensity _ fun _ => hk.ennreal_ofReal,
    ← (measurePreserving_arrowProdEquivProdArrow A B J (fun _ => q) fun _ => ρ).map_eq,
    ← (MeasurableEquiv.arrowProdEquivProdArrow A B J).measurableEmbedding.map_withDensity_comp]
  congr 2
  exact funext fun z => (ENNReal.ofReal_prod_of_nonneg fun j _ => hk0 (z j)).symm

/-- The pattern and the output, as a pair of vectors or as a vector of pairs, together with an
independent variable of law `σ`. -/
private theorem measureReal_map_arrowProdEquivProdArrow_prod {C : Type*} [MeasurableSpace C]
    {σ : Measure C} [SFinite σ] {J : Type*} [Fintype J] (S : Set (((J → A) × (J → B)) × C)) :
    (((Measure.pi fun _ : J => τ).map (MeasurableEquiv.arrowProdEquivProdArrow A B J)).prod σ).real
        S = ((Measure.pi fun _ : J => τ).prod σ).real
          {w | ((fun j => (w.1 j).1, fun j => (w.1 j).2), w.2) ∈ S} :=
  congrArg ENNReal.toReal (((MeasurableEquiv.measurable _).measurePreserving _).prod
    (.id σ) |>.measure_preimage_emb
      ((MeasurableEquiv.measurableEmbedding _).prodMap .id) S).symm

/-- The information density of the pattern is the sum of those of its entries. -/
private theorem ae_log_prod_div_integral_eq (hk : Measurable k) (hk0 : ∀ z, 0 ≤ k z)
    (hτ : τ = (q.prod ρ).withDensity fun z => ENNReal.ofReal (k z)) (J : Type*) [Fintype J] :
    ∀ᵐ z ∂(Measure.pi fun _ : J => τ),
      log ((∏ j, k (z j)) / ∫ x, ∏ j, k (x j, (z j).2) ∂(Measure.pi fun _ : J => q)) =
        ∑ j, log (k (z j) / ∫ x, k (x, (z j).2) ∂q) := by
  filter_upwards [Measure.ae_pi_of_ae fun _ : J => ae_div_integral_pos hk hk0 hτ] with z hz
  rw [integral_fintype_prod_eq_prod (fun j x => k (x, (z j).2)), ← prod_div_distrib,
    log_prod fun j _ => (hz j).ne']

/-- For a memoryless channel the information density divided by the length of the pattern converges
in probability to the mutual information of an entry and its output. -/
private theorem tendsto_measureReal_lt_abs_log_sub {β : Type*} {l : Filter β} {J : β → Type*}
    [∀ n, Fintype (J n)] (hJ : Tendsto (fun n => Fintype.card (J n)) l atTop) (hk : Measurable k)
    (hk0 : ∀ z, 0 ≤ k z) (hτ : τ = (q.prod ρ).withDensity fun z => ENNReal.ofReal (k z))
    (hint : Integrable (fun z => log (k z / ∫ x, k (x, z.2) ∂q)) τ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ((Measure.pi fun _ : J n => τ).map
      (MeasurableEquiv.arrowProdEquivProdArrow A B (J n))).real
      {p | ε * Fintype.card (J n) < |log ((∏ j, k (p.1 j, p.2 j)) /
        ∫ x, ∏ j, k (x j, p.2 j) ∂(Measure.pi fun _ : J n => q)) -
          (∫ z, log (k z / ∫ x, k (x, z.2) ∂q) ∂τ) * Fintype.card (J n)|}) l (𝓝 0) := by
  refine (tendsto_measureReal_pi_lt_norm_sum_sub hint hJ hε).congr fun n => ?_
  rw [measureReal_def, measureReal_def, MeasurableEquiv.map_apply]
  refine congrArg _ (measure_congr ?_)
  filter_upwards [ae_log_prod_div_integral_eq hk hk0 hτ (J n)] with z hz
  exact propext_iff.1 ((congrArg (fun s => ε * Fintype.card (J n) <
    ‖s - (Fintype.card (J n) : ℝ) • ∫ z, log (k z / ∫ x, k (x, z.2) ∂q) ∂τ‖) hz.symm).trans
      (by rw [Real.norm_eq_abs, smul_eq_mul, mul_comm (Fintype.card (J n) : ℝ)]; rfl))

/-- **Retrieval after a memoryless channel, below the mutual information.** The pairs of an entry
of `x₀` and its output are independent of law `τ`, with density `k` with respect to `q ⊗ ρ`. There
are at most `exp (a N)` further patterns with independent entries of law `q`, where `N → ∞` is the
length of a pattern. If `a` is less than the mutual information
`∫ log (k (x, y) / ∫ k (x', y) dq(x')) dτ`, then for every power `r ≥ 1` the weight of `x₀` is at
least `1 - exp (-c N)` with probability tending to `1`, for some `c > 0`. -/
theorem exists_tendsto_measureReal_pi_lt_one_sub_weight {β : Type*} {l : Filter β}
    {J ι : β → Type*} [∀ n, Fintype (J n)] [∀ n, Fintype (ι n)]
    (hJ : Tendsto (fun n => Fintype.card (J n)) l atTop) (hk : Measurable k) (hk0 : ∀ z, 0 ≤ k z)
    (hτ : τ = (q.prod ρ).withDensity fun z => ENNReal.ofReal (k z))
    (hint : Integrable (fun z => log (k z / ∫ x, k (x, z.2) ∂q)) τ) {a r : ℝ}
    (hι : ∀ᶠ n in l, (Fintype.card (ι n) : ℝ) ≤ exp (a * Fintype.card (J n)))
    (ha : a < ∫ z, log (k z / ∫ x, k (x, z.2) ∂q) ∂τ) (hr : 1 ≤ r) :
    ∃ c > 0, Tendsto (fun n => ((Measure.pi fun _ : J n => τ).prod
      (Measure.pi fun _ : ι n => Measure.pi fun _ : J n => q)).real
      {w | exp (-(c * Fintype.card (J n))) < 1 - (∏ j, k (w.1 j)) ^ r /
        ((∏ j, k (w.1 j)) ^ r + ∑ μ, (∏ j, k (w.2 μ j, (w.1 j).2)) ^ r)}) l (𝓝 0) := by
  obtain ⟨c, hc, hlim⟩ := exists_tendsto_measureReal_lt_one_sub_weight
    (K := fun n (p : (J n → A) × (J n → B)) => ∏ j, k (p.1 j, p.2 j))
    (tendsto_natCast_atTop_atTop.comp hJ) (fun n => by fun_prop)
    (fun n p => prod_nonneg fun j _ => hk0 _)
    (fun n => map_arrowProdEquivProdArrow_pi hk hk0 hτ (J n)) hι ha hr fun ε hε =>
      squeeze_zero (fun _ => measureReal_nonneg)
        (fun n => measureReal_mono fun p hp => lt_abs_sub_mul_of_lt_sub_mul hp)
        (tendsto_measureReal_lt_abs_log_sub hJ hk hk0 hτ hint hε)
  exact ⟨c, hc, hlim.congr fun n => measureReal_map_arrowProdEquivProdArrow_prod _⟩

/-- **Failure of retrieval after a memoryless channel, above the mutual information.** The pairs of
an entry of `x₀` and its output are independent of law `τ`, with density `k` with respect to
`q ⊗ ρ`. There are at least `exp (a N)` further patterns with independent entries of law `q`, where
`N → ∞` is the length of a pattern. If `a` is larger than the mutual information
`∫ log (k (x, y) / ∫ k (x', y) dq(x')) dτ`, then for every power `r ≥ 0` the weight of `x₀` is at
most `exp (-c N)` with probability tending to `1`, for some `c > 0`. -/
theorem exists_tendsto_measureReal_pi_lt_weight {β : Type*} {l : Filter β}
    {J ι : β → Type*} [∀ n, Fintype (J n)] [∀ n, Fintype (ι n)]
    (hJ : Tendsto (fun n => Fintype.card (J n)) l atTop) (hk : Measurable k) (hk0 : ∀ z, 0 ≤ k z)
    (hτ : τ = (q.prod ρ).withDensity fun z => ENNReal.ofReal (k z))
    (hint : Integrable (fun z => log (k z / ∫ x, k (x, z.2) ∂q)) τ) {a r : ℝ}
    (hι : ∀ᶠ n in l, exp (a * Fintype.card (J n)) ≤ Fintype.card (ι n))
    (ha : ∫ z, log (k z / ∫ x, k (x, z.2) ∂q) ∂τ < a) (hr : 0 ≤ r) :
    ∃ c > 0, Tendsto (fun n => ((Measure.pi fun _ : J n => τ).prod
      (Measure.pi fun _ : ι n => Measure.pi fun _ : J n => q)).real
      {w | exp (-(c * Fintype.card (J n))) < (∏ j, k (w.1 j)) ^ r /
        ((∏ j, k (w.1 j)) ^ r + ∑ μ, (∏ j, k (w.2 μ j, (w.1 j).2)) ^ r)}) l (𝓝 0) := by
  obtain ⟨c, hc, hlim⟩ := exists_tendsto_measureReal_lt_weight
    (K := fun n (p : (J n → A) × (J n → B)) => ∏ j, k (p.1 j, p.2 j))
    (tendsto_natCast_atTop_atTop.comp hJ) (fun n => by fun_prop)
    (fun n p => prod_nonneg fun j _ => hk0 _)
    (fun n => map_arrowProdEquivProdArrow_pi hk hk0 hτ (J n)) hι ha hr fun ε hε =>
      tendsto_measureReal_lt_abs_log_sub hJ hk hk0 hτ hint hε
  exact ⟨c, hc, hlim.congr fun n => measureReal_map_arrowProdEquivProdArrow_prod _⟩

end InformationTheory
