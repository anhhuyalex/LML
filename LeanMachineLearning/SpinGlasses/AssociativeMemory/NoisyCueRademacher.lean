/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropyTanh
import LeanMachineLearning.ForMathlib.InformationTheory.MemorylessChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct

/-!
# Retrieval of a sign pattern from a cue with random wrong signs

A uniform sign pattern `x₀` of length `N` is sent through a channel that reverses each sign with
probability `ρ ∈ (0, 1 / 2)`, independently. The memory holds `x₀` and `M` further independent
uniform sign patterns, and compares them with the cue `y`, with softmax weights at the coupling `λ`.
The mutual information of a sign and the output of the channel is `log 2 - H(ρ)`, with the binary
entropy `H`. So the theorems on memoryless channels give, for `M = exp (a N)`:

* `SpinGlasses.exists_tendsto_measureReal_lt_one_sub_weight_rademacher`: if `a < log 2 - H(ρ)` and
  `λ ≥ artanh (1 - 2 ρ)`, the softmax weight of `x₀` is exponentially close to `1`;
* `SpinGlasses.exists_tendsto_measureReal_lt_weight_rademacher`: if `a > log 2 - H(ρ)` and `λ ≥ 0`,
  the softmax weight of `x₀` is exponentially small.

For a fixed number of wrong signs the same threshold is in `RetrievalThreshold`, which also treats
the couplings `λ < artanh (1 - 2 ρ)`.

## References

* C. E. Shannon, *A mathematical theory of communication* (1948), for the threshold. The statements
  for the softmax weights are not taken from a source.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real TauCeti.Probability InformationTheory
open scoped Topology unitInterval

namespace SpinGlasses

/-- The probabilities of the two values of a sign, in terms of `θ = artanh (1 - 2 ρ)`. -/
private theorem exp_div_cosh_artanh {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    exp (artanh (1 - 2 * ρ)) / cosh (artanh (1 - 2 * ρ)) = 2 * (1 - ρ) ∧
      exp (-artanh (1 - 2 * ρ)) / cosh (artanh (1 - 2 * ρ)) = 2 * ρ := by
  have ht := tanh_artanh (x := 1 - 2 * ρ) ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  rw [tanh_eq_sinh_div_cosh] at ht
  rw [← cosh_add_sinh, ← cosh_sub_sinh, add_div, sub_div, ht, div_self (cosh_pos _).ne']
  constructor <;> ring

/-- The law of a uniform sign and its output has the density `exp (θ x y) / cosh θ` with respect to
two independent uniform signs, with `θ = artanh (1 - 2 ρ)`. -/
private theorem map_prod_rademacher_bernoulli {ρ : I} (hρ : (ρ : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    (rademacherMeasure.prod Ber((-1 : ℝ), 1, ρ)).map (fun p => (p.1, p.2 * p.1)) =
      (rademacherMeasure.prod rademacherMeasure).withDensity fun z => ENNReal.ofReal
        (exp (artanh (1 - 2 * ρ) * (z.1 * z.2)) / cosh (artanh (1 - 2 * ρ))) := by
  obtain ⟨h1, h2⟩ := exp_div_cosh_artanh hρ
  have hm : Measurable fun p : ℝ × ℝ => (p.1, p.2 * p.1) := by fun_prop
  have hρ1 : (0 : ℝ) ≤ 1 - ρ := by linarith [hρ.2]
  have hr : rademacherMeasure = ENNReal.ofReal (1 / 2) • Measure.dirac (-1) +
      ENNReal.ofReal (1 / 2) • Measure.dirac 1 := by
    rw [rademacherMeasure_eq, ENNReal.ofReal_eq_coe_nnreal one_half_pos.le]
    rfl
  have hb : Ber((-1 : ℝ), 1, ρ) = ENNReal.ofReal ρ • Measure.dirac (-1) +
      ENNReal.ofReal (1 - ρ) • Measure.dirac 1 := by
    rw [bernoulliMeasure_def, ENNReal.ofReal_eq_coe_nnreal hρ.1.le,
      ENNReal.ofReal_eq_coe_nnreal hρ1]
    rfl
  rw [hr, hb]
  simp only [Measure.prod_add, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.dirac_prod_dirac, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac, withDensity_add_measure, withDensity_smul_measure, dirac_withDensity,
    smul_add, smul_smul]
  norm_num [h1, h2, ← ENNReal.ofReal_mul, hρ.1.le, hρ1]
  rw [show 1 / 4 * (2 * (ρ : ℝ)) = ρ * (1 / 2) by ring,
    show 1 / 4 * (2 * (1 - (ρ : ℝ))) = (1 - ρ) * (1 / 2) by ring]
  abel

/-- The information density of a sign and its output. -/
private theorem log_density_div_integral (θ x y : ℝ) :
    log (exp (θ * (x * y)) / cosh θ / ∫ x', exp (θ * (x' * y)) / cosh θ ∂rademacherMeasure) =
      θ * (x * y) - log (cosh (θ * y)) := by
  have h : ∫ x', exp (θ * (x' * y)) / cosh θ ∂rademacherMeasure = cosh (θ * y) / cosh θ := by
    rw [integral_rademacherMeasure, cosh_eq (θ * y)]
    simp only [smul_eq_mul, one_mul, neg_mul, mul_neg]
    ring
  rw [h, div_div_div_cancel_right₀ (cosh_pos θ).ne', log_div (exp_ne_zero _) (cosh_pos _).ne',
    log_exp]

/-- The mutual information of a uniform sign and its output is `log 2 - H(ρ)`. -/
private theorem integrable_and_integral_log_density {ρ : I} (hρ : (ρ : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ = artanh (1 - 2 * ρ)) :
    Integrable (fun z : ℝ × ℝ => θ * (z.1 * z.2) - log (cosh (θ * z.2)))
      ((rademacherMeasure.prod Ber((-1 : ℝ), 1, ρ)).map (fun p => (p.1, p.2 * p.1))) ∧
    ∫ z : ℝ × ℝ, θ * (z.1 * z.2) - log (cosh (θ * z.2))
      ∂(rademacherMeasure.prod Ber((-1 : ℝ), 1, ρ)).map (fun p => (p.1, p.2 * p.1)) =
        log 2 - binEntropy ρ := by
  have hm : Measurable fun p : ℝ × ℝ => (p.1, p.2 * p.1) := by fun_prop
  have hf : Measurable fun z : ℝ × ℝ => θ * (z.1 * z.2) - log (cosh (θ * z.2)) := by fun_prop
  have hae : (fun p : ℝ × ℝ => θ * (p.1 * (p.2 * p.1)) - log (cosh (θ * (p.2 * p.1)))) =ᵐ[
      rademacherMeasure.prod Ber((-1 : ℝ), 1, ρ)] fun p => θ * p.2 - log (cosh (θ * p.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      ae_eq_one_or_eq_neg_one_rademacherMeasure] with p hp
    rcases hp with h | h <;> simp [h, cosh_neg]
  have hint : Integrable (fun p : ℝ × ℝ => θ * p.2 - log (cosh (θ * p.2)))
      (rademacherMeasure.prod Ber((-1 : ℝ), 1, ρ)) :=
    (integrable_bernoulliMeasure _ _ ρ fun s => θ * s - log (cosh (θ * s))).comp_snd _
  rw [integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  refine ⟨hint.congr hae.symm, (integral_congr_ae hae).trans ?_⟩
  have ht : tanh θ = 1 - 2 * ρ :=
    hθ ▸ tanh_artanh ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have h := log_two_sub_binEntropy_tanh θ
  rw [ht, show (1 + (1 - 2 * (ρ : ℝ))) / 2 = 1 - ρ by ring, binEntropy_one_sub] at h
  rw [integral_fun_snd fun s => θ * s - log (cosh (θ * s)), integral_bernoulliMeasure, h]
  simp only [smul_eq_mul, probReal_univ, mul_neg, mul_one, cosh_neg]
  ring

/-- The constant factors of the densities cancel in the weights. -/
private theorem weight_eq_exp_div {J ι : Type*} [Fintype J] [Fintype ι] {θ : ℝ} (hθ : θ ≠ 0)
    (lam : ℝ) (u : J → ℝ) (v : ι → J → ℝ) :
    (∏ j, exp (θ * u j) / cosh θ) ^ (lam / θ) / ((∏ j, exp (θ * u j) / cosh θ) ^ (lam / θ) +
        ∑ μ, (∏ j, exp (θ * v μ j) / cosh θ) ^ (lam / θ)) =
      exp (lam * ∑ j, u j) / (exp (lam * ∑ j, u j) + ∑ μ, exp (lam * ∑ j, v μ j)) := by
  have h (w : J → ℝ) : (∏ j, exp (θ * w j) / cosh θ) ^ (lam / θ) =
      exp (lam * ∑ j, w j) / (cosh θ ^ Fintype.card J) ^ (lam / θ) := by
    rw [prod_div_distrib, prod_const, card_univ, ← exp_sum, ← mul_sum,
      div_rpow (exp_pos _).le (by positivity), ← exp_mul]
    field_simp
  simp only [h, ← sum_div, ← add_div]
  exact div_div_div_cancel_right₀ (by positivity) _ _

/-- The pairs of a sign and its output, from the pattern and the independent reversals. -/
private theorem measurePreserving_pattern_cue (ρ : I) (J : Type*) [Fintype J] :
    MeasurePreserving (fun p : (J → ℝ) × (J → ℝ) => fun j => (p.1 j, p.2 j * p.1 j))
      ((Measure.pi fun _ => rademacherMeasure).prod (Measure.pi fun _ => Ber((-1 : ℝ), 1, ρ)))
      (Measure.pi fun _ => (rademacherMeasure.prod Ber((-1 : ℝ), 1, ρ)).map
        fun p => (p.1, p.2 * p.1)) :=
  (measurePreserving_pi (f := fun _ p => (p.1, p.2 * p.1)) _ _ fun _ =>
    Measurable.measurePreserving (by fun_prop) _).comp
    ((measurePreserving_arrowProdEquivProdArrow ℝ ℝ J (fun _ => rademacherMeasure)
      fun _ => Ber((-1 : ℝ), 1, ρ)).symm _)

/-- **Retrieval of a sign pattern from a cue with random wrong signs.** The pattern `x₀ = w.1.1` is
uniform on `{-1, 1} ^ N`, and the cue `y j = w.1.2 j * x₀ j` has each sign reversed with probability
`ρ ∈ (0, 1 / 2)`, independently. The memory holds `x₀` and at most `exp (a N)` independent uniform
patterns. If `a < log 2 - H(ρ)` and `λ ≥ artanh (1 - 2 ρ)`, then the softmax weight of `x₀` is at
least `1 - exp (-c N)` with probability tending to `1`, for some `c > 0`. -/
theorem exists_tendsto_measureReal_lt_one_sub_weight_rademacher {β : Type*} {l : Filter β}
    {κ J : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (J n)]
    (hJ : Tendsto (fun n => Fintype.card (J n)) l atTop) {ρ : I}
    (hρ : (ρ : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) {a lam : ℝ}
    (hκ : ∀ᶠ n in l, (Fintype.card (κ n) : ℝ) ≤ exp (a * Fintype.card (J n)))
    (ha : a < log 2 - binEntropy ρ) (hlam : artanh (1 - 2 * ρ) ≤ lam) :
    ∃ c > 0, Tendsto (fun n => (((Measure.pi fun _ : J n => rademacherMeasure).prod
      (Measure.pi fun _ : J n => Ber((-1 : ℝ), 1, ρ))).prod
        (Measure.pi fun _ : κ n => Measure.pi fun _ : J n => rademacherMeasure)).real
      {w | exp (-(c * Fintype.card (J n))) < 1 - exp (lam * ∑ j, w.1.1 j * (w.1.2 j * w.1.1 j)) /
        (exp (lam * ∑ j, w.1.1 j * (w.1.2 j * w.1.1 j)) +
          ∑ μ, exp (lam * ∑ j, w.2 μ j * (w.1.2 j * w.1.1 j)))}) l (𝓝 0) := by
  have hρ1 : (ρ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hρ.1, by linarith [hρ.2]⟩
  have hθ : 0 < artanh (1 - 2 * (ρ : ℝ)) :=
    artanh_pos ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  obtain ⟨hint, hI⟩ := integrable_and_integral_log_density hρ1 rfl
  simp only [← log_density_div_integral] at hint hI
  obtain ⟨c, hc, hlim⟩ := exists_tendsto_measureReal_pi_lt_one_sub_weight hJ (by fun_prop)
    (fun z => by positivity) (map_prod_rademacher_bernoulli hρ1) hint hκ (hI ▸ ha)
    ((one_le_div hθ).2 hlam)
  refine ⟨c, hc, hlim.congr fun n => ?_⟩
  simp only [weight_eq_exp_div hθ.ne']
  exact (((measurePreserving_pattern_cue ρ (J n)).prod (.id _)).measureReal_preimage
    (measurableSet_lt (by fun_prop) (by fun_prop)).nullMeasurableSet).symm

/-- **Failure of retrieval from a cue with random wrong signs.** The pattern `x₀ = w.1.1` is uniform
on `{-1, 1} ^ N`, and the cue `y j = w.1.2 j * x₀ j` has each sign reversed with probability
`ρ ∈ (0, 1 / 2)`, independently. The memory holds `x₀` and at least `exp (a N)` independent uniform
patterns. If `a > log 2 - H(ρ)`, then at every coupling `λ ≥ 0` the softmax weight of `x₀` is at
most `exp (-c N)` with probability tending to `1`, for some `c > 0`. -/
theorem exists_tendsto_measureReal_lt_weight_rademacher {β : Type*} {l : Filter β}
    {κ J : β → Type*} [∀ n, Fintype (κ n)] [∀ n, Fintype (J n)]
    (hJ : Tendsto (fun n => Fintype.card (J n)) l atTop) {ρ : I}
    (hρ : (ρ : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 2)) {a lam : ℝ}
    (hκ : ∀ᶠ n in l, exp (a * Fintype.card (J n)) ≤ Fintype.card (κ n))
    (ha : log 2 - binEntropy ρ < a) (hlam : 0 ≤ lam) :
    ∃ c > 0, Tendsto (fun n => (((Measure.pi fun _ : J n => rademacherMeasure).prod
      (Measure.pi fun _ : J n => Ber((-1 : ℝ), 1, ρ))).prod
        (Measure.pi fun _ : κ n => Measure.pi fun _ : J n => rademacherMeasure)).real
      {w | exp (-(c * Fintype.card (J n))) < exp (lam * ∑ j, w.1.1 j * (w.1.2 j * w.1.1 j)) /
        (exp (lam * ∑ j, w.1.1 j * (w.1.2 j * w.1.1 j)) +
          ∑ μ, exp (lam * ∑ j, w.2 μ j * (w.1.2 j * w.1.1 j)))}) l (𝓝 0) := by
  have hρ1 : (ρ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨hρ.1, by linarith [hρ.2]⟩
  have hθ : 0 < artanh (1 - 2 * (ρ : ℝ)) :=
    artanh_pos ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  obtain ⟨hint, hI⟩ := integrable_and_integral_log_density hρ1 rfl
  simp only [← log_density_div_integral] at hint hI
  obtain ⟨c, hc, hlim⟩ := exists_tendsto_measureReal_pi_lt_weight hJ (by fun_prop)
    (fun z => by positivity) (map_prod_rademacher_bernoulli hρ1) hint hκ (hI ▸ ha)
    (div_nonneg hlam hθ.le)
  refine ⟨c, hc, hlim.congr fun n => ?_⟩
  simp only [weight_eq_exp_div hθ.ne']
  exact (((measurePreserving_pattern_cue ρ (J n)).prod (.id _)).measureReal_preimage
    (measurableSet_lt (by fun_prop) (by fun_prop)).nullMeasurableSet).symm

end SpinGlasses
