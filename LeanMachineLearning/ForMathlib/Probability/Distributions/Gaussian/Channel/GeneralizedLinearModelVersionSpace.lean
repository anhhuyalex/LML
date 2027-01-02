/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModel
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.GeneralizedLinearModelMeasurableChannel
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SignLabelExactRecovery
import LeanMachineLearning.ForMathlib.Probability.Distributions.RademacherProduct
import LeanMachineLearning.ForMathlib.Probability.Moments.SignSum.SignSumTail
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The weights that agree with a teacher on all examples

The labels of a generalized linear model without noise are `y k = φ (n⁻¹ᐟ² ∑ i, Φ k i * x i)` for a
function `φ` with finitely many values. The likelihood of the labels is then the mass, under the
prior, of the weights with these labels. This set is called the version space. The free entropy is
the mean of the logarithm of this mass, when the labels come from a teacher whose weights are drawn
from the prior.

For weights `±1` and labels `sign s` the mass is the number of weight vectors that agree with the
teacher on all examples, divided by `2ⁿ`. The replica-symmetric formula gives the limit of the mean
logarithm of this number per weight. This limit is `0` for at least `5 / 4` examples per weight.

## Main results

* `ProbabilityTheory.glmFreeEntropy_label_eq_integral_log`: the free entropy for labels without
  noise.
* `ProbabilityTheory.tendsto_integral_log_card_sign_label`: the number of weight vectors that agree
  with the teacher.
* `ProbabilityTheory.tendsto_integral_log_card_sign_label_zero`: at least `5 / 4` examples per
  weight.

## References

* J. Barbier, F. Krzakala, N. Macris, L. Miolane and L. Zdeborová, *Optimal errors and phase
  transitions in high-dimensional generalized linear models*, PNAS (2019), arXiv:1708.03395.
-/

public section

open MeasureTheory Real Set Filter
open scoped Topology
open TauCeti.Probability (rademacherMeasure)

namespace ProbabilityTheory

/-- The uniform probability of a set is the number of its elements divided by the number of all
points. -/
theorem measureReal_uniformOn_univ_eq_natCard_div {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (s : Set X) :
    (uniformOn (univ : Set X)).real s = Nat.card s / Nat.card X := by
  classical
  have := Fintype.ofFinite X
  rw [← Set.coe_toFinset s, Finset.uniformOn_univ_real_finset, Nat.card_eq_fintype_card (α := X)]
  simp

section Label
variable {κ ι Y : Type*} [Fintype κ] [Fintype ι] [MeasurableSpace Y] [DecidableEq Y]
  {μ : Measure ℝ} {φ : ℝ → Y}

/-- The likelihood of labels without noise is the mass of the weights with these labels. -/
theorem glmLikelihood_label [MeasurableSingletonClass Y] (hφ : Measurable φ) (Φ : Matrix κ ι ℝ)
    (y : κ → Y) :
    glmLikelihood μ (fun y s => if φ s = y then 1 else 0) Φ y = (Measure.pi fun _ : ι => μ).real
      {x | (fun k => φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x i)) = y} := by
  have hm : Measurable fun (x : ι → ℝ) k => φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x i) :=
    .of_eval fun k => hφ.comp (by fun_prop)
  have hs : MeasurableSet
      {x : ι → ℝ | (fun k => φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x i)) = y} :=
    hm (measurableSet_singleton y)
  rw [glmLikelihood_def, ← integral_indicator_one hs]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  by_cases h : (fun k => φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x i)) = y
  · rw [indicator_of_mem (by exact h)]
    exact Finset.prod_eq_one fun k _ => ite_eq_left (congrFun h k)
  · rw [indicator_of_notMem (by exact h)]
    obtain ⟨k, hk⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

/-- **The free entropy for labels without noise.** The teacher `x` is drawn from the prior. The free
entropy is the mean of the logarithm of the prior mass of the weights `x'` that have the same label
as the teacher on every example. -/
theorem glmFreeEntropy_label_eq_integral_log [Finite Y] [MeasurableSingletonClass Y]
    [IsProbabilityMeasure μ] (hφ : Measurable φ) :
    glmFreeEntropy κ ι μ .count (fun y s => if φ s = y then 1 else 0) =
      ∫ Φ : κ → ι → ℝ, ∫ x, log ((Measure.pi fun _ : ι => μ).real
        {x' | ∀ k, φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x' i) =
          φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x i)})
        ∂(Measure.pi fun _ : ι => μ) ∂Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1 := by
  classical
  have := Fintype.ofFinite Y
  rw [glmFreeEntropy_def]
  refine integral_congr_ae (.of_forall fun Φ => ?_)
  have hm : Measurable fun (x : ι → ℝ) k => φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x i) :=
    .of_eval fun k => hφ.comp (by fun_prop)
  have h := integral_comp_eq_sum_measureReal_preimage_singleton
    (μ := Measure.pi fun _ : ι => μ) hm.aemeasurable fun y : κ → Y =>
      log ((Measure.pi fun _ : ι => μ).real
        {x' | (fun k => φ ((√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x' i)) = y})
  simp only [funext_iff] at h
  beta_reduce
  rw [h, Measure.pi_count, integral_count]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [glmLikelihood_label hφ, smul_eq_mul]
  simp only [← funext_iff]
  rfl

end Label

section Sign
variable {κ ι : Type*} [Fintype κ] [Fintype ι]

omit [Fintype κ] in
/-- The number of weight vectors `±1` that have the same label as the teacher `σ` on every example
lies between `1` and `2ⁿ`. -/
theorem natCard_sign_label_mem_Icc (Φ : κ → ι → ℝ) (σ : ι → ℤˣ) :
    (Nat.card {σ' : ι → ℤˣ // ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔
      0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)} : ℝ) ∈ Icc (1 : ℝ) (2 ^ Fintype.card ι) := by
  classical
  constructor
  · have : Nonempty {σ' : ι → ℤˣ // ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔
      0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)} := ⟨σ, fun _ => Iff.rfl⟩
    exact_mod_cast Nat.card_pos (α := {σ' : ι → ℤˣ // _})
  · have h := Nat.card_le_card_of_injective (Subtype.val : {σ' : ι → ℤˣ //
      ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔ 0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)} → _)
        Subtype.val_injective
    rw [Nat.card_eq_fintype_card (α := ι → ℤˣ), Fintype.card_fun, Fintype.card_units_int] at h
    exact_mod_cast h

omit [Fintype κ] in
/-- The number of weight vectors that agree with the teacher is a measurable function of the
design. -/
theorem measurable_natCard_sign_label [Finite κ] (σ : ι → ℤˣ) :
    Measurable fun Φ : κ → ι → ℝ => (Nat.card {σ' : ι → ℤˣ //
      ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔ 0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)} : ℝ) := by
  classical
  simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  refine Finset.measurable_fun_sum _ fun σ' _ => ?_
  have hm (s : ι → ℤˣ) (k : κ) :
      Measurable fun Φ : κ → ι → ℝ => 0 ≤ ∑ i, Φ k i * ((s i : ℤ) : ℝ) :=
    measurableSet_setOfPred.1 (measurableSet_le measurable_const (by fun_prop))
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact .ite (measurableSet_setOfPred.2 (.forall fun k => (hm σ' k).iff (hm σ k))) measurable_const
    measurable_const

/-- The logarithm of the number of weight vectors that agree with the teacher is an integrable
function of the design. -/
theorem integrable_log_natCard_sign_label (σ : ι → ℤˣ) :
    Integrable (fun Φ : κ → ι → ℝ => log (Nat.card {σ' : ι → ℤˣ //
      ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔ 0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)}))
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) := by
  refine .of_bound (measurable_natCard_sign_label σ).log.aestronglyMeasurable
    (log (2 ^ Fintype.card ι)) (.of_forall fun Φ => ?_)
  have hN := natCard_sign_label_mem_Icc Φ σ
  rw [norm_of_nonneg (log_nonneg hN.1)]
  exact log_le_log (by linarith [hN.1]) hN.2

variable (κ ι) in
/-- The mean over the teacher of the logarithm of the number of weight vectors that agree with the
teacher is an integrable function of the design. -/
theorem integrable_integral_log_natCard_sign_label :
    Integrable (fun Φ : κ → ι → ℝ => ∫ σ, log (Nat.card {σ' : ι → ℤˣ //
      ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔ 0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)})
        ∂uniformOn (univ : Set (ι → ℤˣ)))
      (Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) := by
  classical
  simp_rw [integral_fintype Integrable.of_finite]
  exact integrable_finsetSum _ fun σ _ => (integrable_log_natCard_sign_label σ).fun_smul _

/-- **The free entropy for weights `±1` and labels without noise.** It is the mean logarithm of the
number of weight vectors that agree with the teacher on all examples, minus `n log 2`. -/
theorem glmFreeEntropy_sign_label_eq_integral_log_card :
    glmFreeEntropy κ ι rademacherMeasure .count
        (fun (y : ℤˣ) s => if (if 0 ≤ s then 1 else -1) = y then 1 else 0) =
      ∫ Φ : κ → ι → ℝ, ∫ σ, log (Nat.card {σ' : ι → ℤˣ //
        ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔ 0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)})
          ∂uniformOn (univ : Set (ι → ℤˣ)) ∂(Measure.pi fun _ => Measure.pi fun _ =>
            gaussianReal 0 1) - Fintype.card ι * log 2 := by
  classical
  have hp := measurePreserving_coe_uniformOn_pi_rademacherMeasure (κ := ι)
  have he : MeasurableEmbedding fun (σ : ι → ℤˣ) i => ((σ i : ℤ) : ℝ) :=
    hp.measurable.measurableEmbedding fun σ σ' h => funext fun i =>
      Units.ext (Int.cast_injective (congrFun h i))
  have hφ : Measurable fun s : ℝ => if 0 ≤ s then (1 : ℤˣ) else -1 :=
    .ite measurableSet_Ici measurable_const measurable_const
  have hl (s s' : ℝ) : (if 0 ≤ s then (1 : ℤˣ) else -1) = (if 0 ≤ s' then 1 else -1) ↔
      (0 ≤ s ↔ 0 ≤ s') := by
    by_cases h : 0 ≤ s <;> by_cases h' : 0 ≤ s' <;> simp [h, h']
  have hs (x : ℝ) (hx : Fintype.card ι = 0 → x = 0) :
      0 ≤ (√(Fintype.card ι))⁻¹ * x ↔ 0 ≤ x := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · rw [hx h, mul_zero]
    · exact mul_nonneg_iff_of_pos_left (by positivity)
  have hs' (Φ : κ → ι → ℝ) (x : ι → ℝ) (k : κ) :
      0 ≤ (√(Fintype.card ι))⁻¹ * ∑ i, Φ k i * x i ↔ 0 ≤ ∑ i, Φ k i * x i :=
    hs _ fun h => by
      have := Fintype.card_eq_zero_iff.1 h
      exact Finset.sum_of_isEmpty _
  have hN (Φ : κ → ι → ℝ) (σ : ι → ℤˣ) := natCard_sign_label_mem_Icc Φ σ
  have hi := integrable_integral_log_natCard_sign_label κ ι
  have hc := integral_sub hi (integrable_const ((Fintype.card ι : ℝ) * log 2))
  rw [integral_const, probReal_univ, one_smul] at hc
  rw [glmFreeEntropy_label_eq_integral_log hφ, ← hc]
  refine integral_congr_ae (.of_forall fun Φ => ?_)
  beta_reduce
  have hc' := integral_sub (μ := uniformOn (univ : Set (ι → ℤˣ))) (f := fun σ =>
    log (Nat.card {σ' : ι → ℤˣ // ∀ k, 0 ≤ ∑ i, Φ k i * ((σ' i : ℤ) : ℝ) ↔
      0 ≤ ∑ i, Φ k i * ((σ i : ℤ) : ℝ)})) .of_finite
        (integrable_const ((Fintype.card ι : ℝ) * log 2))
  rw [integral_const, probReal_univ, one_smul] at hc'
  rw [← hc', ← hp.integral_comp he]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  beta_reduce
  simp only [hl, hs']
  rw [measureReal_def, ← hp.measure_preimage_emb he, ← measureReal_def]
  rw [← log_pow, ← log_div (by linarith [(hN Φ σ).1]) (by positivity)]
  congr 1
  exact (measureReal_uniformOn_univ_eq_natCard_div _).trans (by
    rw [Nat.card_eq_fintype_card (α := ι → ℤˣ), Fintype.card_fun, Fintype.card_units_int]
    push_cast
    rfl)

end Sign

section Limit
variable {T : Type*} {l : Filter T} {κ ι : T → Type*} [∀ i, Fintype (κ i)] [∀ i, Fintype (ι i)]

/-- **The number of weight vectors `±1` that agree with a teacher.** There are `n` weights and
`m ∼ a n` examples with Gaussian inputs. The mean logarithm of the number of weight vectors that
have the label of the teacher on every example, divided by `n`, tends to `log 2` plus the
replica-symmetric free entropy. -/
theorem tendsto_integral_log_card_sign_label {a : ℝ}
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 a))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * ∫ Φ : κ i → ι i → ℝ, ∫ σ,
      log (Nat.card {σ' : ι i → ℤˣ // ∀ k, 0 ≤ ∑ j, Φ k j * ((σ' j : ℤ) : ℝ) ↔
        0 ≤ ∑ j, Φ k j * ((σ j : ℤ) : ℝ)}) ∂uniformOn (univ : Set (ι i → ℤˣ))
          ∂Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) l
      (𝓝 (log 2 + glmRSFreeEntropy rademacherMeasure .count
        (fun (y : ℤˣ) s => if (if 0 ≤ s then 1 else -1) = y then 1 else 0) a)) := by
  -- the index sets of the weights are nonempty eventually
  have hne : range (Subtype.val : {i // Nonempty (ι i)} → T) ∈ l := by
    filter_upwards [hcard.eventually_ge_atTop 1] with i hi
      using ⟨⟨i, Fintype.card_pos_iff.1 hi⟩, rfl⟩
  have (i : {i // Nonempty (ι i)}) : Nonempty (ι i.val) := i.property
  rw [← map_comap_of_mem hne, tendsto_map'_iff]
  have h := tendsto_glmFreeEntropy_label (T := {i // Nonempty (ι i)}) (κ := fun i => κ i.val)
    (ι := fun i => ι i.val) (μ := rademacherMeasure)
    (φ := fun s : ℝ => if 0 ≤ s then (1 : ℤˣ) else -1)
    (.ite measurableSet_Ici measurable_const measurable_const)
    (TauCeti.integrable_pow_of_ae_abs_le TauCeti.Probability.ae_abs_le_one_rademacherMeasure 2)
    (hlim.comp tendsto_comap) (hcard.comp tendsto_comap)
  refine (h.const_add (log 2)).congr fun i => ?_
  have hi' : (Fintype.card (ι i.val) : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply]
  rw [glmFreeEntropy_sign_label_eq_integral_log_card, mul_sub, inv_mul_cancel_left₀ hi',
    add_sub_cancel]

/-- **At least `5 / 4` examples per weight determine the teacher up to `exp (o(n))` weight
vectors.** The mean logarithm of the number of weight vectors `±1` that agree with the teacher on
all examples, divided by the number of weights, tends to `0`. -/
theorem tendsto_integral_log_card_sign_label_zero {a : ℝ} (ha : 5 / 4 ≤ a)
    (hlim : Tendsto (fun i => (Fintype.card (κ i) : ℝ) / Fintype.card (ι i)) l (𝓝 a))
    (hcard : Tendsto (fun i => Fintype.card (ι i)) l atTop) :
    Tendsto (fun i => (Fintype.card (ι i) : ℝ)⁻¹ * ∫ Φ : κ i → ι i → ℝ, ∫ σ,
      log (Nat.card {σ' : ι i → ℤˣ // ∀ k, 0 ≤ ∑ j, Φ k j * ((σ' j : ℤ) : ℝ) ↔
        0 ≤ ∑ j, Φ k j * ((σ j : ℤ) : ℝ)}) ∂uniformOn (univ : Set (ι i → ℤˣ))
          ∂Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have h := tendsto_integral_log_card_sign_label hlim hcard
  have h0 := ge_of_tendsto' h fun i => mul_nonneg (by positivity) (integral_nonneg fun Φ =>
    integral_nonneg fun σ => log_nonneg (natCard_sign_label_mem_Icc Φ σ).1)
  rwa [le_antisymm (by linarith [glmRSFreeEntropy_sign_label_le_neg_log_two ha]) h0] at h

/-- **The value of the replica-symmetric formula** for weights `±1` and labels without noise is
`-log 2` for `α ≥ 5 / 4`. -/
theorem glmRSFreeEntropy_sign_label_eq_neg_log_two {α : ℝ} (hα : 5 / 4 ≤ α) :
    glmRSFreeEntropy rademacherMeasure .count
      (fun (y : ℤˣ) s => if (if 0 ≤ s then 1 else -1) = y then 1 else 0) α = -log 2 := by
  have h2 : Tendsto (fun n : ℕ => Fintype.card (Fin (n + 1))) atTop atTop := by
    simpa only [Fintype.card_fin] using tendsto_add_atTop_nat 1
  have h1 : Tendsto (fun n : ℕ => (Fintype.card (Fin ⌈α * (n + 1 : ℕ)⌉₊) : ℝ) /
      Fintype.card (Fin (n + 1))) atTop (𝓝 α) := by
    simpa only [Fintype.card_fin, Function.comp_def] using
      ((tendsto_nat_ceil_mul_div_atTop (by linarith : 0 ≤ α)).comp tendsto_natCast_atTop_atTop).comp
        (tendsto_add_atTop_nat 1)
  linarith [tendsto_nhds_unique (tendsto_integral_log_card_sign_label h1 h2)
    (tendsto_integral_log_card_sign_label_zero hα h1 h2)]

end Limit

end ProbabilityTheory
