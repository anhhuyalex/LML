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
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdRealSection
import LeanMachineLearning.ForMathlib.Probability.PiHitting
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Prod.WithDensity

/-!
# Retrieval of a pattern from a noisy cue

A pattern `x₀` of law `Q` is sent through a channel, and `y` is the output. The joint law `ν` of
`(x₀, y)` has a density `K` with respect to `Q ⊗ ρ`. Let `P y = ∫ K (x, y) dQ(x)` be the density of
`y`. The logarithm of `K (x₀, y) / P y` is the *information density*. There are `M` further patterns
`ξ μ`, independent of law `Q` and independent of `(x₀, y)`. The weight of `x₀` at the power `r` is

`w = K (x₀, y) ^ r / (K (x₀, y) ^ r + ∑ μ, K (ξ μ, y) ^ r)`.

For `r = 1` this is the posterior probability of `x₀` among the stored patterns.

* `InformationTheory.measureReal_lt_one_sub_weight_le`: for `r ≥ 1` and `t, δ > 0`,
  `ℙ(1 - w > δ) ≤ ν(K / P < t) + M / (t δ)`;
* `InformationTheory.measureReal_lt_weight_le`: for `r ≥ 0` and `t₁, t₂, η > 0`, `M ≥ 1`,
  `ℙ(w > 2 (t₂ / t₁) ^ r / (M η)) ≤ ν(K / P ∉ [t₁, t₂]) + t₂ η + 4 / (M η)`;
* `InformationTheory.exists_tendsto_measureReal_lt_one_sub_weight` and
  `InformationTheory.exists_tendsto_measureReal_lt_weight`: if the information density divided by
  `N` converges in probability to `I`, then `w ≥ 1 - exp (-c N)` with probability tending to `1`
  when `M ≤ exp (a N)` with `a < I` and `r ≥ 1`, and `w ≤ exp (-c N)` with probability tending to
  `1` when `M ≥ exp (a N)` with `a > I` and `r ≥ 0`.

The bounds for finite `M` have no asymptotic hypothesis. When `Q` and `K` depend on a further random
variable, apply them for each value of this variable and take the mean.

The argument is the one of C. E. Shannon, *A mathematical theory of communication* (1948), for
random codes. The statements for the weights and for every power `r` are not taken from a source.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology

namespace InformationTheory

section Weights

variable {ι : Type*} [Fintype ι] {a : ℝ} {b : ι → ℝ} {r : ℝ}

/-- If the weight of `a` among `a` and the numbers `b i`, at a power `r ≥ 1`, is less than `1 - δ`,
then the sum of the `b i` is at least `δ a`. -/
private theorem mul_le_sum_of_lt_one_sub_weight (ha : 0 < a) (hb : ∀ i, 0 ≤ b i) (hr : 1 ≤ r)
    {δ : ℝ} (h : δ < 1 - a ^ r / (a ^ r + ∑ i, b i ^ r)) : δ * a ≤ ∑ i, b i := by
  by_contra! hlt
  have har : 0 < a ^ r := rpow_pos_of_pos ha r
  have hS : 0 ≤ ∑ i, b i ^ r := sum_nonneg fun i _ => rpow_nonneg (hb i) r
  have hT : 0 ≤ ∑ i, b i := sum_nonneg fun i _ => hb i
  have hδ : δ < 1 := h.trans_le (sub_le_self _ (by positivity))
  have hTa : (∑ i, b i) / a ≤ δ := ((div_lt_iff₀ ha).2 hlt).le
  have h1 : 1 - a ^ r / (a ^ r + ∑ i, b i ^ r) ≤ (∑ i, b i) / a :=
    calc 1 - a ^ r / (a ^ r + ∑ i, b i ^ r)
        = (∑ i, b i ^ r) / (a ^ r + ∑ i, b i ^ r) := by field_simp; ring
      _ ≤ (∑ i, b i ^ r) / a ^ r := by gcongr; linarith
      _ ≤ (∑ i, b i) ^ r / a ^ r := by
          gcongr
          exact Real.sum_rpow_le_rpow_sum univ (fun i _ => hb i) hr
      _ = ((∑ i, b i) / a) ^ r := (div_rpow hT ha.le r).symm
      _ ≤ (∑ i, b i) / a := rpow_le_self_of_le_one (by positivity) (hTa.trans hδ.le) hr
  exact (h.trans_le (h1.trans hTa)).false

/-- If at least `m > 0` of the numbers `b i` are at least `s a`, then the weight of `a` among `a`
and the `b i`, at a power `r ≥ 0`, is at most `(s ^ r m)⁻¹`. -/
private theorem weight_le_of_le_ncard (ha : 0 < a) (hb : ∀ i, 0 ≤ b i) (hr : 0 ≤ r) {s m : ℝ}
    (hs : 0 < s) (hm : 0 < m) (h : m ≤ ({i | s * a ≤ b i}.ncard : ℝ)) :
    a ^ r / (a ^ r + ∑ i, b i ^ r) ≤ (s ^ r * m)⁻¹ := by
  classical
  have har : 0 < a ^ r := rpow_pos_of_pos ha r
  have h1 : m * (s ^ r * a ^ r) ≤ ∑ i, b i ^ r :=
    calc m * (s ^ r * a ^ r) ≤ #{i | s * a ≤ b i} * (s ^ r * a ^ r) := by
          gcongr
          simpa [Set.ncard_eq_toFinset_card'] using h
      _ = ∑ i with s * a ≤ b i, (s * a) ^ r := by
          rw [sum_const, nsmul_eq_mul, mul_rpow hs.le ha.le]
      _ ≤ ∑ i with s * a ≤ b i, b i ^ r := sum_le_sum fun i hi =>
          rpow_le_rpow (by positivity) (mem_filter.1 hi).2 hr
      _ ≤ ∑ i, b i ^ r := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun i _ _ => rpow_nonneg (hb i) r
  calc a ^ r / (a ^ r + ∑ i, b i ^ r) ≤ a ^ r / (m * (s ^ r * a ^ r)) := by
        gcongr
        linarith
    _ = (s ^ r * m)⁻¹ := by field_simp

end Weights

section FiniteSize

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι] {Q : Measure X}
  [IsProbabilityMeasure Q] {ρ : Measure Y} [SFinite ρ] {ν : Measure (X × Y)}
  [IsProbabilityMeasure ν] {K : X × Y → ℝ}

omit [IsProbabilityMeasure Q] [SFinite ρ] in
/-- The joint density is integrable. -/
private theorem integrable_density (hK : Measurable K) (hK0 : ∀ p, 0 ≤ K p)
    (hν : ν = (Q.prod ρ).withDensity fun p => ENNReal.ofReal (K p)) : Integrable K (Q.prod ρ) := by
  refine (lintegral_ofReal_ne_top_iff_integrable hK.aestronglyMeasurable (.of_forall hK0)).1 ?_
  rw [← setLIntegral_univ, ← withDensity_apply _ .univ, ← hν]
  exact measure_ne_top _ _

/-- For almost every output `y` the density `x ↦ K (x, y)` is integrable. -/
private theorem ae_integrable_section (hK : Measurable K) (hK0 : ∀ p, 0 ≤ K p)
    (hν : ν = (Q.prod ρ).withDensity fun p => ENNReal.ofReal (K p)) :
    ∀ᵐ p ∂ν, Integrable (fun x => K (x, p.2)) Q := by
  have h := (Measure.quasiMeasurePreserving_snd (μ := Q) (ν := ρ)).ae
    (integrable_density hK hK0 hν).prod_left_ae
  exact (hν ▸ withDensity_absolutelyContinuous _ _ : ν ≪ Q.prod ρ).ae_le h

/-- The density of the output is positive almost surely, and so is the density of the pair. -/
theorem ae_div_integral_pos (hK : Measurable K) (hK0 : ∀ p, 0 ≤ K p)
    (hν : ν = (Q.prod ρ).withDensity fun p => ENNReal.ofReal (K p)) :
    ∀ᵐ p ∂ν, 0 < K p / ∫ x, K (x, p.2) ∂Q := by
  have h1 : ∀ᵐ p ∂ν, 0 < K p := by
    rw [hν, ae_withDensity_iff hK.ennreal_ofReal]
    exact .of_forall fun p hp => ENNReal.ofReal_ne_zero_iff.1 hp
  have h2 : ∀ᵐ y ∂ν.snd, ∫⁻ x, ENNReal.ofReal (K (x, y)) ∂Q ≠ 0 := by
    rw [hν, MeasureTheory.Measure.snd_withDensity_prod hK.ennreal_ofReal.aemeasurable,
      ae_withDensity_iff hK.ennreal_ofReal.lintegral_prod_left']
    exact .of_forall fun y hy => hy
  filter_upwards [h1, ae_of_ae_map measurable_snd.aemeasurable h2,
    ae_integrable_section hK hK0 hν] with p hp1 hp2 hp3
  rw [← ofReal_integral_eq_lintegral_ofReal hp3 (.of_forall fun x => hK0 _)] at hp2
  exact div_pos hp1 (ENNReal.ofReal_ne_zero_iff.1 hp2)

/-- **A change of measure.** Let `A` be a set of pairs on which `K (x, y) / P y ≤ t`. The
probability that `(x₀, y) ∈ A`, while an independent pattern `x` of law `Q` satisfies `(x, y) ∈ A`
with conditional probability less than `η`, is at most `t η`. -/
private theorem measureReal_mem_and_section_lt_le (hK : Measurable K) (hK0 : ∀ p, 0 ≤ K p)
    (hν : ν = (Q.prod ρ).withDensity fun p => ENNReal.ofReal (K p)) {A : Set (X × Y)}
    (hA : MeasurableSet A) {t η : ℝ} (ht : 0 ≤ t) (hη : 0 ≤ η)
    (hAt : ∀ p ∈ A, K p ≤ t * ∫ x, K (x, p.2) ∂Q) :
    ν.real {p | p ∈ A ∧ Q.real {x | (x, p.2) ∈ A} < η} ≤ t * η := by
  have hsec : Measurable fun y => Q.real {x | (x, y) ∈ A} :=
    (measurable_measure_prodMk_right hA).ennreal_toReal
  have hB : MeasurableSet {p : X × Y | p ∈ A ∧ Q.real {x | (x, p.2) ∈ A} < η} :=
    hA.inter (measurableSet_lt (hsec.comp measurable_snd) measurable_const)
  have hone : ∫⁻ y, ∫⁻ x, ENNReal.ofReal (K (x, y)) ∂Q ∂ρ = 1 := by
    rw [← lintegral_prod_symm' _ hK.ennreal_ofReal, ← setLIntegral_univ,
      ← withDensity_apply _ .univ, ← hν, measure_univ]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [hν, withDensity_apply _ hB, ← lintegral_indicator hB,
    lintegral_prod_symm' _ (hK.ennreal_ofReal.indicator hB)]
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (t * η) * ∫⁻ x, ENNReal.ofReal (K (x, y)) ∂Q ∂ρ := by
        refine lintegral_mono_ae ?_
        filter_upwards [(integrable_density hK hK0 hν).prod_left_ae] with y hy
        rw [← ofReal_integral_eq_lintegral_ofReal hy (.of_forall fun x => hK0 _),
          ← ENNReal.ofReal_mul (by positivity)]
        have hP : 0 ≤ ∫ x, K (x, y) ∂Q := integral_nonneg fun x => hK0 _
        rcases lt_or_ge (Q.real {x | (x, y) ∈ A}) η with h | h
        · calc _ ≤ ∫⁻ x, {x | (x, y) ∈ A}.indicator
                (fun _ => ENNReal.ofReal (t * ∫ x, K (x, y) ∂Q)) x ∂Q := by
                refine lintegral_mono fun x => ?_
                by_cases hx : (x, y) ∈ A
                · simpa [Set.indicator, hx, h] using ENNReal.ofReal_le_ofReal (hAt _ hx)
                · simp [Set.indicator, hx]
            _ = ENNReal.ofReal (t * (∫ x, K (x, y) ∂Q) * Q.real {x | (x, y) ∈ A}) := by
                have hAy : MeasurableSet {x | (x, y) ∈ A} := measurable_prodMk_right hA
                rw [lintegral_indicator_const hAy,
                  ENNReal.ofReal_mul (mul_nonneg ht hP), ofReal_measureReal]
            _ ≤ _ := ENNReal.ofReal_le_ofReal (by
                rw [mul_right_comm]
                gcongr)
        · simp [Set.indicator, h.not_gt]
    _ = ENNReal.ofReal (t * η) := by
        rw [lintegral_const_mul _ hK.ennreal_ofReal.lintegral_prod_left', hone, mul_one]

/-- **Retrieval from a noisy cue, finite size.** With `P y = ∫ K (x, y) dQ(x)`, the weight of the
pattern `x₀` at a power `r ≥ 1` is less than `1 - δ` with probability at most
`ν(K / P < t) + M / (t δ)`, where `M` is the number of the other patterns. -/
theorem measureReal_lt_one_sub_weight_le (hK : Measurable K) (hK0 : ∀ p, 0 ≤ K p)
    (hν : ν = (Q.prod ρ).withDensity fun p => ENNReal.ofReal (K p)) {r t δ : ℝ} (hr : 1 ≤ r)
    (ht : 0 < t) (hδ : 0 < δ) :
    (ν.prod (Measure.pi fun _ : ι => Q)).real
        {q | δ < 1 - K q.1 ^ r / (K q.1 ^ r + ∑ μ, K (q.2 μ, q.1.2) ^ r)} ≤
      ν.real {p | K p / ∫ x, K (x, p.2) ∂Q < t} + Fintype.card ι / (t * δ) := by
  have hS : MeasurableSet {q : (X × Y) × (ι → X) |
      δ < 1 - K q.1 ^ r / (K q.1 ^ r + ∑ μ, K (q.2 μ, q.1.2) ^ r)} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hnull : ν.real {p | ¬ Integrable (fun x => K (x, p.2)) Q} = 0 :=
    (measureReal_eq_zero_iff).2 (ae_integrable_section hK hK0 hν)
  refine (measureReal_prod_le_add hS.nullMeasurableSet
    ({p | K p / ∫ x, K (x, p.2) ∂Q < t} ∪ {p | ¬ Integrable (fun x => K (x, p.2)) Q})
    (by positivity) fun p hp => ?_).trans (add_le_add_left
      ((measureReal_union_le _ _).trans_eq (by rw [hnull, add_zero])) _)
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hp
  obtain ⟨hpt, hint⟩ := hp
  have hP : 0 < ∫ x, K (x, p.2) ∂Q := (integral_nonneg fun x => hK0 _).lt_of_ne' fun h => by
    rw [h, div_zero] at hpt
    exact hpt.not_gt ht
  have hKp : 0 < K p := (mul_pos ht hP).trans_le ((le_div_iff₀ hP).1 hpt)
  have hmean : ∫ ξ : ι → X, ∑ μ, K (ξ μ, p.2) ∂(Measure.pi fun _ => Q) =
      Fintype.card ι * ∫ x, K (x, p.2) ∂Q := by
    rw [integral_finsetSum _ fun μ _ => integrable_comp_eval (μ := fun _ : ι => Q) hint]
    simp_rw [integral_comp_eval (μ := fun _ : ι => Q) hint.aestronglyMeasurable]
    simp
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (f := fun ξ : ι → X => ∑ μ, K (ξ μ, p.2))
    (.of_forall fun ξ : ι → X => sum_nonneg fun μ _ => hK0 (ξ μ, p.2))
    (integrable_finsetSum _ fun μ _ => integrable_comp_eval (μ := fun _ : ι => Q) hint) (δ * K p)
  rw [hmean] at hmarkov
  refine (measureReal_mono fun ξ hξ => mul_le_sum_of_lt_one_sub_weight hKp
    (fun μ => hK0 _) hr hξ).trans (((le_div_iff₀' (by positivity)).2 hmarkov).trans ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ = Fintype.card ι * δ * (t * ∫ x, K (x, p.2) ∂Q) := by ring
    _ ≤ Fintype.card ι * δ * K p := by
        gcongr
        exact (le_div_iff₀ hP).1 hpt
    _ = _ := by ring

/-- **Failure of retrieval from a noisy cue, finite size.** With `P y = ∫ K (x, y) dQ(x)`, the
weight of the pattern `x₀` at a power `r ≥ 0` is larger than `2 (t₂ / t₁) ^ r / (M η)` with
probability at most `ν(K / P ∉ [t₁, t₂]) + t₂ η + 4 / (M η)`, where `M ≥ 1` is the number of the
other patterns. -/
theorem measureReal_lt_weight_le [Nonempty ι] (hK : Measurable K) (hK0 : ∀ p, 0 ≤ K p)
    (hν : ν = (Q.prod ρ).withDensity fun p => ENNReal.ofReal (K p)) {r t₁ t₂ η : ℝ} (hr : 0 ≤ r)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hη : 0 < η) :
    (ν.prod (Measure.pi fun _ : ι => Q)).real
        {q | 2 * (t₂ / t₁) ^ r / (Fintype.card ι * η) <
          K q.1 ^ r / (K q.1 ^ r + ∑ μ, K (q.2 μ, q.1.2) ^ r)} ≤
      ν.real {p | K p / ∫ x, K (x, p.2) ∂Q ∉ Set.Icc t₁ t₂} + t₂ * η +
        4 / (Fintype.card ι * η) := by
  set P : Y → ℝ := fun y => ∫ x, K (x, y) ∂Q
  have hPm : Measurable P := hK.stronglyMeasurable.integral_prod_left'.measurable
  set A : Set (X × Y) := {p | K p / P p.2 ∈ Set.Icc t₁ t₂}
  have hA : MeasurableSet A := (hK.div (hPm.comp measurable_snd)) measurableSet_Icc
  have hP {p : X × Y} (hp : p ∈ A) : 0 < P p.2 :=
    (integral_nonneg fun x => hK0 _).lt_of_ne' fun h => by
      have h1 : t₁ ≤ K p / P p.2 := hp.1
      rw [show P p.2 = 0 from h, div_zero] at h1
      exact h1.not_gt ht₁
  have hM : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hS : MeasurableSet {q : (X × Y) × (ι → X) | 2 * (t₂ / t₁) ^ r / (Fintype.card ι * η) <
      K q.1 ^ r / (K q.1 ^ r + ∑ μ, K (q.2 μ, q.1.2) ^ r)} :=
    measurableSet_lt measurable_const (by fun_prop)
  refine (measureReal_prod_le_add hS.nullMeasurableSet
    (Aᶜ ∪ {p | p ∈ A ∧ Q.real {x | (x, p.2) ∈ A} < η}) (by positivity) fun p hp => ?_).trans
    (add_le_add_left ((measureReal_union_le _ _).trans (add_le_add_right
      (measureReal_mem_and_section_lt_le hK hK0 hν hA ht₂.le hη.le
        fun p hp => (div_le_iff₀ (hP hp)).1 hp.2) _)) _)
  simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hp
  obtain ⟨hpA, hpη⟩ := hp
  have hQη : η ≤ Q.real {x | (x, p.2) ∈ A} := not_lt.1 fun h => hpη ⟨hpA, h⟩
  have hP0 := hP hpA
  have hKp : 0 < K p := (mul_pos ht₁ hP0).trans_le ((le_div_iff₀ hP0).1 hpA.1)
  set m : ℝ := Fintype.card ι * Q.real {x | (x, p.2) ∈ A}
  have hηm : Fintype.card ι * η ≤ m := mul_le_mul_of_nonneg_left hQη hM.le
  have hm : 0 < m := (mul_pos hM hη).trans_le hηm
  have hcheb := measureReal_pi_le_abs_ncard_sub_le (fun _ : ι => Q)
    (fun _ => measurable_prodMk_right (y := p.2) hA) (half_pos hm)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hcheb
  refine (measureReal_mono fun ξ hξ => ?_).trans (hcheb.trans ?_)
  · by_contra hcon
    have h1 : m / 2 ≤ ({μ | (ξ μ, p.2) ∈ A}.ncard : ℝ) := by
      have h2 : |({μ | (ξ μ, p.2) ∈ A}.ncard : ℝ) - m| < m / 2 := lt_of_not_ge hcon
      linarith [(abs_lt.1 h2).1]
    have h3 : m / 2 ≤ ({μ | t₁ / t₂ * K p ≤ K (ξ μ, p.2)}.ncard : ℝ) :=
      h1.trans (Nat.cast_le.2 (Set.ncard_le_ncard fun μ hμ => by
        calc t₁ / t₂ * K p ≤ t₁ / t₂ * (t₂ * P p.2) := by
              gcongr
              exact (div_le_iff₀ hP0).1 hpA.2
          _ = t₁ * P p.2 := by field_simp
          _ ≤ K (ξ μ, p.2) := (le_div_iff₀ hP0).1 hμ.1))
    refine (lt_of_lt_of_le hξ ((weight_le_of_le_ncard hKp (fun μ => hK0 _) hr (by positivity)
      (half_pos hm) h3).trans ?_)).false
    rw [← inv_div t₂ t₁, inv_rpow (by positivity), mul_inv, inv_inv, inv_div, mul_div_assoc',
      mul_comm _ (2 : ℝ)]
    gcongr
  · change m / (m / 2) ^ 2 ≤ _
    calc m / (m / 2) ^ 2 = 4 / m := by field_simp; ring
      _ ≤ _ := by gcongr

end FiniteSize

section Limits

variable {β : Type*} {l : Filter β} {X Y ι : β → Type*} [∀ n, MeasurableSpace (X n)]
  [∀ n, MeasurableSpace (Y n)] [∀ n, Fintype (ι n)] {Q : ∀ n, Measure (X n)}
  [∀ n, IsProbabilityMeasure (Q n)] {ρ : ∀ n, Measure (Y n)} [∀ n, SFinite (ρ n)]
  {ν : ∀ n, Measure (X n × Y n)} [∀ n, IsProbabilityMeasure (ν n)] {K : ∀ n, X n × Y n → ℝ}
  {N : β → ℝ} {a I r : ℝ}

/-- **Retrieval from a noisy cue below the information density.** Let the joint law `ν n` of the
pattern `x₀` and the cue `y` have the density `K n` with respect to `Q n ⊗ ρ n`, and let there be
at most `exp (a N)` further independent patterns of law `Q n`, with `N → ∞`. If the information
density `log (K / P)`, `P y = ∫ K (x, y) dQ(x)`, is at least `(I - ε) N` with probability tending to
`1` for every `ε > 0`, and `a < I`, then for every power `r ≥ 1` the weight of `x₀` is at least
`1 - exp (-c N)` with probability tending to `1`, for some `c > 0`. -/
theorem exists_tendsto_measureReal_lt_one_sub_weight (hN : Tendsto N l atTop)
    (hK : ∀ n, Measurable (K n)) (hK0 : ∀ n p, 0 ≤ K n p)
    (hν : ∀ n, ν n = ((Q n).prod (ρ n)).withDensity fun p => ENNReal.ofReal (K n p))
    (hι : ∀ᶠ n in l, (Fintype.card (ι n) : ℝ) ≤ exp (a * N n)) (haI : a < I) (hr : 1 ≤ r)
    (hinfo : ∀ ε > 0, Tendsto (fun n => (ν n).real
      {p | log (K n p / ∫ x, K n (x, p.2) ∂(Q n)) < (I - ε) * N n}) l (𝓝 0)) :
    ∃ c > 0, Tendsto (fun n => ((ν n).prod (Measure.pi fun _ : ι n => Q n)).real
      {q | exp (-(c * N n)) < 1 - K n q.1 ^ r / (K n q.1 ^ r + ∑ μ, K n (q.2 μ, q.1.2) ^ r)})
      l (𝓝 0) := by
  have hε : 0 < (I - a) / 3 := by linarith
  refine ⟨(I - a) / 3, hε, ?_⟩
  set ε := (I - a) / 3 with hε_def
  have hlim := (hinfo ε hε).add (tendsto_exp_neg_atTop_nhds_zero.comp (hN.const_mul_atTop hε))
  rw [add_zero] at hlim
  refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) (hι.mono fun n hn => ?_) hlim
  refine (measureReal_lt_one_sub_weight_le (hK n) (hK0 n) (hν n) hr
    (exp_pos ((I - ε) * N n)) (exp_pos _)).trans (add_le_add ?_ ?_)
  · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_div_integral_pos (hK n) (hK0 n) (hν n)] with p hp hlt
    exact (log_lt_iff_lt_exp hp).2 hlt
  · rw [← exp_add, div_le_iff₀ (exp_pos _), Function.comp_apply, ← exp_add]
    refine hn.trans (exp_le_exp.2 (le_of_eq ?_))
    rw [hε_def]
    ring

/-- **Failure of retrieval from a noisy cue above the information density.** Let the joint law `ν n`
of the pattern `x₀` and the cue `y` have the density `K n` with respect to `Q n ⊗ ρ n`, and let
there be at least `exp (a N)` further independent patterns of law `Q n`, with `N → ∞`. If the
information density `log (K / P)`, `P y = ∫ K (x, y) dQ(x)`, divided by `N`, converges to `I` in
probability, and `a > I`, then for every power `r ≥ 0` the weight of `x₀` is at most `exp (-c N)`
with probability tending to `1`, for some `c > 0`. -/
theorem exists_tendsto_measureReal_lt_weight (hN : Tendsto N l atTop)
    (hK : ∀ n, Measurable (K n)) (hK0 : ∀ n p, 0 ≤ K n p)
    (hν : ∀ n, ν n = ((Q n).prod (ρ n)).withDensity fun p => ENNReal.ofReal (K n p))
    (hι : ∀ᶠ n in l, exp (a * N n) ≤ Fintype.card (ι n)) (hIa : I < a) (hr : 0 ≤ r)
    (hinfo : ∀ ε > 0, Tendsto (fun n => (ν n).real
      {p | ε * N n < |log (K n p / ∫ x, K n (x, p.2) ∂(Q n)) - I * N n|}) l (𝓝 0)) :
    ∃ c > 0, Tendsto (fun n => ((ν n).prod (Measure.pi fun _ : ι n => Q n)).real
      {q | exp (-(c * N n)) < K n q.1 ^ r / (K n q.1 ^ r + ∑ μ, K n (q.2 μ, q.1.2) ^ r)})
      l (𝓝 0) := by
  obtain ⟨c, hc, hca⟩ : ∃ c > 0, a - I = 4 * c := ⟨(a - I) / 4, by linarith, by ring⟩
  obtain ⟨ε, hε, hεc⟩ : ∃ ε > 0, ε * (1 + r) = c := ⟨c / (1 + r), by positivity, by field_simp⟩
  have hεc' : ε ≤ c := by nlinarith
  have hcN := tendsto_exp_neg_atTop_nhds_zero.comp (hN.const_mul_atTop hc)
  refine ⟨c, hc, ?_⟩
  have hlim := ((hinfo ε hε).add (tendsto_exp_neg_atTop_nhds_zero.comp
    (hN.const_mul_atTop hε))).add (hcN.const_mul 4)
  rw [mul_zero, add_zero, add_zero] at hlim
  refine squeeze_zero' (.of_forall fun n => measureReal_nonneg) ?_ hlim
  filter_upwards [hι, hN.eventually_ge_atTop 0, (tendsto_exp_atTop.comp
    (hN.const_mul_atTop hc)).eventually_ge_atTop 2] with n hn hN0 hn2
  have : Nonempty (ι n) := Fintype.card_pos_iff.1 (Nat.cast_pos.1 ((exp_pos _).trans_le hn))
  have hMη : exp ((4 * c - 2 * ε) * N n) ≤ Fintype.card (ι n) * exp (-((I + 2 * ε) * N n)) :=
    calc exp ((4 * c - 2 * ε) * N n) = exp (a * N n) * exp (-((I + 2 * ε) * N n)) := by
          rw [← exp_add, ← hca]
          ring_nf
      _ ≤ _ := by gcongr
  have hratio : (exp ((I + ε) * N n) / exp ((I - ε) * N n)) ^ r = exp (2 * (ε * r) * N n) := by
    rw [← exp_sub, ← exp_mul]
    ring_nf
  have hδ : 2 * (exp ((I + ε) * N n) / exp ((I - ε) * N n)) ^ r /
      (Fintype.card (ι n) * exp (-((I + 2 * ε) * N n))) ≤ exp (-(c * N n)) := by
    rw [hratio, div_le_iff₀ (mul_pos (Nat.cast_pos.2 Fintype.card_pos) (exp_pos _))]
    calc 2 * exp (2 * (ε * r) * N n) ≤ exp (c * N n) * exp (2 * (ε * r) * N n) := by
          gcongr
          exact hn2
      _ = exp (-(c * N n)) * exp ((4 * c - 2 * ε) * N n) := by
          rw [← exp_add, ← exp_add, ← hεc]
          ring_nf
      _ ≤ _ := by gcongr
  refine (measureReal_mono fun q hq => hδ.trans_lt hq).trans ((measureReal_lt_weight_le (hK n)
    (hK0 n) (hν n) hr (exp_pos _) (exp_pos _) (exp_pos _)).trans (add_le_add (add_le_add ?_ ?_) ?_))
  · refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_div_integral_pos (hK n) (hK0 n) (hν n)] with p hp hnot
    by_contra hle
    have h1 := abs_le.1 (not_lt.1 hle)
    exact hnot ⟨(le_log_iff_exp_le hp).1 (by linarith), (log_le_iff_le_exp hp).1 (by linarith)⟩
  · rw [← exp_add]
    exact exp_le_exp.2 (le_of_eq (by ring))
  · calc 4 / (Fintype.card (ι n) * exp (-((I + 2 * ε) * N n))) ≤ 4 / exp (c * N n) := by
          gcongr
          exact (exp_le_exp.2 (by nlinarith)).trans hMη
      _ = 4 * exp (-(c * N n)) := by rw [exp_neg, div_eq_mul_inv]

end Limits

end InformationTheory
