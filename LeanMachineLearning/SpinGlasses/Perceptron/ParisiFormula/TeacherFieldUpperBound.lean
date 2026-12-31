/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ContactPointUpperBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EnrichedGibbsMass
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FixedOverlapWeights
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFreshPattern
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.CascadeEnrichedModel
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldPathExtension
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherLabels
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RestrictedLogPartition
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalGrowth
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ZeroTimeTruncation

/-!
# The upper bound for the free energy at a fixed overlap with a teacher

The labels are given by a teacher, and the free energy is restricted to the configurations with the
overlap `s N` with the teacher, where `s N → s₀` and `|s₀| < 1`. The comparison argument of
`ContactPointUpperBound.lean` is applied in this way.

* By `TeacherLabels.lean`, the field of the teacher is a random type `z` that is independent of the
  patterns, and the teacher may be the configuration `1`.
* The comparison argument needs positive weights of all configurations. The configurations with
  other overlaps have weights at most `exp (-N²)`, and their energy is replaced by the energy of a
  configuration with the right overlap. Their Gibbs mass vanishes (`EnrichedGibbsMass.lean`).
* The free energy of one more pattern has a limit that is given by the quantile path of the overlaps
  (`TeacherFreshPattern.lean`).
* Without patterns, the restriction to the overlap `s N` is bounded with an external field. The
  field may depend on the path `h`, if it stays bounded. So the bound is given by the field
  functional at the magnetization `s₀`.

## Main results

* `SpinGlasses.tendsto_integral_enrichedGibbs_fst_mem_zero`: configurations with very small weights
  have a vanishing Gibbs mass.
* `SpinGlasses.eventually_integral_log_sum_mul_exp_sliceEnergy_le`: the comparison argument.
* `SpinGlasses.cascadeTruncatedMeanLogPartition_zero_t_zero_u_le_of_overlap_one`: the model without
  patterns in one external field.
* `SpinGlasses.exists_abs_le_isingFieldFunctionalWithField_add_le`: the external fields that are
  needed for the paths `h` can be chosen bounded.
* `SpinGlasses.eventually_cascadeTruncatedMeanLogPartition_zero_le_of_overlap_one`: the model
  without patterns at the overlaps `s N`.
* `SpinGlasses.eventually_integral_log_sum_overlap_one_le_cascade_stepPath`: the upper bound at a
  fixed overlap.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology Set
open scoped Finset Matrix NNReal ENNReal

namespace SpinGlasses

open scoped IsingPerturbation

/-- The image of a monotone path under `x ↦ max ((x - c) / (1 - c)) 0`. -/
theorem IsMonotonePath.max_sub_div {p : ℝ → ℝ} (hp : IsMonotonePath 1 p) {c : ℝ} (hc : c < 1) :
    IsMonotonePath 1 fun u => max ((p u - c) / (1 - c)) 0 where
  monotoneOn u hu v hv huv := by
    have h1 : 0 < 1 - c := sub_pos.2 hc
    have := hp.monotoneOn hu hv huv
    dsimp only
    gcongr
  mem_Icc u hu := ⟨le_max_right _ _, max_le ((div_le_one (sub_pos.2 hc)).2
    (sub_le_sub_right (hp.mem_Icc u hu).2 c)) zero_le_one⟩

/-- **The mass of the configurations with weights at most `exp (-N²)` vanishes** along models with
bounded parameters. -/
theorem tendsto_integral_enrichedGibbs_fst_mem_zero {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {𝒳 : ℕ → Type*} [∀ N, MeasurableSpace (𝒳 N)] {ρ : ∀ N, Measure (𝒳 N)}
    [∀ N, IsProbabilityMeasure (ρ N)] {f : ∀ N, (Fin N → ℤˣ) → 𝒳 N → ℝ}
    (hf : ∀ N σ, Measurable (f N σ)) {C : ℝ≥0} (hC : ∀ N σ y, |f N σ y| ≤ C)
    {m₀ : ∀ N, (Fin N → ℤˣ) → ℝ} (hm₀ : ∀ N, (∀ σ, 0 < m₀ N σ) ∧ ∑ σ, m₀ N σ = 1)
    {B : ∀ N, Set (Fin N → ℤˣ)}
    (hB : ∀ᶠ N : ℕ in atTop, ∀ σ ∈ B N, m₀ N σ ≤ Real.exp (-(N : ℝ) ^ 2))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {L : ℕ → Finset (Fin r → ℕ)} [∀ k, Nonempty (L k)]
    {t : ℕ → ℝ} {α : ℝ} (ht : ∀ k, t k ∈ Set.Icc 0 α) {h : ℕ → Fin (r + 1) → ℝ} {H : ℝ}
    (hh : ∀ k, 0 ≤ h k 0 ∧ Monotone (h k) ∧ h k (Fin.last r) ≤ H) {b u : ℕ → ℕ × ℕ → ℝ} {K : ℝ}
    (hbu : ∀ k, Summable (b k) ∧ (∀ p, 0 ≤ b k p) ∧ ∀ p, |u k p| ≤ K)
    (hb2 : ∀ᶠ k in atTop, ∑' p, b k p ^ 2 ≤ φ k) :
    Tendsto (fun k => ∫ a, (enrichedGibbs[φ k, f (φ k), configWeight[m₀ (φ k), L k, a.1], h k, b k,
        u k, a.2.1, a.2.2]).real {x | x.1 ∈ B (φ k)}
        ∂(cascadeLaw(ζ).prod ((poissonMeasure (φ k * t k).toNNReal).prod
          enrichedLaw[φ k, L k, ρ (φ k)]))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k => (φ k : ℝ)⁻¹ *
      (Real.log 2 + 2 * (C * α + 3 / 2 * H + 2 * K ^ 2))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => (φ k : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hφ)
    simpa only [zero_mul] using h0.mul_const (Real.log 2 + 2 * (C * α + 3 / 2 * H + 2 * K ^ 2))
  refine squeeze_zero' (.of_forall fun k => integral_nonneg fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [hφ.eventually hB, hφ.eventually_ne_atTop 0, hb2] with k hBk hk hbk
  have h0 : (0 : ℝ) < φ k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hmain := mul_integral_enrichedGibbs_fst_mem_le (ρ := ρ (φ k)) (L := L k) hk hζ0 hζ1 hmono
    (hf _) (hC _) (hm₀ _) hBk (hh k).1 (hh k).2.1 (hbu k).1 (hbu k).2.1 (hbu k).2.2 (ht k).1
  have h1 : C * φ k * t k ≤ C * φ k * α := by gcongr; exact (ht k).2
  have h2 : 3 / 2 * φ k * h k (Fin.last r) ≤ 3 / 2 * φ k * H := by gcongr; exact (hh k).2.2
  have h3 : 2 * K ^ 2 * ∑' p, b k p ^ 2 ≤ 2 * K ^ 2 * φ k := by gcongr
  rw [← div_eq_inv_mul, le_div_iff₀' h0]
  refine le_of_mul_le_mul_left ?_ h0
  linarith

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- The energy of a pattern `((θ, z), y)` at the configuration `σ` with the overlap `s` with the
teacher `τ = 1`, where `z` is the field of the teacher. The field of `σ` is
`s z + N^{-1/2} (σ - s τ) · y`. -/
local notation "sliceEnergy[" N ", " f ", " s ", " π "]" =>
  (fun (σ : Fin N → ℤˣ) y => f (Prod.fst (Prod.fst y)) (Prod.snd (Prod.fst y))
    (s * Prod.snd (Prod.fst y) + (patternField[N, π σ, Prod.snd y] -
      s * patternField[N, (1 : Fin N → ℤˣ), Prod.snd y])))

/-- The energy at a fixed overlap is a measurable function of the pattern. -/
theorem measurable_sliceEnergy {f : Θ → ℝ → ℝ → ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {N : ℕ} (s : ℝ)
    (π : (Fin N → ℤˣ) → Fin N → ℤˣ) (σ : Fin N → ℤˣ) : Measurable (sliceEnergy[N, f, s, π] σ) :=
  hf.comp (by fun_prop : Measurable fun y : (Θ × ℝ) × (Fin N → ℝ) => (y.1.1, y.1.2,
    s * y.1.2 + (patternField[N, π σ, y.2] - s * patternField[N, (1 : Fin N → ℤˣ), y.2])))

/-- **Removing the weights.** The mean free energy of the configurations with the overlap `s` with
the teacher `1` is compared with the free energy of all configurations with positive weights. -/
theorem integral_log_sum_overlap_one_le {f : Θ → ℝ → ℝ → ℝ}
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {C : ℝ≥0}
    (hC : ∀ θ z y, |f θ z y| ≤ C) {N M : ℕ} {s : ℝ}
    (hs : ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s) {w : (Fin N → ℤˣ) → ℝ}
    (hw : ∀ σ, 0 < w σ) (hin : ∀ σ, overlap[N, (1 : Fin N → ℤˣ), σ] = s →
      (2 * (#{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} : ℝ))⁻¹ ≤ w σ)
    {π : (Fin N → ℤˣ) → Fin N → ℤˣ}
    (hπ : ∀ σ, overlap[N, (1 : Fin N → ℤˣ), σ] = s → π σ = σ) :
    ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ with overlap[N, (1 : Fin N → ℤˣ), σ] = s,
          Real.exp (∑ a : Fin M, resampledEnergy[N, f, (1 : Fin N → ℤˣ)] σ (x a)))
        ∂patternSeqLaw[typedPatternLaw[ν.prod (gaussianReal 0 1), N]] ≤
      ∫ x, Real.log (∑ σ, w σ * Real.exp (∑ a : Fin M, sliceEnergy[N, f, s, π] σ (x a)))
        ∂patternSeqLaw[typedPatternLaw[ν.prod (gaussianReal 0 1), N]] +
      (Real.log 2 + Real.log #{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} -
        N * Real.log 2) := by
  obtain ⟨σ₀, hσ₀⟩ := hs
  have hA : Finset.Nonempty {σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} :=
    ⟨σ₀, by simpa using hσ₀⟩
  have hn0 : (0 : ℝ) < #{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} :=
    Nat.cast_pos.2 hA.card_pos
  have h := integral_log_sum_finset_exp_le
    (P := patternSeqLaw[typedPatternLaw[ν.prod (gaussianReal 0 1), N]]) hA hw
    (K := 2 * (#{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} : ℝ) / 2 ^ N)
    (by positivity) (c := (2 ^ N)⁻¹) (by positivity)
    (fun σ hσ => le_trans (le_of_eq (by field_simp)) (hin σ (by simpa using hσ)))
    (E := fun x σ => ∑ a : Fin M, sliceEnergy[N, f, s, π] σ (x a))
    (fun σ => (Finset.measurable_sum _ fun a _ => (measurable_sliceEnergy hf s π σ).comp
      (measurable_pi_apply _)).aemeasurable) (integrable_const (M * (C : ℝ)))
    (ae_of_all _ fun x σ => (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun a _ => hC _ _ _).trans_eq (by simp)))
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul two_ne_zero hn0.ne',
    Real.log_pow] at h
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun x => ?_)) h
  refine congrArg (fun r => Real.log ((2 ^ N)⁻¹ * r)) (Finset.sum_congr rfl fun σ hσ => ?_)
  have hσ' : overlap[N, (1 : Fin N → ℤˣ), σ] = s := by simpa using hσ
  simp only [hπ σ hσ', hσ']

/-- **The comparison argument at a fixed overlap with the teacher.** The map `π N` sends every
configuration to a configuration with the overlap `s N` with the teacher `1`, and the configurations
that are changed by `π N` have weights at most `exp (-N²)`. Let `S_q` bound the model without
patterns as in `exists_enriched_limit_of_frequently_lt`. Then the mean log-partition function per
spin is eventually at most `α 𝔼 V_{θ, z}(q) + S_q + η`, where `V_{θ, z}(q)` is the value of the
recursion with the terminal function `y ↦ f θ z (s₀ z + √(1 - s₀²) y)` at the path
`(q - s₀²) / (1 - s₀²)`. -/
theorem eventually_integral_log_sum_mul_exp_sliceEnergy_le {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {s : ℕ → ℝ} {s₀ : ℝ} (hs₀ : s₀ ^ 2 < 1) (hlims : Tendsto s atTop (𝓝 s₀))
    {q : Fin (r + 1) → ℝ} (q0 : s₀ ^ 2 ≤ q 0) (hqm : Monotone q) (hql : q (Fin.last r) < 1)
    {f : Θ → ℝ → ℝ → ℝ} (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {C : ℝ≥0}
    (hC : ∀ θ z y, |f θ z y| ≤ C) {π : ∀ N, (Fin N → ℤˣ) → Fin N → ℤˣ}
    (hπ : ∀ᶠ N : ℕ in atTop, ∀ σ, overlap[N, (1 : Fin N → ℤˣ), π N σ] = s N)
    {m₀ : ∀ N, (Fin N → ℤˣ) → ℝ} (hm₀ : ∀ N, (∀ σ, 0 < m₀ N σ) ∧ ∑ σ, m₀ N σ = 1)
    (hmπ : ∀ᶠ N : ℕ in atTop, ∀ σ, π N σ ≠ σ → m₀ N σ ≤ Real.exp (-(N : ℝ) ^ 2)) {S_q : ℝ}
    (hS : ∀ᶠ N in atTop, ∀ L : Finset (Fin r → ℕ), (fun _ => 0) ∈ L → ∀ b : ℕ × ℕ → ℝ, Summable b →
      (∀ p, 0 ≤ b p) → ∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h →
      cascadeTruncatedMeanLogPartition typedPatternLaw[ν.prod (gaussianReal 0 1), N] ζ L
          sliceEnergy[N, f, s N, π N] (m₀ N) b 0 h 0 ≤
        N * (S_q - (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
          ((if i.val + 1 ≤ r then ζ i.val else 1) -
            (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i) +
        ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ))
    {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, Real.log (∑ σ, m₀ N σ *
          Real.exp (∑ a : Fin (M N), sliceEnergy[N, f, s N, π N] σ (x a)))
        ∂patternSeqLaw[typedPatternLaw[ν.prod (gaussianReal 0 1), N]] ≤
        α * ∫ θ, stepPathRecursion (fun y => f θ.1 θ.2 (s₀ * θ.2 + √(1 - s₀ ^ 2) * y)) 1 (r + 1)
          cascadePartition[r, ζ] (extendFieldPath fun i => (q i - s₀ ^ 2) / (1 - s₀ ^ 2))
            ∂ν.prod (gaussianReal 0 1) + S_q + η := by
  have hd : 0 < 1 - s₀ ^ 2 := sub_pos.2 hs₀
  have q0' : 0 ≤ q 0 := (sq_nonneg s₀).trans q0
  have hU (N : ℕ) := measurable_sliceEnergy hf (s N) (π N)
  by_contra hnot
  obtain ⟨φ, L, t, h, b, u, H, δ, μ, Γ, p, hφ, hφ0, hL0, ht, hh, hbu, hb2, hμ, hΓ, hgg, hp, htail,
    hδ, hfr⟩ := exists_enriched_limit_of_frequently_lt hζ0 hζ1 hmono q0' hqm hql hU
      (fun N σ y => hC _ _ _) hm₀ hα hM hη (((not_eventually.1 hnot).and_eventually hS).mono
        fun _ h => ⟨h.2, not_le.1 h.1⟩)
  have hLne k : Nonempty (L k) := ⟨⟨_, hL0 k⟩⟩
  have hmass := tendsto_integral_enrichedGibbs_fst_mem_zero (L := L)
    (ρ := fun N => typedPatternLaw[ν.prod (gaussianReal 0 1), N]) hζ0 hζ1 hmono hU
    (fun N σ y => hC _ _ _) hm₀ (B := fun N => {σ | π N σ ≠ σ}) hmπ hφ ht hh hbu hb2
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hφ.eventually (hπ.and
    ((hlims.pow 2).eventually (gt_mem_nhds hs₀))))
  have hsh : Tendsto (fun k : ℕ => k + k₀) atTop atTop := tendsto_add_atTop_nat k₀
  have hst := isStepPath_extendFieldPath hζ0 hζ1 hmono q0' hqm
  have hst' := isStepPath_extendFieldPath hζ0 hζ1 hmono
    (h := fun i => (q i - s₀ ^ 2) / (1 - s₀ ^ 2))
    (div_nonneg (sub_nonneg.2 q0) hd.le) fun i j hij =>
      div_le_div_of_nonneg_right (sub_le_sub_right (hqm hij) _) hd.le
  have hle := integral_monotonePathRecursion_le_of_forall_node
    (ν := ν.prod (gaussianReal 0 1))
    (f := fun (θ : Θ × ℝ) y => f θ.1 θ.2 (s₀ * θ.2 + √(1 - s₀ ^ 2) * y))
    (hf.comp (by fun_prop : Measurable fun x : (Θ × ℝ) × ℝ =>
      (x.1.1, x.1.2, s₀ * x.1.2 + √(1 - s₀ ^ 2) * x.2))) (fun _ _ => hC _ _ _) hst'
    ((extendFieldPath_succ _ (Fin.last r)).trans_le ((div_le_one hd).2 (sub_le_sub_right hql.le _)))
    (hp.isMonotonePath.max_sub_div hs₀) fun j hj => integral_stepPath_le_integral_max_sub_div hst
      hst' hd (fun i hi => by
        rw [extendFieldPath_succ _ ⟨i, hi⟩, extendFieldPath_succ _ ⟨i, hi⟩])
      hp.isMonotonePath.intervalIntegrable hj (htail j hj)
  have hfresh := tendsto_integral_log_integral_exp_teacherField (ν := ν)
    (N := fun k => φ (k + k₀)) (s := fun k => s (φ (k + k₀))) (τ := fun _ => 1)
    (fun k => hφ0 _) (fun k => (hk₀ _ (Nat.le_add_left _ _)).2) hs₀
    (hlims.comp (hφ.comp hsh)) hf hC
    (hG := fun k => measurable_enrichedGibbs_uncurry (hU (φ (k + k₀)))
      (measurable_configWeight (m₀ _) (L (k + k₀))) (h _) (b _) (u _))
    (spin := fun _ => Prod.fst) (spin' := fun k x => π (φ (k + k₀)) x.1)
    (fun k x => (hk₀ _ (Nat.le_add_left _ _)).1 x.1) (hmass.comp hsh)
    (Λ := fun k => (μ (k + k₀)).map fun B l l' => (B l l').1)
    (fun k => by
      rw [ProbabilityMeasure.toMeasure_map, hμ, Measure.map_map (by fun_prop)
        measurable_enrichedOverlapArray]
      rfl)
    (((ProbabilityMeasure.continuous_map (by fun_prop :
      Continuous fun (B : ℕ → ℕ → ℝ × ℝ) l l' => (B l l').1)).tendsto Γ).comp (hΓ.comp hsh)) hgg hp
  linarith [ge_of_tendsto hfresh (hsh.eventually hfr)]

/-- **The model without patterns at a fixed magnetization.** Let `w` be weights that are at most
`n⁻¹` on the `n` configurations with the magnetization per spin `s`, and at most `exp (-N²)` on the
other ones. For every real `lam`, the mean log-partition function without patterns is at most `N`
times `log 2 - lam s - N⁻¹ log n`, plus the sum over the sites of the recursions that start from
`log cosh (x + lam) - h_r / 2`, plus `𝔼[-log ∑_{β ∈ L} v_β]`. -/
theorem cascadeTruncatedMeanLogPartition_zero_t_zero_u_le_of_overlap_one {r N : ℕ} (hN : N ≠ 0)
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {L : Finset (Fin r → ℕ)} (hL : (fun _ => 0) ∈ L)
    {𝒳 : Type*} [MeasurableSpace 𝒳] {ρ : Measure 𝒳} [IsProbabilityMeasure ρ]
    {U : (Fin N → ℤˣ) → 𝒳 → ℝ} (hU : ∀ σ, Measurable (U σ)) {C : ℝ≥0} (hC : ∀ σ y, |U σ y| ≤ C)
    {w : (Fin N → ℤˣ) → ℝ} (hw : (∀ σ, 0 < w σ) ∧ ∑ σ, w σ = 1) {s lam : ℝ}
    (hs : ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s) (hlam : Real.log 2 + 2 * |lam| ≤ N)
    (hin : ∀ σ, overlap[N, (1 : Fin N → ℤˣ), σ] = s → w σ ≤
      (#{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} : ℝ)⁻¹)
    (hout : ∀ σ, overlap[N, (1 : Fin N → ℤˣ), σ] ≠ s → w σ ≤ Real.exp (-(N : ℝ) ^ 2))
    {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0)
    (hm : Monotone h) :
    cascadeTruncatedMeanLogPartition ρ ζ L U w b 0 h 0 ≤
      N * (Real.log 2 - lam * s - (N : ℝ)⁻¹ *
          Real.log #{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s} +
        stepPathRecursion (fun x => Real.log (Real.cosh (x + lam)) - h (Fin.last r) / 2)
          (h (Fin.last r)) (r + 1) cascadePartition[r, ζ] (extendFieldPath h)) +
      ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  refine (cascadeTruncatedMeanLogPartition_zero_t_zero_u_le_of_le_exp (ρ := ρ) hN hζ0 hζ1 hmono hL
    hU hC hw (le_exp_neg_log_card_add_of_overlap_one hN hs hlam hin hout) hb hb0 h0 hm).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_add (N : ℝ), mul_sub (N : ℝ), mul_sub (N : ℝ), mul_inv_cancel_left₀ hN0]
  ring

/-- **The growth of `ℓ(h) + ½ ∫₀¹ h q`** on a cascade partition: it is at most
`√(h r) 𝔼|G| - c h r` plus a constant, where `h r` is the last value of `h`, `c = w (1 - q r) / 2`
and `w` is the length of the last interval of the partition. -/
theorem isingFieldFunctional_add_le_sqrt_mul_add_sub {r : ℕ} {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) {h q : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0) (hm : Monotone h) (hqm : Monotone q) (hql : q (Fin.last r) ≤ 1) :
    isingFieldFunctional (r + 1) cascadePartition[r, ζ] (extendFieldPath h) +
        (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
          (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i ≤
      √(h (Fin.last r)) * ∫ y, |y| ∂gaussianReal 0 1 +
        ∑ p ∈ Finset.Ico 1 (r + 1), Real.log 2 / cascadePartition[r, ζ] p -
        (cascadePartition[r, ζ] (r + 1) - cascadePartition[r, ζ] r) * (1 - q (Fin.last r)) / 2 *
          h (Fin.last r) := by
  set w : Fin (r + 1) → ℝ := fun i =>
    cascadePartition[r, ζ] (i.val + 1) - cascadePartition[r, ζ] i.val with hw
  have hh := isStepPath_extendFieldPath hζ0 hζ1 hmono h0 hm
  have hw0 (i : Fin (r + 1)) : 0 ≤ w i := sub_nonneg.2 (hh.strictMonoOn_weight.monotoneOn
    (Set.mem_Iic.2 i.isLt.le) (Set.mem_Iic.2 i.isLt) (Nat.le_succ _))
  have hi0 (i : Fin (r + 1)) : 0 ≤ h i := h0.trans (hm (Fin.zero_le _))
  have hint : ∫ u in (0 : ℝ)..1, stepPath (r + 1) cascadePartition[r, ζ] (extendFieldPath h) u =
      ∑ i, w i * h i := by
    have h1 := integral_stepPath_extendFieldPath_eq_sum hζ0 hζ1 hmono h0 hm 0
    simpa only [Fin.val_zero, hh.weight_zero, Fin.zero_le, ↓reduceIte, mul_one] using h1
  have hsum : ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
      (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i =
        ∑ i, w i * q i * h i := rfl
  have hle : ∑ i, w i * q i * h i ≤ q (Fin.last r) * ∑ i, w i * h i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hqm (Fin.le_last i)) (hw0 i)) (hi0 i)).trans_eq (by ring)
  have hlast : w (Fin.last r) * h (Fin.last r) ≤ ∑ i, w i * h i :=
    Finset.single_le_sum (f := fun i => w i * h i)
      (fun i _ => mul_nonneg (hw0 i) (hi0 i)) (Finset.mem_univ _)
  have hℓ := isingFieldFunctional_le_sqrt_mul_add_sub hh
  have h1 : extendFieldPath h 1 = h 0 := extendFieldPath_succ h 0
  rw [hint, h1] at hℓ
  have hsqrt : √(h 0) * ∫ y, |y| ∂gaussianReal 0 1 ≤
      √(h (Fin.last r)) * ∫ y, |y| ∂gaussianReal 0 1 := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (hm (Fin.zero_le _))) (integral_nonneg fun _ => abs_nonneg _)
  have hlast' := mul_le_mul_of_nonneg_left hlast
    (show 0 ≤ (1 - q (Fin.last r)) / 2 by linarith)
  have e1 : (cascadePartition[r, ζ] (r + 1) - cascadePartition[r, ζ] r) * (1 - q (Fin.last r)) / 2 *
      h (Fin.last r) = (1 - q (Fin.last r)) / 2 * (w (Fin.last r) * h (Fin.last r)) := by
    simp only [hw, Fin.val_last]
    ring
  rw [hsum, e1]
  nlinarith

/-- **Large paths do not count.** For a path `q` with `0 ≤ q` and `q (Fin.last r) < 1` and every
number `S` there is `H` such that `ℓ(h) + ½ ∫₀¹ h q ≤ S` for all paths `h` whose last value is at
least `H`. -/
theorem exists_forall_isingFieldFunctional_add_le {r : ℕ} {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) {q : Fin (r + 1) → ℝ}
    (q0 : 0 ≤ q 0) (hqm : Monotone q) (hql : q (Fin.last r) < 1) (S : ℝ) :
    ∃ H : ℝ, ∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h → H ≤ h (Fin.last r) →
      isingFieldFunctional (r + 1) cascadePartition[r, ζ] (extendFieldPath h) +
        (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
          (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i ≤ S := by
  set c := (cascadePartition[r, ζ] (r + 1) - cascadePartition[r, ζ] r) *
    (1 - q (Fin.last r)) / 2 with hcdef
  have hc : 0 < c := by
    have hw := (isStepPath_extendFieldPath hζ0 hζ1 hmono (h := q) q0 hqm).strictMonoOn_weight
      (Set.mem_Iic.2 r.le_succ) (Set.mem_Iic.2 le_rfl) (Nat.lt_succ_self r)
    exact div_pos (mul_pos (sub_pos.2 hw) (sub_pos.2 hql)) two_pos
  set A := ∫ y, |y| ∂gaussianReal 0 1
  set B := ∑ p ∈ Finset.Ico 1 (r + 1), Real.log 2 / cascadePartition[r, ζ] p
  have hlim : Tendsto (fun x : ℝ => √x * (c * √x + -A)) atTop atTop :=
    Real.tendsto_sqrt_atTop.atTop_mul_atTop₀
      (tendsto_atTop_add_const_right _ _ (Real.tendsto_sqrt_atTop.const_mul_atTop hc))
  obtain ⟨H, hH⟩ := eventually_atTop.1 (hlim.eventually_ge_atTop (B - S))
  refine ⟨H, fun h h0 hm hbig => ?_⟩
  have hx : 0 ≤ h (Fin.last r) := h0.trans (hm (Fin.zero_le _))
  have h1 := hH _ hbig
  have h2 : √(h (Fin.last r)) * (c * √(h (Fin.last r)) + -A) =
      c * h (Fin.last r) - √(h (Fin.last r)) * A := by
    linear_combination c * Real.mul_self_sqrt hx
  refine (isingFieldFunctional_add_le_sqrt_mul_add_sub hζ0 hζ1 hmono h0 hm hqm hql.le).trans ?_
  rw [← hcdef]
  linarith

/-- **The fields can be chosen bounded.** Let `ℓ_m(h) + ½ ∫₀¹ h q ≤ S` for all paths `h`, where
`ℓ_m` is the field functional at the magnetization `m`. Then there is `Λ` such that every path `h`
has a field `lam` with `|lam| ≤ Λ` and `ℓ_lam(h) - lam m + ½ ∫₀¹ h q ≤ S`. -/
theorem exists_abs_le_isingFieldFunctionalWithField_add_le {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {q : Fin (r + 1) → ℝ} (q0 : 0 ≤ q 0) (hqm : Monotone q) (hql : q (Fin.last r) < 1) {m S : ℝ}
    (hm1 : m ∈ Set.Ioo (-1 : ℝ) 1)
    (hS : ∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h →
      magnetizationFieldFunctional (r + 1) cascadePartition[r, ζ] (extendFieldPath h) m +
        (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
          (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i ≤ S) :
    ∃ Λ : ℝ, ∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h → ∃ lam : ℝ, |lam| ≤ Λ ∧
      isingFieldFunctionalWithField (r + 1) cascadePartition[r, ζ] (extendFieldPath h) lam -
          lam * m +
        (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
          (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i ≤ S := by
  obtain ⟨H, hH⟩ := exists_forall_isingFieldFunctional_add_le hζ0 hζ1 hmono q0 hqm hql S
  have hm' : 0 < 1 - |m| := sub_pos.2 (abs_lt.2 hm1)
  refine ⟨max 0 ((Real.log 2 + H / 2) / (1 - |m|)), fun h h0 hm => ?_⟩
  have hh := isStepPath_extendFieldPath hζ0 hζ1 hmono h0 hm
  rcases le_total H (h (Fin.last r)) with hbig | hsmall
  · refine ⟨0, by simp, ?_⟩
    rw [isingFieldFunctionalWithField_zero hh, zero_mul, sub_zero]
    exact hH h h0 hm hbig
  · refine ⟨magnetizationField (r + 1) cascadePartition[r, ζ] (extendFieldPath h) m, ?_, ?_⟩
    · have hlast : extendFieldPath h (r + 1) = h (Fin.last r) := extendFieldPath_succ h (Fin.last r)
      refine le_max_of_le_right ((abs_magnetizationField_le hh hm1).trans ?_)
      rw [hlast]
      gcongr
    · rw [← magnetizationFieldFunctional_eq _ _ _ hm1]
      exact hS h h0 hm

/-- **The model without patterns at the overlaps `s N`.** Let every path `h` have a field `lam` with
`|lam| ≤ Λ` and `ℓ_lam(h) - lam s₀ + ½ ∫₀¹ h q ≤ S`, and let `s N → s₀`. Then for large `N`, the
mean log-partition function without patterns is at most `N` times
`S + log 2 - H(s₀) - ½ ∫₀¹ h q + η`, plus `𝔼[-log ∑_{β ∈ L} v_β]`, where `H(s₀)` is the binary
entropy of `(1 + s₀) / 2`. -/
theorem eventually_cascadeTruncatedMeanLogPartition_zero_le_of_overlap_one {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {s : ℕ → ℝ} {s₀ : ℝ} (hlims : Tendsto s atTop (𝓝 s₀))
    (hs : ∀ᶠ N in atTop, ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N)
    {f : Θ → ℝ → ℝ → ℝ} (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {C : ℝ≥0}
    (hC : ∀ θ z y, |f θ z y| ≤ C) {π : ∀ N, (Fin N → ℤˣ) → Fin N → ℤˣ}
    {m₀ : ∀ N, (Fin N → ℤˣ) → ℝ} (hm₀ : ∀ N, (∀ σ, 0 < m₀ N σ) ∧ ∑ σ, m₀ N σ = 1)
    (hin : ∀ N, (∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N) →
      ∀ σ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N →
        m₀ N σ ≤ (#{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s N} : ℝ)⁻¹)
    (hout : ∀ N, (∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N) →
      ∀ σ, overlap[N, (1 : Fin N → ℤˣ), σ] ≠ s N → m₀ N σ ≤ Real.exp (-(N : ℝ) ^ 2))
    {q : Fin (r + 1) → ℝ} {S Λ : ℝ}
    (hΛ : ∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h → ∃ lam : ℝ, |lam| ≤ Λ ∧
      isingFieldFunctionalWithField (r + 1) cascadePartition[r, ζ] (extendFieldPath h) lam -
          lam * s₀ +
        (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
          (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i ≤ S)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ L : Finset (Fin r → ℕ), (fun _ => 0) ∈ L → ∀ b : ℕ × ℕ → ℝ, Summable b →
      (∀ p, 0 ≤ b p) → ∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h →
      cascadeTruncatedMeanLogPartition typedPatternLaw[ν.prod (gaussianReal 0 1), N] ζ L
          sliceEnergy[N, f, s N, π N] (m₀ N) b 0 h 0 ≤
        N * (S + (Real.log 2 - Real.binEntropy ((1 + s₀) / 2) + η) -
          (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
            (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i) +
        ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) := by
  have hE := tendsto_inv_mul_log_card_filter_overlap_one hlims hs
  have hc : Tendsto (fun N : ℕ => Real.log 2 + Λ * |s N - s₀| - (N : ℝ)⁻¹ * Real.log
      (#{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s N} : ℝ)) atTop
      (𝓝 (Real.log 2 - Real.binEntropy ((1 + s₀) / 2))) := by
    simpa using (((hlims.sub_const s₀).abs.const_mul Λ).const_add (Real.log 2)).sub hE
  filter_upwards [hs, eventually_ne_atTop 0, hc.eventually (ge_mem_nhds
    (lt_add_of_pos_right _ hη)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.log 2 + 2 * Λ)]
    with N hsN hN hcN hΛN L hL b hb hb0 h h0 hm
  obtain ⟨lam, hlam, hle⟩ := hΛ h h0 hm
  have hh := isStepPath_extendFieldPath hζ0 hζ1 hmono h0 hm
  have hlast : extendFieldPath h (r + 1) = h (Fin.last r) := extendFieldPath_succ h (Fin.last r)
  rw [isingFieldFunctionalWithField_eq_stepPathRecursion hh hlast.le] at hle
  refine (cascadeTruncatedMeanLogPartition_zero_t_zero_u_le_of_overlap_one hN hζ0 hζ1 hmono hL
    (fun σ => measurable_sliceEnergy hf (s N) (π N) σ) (fun _ _ => hC _ _ _) (hm₀ N) hsN
    (by linarith : Real.log 2 + 2 * |lam| ≤ N) (hin N hsN) (hout N hsN) hb hb0 h0 hm).trans ?_
  have h1 : lam * s₀ - lam * s N ≤ Λ * |s N - s₀| := by
    refine (le_abs_self _).trans ?_
    rw [← mul_sub, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hlam (abs_nonneg _)
  gcongr
  linarith

/-- **The upper bound for the free energy at a fixed overlap with the teacher.** Let the
overlaps `s N` be attained, and let them converge to `s₀` with `|s₀| < 1`. Let `q` be a step path
on a cascade partition with `s₀² ≤ q 0` and `q (Fin.last r) < 1`. Let `S` be a bound with
`ℓ_{s₀}(h) + ½ ∫₀¹ h(u) q(u) du ≤ S` for every step path `h` on the partition, where `ℓ_{s₀}` is
the field functional at the magnetization `s₀` (`magnetizationFieldFunctional`). If
`M N / N → α > 0`, then for every `η > 0`, eventually the mean free energy per spin of the
configurations with the overlap `s N` with the teacher is at most `α 𝔼 V_{θ, z}(q) + S + η`. Here
`V_{θ, z}(q)` is the value of the recursion with the terminal function
`y ↦ f θ z (s₀ z + √(1 - s₀²) y)` at the path `(q - s₀²) / (1 - s₀²)`, and `z` is a standard
Gaussian variable. In the proof the external field depends on `h`. -/
theorem eventually_integral_log_sum_overlap_one_le_cascade_stepPath {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {s : ℕ → ℝ} {s₀ : ℝ} (hs₀ : s₀ ^ 2 < 1) (hlims : Tendsto s atTop (𝓝 s₀))
    (hs : ∀ᶠ N in atTop, ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N)
    {q : Fin (r + 1) → ℝ} (q0 : s₀ ^ 2 ≤ q 0) (hqm : Monotone q) (hql : q (Fin.last r) < 1)
    {f : Θ → ℝ → ℝ → ℝ} (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {C : ℝ≥0}
    (hC : ∀ θ z y, |f θ z y| ≤ C) {S : ℝ}
    (hS : ∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h →
      magnetizationFieldFunctional (r + 1) cascadePartition[r, ζ] (extendFieldPath h) s₀ +
        (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
          (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i ≤ S)
    {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ with overlap[N, (1 : Fin N → ℤˣ), σ] = s N,
          Real.exp (∑ a : Fin (M N), resampledEnergy[N, f, (1 : Fin N → ℤˣ)] σ (x a)))
        ∂patternSeqLaw[typedPatternLaw[ν.prod (gaussianReal 0 1), N]] ≤
        α * ∫ θ, stepPathRecursion (fun y => f θ.1 θ.2 (s₀ * θ.2 + √(1 - s₀ ^ 2) * y)) 1 (r + 1)
          cascadePartition[r, ζ] (extendFieldPath fun i => (q i - s₀ ^ 2) / (1 - s₀ ^ 2))
            ∂ν.prod (gaussianReal 0 1) + S + η := by
  have hs1 : s₀ ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one s₀).1 hs₀)
  obtain ⟨Λ, hΛ⟩ := exists_abs_le_isingFieldFunctionalWithField_add_le hζ0 hζ1 hmono
    ((sq_nonneg s₀).trans q0) hqm hql hs1 hS
  set E := Real.binEntropy ((1 + s₀) / 2)
  have hE := tendsto_inv_mul_log_card_filter_overlap_one hlims hs
  choose w hw hwA using fun N => exists_pos_sum_eq_one_overlap_one N (s N)
  have hπex (N : ℕ) : ∃ π : (Fin N → ℤˣ) → Fin N → ℤˣ,
      (∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N) →
        (∀ σ, overlap[N, (1 : Fin N → ℤˣ), π σ] = s N) ∧
          ∀ σ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N → π σ = σ := by
    by_cases h : ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N
    · obtain ⟨σ₀, hσ₀⟩ := h
      refine ⟨fun σ => if overlap[N, (1 : Fin N → ℤˣ), σ] = s N then σ else σ₀, fun _ =>
        ⟨fun σ => ?_, fun σ hσ => ite_eq_left hσ⟩⟩
      dsimp only
      split_ifs with hσ
      exacts [hσ, hσ₀]
    · exact ⟨id, fun h' => absurd h' h⟩
  choose π hπ using hπex
  have hmain := eventually_integral_log_sum_mul_exp_sliceEnergy_le (ν := ν) hζ0 hζ1 hmono hs₀ hlims
    q0 hqm hql hf hC (π := π) (hs.mono fun N h => (hπ N h).1) hw
    (hs.mono fun N h σ hσ => (hwA N h).2 σ fun h' => hσ ((hπ N h).2 σ h'))
    (S_q := S + (Real.log 2 - E + η / 4))
    (eventually_cascadeTruncatedMeanLogPartition_zero_le_of_overlap_one (ν := ν) hζ0 hζ1 hmono
      hlims hs hf hC (π := π) hw (fun N hN σ hσ => ((hwA N hN).1 σ hσ).2) (fun N hN => (hwA N hN).2)
      hΛ (by positivity : 0 < η / 4)) hα hM (η := η / 4) (by positivity)
  have hc : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * Real.log 2 + (N : ℝ)⁻¹ * Real.log
      (#{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s N} : ℝ))
      atTop (𝓝 E) := by
    simpa only [zero_mul, zero_add, Pi.inv_apply] using
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.mul_const (Real.log 2)).add hE
  filter_upwards [hmain, hs, eventually_ne_atTop 0, hc.eventually (ge_mem_nhds
    (lt_add_of_pos_right _ (by positivity : 0 < η / 2)))] with N hN hsN hN0 hcN
  have h := integral_log_sum_overlap_one_le (ν := ν) (M := M N) hf hC hsN (hw N).1
    (fun σ hσ => ((hwA N hsN).1 σ hσ).1) (hπ N hsN).2
  have hN1 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  have h' := mul_le_mul_of_nonneg_left h (inv_pos.2 hN1).le
  rw [mul_add, mul_sub, mul_add, inv_mul_cancel_left₀ hN1.ne'] at h'
  linarith

end SpinGlasses
