/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.ContactPointUpperBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EnrichedGibbsMass
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FixedOverlapWeights
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFreshPattern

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
* Without patterns, the restriction to the overlap `s N` is bounded with an external field `lam`.

## Main results

* `SpinGlasses.tendsto_integral_enrichedGibbs_fst_mem_zero`: configurations with very small weights
  have a vanishing Gibbs mass.
* `SpinGlasses.eventually_integral_log_sum_mul_exp_sliceEnergy_le`: the comparison argument.
* `SpinGlasses.cascadeTruncatedMeanLogPartition_zero_t_zero_u_le_of_overlap_one`: the model without
  patterns.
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
      (fun N σ y => hC _ _ _) hm₀ hS hα hM hη ((not_eventually.1 hnot).mono fun _ h => not_le.1 h)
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

/-- **The upper bound for the free energy at a fixed overlap with the teacher.** Let the
overlaps `s N` be attained, and let them converge to `s₀` with `|s₀| < 1`. Let `q` be a step path
on a cascade partition with `s₀² ≤ q 0` and `q (Fin.last r) < 1`. For a real number `lam`, let `S`
bound the model of one spin in the external field `lam`: the value of the recursion that starts from
`log cosh (x + lam) - h_r / 2` is at most `S - ½ ∫₀¹ h(u) q(u) du` for every step path `h`. If
`M N / N → α > 0`, then for every `η > 0`, eventually the mean free energy per spin of the
configurations with the overlap `s N` with the teacher is at most
`α 𝔼 V_{θ, z}(q) + S - lam s₀ + η`. Here `V_{θ, z}(q)` is the value of the recursion with the
terminal function `y ↦ f θ z (s₀ z + √(1 - s₀²) y)` at the path `(q - s₀²) / (1 - s₀²)`, and `z` is
a standard Gaussian variable. -/
theorem eventually_integral_log_sum_overlap_one_le_cascade_stepPath {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {s : ℕ → ℝ} {s₀ : ℝ} (hs₀ : s₀ ^ 2 < 1) (hlims : Tendsto s atTop (𝓝 s₀))
    (hs : ∀ᶠ N in atTop, ∃ σ : Fin N → ℤˣ, overlap[N, (1 : Fin N → ℤˣ), σ] = s N)
    {q : Fin (r + 1) → ℝ} (q0 : s₀ ^ 2 ≤ q 0) (hqm : Monotone q) (hql : q (Fin.last r) < 1)
    {f : Θ → ℝ → ℝ → ℝ} (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) {C : ℝ≥0}
    (hC : ∀ θ z y, |f θ z y| ≤ C) {lam S : ℝ}
    (hS : ∀ h : Fin (r + 1) → ℝ, 0 ≤ h 0 → Monotone h →
      stepPathRecursion (fun x => Real.log (Real.cosh (x + lam)) - h (Fin.last r) / 2)
          (h (Fin.last r)) (r + 1) cascadePartition[r, ζ] (extendFieldPath h) ≤
        S - (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
            (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i)
    {α : ℝ} (hα : 0 < α) {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ)⁻¹ * ∫ x, Real.log ((2 ^ N)⁻¹ * ∑ σ with overlap[N, (1 : Fin N → ℤˣ), σ] = s N,
          Real.exp (∑ a : Fin (M N), resampledEnergy[N, f, (1 : Fin N → ℤˣ)] σ (x a)))
        ∂patternSeqLaw[typedPatternLaw[ν.prod (gaussianReal 0 1), N]] ≤
        α * ∫ θ, stepPathRecursion (fun y => f θ.1 θ.2 (s₀ * θ.2 + √(1 - s₀ ^ 2) * y)) 1 (r + 1)
          cascadePartition[r, ζ] (extendFieldPath fun i => (q i - s₀ ^ 2) / (1 - s₀ ^ 2))
            ∂ν.prod (gaussianReal 0 1) + (S - lam * s₀) + η := by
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
    (S_q := S + (Real.log 2 - lam * s₀ - E + η / 4)) (by
      have hc : Tendsto (fun N : ℕ => Real.log 2 - lam * s N - (N : ℝ)⁻¹ * Real.log
          (#{σ : Fin N → ℤˣ | overlap[N, (1 : Fin N → ℤˣ), σ] = s N} : ℝ)) atTop
          (𝓝 (Real.log 2 - lam * s₀ - E)) := ((hlims.const_mul lam).const_sub _).sub hE
      filter_upwards [hs, eventually_ne_atTop 0, hc.eventually (ge_mem_nhds
        (lt_add_of_pos_right _ (by positivity : 0 < η / 4))),
        tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.log 2 + 2 * |lam|)]
        with N hsN hN hcN hlam L hL b hb hb0 h h0 hm
      refine (cascadeTruncatedMeanLogPartition_zero_t_zero_u_le_of_overlap_one hN hζ0 hζ1 hmono hL
        (fun σ => measurable_sliceEnergy hf (s N) (π N) σ) (fun _ _ => hC _ _ _) (hw N) hsN hlam
        (fun σ hσ => ((hwA N hsN).1 σ hσ).2) (hwA N hsN).2 hb hb0 h0 hm).trans ?_
      gcongr
      linarith [hS h h0 hm]) hα hM (η := η / 4) (by positivity)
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
