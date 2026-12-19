/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.EnrichedModel
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalGrowth

/-!
# Cascade-averaged finite-leaf enriched model

This file connects the deterministic-weight finite-leaf enriched model (`EnrichedModel.lean`) with
a depth-`r` Ruelle probability cascade (`cascadeLaw(ζ)`). For a finite nonempty subset of leaves
`L ⊆ Fin r → ℕ`, we restrict and renormalize the cascade weights to `L` (`truncatedCascadeWeight`),
and average the enriched log-partition function over `cascadeLaw(ζ)`
(`cascadeTruncatedMeanLogPartition`).

## Main declarations

* `SpinGlasses.truncatedCascadeWeight`: normalized restriction of `cascadeWeight(r, u; ·)` to a
  finite nonempty leaf set `L`.
* `SpinGlasses.extendFieldPath`: extension of `h : Fin (r + 1) → ℝ` to `ℕ → ℝ` with `h_ext 0 = 0`
  and `h_ext (i + 1) = h i` for `i ≤ r`.
* `SpinGlasses.integrable_log_cascadeWeight_zero` and
  `SpinGlasses.tendsto_integral_neg_log_sum_cascadeWeight`: the expected truncation penalty
  `𝔼[-log ∑_{β ∈ L} cascadeWeight(r, u; β)]` is finite and tends to `0` as `L → atTop`.
* `SpinGlasses.abs_enrichedMeanLogPartition_le_of_prob`: uniform bound on
  `|enrichedMeanLogPartition|` over any probability weight vector `w`.
* `SpinGlasses.cascadeTruncatedMeanLogPartition`: the cascade-averaged finite-leaf enriched mean
  log-partition function.
* `SpinGlasses.cascadeTruncatedMeanLogPartition_zero_t_zero_u_le`: at `t = 0, u = 0`, the
  cascade-averaged truncated mean log-partition function is at most `N * ℓ(h)` plus the expected
  truncation penalty `𝔼[-log ∑_{β ∈ L} cascadeWeight(r, u; β)]`.
* `SpinGlasses.cascadeTruncatedMeanLogPartition_zero_eq_poisson_perceptronFreeEnergy`: at `h = 0`,
  `u = 0`, it equals the expected Poissonized perceptron free energy.
* `SpinGlasses.abs_cascadeTruncatedMeanLogPartition_sub_t_le`,
  `SpinGlasses.abs_cascadeTruncatedMeanLogPartition_sub_hu_le`,
  `SpinGlasses.cascadeTruncatedMeanLogPartition_mem_Icc_of_perturbation`: continuity in `(t, h, u)`
  and perturbation bounds inherited from `EnrichedModel.lean`.
* `SpinGlasses.hasDerivAt_cascadeTruncatedMeanLogPartition_t`,
  `SpinGlasses.hasDerivWithinAt_Ici_cascadeTruncatedMeanLogPartition_h`: derivatives in `t > 0`
  and in `h` (right directional derivative at `0`) for the cascade-averaged model (Lemma 5.3).
* `SpinGlasses.cascadeComparisonFunctional`,
  `SpinGlasses.continuousOn_cascadeComparisonFunctional`,
  `SpinGlasses.cascadeComparisonFunctional_zero_t_ge`,
  `SpinGlasses.cascadeComparisonFunctional_top_face_ge`: the penalized comparison functional
  `J_N(t, h, u)` of Eq. (5.9), its continuity on the compact box, and its lower bounds on the
  excluded faces `t = 0` and `h_r = H` (Lemma 5.4, Eq. (5.11)).

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 5.1–5.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Filter Topology
open scoped Matrix NNReal ENNReal

namespace SpinGlasses

section TruncatedCascadeWeights

/-- Normalized truncated cascade weights on a finite nonempty set of leaves `L ⊆ Fin r → ℕ`,
with a fallback uniform weight on the null event where the total weight on `L` is not positive. -/
noncomputable def truncatedCascadeWeight {r : ℕ} (L : Finset (Fin r → ℕ))
    (u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) (α : L) : ℝ :=
  if 0 < ∑ β ∈ L, cascadeWeight(r, u; β) then
    cascadeWeight(r, u; α.1) / ∑ β ∈ L, cascadeWeight(r, u; β)
  else
    (L.card : ℝ)⁻¹

theorem truncatedCascadeWeight_pos {r : ℕ} {L : Finset (Fin r → ℕ)} [Nonempty L]
    {u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u; α)) (α : L) :
    0 < truncatedCascadeWeight L u α := by
  have hL : L.Nonempty := Finset.nonempty_coe_sort.1 inferInstance
  have hS : 0 < ∑ β ∈ L, cascadeWeight(r, u; β) := Finset.sum_pos (fun β _ => hpos β) hL
  simp only [truncatedCascadeWeight, hS, ↓reduceIte]
  exact div_pos (hpos α.1) hS

theorem sum_truncatedCascadeWeight {r : ℕ} {L : Finset (Fin r → ℕ)} [Nonempty L]
    (u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) :
    ∑ α : L, truncatedCascadeWeight L u α = 1 := by
  have hL : L.Nonempty := Finset.nonempty_coe_sort.1 inferInstance
  by_cases hS : 0 < ∑ β ∈ L, cascadeWeight(r, u; β)
  · simp only [truncatedCascadeWeight, hS, ↓reduceIte, ← Finset.sum_div]
    rw [Finset.sum_coe_sort L (fun α => cascadeWeight(r, u; α)), div_self hS.ne']
  · simp only [truncatedCascadeWeight, hS, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hL.card_ne_zero)

theorem measurable_truncatedCascadeWeight {r : ℕ} (L : Finset (Fin r → ℕ)) (α : L) :
    Measurable fun u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ => truncatedCascadeWeight L u α := by
  unfold truncatedCascadeWeight
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (by fun_prop) measurable_const

/-- **Integrability of `log (cascadeWeight(r, u; 0))`** for a depth-`r` Ruelle cascade. -/
theorem integrable_log_cascadeWeight_zero {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) :
    Integrable (fun u => Real.log (cascadeWeight(r, u; (fun _ : Fin r => (0 : ℕ)))))
      cascadeLaw(ζ) := by
  have htot := integrable_log_tsum_cascade hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))
  have hnum : Integrable (fun u =>
      ∑ i : Fin r, Real.log (leafLabel u (fun _ : Fin r => (0 : ℕ)) i).toReal) cascadeLaw(ζ) := by
    refine integrable_finsetSum _ fun i _ => ?_
    have hv := hasLaw_cascade_vertex (HasLaw.id (μ := cascadeLaw(ζ)))
      ⟨i.val, Fin.take i.val i.isLt.le (fun _ : Fin r => (0 : ℕ))⟩
    exact hv.integrable_log_zero (hζ0 i.val i.isLt) (hζ1 i.val i.isLt)
  refine (hnum.sub htot).congr ?_
  filter_upwards [ae_cascade_pos_and_tsum_lt_top hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))]
    with u hu
  have h0_ne : (∏ i : Fin r, leafLabel u (fun _ : Fin r => (0 : ℕ)) i) ≠ 0 := hu.1 _
  have hsum_ne0 : (∑' β : Fin r → ℕ, ∏ i, leafLabel u β i) ≠ 0 :=
    fun h => h0_ne (tsum_eq_zero_iff.1 h _)
  have hsum_top : (∑' β : Fin r → ℕ, ∏ i, leafLabel u β i) ≠ ∞ := hu.2.ne
  have hprod_top : (∏ i : Fin r, leafLabel u (fun _ : Fin r => (0 : ℕ)) i) ≠ ∞ :=
    ne_top_of_le_ne_top hsum_top (le_tsum (fun β : Fin r → ℕ => ∏ i, leafLabel u β i) _)
  have hi_ne0 : ∀ i : Fin r, leafLabel u (fun _ : Fin r => (0 : ℕ)) i ≠ 0 :=
    fun i hi => h0_ne (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have hi_top : ∀ i : Fin r, leafLabel u (fun _ : Fin r => (0 : ℕ)) i ≠ ∞ := fun i hi =>
    hprod_top (by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi]
      exact ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun j _ => hi_ne0 j))
  simp only [Pi.sub_apply]
  rw [ENNReal.toReal_div,
    Real.log_div (ENNReal.toReal_ne_zero.2 ⟨h0_ne, hprod_top⟩)
      (ENNReal.toReal_ne_zero.2 ⟨hsum_ne0, hsum_top⟩),
    ENNReal.toReal_prod,
    Real.log_prod fun i _ => ENNReal.toReal_ne_zero.2 ⟨hi_ne0 i, hi_top i⟩]
  rfl

/-- **Integrability of `-log ∑_{β ∈ L} cascadeWeight(r, u; β)`** whenever `(fun _ => 0) ∈ L`. -/
theorem integrable_neg_log_sum_cascadeWeight {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} (h0L : (fun _ : Fin r => (0 : ℕ)) ∈ L) :
    Integrable (fun u => -Real.log (∑ β ∈ L, cascadeWeight(r, u; β))) cascadeLaw(ζ) := by
  have hae := ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))
  have hlog0 := integrable_log_cascadeWeight_zero hζ0 hζ1 hmono
  refine hlog0.abs.mono'
    (by fun_prop : Measurable fun u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
      -Real.log (∑ β ∈ L, cascadeWeight(r, u; β))).aestronglyMeasurable ?_
  filter_upwards [hae] with u ⟨hpos, hsum⟩
  rw [Real.norm_eq_abs, abs_neg]
  exact Real.abs_log_sum_le_abs_log_of_tsum_le_one (fun i => (hpos i).le) hsum.summable
      hsum.tsum_eq.le h0L (hpos _)

/-- **The expected truncation penalty `𝔼[-log ∑_{β ∈ L} cascadeWeight(r, u; β)]` tends to `0`**
as `L → atTop` in `Finset (Fin r → ℕ)`. -/
theorem tendsto_integral_neg_log_sum_cascadeWeight {r : ℕ} {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) :
    Tendsto (fun L : Finset (Fin r → ℕ) =>
        ∫ u, -Real.log (∑ β ∈ L, cascadeWeight(r, u; β)) ∂cascadeLaw(ζ))
      atTop (𝓝 0) := by
  have hae := ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))
  have hlog0 := integrable_log_cascadeWeight_zero hζ0 hζ1 hmono
  have hbound : ∀ᶠ L : Finset (Fin r → ℕ) in atTop, ∀ᵐ u ∂cascadeLaw(ζ),
      ‖-Real.log (∑ β ∈ L, cascadeWeight(r, u; β))‖ ≤
        |Real.log (cascadeWeight(r, u; (fun _ : Fin r => (0 : ℕ))))| := by
    filter_upwards [eventually_ge_atTop ({(fun _ : Fin r => (0 : ℕ))} : Finset (Fin r → ℕ))]
      with L hL
    have h0L : (fun _ : Fin r => (0 : ℕ)) ∈ L := Finset.singleton_subset_iff.1 hL
    filter_upwards [hae] with u ⟨hpos, hsum⟩
    rw [Real.norm_eq_abs, abs_neg]
    exact Real.abs_log_sum_le_abs_log_of_tsum_le_one (fun i => (hpos i).le) hsum.summable
      hsum.tsum_eq.le h0L (hpos _)
  have hlim : ∀ᵐ u ∂cascadeLaw(ζ),
      Tendsto (fun L : Finset (Fin r → ℕ) => -Real.log (∑ β ∈ L, cascadeWeight(r, u; β)))
        atTop (𝓝 0) := by
    filter_upwards [hae] with u ⟨_, hsum⟩
    have h1 : Tendsto (fun L : Finset (Fin r → ℕ) => Real.log (∑ β ∈ L, cascadeWeight(r, u; β)))
        atTop (𝓝 (Real.log 1)) := hsum.log one_ne_zero
    simpa [Real.log_one] using h1.neg
  have hm : ∀ L : Finset (Fin r → ℕ),
      AEStronglyMeasurable (fun u => -Real.log (∑ β ∈ L, cascadeWeight(r, u; β)))
        cascadeLaw(ζ) := fun L =>
    (by fun_prop : Measurable fun u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
      -Real.log (∑ β ∈ L, cascadeWeight(r, u; β))).aestronglyMeasurable
  simpa using tendsto_integral_filter_of_dominated_convergence
    (fun u => |Real.log (cascadeWeight(r, u; (fun _ : Fin r => (0 : ℕ))))|)
    (Eventually.of_forall hm) hbound hlog0.abs hlim

end TruncatedCascadeWeights

section ZeroTimeTruncation

/-- Extension of `h : Fin (r + 1) → ℝ` to `ℕ → ℝ` with `h_ext 0 = 0` and `h_ext (i + 1) = h i`
for `i ≤ r`, matching the convention of `IsStepPath (r + 1)`. -/
def extendFieldPath {r : ℕ} (h : Fin (r + 1) → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if hi : i ≤ r + 1 then h ⟨i - 1, by omega⟩ else h (Fin.last r)

theorem extendFieldPath_zero {r : ℕ} (h : Fin (r + 1) → ℝ) : extendFieldPath h 0 = 0 := by
  simp [extendFieldPath]

theorem extendFieldPath_succ {r : ℕ} (h : Fin (r + 1) → ℝ) (i : Fin (r + 1)) :
    extendFieldPath h (i.val + 1) = h i := by
  have hi : i.val + 1 ≤ r + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 i.isLt)
  simp [extendFieldPath, hi]

theorem monotoneOn_extendFieldPath {r : ℕ} {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) :
    MonotoneOn (extendFieldPath h) (Set.Iic (r + 1)) := by
  intro i hi j hj hij
  rw [Set.mem_Iic] at hi hj
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [extendFieldPath_zero]
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [extendFieldPath_zero]
    · simp only [extendFieldPath, hj0, ↓reduceIte, hj, ↓reduceDIte]
      exact h0.trans (hm (Fin.zero_le _))
  · have hj0 : j ≠ 0 := by omega
    simp only [extendFieldPath, hi0, hj0, ↓reduceIte, hi, hj, ↓reduceDIte]
    exact hm (Fin.mk_le_mk.2 (by omega))

/-- The extended path of `h` is a step path on the cascade partition `0 < ζ 0 < ⋯ < ζ (r-1) < 1`. -/
theorem isStepPath_extendFieldPath {r : ℕ} {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) {h : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0) (hm : Monotone h) :
    IsStepPath (r + 1) (fun i => if i = 0 then 0 else if i ≤ r then ζ (i - 1) else 1)
      (extendFieldPath h) where
  weight_zero := by simp
  weight_last := by simp
  value_zero := extendFieldPath_zero h
  monotoneOn_value := monotoneOn_extendFieldPath h0 hm
  strictMonoOn_weight := (isStepPath_cascade (q := fun _ => 0) hζ0 hζ1 hmono
    (fun _ _ _ _ _ => le_rfl) rfl).strictMonoOn_weight

/-- The overlap term `½ ∫₀¹ h q` of two step paths on the cascade partition is the sum
`½ ∑ᵢ (ζ_{i+1} - ζ_i) q_i h_i`. -/
theorem integral_stepPath_extendFieldPath_mul {r : ℕ} {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p)
    (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r)) {h q : Fin (r + 1) → ℝ}
    (h0 : 0 ≤ h 0) (hm : Monotone h) (q0 : 0 ≤ q 0) (hqm : Monotone q) :
    ∫ u in (0 : ℝ)..1,
        stepPath (r + 1) (fun i => if i = 0 then 0 else if i ≤ r then ζ (i - 1) else 1)
          (extendFieldPath h) u *
        stepPath (r + 1) (fun i => if i = 0 then 0 else if i ≤ r then ζ (i - 1) else 1)
          (extendFieldPath q) u =
      ∑ i : Fin (r + 1), ((fun i : ℕ => if i = 0 then (0 : ℝ) else if i ≤ r then ζ (i - 1) else 1)
        (i.val + 1) - (fun i : ℕ => if i = 0 then (0 : ℝ) else if i ≤ r then ζ (i - 1) else 1)
          i.val) * q i * h i := by
  have hh := isStepPath_extendFieldPath hζ0 hζ1 hmono h0 hm
  have hq := isStepPath_extendFieldPath hζ0 hζ1 hmono q0 hqm
  have h1 := hh.integral_eq_sum (g := fun u => stepPath (r + 1)
      (fun i => if i = 0 then 0 else if i ≤ r then ζ (i - 1) else 1) (extendFieldPath h) u *
    stepPath (r + 1) (fun i => if i = 0 then 0 else if i ≤ r then ζ (i - 1) else 1)
      (extendFieldPath q) u)
    (c := fun i => extendFieldPath h (i + 1) * extendFieldPath q (i + 1))
    (fun i hi u hu => by rw [hh.stepPath_of_mem_Ico hi hu, hq.stepPath_of_mem_Ico hi hu])
    (Nat.zero_le _)
  rw [hh.weight_zero, ← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [extendFieldPath_succ, extendFieldPath_succ]
  ring

theorem enrichedMeanLogPartition_zero_t_zero_u_eq {r N : ℕ} {V : Type*} [DecidableEq V]
    {L : Finset (Fin r → V)} [Nonempty L]
    (f : ℝ → ℝ) (w : L → ℝ) (b : ℕ × ℕ → ℝ) (h : Fin (r + 1) → ℝ) :
    enrichedMeanLogPartition (N := N) f w b 0 h 0 =
      (∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (hierarchicalFieldVec h x ⬝ᵥ z +
            (-Real.log (2 ^ N) + Real.log (w x.2))))
        ∂fieldLaw[N, L]) - N * (h (Fin.last r) / 2) := by
  have hPo0 : poissonMeasure ((N : ℝ) * 0).toNNReal = Measure.dirac 0 := by
    simp [poissonMeasure_zero]
  rw [enrichedMeanLogPartition, hPo0, integral_dirac]
  set PF := fieldLaw[N, L]
  set PJ := perturbLaw[N, L]
  set PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
  have hpt : ∀ (ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)),
      enrichedLogPartition f w h b 0 0 ω =
        Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (hierarchicalFieldVec h x ⬝ᵥ ω.1.1 +
            (-Real.log (2 ^ N) + Real.log (w x.2)))) -
        N * (h (Fin.last r) / 2) := fun ω => by
    simp only [enrichedLogPartition, Finset.range_zero, Finset.sum_empty, add_zero,
      enrichedBaseEnergy, Pi.zero_apply, mul_zero, zero_smul, zero_dotProduct, tsum_zero]
    have hfactor : ∑ x : (Fin N → ℤˣ) × L,
          Real.exp (-Real.log (2 ^ N) + Real.log (w x.2) -
            N * h (Fin.last r) / 2 + hierarchicalFieldVec h x ⬝ᵥ ω.1.1) =
        Real.exp (-(N * (h (Fin.last r) / 2))) *
          ∑ x : (Fin N → ℤˣ) × L,
            Real.exp (hierarchicalFieldVec h x ⬝ᵥ ω.1.1 +
              (-Real.log (2 ^ N) + Real.log (w x.2))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [hfactor, Real.log_mul (Real.exp_pos _).ne'
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne', Real.log_exp]
    ring
  simp_rw [hpt]
  have h1 := integral_fun_fst (μ := PF.prod PJ) (ν := PX)
    (fun ω₁ : FieldDisorder N L × JointPerturbDisorder N L =>
      Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (hierarchicalFieldVec h x ⬝ᵥ ω₁.1 +
          (-Real.log (2 ^ N) + Real.log (w x.2)))) -
      N * (h (Fin.last r) / 2))
  simp only [probReal_univ, one_smul] at h1
  have h2 := integral_fun_fst (μ := PF) (ν := PJ)
    (fun z : FieldDisorder N L =>
      Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (hierarchicalFieldVec h x ⬝ᵥ z +
          (-Real.log (2 ^ N) + Real.log (w x.2)))) -
      N * (h (Fin.last r) / 2))
  simp only [probReal_univ, one_smul] at h2
  have hint : Integrable (fun z : FieldDisorder N L =>
      Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (hierarchicalFieldVec h x ⬝ᵥ z +
          (-Real.log (2 ^ N) + Real.log (w x.2))))) PF :=
    ((hasGaussianLaw_dotProduct_family (hierarchicalFieldVec h)).memLp_log_sum_exp _).integrable
      one_le_two
  rw [h1, h2, integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]

theorem integral_hierarchicalField_eq_siteField {r N : ℕ} {L : Finset (Fin r → ℕ)} [Nonempty L]
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) (w : L → ℝ) :
    let h_ext := extendFieldPath h
    let PZ := (Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
      labelLaw(fun _ => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (hierarchicalFieldVec h x ⬝ᵥ z + (-Real.log (2 ^ N) + Real.log (w x.2))))
      ∂fieldLaw[N, L] =
    ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (((√(h_ext 1) • fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ z.1 +
          ∑ i : Fin r, (√(h_ext (i + 2) - h_ext (i + 1)) • fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ
            leafLabel z.2 x.2.1 i) + (-Real.log (2 ^ N) + Real.log (w x.2)))) ∂PZ := by
  intro h_ext PZ
  let X : ((Fin N → ℤˣ) × L) → FieldDisorder N L → ℝ :=
    fun x z => hierarchicalFieldVec h x ⬝ᵥ z
  let Y : ((Fin N → ℤˣ) × L) → ((Fin N → ℝ) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → Fin N → ℝ)) → ℝ :=
    fun x z =>
      (√(h_ext 1) • fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ z.1 +
        ∑ i : Fin r, (√(h_ext (i + 2) - h_ext (i + 1)) • fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ
          leafLabel z.2 x.2.1 i
  have hX : HasGaussianLaw (fun z x => X x z) (fieldLaw[N, L]) :=
    hasGaussianLaw_dotProduct_family (hierarchicalFieldVec h)
  have hX0 : ∀ x, ∫ z, X x z ∂fieldLaw[N, L] = 0 := fun x =>
    integral_dotProduct_pi_gaussianReal _
  have hY_gp : IsGaussianProcess
      (fun (x : (Fin N → ℤˣ) × (Fin r → ℕ)) z =>
        (√(h_ext 1) • fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ z.1 +
          ∑ i : Fin r, (√(h_ext (i + 2) - h_ext (i + 1)) • fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ
            leafLabel z.2 x.2 i) PZ := by
    have := isGaussianProcess_siteField (r := r) (q := fun i => h_ext (i + 1)) (ψ := id)
      (fun (σ : Fin N → ℤˣ) (i : Fin N) => ((σ i : ℤ) : ℝ))
    simpa only [id_eq, zero_add] using this
  have hY : HasGaussianLaw (fun z x => Y x z) PZ := by
    let S : Finset ((Fin N → ℤˣ) × (Fin r → ℕ)) := Finset.univ ×ˢ L
    let e : (S → ℝ) →ₗ[ℝ] (((Fin N → ℤˣ) × L) → ℝ) :=
      { toFun := fun f x => f ⟨(x.1, x.2.1), Finset.mem_product.2 ⟨Finset.mem_univ _, x.2.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (hY_gp.hasGaussianLaw S).map e.toContinuousLinearMap
  have hY0 : ∀ x, ∫ z, Y x z ∂PZ = 0 := fun x => by
    have := integral_siteField (r := r) (q := fun i => h_ext (i + 1)) (ψ := id)
      (fun i => ((x.1 i : ℤ) : ℝ)) x.2.1
    simpa only [id_eq, zero_add] using this
  have hcov : ∀ x y : (Fin N → ℤˣ) × L,
      |∫ z, Y x z * Y y z ∂PZ - ∫ z, X x z * X y z ∂fieldLaw[N, L]| ≤ 0 := by
    intro x y
    have h1 : ∫ z, X x z * X y z ∂fieldLaw[N, L] =
        ((fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
          h (Fin.prefixOverlap x.2.1 y.2.1) := by
      rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal,
        dotProduct_hierarchicalFieldVec h0 hm]
    have h2 : ∫ z, Y x z * Y y z ∂PZ =
        ((fun i => ((x.1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((y.1 i : ℤ) : ℝ))) *
          h (Fin.prefixOverlap x.2.1 y.2.1) := by
      have hh0' : 0 ≤ h_ext 1 := by
        change 0 ≤ extendFieldPath h (0 + 1)
        rw [show (0 : ℕ) = (0 : Fin (r + 1)).val from rfl, extendFieldPath_succ]
        exact h0
      have hhinc : ∀ p < r, h_ext (p + 1) ≤ h_ext (p + 1 + 1) := fun p hp =>
        monotoneOn_extendFieldPath h0 hm (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega))
          (by omega)
      have hsf := integral_siteField_mul (r := r) (q := fun i => h_ext (i + 1)) (ψ := id)
        hh0' hhinc (fun i => ((x.1 i : ℤ) : ℝ)) (fun i => ((y.1 i : ℤ) : ℝ)) x.2.1 y.2.1
      simp only [id_eq, zero_add] at hsf
      rw [hsf]
      exact congrArg _ (extendFieldPath_succ h _)
    rw [h1, h2, sub_self, abs_zero]
  have hcomp := abs_integral_log_sum_exp_sub_le_of_covariance hX hY hX0 hY0 hcov
    (fun x => -Real.log (2 ^ N) + Real.log (w x.2))
  exact (sub_eq_zero.1 (abs_nonpos_iff.1 hcomp)).symm

/-- **Pointwise in cascade realization `u`, the truncated mean log-partition function at `t = 0,
u_pert = 0` is at most the full-cascade mean log-partition function plus
`-log ∑_{β ∈ L} cascadeWeight(r, u; β)`.** -/
theorem enrichedMeanLogPartition_zero_t_zero_u_le_siteField {r N : ℕ}
    {L : Finset (Fin r → ℕ)} [Nonempty L]
    (f : ℝ → ℝ) (b : ℕ × ℕ → ℝ)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {u : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞}
    (hpos : ∀ α : Fin r → ℕ, 0 < cascadeWeight(r, u; α))
    (hsum : HasSum (fun α : Fin r → ℕ => cascadeWeight(r, u; α)) 1) :
    let h_ext := extendFieldPath h
    let PZ := (Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
      labelLaw(fun _ => Measure.pi fun _ : Fin N => gaussianReal 0 1)
    enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u) b 0 h 0 ≤
      (∫ z, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u; α) *
          ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp
            ((√(h_ext 1) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
              ∑ i : Fin r, (√(h_ext (i + 2) - h_ext (i + 1)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
                leafLabel z.2 α i))) ∂PZ) -
        N * (h (Fin.last r) / 2) - Real.log (∑ β ∈ L, cascadeWeight(r, u; β)) := by
  intro h_ext PZ
  have hL : L.Nonempty := Finset.nonempty_coe_sort.1 inferInstance
  have hS : 0 < ∑ β ∈ L, cascadeWeight(r, u; β) := Finset.sum_pos (fun β _ => hpos β) hL
  rw [enrichedMeanLogPartition_zero_t_zero_u_eq,
    integral_hierarchicalField_eq_siteField h0 hm (truncatedCascadeWeight L u)]
  let G : (Fin r → ℕ) → (Fin N → ℤˣ) →
      ((Fin N → ℝ) × ((Σ p : ℕ, Fin p → ℕ) → ℕ → Fin N → ℝ)) → ℝ :=
    fun α σ z => (√(h_ext 1) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
      ∑ i : Fin r, (√(h_ext (i + 2) - h_ext (i + 1)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
        leafLabel z.2 α i
  have hY_gp : IsGaussianProcess (fun (x : (Fin N → ℤˣ) × (Fin r → ℕ)) z => G x.2 x.1 z) PZ := by
    have := isGaussianProcess_siteField (r := r) (q := fun i => h_ext (i + 1)) (ψ := id)
      (fun (σ : Fin N → ℤˣ) (i : Fin N) => ((σ i : ℤ) : ℝ))
    simpa only [id_eq, zero_add] using this
  have hgauss : ∀ α σ, HasGaussianLaw (G α σ) PZ := fun α σ => hY_gp.hasGaussianLaw_eval (σ, α)
  have hv : ∀ α σ, ∫ z, G α σ z ^ 2 ∂PZ ≤ N * h (Fin.last r) := fun α σ => by
    have hh0' : 0 ≤ h_ext 1 := by
      change 0 ≤ extendFieldPath h (0 + 1)
      rw [show (0 : ℕ) = (0 : Fin (r + 1)).val from rfl, extendFieldPath_succ]
      exact h0
    have hhinc : ∀ p < r, h_ext (p + 1) ≤ h_ext (p + 1 + 1) := fun p hp =>
      monotoneOn_extendFieldPath h0 hm (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega))
        (by omega)
    have hsf := integral_siteField_mul (r := r) (q := fun i => h_ext (i + 1)) (ψ := id)
      hh0' hhinc (fun i => ((σ i : ℤ) : ℝ)) (fun i => ((σ i : ℤ) : ℝ)) α α
    simp only [id_eq, zero_add, ← sq] at hsf
    have hdot : (fun i : Fin N => ((σ i : ℤ) : ℝ)) ⬝ᵥ (fun i => ((σ i : ℤ) : ℝ)) = N := by
      have : ∀ i : Fin N, ((σ i : ℤ) : ℝ) * ((σ i : ℤ) : ℝ) = 1 := fun i => by
        rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
      simp [dotProduct, this]
    change ∫ z, G α σ z ^ 2 ∂PZ ≤ _
    rw [show (∫ z, G α σ z ^ 2 ∂PZ) = _ from hsf, Fin.prefixOverlap_self, hdot]
    exact le_of_eq (congrArg _ (extendFieldPath_succ h _))
  have hZint : Integrable (fun z => Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u; α) *
      ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (G α σ z)))) PZ := by
    have hmain := (integrable_log_tsum_mul_sum_exp hgauss hv
      (w := fun α => cascadeWeight(r, u; α) * (2 ^ N : ℝ)⁻¹)
      (fun α => mul_nonneg (hpos α).le (by positivity))
      (hsum.summable.mul_right _) (a₀ := fun _ => 0) (mul_pos (hpos _) (by positivity))).1
    exact hmain.congr (ae_of_all _ fun z => congrArg Real.log (tsum_congr fun α => by ring))
  have hYint : Integrable (fun z => Real.log (∑ x : (Fin N → ℤˣ) × L,
      Real.exp (G x.2.1 x.1 z + (-Real.log (2 ^ N) + Real.log (truncatedCascadeWeight L u x.2)))))
      PZ := by
    let S : Finset ((Fin N → ℤˣ) × (Fin r → ℕ)) := Finset.univ ×ˢ L
    let e : (S → ℝ) →ₗ[ℝ] (((Fin N → ℤˣ) × L) → ℝ) :=
      { toFun := fun f x => f ⟨(x.1, x.2.1), Finset.mem_product.2 ⟨Finset.mem_univ _, x.2.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (((hY_gp.hasGaussianLaw S).map e.toContinuousLinearMap).memLp_log_sum_exp _).integrable
      one_le_two
  have hi_exp : ∀ α σ, Integrable (fun z => Real.exp (G α σ z)) PZ := fun α σ => by
    simpa using integrable_exp_mul_of_hasGaussianLaw (hgauss α σ) 1
  have hsum_ae : ∀ᵐ z ∂PZ, Summable fun α : Fin r → ℕ => cascadeWeight(r, u; α) *
      ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (G α σ z)) := by
    have hsumm : Summable fun α : Fin r → ℕ => ∫ z, cascadeWeight(r, u; α) *
        ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (G α σ z)) ∂PZ := by
      refine .of_nonneg_of_le (fun α => integral_nonneg fun z => by positivity) (fun α => ?_)
        (hsum.summable.mul_right ((2 ^ N : ℝ)⁻¹ * ∑ _σ : Fin N → ℤˣ,
          Real.exp (√(N * h (Fin.last r)) + (N * h (Fin.last r)) / 2)))
      rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun σ _ => hi_exp α σ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun σ _ => (hgauss α σ).integral_exp_le (hv α σ)) (by positivity))
        (hpos α).le
    exact (ae_summable_and_integrable_tsum_of_ae_nonneg
      (fun α => ae_of_all _ fun z => by positivity)
      (fun α => ((integrable_finsetSum _ fun σ _ => hi_exp α σ).const_mul _).const_mul _)
      hsumm).1
  have hpoint : ∀ᵐ z ∂PZ,
      Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (G x.2.1 x.1 z +
          (-Real.log (2 ^ N) + Real.log (truncatedCascadeWeight L u x.2)))) ≤
      Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u; α) *
          ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (G α σ z))) -
      Real.log (∑ β ∈ L, cascadeWeight(r, u; β)) := by
    filter_upwards [hsum_ae] with z hz
    have hrew : ∑ x : (Fin N → ℤˣ) × L,
          Real.exp (G x.2.1 x.1 z +
            (-Real.log (2 ^ N) + Real.log (truncatedCascadeWeight L u x.2))) =
        (∑ α ∈ L, cascadeWeight(r, u; α) *
          ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (G α σ z))) /
        ∑ β ∈ L, cascadeWeight(r, u; β) := by
      rw [Fintype.sum_prod_type_right, Finset.sum_div,
        ← Finset.sum_coe_sort L (fun α => cascadeWeight(r, u; α) *
          ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (G α σ z)) /
          ∑ β ∈ L, cascadeWeight(r, u; β))]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hterm : ∀ σ : Fin N → ℤˣ,
          Real.exp (G α.1 σ z + (-Real.log (2 ^ N) + Real.log (truncatedCascadeWeight L u α))) =
          (cascadeWeight(r, u; α.1) / ∑ β ∈ L, cascadeWeight(r, u; β)) *
            ((2 ^ N : ℝ)⁻¹ * Real.exp (G α.1 σ z)) := fun σ => by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
        rw [Real.exp_add, Real.exp_add (-Real.log (2 ^ N)), Real.exp_neg, Real.exp_log h2pos,
          Real.exp_log (truncatedCascadeWeight_pos hpos α)]
        simp only [truncatedCascadeWeight, hS, ↓reduceIte]
        ring
      calc ∑ σ : Fin N → ℤˣ,
            Real.exp (G α.1 σ z + (-Real.log (2 ^ N) + Real.log (truncatedCascadeWeight L u α)))
          = ∑ σ : Fin N → ℤˣ, (cascadeWeight(r, u; α.1) / ∑ β ∈ L, cascadeWeight(r, u; β)) *
              ((2 ^ N : ℝ)⁻¹ * Real.exp (G α.1 σ z)) :=
            Finset.sum_congr rfl fun σ _ => hterm σ
        _ = (cascadeWeight(r, u; α.1) / ∑ β ∈ L, cascadeWeight(r, u; β)) *
              ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (G α.1 σ z)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = cascadeWeight(r, u; α.1) *
              ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (G α.1 σ z)) /
              ∑ β ∈ L, cascadeWeight(r, u; β) := by ring
    have hposZ : ∀ α, 0 < (2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (G α σ z) := fun α => by
      positivity
    have hLpos : 0 < ∑ α ∈ L, cascadeWeight(r, u; α) *
        ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (G α σ z)) :=
      Finset.sum_pos (fun α _ => mul_pos (hpos α) (hposZ α)) hL
    have hle : ∑ α ∈ L, cascadeWeight(r, u; α) *
          ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (G α σ z)) ≤
        ∑' α : Fin r → ℕ, cascadeWeight(r, u; α) *
          ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp (G α σ z)) :=
      hz.sum_le_tsum L fun α _ => (mul_pos (hpos α) (hposZ α)).le
    rw [hrew, Real.log_div hLpos.ne' hS.ne']
    exact sub_le_sub_right (Real.log_le_log hLpos hle) _
  have hint_le := integral_mono_ae hYint (hZint.sub (integrable_const _)) hpoint
  simp only [Pi.sub_apply] at hint_le
  rw [integral_sub hZint (integrable_const _), integral_const, probReal_univ, one_smul] at hint_le
  linarith

end ZeroTimeTruncation

section CascadeAveragedModel

/-- **Uniform bound on `|enrichedMeanLogPartition|`** for any probability weights `w : L → ℝ`:
`|𝔼 L_N(t, h, u)| ≤ C N t + (3/2) N h_r + 2 K² ∑ b²`. -/
theorem abs_enrichedMeanLogPartition_le_of_prob {r N : ℕ} {V : Type*} [DecidableEq V]
    (hN : N ≠ 0) {L : Finset (Fin r → V)} [Nonempty L]
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {w : L → ℝ} (hw : ∀ γ, 0 < w γ) (hwsum : ∑ γ : L, w γ = 1)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    |enrichedMeanLogPartition (N := N) f w b t h u| ≤
      (C : ℝ) * N * t + (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hu (0, 0))
  have h00 : enrichedMeanLogPartition (N := N) f w b 0 0 0 = 0 := by
    rw [enrichedMeanLogPartition_zero_eq_poisson_perceptronFreeEnergy hw hwsum]
    simp only [mul_zero, Real.toNNReal_zero, poissonMeasure_zero, integral_dirac,
      perceptronFreeEnergy_eq_log_sum_exp, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_units_int,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [Real.exp_neg, Real.exp_log h2, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ h2.ne',
      Real.log_one, integral_const, probReal_univ, one_smul]
  have h1 := abs_enrichedMeanLogPartition_sub_t_le hN hf hC w h0 hm hb hb0 hu ht le_rfl
  rw [sub_zero, abs_of_nonneg ht] at h1
  have h2 := abs_enrichedMeanLogPartition_sub_hu_le hN hf hC w h0 hm (h₂ := 0) (le_refl 0)
    monotone_const hb hb0 hu (fun _ => by simpa using hK0 : ∀ p, |(0 : ℕ × ℕ → ℝ) p| ≤ K)
    (δh := h (Fin.last r)) (fun i => by
      simp only [Pi.zero_apply, sub_zero, abs_of_nonneg (h0.trans (hm (Fin.zero_le i)))]
      exact hm (Fin.le_last i))
    (δu := K) (fun p => by simpa using hu p) 0
  rw [h00, sub_zero] at h2
  have htri := abs_sub_le (enrichedMeanLogPartition (N := N) f w b t h u)
    (enrichedMeanLogPartition (N := N) f w b 0 h u) 0
  simp only [sub_zero] at htri
  rw [mul_assoc 2 K K, ← sq] at h2
  linarith [htri, h1, h2]

/-- **Mean of the truncated cascade enriched log-partition function**, averaged over the cascade
weights `u_c ~ cascadeLaw(ζ)`. -/
noncomputable def cascadeTruncatedMeanLogPartition {r N : ℕ} (ζ : ℕ → ℝ)
    (L : Finset (Fin r → ℕ)) (f : ℝ → ℝ) (b : ℕ × ℕ → ℝ)
    (t : ℝ) (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ) : ℝ :=
  ∫ u_c, enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u
    ∂cascadeLaw(ζ)

theorem measurable_enrichedMeanLogPartition_truncatedCascadeWeight {r N : ℕ}
    (L : Finset (Fin r → ℕ)) {f : ℝ → ℝ} (hf : Measurable f)
    (b : ℕ × ℕ → ℝ) (t : ℝ) (h : Fin (r + 1) → ℝ) (u : ℕ × ℕ → ℝ) :
    Measurable fun u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
      enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u := by
  unfold enrichedMeanLogPartition
  have hmeas_w : ∀ α : L, Measurable fun u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
      truncatedCascadeWeight L u_c α := fun α => measurable_truncatedCascadeWeight L α
  have hjoint : ∀ n : ℕ, Measurable fun p : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) ×
      ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) =>
      enrichedLogPartition f (truncatedCascadeWeight L p.1) h b u n p.2 := fun n => by
    unfold enrichedLogPartition enrichedBaseEnergy
    refine Real.measurable_log.comp (Finset.measurable_sum _ fun x _ => Real.measurable_exp.comp ?_)
    refine ((((measurable_const.add (Real.measurable_log.comp
        ((hmeas_w x.2).comp measurable_fst))).sub measurable_const).add ?_).add ?_).add ?_
    · simp only [dotProduct]
      exact (Finset.measurable_sum _ fun (k : TreeGramIndex L × Fin N) _ =>
        measurable_const.mul (measurable_pi_apply k)).comp
          (measurable_fst.comp (measurable_fst.comp measurable_snd))
    · exact (measurable_tsum_dotProduct _).comp
        (measurable_snd.comp (measurable_fst.comp measurable_snd))
    · exact Finset.measurable_sum _ fun j _ =>
        hf.comp ((continuous_const.dotProduct continuous_id).measurable.comp
          ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))
  have : IsProbabilityMeasure (perturbLaw[N, L]) := inferInstance
  have : IsProbabilityMeasure (fieldLaw[N, L]) := inferInstance
  have : IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
    inferInstance
  have hinner : ∀ n : ℕ, Measurable fun u_c : (Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞ =>
      ∫ ω, enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω
        ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod
          (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1)) :=
    fun n => (hjoint n).stronglyMeasurable.integral_prod_right.measurable
  have hprod : Measurable fun p : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) × ℕ =>
      ∫ ω, enrichedLogPartition f (truncatedCascadeWeight L p.1) h b u p.2 ω
        ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod
          (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1)) :=
    measurable_from_prod_countable_left fun n => hinner n
  exact hprod.stronglyMeasurable.integral_prod_right.measurable

theorem integrable_enrichedMeanLogPartition_truncatedCascadeWeight {r N : ℕ}
    (hN : N ≠ 0) {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {L : Finset (Fin r → ℕ)} [Nonempty L]
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun u_c =>
        enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h u)
      cascadeLaw(ζ) := by
  refine Integrable.of_bound
    (measurable_enrichedMeanLogPartition_truncatedCascadeWeight L hf b t h u).aestronglyMeasurable
    ((C : ℝ) * N * t + (3 / 2 : ℝ) * N * h (Fin.last r) + 2 * K ^ 2 * ∑' p, b p ^ 2) ?_
  filter_upwards [ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))]
    with u_c ⟨hpos, _⟩
  rw [Real.norm_eq_abs]
  exact abs_enrichedMeanLogPartition_le_of_prob hN hf hC (truncatedCascadeWeight_pos hpos)
    (sum_truncatedCascadeWeight u_c) h0 hm hb hb0 hu ht

/-- **At `h = 0` and `u = 0`, `cascadeTruncatedMeanLogPartition` equals the Poissonized
perceptron free energy** (independent of `L` and `ζ`). -/
theorem cascadeTruncatedMeanLogPartition_zero_eq_poisson_perceptronFreeEnergy {r N : ℕ}
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {L : Finset (Fin r → ℕ)} [Nonempty L]
    (f : ℝ → ℝ) (b : ℕ × ℕ → ℝ) (t : ℝ) :
    cascadeTruncatedMeanLogPartition (N := N) ζ L f b t 0 0 =
      ∫ n, ∫ x, perceptronFreeEnergy f (fun a : Fin n => x a)
        ∂(Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1)
        ∂poissonMeasure (N * t).toNNReal := by
  unfold cascadeTruncatedMeanLogPartition
  have hae : (fun u_c =>
      enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t 0 0) =ᵐ[cascadeLaw(ζ)]
      fun _ => ∫ n, ∫ x, perceptronFreeEnergy f (fun a : Fin n => x a)
        ∂(Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1)
        ∂poissonMeasure (N * t).toNNReal := by
    filter_upwards [ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))]
      with u_c ⟨hpos, _⟩
    exact enrichedMeanLogPartition_zero_eq_poisson_perceptronFreeEnergy
      (truncatedCascadeWeight_pos hpos) (sum_truncatedCascadeWeight u_c) b t
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- **Lipschitz dependence of `cascadeTruncatedMeanLogPartition` on `t ≥ 0`.** -/
theorem abs_cascadeTruncatedMeanLogPartition_sub_t_le {r N : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    |cascadeTruncatedMeanLogPartition (N := N) ζ L f b t₁ h u -
      cascadeTruncatedMeanLogPartition (N := N) ζ L f b t₂ h u| ≤ (C : ℝ) * N * |t₁ - t₂| := by
  unfold cascadeTruncatedMeanLogPartition
  rw [← integral_sub
    (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC h0 hm hb
      hb0 hu ht₁)
    (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC h0 hm hb
      hb0 hu ht₂)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hle : ∀ u_c, |enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t₁ h u -
      enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t₂ h u| ≤
      (C : ℝ) * N * |t₁ - t₂| := fun u_c =>
    abs_enrichedMeanLogPartition_sub_t_le hN hf hC (truncatedCascadeWeight L u_c) h0 hm hb hb0 hu
      ht₁ ht₂
  refine (integral_mono
    ((integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC h0 hm hb
      hb0 hu ht₁).sub
      (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC h0 hm hb
        hb0 hu ht₂)).abs
    (integrable_const _) hle).trans_eq ?_
  simp

/-- **Joint Lipschitz dependence of `cascadeTruncatedMeanLogPartition` on `(h, u)`.** -/
theorem abs_cascadeTruncatedMeanLogPartition_sub_hu_le {r N : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) {h₁ h₂ : Fin (r + 1) → ℝ} (h₁0 : 0 ≤ h₁ 0) (hm₁ : Monotone h₁)
    (h₂0 : 0 ≤ h₂ 0) (hm₂ : Monotone h₂) {b u₁ u₂ : ℕ × ℕ → ℝ} (hb : Summable b)
    (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu₁ : ∀ p, |u₁ p| ≤ K) (hu₂ : ∀ p, |u₂ p| ≤ K)
    {δh δu : ℝ} (hδh : ∀ i : Fin (r + 1), |h₁ i - h₂ i| ≤ δh)
    (hδu : ∀ p : ℕ × ℕ, |u₁ p - u₂ p| ≤ δu) {t : ℝ} (ht : 0 ≤ t) :
    |cascadeTruncatedMeanLogPartition (N := N) ζ L f b t h₁ u₁ -
      cascadeTruncatedMeanLogPartition (N := N) ζ L f b t h₂ u₂| ≤
      (3 / 2 : ℝ) * N * δh + 2 * K * δu * ∑' p, b p ^ 2 := by
  unfold cascadeTruncatedMeanLogPartition
  rw [← integral_sub
    (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC h₁0 hm₁ hb
      hb0 hu₁ ht)
    (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC h₂0 hm₂ hb
      hb0 hu₂ ht)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hle : ∀ u_c, |enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h₁ u₁ -
      enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h₂ u₂| ≤
      (3 / 2 : ℝ) * N * δh + 2 * K * δu * ∑' p, b p ^ 2 := fun u_c =>
    abs_enrichedMeanLogPartition_sub_hu_le hN hf hC (truncatedCascadeWeight L u_c) h₁0 hm₁ h₂0 hm₂
      hb hb0 hu₁ hu₂ hδh hδu t
  refine (integral_mono
    ((integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC h₁0 hm₁ hb
      hb0 hu₁ ht).sub
      (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC h₂0 hm₂ hb
        hb0 hu₂ ht)).abs
    (integrable_const _) hle).trans_eq ?_
  simp

/-- **Perturbation bound for `cascadeTruncatedMeanLogPartition`.** -/
theorem cascadeTruncatedMeanLogPartition_mem_Icc_of_perturbation {r N : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    cascadeTruncatedMeanLogPartition (N := N) ζ L f b t h u ∈
      Set.Icc (cascadeTruncatedMeanLogPartition (N := N) ζ L f b t h 0)
        (cascadeTruncatedMeanLogPartition (N := N) ζ L f b t h 0 +
          (K ^ 2 * ∑' p, b p ^ 2) / 2) := by
  have hi_u := integrable_enrichedMeanLogPartition_truncatedCascadeWeight (L := L) hN hζ0 hζ1 hmono
    hf hC h0 hm hb hb0 hu ht
  have hi_0 := integrable_enrichedMeanLogPartition_truncatedCascadeWeight (L := L) hN hζ0 hζ1 hmono
    hf hC h0 hm hb hb0 (u := 0) (K := 0) (fun _ => by simp) ht
  constructor
  · exact integral_mono hi_0 hi_u fun u_c =>
      (enrichedMeanLogPartition_mem_Icc_of_perturbation hN hf hC (truncatedCascadeWeight L u_c) h0
        hm hb hb0 hu t).1
  · calc cascadeTruncatedMeanLogPartition (N := N) ζ L f b t h u
        ≤ ∫ u_c, (enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b t h 0 +
            (K ^ 2 * ∑' p, b p ^ 2) / 2) ∂cascadeLaw(ζ) :=
          integral_mono hi_u (hi_0.add (integrable_const _)) fun u_c =>
            (enrichedMeanLogPartition_mem_Icc_of_perturbation hN hf hC
              (truncatedCascadeWeight L u_c) h0 hm hb hb0 hu t).2
      _ = cascadeTruncatedMeanLogPartition (N := N) ζ L f b t h 0 +
            (K ^ 2 * ∑' p, b p ^ 2) / 2 := by
          rw [integral_add hi_0 (integrable_const _), integral_const, probReal_univ, one_smul]
          rfl

/-- **Zero-time upper bound for `cascadeTruncatedMeanLogPartition` (OpenAI, Eq. (5.4) with
finite-leaf truncation):** for any finite leaf set `L` containing `0`,
`cascadeTruncatedMeanLogPartition ζ L f b 0 h 0 ≤ N * ℓ(h) + 𝔼[-log ∑_{β ∈ L} v_β]`. -/
theorem cascadeTruncatedMeanLogPartition_zero_t_zero_u_le {r N : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} (h0L : (fun _ : Fin r => (0 : ℕ)) ∈ L)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    (b : ℕ × ℕ → ℝ) (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) :
    cascadeTruncatedMeanLogPartition (N := N) ζ L f b 0 h 0 ≤
      N * isingFieldFunctional (r + 1)
        (fun i => if i = 0 then 0 else if i ≤ r then ζ (i - 1) else 1) (extendFieldPath h) +
      ∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ) := by
  have : Nonempty L := ⟨⟨fun _ => 0, h0L⟩⟩
  let h_ext := extendFieldPath h
  let PZ := (Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
    labelLaw(fun _ => Measure.pi fun _ : Fin N => gaussianReal 0 1)
  have hhi : Integrable (fun u_c =>
      enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b 0 h 0) cascadeLaw(ζ) :=
    integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC h0 hm hb hb0
      (u := 0) (K := 0) (fun _ => by simp) le_rfl
  have hpen : Integrable (fun u_c => -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)))
      cascadeLaw(ζ) := integrable_neg_log_sum_cascadeWeight hζ0 hζ1 hmono h0L
  -- Integrability of the full-cascade inner integral over `cascadeLaw(ζ)` comes from `GuerraBound`
  -- / `CascadeStepPath` (`integral_log_tsum_cascadeWeight_mul_exp_root`).
  have hsite_eq := integral_log_tsum_cascadeWeight_mul_siteField_sub_eq_isingFieldFunctional
    (ι := Fin N) (h := h_ext) hζ0 hζ1 hmono (monotoneOn_extendFieldPath h0 hm)
    (extendFieldPath_zero h)
  simp only [Fintype.card_fin] at hsite_eq
  have hhr : h_ext (r + 1) = h (Fin.last r) := by
    have := extendFieldPath_succ h (Fin.last r)
    simpa only [Fin.val_last] using this
  rw [hhr] at hsite_eq
  -- Show integrability of `u_c ↦ ∫ z, log (∑' α, cascadeWeight(r, u_c; α) * ...)`
  -- via `integral_log_tsum_cascadeWeight_mul_exp_root`.
  have hfull_int : Integrable (fun u_c =>
      ∫ z, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
        ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp
          ((√(h_ext 1) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
            ∑ i : Fin r, (√(h_ext (i + 2) - h_ext (i + 1)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
              leafLabel z.2 α i))) ∂PZ) cascadeLaw(ζ) := by
    let a : ℝ := √(h_ext 1)
    let b' : ℕ → ℝ := fun p => √(h_ext (p + 2) - h_ext (p + 1))
    have hL : LipschitzWith 1 (fun y => Real.log (Real.cosh y)) := Real.lipschitzWith_log_cosh
    have hJ : Integrable (fun x => parisiRecursion (fun y => Real.log (Real.cosh y))
        r ζ b' (a * x)) (gaussianReal 0 1) :=
      (lipschitzWith_parisiRecursion hL r ζ b').integrable_comp
        (((memLp_id_gaussianReal 1).integrable le_rfl).const_mul _)
    have key := integral_log_tsum_cascadeWeight_mul_exp_root
      (π := Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (Λ := labelLaw(fun _ => Measure.pi fun _ : Fin N => gaussianReal 0 1)) hζ0 hζ1 hmono
      (F := fun α ℓ y => ∑ k : Fin N, Real.log (Real.cosh (a * y k +
        ∑ i : Fin r, b' i * leafLabel ℓ α i k)))
      (fun α => by simp only [leafLabel_def]; fun_prop)
      (fun α ℓ y => Finset.sum_nonneg fun k _ => Real.log_nonneg (Real.one_le_cosh _))
      (integrable_finsetSum _ fun k _ => integrable_comp_eval hJ)
      fun y => integral_log_tsum_cascadeWeight_mul_exp_sum hζ0 hζ1 hmono hL b' HasLaw.id
        fun k => a * y k
    have hswap := key.1.integral_prod_prod_swap.1
    refine hswap.congr (ae_of_all _ fun u_c => integral_congr_ae (ae_of_all _ fun z => ?_))
    dsimp only
    congr 1; refine tsum_congr fun (α : Fin r → ℕ) => congrArg _ ?_
    symm
    rw [sum_exp_siteField (r := r) a b' z.1 (leafLabel z.2 α)]
    have h2 : (2 ^ N : ℝ)⁻¹ = Real.exp (-(N * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log two_pos]
    rw [h2, ← Real.exp_add]
    congr 1
    have hlog2 : ∀ k : Fin N, Real.log (2 * Real.cosh (a * z.1 k +
        ∑ i : Fin r, b' i * leafLabel z.2 α i k)) =
        Real.log 2 + Real.log (Real.cosh (a * z.1 k +
          ∑ i : Fin r, b' i * leafLabel z.2 α i k)) := fun k =>
      Real.log_mul two_ne_zero (Real.cosh_pos _).ne'
    simp only [hlog2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hle_ae : ∀ᵐ u_c ∂cascadeLaw(ζ),
      enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b 0 h 0 ≤
      ((∫ z, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp
            ((√(h_ext 1) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
              ∑ i : Fin r, (√(h_ext (i + 2) - h_ext (i + 1)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
                leafLabel z.2 α i))) ∂PZ) -
        N * (h (Fin.last r) / 2)) + (-Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β))) := by
    filter_upwards [ae_cascadeWeight_pos_and_hasSum hζ0 hζ1 hmono (HasLaw.id (μ := cascadeLaw(ζ)))]
      with u_c ⟨hpos, hsum⟩
    simp only [id_eq] at hpos hsum
    have := enrichedMeanLogPartition_zero_t_zero_u_le_siteField (N := N) (L := L) f b h0 hm hpos
      hsum
    linarith
  have hRHS_int : Integrable (fun u_c =>
      ((∫ z, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp
            ((√(h_ext 1) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
              ∑ i : Fin r, (√(h_ext (i + 2) - h_ext (i + 1)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
                leafLabel z.2 α i))) ∂PZ) -
        N * (h (Fin.last r) / 2)) + (-Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β))))
      cascadeLaw(ζ) :=
    (hfull_int.sub (integrable_const _)).add hpen
  have hmono_int := integral_mono_ae hhi hRHS_int hle_ae
  have hsub_int : Integrable (fun u_c =>
      (∫ z, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, u_c; α) *
          ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp
            ((√(h_ext 1) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
              ∑ i : Fin r, (√(h_ext (i + 2) - h_ext (i + 1)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
                leafLabel z.2 α i))) ∂PZ) - N * (h (Fin.last r) / 2)) cascadeLaw(ζ) :=
    hfull_int.sub (integrable_const _)
  have hsplit : ∫ x, ((∫ z, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, x; α) *
          ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp
            ((√(h_ext 1) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
              ∑ i : Fin r, (√(h_ext (i + 2) - h_ext (i + 1)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
                leafLabel z.2 α i))) ∂PZ) -
        N * (h (Fin.last r) / 2)) + (-Real.log (∑ β ∈ L, cascadeWeight(r, x; β))) ∂cascadeLaw(ζ) =
      ((∫ x, ∫ z, Real.log (∑' α : Fin r → ℕ, cascadeWeight(r, x; α) *
          ((2 ^ N : ℝ)⁻¹ * ∑ σ : Fin N → ℤˣ, Real.exp
            ((√(h_ext 1) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ z.1 +
              ∑ i : Fin r, (√(h_ext (i + 2) - h_ext (i + 1)) • fun i => ((σ i : ℤ) : ℝ)) ⬝ᵥ
                leafLabel z.2 α i))) ∂PZ ∂cascadeLaw(ζ)) - N * (h (Fin.last r) / 2)) +
      ∫ x, -Real.log (∑ β ∈ L, cascadeWeight(r, x; β)) ∂cascadeLaw(ζ) := by
    rw [integral_add hsub_int hpen,
      integral_sub hfull_int (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [hsplit] at hmono_int
  change cascadeTruncatedMeanLogPartition (N := N) ζ L f b 0 h 0 ≤ _ at hmono_int
  linarith [hmono_int, hsite_eq]

/-- **Time derivative of `cascadeTruncatedMeanLogPartition` at `t > 0`** (OpenAI, Lemma 5.3, the
step before (5.8), for the cascade-averaged finite-leaf enriched model): the derivative in `t` is
`N` times the expected increment `L(n + 1) - L(n)` from one more pattern, averaged over the cascade
weights `u_c ~ cascadeLaw(ζ)`. The paper's form `-𝔼 log ⟨exp f(ĝ · x / √N)⟩` of this increment is
not derived here. -/
theorem hasDerivAt_cascadeTruncatedMeanLogPartition_t {r N : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s : ℝ => cascadeTruncatedMeanLogPartition (N := N) ζ L f b s h u)
      (N * ∫ u_c, ∫ n, ∫ ω,
        (enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u (n + 1) ω -
          enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω)
          ∂(((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod
            (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1))
          ∂poissonMeasure (N * t).toNNReal ∂cascadeLaw(ζ)) t := by
  set PF := fieldLaw[N, L]
  set PJ := perturbLaw[N, L]
  set PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
  set P := (PF.prod PJ).prod PX
  set F : ℝ → ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → ℝ := fun s u_c =>
    enrichedMeanLogPartition (N := N) f (truncatedCascadeWeight L u_c) b s h u
  set F' : ((Σ p : ℕ, Fin p → ℕ) → ℕ → ℝ≥0∞) → ℝ := fun u_c =>
    N * ∫ n, ∫ ω,
      (enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u (n + 1) ω -
        enrichedLogPartition f (truncatedCascadeWeight L u_c) h b u n ω)
      ∂P ∂poissonMeasure (N * t).toNNReal
  have hdiff : ∀ u_c, HasDerivAt (fun s => F s u_c) (F' u_c) t := fun u_c =>
    hasDerivAt_integral_poissonMeasure_enrichedLogPartition hN hf hC
      (truncatedCascadeWeight L u_c) h0 hm hb hb0 hu ht
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) cascadeLaw(ζ) :=
    Filter.Eventually.of_forall fun s =>
      (measurable_enrichedMeanLogPartition_truncatedCascadeWeight L hf b s h u).aestronglyMeasurable
  have hint : Integrable (F t) cascadeLaw(ζ) :=
    integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono hf hC
      h0 hm hb hb0 hu ht.le
  have hmeas' : AEStronglyMeasurable F' cascadeLaw(ζ) := by
    have hseq : ∀ u_c, Tendsto (fun k : ℕ =>
        ((k : ℝ) + 1) * (F (t + ((k : ℝ) + 1)⁻¹) u_c - F t u_c)) atTop (𝓝 (F' u_c)) :=
      fun u_c => by
        have hd := (hdiff u_c).tendsto_slope_zero_right
        have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            tendsto_one_div_add_atTop_nhds_zero_nat
            (Eventually.of_forall fun k => Set.mem_Ioi.2 (by positivity))
        have hc := hd.comp hinv
        simpa only [Function.comp_def, smul_eq_mul, one_div, inv_inv] using hc
    exact aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (fun k : ℕ => (((measurable_enrichedMeanLogPartition_truncatedCascadeWeight L hf b
          (t + ((k : ℝ) + 1)⁻¹) h u).sub
        (measurable_enrichedMeanLogPartition_truncatedCascadeWeight L hf b t h u)).const_mul
        ((k : ℝ) + 1)).aestronglyMeasurable)
      (ae_of_all _ hseq)
  have hlip : ∀ u_c, LipschitzOnWith (Real.nnabs ((C : ℝ) * N)) (fun s => F s u_c)
      (Set.Ioi (0 : ℝ)) := fun u_c => by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs,
      abs_of_nonneg (mul_nonneg C.coe_nonneg (Nat.cast_nonneg N))]
    exact abs_enrichedMeanLogPartition_sub_t_le hN hf hC
      (truncatedCascadeWeight L u_c) h0 hm hb hb0 hu hs₁.out.le hs₂.out.le
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_lip (Ioi_mem_nhds ht) hmeas hint hmeas'
    (ae_of_all _ hlip) (integrable_const _) (ae_of_all _ hdiff)).2
  simpa only [F, F', cascadeTruncatedMeanLogPartition, integral_const_mul] using hmain

/-- **Right directional derivative of `enrichedMeanLogPartition` in the field `h`** (OpenAI,
Lemma 5.3, Eq. (5.7)) for fixed leaf weights `w` and Poisson pattern mean `t ≥ 0`. -/
theorem hasDerivWithinAt_Ici_enrichedMeanLogPartition_h {r N : ℕ} (hN : N ≠ 0)
    {L : Finset (Fin r → ℕ)} [Nonempty L]
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    (w : L → ℝ) {h lam : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    (hlam0 : 0 ≤ lam 0) (hlam_m : Monotone lam)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    (t : ℝ) :
    let rPo := (N * t).toNNReal
    let P := (poissonMeasure rPo).prod
      (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod
        (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1))
    HasDerivWithinAt
      (fun a : ℝ => enrichedMeanLogPartition (N := N) f w b t (fun i => h i + a * lam i) u)
      (-(2 : ℝ)⁻¹ * ∫ d, ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.1 (τ 1).2.1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
          enrichedBaseEnergy w h b u d.2.1 x +
            ∑ j ∈ Finset.range d.1,
              f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ d.2.2 j)) ∂P)
      (Set.Ici 0) 0 := by
  intro rPo P
  set PF := fieldLaw[N, L]
  set PJ := perturbLaw[N, L]
  set PX := Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1
  set P₀ := (poissonMeasure rPo).prod (PJ.prod PX)
  have : IsProbabilityMeasure PF := inferInstance
  have : IsProbabilityMeasure PJ := inferInstance
  have : IsProbabilityMeasure PX := inferInstance
  have : IsProbabilityMeasure ((PF.prod PJ).prod PX) := inferInstance
  have : IsProbabilityMeasure P₀ := inferInstance
  have : IsProbabilityMeasure P := inferInstance
  let B : (ℕ × (JointPerturbDisorder N L × (ℕ → Fin N → ℝ))) → (Fin N → ℤˣ) × L → ℝ :=
    fun ω₀ x =>
      -Real.log (2 ^ N) + Real.log (w x.2) - N * h (Fin.last r) / 2 +
        (∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ ω₀.2.1 p) +
        ∑ j ∈ Finset.range ω₀.1,
          f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω₀.2.2 j)
  have hBm : ∀ x, Measurable (fun ω₀ => B ω₀ x) := fun x => by
    have h1 : Measurable fun ω₀ : ℕ × (JointPerturbDisorder N L × (ℕ → Fin N → ℝ)) =>
        ∑' p : ℕ × ℕ, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ ω₀.2.1 p :=
      (measurable_tsum_dotProduct _).comp (measurable_fst.comp measurable_snd)
    have h2 : Measurable fun p : ℕ × (ℕ → Fin N → ℝ) =>
        ∑ j ∈ Finset.range p.1,
          f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ p.2 j) :=
      measurable_from_prod_countable_right fun n =>
        Finset.measurable_sum (Finset.range n) fun j _ => hf.comp
          ((continuous_const.dotProduct continuous_id).measurable.comp (measurable_pi_apply j))
    exact (measurable_const.add h1).add
      (h2.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  let e : (ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ))) ≃ᵐ
      ((ℕ × (JointPerturbDisorder N L × (ℕ → Fin N → ℝ))) × FieldDisorder N L) :=
    ((MeasurableEquiv.refl ℕ).prodCongr
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans
        ((MeasurableEquiv.prodAssoc.trans
          ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm)).trans
          MeasurableEquiv.prodAssoc.symm))).trans
      MeasurableEquiv.prodAssoc.symm
  have he_apply : ∀ d, e d = ((d.1, (d.2.1.2, d.2.2)), d.2.1.1) := fun _ => rfl
  have he_mp : MeasurePreserving e P (P₀.prod PF) := by
    have h1 : MeasurePreserving (fun p : (FieldDisorder N L × JointPerturbDisorder N L) ×
          (ℕ → Fin N → ℝ) => ((p.1.2, p.2), p.1.1))
        ((PF.prod PJ).prod PX) ((PJ.prod PX).prod PF) :=
      (measurePreserving_prod_right_comm PJ PF PX).comp
        ((Measure.measurePreserving_swap).prod (MeasurePreserving.id PX))
    exact (measurePreserving_prodAssoc (poissonMeasure rPo) (PJ.prod PX) PF).symm.comp
      ((MeasurePreserving.id (poissonMeasure rPo)).prod h1)
  have hlog_eq : ∀ (a : ℝ) (d : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
        (ℕ → Fin N → ℝ))),
      enrichedLogPartition f w (fun i => h i + a * lam i) b u d.1 d.2 =
        Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (hierarchicalFieldVec (fun i => h i + a * lam i) x ⬝ᵥ (e d).2 +
            B (e d).1 x)) - a * (N * lam (Fin.last r) / 2) := fun a d => by
    simp only [enrichedLogPartition, enrichedBaseEnergy, B, he_apply]
    have hfac : ∑ x : (Fin N → ℤˣ) × L,
          Real.exp (-Real.log (2 ^ N) + Real.log (w x.2) -
              N * (h (Fin.last r) + a * lam (Fin.last r)) / 2 +
            hierarchicalFieldVec (fun i => h i + a * lam i) x ⬝ᵥ d.2.1.1 +
            (∑' p, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ d.2.1.2 p) +
            ∑ j ∈ Finset.range d.1,
              f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ d.2.2 j)) =
        Real.exp (-(a * (N * lam (Fin.last r) / 2))) *
          ∑ x : (Fin N → ℤˣ) × L,
            Real.exp (hierarchicalFieldVec (fun i => h i + a * lam i) x ⬝ᵥ d.2.1.1 +
              (-Real.log (2 ^ N) + Real.log (w x.2) - N * h (Fin.last r) / 2 +
                (∑' p, ((b p * u p) • jointMonomialVec x p) ⬝ᵥ d.2.1.2 p) +
                ∑ j ∈ Finset.range d.1,
                  f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ d.2.2 j))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [hfac, Real.log_mul (Real.exp_pos _).ne'
      (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne', Real.log_exp]
    ring
  have hint_a : ∀ a ≥ (0 : ℝ),
      Integrable (fun d => enrichedLogPartition f w (fun i => h i + a * lam i)
        b u d.1 d.2) P := fun a ha => by
    have ha0 : 0 ≤ h 0 + a * lam 0 := add_nonneg h0 (mul_nonneg ha hlam0)
    have ham : Monotone (fun i => h i + a * lam i) := hm.add (hlam_m.const_mul ha)
    have hB0 : MemLp (fun ω => Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy w (fun i => h i + a * lam i) b u ω x))) 2 (PF.prod PJ) := by
      simpa only [Pi.zero_apply, add_zero] using
        (variance_enrichedBaseEnergy_add_le hN w ha0 ham hb hb0 hu 0).1
    have hmeas_d : AEStronglyMeasurable
        (fun d : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) =>
          enrichedLogPartition f w (fun i => h i + a * lam i) b u d.1 d.2) P := by
      refine (measurable_from_prod_countable_right fun n => ?_).aestronglyMeasurable
      refine Real.measurable_log.comp
        (Finset.measurable_sum _ fun x _ => Real.measurable_exp.comp ?_)
      exact ((measurable_enrichedBaseEnergy w (fun i => h i + a * lam i) b u x).comp
          measurable_fst).add
        (Finset.measurable_sum (Finset.range n) fun j _ =>
          (hf.comp ((continuous_const.dotProduct continuous_id).measurable)).comp
            ((measurable_pi_apply j).comp measurable_snd))
    have hdom : Integrable (fun d : ℕ × ((FieldDisorder N L × JointPerturbDisorder N L) ×
          (ℕ → Fin N → ℝ)) =>
        |Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (enrichedBaseEnergy w (fun i => h i + a * lam i) b u d.2.1 x))| +
          (C : ℝ) * (d.1 : ℝ)) P :=
      (((hB0.integrable one_le_two).comp_fst PX).abs.comp_snd (poissonMeasure rPo)).add
        ((((memLp_natCast_poissonMeasure rPo).integrable one_le_two).const_mul (C : ℝ)).comp_fst
          ((PF.prod PJ).prod PX))
    refine hdom.mono' hmeas_d (ae_of_all _ fun d => ?_)
    have hstep : ∀ k : ℕ, |enrichedLogPartition f w (fun i => h i + a * lam i) b u k d.2 -
        Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (enrichedBaseEnergy w (fun i => h i + a * lam i) b u d.2.1 x))| ≤
        (C : ℝ) * (k : ℝ) := by
      intro k
      induction k with
      | zero => simp [enrichedLogPartition]
      | succ k ih =>
        have h1 := abs_log_sum_exp_add_sum_range_succ_sub_le
          (B := fun (ω : (FieldDisorder N L × JointPerturbDisorder N L) × (ℕ → Fin N → ℝ)) x =>
            enrichedBaseEnergy w (fun i => h i + a * lam i) b u ω.1 x)
          (ε := fun j ω x => f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ ω.2 j))
          (C := C) (fun _ _ _ => hC _) k d.2
        have htri := abs_sub_le
          (enrichedLogPartition f w (fun i => h i + a * lam i) b u (k + 1) d.2)
          (enrichedLogPartition f w (fun i => h i + a * lam i) b u k d.2)
          (Real.log (∑ x : (Fin N → ℤˣ) × L,
            Real.exp (enrichedBaseEnergy w (fun i => h i + a * lam i) b u d.2.1 x)))
        change |enrichedLogPartition f w (fun i => h i + a * lam i) b u (k + 1) d.2 -
          enrichedLogPartition f w (fun i => h i + a * lam i) b u k d.2| ≤ C at h1
        push_cast; linarith
    have := abs_sub_abs_le_abs_sub
      (enrichedLogPartition f w (fun i => h i + a * lam i) b u d.1 d.2)
      (Real.log (∑ x : (Fin N → ℤˣ) × L,
        Real.exp (enrichedBaseEnergy w (fun i => h i + a * lam i) b u d.2.1 x)))
    rw [Real.norm_eq_abs]; linarith [hstep d.1]
  have hmean_rew : ∀ a ≥ (0 : ℝ),
      enrichedMeanLogPartition (N := N) f w b t (fun i => h i + a * lam i) u =
        (∫ ω₀, ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (hierarchicalFieldVec (fun i => h i + a * lam i) x ⬝ᵥ z +
            B ω₀ x)) ∂PF ∂P₀) - a * (N * lam (Fin.last r) / 2) := fun a ha => by
    have hi := hint_a a ha
    rw [enrichedMeanLogPartition, ← integral_prod _ hi]
    have hhi_e : Integrable (fun q : (ℕ × (JointPerturbDisorder N L × (ℕ → Fin N → ℝ))) ×
          FieldDisorder N L =>
        Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (hierarchicalFieldVec (fun i => h i + a * lam i) x ⬝ᵥ q.2 +
            B q.1 x)) - a * (N * lam (Fin.last r) / 2)) (P₀.prod PF) :=
      (he_mp.integrable_comp_emb e.measurableEmbedding).1 (hi.congr (ae_of_all _ (hlog_eq a)))
    have h1 : ∫ d, enrichedLogPartition f w (fun i => h i + a * lam i) b u d.1 d.2 ∂P =
        ∫ q, (Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (hierarchicalFieldVec (fun i => h i + a * lam i) x ⬝ᵥ q.2 +
            B q.1 x)) - a * (N * lam (Fin.last r) / 2)) ∂(P₀.prod PF) := by
      rw [← he_mp.integral_comp']
      exact integral_congr_ae (ae_of_all _ (hlog_eq a))
    have hhi_log : Integrable (fun q : (ℕ × (JointPerturbDisorder N L × (ℕ → Fin N → ℝ))) ×
          FieldDisorder N L =>
        Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (hierarchicalFieldVec (fun i => h i + a * lam i) x ⬝ᵥ q.2 +
            B q.1 x))) (P₀.prod PF) :=
      (hhi_e.add (integrable_const (a * (N * lam (Fin.last r) / 2)))).congr
        (ae_of_all _ fun q => sub_add_cancel _ _)
    rw [h1, integral_sub hhi_log (integrable_const _),
      integral_const, probReal_univ, one_smul, integral_prod _ hhi_log]
  have hB0 : Integrable (fun ω₀ => ∫ z, Real.log (∑ x : (Fin N → ℤˣ) × L,
      Real.exp (hierarchicalFieldVec h x ⬝ᵥ z + B ω₀ x)) ∂PF) P₀ := by
    have hi0 := hint_a 0 le_rfl
    have hhi0 : Integrable (fun q : (ℕ × (JointPerturbDisorder N L × (ℕ → Fin N → ℝ))) ×
          FieldDisorder N L =>
        Real.log (∑ x : (Fin N → ℤˣ) × L,
          Real.exp (hierarchicalFieldVec h x ⬝ᵥ q.2 + B q.1 x))) (P₀.prod PF) := by
      refine (he_mp.integrable_comp_emb e.measurableEmbedding).1
        (hi0.congr (ae_of_all _ fun d => ?_))
      have h0d := hlog_eq 0 d
      have hfun : (fun i => h i + 0 * lam i) = h := by funext i; simp
      simp only [Function.comp_apply]
      rw [hfun] at h0d ⊢
      simpa only [zero_mul, sub_zero] using h0d
    exact hhi0.integral_prod_left
  have hd := hasDerivWithinAt_Ici_integral_hierarchicalField_sub P₀ h0 hm hlam0 hlam_m hBm hB0
  have hd_congr := hd.congr (fun a ha => hmean_rew a ha) (hmean_rew 0 le_rfl)
  refine hd_congr.congr_deriv ?_
  congr 1
  have hg_eq : ∀ d,
      (Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
        hierarchicalFieldVec h x ⬝ᵥ (e d).2 + B (e d).1 x) =
      Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
        enrichedBaseEnergy w h b u d.2.1 x +
          ∑ j ∈ Finset.range d.1,
            f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ d.2.2 j) := fun d => by
    simp only [enrichedBaseEnergy, B, he_apply]
    congr 1; funext x; ring
  have hE : ∀ x : (Fin N → ℤˣ) × L,
      AEMeasurable (fun q : (ℕ × (JointPerturbDisorder N L × (ℕ → Fin N → ℝ))) ×
          FieldDisorder N L =>
        hierarchicalFieldVec h x ⬝ᵥ q.2 + B q.1 x) (P₀.prod PF) := fun x =>
    ((by simp only [dotProduct]; fun_prop :
      Measurable fun z : FieldDisorder N L =>
        hierarchicalFieldVec h x ⬝ᵥ z).comp measurable_snd |>.add
      ((hBm x).comp measurable_fst)).aemeasurable
  rw [← integral_prod _ (integrable_integral_pi_count_tilted_det hE _), ← he_mp.integral_comp']
  exact integral_congr_ae (ae_of_all _ fun d => by simp only [hg_eq d])

/-- **Right directional derivative of `cascadeTruncatedMeanLogPartition` in the field `h`**
(OpenAI, Lemma 5.3, Eq. (5.7) for the cascade-averaged finite-leaf enriched model). -/
theorem hasDerivWithinAt_Ici_cascadeTruncatedMeanLogPartition_h {r N : ℕ} (hN : N ≠ 0)
    {ζ : ℕ → ℝ} (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1)
    (hmono : StrictMonoOn ζ (Set.Iio r)) {L : Finset (Fin r → ℕ)} [Nonempty L]
    [MeasurableSpace ((Fin N → ℤˣ) × L)] [MeasurableSingletonClass ((Fin N → ℤˣ) × L)]
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {h lam : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    (hlam0 : 0 ≤ lam 0) (hlam_m : Monotone lam)
    {b u : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p) {K : ℝ} (hu : ∀ p, |u p| ≤ K)
    {t : ℝ} (ht : 0 ≤ t) :
    let rPo := (N * t).toNNReal
    let P := (poissonMeasure rPo).prod
      (((fieldLaw[N, L]).prod (perturbLaw[N, L])).prod
        (Measure.infinitePi fun _ : ℕ => Measure.pi fun _ : Fin N => gaussianReal 0 1))
    HasDerivWithinAt
      (fun a : ℝ => cascadeTruncatedMeanLogPartition (N := N) ζ L f b t
        (fun i => h i + a * lam i) u)
      (-(2 : ℝ)⁻¹ * ∫ u_c, ∫ d, ∫ τ,
        ((fun i : Fin N => (((τ 0).1 i : ℤ) : ℝ)) ⬝ᵥ (fun i => (((τ 1).1 i : ℤ) : ℝ))) *
          lam (Fin.prefixOverlap (τ 0).2.1 (τ 1).2.1)
        ∂(Measure.pi fun _ : Fin 2 => Measure.count.tilted fun x : (Fin N → ℤˣ) × L =>
          enrichedBaseEnergy (truncatedCascadeWeight L u_c) h b u d.2.1 x +
            ∑ j ∈ Finset.range d.1,
              f ((fun i : Fin N => (√(N : ℝ))⁻¹ * ((x.1 i : ℤ) : ℝ)) ⬝ᵥ d.2.2 j))
        ∂P ∂cascadeLaw(ζ))
      (Set.Ici 0) 0 := by
  intro rPo P
  have hpoint_deriv := fun u_c =>
    hasDerivWithinAt_Ici_enrichedMeanLogPartition_h hN hf hC (truncatedCascadeWeight L u_c)
      h0 hm hlam0 hlam_m hb hb0 hu t
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslope_eq : ∀ a ∈ Set.Ioi (0 : ℝ),
      slope (fun s : ℝ => cascadeTruncatedMeanLogPartition (N := N) ζ L f b t
          (fun i => h i + s * lam i) u) 0 a =
        ∫ u_c, slope (fun s : ℝ => enrichedMeanLogPartition (N := N) f
          (truncatedCascadeWeight L u_c) b t (fun i => h i + s * lam i) u) 0 a
          ∂cascadeLaw(ζ) := fun a ha => by
    have ha0 : 0 ≤ h 0 + a * lam 0 := add_nonneg h0 (mul_nonneg ha.out.le hlam0)
    have ham : Monotone (fun i => h i + a * lam i) := hm.add (hlam_m.const_mul ha.out.le)
    simp only [slope_def_field, sub_zero, cascadeTruncatedMeanLogPartition, zero_mul, add_zero]
    rw [← integral_sub
      (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono
        hf hC ha0 ham hb hb0 hu ht)
      (integrable_enrichedMeanLogPartition_truncatedCascadeWeight hN hζ0 hζ1 hmono
        hf hC h0 hm hb hb0 hu ht),
      ← integral_div]
  rw [Set.Ici_sdiff_left, ← integral_const_mul]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := cascadeLaw(ζ)) (l := 𝓝[>] (0 : ℝ))
    (bound := fun _ => (3 / 2 : ℝ) * N * lam (Fin.last r))
    (F := fun a u_c => slope (fun s : ℝ => enrichedMeanLogPartition (N := N) f
      (truncatedCascadeWeight L u_c) b t (fun i => h i + s * lam i) u) 0 a)
    (eventually_nhdsWithin_of_forall fun a _ => by
      simp only [slope_def_field, sub_zero, zero_mul, add_zero]
      exact (((measurable_enrichedMeanLogPartition_truncatedCascadeWeight L hf b t
          (fun i => h i + a * lam i) u).sub
        (measurable_enrichedMeanLogPartition_truncatedCascadeWeight L hf b t h
          u)).div_const a).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun a ha => ae_of_all _ fun u_c => by
      have ha_pos : 0 < a := ha
      have ha0 : 0 ≤ h 0 + a * lam 0 := add_nonneg h0 (mul_nonneg ha_pos.le hlam0)
      have ham : Monotone (fun i => h i + a * lam i) := hm.add (hlam_m.const_mul ha_pos.le)
      simp only [slope_def_field, sub_zero, zero_mul, add_zero, Real.norm_eq_abs, abs_div,
        abs_of_pos ha_pos]
      rw [div_le_iff₀ ha_pos]
      have hlip := abs_enrichedMeanLogPartition_sub_hu_le hN hf hC
        (truncatedCascadeWeight L u_c) ha0 ham h0 hm hb hb0 hu hu
        (δh := a * lam (Fin.last r)) (fun i => by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos ha_pos,
            abs_of_nonneg (hlam0.trans (hlam_m (Fin.zero_le i)))]
          exact mul_le_mul_of_nonneg_left (hlam_m (Fin.le_last i)) ha_pos.le)
        (δu := 0) (fun p => by simp) t
      simp only [mul_zero, zero_mul, add_zero] at hlip
      linarith)
    (integrable_const _)
    (ae_of_all _ fun u_c => by
      have hd := hasDerivWithinAt_iff_tendsto_slope.1 (hpoint_deriv u_c)
      rw [Set.Ici_sdiff_left] at hd
      exact hd)
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun a ha => (hslope_eq a ha).symm)

end CascadeAveragedModel

section ComparisonFunctional

private theorem abs_extend_perturbation_le_two {m : ℕ} (enum : Fin m ↪ ℕ × ℕ)
    {v : Fin m → ℝ} (hv : ∀ j, v j ∈ Set.Icc (1 : ℝ) 2) (p : ℕ × ℕ) :
    |Function.extend enum v (fun _ => (3 / 2 : ℝ)) p| ≤ 2 := by
  classical
  by_cases h : ∃ j : Fin m, enum j = p
  · obtain ⟨j, rfl⟩ := h
    rw [enum.injective.extend_apply]
    exact abs_le.2 ⟨by linarith [(hv j).1], (hv j).2⟩
  · rw [Function.extend_apply' _ _ _ h]
    norm_num

private theorem abs_extend_perturbation_sub_le_dist {m : ℕ} (enum : Fin m ↪ ℕ × ℕ)
    (v₁ v₂ : Fin m → ℝ) (p : ℕ × ℕ) :
    |Function.extend enum v₁ (fun _ => (3 / 2 : ℝ)) p -
        Function.extend enum v₂ (fun _ => (3 / 2 : ℝ)) p| ≤ dist v₁ v₂ := by
  classical
  by_cases h : ∃ j : Fin m, enum j = p
  · obtain ⟨j, rfl⟩ := h
    rw [enum.injective.extend_apply, enum.injective.extend_apply]
    exact (Real.dist_eq (v₁ j) (v₂ j)).symm.le.trans (dist_le_pi_dist v₁ v₂ j)
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, sub_self, abs_zero]
    exact dist_nonneg

/-- **Comparison functional `J_N` for the cascade-averaged finite-leaf enriched model**
(the analogue of OpenAI, Eq. (5.9)):
`J_N(t, h, u) = -N⁻¹ cascadeTruncatedMeanLogPartition(t, h, u) - ½ ∑ w_i q_i h_i + S_q +
  t (V_q + δ) + ∑_{j < m} pen_j (u_j - 3/2)²`.
It differs from (5.9) in four ways: the cascade is truncated to the finite leaf set `L`; the
numbers `S_q` and `V_q` are parameters (the paper's `S_I(q)` and `V_f(q)`); the penalty weights
`pen_j` are parameters (the paper's `2^{-j}`); and only the `m` coordinates `enum j` of the
perturbation are free, the others being fixed at `3/2`. -/
noncomputable def cascadeComparisonFunctional {r N m : ℕ} (ζ : ℕ → ℝ)
    (L : Finset (Fin r → ℕ)) (f : ℝ → ℝ) (b : ℕ × ℕ → ℝ)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ)
    (x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)) : ℝ :=
  -(N : ℝ)⁻¹ * cascadeTruncatedMeanLogPartition (N := N) ζ L f b x.1 x.2.1
      (Function.extend enum x.2.2 fun _ => (3 / 2 : ℝ)) -
    (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
      ((if i.val + 1 ≤ r then ζ i.val else 1) -
        (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * x.2.1 i +
    S_q + x.1 * (V_q + δ) +
    ∑ j : Fin m, pen j * (x.2.2 j - 3 / 2) ^ 2

/-- **Continuity of `cascadeComparisonFunctional` on the compact parameter box**
`[0, α] × {0 ≤ h_0 ≤ … ≤ h_r ≤ H} × [1, 2]^m`. -/
theorem continuousOn_cascadeComparisonFunctional {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} [Nonempty L] {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0}
    (hC : ∀ y, |f y| ≤ C) {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    (q : Fin (r + 1) → ℝ) (S_q V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) (pen : Fin m → ℝ)
    {α H : ℝ} :
    let S : Set (ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ)) :=
      Set.Icc 0 α ×ˢ ({h : Fin (r + 1) → ℝ | 0 ≤ h 0 ∧ Monotone h ∧ h (Fin.last r) ≤ H} ×ˢ
        Set.pi Set.univ fun _ : Fin m => Set.Icc (1 : ℝ) 2)
    ContinuousOn (cascadeComparisonFunctional (N := N) ζ L f b q S_q V_q δ enum pen) S := by
  intro S
  set u_of : (Fin m → ℝ) → ℕ × ℕ → ℝ := fun v => Function.extend enum v (fun _ => (3 / 2 : ℝ))
  have hu_bound : ∀ v ∈ Set.pi Set.univ (fun _ : Fin m => Set.Icc (1 : ℝ) 2),
      ∀ p, |u_of v p| ≤ 2 := fun v hv =>
    abs_extend_perturbation_le_two enum (fun j => hv j (Set.mem_univ j))
  have hu_diff : ∀ v₁ v₂ : Fin m → ℝ, ∀ p, |u_of v₁ p - u_of v₂ p| ≤ dist v₁ v₂ :=
    abs_extend_perturbation_sub_le_dist enum
  have hF_lip : ContinuousOn (fun x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) =>
      cascadeTruncatedMeanLogPartition (N := N) ζ L f b x.1 x.2.1 (u_of x.2.2)) S := by
    set K_lip : ℝ := (C : ℝ) * N + (3 / 2 : ℝ) * N + 4 * ∑' p, b p ^ 2
    have hK0 : 0 ≤ K_lip := by
      have hsq : 0 ≤ ∑' p, b p ^ 2 := tsum_nonneg fun p => sq_nonneg _
      positivity
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.nnabs K_lip) fun x hx y hy => ?_).continuousOn
    rw [Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hK0]
    have hx1 : 0 ≤ x.1 := hx.1.1
    have hy1 : 0 ≤ y.1 := hy.1.1
    have hxh0 : 0 ≤ x.2.1 0 := hx.2.1.1
    have hxhm : Monotone x.2.1 := hx.2.1.2.1
    have hyh0 : 0 ≤ y.2.1 0 := hy.2.1.1
    have hyhm : Monotone y.2.1 := hy.2.1.2.1
    have hxu : ∀ p, |u_of x.2.2 p| ≤ 2 := hu_bound x.2.2 hx.2.2
    have hyu : ∀ p, |u_of y.2.2 p| ≤ 2 := hu_bound y.2.2 hy.2.2
    have h1 := abs_cascadeTruncatedMeanLogPartition_sub_t_le (L := L) hN hζ0 hζ1 hmono hf hC
      hxh0 hxhm hb hb0 hxu hx1 hy1
    have h2 := abs_cascadeTruncatedMeanLogPartition_sub_hu_le (L := L) hN hζ0 hζ1 hmono hf hC
      hxh0 hxhm hyh0 hyhm hb hb0 hxu hyu
      (δh := dist x.2.1 y.2.1) (fun i => (Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist _ _ i))
      (δu := dist x.2.2 y.2.2) (hu_diff x.2.2 y.2.2) hy1
    have htri := abs_sub_le
      (cascadeTruncatedMeanLogPartition (N := N) ζ L f b x.1 x.2.1 (u_of x.2.2))
      (cascadeTruncatedMeanLogPartition (N := N) ζ L f b y.1 x.2.1 (u_of x.2.2))
      (cascadeTruncatedMeanLogPartition (N := N) ζ L f b y.1 y.2.1 (u_of y.2.2))
    have hd1 : |x.1 - y.1| ≤ dist x y := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have hd2 : dist x.2.1 y.2.1 ≤ dist x y := by
      rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
    have hd3 : dist x.2.2 y.2.2 ≤ dist x y := by
      rw [Prod.dist_eq, Prod.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _)
    have hsq : 0 ≤ ∑' p, b p ^ 2 := tsum_nonneg fun p => sq_nonneg _
    have hC0 : (0 : ℝ) ≤ C * N := by positivity
    have h32 : (0 : ℝ) ≤ (3 / 2 : ℝ) * N := by positivity
    calc |cascadeTruncatedMeanLogPartition (N := N) ζ L f b x.1 x.2.1 (u_of x.2.2) -
            cascadeTruncatedMeanLogPartition (N := N) ζ L f b y.1 y.2.1 (u_of y.2.2)|
        ≤ (C : ℝ) * N * |x.1 - y.1| +
            ((3 / 2 : ℝ) * N * dist x.2.1 y.2.1 +
              2 * 2 * dist x.2.2 y.2.2 * ∑' p, b p ^ 2) := by linarith
      _ ≤ (C : ℝ) * N * dist x y +
            ((3 / 2 : ℝ) * N * dist x y + 2 * 2 * dist x y * ∑' p, b p ^ 2) := by gcongr
      _ = K_lip * dist x y := by simp only [K_lip]; ring
  unfold cascadeComparisonFunctional
  have h1 : ContinuousOn (fun x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) =>
      -(N : ℝ)⁻¹ * cascadeTruncatedMeanLogPartition (N := N) ζ L f b x.1 x.2.1 (u_of x.2.2)) S :=
    continuousOn_const.mul hF_lip
  have h2 : ContinuousOn (fun x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) =>
      (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
        ((if i.val + 1 ≤ r then ζ i.val else 1) -
          (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * x.2.1 i) S :=
    (Continuous.continuousOn (by fun_prop))
  have h3 : ContinuousOn (fun x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) => S_q) S :=
    continuousOn_const
  have h4 : ContinuousOn (fun x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) => x.1 * (V_q + δ)) S :=
    (Continuous.continuousOn (by fun_prop))
  have h5 : ContinuousOn (fun x : ℝ × (Fin (r + 1) → ℝ) × (Fin m → ℝ) =>
      ∑ j : Fin m, pen j * (x.2.2 j - 3 / 2) ^ 2) S :=
    (Continuous.continuousOn (by fun_prop))
  exact (((h1.sub h2).add h3).add h4).add h5

/-- **Uniform lower bound on `cascadeComparisonFunctional` at `t = 0`** (OpenAI, proof of
Lemma 5.4), for any number `S_q` above `ℓ(h) + ½ ∫₀¹ h(u) q(u) du`. The paper's case
`S_q = S_I(q)`, where this bound is the definition of the entropy, is
`cascadeComparisonFunctional_isingEntropy_zero_t_ge`. At `t = 0`, for any feasible `(h, u)`,
`J_N(0, h, u) ≥ -N⁻¹ (𝔼[-log ∑_{β ∈ L} v_β] + 2 ∑' p, b p ^ 2)`. -/
theorem cascadeComparisonFunctional_zero_t_ge {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} (h0L : (fun _ : Fin r => (0 : ℕ)) ∈ L)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {q : Fin (r + 1) → ℝ} {S_q V_q δ : ℝ} (enum : Fin m ↪ ℕ × ℕ)
    {pen : Fin m → ℝ} (hpen : ∀ j, 0 ≤ pen j)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {v : Fin m → ℝ} (hv : ∀ j, v j ∈ Set.Icc (1 : ℝ) 2)
    (hSq : isingFieldFunctional (r + 1)
        (fun i => if i = 0 then 0 else if i ≤ r then ζ (i - 1) else 1) (extendFieldPath h) +
      (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1),
        ((if i.val + 1 ≤ r then ζ i.val else 1) -
          (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i ≤ S_q) :
    -((N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) +
        2 * ∑' p, b p ^ 2)) ≤
      cascadeComparisonFunctional (N := N) ζ L f b q S_q V_q δ enum pen (0, h, v) := by
  have : Nonempty L := ⟨⟨fun _ => 0, h0L⟩⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set u_full : ℕ × ℕ → ℝ := Function.extend enum v (fun _ => (3 / 2 : ℝ))
  have hu_bound : ∀ p, |u_full p| ≤ 2 := abs_extend_perturbation_le_two enum hv
  have hpert := (cascadeTruncatedMeanLogPartition_mem_Icc_of_perturbation (N := N) (L := L) hN
    hζ0 hζ1 hmono hf hC h0 hm hb hb0 hu_bound le_rfl).2
  have hzero := cascadeTruncatedMeanLogPartition_zero_t_zero_u_le (N := N) hN hζ0 hζ1 hmono h0L
    hf hC b hb hb0 h0 hm
  have hpen_nonneg : 0 ≤ ∑ j : Fin m, pen j * (v j - 3 / 2) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hpen j) (sq_nonneg _)
  have hL_le : cascadeTruncatedMeanLogPartition (N := N) ζ L f b 0 h u_full ≤
      N * isingFieldFunctional (r + 1)
        (fun i => if i = 0 then 0 else if i ≤ r then ζ (i - 1) else 1) (extendFieldPath h) +
      (∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) +
      2 * ∑' p, b p ^ 2 := by
    have : ((2 : ℝ) ^ 2 * ∑' p, b p ^ 2) / 2 = 2 * ∑' p, b p ^ 2 := by ring
    linarith [hpert, hzero]
  have hdiv : (N : ℝ)⁻¹ * cascadeTruncatedMeanLogPartition (N := N) ζ L f b 0 h u_full ≤
      isingFieldFunctional (r + 1)
        (fun i => if i = 0 then 0 else if i ≤ r then ζ (i - 1) else 1) (extendFieldPath h) +
      (N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) +
        2 * ∑' p, b p ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hL_le (inv_nonneg.2 hNpos.le)
    rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul] at hmul
    linarith
  unfold cascadeComparisonFunctional
  dsimp only
  linarith

/-- **The face `t = 0` of the comparison functional, with the entropy of the paper** (OpenAI,
proof of Lemma 5.4: "at `t = 0`, the entropy definition and (5.4) give `J_N(0, h, u) ≥ -O(e_N²)`").
Here `S_q = S_I(q)` for the step path `q` on the cascade partition, and `S_I(q) < ∞`. -/
theorem cascadeComparisonFunctional_isingEntropy_zero_t_ge {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} (h0L : (fun _ : Fin r => (0 : ℕ)) ∈ L)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {q : Fin (r + 1) → ℝ} (q0 : 0 ≤ q 0) (hqm : Monotone q)
    (hS : isingEntropy (stepPath (r + 1)
      (fun i => if i = 0 then 0 else if i ≤ r then ζ (i - 1) else 1) (extendFieldPath q)) ≠ ⊤)
    (V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ) {pen : Fin m → ℝ} (hpen : ∀ j, 0 ≤ pen j)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h)
    {v : Fin m → ℝ} (hv : ∀ j, v j ∈ Set.Icc (1 : ℝ) 2) :
    -((N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) +
        2 * ∑' p, b p ^ 2)) ≤
      cascadeComparisonFunctional (N := N) ζ L f b q
        (isingEntropy (stepPath (r + 1)
          (fun i => if i = 0 then 0 else if i ≤ r then ζ (i - 1) else 1)
            (extendFieldPath q))).toReal V_q δ enum pen (0, h, v) := by
  refine cascadeComparisonFunctional_zero_t_ge hN hζ0 hζ1 hmono h0L hf hC hb hb0 enum hpen h0 hm
    hv ?_
  have hle := EReal.toReal_le_toReal (le_isingEntropy _ (isStepPath_extendFieldPath hζ0 hζ1 hmono
    h0 hm)) (EReal.coe_ne_bot _) hS
  rw [EReal.toReal_coe, integral_stepPath_extendFieldPath_mul hζ0 hζ1 hmono h0 hm q0 hqm] at hle
  calc _ = _ := by
        rw [Finset.mul_sum, Finset.sum_div]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by
          have hne : i.val + 1 ≠ 0 := Nat.succ_ne_zero i.val
          simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
          ring
    _ ≤ _ := hle
/-- **Uniform lower bound on `cascadeComparisonFunctional` on the top face `h r = H`** (OpenAI,
Lemma 5.4, Eq. (5.11)): for any feasible `(t, h, v)` with `h (Fin.last r) = H`. The hypothesis
`0 ≤ S_q` holds for the paper's `S_q = S_I(q).toReal` by `isingEntropy_nonneg`. The coefficient
`w_r (1 - q_r) / 2` of `H` is positive when `q_r < 1`, as the paper assumes;
`J_N(t, h, v) ≥ w_r (1 - q_r) / 2 * H - √H 𝔼|G| - C_ζ - α (C + |V_q + δ|) -
  N⁻¹ (𝔼[-log ∑_{β ∈ L} v_β] + 2 ∑' p, b p ^ 2)`. -/
theorem cascadeComparisonFunctional_top_face_ge {r N m : ℕ} (hN : N ≠ 0) {ζ : ℕ → ℝ}
    (hζ0 : ∀ p < r, 0 < ζ p) (hζ1 : ∀ p < r, ζ p < 1) (hmono : StrictMonoOn ζ (Set.Iio r))
    {L : Finset (Fin r → ℕ)} (h0L : (fun _ : Fin r => (0 : ℕ)) ∈ L)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ≥0} (hC : ∀ y, |f y| ≤ C)
    {b : ℕ × ℕ → ℝ} (hb : Summable b) (hb0 : ∀ p, 0 ≤ b p)
    {q : Fin (r + 1) → ℝ} (hq_le : ∀ i, q i ≤ 1)
    {S_q : ℝ} (hSq0 : 0 ≤ S_q) (V_q δ : ℝ) (enum : Fin m ↪ ℕ × ℕ)
    {pen : Fin m → ℝ} (hpen : ∀ j, 0 ≤ pen j)
    {α H : ℝ} {t : ℝ} (ht0 : 0 ≤ t) (htα : t ≤ α)
    {h : Fin (r + 1) → ℝ} (h0 : 0 ≤ h 0) (hm : Monotone h) (hH : h (Fin.last r) = H)
    {v : Fin m → ℝ} (hv : ∀ j, v j ∈ Set.Icc (1 : ℝ) 2) :
    let ζ_ext : ℕ → ℝ := fun i => if i = 0 then 0 else if i ≤ r then ζ (i - 1) else 1
    let w_last : ℝ := 1 - ζ_ext r
    let C_ζ : ℝ := ∑ p ∈ Finset.Ico 1 (r + 1), Real.log 2 / ζ_ext p
    (w_last * (1 - q (Fin.last r)) / 2) * H - √H * (∫ y, |y| ∂gaussianReal 0 1) - C_ζ -
        α * ((C : ℝ) + |V_q + δ|) -
        (N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) +
          2 * ∑' p, b p ^ 2) ≤
      cascadeComparisonFunctional (N := N) ζ L f b q S_q V_q δ enum pen (t, h, v) := by
  intro ζ_ext w_last C_ζ
  have : Nonempty L := ⟨⟨fun _ => 0, h0L⟩⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set u_full : ℕ × ℕ → ℝ := Function.extend enum v (fun _ => (3 / 2 : ℝ))
  have hu_bound : ∀ p, |u_full p| ≤ 2 := abs_extend_perturbation_le_two enum hv
  have ht_lip := abs_cascadeTruncatedMeanLogPartition_sub_t_le (L := L) hN hζ0 hζ1 hmono hf hC
    h0 hm hb hb0 hu_bound ht0 le_rfl
  rw [sub_zero, abs_of_nonneg ht0] at ht_lip
  have hpert := (cascadeTruncatedMeanLogPartition_mem_Icc_of_perturbation (N := N) (L := L) hN
    hζ0 hζ1 hmono hf hC h0 hm hb hb0 hu_bound le_rfl).2
  have hzero := cascadeTruncatedMeanLogPartition_zero_t_zero_u_le (N := N) hN hζ0 hζ1 hmono h0L
    hf hC b hb hb0 h0 hm
  have hL_le : (N : ℝ)⁻¹ * cascadeTruncatedMeanLogPartition (N := N) ζ L f b t h u_full ≤
      isingFieldFunctional (r + 1) ζ_ext (extendFieldPath h) + (C : ℝ) * t +
      (N : ℝ)⁻¹ * ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) +
        2 * ∑' p, b p ^ 2) := by
    have h1 : cascadeTruncatedMeanLogPartition (N := N) ζ L f b t h u_full ≤
        N * isingFieldFunctional (r + 1) ζ_ext (extendFieldPath h) + (C : ℝ) * N * t +
        ((∫ u_c, -Real.log (∑ β ∈ L, cascadeWeight(r, u_c; β)) ∂cascadeLaw(ζ)) +
          2 * ∑' p, b p ^ 2) := by
      have hsub := (abs_le.1 ht_lip).2
      have : ((2 : ℝ) ^ 2 * ∑' p, b p ^ 2) / 2 = 2 * ∑' p, b p ^ 2 := by ring
      linarith [hsub, hpert, hzero]
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hNpos.le)
    have hc1 : (N : ℝ)⁻¹ * ((N : ℝ) * isingFieldFunctional (r + 1) ζ_ext (extendFieldPath h)) =
        isingFieldFunctional (r + 1) ζ_ext (extendFieldPath h) := by
      rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
    have hc2 : (N : ℝ)⁻¹ * ((C : ℝ) * N * t) = (C : ℝ) * t := by
      field_simp [hNpos.ne']
    linarith [hmul, hc1, hc2]
  have hstep : IsStepPath (r + 1) ζ_ext (extendFieldPath h) :=
    isStepPath_extendFieldPath hζ0 hζ1 hmono h0 hm
  have hgrow := isingFieldFunctional_le_sqrt_mul_add_sub hstep
  have hint_eq : ∫ u in (0 : ℝ)..1, stepPath (r + 1) ζ_ext (extendFieldPath h) u =
      ∑ i : Fin (r + 1), (ζ_ext (i.val + 1) - ζ_ext i.val) * h i := by
    have h1 := hstep.integral_eq_sum (fun i hi u hu => hstep.stepPath_of_mem_Ico hi hu)
      (Nat.zero_le _)
    rw [hstep.weight_zero, ← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [extendFieldPath_succ]
  have hh1 : extendFieldPath h 1 = h 0 := by
    simpa only [Fin.val_zero, zero_add] using extendFieldPath_succ h 0
  have hsq_le : √(h 0) ≤ √H := Real.sqrt_le_sqrt (hH ▸ hm (Fin.zero_le _))
  have hmG : 0 ≤ ∫ y, |y| ∂gaussianReal 0 1 := integral_nonneg fun _ => abs_nonneg _
  have hsum_ge : (w_last * (1 - q (Fin.last r)) / 2) * H ≤
      (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), (ζ_ext (i.val + 1) - ζ_ext i.val) * h i -
      (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), (ζ_ext (i.val + 1) - ζ_ext i.val) * q i * h i := by
    have hrew : (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), (ζ_ext (i.val + 1) - ζ_ext i.val) * h i -
        (2 : ℝ)⁻¹ * ∑ i : Fin (r + 1), (ζ_ext (i.val + 1) - ζ_ext i.val) * q i * h i =
        ∑ i : Fin (r + 1), (2 : ℝ)⁻¹ * ((ζ_ext (i.val + 1) - ζ_ext i.val) * (1 - q i) * h i) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    have hterm_nonneg : ∀ i : Fin (r + 1),
        0 ≤ (2 : ℝ)⁻¹ * ((ζ_ext (i.val + 1) - ζ_ext i.val) * (1 - q i) * h i) := fun i => by
      have hw : 0 ≤ ζ_ext (i.val + 1) - ζ_ext i.val := sub_nonneg.2
        (hstep.strictMonoOn_weight.monotoneOn (Set.mem_Iic.2 i.isLt.le)
          (Set.mem_Iic.2 (Nat.succ_le_of_lt i.isLt)) i.val.le_succ)
      have h1q : 0 ≤ 1 - q i := sub_nonneg.2 (hq_le i)
      have hhi : 0 ≤ h i := h0.trans (hm (Fin.zero_le i))
      positivity
    have hsingle := Finset.single_le_sum (fun i _ => hterm_nonneg i) (Finset.mem_univ (Fin.last r))
    have hζ_last : ζ_ext (r + 1) = 1 := by simp [ζ_ext]
    simp only [Fin.val_last, hζ_last, hH] at hsingle
    linarith [hsingle]
  have hpen_nonneg : 0 ≤ ∑ j : Fin m, pen j * (v j - 3 / 2) ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hpen j) (sq_nonneg _)
  have ht_bound : -(α * |V_q + δ|) ≤ t * (V_q + δ) := by
    have h1 : |t * (V_q + δ)| ≤ α * |V_q + δ| := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_right htα (abs_nonneg _)
    linarith [(abs_le.1 h1).1]
  have hCt : (C : ℝ) * t ≤ (C : ℝ) * α := mul_le_mul_of_nonneg_left htα C.coe_nonneg
  have hsqrt_mul : √(h 0) * (∫ y, |y| ∂gaussianReal 0 1) ≤ √H * (∫ y, |y| ∂gaussianReal 0 1) :=
    mul_le_mul_of_nonneg_right hsq_le hmG
  have hsum_eq : ∑ i : Fin (r + 1), (ζ_ext (i.val + 1) - ζ_ext i.val) * q i * h i =
      ∑ i : Fin (r + 1), ((if i.val + 1 ≤ r then ζ i.val else 1) -
        (if i.val = 0 then 0 else if i.val ≤ r then ζ (i.val - 1) else 1)) * q i * h i :=
    Finset.sum_congr rfl fun i _ => by simp [ζ_ext]
  rw [hsum_eq] at hsum_ge
  unfold cascadeComparisonFunctional
  dsimp only
  rw [hh1, hint_eq] at hgrow
  linarith [hL_le, hgrow, hsum_ge, hpen_nonneg, ht_bound, hCt, hsqrt_mul, hSq0]

end ComparisonFunctional

end SpinGlasses
