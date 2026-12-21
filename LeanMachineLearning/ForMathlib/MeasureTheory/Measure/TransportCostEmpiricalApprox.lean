/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpiricalLLN
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostMomentCompact
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmbedding
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostEmpirical
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.TransportCostQuadratic
import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice

/-!
# Deterministic empirical approximations in the quadratic transport cost

A probability measure on `ℝ` is the `Δ`-limit of empirical measures of deterministic tuples, where
`Δ` is the quadratic transport cost `transportCost (fun z => edist z.1 z.2 ^ 2)`:

* `tendsto_lintegral_transportCost_edist_sq_empiricalMeasure_Icc`: for `μ` carried by `[0, 1]`,
  the expected cost between `μ` and the empirical measure of an i.i.d. sample tends to `0`;
* `exists_empirical_approx_Icc`: for `μ` carried by `[0, 1]`, tuples in `[0, 1]` whose empirical
  measures converge to `μ` and whose means converge to the mean of `μ`;
* `exists_empirical_approx_Ici_of_moment`: for `ν` carried by `[0, ∞)` with a finite second moment,
  nonnegative tuples whose empirical measures converge to `ν` (truncation and a diagonal argument).

Talagrand's Propositions 7.6.2 and 7.6.5 (*Mean Field Models for Spin Glasses*, Vol. I) use these
to define the operators `A` and `B` as `Δ`-limits.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses*, Vol. I, 2011], Section 7.6.
-/

@[expose] public section

open TauCeti.Probability

open TauCeti

open Finset MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal

namespace MeasureTheory

/-- **Empirical law of large numbers on `[0, 1]` inside `ℝ`:** for any probability measure `μ`
on `ℝ` supported on `Icc 0 1`, `∫⁻ x, Δ(empiricalFiniteMeasure x, μ) ∂μ^(n+1) → 0` as `n → ∞`,
uniformly in `μ`. -/
theorem tendsto_lintegral_transportCost_edist_sq_empiricalMeasure_Icc (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (hμ : μ (Icc (0 : ℝ) 1) = 1) :
    Tendsto (fun n : ℕ => ∫⁻ x : Fin (n + 1) → ℝ,
      transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (empiricalFiniteMeasure x) μ
        ∂(Measure.pi fun _ : Fin (n + 1) => μ)) atTop (𝓝 0) := by
  set K : Set ℝ := Icc (0 : ℝ) 1
  have hK : IsClosed K := isClosed_Icc
  have : Nonempty K := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_Icc
  have he : MeasurableEmbedding ((↑) : K → ℝ) := MeasurableEmbedding.subtypeVal hK.measurableSet
  have hae : ∀ᵐ x ∂μ, x ∈ K := ae_iff.2 ((prob_compl_eq_zero_iff hK.measurableSet).2 hμ)
  -- the law `μK` on the compact subtype `K`, and its powers
  let μK : Measure K := μ.comap ((↑) : K → ℝ)
  have hμK : μK.map ((↑) : K → ℝ) = μ := by
    rw [he.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hae]
  have : IsProbabilityMeasure μK := ⟨by
    rw [← Set.preimage_univ (f := ((↑) : K → ℝ)), ← he.map_apply, hμK, measure_univ]⟩
  have hpi : ∀ n : ℕ, (Measure.pi fun _ : Fin (n + 1) => μK).map (fun x i => (x i : ℝ)) =
      Measure.pi fun _ : Fin (n + 1) => μ := fun n => by
    rw [Measure.pi_map_pi fun _ => he.measurable.aemeasurable]
    exact congrArg Measure.pi (funext fun _ => hμK)
  have hemb : ∀ n : ℕ, MeasurableEmbedding fun (x : Fin (n + 1) → K) i => (x i : ℝ) := fun n =>
    (IsClosedEmbedding.piMap fun _ => hK.isClosedEmbedding_subtypeVal).measurableEmbedding
  have hΔ : ∀ (n : ℕ) (x : Fin (n + 1) → K), transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      (empiricalFiniteMeasure fun i => (x i : ℝ)) μ =
        transportCost (fun z : K × K => edist z.1 z.2 ^ 2)
            (empiricalFiniteMeasure x) μK := fun n x => by
    have h := transportCost_map_embedding (c := fun z : K × K => edist z.1 z.2 ^ 2)
      (cB := fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) he (fun _ _ => rfl)
      (empiricalFiniteMeasure x) μK
    rwa [hμK, map_coe_empiricalFiniteMeasure x he.measurable] at h
  have hD : ∀ x y : K, edist x y ≤ 1 := fun x y => by
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using abs_sub_le_of_le_of_le x.property.1 x.property.2 y.property.1 y.property.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iSup_lintegral_transportCost_edist_sq_empiricalMeasure (Y := K)
      isCompact_univ.totallyBounded (D := 1) hD ENNReal.one_ne_top) (fun _ => zero_le) fun n => ?_
  rw [← hpi n, (hemb n).lintegral_map]
  simp_rw [hΔ]
  exact le_iSup₂ (f := fun (ρ : Measure K) (_ : IsProbabilityMeasure ρ) =>
    ∫⁻ x : Fin (n + 1) → K, transportCost (fun z : K × K => edist z.1 z.2 ^ 2)
      (empiricalFiniteMeasure x) ρ ∂(Measure.pi fun _ : Fin (n + 1) => ρ)) μK inferInstance

/-- A function exceeds its mean by at most `δ > 0` at some point that satisfies a given almost sure
property. The function need not be measurable. -/
private lemma exists_le_lintegral_add {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {p : X → Prop} (hp : ∀ᵐ x ∂P, p x) (f : X → ℝ≥0∞) {δ : ℝ≥0∞}
    (hδ : δ ≠ 0) : ∃ x, p x ∧ f x ≤ ∫⁻ y, f y ∂P + δ := by
  by_contra! hall
  have hge : ∫⁻ y, f y ∂P + δ ≤ ∫⁻ y, f y ∂P := by
    calc ∫⁻ y, f y ∂P + δ = ∫⁻ _, (∫⁻ y, f y ∂P + δ) ∂P := by simp
      _ ≤ ∫⁻ y, f y ∂P := lintegral_mono_ae (hp.mono fun x hx => (hall x hx).le)
  obtain ⟨x, hx⟩ := hp.exists
  refine (ENNReal.lt_add_right (fun htop => ?_) hδ).not_ge hge
  exact absurd (hall x hx) (by simp [htop])

/-- **Deterministic empirical approximation on `[0, 1]`.** For any probability measure `μ` on
`[0, 1]`, there exists a sequence of deterministic tuples
`u n : Fin (n + 1) → [0, 1]` such that `Δ(empiricalFiniteMeasure (u n), μ) → 0` and
`(n + 1)⁻¹ ∑ i, u n i → ∫ x, x ∂μ`. -/
theorem exists_empirical_approx_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ (Icc (0 : ℝ) 1) = 1) :
    ∃ (u : ∀ n : ℕ, Fin (n + 1) → ℝ),
      (∀ n i, u n i ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (fun n => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (empiricalFiniteMeasure (u n)) μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), u n i)
        atTop (𝓝 (∫ x, x ∂μ)) := by
  have hae : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1 :=
    ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 hμ)
  have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  choose u hu_box hu_le using fun n : ℕ => exists_le_lintegral_add
    (P := Measure.pi fun _ : Fin (n + 1) => μ) (p := fun x => ∀ i, x i ∈ Icc (0 : ℝ) 1)
    (ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin (n + 1) => μ)
      i).quasiMeasurePreserving.ae hae)
    (fun x => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (empiricalFiniteMeasure x) μ)
    (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top (n + 1)))
  have hΔ : Tendsto (fun n => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
      (empiricalFiniteMeasure (u n)) μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa using (tendsto_lintegral_transportCost_edist_sq_empiricalMeasure_Icc μ hμ).add hinv)
      (fun _ => zero_le) hu_le
  refine ⟨u, hu_box, hΔ, ?_⟩
  have hint : ∀ {ρ : Measure ℝ} [IsProbabilityMeasure ρ], (∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1) →
      Integrable (fun x : ℝ => x) ρ := fun h => Integrable.of_mem_Icc 0 1 aemeasurable_id h
  have hmean := tendsto_integral_of_tendsto_transportCost_edist_sq hΔ LipschitzWith.id
    (fun n => hint (ae_empiricalMeasure_mem measurableSet_Icc (hu_box n))) (hint hae)
  simpa only [integral_empiricalFiniteMeasure_of_measurableSingletonClass, Fintype.card_fin, id_eq,
      smul_eq_mul] using hmean

/-- Scaling by `b` multiplies the quadratic transport cost on `ℝ` by at most `b²`. -/
private lemma transportCost_edist_sq_map_mul_left_le {b : ℝ} (hb : 0 < b) (μ ν : Measure ℝ) :
    transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (μ.map (b * ·)) (ν.map (b * ·)) ≤
      ENNReal.ofReal (b ^ 2) * transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) μ ν := by
  refine (transportCost_map_le (f := fun x : ℝ => b * x) (g := fun x : ℝ => b * x)
    (c := fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (by fun_prop) (by fun_prop)
    (measurable_edist.pow_const 2) μ ν).trans (le_of_eq ?_)
  rw [← transportCost_const_mul (ENNReal.ofReal_pos.2 (sq_pos_of_pos hb)).ne'
    ENNReal.ofReal_ne_top]
  congr 1; funext ⟨x, y⟩
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_pos hb, ENNReal.ofReal_mul hb.le, mul_pow, ← ENNReal.ofReal_pow hb.le]

/-- **Deterministic empirical approximation on `[0, b]`.** For a probability measure `μ` carried by
`[0, b]` there are tuples `u n : Fin (n + 1) → [0, b]` with
`Δ(empiricalFiniteMeasure (u n), μ) → 0`. -/
theorem exists_empirical_approx_Icc_of_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {b : ℝ}
    (hb : 0 < b) (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) b) :
    ∃ u : ∀ n : ℕ, Fin (n + 1) → ℝ, (∀ n i, u n i ∈ Icc (0 : ℝ) b) ∧
      Tendsto (fun n => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (empiricalFiniteMeasure (u n)) μ) atTop (𝓝 0) := by
  have hm : Measurable fun x : ℝ => b⁻¹ * x := by fun_prop
  have : IsProbabilityMeasure (μ.map (b⁻¹ * ·)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  obtain ⟨u, hu, hΔ, -⟩ := exists_empirical_approx_Icc (μ := μ.map (b⁻¹ * ·)) (by
    rw [Measure.map_apply hm measurableSet_Icc, ← measure_univ (μ := μ)]
    refine measure_congr (hμ.mono fun x hx => iff_of_true ?_ trivial)
    exact ⟨mul_nonneg (inv_nonneg.2 hb.le) hx.1, (inv_mul_le_one₀ hb).2 hx.2⟩)
  refine ⟨fun n i => b * u n i, fun n i => ⟨mul_nonneg hb.le (hu n i).1,
    mul_le_of_le_one_right hb.le (hu n i).2⟩, ?_⟩
  have hμ' : (μ.map (b⁻¹ * ·)).map (b * ·) = μ := by
    rw [Measure.map_map (by fun_prop) hm]
    simp [Function.comp_def, mul_inv_cancel_left₀ hb.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [-empiricalFiniteMeasure_toMeasure] using
          ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (b ^ 2)) hΔ
          (Or.inr ENNReal.ofReal_ne_top)) (fun _ => zero_le) fun n => ?_
  have h := transportCost_edist_sq_map_mul_left_le hb (empiricalFiniteMeasure (u n))
    (μ.map (b⁻¹ * ·))
  rwa [hμ', map_coe_empiricalFiniteMeasure (u n) (by fun_prop)] at h

/-- The truncation error `∫ |x - min x n|² dν` of a measure on `[0, ∞)` with a finite second moment
tends to `0`. -/
private lemma tendsto_lintegral_edist_min_sq {ν : Measure ℝ} (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (hν_mom : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ x, edist x (min x ((n + 1 : ℕ) : ℝ)) ^ 2 ∂ν) atTop (𝓝 0) := by
  rw [← lintegral_zero (μ := ν)]
  refine tendsto_lintegral_of_dominated_convergence (fun x => ‖x‖ₑ ^ (2 : ℝ))
    (fun n => (measurable_edist.comp (measurable_id.prodMk
      (measurable_id.min measurable_const))).pow_const 2)
    (fun n => hν.mono fun x hx => ?_) hν_mom (ae_of_all _ fun x => ?_)
  · have h : |x - min x ((n + 1 : ℕ) : ℝ)| ≤ |x| := by
      rw [abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.2 (min_le_left _ _))]
      exact sub_le_self _ (le_min hx (Nat.cast_nonneg _))
    change edist x (min x ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ ‖x‖ₑ ^ (2 : ℝ)
    rw [ENNReal.rpow_two, edist_dist, Real.dist_eq, ← ofReal_norm, Real.norm_eq_abs]
    gcongr
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    have hxle : x ≤ ((n + 1 : ℕ) : ℝ) := (Nat.le_ceil x).trans (Nat.cast_le.2 (by omega))
    rw [min_eq_left hxle, edist_self, zero_pow two_ne_zero]

/-- **Diagonal choice.** If for every `ε > 0` and all large `n` some `x` with property `p n` has
`f n x ≤ ε`, and each `p n` is satisfiable, then there are `x n` with `p n (x n)` and
`f n (x n) → 0`. -/
private lemma exists_forall_and_tendsto_zero {X : ℕ → Type*} {p : ∀ n, X n → Prop}
    {f : ∀ n, X n → ℝ≥0∞} (hp : ∀ n, ∃ x, p n x)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∃ x, p n x ∧ f n x ≤ ε) :
    ∃ x : ∀ n, X n, (∀ n, p n (x n)) ∧ Tendsto (fun n => f n (x n)) atTop (𝓝 0) := by
  have (n : ℕ) : Nonempty {x // p n x} := nonempty_subtype.2 (hp n)
  obtain ⟨x, hx⟩ := exists_forall_eventually_atTop (A := fun n => {x // p n x})
    (P := fun k n x => f n x ≤ (k : ℝ≥0∞)⁻¹) fun K => by
      filter_upwards [h (K : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top K))] with n hn
      obtain ⟨x, hpx, hx⟩ := hn
      exact ⟨⟨x, hpx⟩, fun k hk => hx.trans (ENNReal.inv_le_inv.2 (mod_cast hk.le))⟩
  refine ⟨fun n => x n, fun n => (x n).property, ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  exact (hx k).mono fun n hn => hn.trans hk.le

/-- **Empirical approximation for a probability measure `ν` on `[0, ∞)` with finite 2nd moment.**
Using truncation at level `b`, dominated convergence, the empirical LLN on `[0, b]`, and a diagonal
sequence, there exists a sequence of deterministic tuples `w n : Fin (n + 1) → [0, ∞)` with
`Δ(empiricalFiniteMeasure (w n), ν) → 0`. -/
theorem exists_empirical_approx_Ici_of_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_supp : ν (Ici (0 : ℝ)) = 1) (hν_mom : ∫⁻ x, ‖x‖ₑ ^ (2 : ℝ) ∂ν ≠ ⊤) :
    ∃ (w : ∀ n : ℕ, Fin (n + 1) → ℝ),
      (∀ n i, 0 ≤ w n i) ∧
      Tendsto (fun n => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (empiricalFiniteMeasure (w n)) ν) atTop (𝓝 0) := by
  have hae : ∀ᵐ x ∂ν, 0 ≤ x :=
    ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Ici).2 hν_supp)
  refine exists_forall_and_tendsto_zero (p := fun n (w : Fin (n + 1) → ℝ) => ∀ i, 0 ≤ w i)
    (f := fun n w => transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2)
        (empiricalFiniteMeasure w) ν)
    (fun n => ⟨fun _ => 0, fun _ => le_rfl⟩) fun ε hε => ?_
  have hδ : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by simp)
  -- truncate at a level `b` for which the error is at most `ε / 4`
  obtain ⟨n₀, hn₀⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 (tendsto_lintegral_edist_min_sq hae hν_mom)) _ hδ).exists
  set b : ℝ := ((n₀ + 1 : ℕ) : ℝ)
  have hb : 0 < b := Nat.cast_pos.2 (Nat.succ_pos n₀)
  have hm : Measurable fun x : ℝ => min x b := measurable_id.min measurable_const
  have htrunc : transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (ν.map fun x => min x b) ν ≤
      ε / 4 := by
    rw [transportCost_edist_sq_comm]
    exact (transportCost_le_lintegral_of_hasLaw_of_hasLaw (P := ν) (X := id) (Y := (min · b))
      ⟨measurable_id.aemeasurable, Measure.map_id⟩ ⟨hm.aemeasurable, rfl⟩
      (measurable_edist.pow_const 2)).trans hn₀
  -- approximate the truncated measure on `[0, b]`
  have : IsProbabilityMeasure (ν.map fun x => min x b) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  obtain ⟨u, hu, hΔ⟩ := exists_empirical_approx_Icc_of_pos (μ := ν.map fun x => min x b) hb
    ((ae_map_iff hm.aemeasurable measurableSet_Icc).2
      (hae.mono fun x hx => ⟨le_min hx hb.le, min_le_right _ _⟩))
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hΔ) _ hδ] with n hn
  refine ⟨u n, fun i => (hu n i).1, ?_⟩
  calc transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (empiricalFiniteMeasure (u n)) ν
      ≤ 2 * (transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (empiricalFiniteMeasure (u n))
          (ν.map fun x => min x b) +
        transportCost (fun z : ℝ × ℝ => edist z.1 z.2 ^ 2) (ν.map fun x => min x b) ν) :=
        transportCost_edist_sq_le_two_mul_add _ _ _
    _ ≤ 2 * (ε / 4 + ε / 4) := by gcongr
    _ = 4 * (ε / 4) := by ring
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end MeasureTheory
