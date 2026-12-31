/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.SampleMeanL1
import LeanMachineLearning.SpinGlasses.RandomFieldIsing.GuerraInterpolation
import LeanMachineLearning.SpinGlasses.RandomFieldIsing.ReplicaSymmetric
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
public import LeanMachineLearning.SpinGlasses.RandomFieldIsing.SelfAveraging
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogCoshShift

/-!
# The replica-symmetric formula is exact for the free entropy

Krzakala--Zdeborová, Section 2.3. For i.i.d. fields `hᵢ ∼ μ` with a finite first moment and
`β ≥ 0`,

`N⁻¹ 𝔼 log Z_N → sup_m (-β m² / 2 + 𝔼 log (2 cosh (β (h + m))))`  (`SpinGlasses.tendsto_…`),

which is the replica-symmetric free entropy `sup_m Φ_RS (m)` of Section 2.2.3.

* The lower bound holds for every `N` and every `m` and is Guerra's interpolation
  (`SpinGlasses.inv_mul_sum_log_two_mul_cosh_sub_le_inv_mul_log_rfimPartition`).
* The upper bound covers `[-1, 1]` by finitely many `δ`-balls
  (`SpinGlasses.log_rfimPartition_le`) and uses the `L¹` law of large numbers for the finitely
  many sample means `N⁻¹ ∑ᵢ log 2 cosh (β (hᵢ + m_j))`
  (`ProbabilityTheory.tendsto_integral_abs_inv_mul_sum_sub`).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace SpinGlasses

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {β : ℝ}

/-- The free entropy `log Z_N` of the random field Ising model is integrable for fields with a
finite first moment. -/
theorem integrable_log_rfimPartition (hμ : Integrable id μ) (N : ℕ) :
    Integrable (fun h : Fin N → ℝ => Real.log (rfimPartition β h))
      (Measure.pi fun _ : Fin N => μ) := by
  have hB : Integrable (fun h : Fin N → ℝ => |β| * N / 2 + |β| * ∑ i, |h i|)
      (Measure.pi fun _ : Fin N => μ) :=
    (integrable_const _).add
      ((integrable_sum_comp_eval fun _ => hμ.abs).const_mul _)
  exact integrable_log_sum_exp_of_abs_le (E := fun (h : Fin N → ℝ) (σ : Fin N → ℤˣ) =>
    β / (2 * N) * (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((σ i : ℤ) : ℝ) * h i)
    (fun σ => (by fun_prop : Continuous fun h : Fin N → ℝ => β / (2 * N) *
      (∑ i, ((σ i : ℤ) : ℝ)) ^ 2 + ∑ i, β * ((σ i : ℤ) : ℝ) * h i).aemeasurable) hB
    (Eventually.of_forall fun h σ => abs_rfim_exponent_le β σ h)

/-- The replica-symmetric potential `Φ_RS (m) = -β m² / 2 + 𝔼 log (2 cosh (β (h + m)))` is bounded
above by `log 2 + β 𝔼 |h| + β / 2`. -/
theorem bddAbove_range_rfim_rs_potential (hμ : Integrable id μ) (hβ : 0 ≤ β) :
    BddAbove (Set.range fun m : ℝ =>
      -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ) := by
  refine ⟨Real.log 2 + β * ∫ h, |h| ∂μ + β / 2, ?_⟩
  rintro _ ⟨m, rfl⟩
  have h1 := integral_log_two_mul_cosh_add_le (g := fun h : ℝ => β * h) (hμ.const_mul β) (β * m)
  simp only [← mul_add, abs_mul, abs_of_nonneg hβ, integral_const_mul] at h1
  nlinarith [mul_nonneg hβ (sq_nonneg (|m| - 1)), sq_abs m]

/-- **Guerra's lower bound in expectation.** For `β ≥ 0`, every `N ≥ 1` and every `m`,
`-β m² / 2 + 𝔼 log (2 cosh (β (h + m))) ≤ N⁻¹ 𝔼 log Z_N`. -/
theorem le_inv_mul_integral_log_rfimPartition (hμ : Integrable id μ) (hβ : 0 ≤ β) {N : ℕ}
    (hN : N ≠ 0) (m : ℝ) :
    -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ ≤
      (N : ℝ)⁻¹ * ∫ h : Fin N → ℝ, Real.log (rfimPartition β h)
        ∂(Measure.pi fun _ : Fin N => μ) := by
  have hf := integrable_log_two_mul_cosh_mul_add hμ β m
  have : NeZero N := ⟨hN⟩
  have h1 := ProbabilityTheory.integral_inv_card_smul_sum_comp_eval (ι := Fin N) hf
  simp only [Fintype.card_fin, smul_eq_mul] at h1
  rw [← integral_const_mul]
  have hlhs : Integrable (fun h : Fin N → ℝ => (N : ℝ)⁻¹ * ∑ i, Real.log (2 * Real.cosh
      (β * (h i + m)))) (Measure.pi fun _ : Fin N => μ) :=
    (integrable_sum_comp_eval fun _ => hf).const_mul _
  calc -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ
      = ∫ h : Fin N → ℝ, ((N : ℝ)⁻¹ * ∑ i, Real.log (2 * Real.cosh (β * (h i + m))) -
          β * m ^ 2 / 2) ∂(Measure.pi fun _ : Fin N => μ) := by
        rw [integral_sub hlhs (integrable_const _), h1, integral_const]
        simp only [probReal_univ, one_smul]
        ring
    _ ≤ _ := integral_mono (hlhs.sub (integrable_const _))
        ((integrable_log_rfimPartition hμ N).const_mul _) fun h =>
        inv_mul_sum_log_two_mul_cosh_sub_le_inv_mul_log_rfimPartition hβ hN

/-- **The finite-cover upper bound for a fixed field.** If `m j` is a finite `δ`-net of `[-1, 1]`
and `N⁻¹ ∑ᵢ log (2 cosh (β (hᵢ + m j))) - β (m j)² / 2 ≤ S` for every `j`, then
`N⁻¹ log Z_N ≤ β δ² / 2 + N⁻¹ log |ι| + S`. -/
theorem inv_mul_log_rfimPartition_le {ι : Type*} [Fintype ι] (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    {h : Fin N → ℝ} (m : ι → ℝ) {δ S : ℝ} (hδ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∃ j, |s - m j| ≤ δ)
    (hS : ∀ j, (N : ℝ)⁻¹ * ∑ i, Real.log (2 * Real.cosh (β * (h i + m j))) -
      β * m j ^ 2 / 2 ≤ S) :
    (N : ℝ)⁻¹ * Real.log (rfimPartition β h) ≤
      β * δ ^ 2 / 2 + (N : ℝ)⁻¹ * Real.log (Fintype.card ι) + S := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have : Nonempty ι := ⟨(hδ (-1) (by simp)).choose⟩
  set a : ι → ℝ := fun j => ∑ i, Real.log (2 * Real.cosh (β * (h i + m j))) -
    β * N * m j ^ 2 / 2 with ha
  have hmax : a.max ≤ N * S := by
    rw [← argmax_spec, ← inv_mul_le_iff₀ hN']
    refine le_of_eq_of_le ?_ (hS (argmax a))
    simp only [ha]
    field_simp
  have hlog := inv_mul_log_sum_exp_le one_pos a
  simp only [inv_one, one_mul] at hlog
  calc (N : ℝ)⁻¹ * Real.log (rfimPartition β h)
      ≤ (N : ℝ)⁻¹ * (β * N * δ ^ 2 / 2 + (Real.log (Fintype.card ι) + N * S)) := by
        gcongr
        exact (log_rfimPartition_le hβ hN m hδ).trans (by linarith)
    _ = _ := by
        field_simp
        ring

/-- The interval `[-1, 1]` has finite nets whose error `β δ² / 2` is as small as one wants. -/
theorem exists_finset_Icc_net_mul_sq_div_two_lt (β : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ (s : Finset ℝ) (δ : ℝ), (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∃ m : s, |x - m| ≤ δ) ∧
      β * δ ^ 2 / 2 < η := by
  have hlim : Tendsto (fun δ : ℝ => β * δ ^ 2 / 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun δ : ℝ => β * δ ^ 2 / 2).tendsto' 0 0 (by simp))
  obtain ⟨δ, hδη, hδ⟩ := ((hlim.eventually_lt_const hη).and self_mem_nhdsWithin).exists
  obtain ⟨t, -, ht, hcov⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).finite_cover_balls hδ
  refine ⟨ht.toFinset, δ, fun x hx => ?_, hδη⟩
  obtain ⟨m, hm, hxm⟩ := Set.mem_iUnion₂.1 (hcov hx)
  exact ⟨⟨m, ht.mem_toFinset.2 hm⟩, (Metric.mem_ball.1 hxm).le⟩

/-- **The upper bound in expectation, up to the fluctuations of finitely many sample means.**
Let `m j` be a finite `δ`-net of `[-1, 1]` on which `Φ_RS ≤ S`. Then
`N⁻¹ 𝔼 log Z_N ≤ β δ² / 2 + N⁻¹ log |ι| + S + ∑ⱼ 𝔼 |N⁻¹ ∑ᵢ fⱼ (hᵢ) - 𝔼 fⱼ|`, with
`fⱼ (h) = log (2 cosh (β (h + m j)))`; the last terms tend to `0` by the law of large numbers. -/
theorem inv_mul_integral_log_rfimPartition_le {ι : Type*} [Fintype ι]
    (hμ : Integrable id μ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (m : ι → ℝ) {δ S : ℝ}
    (hδ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∃ j, |s - m j| ≤ δ)
    (hS : ∀ j, -(β * m j ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m j))) ∂μ ≤ S) :
    (N : ℝ)⁻¹ * ∫ h : Fin N → ℝ, Real.log (rfimPartition β h) ∂(Measure.pi fun _ : Fin N => μ) ≤
      β * δ ^ 2 / 2 + (N : ℝ)⁻¹ * Real.log (Fintype.card ι) + S +
        ∑ j, ∫ h : Fin N → ℝ, |(N : ℝ)⁻¹ * ∑ i, Real.log (2 * Real.cosh (β * (h i + m j))) -
          ∫ x, Real.log (2 * Real.cosh (β * (x + m j))) ∂μ| ∂(Measure.pi fun _ : Fin N => μ) := by
  set P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N => μ with hP
  set T : ι → (Fin N → ℝ) → ℝ := fun j h => |(N : ℝ)⁻¹ * ∑ i, Real.log (2 * Real.cosh
    (β * (h i + m j))) - ∫ x, Real.log (2 * Real.cosh (β * (x + m j))) ∂μ| with hT
  have hTint : ∀ j, Integrable (T j) P := fun j =>
    (((integrable_sum_comp_eval fun _ =>
      integrable_log_two_mul_cosh_mul_add hμ β (m j)).const_mul _).sub (integrable_const _)).abs
  have hpt : ∀ h : Fin N → ℝ, (N : ℝ)⁻¹ * Real.log (rfimPartition β h) ≤
      β * δ ^ 2 / 2 + (N : ℝ)⁻¹ * Real.log (Fintype.card ι) + S + ∑ j, T j h := fun h => by
    rw [add_assoc _ S]
    refine inv_mul_log_rfimPartition_le hβ hN m hδ fun j => ?_
    have h1 : T j h ≤ ∑ k, T k h :=
      Finset.single_le_sum (f := fun k => T k h) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    linarith [hS j, (le_abs_self _).trans h1]
  rw [← integral_const_mul]
  calc ∫ h, (N : ℝ)⁻¹ * Real.log (rfimPartition β h) ∂P
      ≤ ∫ h, (β * δ ^ 2 / 2 + (N : ℝ)⁻¹ * Real.log (Fintype.card ι) + S + ∑ j, T j h) ∂P :=
        integral_mono ((integrable_log_rfimPartition hμ N).const_mul _)
          ((integrable_const _).add (integrable_finsetSum _ fun j _ => hTint j)) hpt
    _ = _ := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hTint j),
          integral_const, integral_finsetSum _ fun j _ => hTint j]
        simp only [P, probReal_univ, one_smul, hT]

/-- **The replica-symmetric formula is exact** (Krzakala--Zdeborová, Section 2.3). For i.i.d.
fields `hᵢ ∼ μ` with a finite first moment and `β ≥ 0`,
`N⁻¹ 𝔼 log Z_N → sup_m (-β m² / 2 + 𝔼 log (2 cosh (β (h + m))))`. -/
theorem tendsto_inv_mul_integral_log_rfimPartition (hμ : Integrable id μ) (hβ : 0 ≤ β) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ h : Fin N → ℝ, Real.log (rfimPartition β h)
        ∂(Measure.pi fun _ : Fin N => μ)) atTop
      (𝓝 (⨆ m : ℝ, -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ)) := by
  set Φ : ℝ → ℝ := fun m => -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂μ
    with hΦ
  have hbdd : BddAbove (Set.range Φ) := bddAbove_range_rfim_rs_potential hμ hβ
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup ha
    filter_upwards [eventually_ne_atTop 0] with N hN
    exact hm.trans_le (le_inv_mul_integral_log_rfimPartition hμ hβ hN m)
  · set S : ℝ := ⨆ m, Φ m with hS
    obtain ⟨s, δ, hδ, hδη⟩ := exists_finset_Icc_net_mul_sq_div_two_lt β (sub_pos.2 hb)
    set m : s → ℝ := fun j => (j : ℝ) with hm
    have hSj : ∀ j, -(β * m j ^ 2 / 2) +
        ∫ h, Real.log (2 * Real.cosh (β * (h + m j))) ∂μ ≤ S := fun j => le_ciSup hbdd (m j)
    have hlln : ∀ j, Tendsto (fun N : ℕ => ∫ h : Fin N → ℝ, |(N : ℝ)⁻¹ * ∑ i,
        Real.log (2 * Real.cosh (β * (h i + m j))) -
          ∫ x, Real.log (2 * Real.cosh (β * (x + m j))) ∂μ| ∂(Measure.pi fun _ : Fin N => μ))
        atTop (𝓝 0) := fun j =>
      ProbabilityTheory.tendsto_integral_abs_inv_mul_sum_sub
        (f := fun x => Real.log (2 * Real.cosh (β * (x + m j))))
        (integrable_log_two_mul_cosh_mul_add hμ β (m j))
    have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun N : ℕ => β * δ ^ 2 / 2 + (N : ℝ)⁻¹ * Real.log (Fintype.card s) +
        S + ∑ j, ∫ h : Fin N → ℝ, |(N : ℝ)⁻¹ * ∑ i,
          Real.log (2 * Real.cosh (β * (h i + m j))) -
            ∫ x, Real.log (2 * Real.cosh (β * (x + m j))) ∂μ| ∂(Measure.pi fun _ : Fin N => μ))
        atTop (𝓝 (β * δ ^ 2 / 2 + 0 * Real.log (Fintype.card s) + S + ∑ _j : s, (0 : ℝ))) :=
      (((tendsto_const_nhds.add (hinv.mul_const _)).add tendsto_const_nhds).add
        (tendsto_finsetSum _ fun j _ => hlln j))
    simp only [zero_mul, add_zero, Finset.sum_const_zero] at hlim
    have hlt : β * δ ^ 2 / 2 + S < b := by linarith
    filter_upwards [hlim.eventually (gt_mem_nhds hlt), eventually_gt_atTop 0] with N hN hN0
    exact (inv_mul_integral_log_rfimPartition_le hμ hβ hN0 m hδ hSj).trans_lt hN

/-- **The free entropy is the extremum of the replica action** (Krzakala--Zdeborová, Sections 2.2.3
and 2.3). For `β ≥ 0` and i.i.d. fields with a finite first moment, `N⁻¹ 𝔼 log Z_N` converges to
`Φ_RS (m*)`, the maximum of the replica-symmetric potential, and
`Φ_RS (m*) = sup_m inf_{m̂} G (m, m̂)` for the action `G` with effective field law `ν = μ ∘ (β ·)⁻¹`
(the infimum is taken in `EReal`); `m*` solves `m = 𝔼 tanh (β h + β m)`. -/
theorem exists_tendsto_inv_mul_integral_log_rfimPartition_eq_iSup_iInf (hμ : Integrable id μ)
    (hβ : 0 ≤ β) :
    ∃ m' : ℝ, m' = ∫ x, Real.tanh (x + β * m') ∂(μ.map (β * ·)) ∧
      Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ h : Fin N → ℝ, Real.log (rfimPartition β h)
          ∂(Measure.pi fun _ : Fin N => μ)) atTop
        (𝓝 (-(β * m' ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m'))) ∂μ)) ∧
      ⨆ m : ℝ, ⨅ y : ℝ, ((β * m ^ 2 / 2 - y * m +
        ∫ x, Real.log (2 * Real.cosh (x + y)) ∂(μ.map (β * ·)) : ℝ) : EReal) =
        ((-(β * m' ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + m'))) ∂μ : ℝ) : EReal) := by
  have hν := integrable_id_map_mul hμ β
  obtain ⟨m', hm', hfix⟩ := exists_isMaxOn_rfim_rs_potential_and_eq_integral_tanh hν hβ
  have hsup := iSup_iInf_rfim_action_eq_of_eq_integral_tanh hν hm' hfix
  simp only [integral_log_two_mul_cosh_map_mul] at hsup hm'
  refine ⟨m', hfix, ?_, hsup⟩
  have := tendsto_inv_mul_integral_log_rfimPartition hμ hβ
  convert this using 2
  exact le_antisymm (le_ciSup (bddAbove_range_rfim_rs_potential hμ hβ) m')
    (ciSup_le fun m => hm' (Set.mem_univ m))

/-- **The replica-symmetric formula in an external field** (Krzakala--Zdeborová, Exercise 2.2 (4)
and (5)). Adding a term `B ∑ᵢ σᵢ` to the Hamiltonian replaces the fields `hᵢ` by `hᵢ + B`, so
`N⁻¹ 𝔼 log Z_N (β, h + B) → sup_m (-β m² / 2 + 𝔼 log (2 cosh (β (h + B + m))))`: the upper bound
of item (4) and the converse bound of item (5) at once. -/
theorem tendsto_inv_mul_integral_log_rfimPartition_add (hμ : Integrable id μ) (hβ : 0 ≤ β)
    (B : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ h : Fin N → ℝ, Real.log (rfimPartition β fun i => h i + B)
        ∂(Measure.pi fun _ : Fin N => μ)) atTop
      (𝓝 (⨆ m : ℝ, -(β * m ^ 2 / 2) +
        ∫ h, Real.log (2 * Real.cosh (β * (h + B + m))) ∂μ)) := by
  have hadd : Measurable fun x : ℝ => x + B := measurable_id.add_const B
  have hμ' : Integrable id (μ.map fun x => x + B) :=
    (integrable_map_measure aestronglyMeasurable_id hadd.aemeasurable).2
      (hμ.add (integrable_const B))
  have hlim := tendsto_inv_mul_integral_log_rfimPartition hμ' hβ
  have hsup : (⨆ m : ℝ, -(β * m ^ 2 / 2) +
      ∫ h, Real.log (2 * Real.cosh (β * (h + m))) ∂(μ.map fun x => x + B)) =
      ⨆ m : ℝ, -(β * m ^ 2 / 2) + ∫ h, Real.log (2 * Real.cosh (β * (h + B + m))) ∂μ := by
    refine iSup_congr fun m => ?_
    rw [integral_map hadd.aemeasurable (integrable_log_two_mul_cosh_mul_add hμ' β m).1]
  rw [hsup] at hlim
  refine hlim.congr fun N => ?_
  have hpi : (Measure.pi fun _ : Fin N => μ).map (fun h i => h i + B) =
      Measure.pi fun _ : Fin N => μ.map fun x => x + B :=
    Measure.pi_map_pi (f := fun _ x => x + B) fun _ => hadd.aemeasurable
  have hm : Measurable fun (h : Fin N → ℝ) (i : Fin N) => h i + B :=
    measurable_pi_iff.2 fun i => hadd.comp (measurable_pi_apply i)
  have hmeas : AEStronglyMeasurable (fun h : Fin N → ℝ => Real.log (rfimPartition β h))
      ((Measure.pi fun _ : Fin N => μ).map fun h i => h i + B) := by
    rw [hpi]; exact (integrable_log_rfimPartition hμ' N).1
  rw [← hpi, integral_map hm.aemeasurable hmeas]

end SpinGlasses
