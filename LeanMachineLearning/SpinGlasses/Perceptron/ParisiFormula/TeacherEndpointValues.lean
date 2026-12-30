/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIntegrableFormula
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.BinaryEntropyTanh
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FixedOverlapWeights
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherOverlapLimit
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherOverlapSlice
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFieldUpperBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinLowerBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherUpperBound
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The variational value near the overlaps `1` and `-1`

The variational value `teacherParisiValue ν f α s` is defined for overlaps `s ∈ (-1, 1)` with the
teacher. The configurations `± τ` have the overlaps `± 1`, and their value is
`α 𝔼 f θ z (± z) - log 2`. This file proves that the variational value converges to this number as
`s → ± 1`, if `f θ z` is continuous at `± z` for almost all `(θ, z)`. So the variational value
extends to a continuous function on `[-1, 1]`.

The lower bound is the mean energy of a configuration. The upper bound is the annealed bound
`α 𝔼 log 𝔼_y exp f + H(s) - log 2`, where `H(s)` is the entropy of the configurations with the
overlap `s`, which tends to `0`.

## Main results

* `SpinGlasses.teacherParisiValue_const`: for a constant activation `c` the value is
  `α c + H(s) - log 2`, where `H(s) = binEntropy ((1 + s) / 2)`.
* `SpinGlasses.teacherParisiValue_le_annealed`: the annealed upper bound.
* `SpinGlasses.IsTeacherActivation.tendsto_teacherParisiValue_of_sq_eq_one`: the limit of the
  variational value at the overlaps `1` and `-1`.

## References

* No source is known for these statements.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix NNReal Finset

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
  {f : Θ → ℝ → ℝ → ℝ} {C : ℝ≥0} {α s t : ℝ}

/-- The activation function `f` at the overlap `s` with the teacher. The type is the pair `(θ, z)`
of the type of the pattern and the field of the teacher. -/
local notation "atOverlap[" f ", " s "]" => fun (θ : Θ × ℝ) (y : ℝ) =>
  f (Prod.fst θ) (Prod.snd θ) (s * Prod.snd θ + √(1 - s ^ 2) * y)

/-! ### The entropy -/

/-- **The number of configurations with an overlap in an interval.** For `s ∈ (-1, 1)` and `N ≥ 1`
the number of configurations with a magnetization per spin in `[s, s + δ]` is at most
`exp (N (binEntropy ((1 + s) / 2) + |artanh s| δ))`. -/
theorem card_overlapSlice_one_le_exp {N : ℕ} (hN : N ≠ 0) (hs : s ∈ Ioo (-1) 1) (δ : ℝ) :
    (Fintype.card overlapSlice[N, (1 : Fin N → ℤˣ), s, s + δ] : ℝ) ≤
      Real.exp (N * (Real.binEntropy ((1 + s) / 2) + |Real.artanh s| * δ)) := by
  have hN0 : (0 : ℝ) < N := by positivity
  -- the dual form of the entropy
  set y := Real.artanh s with hy
  have hH : Real.binEntropy ((1 + s) / 2) = -y * s + Real.log (2 * Real.cosh (-y)) :=
    Real.binEntropy_eq_mul_add_log_two_mul_cosh (by
      rw [hy, Real.tanh_neg, neg_neg, Real.tanh_artanh hs])
  have hterm (σ : overlapSlice[N, (1 : Fin N → ℤˣ), s, s + δ]) :
      1 ≤ Real.exp (N * (-y * s + |y| * δ)) * Real.exp (∑ i, ((σ.val i : ℤ) : ℝ) * y) := by
    have h1 := σ.property
    have h2 : ∑ i, ((σ.val i : ℤ) : ℝ) = N * overlap[N, (1 : Fin N → ℤˣ), σ.val] := by
      simp [dotProduct, hN]
    have h3 : |y * (overlap[N, (1 : Fin N → ℤˣ), σ.val] - s)| ≤ |y| * δ := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h1.1)]
      exact mul_le_mul_of_nonneg_left (by linarith [h1.2]) (abs_nonneg y)
    rw [← Real.exp_add, ← Finset.sum_mul, h2]
    refine Real.one_le_exp ?_
    linarith [mul_nonneg hN0.le (neg_le_iff_add_nonneg.1 (abs_le.1 h3).1)]
  calc (Fintype.card overlapSlice[N, (1 : Fin N → ℤˣ), s, s + δ] : ℝ)
      = ∑ _σ : overlapSlice[N, (1 : Fin N → ℤˣ), s, s + δ], (1 : ℝ) := by simp
    _ ≤ ∑ σ : overlapSlice[N, (1 : Fin N → ℤˣ), s, s + δ],
        Real.exp (N * (-y * s + |y| * δ)) * Real.exp (∑ i, ((σ.val i : ℤ) : ℝ) * y) :=
      Finset.sum_le_sum fun σ _ => hterm σ
    _ ≤ Real.exp (N * (-y * s + |y| * δ)) *
        ∑ σ : Fin N → ℤˣ, Real.exp (∑ i, ((σ i : ℤ) : ℝ) * y) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact (Finset.sum_map Finset.univ (.subtype _)
        fun σ : Fin N → ℤˣ => Real.exp (∑ i, ((σ i : ℤ) : ℝ) * y)).symm.trans_le
          (Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le)
    _ = Real.exp (N * (Real.binEntropy ((1 + s) / 2) + |y| * δ)) := by
      have h : 0 < 2 * Real.cosh y := by positivity
      rw [Real.sum_exp_sum_units_mul_eq_prod, hH, Fin.prod_const]
      nth_rw 1 [← Real.exp_log h]
      rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.cosh_neg]
      ring_nf

/-- **The entropy of the configurations with an overlap near `s`.** The number of configurations
whose magnetization per spin is in `[s, s + 2 / N]` grows at the rate `binEntropy ((1 + s) / 2)`,
for `s ∈ (-1, 1)`. -/
theorem tendsto_inv_mul_log_card_overlapSlice_one (hs : s ∈ Ioo (-1) 1) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      Real.log (Fintype.card overlapSlice[N, (1 : Fin N → ℤˣ), s, s + 2 / N])) atTop
        (𝓝 (Real.binEntropy ((1 + s) / 2))) := by
  have hd : Tendsto (fun N : ℕ => 2 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 2
  choose! σ hσ using fun (N : ℕ) (hN : N ≠ 0) =>
    exists_overlap_mem_Icc hN (1 : Fin N → ℤˣ) (Ioo_subset_Icc_self hs)
  have hlim : Tendsto (fun N => overlap[N, (1 : Fin N → ℤˣ), σ N]) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hd.const_add s) ((eventually_ne_atTop 0).mono fun N hN => (hσ N hN).1)
        ((eventually_ne_atTop 0).mono fun N hN => (hσ N hN).2)
  have hup : Tendsto (fun N : ℕ => Real.binEntropy ((1 + s) / 2) + |Real.artanh s| * (2 / (N : ℝ)))
      atTop (𝓝 (Real.binEntropy ((1 + s) / 2))) := by
    simpa using (hd.const_mul |Real.artanh s|).const_add (Real.binEntropy ((1 + s) / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_inv_mul_log_card_filter_overlap_one hlim (.of_forall fun N => ⟨σ N, rfl⟩)) hup ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with N hN
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2
      ⟨σ N, by simp⟩)) (Nat.cast_le.2 ?_)) (by positivity)
    rw [Fintype.card_subtype]
    exact Finset.card_le_card fun σ' h => Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2 ▸ hσ N hN⟩
  · filter_upwards [eventually_ne_atTop 0] with N hN
    have : Nonempty overlapSlice[N, (1 : Fin N → ℤˣ), s, s + 2 / N] := ⟨⟨σ N, hσ N hN⟩⟩
    rw [inv_mul_le_iff₀ (by positivity), Real.log_le_iff_le_exp (by positivity)]
    exact card_overlapSlice_one_le_exp hN hs _

/-- **The variational value of a constant activation** `c` at the overlap `s ∈ (-1, 1)` is
`α c + H(s) - log 2`, where `H(s) = binEntropy ((1 + s) / 2)` is the entropy of the configurations
with the overlap `s`. -/
theorem teacherParisiValue_const (hα : 0 < α) (c : ℝ) (hs : s ∈ Ioo (-1) 1) :
    teacherParisiValue ν (fun _ _ _ => c) α s =
      α * c + Real.binEntropy ((1 + s) / 2) - Real.log 2 := by
  have hM := (tendsto_nat_floor_mul_div_atTop hα.le).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := tendsto_integral_log_sum_exp_overlap_mem_Icc (ν := ν) (f := fun _ _ _ => c)
    (C := ‖c‖₊) measurable_const (fun _ _ _ => le_rfl) hα hM hs (a := fun _ => s)
      (b := fun N => s + 2 / N) tendsto_const_nhds
      (by simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).const_add s)
      (.of_forall fun _ => le_rfl) (.of_forall fun _ => le_rfl) fun _ => 1
  refine eq_sub_of_add_eq' (tendsto_nhds_unique h (((hM.mul_const c).add
    (tendsto_inv_mul_log_card_overlapSlice_one hs)).congr' ?_))
  filter_upwards [eventually_ne_atTop 0] with N hN
  have : Nonempty overlapSlice[N, (1 : Fin N → ℤˣ), s, s + 2 / N] :=
    (exists_overlap_mem_Icc hN 1 (Ioo_subset_Icc_self hs)).elim fun σ hσ => ⟨⟨σ, hσ⟩⟩
  simp only [comp_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    integral_const, probReal_univ, one_smul]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

/-! ### The annealed bound -/

/-- **The annealed bound of the variational value.** Let `f` satisfy the integrability conditions at
the overlap `s ∈ (-1, 1)`. Then the variational value is at most `α 𝔼 log 𝔼_y exp f + H(s) - log 2`,
where `H(s) = binEntropy ((1 + s) / 2)`. -/
theorem teacherParisiValue_le_annealed
    (hf : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[f, s]) (hα : 0 < α)
    (hs : s ∈ Ioo (-1) 1) :
    teacherParisiValue ν f α s ≤
      α * ∫ θ, Real.log (∫ y, Real.exp (atOverlap[f, s] θ y) ∂gaussianReal 0 1)
        ∂ν.prod (gaussianReal 0 1) + Real.binEntropy ((1 + s) / 2) - Real.log 2 := by
  have hs2 : s ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs)
  have h0 : IsIntegrableActivation (ν.prod (gaussianReal 0 1))
      atOverlap[fun _ _ _ => (0 : ℝ), s] :=
    .of_abs_le (B := 0) (by simp only [uncurry_def]; exact measurable_const) (by simp)
  have h := teacherParisiValue_le_add_of_forall_le (ν := ν) (α := α) (f := f)
    (g := fun _ _ _ => 0) hs
    (fun q hq => hf.abs_integral_monotonePathRecursion_le (hq.max_sub_div hs2))
    (fun q hq => h0.abs_integral_monotonePathRecursion_le (hq.max_sub_div hs2))
    (d := α * ∫ θ, Real.log (∫ y, Real.exp (atOverlap[f, s] θ y) ∂gaussianReal 0 1)
      ∂ν.prod (gaussianReal 0 1)) fun q hq => by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le (integral_nonneg_of_ae ?_) ?_) hα.le
    · filter_upwards [h0.ae_monotonePathRecursion_mem_Icc] with θ hθ
      simpa using (hθ _ (hq.max_sub_div hs2)).1
    · exact integral_mono_ae (hf.integrable_monotonePathRecursion (hq.max_sub_div hs2))
        hf.integrable_log (hf.ae_monotonePathRecursion_mem_Icc.mono fun θ hθ =>
          (hθ _ (hq.max_sub_div hs2)).2)
  rw [teacherParisiValue_const hα 0 hs] at h
  linarith

/-! ### The limit at the overlaps `1` and `-1` -/

/-- The annealed mean of a bounded activation function converges to `𝔼 f θ z (t z)` as the overlap
tends to `t = ± 1`, if `f θ z` is continuous at `t z` for almost all `(θ, z)`. -/
private theorem tendsto_annealed_of_sq_eq_one
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (ht : t ^ 2 = 1)
    (hc : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) (t * θ.2)) :
    Tendsto (fun s => ∫ θ, Real.log (∫ y, Real.exp (atOverlap[f, s] θ y) ∂gaussianReal 0 1)
      ∂ν.prod (gaussianReal 0 1)) (𝓝 t)
        (𝓝 (∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1))) := by
  have hm (s : ℝ) := measurable_uncurry_overlap hf s
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C : ℝ))
    (.of_forall fun s => (Real.measurable_log.comp
      ((hm s).exp.stronglyMeasurable.integral_prod_right'.measurable)).aestronglyMeasurable)
    (.of_forall fun s => ae_of_all _ fun θ => ?_) (integrable_const _) (hc.mono fun θ hθ => ?_)
  · exact abs_log_integral_exp_le_of_ae_abs_le (hm s).of_uncurry_left.aemeasurable
      (ae_of_all _ fun y => hC _ _ _)
  · have h := tendsto_integral_comp_overlap_of_continuousAt (g := fun y => Real.exp (f θ.1 θ.2 y))
      (B := Real.exp C) (hf.comp (by fun_prop : Measurable fun x : ℝ => (θ.1, θ.2, x))).exp
      (fun y => (abs_of_pos (Real.exp_pos _)).trans_le
        (Real.exp_le_exp.2 (le_of_abs_le (hC _ _ _))))
      ht tendsto_id hθ.rexp
    simpa using h.log (Real.exp_pos _).ne'

/-- The limit of the variational value at the overlaps `1` and `-1`, for bounded functions. -/
private theorem tendsto_teacherParisiValue_of_abs_le
    (hf : Measurable fun x : Θ × ℝ × ℝ => f x.1 x.2.1 x.2.2) (hC : ∀ θ z y, |f θ z y| ≤ C)
    (hα : 0 < α) (ht : t ^ 2 = 1)
    (hc : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) (t * θ.2)) :
    Tendsto (teacherParisiValue ν f α) (𝓝[Ioo (-1) 1] t)
      (𝓝 (α * ∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2)) := by
  have h1 := tendsto_meanEnergy_of_continuousAt (ν := ν) hf hC ht tendsto_id hc
  have h2 := tendsto_annealed_of_sq_eq_one hf hC ht hc
  have h3 : Tendsto (fun s => Real.binEntropy ((1 + s) / 2)) (𝓝 t) (𝓝 0) := by
    refine (by fun_prop : Continuous fun s : ℝ => Real.binEntropy ((1 + s) / 2)).tendsto' _ _ ?_
    rcases eq_or_eq_neg_of_sq_eq_sq t 1 (by rw [ht, one_pow]) with rfl | rfl <;> norm_num
  have h4 := ((h2.const_mul α).add h3).sub_const (Real.log 2)
  rw [add_zero] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (((h1.const_mul α).sub_const _).mono_left nhdsWithin_le_nhds) (h4.mono_left nhdsWithin_le_nhds)
    ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_meanEnergy_sub_log_two_le_teacherParisiValue
      (.of_abs_le (measurable_uncurry_overlap hf s) fun _ _ => hC _ _ _) hs hα.le
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact teacherParisiValue_le_annealed (.of_abs_le (measurable_uncurry_overlap hf s)
      fun _ _ => hC _ _ _) hα hs

/-- **The variational value at the overlaps `1` and `-1`.** Let `t = ± 1`, let `f` satisfy the
conditions of `IsTeacherActivation` at the overlaps in `[-1, 1]` near `t`, and let `f θ z` be
continuous at `t z` for almost all `(θ, z)`. Then the variational value at the overlap `s` converges
to the value `α 𝔼 f θ z (t z) - log 2` of the configuration `t τ` as `s → t`, for `α > 0`. -/
theorem IsTeacherActivation.tendsto_teacherParisiValue_of_sq_eq_one
    (hf : IsTeacherActivation ν f (𝓝[Icc (-1) 1] t)) (hα : 0 < α) (ht : t ^ 2 = 1)
    (hc : ∀ᵐ θ ∂ν.prod (gaussianReal 0 1), ContinuousAt (f θ.1 θ.2) (t * θ.2)) :
    Tendsto (teacherParisiValue ν f α) (𝓝[Ioo (-1) 1] t)
      (𝓝 (α * ∫ θ, f θ.1 θ.2 (t * θ.2) ∂ν.prod (gaussianReal 0 1) - Real.log 2)) := by
  have ht1 : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((sq_le_one_iff_abs_le_one t).1 ht.le)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨g, φ, C, hgc, hg, hC, hφ, hr⟩ := hf.exists_replacement (ε / (4 * α)) (by positivity)
  have hαε : α * (ε / (4 * α)) = ε / 4 := by field_simp
  have hgi (s : ℝ) : IsIntegrableActivation (ν.prod (gaussianReal 0 1)) atOverlap[g, s] :=
    .of_abs_le (measurable_uncurry_overlap hg s) fun _ _ => hC _ _ _
  have hfi := hf.eventually_isIntegrableActivation
  have h1 := mul_le_mul_of_nonneg_left (abs_integral_mul_field_sub_le ht
    (hfi.self_of_nhdsWithin ht1) (hgi t) (hr.self_of_nhdsWithin ht1).1
      (hr.self_of_nhdsWithin ht1).2) hα.le
  nth_rw 1 [← abs_of_pos hα] at h1
  rw [hαε, ← abs_mul, mul_sub] at h1
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_teacherParisiValue_of_abs_le hg hC hα ht
      (hc.mono fun θ h => hgc _ _ _ h)) (ε / 4) (by positivity), self_mem_nhdsWithin,
    (hfi.and hr).filter_mono (nhdsWithin_mono t Ioo_subset_Icc_self)] with s h2 hs ⟨h3, h4⟩
  have h5 := abs_teacherParisiValue_sub_le h3 (hgi s) h4.1 h4.2 hs hα.le
  rw [hαε] at h5
  rw [Real.dist_eq, abs_lt] at h2 ⊢
  rw [abs_le] at h1 h5
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h5.1, h5.2]

end SpinGlasses
