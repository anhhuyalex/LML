/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.Normed.Operator.Basic
import LeanMachineLearning.ForMathlib.Analysis.Normed.Operator.DenseSpan

/-!
# Measures on a compact space and functions with a dense span

On a compact space `K`, the integral of `w · ψ(Y)` is a continuous linear function of `ψ ∈ C(K, ℝ)`.
So an identity between such integrals holds for all `ψ` if it holds for functions `ψ` with a dense
span. In particular, such functions determine a finite measure on `K`, and they are enough to test
the weak convergence of probability measures on `K`.

## Main declarations

* `MeasureTheory.exists_continuousLinearMap_eq_integral_mul_comp`: the continuous linear function.
* `MeasureTheory.Measure.ext_of_integral_eq_of_dense_span`: the uniqueness theorem.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_dense_span`: the criterion for weak convergence.
* `MeasureTheory.ProbabilityMeasure.tendsto_integral_of_continuousOn`: weak convergence on a compact
  set `s` gives the convergence of the integrals of functions that are continuous on `s`.
* `MeasureTheory.tendsto_of_dense_span_of_exists_probabilityMeasure`: the criterion for averages
  that are integrals for unknown probability measures on a compact set.
-/

@[expose] public section

open Filter Topology Set

namespace MeasureTheory

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]

/-- The integral of `w · ψ(Y)`, for an integrable weight `w` and a random point `Y` of a compact
space, is a continuous linear function of the continuous function `ψ`. Its norm is at most the
integral of `|w|`. -/
theorem exists_continuousLinearMap_eq_integral_mul_comp [OpensMeasurableSpace K] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {w : Ω → ℝ} (hw : Integrable w μ) {Y : Ω → K}
    (hY : Measurable Y) :
    ∃ L : C(K, ℝ) →L[ℝ] ℝ, (∀ ψ, L ψ = ∫ ω, w ω * ψ (Y ω) ∂μ) ∧ ‖L‖ ≤ ∫ ω, |w ω| ∂μ := by
  have hi : ∀ ψ : C(K, ℝ), Integrable (fun ω => w ω * ψ (Y ω)) μ := fun ψ =>
    hw.mul_bdd (c := ‖ψ‖) (ψ.continuous.measurable.comp hY).aestronglyMeasurable
      (ae_of_all _ fun ω => ψ.norm_coe_le_norm _)
  let L : C(K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun ψ => ∫ ω, w ω * ψ (Y ω) ∂μ
      map_add' := fun ψ ψ' => by
        simp only [add_apply, mul_add]
        exact integral_add (hi ψ) (hi ψ')
      map_smul' := fun c ψ => by
        simp only [smul_apply, smul_eq_mul, mul_left_comm (w _), integral_const_mul,
          RingHom.id_apply] }
  have hL (ψ : C(K, ℝ)) : ‖L ψ‖ ≤ (∫ ω, |w ω| ∂μ) * ‖ψ‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    refine integral_mono (hi ψ).norm (hw.abs.mul_const _) fun ω => ?_
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm _) (abs_nonneg _)
  exact ⟨L.mkContinuous _ hL, fun ψ => rfl,
    L.mkContinuous_norm_le (integral_nonneg fun _ => abs_nonneg _) hL⟩

/-- **Finite measures on a compact space are determined by the integrals of functions with a dense
span.** -/
theorem Measure.ext_of_integral_eq_of_dense_span [HasOuterApproxClosed K] [BorelSpace K]
    {s : Set C(K, ℝ)} (hs : Dense (Submodule.span ℝ s : Set C(K, ℝ))) {μ ν : Measure K}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ ψ ∈ s, ∫ x, ψ x ∂μ = ∫ x, ψ x ∂ν) : μ = ν := by
  obtain ⟨L, hL, -⟩ := exists_continuousLinearMap_eq_integral_mul_comp (integrable_const (μ := μ) 1)
    (measurable_id (α := K))
  obtain ⟨L', hL', -⟩ := exists_continuousLinearMap_eq_integral_mul_comp
    (integrable_const (μ := ν) 1) (measurable_id (α := K))
  simp only [one_mul, id] at hL hL'
  have key : L = L' := ContinuousLinearMap.ext_on hs fun ψ hψ => by rw [hL, hL', h ψ hψ]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  exact (hL f.toContinuousMap).symm.trans ((congrArg (· f.toContinuousMap) key).trans (hL' _))

/-- **Weak convergence on a compact space from functions with a dense span.** If the integrals of
all `ψ` in a set with a dense span in `C(K, ℝ)` converge, then the probability measures converge
weakly. The filter is arbitrary. -/
theorem ProbabilityMeasure.tendsto_of_dense_span [OpensMeasurableSpace K] {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure K} {Q : ProbabilityMeasure K} {s : Set C(K, ℝ)}
    (hs : Dense (Submodule.span ℝ s : Set C(K, ℝ)))
    (h : ∀ ψ ∈ s, Tendsto (fun i => ∫ x, ψ x ∂(P i).toMeasure) l (𝓝 (∫ x, ψ x ∂Q.toMeasure))) :
    Tendsto P l (𝓝 Q) := by
  choose L hL hLn using fun P : ProbabilityMeasure K =>
    exists_continuousLinearMap_eq_integral_mul_comp (integrable_const (μ := P.toMeasure) 1)
      (measurable_id (α := K))
  simp only [one_mul, id, abs_one, integral_const, probReal_univ, one_smul] at hL hLn
  refine tendsto_iff_forall_integral_tendsto.2 fun f => ?_
  exact (ContinuousLinearMap.tendsto_apply_of_dense_span hs (f := fun i => L (P i)) (g := L Q)
    (.of_forall fun i => hLn _) (by simpa only [hL] using h) f.toContinuousMap).congr'
      (.of_forall fun i => hL _ _) |>.trans_eq (congrArg 𝓝 (hL _ _))

section Subtype

variable {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {s : Set E} [CompactSpace s] {l : Filter ι} {φ : E → ℝ}

/-- If probability measures on a compact set `s` converge weakly, then the integrals of every
function that is continuous on `s` converge. -/
theorem ProbabilityMeasure.tendsto_integral_of_continuousOn {P : ι → ProbabilityMeasure s}
    {Q : ProbabilityMeasure s} (h : Tendsto P l (𝓝 Q)) (hφ : ContinuousOn φ s) :
    Tendsto (fun i => ∫ x, φ x ∂(P i).toMeasure) l (𝓝 (∫ x, φ x ∂Q.toMeasure)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h
    (.mkOfCompact ⟨fun x : s => φ x, continuousOn_iff_continuous_domRestrict.1 hφ⟩)

/-- **Convergence of averages from functions with a dense span.** Let `A i φ` and `A₀ φ` be averages
of the functions `φ` that are continuous on a compact set `s`: each of them is the integral for some
probability measure on `s`. Suppose that `1` and the functions in `S` have a dense span in
`C(s, ℝ)`, and that `A i φ → A₀ φ` for the functions in `S`. Then `A i φ → A₀ φ` for every `φ`. -/
theorem tendsto_of_dense_span_of_exists_probabilityMeasure {S : Set C(s, ℝ)}
    (hS : Dense (Submodule.span ℝ (insert 1 S) : Set C(s, ℝ))) {A : ι → (E → ℝ) → ℝ}
    {A₀ : (E → ℝ) → ℝ}
    (hA : ∀ i, ∃ P : ProbabilityMeasure s, ∀ φ, ContinuousOn φ s → ∫ x, φ x ∂P.toMeasure = A i φ)
    (hA₀ : ∃ P : ProbabilityMeasure s, ∀ φ, ContinuousOn φ s → ∫ x, φ x ∂P.toMeasure = A₀ φ)
    (h : ∀ ψ ∈ S, ∃ φ : E → ℝ, ContinuousOn φ s ∧ (∀ x : s, ψ x = φ x) ∧
      Tendsto (A · φ) l (𝓝 (A₀ φ))) (hφ : ContinuousOn φ s) : Tendsto (A · φ) l (𝓝 (A₀ φ)) := by
  choose P hP using hA
  obtain ⟨Q, hQ⟩ := hA₀
  have key : Tendsto P l (𝓝 Q) := by
    refine ProbabilityMeasure.tendsto_of_dense_span hS ?_
    rintro ψ (rfl | hψ)
    · simp [tendsto_const_nhds]
    obtain ⟨φ, hφ, e, ht⟩ := h ψ hψ
    simpa only [e, hP _ _ hφ, hQ _ hφ] using ht
  simpa only [hP _ _ hφ, hQ _ hφ] using ProbabilityMeasure.tendsto_integral_of_continuousOn key hφ

end Subtype

end MeasureTheory
