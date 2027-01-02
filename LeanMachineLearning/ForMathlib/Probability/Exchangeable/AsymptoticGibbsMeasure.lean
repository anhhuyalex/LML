/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Exchangeable.DovbyshSudakov.DovbyshSudakovMeasure
import TauCeti.MeasureTheory.Constructions.UnitInterval.OpenPos
import TauCeti.MeasureTheory.Function.Lp.InfiniteDimensional
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw
import LeanMachineLearning.ForMathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramDeFinettiArray
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Order.Interval.Set.Infinite

/-!
# The asymptotic Gibbs measure of a sequence of random measures (Panchenko §1.3 and §1.5)

For every `N` let `ν N ω` be a random probability measure on a measurable space `α N`, for example
the Gibbs measure of a spin glass with disorder `ω`, and let `c N` be a positive semidefinite kernel
on `α N`, the overlap.  Only two facts about the model are used: `ν N` depends measurably on the
disorder, and the kernels are measurable.  The annealed law of the array `(c N (σˡ) (σˡ'))_{l, l'}`,
for an i.i.d. sample `(σˡ)` from `ν N ω`, is exchangeable and is carried by the positive
semidefinite arrays (`ProbabilityTheory.annealed_gram_array`).  If the diagonal entries `c N a a`
lie in a fixed compact set, then these laws have a weakly convergent subsequence
(`ProbabilityTheory.exists_tendsto_exchangeable_arrays`), and by the Dovbysh–Sudakov theorem the
limit is the law of the Gram array of an i.i.d. sample from a random measure on a Hilbert space.
This random measure is the *asymptotic Gibbs measure* of the sequence.

## Main declarations

* `ProbabilityTheory.exists_asymptotic_gibbs_measure_of_isCompact_diag`: the asymptotic Gibbs
  measure, a random measure on `H × [0, ∞)`, for kernels with diagonal in a compact set `B`.
* `ProbabilityTheory.exists_asymptotic_gibbs_measure`: for kernels with diagonal `1` the asymptotic
  Gibbs measure is a random measure on the unit ball of `L²(0, 1)`.

## Implementation notes

Mathlib has no `MeasurableSpace` on `Lp`, so the last theorem takes an arbitrary Borel structure on
`L²(0, 1)` as instance arguments. The diagonal of the limit array is `1`, not `‖x_l‖²`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.3, Eq. (1.75), and §1.5.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction unitInterval ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section CompactDiagonal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] [CompleteSpace H]

/-- **The asymptotic Gibbs measure for overlaps with compact diagonal.** Let `ν N` be a measurable
random probability measure on `α N`, with disorder `ω ~ P N`, and let `c N` be a measurable positive
semidefinite kernel on `α N` whose diagonal has values in a compact set `B` that does not depend on
`N`. Let `H` be a separable Hilbert space of infinite dimension. Along a subsequence, the annealed
laws of the arrays `(c N (σˡ) (σˡ'))_{l, l'}` of i.i.d. samples from `ν N` converge weakly to the
law of `(⟪h_l, h_l'⟫ + δ_{l,l'} a_l)_{l, l'}`, where the pairs `(h_l, a_l)` are i.i.d. from a random
probability measure `η w` on `H × [0, ∞)` with `‖h‖² + a ∈ B`, `w` uniform. -/
theorem exists_asymptotic_gibbs_measure_of_isCompact_diag
    (hH : ¬ FiniteDimensional ℝ H) {Ω α : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    [∀ N, MeasurableSpace (α N)] (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (ν : ∀ N, Ω N → Measure (α N)) [∀ N ω, IsProbabilityMeasure (ν N ω)]
    (hν : ∀ N, Measurable (ν N)) (c : ∀ N, α N → α N → ℝ)
    (hc : ∀ N, Measurable fun p : α N × α N => c N p.1 p.2)
    (hpsd : ∀ N, (Matrix.of (c N)).PosSemidef) {B : Set ℝ} (hB : IsCompact B)
    (hdiag : ∀ N a, c N a a ∈ B) :
    ∃ (φ : ℕ → ℕ) (η : Kernel I (H × ℝ)), StrictMono φ ∧ IsMarkovKernel η ∧
      (∀ w, ∀ᵐ q ∂η w, 0 ≤ q.2) ∧ (∀ᵐ w, ∀ᵐ q ∂η w, ‖q.1‖ ^ 2 + q.2 ∈ B) ∧
      ∀ g : (ℕ → ℕ → ℝ) →ᵇ ℝ,
        Tendsto (fun n => ∫ A, g A ∂(((P (φ n)).bind fun ω => Measure.infinitePi fun _ : ℕ =>
          ν (φ n) ω).map fun x l l' => c (φ n) (x l) (x l'))) atTop
          (𝓝 (∫ x : ℕ → H × ℝ, g (GramArray[x])
            ∂((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ => η w))) := by
  have h := fun N => annealed_gram_array (P := P N) (hν N) (hc N) (hpsd N) hB.measurableSet
    (hdiag N) (T := ℕ) rfl
  obtain ⟨φ, μ, hφ, hlim, hK, hexch⟩ := exists_tendsto_exchangeable_arrays
    (K := {A : ℕ → ℕ → ℝ | (Matrix.of A).PosSemidef ∧ ∀ l, A l l ∈ B})
    (Matrix.isCompact_setOf_posSemidef_diag_mem (𝕜 := ℝ) (B := fun _ : ℕ => B) fun _ => hB)
    (fun N => ⟨_, (h N).1⟩) (fun N => (h N).2.1) fun N e _ => (h N).2.2 e e.injective
  obtain ⟨η, hη, ha, hηB, hid⟩ := exists_dovbysh_sudakov_measure_of_diag
    (P := (μ : Measure (ℕ → ℕ → ℝ))) hH (R := id) (fun l l' => by fun_prop)
    (fun J => hK.mono fun A hA => hA.1.submatrix Subtype.val)
    (fun e _ => MeasurePreserving.identDistrib ⟨by fun_prop, hexch e e.injective⟩)
    hB.measurableSet (hK.mono fun A hA => hA.2 0)
  refine ⟨φ, η, hφ, hη, ha, hηB, fun g => ?_⟩
  have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) g
  have he : ∫ A, g A ∂(μ : Measure (ℕ → ℕ → ℝ)) = _ :=
    (hid.comp g.continuous.measurable).integral_eq
  rwa [he] at hg

end CompactDiagonal

-- Mathlib has no `MeasurableSpace` on `Lp`, so the σ-algebra is an implicit variable and the
-- theorem below holds for the Borel σ-algebra, whatever way it is given.
variable {mL : MeasurableSpace (Lp ℝ 2 (volume : Measure I))}
  [BorelSpace (Lp ℝ 2 (volume : Measure I))]

/-- A Markov kernel whose measures are almost surely carried by a measurable set agrees almost
everywhere with a measurable family of probability measures that are all carried by the set. -/
private theorem exists_measurable_probabilityMeasure_ae_eq {α H : Type*} [MeasurableSpace α]
    [MeasurableSpace H] {P : Measure α} (κ : Kernel α H) [IsMarkovKernel κ] {s : Set H}
    (hs : MeasurableSet s) {x₀ : H} (hx₀ : x₀ ∈ s) (h : ∀ᵐ w ∂P, κ w s = 1) :
    ∃ G : α → ProbabilityMeasure H, Measurable G ∧ (∀ w, (G w : Measure H) s = 1) ∧
      ∀ᵐ w ∂P, (G w : Measure H) = κ w := by
  classical
  have hS : MeasurableSet {w | κ w s = 1} := κ.measurable_coe hs (measurableSet_singleton 1)
  let κ' : Kernel α H := Kernel.piecewise hS κ (Kernel.const α (Measure.dirac x₀))
  refine ⟨fun w => ⟨κ' w, inferInstance⟩, κ'.measurable.subtype_mk, fun w => ?_, ?_⟩
  · change κ' w s = 1
    by_cases hw : κ w s = 1
    · simp [κ', Kernel.piecewise_apply, hw]
    · simp [κ', Kernel.piecewise_apply, hw, Measure.dirac_apply' _ hs, hx₀]
  · filter_upwards [h] with w hw
    simp [κ', Kernel.piecewise_apply, hw]

/-- **The asymptotic Gibbs measure of a sequence of random measures** (Panchenko §1.5).  Let `ν N`
be a measurable random probability measure on `α N`, with disorder `ω ~ P N`, and let `c N` be a
measurable positive semidefinite kernel on `α N` with `c N a a = 1`.  Along a subsequence, the
annealed laws of the arrays `(c N (σˡ) (σˡ'))_{l, l'}` of i.i.d. samples from `ν N` converge weakly
to the law of the overlap array of an i.i.d. sample from a *random* probability measure `G w` on the
closed unit ball of `L²(0, 1)`, `w` uniform.  The diagonal of the limit array is `1`, since
`c N a a = 1` (the self-overlap `⟪x_l, x_l⟫ = ‖x_l‖² ≤ 1` is not the diagonal).

Nothing else about the model is used.  The theorem applies to the Gibbs measures of the SK model, of
the mixed `p`-spin models and of perturbed Hamiltonians. -/
theorem exists_asymptotic_gibbs_measure {Ω α : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    [∀ N, MeasurableSpace (α N)] (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (ν : ∀ N, Ω N → Measure (α N)) [∀ N ω, IsProbabilityMeasure (ν N ω)]
    (hν : ∀ N, Measurable (ν N)) (c : ∀ N, α N → α N → ℝ)
    (hc : ∀ N, Measurable fun p : α N × α N => c N p.1 p.2)
    (hpsd : ∀ N, (Matrix.of (c N)).PosSemidef) (hdiag : ∀ N a, c N a a = 1) :
    ∃ (φ : ℕ → ℕ) (G : I → ProbabilityMeasure (Lp ℝ 2 (volume : Measure I))),
      StrictMono φ ∧ Measurable G ∧
      (∀ w, (G w : Measure (Lp ℝ 2 (volume : Measure I))) (Metric.closedBall 0 1) = 1) ∧
      ∀ g : (ℕ → ℕ → ℝ) →ᵇ ℝ,
        Tendsto (fun n => ∫ A, g A ∂(((P (φ n)).bind fun ω => Measure.infinitePi fun _ : ℕ =>
          ν (φ n) ω).map fun x l l' => c (φ n) (x l) (x l'))) atTop
          (𝓝 (∫ w, ∫ x : ℕ → Lp ℝ 2 (volume : Measure I),
              g (fun l l' => if l = l' then 1 else ⟪x l, x l'⟫)
              ∂(Measure.infinitePi fun _ : ℕ =>
                (G w : Measure (Lp ℝ 2 (volume : Measure I)))) ∂(volume : Measure I))) := by
  have h := fun N => annealed_gram_array (P := P N) (hν N) (hc N) (hpsd N)
    (measurableSet_singleton 1) (hdiag N) (T := ℕ) rfl
  obtain ⟨φ, μ, hφ, hlim, hK, hexch⟩ := exists_tendsto_exchangeable_arrays
    (K := {A : ℕ → ℕ → ℝ | (Matrix.of A).PosSemidef ∧ ∀ l, A l l = 1})
    (by
      have h : {A : ℕ → ℕ → ℝ | (Matrix.of A).PosSemidef ∧ ∀ l, A l l = 1} =
          TauCeti.elliptope ℕ :=
        Set.ext fun A => (TauCeti.mem_elliptope_iff (X := Matrix.of A)).symm
      exact h ▸ TauCeti.isCompact_elliptope)
    (fun N => ⟨_, (h N).1⟩) (fun N => (h N).2.1) fun N e _ => (h N).2.2 e e.injective
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : Infinite I := Set.Icc.infinite zero_lt_one
  obtain ⟨κ, hκ, hκ1, hoff⟩ := exists_kernel_map_inner_offDiag_eq (H := Lp ℝ 2 (volume : Measure I))
    (TauCeti.not_finiteDimensional_Lp_of_infinite ℝ volume 2) (μ := (μ : Measure (ℕ → ℕ → ℝ)))
    (fun e _ => hexch e e.injective) (hK.mono fun A hA => hA.1) (C := 1)
    (hK.mono fun A hA => (hA.2 0).le)
  obtain ⟨G, hGm, hG1, hGκ⟩ := exists_measurable_probabilityMeasure_ae_eq κ
    (Metric.isClosed_closedBall (x := 0) (ε := 1)).measurableSet
    (Metric.mem_closedBall_self zero_le_one) (hκ1.mono fun w hw =>
      (prob_compl_eq_zero_iff Metric.isClosed_closedBall.measurableSet).1
        (hw.mono fun x hx => by simpa using hx))
  refine ⟨φ, G, hφ, hGm, hG1, fun g => ?_⟩
  -- the array with unit diagonal is a function `Θ` of the entries off the diagonal
  let Θ : ({p : ℕ × ℕ // p.1 ≠ p.2} → ℝ) → ℕ → ℕ → ℝ :=
    fun y l l' => if h : l = l' then 1 else y ⟨(l, l'), h⟩
  have hΘ : Measurable Θ := measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun l' => by
    by_cases h : l = l' <;> simp only [Θ, h, dite_true, dite_false] <;> fun_prop
  have hoffm : Measurable fun (R : ℕ → ℕ → ℝ) (p : {p : ℕ × ℕ // p.1 ≠ p.2}) =>
      R p.val.1 p.val.2 := by
    fun_prop
  have hinner : Measurable fun (x : ℕ → Lp ℝ 2 (volume : Measure I)) l l' => ⟪x l, x l'⟫ := by
    fun_prop
  have hΨ : Measurable fun (x : ℕ → Lp ℝ 2 (volume : Measure I)) (l l' : ℕ) =>
      if l = l' then (1 : ℝ) else ⟪x l, x l'⟫ := by
    convert hΘ.comp (hoffm.comp hinner) using 1
    ext
    simp [Θ]
  have hμ : (μ : Measure (ℕ → ℕ → ℝ)) =
      ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ => κ w).map
        fun x l l' => if l = l' then (1 : ℝ) else ⟪x l, x l'⟫ := by
    have h := congrArg (Measure.map Θ) hoff
    rw [Measure.map_map hΘ hoffm, Measure.map_map (hΘ.comp hoffm) hinner,
      Measure.map_map hΘ hoffm] at h
    refine (Measure.map_id.symm.trans (Measure.map_congr (hK.mono fun A hA => ?_))).trans
      (h.symm.trans (congrArg (Measure.map · _) ?_))
    · ext l l'
      by_cases h : l = l'
      · simp [Θ, h, hA.2]
      · simp [Θ, h]
    · ext x l l'
      simp [Θ]
  have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) g
  obtain ⟨K, _, hK'⟩ := exists_kernel_infinitePi (ι := ℕ) fun _ : ℕ => κ.measurable
  have hint : Integrable (fun x : ℕ → Lp ℝ 2 (volume : Measure I) =>
      g fun l l' => if l = l' then 1 else ⟪x l, x l'⟫) ((volume : Measure I).bind K) :=
    .of_bound (g.continuous.measurable.comp hΨ).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun x => g.norm_coe_le_norm _)
  rw [hμ, show (fun w => Measure.infinitePi fun _ : ℕ => κ w) = K from
      funext fun w => (hK' w).symm, integral_map hΨ.aemeasurable (by fun_prop),
    Measure.integral_comp hint] at hg
  have hGK : ∫ w, ∫ x : ℕ → Lp ℝ 2 (volume : Measure I),
      g (fun l l' => if l = l' then 1 else ⟪x l, x l'⟫)
        ∂(Measure.infinitePi fun _ : ℕ => (G w : Measure (Lp ℝ 2 (volume : Measure I)))) =
      ∫ w, ∫ x, g (fun l l' => if l = l' then 1 else ⟪x l, x l'⟫) ∂K w :=
    integral_congr_ae (hGκ.mono fun w hw => by simp only [hK', hw])
  rw [← hGK] at hg
  exact hg

end ProbabilityTheory
