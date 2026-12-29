/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Exchangeable.DovbyshSudakov.DovbyshSudakovMeasure
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw
import LeanMachineLearning.ForMathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramDeFinettiArray
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.DovbyshSudakov.DovbyshSudakov
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Measure.RegularityCompacts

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
* `ProbabilityTheory.exists_gibbs_measure_of_representation`: a measurable `h : [0, 1]³ → ℝ` with
  `∫ h (w, u, v)² dv ≤ 1` gives a measurable `G : [0, 1] → 𝒫(L²(0, 1))` carried by the unit ball
  whose i.i.d. Gram arrays reproduce the law of `(∫ h (w, u_l, ·) h (w, u_{l'}, ·))`.
* `ProbabilityTheory.exists_asymptotic_gibbs_measure`: for kernels with diagonal `1` the asymptotic
  Gibbs measure is a random measure on the unit ball of `L²(0, 1)`.

## Implementation notes

Mathlib has no `MeasurableSpace` on `Lp`, so the last two theorems take an arbitrary Borel structure
on `L²(0, 1)` as instance arguments. The measurability of `(w, u) ↦ [h (w, u, ·)] ∈ L²` is
`ProbabilityTheory.exists_measurable_section_unitInterval` (Fubini and separability of `L²`); it
does not use the measurable reconstruction of Lemma 1.7, which only makes the random measure
canonical. The diagonal of the limit array is `1`, not `‖x_l‖²`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.3, Eq. (1.75), and §1.5.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BoundedContinuousFunction unitInterval ENNReal RealInnerProductSpace

namespace ProbabilityTheory

section CompactDiagonal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H]

/-- **The asymptotic Gibbs measure for overlaps with compact diagonal.** Let `ν N` be a measurable
random probability measure on `α N`, with disorder `ω ~ P N`, and let `c N` be a measurable positive
semidefinite kernel on `α N` whose diagonal has values in a compact set `B` that does not depend on
`N`. Let `H` be a separable inner product space with an isometry `L : L²(0, 1) → H`. Along a
subsequence, the annealed laws of the arrays `(c N (σˡ) (σˡ'))_{l, l'}` of i.i.d. samples from `ν N`
converge weakly to the law of `(⟪h_l, h_l'⟫ + δ_{l,l'} a_l)_{l, l'}`, where the pairs `(h_l, a_l)`
are i.i.d. from a random probability measure `η w` on `H × [0, ∞)` with `‖h‖² + a ∈ B`, `w` uniform.
-/
theorem exists_asymptotic_gibbs_measure_of_isCompact_diag
    (L : Lp ℝ 2 (volume : Measure I) →ₗᵢ[ℝ] H) {Ω α : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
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
    (P := (μ : Measure (ℕ → ℕ → ℝ))) L (R := id) (fun l l' => by fun_prop)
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
-- theorems below hold for the Borel σ-algebra, whatever way it is given.
variable {mL : MeasurableSpace (Lp ℝ 2 (volume : Measure I))}
  [BorelSpace (Lp ℝ 2 (volume : Measure I))]

/-- **From the Dovbysh–Sudakov representation to a random measure on `L²(0, 1)`.**  Let
`h : [0, 1]³ → ℝ` be measurable with `∫ h (w, u, v)² dv ≤ 1` for all `(w, u)`.  Then
`G w = Law_u [h (w, u, ·)]` is a probability measure on the closed unit ball of `L²(0, 1)`, it
depends measurably on `w`, and the law of the array `(⟪h (w, u_l, ·), h (w, u_{l'}, ·)⟫)_{l ≠ l'}`
(with ones on the diagonal), for `w` and `(u_l)` i.i.d. uniform, is the mixture over `w` of the laws
of the Gram arrays of i.i.d. samples from `G w`.  The `MeasurableSpace` on `L²(0, 1)` is an
arbitrary Borel structure (Mathlib has no instance). -/
theorem exists_gibbs_measure_of_representation {h : I × I × I → ℝ} (hm : Measurable h)
    (hint : ∀ q : I × I, Integrable (fun v => h (q.1, q.2, v) ^ 2))
    (hle : ∀ q : I × I, ∫ v, h (q.1, q.2, v) ^ 2 ≤ 1) :
    ∃ G : I → ProbabilityMeasure (Lp ℝ 2 (volume : Measure I)), Measurable G ∧
      (∀ w, (G w : Measure (Lp ℝ 2 (volume : Measure I))) (Metric.closedBall 0 1) = 1) ∧
      ∀ g : (ℕ → ℕ → ℝ) →ᵇ ℝ,
        ∫ A, g A ∂(Measure.map (fun (η : I × (ℕ → I)) (l l' : ℕ) =>
            if l = l' then (1 : ℝ) else ∫ v, h (η.1, η.2 l, v) * h (η.1, η.2 l', v))
          ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))) =
        ∫ w, ∫ x : ℕ → Lp ℝ 2 (volume : Measure I),
          g (fun l l' => if l = l' then 1 else ⟪x l, x l'⟫)
            ∂(Measure.infinitePi fun _ : ℕ =>
              (G w : Measure (Lp ℝ 2 (volume : Measure I)))) ∂(volume : Measure I) := by
  obtain ⟨Φ, hΦ, hinner⟩ := exists_measurable_section_unitInterval .id hm hint
  have hΦ' : ∀ w : I, Measurable fun u => Φ (w, u) := fun w => hΦ.comp measurable_prodMk_left
  have hnorm : ∀ q, ‖Φ q‖ ≤ 1 := fun q => by
    rw [← sq_le_one_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq, hinner]
    simpa only [sq] using hle q
  let G : I → ProbabilityMeasure (Lp ℝ 2 (volume : Measure I)) := fun w =>
    ⟨(volume : Measure I).map fun u => Φ (w, u), inferInstance⟩
  have hGm : Measurable fun w => (G w : Measure (Lp ℝ 2 (volume : Measure I))) :=
    Measure.measurable_map_curry hΦ volume
  refine ⟨G, hGm.subtype_mk, fun w => ?_, fun g => ?_⟩
  · refine (prob_compl_eq_zero_iff Metric.isClosed_closedBall.measurableSet).1 ?_
    exact (ae_map_iff (hΦ' w).aemeasurable Metric.isClosed_closedBall.measurableSet).2
      (ae_of_all _ fun u => by simpa using hnorm (w, u))
  -- the array is a measurable function `Ψ` of the sample `(Φ (w, u_l))_l`
  set Ψ : (ℕ → Lp ℝ 2 (volume : Measure I)) → ℕ → ℕ → ℝ := fun x l l' =>
    if l = l' then 1 else ⟪x l, x l'⟫ with hΨdef
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hΨ : Measurable Ψ := by
    refine measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun l' => ?_
    simp only [hΨdef]
    split_ifs <;> fun_prop
  have hlaw := Measure.map_prod_infinitePi_eq_bind (ι := ℕ) (μ := (volume : Measure I))
    (ν := (volume : Measure I)) hΦ
  have hT : Measurable fun (p : I × (ℕ → I)) l => Φ (p.1, p.2 l) := by fun_prop
  obtain ⟨K, _, hK⟩ := exists_kernel_infinitePi (ι := ℕ) fun _ : ℕ => hGm
  have hgΨ : Measurable fun x => g (Ψ x) := g.continuous.measurable.comp hΨ
  have hpt : (fun (η : I × (ℕ → I)) (l l' : ℕ) =>
      if l = l' then (1 : ℝ) else ∫ v, h (η.1, η.2 l, v) * h (η.1, η.2 l', v)) =
        Ψ ∘ fun η l => Φ (η.1, η.2 l) := by
    ext η l l'
    simp [hΨdef, hinner]
  have hbind : ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ =>
      (volume : Measure I).map fun u => Φ (w, u)) = (volume : Measure I).bind K :=
    congrArg _ (funext fun w => (hK w).symm)
  rw [hpt, ← Measure.map_map hΨ hT, hlaw.trans hbind, integral_map hΨ.aemeasurable (by fun_prop)]
  refine (Measure.integral_comp (κ := K) (f := fun x => g (Ψ x))
    (Integrable.of_bound hgΨ.aestronglyMeasurable ‖g‖
      (ae_of_all _ fun x => g.norm_coe_le_norm _))).trans ?_
  simp only [hK, hΨdef]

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
  obtain ⟨f, hm, hint, hle, hμ⟩ := exists_dovbysh_sudakov_representation_of_gram hK
    fun e _ => hexch e e.injective
  obtain ⟨G, hGm, hG1, hG⟩ := exists_gibbs_measure_of_representation hm hint hle
  refine ⟨φ, G, hφ, hGm, hG1, fun g => ?_⟩
  have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) g
  rwa [hμ, hG g] at hg

end ProbabilityTheory
