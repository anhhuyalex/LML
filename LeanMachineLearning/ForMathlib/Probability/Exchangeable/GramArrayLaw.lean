/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.FinitePermutation
public import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact

/-!
# Laws on arrays of Gram type

An infinite array `A : ℕ → ℕ → ℝ` is *of Gram type* if it is symmetric, has unit diagonal and
entries in `[-1, 1]`, and all its finite principal submatrices are positive semidefinite.  The set
of these arrays is compact.  If `σ¹, σ², …` is an i.i.d. sample from a random probability measure
and `c` is a positive semidefinite kernel with unit diagonal, then the law of the array
`c (σˡ) (σˡ')` is carried by this set and is exchangeable.

## Main declarations

* `ProbabilityTheory.isCompact_setOf_gram_array`: the set of arrays of Gram type is compact.
* `ProbabilityTheory.annealed_gram_array`: the law of `(c (σˡ) (σˡ'))` is a probability measure,
  concentrated on the arrays of Gram type, and exchangeable.
* `ProbabilityTheory.map_diag_eq_self_of_finite_perm`: invariance of a law on arrays under the
  permutations of finitely many indices gives invariance under every injection.
* `ProbabilityTheory.exists_tendsto_exchangeable_gram_arrays`: a sequence of exchangeable laws on
  arrays of Gram type has a weakly convergent subsequence, with an exchangeable limit.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], §1.3, Eq. (1.74).
-/

@[expose] public section

open MeasureTheory Filter Set Matrix
open scoped Matrix Topology

namespace ProbabilityTheory

section Compact

/-- **Gram-type arrays form a compact set:** symmetric arrays `A : ℕ → ℕ → ℝ` with unit diagonal,
entries in `[-1, 1]` and positive semidefinite finite principal submatrices.  It is closed (an
intersection of closed conditions) and contained in the compact cube `[-1, 1]^{ℕ × ℕ}`. -/
theorem isCompact_setOf_gram_array :
    IsCompact {A : ℕ → ℕ → ℝ | (∀ l l', A l l' = A l' l) ∧ (∀ l, A l l = 1) ∧
      (∀ l l', |A l l'| ≤ 1) ∧ ∀ k : ℕ, (Matrix.of fun l l' : Fin k => A l l').PosSemidef} := by
  have hbox : IsCompact (Set.pi univ fun _ : ℕ => Set.pi univ fun _ : ℕ => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {A : ℕ → ℕ → ℝ | ∀ l l', A l l' = A l' l} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun l => isClosed_iInter fun l' => isClosed_eq
        ((continuous_apply l').comp (continuous_apply l))
        ((continuous_apply l).comp (continuous_apply l'))
    have h2 : IsClosed {A : ℕ → ℕ → ℝ | ∀ l, A l l = 1} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun l => isClosed_eq
        ((continuous_apply l).comp (continuous_apply l)) continuous_const
    have h3 : IsClosed {A : ℕ → ℕ → ℝ | ∀ l l', |A l l'| ≤ 1} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun l => isClosed_iInter fun l' => isClosed_le
        (continuous_abs.comp ((continuous_apply l').comp (continuous_apply l))) continuous_const
    have h4 : IsClosed {A : ℕ → ℕ → ℝ | ∀ k : ℕ,
        (Matrix.of fun l l' : Fin k => A l l').PosSemidef} := by
      simp_rw [Set.ofPred_forall]
      refine isClosed_iInter fun k => isClosed_setOfPred_posSemidef.preimage ?_
      refine continuous_matrix fun l l' => ?_
      simp only [Matrix.of_apply]
      exact (continuous_apply _).comp (continuous_apply _)
    convert h1.inter (h2.inter (h3.inter h4)) using 1
    ext A
    simp only [Set.mem_ofPred_eq, mem_inter_iff]
  · intro A hA l _ l' _
    exact abs_le.1 (hA.2.2.1 l l')

end Compact

section Annealed

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- **The annealed law of the overlap array** (Panchenko Eq. (1.74)).  Let `ν ω` be a measurable
family of probability measures on `α` (random Gibbs measures, with disorder `ω ~ P`) and `c` a
measurable positive semidefinite kernel on `α` with unit diagonal.  Then
the law `Λ` of the overlap array `(c (σˡ) (σˡ'))_{l,l'}` of i.i.d. replicas `σˡ ~ ν ω`, averaged
over `ω`, is a probability measure on arrays, concentrated on the compact set of Gram-type arrays
(`isCompact_setOf_gram_array`), and invariant under every permutation of the replicas.  The
symmetry of `c` and the bound `|c| ≤ 1` are not assumed: they follow from positive
semidefiniteness of the `2 × 2` matrices and the unit diagonal. -/
theorem annealed_gram_array {P : Measure Ω} [IsProbabilityMeasure P] {ν : Ω → Measure α}
    [∀ ω, IsProbabilityMeasure (ν ω)] (hν : Measurable ν) {c : α → α → ℝ}
    (hc : Measurable fun p : α × α => c p.1 p.2) (hdiag : ∀ a, c a a = 1)
    (hpsd : ∀ (k : ℕ) (a : Fin k → α), (Matrix.of fun l l' => c (a l) (a l')).PosSemidef)
    {Λ : Measure (ℕ → ℕ → ℝ)}
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => ν ω).map
      fun σ l l' => c (σ l) (σ l')) :
    IsProbabilityMeasure Λ ∧
      Λ {A : ℕ → ℕ → ℝ | (∀ l l', A l l' = A l' l) ∧ (∀ l, A l l = 1) ∧
        (∀ l l', |A l l'| ≤ 1) ∧ ∀ k : ℕ, (Matrix.of fun l l' : Fin k => A l l').PosSemidef} =
        1 ∧
      ∀ e : ℕ ≃ ℕ, Λ.map (fun A l l' => A (e l) (e l')) = Λ := by
  have hsymm : ∀ a b, c a b = c b a := fun a b => by
    simpa using (hpsd 2 ![a, b]).isHermitian.apply 1 0
  have hbd : ∀ a b, |c a b| ≤ 1 := fun a b => by
    have h1 := (hpsd 2 ![a, b]).sum_mul_mul_nonneg ![1, -1]
    have h2 := (hpsd 2 ![a, b]).sum_mul_mul_nonneg ![1, 1]
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hdiag, hsymm b a] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hR : Measurable fun (σ : ℕ → α) (l l' : ℕ) => c (σ l) (σ l') :=
    measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun l' => by
      have h1 : Measurable fun σ : ℕ → α => σ l := measurable_pi_apply l
      have h2 : Measurable fun σ : ℕ → α => σ l' := measurable_pi_apply l'
      exact hc.comp (h1.prodMk h2)
  have hbind : IsProbabilityMeasure (P.bind fun ω => Measure.infinitePi fun _ : ℕ => ν ω) :=
    isProbabilityMeasure_bind (Measure.measurable_infinitePi_const hν).aemeasurable
      (ae_of_all _ fun ω => inferInstance)
  refine ⟨?_, ?_, fun e => ?_⟩
  · rw [hΛ]
    infer_instance
  · have hmeas := isCompact_setOf_gram_array.isClosed.measurableSet
    rw [hΛ, Measure.map_apply hR hmeas]
    convert measure_univ using 2
    · ext σ
      exact ⟨fun _ => trivial, fun _ => ⟨fun l l' => hsymm _ _, fun l => hdiag _,
        fun l l' => hbd _ _, fun k => hpsd k fun l => σ l⟩⟩
    · exact hbind
  · have hperm : Measurable fun (A : ℕ → ℕ → ℝ) (l l' : ℕ) => A (e l) (e l') := by fun_prop
    have hσ : Measurable fun (σ : ℕ → α) => σ ∘ e :=
      measurable_pi_iff.2 fun _ => measurable_pi_apply _
    rw [hΛ, Measure.map_map hperm hR]
    exact (Measure.map_map hR hσ).symm.trans
      (congrArg (Measure.map _) (Measure.bind_infinitePi_map_comp_equiv hν e))

end Annealed

section Limit

/-- If a finite measure on arrays is invariant under `A ↦ (A (e l) (e l'))` for every permutation
`e` which moves finitely many indices, then it is invariant under `A ↦ (A (ι l) (ι l'))` for every
injection `ι` of the index set. This is `identDistrib_diag_injective_of_finite_perm` for a law. -/
theorem map_diag_eq_self_of_finite_perm {T E : Type*} [MeasurableSpace E]
    {Λ : Measure (T → T → E)} [IsFiniteMeasure Λ]
    (hexch : ∀ e : Equiv.Perm T, {l | e l ≠ l}.Finite →
      Λ.map (fun A l l' => A (e l) (e l')) = Λ)
    {ι : T → T} (hι : Function.Injective ι) : Λ.map (fun A l l' => A (ι l) (ι l')) = Λ := by
  have h := identDistrib_diag_injective_of_finite_perm (P := Λ) (R := fun A => A)
    (fun l l' => by fun_prop) (fun e he => ⟨Measurable.aemeasurable (by fun_prop),
      aemeasurable_id, (hexch e he).trans Measure.map_id.symm⟩) hι
  exact h.map_eq.trans Measure.map_id

/-- **Subsequential limits of exchangeable Gram-type arrays.**  If every `Λ n` is a probability
measure on arrays concentrated on Gram-type arrays and invariant under the permutations of finitely
many indices, then a subsequence converges weakly to a probability measure which is concentrated on
Gram-type arrays and invariant under all permutations of the indices. -/
theorem exists_tendsto_exchangeable_gram_arrays (Λ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ))
    (hK : ∀ n, (Λ n : Measure (ℕ → ℕ → ℝ))
      {A : ℕ → ℕ → ℝ | (∀ l l', A l l' = A l' l) ∧ (∀ l, A l l = 1) ∧
        (∀ l l', |A l l'| ≤ 1) ∧ ∀ k : ℕ, (Matrix.of fun l l' : Fin k => A l l').PosSemidef} = 1)
    (hexch : ∀ (n : ℕ) (e : Equiv.Perm ℕ), {l | e l ≠ l}.Finite →
      (Λ n : Measure (ℕ → ℕ → ℝ)).map (fun A l l' => A (e l) (e l')) = Λ n) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (ℕ → ℕ → ℝ)), StrictMono φ ∧
      Tendsto (Λ ∘ φ) atTop (𝓝 μ) ∧
      (μ : Measure (ℕ → ℕ → ℝ))
        {A : ℕ → ℕ → ℝ | (∀ l l', A l l' = A l' l) ∧ (∀ l, A l l = 1) ∧
          (∀ l l', |A l l'| ≤ 1) ∧
          ∀ k : ℕ, (Matrix.of fun l l' : Fin k => A l l').PosSemidef} = 1 ∧
      ∀ e : ℕ ≃ ℕ, (μ : Measure (ℕ → ℕ → ℝ)).map (fun A l l' => A (e l) (e l')) = μ := by
  obtain ⟨φ, μ, hφ, hμK, hlim⟩ :=
    ProbabilityMeasure.exists_tendsto_subseq_of_measure_eq_one isCompact_setOf_gram_array Λ hK
  refine ⟨φ, μ, hφ, hlim, hμK, fun e => ?_⟩
  have hT : Continuous fun (A : ℕ → ℕ → ℝ) (l l' : ℕ) => A (e l) (e l') :=
    continuous_pi fun l => continuous_pi fun l' =>
      (continuous_apply (e l')).comp (continuous_apply (e l))
  have h := ProbabilityMeasure.map_eq_of_tendsto (μ := Λ ∘ φ) hT
    (fun n => ProbabilityMeasure.toMeasure_injective
      (map_diag_eq_self_of_finite_perm (hexch (φ n)) e.injective)) hlim
  exact congrArg ProbabilityMeasure.toMeasure h

end Limit

end ProbabilityTheory
