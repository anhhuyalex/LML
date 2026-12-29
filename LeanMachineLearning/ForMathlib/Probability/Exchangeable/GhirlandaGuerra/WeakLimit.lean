/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.DovbyshSudakov.DovbyshSudakovMeasure
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawUniqueness
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Ultrametricity
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture
import LeanMachineLearning.ForMathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Weak limits of laws that satisfy the Ghirlanda–Guerra identities

## Main declarations

* `ProbabilityTheory.GhirlandaGuerra.of_tendsto`: the identities hold for weak limits.
* `ProbabilityTheory.GhirlandaGuerra.congr_offDiag`: they only depend on the entries off the
  diagonal.
* `ProbabilityTheory.exists_kernel_map_inner_offDiag_eq`: off the diagonal, an exchangeable positive
  semidefinite array is the array of scalar products of a sample from a random measure.
* `ProbabilityTheory.GhirlandaGuerra.ae_min_le_of_exchangeable`,
  `ProbabilityTheory.GhirlandaGuerra.ae_mem_Icc_of_exchangeable`,
  `ProbabilityTheory.GhirlandaGuerra.eq_of_exchangeable`: Theorems 2.14, 2.16 and 2.13 for
  exchangeable positive semidefinite arrays, without a random measure in the statement.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.4.
-/

@[expose] public section

open MeasureTheory Function Finset Filter Topology BoundedContinuousFunction TopologicalSpace
open scoped ENNReal RealInnerProductSpace unitInterval

namespace ProbabilityTheory

section Limit

variable {E ι : Type*} [TopologicalSpace E] [MetrizableSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Ghirlanda–Guerra identities hold for weak limits.** -/
theorem GhirlandaGuerra.of_tendsto {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure (ℕ → ℕ → E)} {ν : ProbabilityMeasure (ℕ → ℕ → E)}
    (h : ∀ i, GhirlandaGuerra (μ i : Measure (ℕ → ℕ → E))) (hl : Tendsto μ l (𝓝 ν)) :
    GhirlandaGuerra (ν : Measure (ℕ → ℕ → E)) := by
  intro n j
  have hcA : Continuous fun R : ℕ → ℕ → E => (offDiag[n, R], R j n) := by fun_prop
  have hcB : Continuous fun R : ℕ → ℕ → E => offDiag[n, R] := by fun_prop
  have hcD : Continuous fun R : ℕ → ℕ → E => R 0 1 := by fun_prop
  have hcC : ∀ k : Fin n, Continuous fun R : ℕ → ℕ → E => (offDiag[n, R], R j k) := fun k => by
    fun_prop
  have hfin : ∀ (ρ : ProbabilityMeasure (ℕ → ℕ → E)), IsFiniteMeasure
      (((ρ : Measure (ℕ → ℕ → E)).map fun R => offDiag[n, R]).prod
        ((ρ : Measure (ℕ → ℕ → E)).map fun R => R 0 1) +
          ∑ k ∈ univ.erase j, (ρ : Measure (ℕ → ℕ → E)).map fun R => (offDiag[n, R], R j k)) :=
    fun ρ => inferInstance
  have hfin' : ∀ (ρ : ProbabilityMeasure (ℕ → ℕ → E)), IsFiniteMeasure
      ((n : ℝ≥0∞) • (ρ : Measure (ℕ → ℕ → E)).map fun R => (offDiag[n, R], R j n)) := fun ρ =>
    Measure.smul_finite _ (ENNReal.natCast_ne_top n)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  -- the integrals of `g` against the two sides
  have hg : ∀ m : Measure (({p : Fin n × Fin n // p.1 ≠ p.2} → E) × E), [IsFiniteMeasure m] →
      Integrable g m := fun m _ => g.integrable m
  have hL : ∀ ρ : ProbabilityMeasure (ℕ → ℕ → E),
      ∫ x, g x ∂((n : ℝ≥0∞) • (ρ : Measure (ℕ → ℕ → E)).map fun R => (offDiag[n, R], R j n)) =
        n * ∫ x, g x ∂(ρ : Measure (ℕ → ℕ → E)).map fun R => (offDiag[n, R], R j n) := fun ρ => by
    rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
  have hRR : ∀ ρ : ProbabilityMeasure (ℕ → ℕ → E),
      ∫ x, g x ∂(((ρ : Measure (ℕ → ℕ → E)).map fun R => offDiag[n, R]).prod
        ((ρ : Measure (ℕ → ℕ → E)).map fun R => R 0 1) +
          ∑ k ∈ univ.erase j, (ρ : Measure (ℕ → ℕ → E)).map fun R => (offDiag[n, R], R j k)) =
      ∫ x, g x ∂((ρ : Measure (ℕ → ℕ → E)).map fun R => offDiag[n, R]).prod
        ((ρ : Measure (ℕ → ℕ → E)).map fun R => R 0 1) +
        ∑ k ∈ univ.erase j, ∫ x, g x
          ∂(ρ : Measure (ℕ → ℕ → E)).map fun R => (offDiag[n, R], R j k) :=
    fun ρ => by
      rw [integral_add_measure (hg _) (hg _), integral_finsetSum_measure fun k _ => hg _]
  rw [hL, hRR]
  have t1 := ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (((ProbabilityMeasure.continuous_map hcA).tendsto ν).comp hl)) g).const_mul (n : ℝ)
  have t2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    ((ProbabilityMeasure.continuous_prod.tendsto _).comp
      ((((ProbabilityMeasure.continuous_map hcB).tendsto ν).comp hl).prodMk_nhds
        (((ProbabilityMeasure.continuous_map hcD).tendsto ν).comp hl)))) g
  have t3 := tendsto_finsetSum (univ.erase j) fun k _ =>
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (((ProbabilityMeasure.continuous_map (hcC k)).tendsto ν).comp hl)) g
  refine tendsto_nhds_unique t1 ((t2.add t3).congr fun i => ?_)
  exact (hRR (μ i)).symm.trans ((congrArg (fun m => ∫ x, g x ∂m) (h i n j)).symm.trans (hL (μ i)))

end Limit

section OffDiagonal

universe u

variable {E : Type u} [MeasurableSpace E] {μ ν : Measure (ℕ → ℕ → E)}

/-- The identities only depend on the law of the entries off the diagonal. -/
theorem GhirlandaGuerra.congr_offDiag (h : GhirlandaGuerra μ)
    (hμν : μ.map (fun R (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.val.1 p.val.2) =
      ν.map fun R (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.val.1 p.val.2) : GhirlandaGuerra ν := by
  have hoff : Measurable fun (R : ℕ → ℕ → E) (p : {p : ℕ × ℕ // p.1 ≠ p.2}) =>
      R p.val.1 p.val.2 := by
    fun_prop
  -- every function of the entries off the diagonal has the same law
  have key : ∀ {F : Type u} [MeasurableSpace F] {g : ({p : ℕ × ℕ // p.1 ≠ p.2} → E) → F},
      Measurable g → μ.map (fun R => g fun p => R p.val.1 p.val.2) =
        ν.map fun R => g fun p => R p.val.1 p.val.2 := fun {F _ g} hg => by
    have := congrArg (Measure.map g) hμν
    rwa [Measure.map_map hg hoff, Measure.map_map hg hoff] at this
  intro n j
  have hne : ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2}, (p.val.1 : ℕ) ≠ p.val.2 := fun p h =>
    p.property (Fin.ext h)
  have h1 := key (F := ({p : Fin n × Fin n // p.1 ≠ p.2} → E) × E)
    (g := fun x => ((fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => x ⟨(p.val.1, p.val.2), hne p⟩),
      x ⟨(j, n), j.isLt.ne⟩)) (by fun_prop)
  have h2 := key (F := {p : Fin n × Fin n // p.1 ≠ p.2} → E)
    (g := fun x => (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => x ⟨(p.val.1, p.val.2), hne p⟩))
    (by fun_prop)
  have h3 := key (F := E) (g := fun x => x ⟨(0, 1), zero_ne_one⟩) (by fun_prop)
  have h4 : ∀ l ∈ univ.erase j, μ.map (fun R => (offDiag[n, R], R j l)) =
      ν.map fun R => (offDiag[n, R], R j l) := fun l hl =>
    key (F := ({p : Fin n × Fin n // p.1 ≠ p.2} → E) × E)
      (g := fun x => ((fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => x ⟨(p.val.1, p.val.2), hne p⟩),
        x ⟨(j, l), fun h => ne_of_mem_erase hl (Fin.ext h.symm)⟩))
      (by fun_prop)
  have := h n j
  rw [sum_congr rfl h4] at this
  dsimp only at h1 h2 h3
  rwa [h1, h2, h3] at this

end OffDiagonal

section Representation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H]

/-- **The Dovbysh–Sudakov theorem off the diagonal.**  Let `μ` be the law of an exchangeable
positive semidefinite array whose diagonal is at most `C`. Then the entries off the diagonal have
the law of the scalar products of an i.i.d. sample from a random measure `G` on the ball of radius
`√C` of a separable Hilbert space `H` that contains a copy of `L²(0, 1)`. -/
theorem exists_kernel_map_inner_offDiag_eq {μ : Measure (ℕ → ℕ → ℝ)} [IsProbabilityMeasure μ]
    (L : Lp ℝ 2 (volume : Measure I) →ₗᵢ[ℝ] H)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun R l l' => R (e l) (e l')) = μ)
    (hpsd : ∀ᵐ R ∂μ, (Matrix.of R).PosSemidef) {C : ℝ} (hC : ∀ᵐ R ∂μ, R 0 0 ≤ C) :
    ∃ G : Kernel I H, IsMarkovKernel G ∧ (∀ᵐ w, ∀ᵐ s ∂G w, ‖s‖ ^ 2 ≤ C) ∧
      (((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ => G w).map
        fun s l l' => ⟪s l, s l'⟫).map (fun R (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.val.1 p.val.2) =
      μ.map fun R (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.val.1 p.val.2 := by
  obtain ⟨η, hη, ha, hηC, hid⟩ := exists_dovbysh_sudakov_measure_of_diag (P := μ)
    L (R := id) (fun l l' => by fun_prop)
    (fun J => hpsd.mono fun R hR => hR.submatrix Subtype.val)
    (fun e he => MeasurePreserving.identDistrib ⟨by fun_prop, hexch e he⟩)
    measurableSet_Iic hC
  have hmap := hid.map_eq
  rw [show id = fun R : ℕ → ℕ → ℝ => R from rfl, Measure.map_id'] at hmap
  have hfst : Measurable (Prod.fst : H × ℝ → H) := measurable_fst
  have hoff : Measurable fun (R : ℕ → ℕ → ℝ) (p : {p : ℕ × ℕ // p.1 ≠ p.2}) =>
      R p.val.1 p.val.2 := by
    fun_prop
  have hfsts : Measurable fun (x : ℕ → H × ℝ) l => (x l).1 := by fun_prop
  have harr : Measurable fun (s : ℕ → H) l l' => ⟪s l, s l'⟫ := by fun_prop
  refine ⟨η.map Prod.fst, Kernel.IsMarkovKernel.map η hfst, ?_, ?_⟩
  · filter_upwards [hηC] with w hw
    rw [Kernel.map_apply _ hfst]
    refine (ae_map_iff hfst.aemeasurable (measurableSet_le (by fun_prop) measurable_const)).2 ?_
    filter_upwards [hw, ha w] with q hq hq'
    have : ‖q.1‖ ^ 2 + q.2 ≤ C := hq
    linarith
  · have hG : (volume : Measure I).bind (fun w => Measure.infinitePi fun _ : ℕ =>
        η.map Prod.fst w) = ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ =>
          η w).map fun x l => (x l).1 := by
      rw [Measure.map_bind (Measure.measurable_infinitePi_const η.measurable).aemeasurable
        hfsts.aemeasurable]
      refine congrArg _ (funext fun w => ?_)
      rw [Kernel.map_apply _ hfst]
      exact (Measure.infinitePi_map_pi (fun _ => η w) fun _ => hfst).symm
    rw [hG, Measure.map_map harr hfsts, hmap, Measure.map_map hoff measurable_gramArray]
    refine (Measure.map_map hoff (harr.comp hfsts)).trans ?_
    congr 1
    funext x p
    simp [p.property]

end Representation

section Exchangeable

variable {μ ν : Measure (ℕ → ℕ → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A property of the entries off the diagonal holds almost surely for an exchangeable positive
semidefinite array with the Ghirlanda–Guerra identities and a bounded diagonal, if it holds for the
samples from random measures on balls of a Hilbert space whose arrays satisfy the identities. -/
private theorem GhirlandaGuerra.ae_offDiag_of_forall_kernel (h : GhirlandaGuerra μ)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun R l l' => R (e l) (e l')) = μ)
    (hpsd : ∀ᵐ R ∂μ, (Matrix.of R).PosSemidef) {C : ℝ} (hC : ∀ᵐ R ∂μ, R 0 0 ≤ C)
    {p : ({p : ℕ × ℕ // p.1 ≠ p.2} → ℝ) → Prop} (hp : MeasurableSet {x | p x})
    (hH : ∀ [MeasurableSpace (Lp ℝ 2 (volume : Measure I))]
      [BorelSpace (Lp ℝ 2 (volume : Measure I))] [SecondCountableTopology
        (Lp ℝ 2 (volume : Measure I))] (G : Kernel I (Lp ℝ 2 (volume : Measure I)))
      [IsMarkovKernel G] (Λ : Measure (ℕ → ℕ → ℝ)),
      Λ = ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ => G w).map
        (fun x l l' => ⟪x l, x l'⟫) → GhirlandaGuerra Λ →
      (∀ᵐ w, ∀ᵐ x ∂G w, ‖x‖ ^ 2 ≤ C) → ∀ᵐ R ∂Λ, p fun q => R q.val.1 q.val.2) :
    ∀ᵐ R ∂μ, p fun q => R q.val.1 q.val.2 := by
  borelize ↥(Lp ℝ 2 (volume : Measure I))
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨G, hG, hGC, hoff⟩ := exists_kernel_map_inner_offDiag_eq
    (LinearIsometry.id : Lp ℝ 2 (volume : Measure I) →ₗᵢ[ℝ] _) hexch hpsd hC
  have hoffm : Measurable fun (R : ℕ → ℕ → ℝ) (p : {p : ℕ × ℕ // p.1 ≠ p.2}) =>
      R p.val.1 p.val.2 := by
    fun_prop
  have h1 := (ae_map_iff hoffm.aemeasurable hp).2
    (hH G _ rfl (h.congr_offDiag hoff.symm) hGC)
  rw [hoff] at h1
  exact (ae_map_iff hoffm.aemeasurable hp).1 h1

/-- **Theorem 2.14 (Panchenko) for exchangeable arrays.**  Let `μ` be the law of an exchangeable
positive semidefinite array whose diagonal is bounded above.  If `μ` satisfies the Ghirlanda–Guerra
identities, then the array is almost surely ultrametric. -/
theorem GhirlandaGuerra.ae_min_le_of_exchangeable (h : GhirlandaGuerra μ)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun R l l' => R (e l) (e l')) = μ)
    (hpsd : ∀ᵐ R ∂μ, (Matrix.of R).PosSemidef) {C : ℝ} (hC : ∀ᵐ R ∂μ, R 0 0 ≤ C) :
    ∀ᵐ R ∂μ, ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂ := by
  refine h.ae_offDiag_of_forall_kernel hexch hpsd hC (p := fun x => ∀ l₁ l₂ l₃, ∀ (h12 : l₁ ≠ l₂)
    (h13 : l₁ ≠ l₃) (h23 : l₂ ≠ l₃), min (x ⟨(l₁, l₃), h13⟩) (x ⟨(l₂, l₃), h23⟩) ≤
      x ⟨(l₁, l₂), h12⟩) ?_ fun G _ Λ hΛ hGG hGC => ?_
  · simp only [Set.ofPred_forall]
    exact .iInter fun _ => .iInter fun _ => .iInter fun _ => .iInter fun _ => .iInter fun _ =>
      .iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)
  · exact hGG.ae_min_inner_le G.measurable hΛ
      (hGC.mono fun w hw => hw.mono fun x hx => Real.le_sqrt_of_sq_le hx)

/-- **Talagrand's positivity principle for exchangeable arrays** (Panchenko, Theorem 2.16).  In the
situation of `GhirlandaGuerra.ae_min_le_of_exchangeable` the entries off the diagonal are almost
surely in `[0, C]`. -/
theorem GhirlandaGuerra.ae_mem_Icc_of_exchangeable (h : GhirlandaGuerra μ)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun R l l' => R (e l) (e l')) = μ)
    (hpsd : ∀ᵐ R ∂μ, (Matrix.of R).PosSemidef) {C : ℝ} (hC : ∀ᵐ R ∂μ, R 0 0 ≤ C) :
    ∀ᵐ R ∂μ, R 0 1 ∈ Set.Icc 0 C := by
  have hm : Measurable fun x : {p : ℕ × ℕ // p.1 ≠ p.2} → ℝ => x ⟨(0, 1), zero_ne_one⟩ := by
    fun_prop
  refine h.ae_offDiag_of_forall_kernel hexch hpsd hC
    (p := fun x => x ⟨(0, 1), zero_ne_one⟩ ∈ Set.Icc 0 C) (hm measurableSet_Icc)
      fun G _ Λ hΛ hGG hGC => ?_
  refine (ae_apply_zero_one_mem_iff (K := fun x y => ⟪x, y⟫) G.measurable (by fun_prop) hΛ
    measurableSet_Icc).2 ?_
  filter_upwards [hGG.ae_ae_ae_inner_nonneg G.measurable hΛ
    (hGC.mono fun w hw => hw.mono fun x hx => Real.le_sqrt_of_sq_le hx), hGC] with w h1 h2
  filter_upwards [h1, h2] with x hx hx'
  filter_upwards [hx, h2] with y hy hy'
  exact ⟨hy, by linarith [real_inner_le_norm x y, two_mul_le_add_sq ‖x‖ ‖y‖]⟩

/-- **Theorem 2.13 (Panchenko) for exchangeable arrays.**  The law of an exchangeable positive
semidefinite array with constant diagonal `q` that satisfies the Ghirlanda–Guerra identities is
determined by `q` and by the law of `R 0 1`. -/
theorem GhirlandaGuerra.eq_of_exchangeable (hμ : GhirlandaGuerra μ) (hν : GhirlandaGuerra ν)
    (heμ : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun R l l' => R (e l) (e l')) = μ)
    (heν : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → ν.map (fun R l l' => R (e l) (e l')) = ν)
    (hpμ : ∀ᵐ R ∂μ, (Matrix.of R).PosSemidef) (hpν : ∀ᵐ R ∂ν, (Matrix.of R).PosSemidef) {q : ℝ}
    (hqμ : ∀ᵐ R ∂μ, ∀ l, R l l = q) (hqν : ∀ᵐ R ∂ν, ∀ l, R l l = q)
    (h01 : μ.map (fun R => R 0 1) = ν.map fun R => R 0 1) : μ = ν := by
  have hs : ∀ {ρ : Measure (ℕ → ℕ → ℝ)}, (∀ᵐ R ∂ρ, (Matrix.of R).PosSemidef) →
      ∀ᵐ R ∂ρ, ∀ l l', R l l' = R l' l := fun h => h.mono fun R hR l l' => by
    simpa using hR.isHermitian.apply l' l
  have hoff := hμ.map_offDiag_eq hν heμ heν (hs hpμ) (hs hpν)
    (hμ.ae_min_le_of_exchangeable heμ hpμ (hqμ.mono fun R hR => (hR 0).le))
    (hν.ae_min_le_of_exchangeable heν hpν (hqν.mono fun R hR => (hR 0).le)) h01
  rw [← map_offDiag_map_eq_of_ae_apply_self_eq hqμ, hoff,
    map_offDiag_map_eq_of_ae_apply_self_eq hqν]

end Exchangeable

end ProbabilityTheory
