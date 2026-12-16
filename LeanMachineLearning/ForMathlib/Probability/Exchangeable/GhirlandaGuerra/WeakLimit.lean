/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.Elliptope
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.DovbyshSudakov.DovbyshSudakovMeasure
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.OverlapLawUniqueness
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GramArrayLaw
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Weak limits of laws that satisfy the Ghirlanda–Guerra identities

## Main declarations

* `ProbabilityTheory.GhirlandaGuerra.of_tendsto`: the identities hold for weak limits.
* `ProbabilityTheory.GhirlandaGuerra.congr_offDiag`: they only depend on the entries off the
  diagonal.
* `ProbabilityTheory.GhirlandaGuerra.ae_min_le_of_exchangeable`,
  `ProbabilityTheory.GhirlandaGuerra.eq_of_exchangeable`: Theorems 2.14 and 2.13 for exchangeable
  positive semidefinite arrays, without a random measure in the statement.
* `ProbabilityTheory.exists_tendsto_ghirlandaGuerra`: if the laws of `R 0 1` converge, then so do
  the laws of the arrays (Remark 2.1).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.4, Theorem 2.17 and
  Remark 2.1.
-/

@[expose] public section

open MeasureTheory Function Finset Filter Topology BoundedContinuousFunction
open scoped ENNReal RealInnerProductSpace unitInterval

namespace ProbabilityTheory

section Limit

variable {E ι : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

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
    (hμν : μ.map (fun R (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.1.1 p.1.2) =
      ν.map fun R (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.1.1 p.1.2) : GhirlandaGuerra ν := by
  have hoff : Measurable fun (R : ℕ → ℕ → E) (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.1.1 p.1.2 := by
    fun_prop
  -- every function of the entries off the diagonal has the same law
  have key : ∀ {F : Type u} [MeasurableSpace F] {g : ({p : ℕ × ℕ // p.1 ≠ p.2} → E) → F},
      Measurable g → μ.map (fun R => g fun p => R p.1.1 p.1.2) =
        ν.map fun R => g fun p => R p.1.1 p.1.2 := fun {F _ g} hg => by
    have := congrArg (Measure.map g) hμν
    rwa [Measure.map_map hg hoff, Measure.map_map hg hoff] at this
  intro n j
  have hne : ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2}, (p.1.1 : ℕ) ≠ p.1.2 := fun p h =>
    p.2 (Fin.ext h)
  have h1 := key (F := ({p : Fin n × Fin n // p.1 ≠ p.2} → E) × E)
    (g := fun x => ((fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => x ⟨(p.1.1, p.1.2), hne p⟩),
      x ⟨(j, n), j.2.ne⟩)) (by fun_prop)
  have h2 := key (F := {p : Fin n × Fin n // p.1 ≠ p.2} → E)
    (g := fun x => (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => x ⟨(p.1.1, p.1.2), hne p⟩))
    (by fun_prop)
  have h3 := key (F := E) (g := fun x => x ⟨(0, 1), zero_ne_one⟩) (by fun_prop)
  have h4 : ∀ l ∈ univ.erase j, μ.map (fun R => (offDiag[n, R], R j l)) =
      ν.map fun R => (offDiag[n, R], R j l) := fun l hl =>
    key (F := ({p : Fin n × Fin n // p.1 ≠ p.2} → E) × E)
      (g := fun x => ((fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => x ⟨(p.1.1, p.1.2), hne p⟩),
        x ⟨(j, l), fun h => ne_of_mem_erase hl (Fin.ext h.symm)⟩))
      (by fun_prop)
  have := h n j
  rw [sum_congr rfl h4] at this
  dsimp only at h1 h2 h3
  rwa [h1, h2, h3] at this

end OffDiagonal

section Exchangeable

variable {μ ν : Measure (ℕ → ℕ → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Theorem 2.14 (Panchenko) for exchangeable arrays.**  Let `μ` be the law of an exchangeable
positive semidefinite array whose diagonal is bounded above.  If `μ` satisfies the Ghirlanda–Guerra
identities, then the array is almost surely ultrametric.  By the Dovbysh–Sudakov theorem the entries
off the diagonal are the scalar products of a sample from a random measure on a Hilbert space. -/
theorem GhirlandaGuerra.ae_min_le_of_exchangeable (h : GhirlandaGuerra μ)
    (hexch : ∀ e : Equiv.Perm ℕ, {l | e l ≠ l}.Finite → μ.map (fun R l l' => R (e l) (e l')) = μ)
    (hpsd : ∀ᵐ R ∂μ, (Matrix.of R).PosSemidef) {C : ℝ} (hC : ∀ᵐ R ∂μ, R 0 0 ≤ C) :
    ∀ᵐ R ∂μ, ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂ := by
  borelize ↥(Lp ℝ 2 (volume : Measure I))
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨η, hη, ha, hηB, hid⟩ := exists_dovbysh_sudakov_measure_of_diag (P := μ)
    LinearIsometry.id (R := id) (fun l l' => by fun_prop)
    (fun J => hpsd.mono fun R hR => hR.submatrix Subtype.val)
    (fun e he => MeasurePreserving.identDistrib ⟨by fun_prop, hexch e he⟩)
    measurableSet_Iic hC
  have hmap := hid.map_eq
  rw [show id = fun R : ℕ → ℕ → ℝ => R from rfl, Measure.map_id'] at hmap
  -- the random measure on the Hilbert space
  let K : Lp ℝ 2 (volume : Measure I) × ℝ → Lp ℝ 2 (volume : Measure I) × ℝ → ℝ :=
    fun x y => ⟪x.1, y.1⟫
  have hK : Measurable (uncurry K) := by fun_prop
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ((volume : Measure I).bind fun w => Measure.infinitePi fun _ : ℕ =>
    η w).map fun x l l' => K (x l) (x l') := ⟨_, rfl⟩
  have hoff : Measurable fun (R : ℕ → ℕ → ℝ) (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.1.1 p.1.2 := by
    fun_prop
  have hoffΛ : μ.map (fun R (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.1.1 p.1.2) =
      Λ.map fun R (p : {p : ℕ × ℕ // p.1 ≠ p.2}) => R p.1.1 p.1.2 := by
    rw [hmap, hΛ, Measure.map_map hoff measurable_gramArray,
      Measure.map_map hoff (measurable_array_of_uncurry hK)]
    congr 1
    funext x p
    simp [K, p.2]
  have hu := (h.congr_offDiag hoffΛ).ae_min_le η.measurable hK
    (fun k x => Matrix.posSemidef_gram ℝ fun i => (x i).1) hΛ (C := C) (by
      filter_upwards [hηB] with w hw
      filter_upwards [hw, ha w] with q hq hq'
      have : ‖q.1‖ ^ 2 + q.2 ≤ C := hq
      simp only [K, real_inner_self_eq_norm_sq]
      linarith)
  -- transfer the inequality
  let U : Set ({p : ℕ × ℕ // p.1 ≠ p.2} → ℝ) := {x | ∀ l₁ l₂ l₃, ∀ (h12 : l₁ ≠ l₂) (h13 : l₁ ≠ l₃)
    (h23 : l₂ ≠ l₃), min (x ⟨(l₁, l₃), h13⟩) (x ⟨(l₂, l₃), h23⟩) ≤ x ⟨(l₁, l₂), h12⟩}
  have hU : MeasurableSet U := by
    simp only [U, Set.ofPred_forall]
    exact .iInter fun _ => .iInter fun _ => .iInter fun _ => .iInter fun _ => .iInter fun _ =>
      .iInter fun _ => measurableSet_le (by fun_prop) (by fun_prop)
  have h1 := (ae_map_iff hoff.aemeasurable (p := (· ∈ U)) hU).2 (show ∀ᵐ R ∂Λ,
    (fun p : {p : ℕ × ℕ // p.1 ≠ p.2} => R p.1.1 p.1.2) ∈ U from hu)
  rw [← hoffΛ] at h1
  exact (ae_map_iff hoff.aemeasurable (p := (· ∈ U)) hU).1 h1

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

section Compactness

/-- **Convergence of the array from convergence of one overlap** (Panchenko, Remark 2.1).  Let `Γ n`
be laws of exchangeable positive semidefinite arrays with constant diagonal `q` that satisfy the
Ghirlanda–Guerra identities.  If the laws of `R 0 1` converge weakly to `ζ`, then the laws `Γ n`
converge weakly, and the limit has the same properties and gives `R 0 1` the law `ζ`. -/
theorem exists_tendsto_ghirlandaGuerra {Γ : ℕ → ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hGG : ∀ n, GhirlandaGuerra (Γ n : Measure (ℕ → ℕ → ℝ)))
    (hexch : ∀ (n : ℕ) (e : Equiv.Perm ℕ), {l | e l ≠ l}.Finite →
      (Γ n : Measure (ℕ → ℕ → ℝ)).map (fun R l l' => R (e l) (e l')) = Γ n)
    (hpsd : ∀ n, ∀ᵐ R ∂(Γ n : Measure (ℕ → ℕ → ℝ)), (Matrix.of R).PosSemidef) {q : ℝ}
    (hdiag : ∀ n, ∀ᵐ R ∂(Γ n : Measure (ℕ → ℕ → ℝ)), ∀ l, R l l = q) {ζ : ProbabilityMeasure ℝ}
    (hζ : Tendsto (fun n => (Γ n).map fun R => R 0 1) atTop (𝓝 ζ)) :
    ∃ Γ' : ProbabilityMeasure (ℕ → ℕ → ℝ), Tendsto Γ atTop (𝓝 Γ') ∧
      GhirlandaGuerra (Γ' : Measure (ℕ → ℕ → ℝ)) ∧
      (∀ e : ℕ → ℕ, Injective e →
        (Γ' : Measure (ℕ → ℕ → ℝ)).map (fun R l l' => R (e l) (e l')) = Γ') ∧
      (∀ᵐ R ∂(Γ' : Measure (ℕ → ℕ → ℝ)), (Matrix.of R).PosSemidef) ∧
      (∀ᵐ R ∂(Γ' : Measure (ℕ → ℕ → ℝ)), ∀ l, R l l = q) ∧
      (Γ' : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) = ζ := by
  -- every subsequence has a further subsequence with a limit that has the listed properties
  have key : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ (φ : ℕ → ℕ) (ν : ProbabilityMeasure (ℕ → ℕ → ℝ)),
      StrictMono φ ∧ Tendsto (Γ ∘ ψ ∘ φ) atTop (𝓝 ν) ∧
      GhirlandaGuerra (ν : Measure (ℕ → ℕ → ℝ)) ∧ (∀ e : ℕ → ℕ, Injective e →
        (ν : Measure (ℕ → ℕ → ℝ)).map (fun R l l' => R (e l) (e l')) = ν) ∧
      (∀ᵐ R ∂(ν : Measure (ℕ → ℕ → ℝ)), (Matrix.of R).PosSemidef) ∧
      (∀ᵐ R ∂(ν : Measure (ℕ → ℕ → ℝ)), ∀ l, R l l = q) ∧
      (ν : Measure (ℕ → ℕ → ℝ)).map (fun R => R 0 1) = ζ := fun ψ hψ => by
    obtain ⟨φ, ν, hφ, hlim, hK, he⟩ := exists_tendsto_exchangeable_arrays
      (K := {A : ℕ → ℕ → ℝ | (Matrix.of A).PosSemidef ∧ ∀ l, A l l ∈ ({q} : Set ℝ)})
      (Matrix.isCompact_setOf_posSemidef_diag_mem (𝕜 := ℝ) (B := fun _ : ℕ => {q}) fun _ =>
        isCompact_singleton) (Γ ∘ ψ) (fun n => (hpsd (ψ n)).and (hdiag (ψ n)))
      (fun n => hexch (ψ n))
    refine ⟨φ, ν, hφ, hlim, .of_tendsto (fun n => hGG (ψ (φ n))) hlim, he,
      hK.mono fun R hR => hR.1, hK.mono fun R hR => hR.2, ?_⟩
    have h1 := ((ProbabilityMeasure.continuous_map (f := fun R : ℕ → ℕ → ℝ => R 0 1)
      (by fun_prop)).tendsto ν).comp hlim
    exact congrArg ProbabilityMeasure.toMeasure
      (tendsto_nhds_unique h1 (hζ.comp (hψ.comp hφ).tendsto_atTop))
  obtain ⟨φ, ν, -, -, h1, h2, h3, h4, h5⟩ := key id strictMono_id
  refine ⟨ν, tendsto_of_subseq_tendsto fun ns hns => ?_, h1, h2, h3, h4, h5⟩
  obtain ⟨ψ, hψ, hψ'⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ', ν', -, hlim, h1', h2', h3', h4', h5'⟩ := key _ hψ'
  have : ν' = ν := ProbabilityMeasure.toMeasure_injective (h1'.eq_of_exchangeable h1
    (fun e _ => h2' e e.injective) (fun e _ => h2 e e.injective) h3' h3 h4' h4 (h5'.trans h5.symm))
  exact ⟨ψ ∘ φ', this ▸ hlim⟩

end Compactness

end ProbabilityTheory
