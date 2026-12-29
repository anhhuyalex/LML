/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Topology.ContinuousMap.DenseSpanPow
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.Algebra.Order.BigOperators.MonomialBound
import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfDenseSpan
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfMomentsSeparating
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
public import Mathlib.Topology.ContinuousMap.Polynomial
import TauCeti.Probability.Moments.CompactDeterminacy
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The Ghirlanda–Guerra identities from moments

For arrays with bounded entries in `ι → ℝ` (for any finite type `ι`), the identities follow from
their special case for monomials: a finite measure on a bounded subset of `ℝ^A` is determined by
its moments. This is the form in which the identities come out of a perturbation of a Hamiltonian,
where they first hold up to an error that vanishes in the limit.

## Main declarations

* `ProbabilityTheory.ghirlandaGuerra_pi_of_integral_prod_pow_mul_pow`,
  `ProbabilityTheory.ghirlandaGuerra_pi_of_tendsto`: monomial criterion and weak-limit passage
  for arrays with entries in `ι → ℝ` (`Fintype ι`).
* `ProbabilityTheory.ghirlandaGuerra_of_integral_prod_pow_mul_pow`,
  `ProbabilityTheory.ghirlandaGuerra_of_tendsto`: the scalar case (`ℝ`), derived from the `ι → ℝ`
  version with `ι = Unit`.
* `ProbabilityTheory.exists_continuousLinearMap_eq_ghirlandaGuerra_defect`: for a monomial in the
  other entries, the difference of the two sides of the identity is a bounded linear function of the
  continuous function of the last entry.
* `ProbabilityTheory.ghirlandaGuerra_of_dense_span_pow`: for the last entry it is enough to take
  powers `x ^ p` with a dense span, as in the condition (G) of the book.
* `ProbabilityTheory.ghirlandaGuerra_prod_of_integral_prod_pow_mul_pow`,
  `ProbabilityTheory.ghirlandaGuerra_prod_of_tendsto`: the pair case (`ℝ × ℝ`), derived from the
  `ι → ℝ` version with `ι = Bool`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.2, 3.6 and 3.7.
-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

open Set (Icc projIcc projIcc_of_mem image)

/-- A monomial is integrable with respect to a finite measure carried by a bounded set. -/
private theorem integrable_prod_pow_mul_prod_pow {κ ι : Type*} [Fintype κ] [Fintype ι]
    {ρ : Measure ((κ → ι → ℝ) × (ι → ℝ))} [IsFiniteMeasure ρ] {K : ℝ}
    (hρ : ∀ᵐ x ∂ρ, (∀ q c, |x.1 q c| ≤ K) ∧ ∀ c, |x.2 c| ≤ K) (m : κ → ι → ℕ) (p : ι → ℕ) :
    Integrable (fun x => (∏ q, ∏ c, x.1 q c ^ m q c) * ∏ c, x.2 c ^ p c) ρ := by
  refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop))
    ((∏ q, ∏ c, K ^ m q c) * ∏ c, K ^ p c) (hρ.mono fun x hx => ?_)
  rw [Real.norm_eq_abs]
  refine abs_mul_le_mul_of_abs_le ?_ ?_
  · simp only [abs_prod, abs_pow]
    exact Finset.prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => by positivity) fun q _ =>
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun c _ =>
        pow_le_pow_left₀ (abs_nonneg _) (hx.1 q c) _
  · simp only [abs_prod, abs_pow]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun c _ =>
      pow_le_pow_left₀ (abs_nonneg _) (hx.2 c) _

/-- Two finite measures on `(κ → ι → ℝ) × (ι → ℝ)` that are carried by bounded sets and have the
same mixed moments are equal. -/
private theorem ext_of_integral_prod_pow_mul_prod_pow_eq {κ ι : Type*} [Fintype κ] [Fintype ι]
    {M M' : Measure ((κ → ι → ℝ) × (ι → ℝ))} [IsFiniteMeasure M] [IsFiniteMeasure M'] {K : ℝ}
    (hM : ∀ᵐ x ∂M, (∀ q c, |x.1 q c| ≤ K) ∧ ∀ c, |x.2 c| ≤ K)
    (hM' : ∀ᵐ x ∂M', (∀ q c, |x.1 q c| ≤ K) ∧ ∀ c, |x.2 c| ≤ K)
    (h : ∀ (m : κ → ι → ℕ) (p : ι → ℕ), ∫ x, (∏ q, ∏ c, x.1 q c ^ m q c) * ∏ c, x.2 c ^ p c ∂M =
      ∫ x, (∏ q, ∏ c, x.1 q c ^ m q c) * ∏ c, x.2 c ^ p c ∂M') : M = M' := by
  let e : (κ → ι → ℝ) × (ι → ℝ) → κ × ι ⊕ ι → ℝ := fun x => Sum.elim (fun a => x.1 a.1 a.2) x.2
  have he : Measurable e := measurable_pi_iff.2 fun a => by
    cases a <;> simp only [e, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  let d : (κ × ι ⊕ ι → ℝ) → (κ → ι → ℝ) × (ι → ℝ) :=
    fun y => (fun q c => y (.inl (q, c)), fun c => y (.inr c))
  have hd : Measurable d := by fun_prop
  have hB : MeasurableSet {y : κ × ι ⊕ ι → ℝ | ∀ a, |y a| ≤ K} := by
    rw [Set.ofPred_forall]
    exact .iInter fun a => measurableSet_le (by fun_prop) measurable_const
  have hae {ρ : Measure ((κ → ι → ℝ) × (ι → ℝ))}
      (hρ : ∀ᵐ x ∂ρ, (∀ q c, |x.1 q c| ≤ K) ∧ ∀ c, |x.2 c| ≤ K) :
      ρ.map e (Set.univ.pi fun _ => Set.Icc (-K) K)ᶜ = 0 := by
    have h : ∀ᵐ y ∂ρ.map e, ∀ a, |y a| ≤ K := (ae_map_iff he.aemeasurable hB).2 <|
      hρ.mono fun x hx a => by
        cases a with
        | inl a => exact hx.1 a.1 a.2
        | inr c => exact hx.2 c
    exact mem_ae_iff.1 (h.mono fun y hy a _ => abs_le.1 (hy a))
  have key := TauCeti.Measure.ext_of_forall_integral_monomial_eq_of_support
    (isCompact_univ_pi fun _ => isCompact_Icc) (hae hM) (hae hM') fun m => by
    rw [integral_map he.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_map he.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    simpa only [Fintype.prod_sum_type, Fintype.prod_prod_type, e, Sum.elim_inl, Sum.elim_inr] using
      h (fun q c => m (.inl (q, c))) fun c => m (.inr c)
  have := congrArg (Measure.map d) key
  rwa [Measure.map_map hd he, Measure.map_map hd he, show d ∘ e = id from rfl, Measure.map_id,
    Measure.map_id] at this

/-- **The Ghirlanda–Guerra identities for monomials on `ι → ℝ` suffice.** If the entries off the
diagonal of an array in `ι → ℝ` (with `Fintype ι`) are almost surely bounded by `K` in every
coordinate, it is enough to know the identities for monomials in the off-diagonal entries and for
`ψ(x) = ∏ c, x c ^ p c` with `∑ c, p c ≠ 0`. -/
theorem ghirlandaGuerra_pi_of_integral_prod_pow_mul_pow {ι : Type*} [Fintype ι]
    {μ : Measure (ℕ → ℕ → ι → ℝ)} [IsProbabilityMeasure μ] {K : ℝ}
    (hK : ∀ l l', l ≠ l' → ∀ᵐ B ∂μ, ∀ c, |B l l' c| ≤ K)
    (h : ∀ (n : ℕ) (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ι → ℕ) (p : ι → ℕ),
      ∑ c, p c ≠ 0 →
      (n : ℝ) * ∫ B, (∏ q, ∏ c, offDiag[n, B] q c ^ m q c) * (∏ c, B j n c ^ p c) ∂μ =
        (∫ B, ∏ q, ∏ c, offDiag[n, B] q c ^ m q c ∂μ) * (∫ B, ∏ c, B 0 1 c ^ p c ∂μ) +
        ∑ l ∈ univ.erase j,
          ∫ B, (∏ q, ∏ c, offDiag[n, B] q c ^ m q c) * (∏ c, B j l c ^ p c) ∂μ) :
    GhirlandaGuerra μ := by
  intro n j
  have hoff : ∀ᵐ B ∂μ, ∀ (q : {p : Fin n × Fin n // p.1 ≠ p.2}) (c : ι),
      |(offDiag[n, B] q) c| ≤ K :=
    ae_all_iff.2 fun q => hK _ _ fun hq => q.property (Fin.ext hq)
  let S : Set (({p : Fin n × Fin n // p.1 ≠ p.2} → ι → ℝ) × (ι → ℝ)) :=
    {x | (∀ q c, |x.1 q c| ≤ K) ∧ ∀ c, |x.2 c| ≤ K}
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    refine .inter ?_ ?_
    · exact .iInter fun q => .iInter fun c => measurableSet_le (by fun_prop) measurable_const
    · exact .iInter fun c => measurableSet_le (by fun_prop) measurable_const
  have hjoint (l : ℕ) (hl : (j : ℕ) ≠ l) : ∀ᵐ x ∂μ.map fun B => (offDiag[n, B], B j l), x ∈ S :=
    (ae_map_iff (Measurable.aemeasurable (by fun_prop)) hS).2 (hoff.and (hK j l hl))
  have hprod : ∀ᵐ x ∂(μ.map fun B => offDiag[n, B]).prod (μ.map fun B => B 0 1), x ∈ S := by
    rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    exact (ae_map_iff (Measurable.aemeasurable (by fun_prop)) hS).2
      ((Measure.quasiMeasurePreserving_fst.ae hoff).and
        (Measure.quasiMeasurePreserving_snd.ae (hK 0 1 zero_ne_one)))
  have hne : ∀ l ∈ univ.erase j, (j : ℕ) ≠ l := fun l hl hjl =>
    ne_of_mem_erase hl (Fin.ext hjl.symm)
  have hsum : ∀ᵐ x ∂∑ l ∈ univ.erase j, μ.map fun B => (offDiag[n, B], B j l), x ∈ S :=
    ae_finsetSum_measure_iff.2 fun l hl => hjoint l (hne l hl)
  have hfin : IsFiniteMeasure ((n : ℝ≥0∞) • μ.map fun B => (offDiag[n, B], B j n)) :=
    Measure.smul_finite _ (ENNReal.natCast_ne_top n)
  refine ext_of_integral_prod_pow_mul_prod_pow_eq (Measure.ae_smul_measure (hjoint n j.isLt.ne) _)
    (ae_add_measure_iff.2 ⟨hprod, hsum⟩) fun m p => ?_
  have hmap (l : ℕ) := integral_map (μ := μ) (φ := fun B => (offDiag[n, B], B j l))
    (f := fun x => (∏ q, ∏ c, x.1 q c ^ m q c) * ∏ c, x.2 c ^ p c)
    (Measurable.aemeasurable (by fun_prop)) (Measurable.aestronglyMeasurable (by fun_prop))
  have hsum' := (integral_finsetSum_measure (s := univ.erase j) fun l hl =>
    integrable_prod_pow_mul_prod_pow (hjoint l (hne l hl)) m p).trans
      (sum_congr rfl fun l _ => hmap l)
  have hprod' := integral_prod_mul (μ := μ.map fun B => offDiag[n, B]) (ν := μ.map fun B => B 0 1)
    (fun x : {p : Fin n × Fin n // p.1 ≠ p.2} → ι → ℝ => ∏ q, ∏ c, x q c ^ m q c)
    (fun y : ι → ℝ => ∏ c, y c ^ p c)
  rw [integral_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop))] at hprod'
  rw [integral_add_measure (integrable_prod_pow_mul_prod_pow hprod m p)
    (integrable_prod_pow_mul_prod_pow hsum m p), hsum', hprod']
  simp only [integral_smul_measure, hmap, ENNReal.toReal_natCast, smul_eq_mul]
  rcases eq_or_ne (∑ c, p c) 0 with h0 | h0
  · have h0c (c : ι) : p c = 0 := Finset.sum_eq_zero_iff.1 h0 c (mem_univ c)
    simp only [h0c, pow_zero, prod_const_one, mul_one, integral_const, probReal_univ,
      smul_eq_mul, sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (Nat.one_le_of_lt j.isLt), Nat.cast_one]
    ring
  · exact h n j m p h0

/-- **An asymptotic identity for one monomial on `ι → ℝ` is exact in the limit.** -/
theorem integral_pi_prod_pow_mul_pow_eq_of_tendsto {ι κ : Type*} [Fintype κ] {l : Filter ι}
    [l.NeBot] {μ : ι → ProbabilityMeasure (ℕ → ℕ → κ → ℝ)}
    {ν : ProbabilityMeasure (ℕ → ℕ → κ → ℝ)} (hl : Tendsto μ l (𝓝 ν)) {K : ℝ}
    (hK : ∀ᶠ i in l, ∀ k k', k ≠ k' → ∀ᵐ B ∂(μ i).toMeasure, ∀ c, |B k k' c| ≤ K)
    {n : ℕ} (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → κ → ℕ) (p : κ → ℕ)
    (h : Tendsto (fun i =>
      (n : ℝ) * ∫ B, (∏ q, ∏ c, offDiag[n, B] q c ^ m q c) *
          (∏ c, B j n c ^ p c) ∂(μ i).toMeasure -
        ((∫ B, ∏ q, ∏ c, offDiag[n, B] q c ^ m q c ∂(μ i).toMeasure) *
          (∫ B, ∏ c, B 0 1 c ^ p c ∂(μ i).toMeasure) +
        ∑ k ∈ univ.erase j,
          ∫ B, (∏ q, ∏ c, offDiag[n, B] q c ^ m q c) *
            (∏ c, B j k c ^ p c) ∂(μ i).toMeasure)) l (𝓝 0)) :
    (n : ℝ) * ∫ B, (∏ q, ∏ c, offDiag[n, B] q c ^ m q c) *
        (∏ c, B j n c ^ p c) ∂ν.toMeasure =
      (∫ B, ∏ q, ∏ c, offDiag[n, B] q c ^ m q c ∂ν.toMeasure) *
        (∫ B, ∏ c, B 0 1 c ^ p c ∂ν.toMeasure) +
      ∑ k ∈ univ.erase j,
        ∫ B, (∏ q, ∏ c, offDiag[n, B] q c ^ m q c) * (∏ c, B j k c ^ p c) ∂ν.toMeasure := by
  have hoff : ∀ᶠ i in l, ∀ᵐ B ∂(μ i).toMeasure,
      |∏ q : {p : Fin n × Fin n // p.1 ≠ p.2}, ∏ c, (offDiag[n, B] q) c ^ m q c| ≤
        ∏ q, ∏ c, K ^ m q c :=
    hK.mono fun i hK => by
      filter_upwards [ae_all_iff.2 fun q : {p : Fin n × Fin n // p.1 ≠ p.2} =>
        hK q.val.1 q.val.2 fun hq => q.property (Fin.ext hq)] with B hB
      rw [abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun q _ => by
        rw [abs_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun c _ => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB q c) _
  have hpow : ∀ᶠ i in l, ∀ k k', k ≠ k' →
      ∀ᵐ B ∂(μ i).toMeasure, |∏ c, B k k' c ^ p c| ≤ ∏ c, K ^ p c :=
    hK.mono fun i hK k k' hk => (hK k k' hk).mono fun B hB => by
      rw [abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun c _ => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB c) _
  have hmul : ∀ k k' : ℕ, k ≠ k' →
      Tendsto (fun i =>
        ∫ B, (∏ q, ∏ c, offDiag[n, B] q c ^ m q c) * (∏ c, B k k' c ^ p c) ∂(μ i).toMeasure) l
        (𝓝 (∫ B, (∏ q, ∏ c, offDiag[n, B] q c ^ m q c) * (∏ c, B k k' c ^ p c) ∂ν.toMeasure)) :=
    fun k k' hk =>
    (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl
      (K := (∏ q, ∏ c, K ^ m q c) * (∏ c, K ^ p c)) (by fun_prop) (by
        filter_upwards [hoff, hpow] with i hoff hpow
        filter_upwards [hoff, hpow k k' hk] with B h1 h2
        exact abs_mul_le_mul_of_abs_le h1 h2)).2
  have h1 := (hmul j n j.isLt.ne).const_mul (n : ℝ)
  have h2 := (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl (by fun_prop) hoff).2.mul
    (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl (by fun_prop)
      (hpow.mono fun i h => h 0 1 zero_ne_one)).2
  have h3 := tendsto_finsetSum (univ.erase j) fun k hk => hmul j k fun hjk =>
    ne_of_mem_erase hk (Fin.ext hjk.symm)
  exact sub_eq_zero.1 (tendsto_nhds_unique (h1.sub (h2.add h3)) h)

/-- **Asymptotic Ghirlanda–Guerra identities on `ι → ℝ` are exact in the limit.** -/
theorem ghirlandaGuerra_pi_of_tendsto {ι κ : Type*} [Fintype κ] {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure (ℕ → ℕ → κ → ℝ)} {ν : ProbabilityMeasure (ℕ → ℕ → κ → ℝ)}
    (hl : Tendsto μ l (𝓝 ν)) {K : ℝ}
    (hK : ∀ᶠ i in l, ∀ k k', k ≠ k' → ∀ᵐ B ∂(μ i).toMeasure, ∀ c, |B k k' c| ≤ K)
    (h : ∀ (n : ℕ) (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → κ → ℕ) (p : κ → ℕ),
      0 < ∑ c, p c →
      Tendsto (fun i =>
        (n : ℝ) * ∫ B, (∏ q, ∏ c, offDiag[n, B] q c ^ m q c) *
            (∏ c, B j n c ^ p c) ∂(μ i).toMeasure -
          ((∫ B, ∏ q, ∏ c, offDiag[n, B] q c ^ m q c ∂(μ i).toMeasure) *
            (∫ B, ∏ c, B 0 1 c ^ p c ∂(μ i).toMeasure) +
          ∑ k ∈ univ.erase j,
            ∫ B, (∏ q, ∏ c, offDiag[n, B] q c ^ m q c) *
              (∏ c, B j k c ^ p c) ∂(μ i).toMeasure)) l (𝓝 0)) :
    GhirlandaGuerra (ν : Measure (ℕ → ℕ → κ → ℝ)) := by
  have hν : ∀ k k', k ≠ k' → ∀ᵐ B ∂ν.toMeasure, ∀ c, |B k k' c| ≤ K := fun k k' hk =>
    ae_all_iff.2 fun c =>
      (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl
        (g := fun B : ℕ → ℕ → κ → ℝ => B k k' c) (by fun_prop)
        (hK.mono fun i hi => (hi k k' hk).mono fun _ hB => hB c)).1
  exact ghirlandaGuerra_pi_of_integral_prod_pow_mul_pow hν fun n j m p hp =>
    integral_pi_prod_pow_mul_pow_eq_of_tendsto hl hK j m p (h n j m p (Nat.pos_of_ne_zero hp))

/-- **The Ghirlanda–Guerra identities for monomials suffice.** If the entries off the diagonal are
almost surely bounded by `K`, it is enough to know the identities for monomials `f` in the entries
`R l l'`, `l ≠ l' < n`, and for `ψ(x) = x ^ p`, `p ≠ 0`. -/
theorem ghirlandaGuerra_of_integral_prod_pow_mul_pow {μ : Measure (ℕ → ℕ → ℝ)}
    [IsProbabilityMeasure μ] {K : ℝ} (hK : ∀ l l', l ≠ l' → ∀ᵐ R ∂μ, |R l l'| ≤ K)
    (h : ∀ (n : ℕ) (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ), ∀ p ≠ 0,
      (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j n ^ p ∂μ =
        (∫ R, ∏ q, offDiag[n, R] q ^ m q ∂μ) * (∫ R, R 0 1 ^ p ∂μ) +
          ∑ l ∈ univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j l ^ p ∂μ) :
    GhirlandaGuerra μ := by
  let φ : (ℕ → ℕ → ℝ) → (ℕ → ℕ → Unit → ℝ) := fun R l l' _ => R l l'
  have hφ : Measurable φ := by fun_prop
  have hgg : GhirlandaGuerra (μ.map φ) := by
    refine ghirlandaGuerra_pi_of_integral_prod_pow_mul_pow (K := K) ?_ ?_
    · intro l l' hll'
      have hset : MeasurableSet {B : ℕ → ℕ → Unit → ℝ | ∀ c, |B l l' c| ≤ K} := by
        rw [Set.ofPred_forall]
        exact .iInter fun c => measurableSet_le (by fun_prop) measurable_const
      exact (ae_map_iff hφ.aemeasurable hset).2 ((hK l l' hll').mono fun R hR _ => hR)
    · intro n j m p hp
      have hm : ∀ (F : (ℕ → ℕ → Unit → ℝ) → ℝ), Measurable F →
          ∫ B, F B ∂(μ.map φ) = ∫ R, F (φ R) ∂μ := fun F hF =>
        integral_map hφ.aemeasurable hF.aestronglyMeasurable
      have h1 : ∫ B, (∏ q, ∏ c : Unit, offDiag[n, B] q c ^ m q c) * (∏ c : Unit, B j n c ^ p c)
          ∂(μ.map φ) = ∫ R, (∏ q, offDiag[n, R] q ^ m q ()) * R j n ^ p () ∂μ := by
        rw [hm _ (by fun_prop)]; simp [φ]
      have h2 : ∫ B, (∏ q, ∏ c : Unit, offDiag[n, B] q c ^ m q c) ∂(μ.map φ) =
          ∫ R, ∏ q, offDiag[n, R] q ^ m q () ∂μ := by
        rw [hm _ (by fun_prop)]; simp [φ]
      have h3 : ∫ B, (∏ c : Unit, B 0 1 c ^ p c) ∂(μ.map φ) = ∫ R, R 0 1 ^ p () ∂μ := by
        rw [hm _ (by fun_prop)]; simp [φ]
      have h4 : ∀ l : ℕ, ∫ B, (∏ q, ∏ c : Unit, offDiag[n, B] q c ^ m q c) *
            (∏ c : Unit, B j l c ^ p c) ∂(μ.map φ) =
          ∫ R, (∏ q, offDiag[n, R] q ^ m q ()) * R j l ^ p () ∂μ := fun l => by
        rw [hm _ (by fun_prop)]; simp [φ]
      rw [h1, h2, h3]
      simp_rw [h4]
      exact h n j (fun q => m q ()) (p ()) (by simpa using hp)
  have hinv := hgg.map (κ := fun x : Unit → ℝ => x ()) (by fun_prop)
  rwa [Measure.map_map (by fun_prop) hφ, show (fun (B : ℕ → ℕ → Unit → ℝ) l l' => B l l' ()) ∘ φ =
    id from rfl, Measure.map_id] at hinv

/-- **The theorem of Weierstrass for monomials:** the span of the functions `x ^ p`, `p ∈ ℕ`, is
dense in `C([a, b], ℝ)`. -/
theorem _root_.Polynomial.dense_span_range_toContinuousMapOn_X_pow (a b : ℝ) :
    Dense (Submodule.span ℝ (Set.range fun p : ℕ =>
      Polynomial.toContinuousMapOn (Polynomial.X ^ p) (Icc a b)) : Set C(Icc a b, ℝ)) := by
  have h := ContinuousMap.dense_span_range_pow_of_injective
    (f := Polynomial.toContinuousMapOn (Polynomial.X : Polynomial ℝ) (Icc a b)) fun x y hxy =>
      Subtype.ext (by simpa using hxy)
  convert h using 5 with p
  ext x
  simp

/-- The monomials `x ^ p` with `p` in the set `T`, as functions on `[-1, 1]`. -/
scoped notation "monomials[" T "]" =>
  (fun p : ℕ => Polynomial.toContinuousMapOn (Polynomial.X ^ p) (Icc (-1 : ℝ) 1)) '' T

/-- The norm of a combination of functionals of norm at most `1`, as it occurs in the
Ghirlanda–Guerra identities. -/
private theorem norm_smul_sub_smul_add_sum_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {L : ℕ → E →L[ℝ] ℝ} {L₀ : E →L[ℝ] ℝ} {w : ℝ} (hw : |w| ≤ 1)
    (h₀ : ‖L₀‖ ≤ 1) (hL : ∀ k, ‖L k‖ ≤ 1) (j : Fin n) :
    ‖(n : ℝ) • L n - (w • L₀ + ∑ k ∈ univ.erase j, L k)‖ ≤ 2 * n + 1 := by
  have hn : ‖(n : ℝ)‖ = n := Real.norm_natCast n
  have h1 : ‖(n : ℝ) • L n‖ ≤ n := by
    refine (ContinuousLinearMap.opNorm_smul_le (n : ℝ) (L n)).trans ?_
    rw [hn]
    exact mul_le_of_le_one_right n.cast_nonneg (hL n)
  have h2 : ‖w • L₀‖ ≤ 1 := (ContinuousLinearMap.opNorm_smul_le _ _).trans <|
    (mul_le_mul hw h₀ L₀.opNorm_nonneg zero_le_one).trans_eq (one_mul 1)
  have h3 : ‖∑ k ∈ univ.erase j, L k‖ ≤ n := by
    refine (norm_sum_le_of_le (E := E →L[ℝ] ℝ) _ fun (k : Fin n) _ => hL k).trans ?_
    rw [sum_const, nsmul_one]
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
  linarith [norm_sub_le ((n : ℝ) • L n) (w • L₀ + ∑ k ∈ univ.erase j, L k),
    norm_add_le (w • L₀) (∑ k ∈ univ.erase j, L k)]

/-- The value of a function on `[-1, 1]` at an entry of an array, after the projection to the
interval. -/
scoped notation "entry[" ψ ", " x "]" => ψ (projIcc (-1 : ℝ) 1 (by norm_num) x)

/-- For `ψ = x ^ p` the entries in the Ghirlanda–Guerra identities need not be projected to the
interval. -/
private theorem ghirlandaGuerra_defect_X_pow_eq {μ : Measure (ℕ → ℕ → ℝ)}
    (hK : ∀ k k', k ≠ k' → ∀ᵐ R ∂μ, |R k k'| ≤ 1) {n : ℕ} (j : Fin n)
    (w : (ℕ → ℕ → ℝ) → ℝ) (p : ℕ) {ψ : C(Icc (-1 : ℝ) 1, ℝ)}
    (hψ : ψ = Polynomial.toContinuousMapOn (Polynomial.X ^ p) (Icc (-1 : ℝ) 1)) :
    (n : ℝ) * ∫ R, w R * entry[ψ, R j n] ∂μ - ((∫ R, w R ∂μ) * (∫ R, entry[ψ, R 0 1] ∂μ) +
        ∑ k ∈ univ.erase j, ∫ R, w R * entry[ψ, R j k] ∂μ) =
      (n : ℝ) * ∫ R, w R * R j n ^ p ∂μ - ((∫ R, w R ∂μ) * (∫ R, R 0 1 ^ p ∂μ) +
        ∑ k ∈ univ.erase j, ∫ R, w R * R j k ^ p ∂μ) := by
  have hpow {k k' : ℕ} (hk : k ≠ k') : ∀ᵐ R ∂μ, entry[ψ, R k k'] = R k k' ^ p :=
    (hK k k' hk).mono fun R hR => by simp [hψ, projIcc_of_mem _ (abs_le.1 hR)]
  have e (k : ℕ) (hk : (j : ℕ) ≠ k) : ∫ R, w R * entry[ψ, R j k] ∂μ = ∫ R, w R * R j k ^ p ∂μ :=
    integral_congr_ae ((hpow hk).mono fun R hR => congrArg (w R * ·) hR)
  rw [e n j.isLt.ne, integral_congr_ae (hpow zero_ne_one)]
  exact congrArg _ (congrArg _ (sum_congr rfl fun k hk => e k fun hjk =>
    ne_of_mem_erase hk (Fin.ext hjk.symm)))

/-- **The defect in the Ghirlanda–Guerra identities is a bounded linear function.** Let the entries
off the diagonal be almost surely in `[-1, 1]`, and let `f` be a monomial in the entries `R l l'`,
`l ≠ l' < n`. The difference `D ψ` of the two sides of the identity for `f` and a continuous
function `ψ` on `[-1, 1]` is linear in `ψ` and has the norm at most `2 n + 1`. It vanishes for `ψ =
1`. For `ψ = x ^ p` the entries need not be projected to the interval. -/
theorem exists_continuousLinearMap_eq_ghirlandaGuerra_defect {μ : Measure (ℕ → ℕ → ℝ)}
    [IsProbabilityMeasure μ] (hK : ∀ k k', k ≠ k' → ∀ᵐ R ∂μ, |R k k'| ≤ 1) {n : ℕ} (j : Fin n)
    (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ) :
    ∃ D : C(Icc (-1 : ℝ) 1, ℝ) →L[ℝ] ℝ, (∀ ψ, D ψ =
      (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * entry[ψ, R j n] ∂μ -
        ((∫ R, ∏ q, offDiag[n, R] q ^ m q ∂μ) * (∫ R, entry[ψ, R 0 1] ∂μ) +
          ∑ k ∈ univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * entry[ψ, R j k] ∂μ)) ∧
      D 1 = 0 ∧ ‖D‖ ≤ 2 * n + 1 ∧
      ∀ p : ℕ, D (Polynomial.toContinuousMapOn (Polynomial.X ^ p) (Icc (-1 : ℝ) 1)) =
        (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j n ^ p ∂μ -
          ((∫ R, ∏ q, offDiag[n, R] q ^ m q ∂μ) * (∫ R, R 0 1 ^ p ∂μ) +
            ∑ k ∈ univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j k ^ p ∂μ) := by
  have hw1 : ∀ᵐ R ∂μ, |∏ q, offDiag[n, R] q ^ m q| ≤ 1 := by
    filter_upwards [ae_all_iff.2 fun q : {p : Fin n × Fin n // p.1 ≠ p.2} =>
      hK q.val.1 q.val.2 fun hq => q.property (Fin.ext hq)] with R hR
    exact Finset.abs_prod_pow_le_one _ (fun q _ => hR q) _
  have hw : Integrable (fun R => ∏ q, offDiag[n, R] q ^ m q) μ :=
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 hw1
  have hY (k k' : ℕ) : Measurable fun R : ℕ → ℕ → ℝ =>
      projIcc (-1 : ℝ) 1 (by norm_num) (R k k') := continuous_projIcc.measurable.comp (by fun_prop)
  choose L hL hLn using fun k k' => exists_continuousLinearMap_eq_integral_mul_comp hw (hY k k')
  obtain ⟨L₀, hL₀, hL₀n⟩ :=
    exists_continuousLinearMap_eq_integral_mul_comp (integrable_const (μ := μ) 1) (hY 0 1)
  simp only [one_mul, abs_one, integral_const, probReal_univ, one_smul] at hL₀ hL₀n
  have hw2 : ∫ R, |∏ q, offDiag[n, R] q ^ m q| ∂μ ≤ 1 :=
    (integral_mono_ae hw.abs (integrable_const 1) hw1).trans_eq (by simp)
  have hw3 := abs_integral_le_integral_abs.trans hw2
  have hn := norm_smul_sub_smul_add_sum_le hw3 hL₀n (fun k => (hLn j k).trans hw2) j
  have hD (ψ) : ((n : ℝ) • L j n - ((∫ R, ∏ q, offDiag[n, R] q ^ m q ∂μ) • L₀ +
      ∑ k ∈ univ.erase j, L j k)) ψ = (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) *
        entry[ψ, R j n] ∂μ - ((∫ R, ∏ q, offDiag[n, R] q ^ m q ∂μ) * (∫ R, entry[ψ, R 0 1] ∂μ) +
          ∑ k ∈ univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * entry[ψ, R j k] ∂μ) := by
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.add_apply, _root_.sum_apply,
      smul_eq_mul, hL, hL₀]
  refine ⟨_, hD, (hD 1).trans ?_, hn, fun p => (hD _).trans
    (ghirlandaGuerra_defect_X_pow_eq hK j _ p rfl)⟩
  simp only [_root_.one_apply, mul_one, integral_const, probReal_univ, smul_eq_mul, sum_const,
    card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_of_lt j.isLt), Nat.cast_one]
  ring

/-- **The Ghirlanda–Guerra identities for monomials with a dense span suffice** (the condition (G)
of Panchenko, Section 3.7). If the entries off the diagonal are almost surely in `[-1, 1]`, it is
enough to know the identities for monomials `f` in the entries `R l l'`, `l ≠ l' < n`, and for the
functions `x ^ p` with `p ≠ 0` in a set `T`, if the span of the functions `x ^ p`, `p ∈ T`, is dense
in `C([-1, 1], ℝ)`. -/
theorem ghirlandaGuerra_of_dense_span_pow {μ : Measure (ℕ → ℕ → ℝ)} [IsProbabilityMeasure μ]
    (hK : ∀ l l', l ≠ l' → ∀ᵐ R ∂μ, |R l l'| ≤ 1) {T : Set ℕ}
    (hT : Dense (Submodule.span ℝ monomials[T] : Set C(Icc (-1 : ℝ) 1, ℝ)))
    (h : ∀ (n : ℕ) (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ), ∀ p ∈ T, p ≠ 0 →
      (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j n ^ p ∂μ =
        (∫ R, ∏ q, offDiag[n, R] q ^ m q ∂μ) * (∫ R, R 0 1 ^ p ∂μ) +
          ∑ l ∈ univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j l ^ p ∂μ) :
    GhirlandaGuerra μ := by
  refine ghirlandaGuerra_of_integral_prod_pow_mul_pow hK fun n j m p _ => ?_
  obtain ⟨D, -, hD1, -, hD⟩ := exists_continuousLinearMap_eq_ghirlandaGuerra_defect hK j m
  have key : D = 0 := by
    refine ContinuousLinearMap.ext_on hT ?_
    rintro _ ⟨p, hp, rfl⟩
    rcases eq_or_ne p 0 with rfl | hp0
    · convert hD1
      ext x
      simp
    · exact (hD p).trans (sub_eq_zero.2 (h n j m p hp hp0))
  exact sub_eq_zero.1 ((hD p).symm.trans (by rw [key, _root_.zero_apply]))

/-- **An asymptotic identity for one monomial is exact in the limit.** Let `μ i → ν` weakly, with
entries off the diagonal bounded by `K`. If the two sides of the Ghirlanda–Guerra identity for a
monomial `f` in the entries `R l l'`, `l ≠ l' < n`, and `x ^ p` differ by a quantity that tends to
`0`, then the identity for `f` and `x ^ p` holds for `ν`. -/
theorem integral_prod_pow_mul_pow_eq_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {ν : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hl : Tendsto μ l (𝓝 ν)) {K : ℝ}
    (hK : ∀ᶠ i in l, ∀ k k', k ≠ k' → ∀ᵐ R ∂(μ i).toMeasure, |R k k'| ≤ K) {n : ℕ} (j : Fin n)
    (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ) (p : ℕ)
    (h : Tendsto (fun i =>
      (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j n ^ p ∂(μ i).toMeasure -
        ((∫ R, ∏ q, offDiag[n, R] q ^ m q ∂(μ i).toMeasure) * (∫ R, R 0 1 ^ p ∂(μ i).toMeasure) +
          ∑ k ∈ univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j k ^ p ∂(μ i).toMeasure))
              l (𝓝 0)) :
    (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j n ^ p ∂ν.toMeasure =
      (∫ R, ∏ q, offDiag[n, R] q ^ m q ∂ν.toMeasure) * (∫ R, R 0 1 ^ p ∂ν.toMeasure) +
        ∑ k ∈ univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j k ^ p ∂ν.toMeasure := by
  let φ : (ℕ → ℕ → ℝ) → (ℕ → ℕ → Unit → ℝ) := fun R k k' _ => R k k'
  have hφc : Continuous φ := by fun_prop
  have hφm : Measurable φ := hφc.measurable
  have hlim : Tendsto (fun i => (μ i).map φ) l (𝓝 (ν.map φ)) :=
    (ProbabilityMeasure.continuous_map hφc).tendsto ν |>.comp hl
  have hK' : ∀ᶠ i in l, ∀ k k', k ≠ k' →
      ∀ᵐ B ∂((μ i).map φ).toMeasure, ∀ c : Unit, |B k k' c| ≤ K :=
    hK.mono fun i hi k k' hk => by
      rw [ProbabilityMeasure.toMeasure_map]
      have hset : MeasurableSet {B : ℕ → ℕ → Unit → ℝ | ∀ c : Unit, |B k k' c| ≤ K} := by
        rw [Set.ofPred_forall]
        exact .iInter fun c => measurableSet_le (by fun_prop) measurable_const
      exact (ae_map_iff hφm.aemeasurable hset).2 ((hi k k' hk).mono fun R hR _ => hR)
  have hmap : ∀ (ρ : ProbabilityMeasure (ℕ → ℕ → ℝ)) (F : (ℕ → ℕ → Unit → ℝ) → ℝ),
      Measurable F → ∫ B, F B ∂(ρ.map φ).toMeasure = ∫ R, F (φ R) ∂ρ.toMeasure :=
    fun ρ F hF => by
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_map hφm.aemeasurable hF.aestronglyMeasurable
  have hrew : ∀ (ρ : ProbabilityMeasure (ℕ → ℕ → ℝ)),
      (n : ℝ) * ∫ B, (∏ q, ∏ c : Unit, offDiag[n, B] q c ^ m q) * (∏ c : Unit, B j n c ^ p)
          ∂(ρ.map φ).toMeasure -
        ((∫ B, ∏ q, ∏ c : Unit, offDiag[n, B] q c ^ m q ∂(ρ.map φ).toMeasure) *
          (∫ B, ∏ c : Unit, B 0 1 c ^ p ∂(ρ.map φ).toMeasure) +
          ∑ k ∈ univ.erase j, ∫ B, (∏ q, ∏ c : Unit, offDiag[n, B] q c ^ m q) *
            (∏ c : Unit, B j k c ^ p) ∂(ρ.map φ).toMeasure) =
      (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j n ^ p ∂ρ.toMeasure -
        ((∫ R, ∏ q, offDiag[n, R] q ^ m q ∂ρ.toMeasure) * (∫ R, R 0 1 ^ p ∂ρ.toMeasure) +
          ∑ k ∈ univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j k ^ p ∂ρ.toMeasure) :=
    fun ρ => by
      have hterm : ∀ k : ℕ, ∫ B, (∏ q, ∏ c : Unit, offDiag[n, B] q c ^ m q) *
            (∏ c : Unit, B j k c ^ p) ∂(ρ.map φ).toMeasure =
          ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j k ^ p ∂ρ.toMeasure := fun k => by
        rw [hmap ρ _ (by fun_prop)]; simp [φ]
      rw [hterm n, hmap ρ _ (by fun_prop), hmap ρ _ (by fun_prop)]
      simp_rw [hterm, Fintype.prod_unique, φ]
  have key := integral_pi_prod_pow_mul_pow_eq_of_tendsto (κ := Unit) hlim hK' j
    (fun q _ => m q) (fun _ => p) (h.congr fun i => (hrew (μ i)).symm)
  have key' := sub_eq_zero.2 key
  rw [hrew ν] at key'
  exact sub_eq_zero.1 key'

/-- **Asymptotic Ghirlanda–Guerra identities are exact in the limit.** Let `μ i → ν` weakly, with
entries off the diagonal bounded by `K`. If for every monomial `f` in the entries `R l l'`,
`l ≠ l' < n`, and every `p ≥ 1` the two sides of the identity for `f` and `x ^ p` differ by a
quantity that tends to `0`, then `ν` satisfies the Ghirlanda–Guerra identities. -/
theorem ghirlandaGuerra_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {ν : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hl : Tendsto μ l (𝓝 ν)) {K : ℝ}
    (hK : ∀ᶠ i in l, ∀ k k', k ≠ k' → ∀ᵐ R ∂(μ i).toMeasure, |R k k'| ≤ K)
    (h : ∀ (n : ℕ) (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ) (p : ℕ), 0 < p →
      Tendsto (fun i => (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j n ^ p ∂(μ i).toMeasure -
        ((∫ R, ∏ q, offDiag[n, R] q ^ m q ∂(μ i).toMeasure) * (∫ R, R 0 1 ^ p ∂(μ i).toMeasure) +
          ∑ k ∈ univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j k ^ p ∂(μ i).toMeasure))
              l (𝓝 0)) :
    GhirlandaGuerra (ν : Measure (ℕ → ℕ → ℝ)) := by
  have hν : ∀ k k', k ≠ k' → ∀ᵐ R ∂ν.toMeasure, |R k k'| ≤ K := fun k k' hk =>
    (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl (g := fun R : ℕ → ℕ → ℝ => R k k')
      (by fun_prop) (hK.mono fun i h => h k k' hk)).1
  exact ghirlandaGuerra_of_integral_prod_pow_mul_pow hν fun n j m p hp =>
    integral_prod_pow_mul_pow_eq_of_tendsto hl hK j m p (h n j m p (Nat.pos_of_ne_zero hp))

/-- **The joint Ghirlanda–Guerra identities for mixed monomials suffice.** If the entries off the
diagonal of an array of pairs `(R, T)` in `ℝ × ℝ` are almost surely bounded by `K` in both
coordinates, it is enough to know the identities for monomials in the off-diagonal pairs and for
`ψ(r, t) = r ^ p₁ * t ^ p₂` with `p₁ + p₂ ≠ 0`. -/
theorem ghirlandaGuerra_prod_of_integral_prod_pow_mul_pow {μ : Measure (ℕ → ℕ → ℝ × ℝ)}
    [IsProbabilityMeasure μ] {K : ℝ}
    (hK : ∀ l l', l ≠ l' → ∀ᵐ B ∂μ, |(B l l').1| ≤ K ∧ |(B l l').2| ≤ K)
    (h : ∀ (n : ℕ) (j : Fin n) (m₁ m₂ : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ) (p₁ p₂ : ℕ),
      p₁ + p₂ ≠ 0 →
      (n : ℝ) * ∫ B, (∏ q, (offDiag[n, B] q).1 ^ m₁ q * (offDiag[n, B] q).2 ^ m₂ q) *
          ((B j n).1 ^ p₁ * (B j n).2 ^ p₂) ∂μ =
        (∫ B, ∏ q, (offDiag[n, B] q).1 ^ m₁ q * (offDiag[n, B] q).2 ^ m₂ q ∂μ) *
          (∫ B, (B 0 1).1 ^ p₁ * (B 0 1).2 ^ p₂ ∂μ) +
        ∑ l ∈ univ.erase j,
          ∫ B, (∏ q, (offDiag[n, B] q).1 ^ m₁ q * (offDiag[n, B] q).2 ^ m₂ q) *
            ((B j l).1 ^ p₁ * (B j l).2 ^ p₂) ∂μ) :
    GhirlandaGuerra μ := by
  let φ : (ℕ → ℕ → ℝ × ℝ) → (ℕ → ℕ → Bool → ℝ) :=
    fun B l l' b => if b then (B l l').2 else (B l l').1
  have hφ : Measurable φ := measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ =>
    measurable_pi_iff.2 fun b => by cases b <;> dsimp only [φ] <;> fun_prop
  have hgg : GhirlandaGuerra (μ.map φ) := by
    refine ghirlandaGuerra_pi_of_integral_prod_pow_mul_pow (K := K) ?_ ?_
    · intro l l' hll'
      refine (ae_map_iff hφ.aemeasurable ?_).2 ?_
      · rw [Set.ofPred_forall]
        exact .iInter fun c => measurableSet_le (by fun_prop) measurable_const
      · exact (hK l l' hll').mono fun B hB c => by cases c <;> simp [φ, hB.1, hB.2]
    · intro n j m p hp
      have hm : ∀ (F : (ℕ → ℕ → Bool → ℝ) → ℝ), Measurable F →
          ∫ B, F B ∂(μ.map φ) = ∫ B, F (φ B) ∂μ := fun F hF =>
        integral_map hφ.aemeasurable hF.aestronglyMeasurable
      have hrew : ∀ (x : Bool → ℝ) (e : Bool → ℕ),
          ∏ c : Bool, x c ^ e c = x false ^ e false * x true ^ e true := fun x e => by
        rw [Fintype.prod_bool, mul_comm]
      have hterm : ∀ k : ℕ, ∫ B, (∏ q, ∏ c : Bool, offDiag[n, B] q c ^ m q c) *
            (∏ c : Bool, B j k c ^ p c) ∂(μ.map φ) =
          ∫ B, (∏ q, (offDiag[n, B] q).1 ^ m q false * (offDiag[n, B] q).2 ^ m q true) *
            ((B j k).1 ^ p false * (B j k).2 ^ p true) ∂μ := fun k => by
        rw [hm _ (by fun_prop)]
        simp only [hrew, φ, Bool.false_eq_true, ↓reduceIte]
      have h1 : ∫ B, (∏ q, ∏ c : Bool, offDiag[n, B] q c ^ m q c) ∂(μ.map φ) =
          ∫ B, ∏ q, (offDiag[n, B] q).1 ^ m q false * (offDiag[n, B] q).2 ^ m q true ∂μ := by
        rw [hm _ (by fun_prop)]
        simp only [hrew, φ, Bool.false_eq_true, ↓reduceIte]
      have h2 : ∫ B, (∏ c : Bool, B 0 1 c ^ p c) ∂(μ.map φ) =
          ∫ B, (B 0 1).1 ^ p false * (B 0 1).2 ^ p true ∂μ := by
        rw [hm _ (by fun_prop)]
        simp only [hrew, φ, Bool.false_eq_true, ↓reduceIte]
      rw [hterm n, h1, h2]
      simp_rw [hterm]
      have hp' : p false + p true ≠ 0 := by simpa [Fintype.sum_bool, add_comm] using hp
      exact h n j (fun q => m q false) (fun q => m q true) (p false) (p true) hp'
  have hinv := hgg.map (κ := fun x : Bool → ℝ => (x false, x true)) (by fun_prop)
  rwa [Measure.map_map (by fun_prop) hφ, show (fun (B : ℕ → ℕ → Bool → ℝ) l l' =>
    (B l l' false, B l l' true)) ∘ φ = id from funext fun _ => rfl, Measure.map_id] at hinv

/-- **Asymptotic joint Ghirlanda–Guerra identities are exact in the limit.** Let `μ i → ν` weakly
on arrays of pairs `(R, T)` in `ℝ × ℝ`, with entries off the diagonal bounded by `K` in both
coordinates. If for every monomial `f` in the off-diagonal pairs and every `p₁ + p₂ > 0` the two
sides of the identity for `f` and `r ^ p₁ * t ^ p₂` differ by a quantity that tends to `0`, then
`ν` satisfies the joint Ghirlanda–Guerra identities. -/
theorem ghirlandaGuerra_prod_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)} {ν : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)}
    (hl : Tendsto μ l (𝓝 ν)) {K : ℝ}
    (hK : ∀ᶠ i in l, ∀ k k', k ≠ k' →
      ∀ᵐ B ∂(μ i).toMeasure, |(B k k').1| ≤ K ∧ |(B k k').2| ≤ K)
    (h : ∀ (n : ℕ) (j : Fin n) (m₁ m₂ : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ) (p₁ p₂ : ℕ),
      0 < p₁ + p₂ →
      Tendsto (fun i =>
        (n : ℝ) * ∫ B, (∏ q, (offDiag[n, B] q).1 ^ m₁ q * (offDiag[n, B] q).2 ^ m₂ q) *
            ((B j n).1 ^ p₁ * (B j n).2 ^ p₂) ∂(μ i).toMeasure -
          ((∫ B, ∏ q, (offDiag[n, B] q).1 ^ m₁ q * (offDiag[n, B] q).2 ^ m₂ q ∂(μ i).toMeasure) *
            (∫ B, (B 0 1).1 ^ p₁ * (B 0 1).2 ^ p₂ ∂(μ i).toMeasure) +
          ∑ k ∈ univ.erase j,
            ∫ B, (∏ q, (offDiag[n, B] q).1 ^ m₁ q * (offDiag[n, B] q).2 ^ m₂ q) *
              ((B j k).1 ^ p₁ * (B j k).2 ^ p₂) ∂(μ i).toMeasure)) l (𝓝 0)) :
    GhirlandaGuerra (ν : Measure (ℕ → ℕ → ℝ × ℝ)) := by
  let φ : (ℕ → ℕ → ℝ × ℝ) → (ℕ → ℕ → Bool → ℝ) :=
    fun B k k' b => if b then (B k k').2 else (B k k').1
  have hφc : Continuous φ := continuous_pi fun _ => continuous_pi fun _ => continuous_pi fun b => by
    cases b <;> simp only [φ, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hφm : Measurable φ := hφc.measurable
  have hlim : Tendsto (fun i => (μ i).map φ) l (𝓝 (ν.map φ)) :=
    (ProbabilityMeasure.continuous_map hφc).tendsto ν |>.comp hl
  have hK' : ∀ᶠ i in l, ∀ k k', k ≠ k' →
      ∀ᵐ B ∂((μ i).map φ).toMeasure, ∀ c : Bool, |B k k' c| ≤ K :=
    hK.mono fun i hi k k' hk => by
      rw [ProbabilityMeasure.toMeasure_map]
      refine (ae_map_iff hφm.aemeasurable ?_).2 ?_
      · rw [Set.ofPred_forall]
        exact .iInter fun c => measurableSet_le (by fun_prop) measurable_const
      · exact (hi k k' hk).mono fun B hB c => by cases c <;> simp [φ, hB.1, hB.2]
  have hmap : ∀ (ρ : ProbabilityMeasure (ℕ → ℕ → ℝ × ℝ)) (F : (ℕ → ℕ → Bool → ℝ) → ℝ),
      Measurable F → ∫ B, F B ∂(ρ.map φ).toMeasure = ∫ B, F (φ B) ∂ρ.toMeasure :=
    fun ρ F hF => by
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_map hφm.aemeasurable hF.aestronglyMeasurable
  have hgg := ghirlandaGuerra_pi_of_tendsto (κ := Bool) hlim hK' fun n j m p hp => by
    have hrew : ∀ (x : Bool → ℝ) (e : Bool → ℕ),
        ∏ c : Bool, x c ^ e c = x false ^ e false * x true ^ e true := fun x e => by
      rw [Fintype.prod_bool, mul_comm]
    have hp' : 0 < p false + p true := by simpa [Fintype.sum_bool, add_comm] using hp
    refine (h n j (fun q => m q false) (fun q => m q true) (p false) (p true) hp').congr fun i => ?_
    have hterm : ∀ k : ℕ, ∫ B, (∏ q, ∏ c : Bool, offDiag[n, B] q c ^ m q c) *
          (∏ c : Bool, B j k c ^ p c) ∂((μ i).map φ).toMeasure =
        ∫ B, (∏ q, (offDiag[n, B] q).1 ^ m q false * (offDiag[n, B] q).2 ^ m q true) *
          ((B j k).1 ^ p false * (B j k).2 ^ p true) ∂(μ i).toMeasure := fun k => by
      rw [hmap (μ i) _ (by fun_prop)]
      simp only [hrew, φ, Bool.false_eq_true, ↓reduceIte]
    have h1 : ∫ B, (∏ q, ∏ c : Bool, offDiag[n, B] q c ^ m q c) ∂((μ i).map φ).toMeasure =
        ∫ B, ∏ q, (offDiag[n, B] q).1 ^ m q false * (offDiag[n, B] q).2 ^ m q true
          ∂(μ i).toMeasure := by
      rw [hmap (μ i) _ (by fun_prop)]
      simp only [hrew, φ, Bool.false_eq_true, ↓reduceIte]
    have h2 : ∫ B, (∏ c : Bool, B 0 1 c ^ p c) ∂((μ i).map φ).toMeasure =
        ∫ B, (B 0 1).1 ^ p false * (B 0 1).2 ^ p true ∂(μ i).toMeasure := by
      rw [hmap (μ i) _ (by fun_prop)]
      simp only [hrew, φ, Bool.false_eq_true, ↓reduceIte]
    rw [hterm n, h1, h2]
    simp_rw [hterm]
  have hinv := hgg.map (κ := fun x : Bool → ℝ => (x false, x true)) (by fun_prop)
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (by fun_prop) hφm,
    show (fun (B : ℕ → ℕ → Bool → ℝ) k k' => (B k k' false, B k k' true)) ∘ φ = id from
      funext fun _ => rfl, Measure.map_id] at hinv
  exact hinv

end ProbabilityTheory
