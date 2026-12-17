/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfMomentsSeparating
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities

/-!
# The Ghirlanda–Guerra identities from moments

For arrays with bounded entries the identities follow from their special case for monomials: a
finite measure on a bounded subset of `ℝ^A` is determined by its moments. This is the form in which
the identities come out of a perturbation of a Hamiltonian, where they first hold up to an error
that vanishes in the limit.

## Main declarations

* `ProbabilityTheory.ghirlandaGuerra_of_integral_prod_pow_mul_pow`: monomials suffice.
* `ProbabilityTheory.ghirlandaGuerra_of_tendsto`: identities that hold asymptotically for monomials
  hold exactly for weak limits.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.2 and 3.6.
-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

/-- **The Ghirlanda–Guerra identities for monomials suffice.**  If the entries off the diagonal are
almost surely bounded by `K`, it is enough to know the identities for monomials `f` in the entries
`R l l'`, `l ≠ l' < n`, and for `ψ(x) = x ^ p`. -/
theorem ghirlandaGuerra_of_integral_prod_pow_mul_pow {μ : Measure (ℕ → ℕ → ℝ)} [IsFiniteMeasure μ]
    {K : ℝ} (hK : ∀ l l', l ≠ l' → ∀ᵐ R ∂μ, |R l l'| ≤ K)
    (h : ∀ (n : ℕ) (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ) (p : ℕ),
      (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j n ^ p ∂μ =
        (∫ R, ∏ q, offDiag[n, R] q ^ m q ∂μ) * (∫ R, R 0 1 ^ p ∂μ) +
          ∑ l ∈ univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j l ^ p ∂μ) :
    GhirlandaGuerra μ := by
  intro n j
  have hoff : ∀ᵐ R ∂μ, ∀ q, |offDiag[n, R] q| ≤ K := ae_all_iff.2 fun q =>
    hK _ _ fun hq => q.2 (Fin.ext hq)
  -- the old entries and the new one as one vector
  let e : ({p : Fin n × Fin n // p.1 ≠ p.2} → ℝ) × ℝ →
      Option {p : Fin n × Fin n // p.1 ≠ p.2} → ℝ := fun x a => a.elim x.2 x.1
  have he : Measurable e := measurable_pi_iff.2 fun a => by
    cases a <;> simp only [e, Option.elim_none, Option.elim_some] <;> fun_prop
  have hd : Measurable fun (y : Option {p : Fin n × Fin n // p.1 ≠ p.2} → ℝ) =>
      ((fun q => y (some q)), y none) := by fun_prop
  -- both sides are carried by a bounded set
  have hBy : MeasurableSet {y : Option {p : Fin n × Fin n // p.1 ≠ p.2} → ℝ | ∀ a, |y a| ≤ K} := by
    rw [Set.ofPred_forall]
    exact .iInter fun a => measurableSet_le (by fun_prop) measurable_const
  have hB : MeasurableSet {x : ({p : Fin n × Fin n // p.1 ≠ p.2} → ℝ) × ℝ |
      ∀ a, |e x a| ≤ K} := he hBy
  have hjoint : ∀ i l : ℕ, i ≠ l →
      ∀ᵐ x ∂μ.map fun R => (offDiag[n, R], R i l), ∀ a, |e x a| ≤ K := fun i l hil => by
    refine (ae_map_iff (Measurable.aemeasurable (by fun_prop)) hB).2 ?_
    filter_upwards [hoff, hK i l hil] with R h1 h2 a
    cases a with
    | none => exact h2
    | some q => exact h1 q
  have hprod : ∀ᵐ x ∂(μ.map fun R => offDiag[n, R]).prod (μ.map fun R => R 0 1),
      ∀ a, |e x a| ≤ K := by
    rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    refine (ae_map_iff (Measurable.aemeasurable (by fun_prop)) hB).2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hoff,
      Measure.quasiMeasurePreserving_snd.ae (hK 0 1 zero_ne_one)] with R h1 h2 a
    cases a with
    | none => exact h2
    | some q => exact h1 q
  have hsum : ∀ᵐ x ∂∑ l ∈ univ.erase j, μ.map fun R => (offDiag[n, R], R j l),
      ∀ a, |e x a| ≤ K := by
    rw [ae_finsetSum_measure_iff]
    exact fun l hl => hjoint j l fun hjl => ne_of_mem_erase hl (Fin.ext hjl.symm)
  -- the integrals of the monomials
  have hmon : ∀ (m : Option {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ) x,
      ∏ a, e x a ^ m a = (∏ q, x.1 q ^ m (some q)) * x.2 ^ m none := fun m x => by
    rw [Fintype.prod_option, mul_comm]
    rfl
  have hint : ∀ (m : Option {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ)
      (ρ : Measure (({p : Fin n × Fin n // p.1 ≠ p.2} → ℝ) × ℝ)) [IsFiniteMeasure ρ],
      (∀ᵐ x ∂ρ, ∀ a, |e x a| ≤ K) → Integrable (fun x => ∏ a, e x a ^ m a) ρ := fun m ρ _ hρ =>
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (∏ a, K ^ m a) <| hρ.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_prod]
      exact Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) fun a _ => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx a) _
  have hfin : IsFiniteMeasure ((n : ℝ≥0∞) • μ.map fun R => (offDiag[n, R], R j n)) :=
    Measure.smul_finite _ (ENNReal.natCast_ne_top n)
  have key := Measure.ext_of_integral_prod_pow_eq (K := K)
    (M := ((n : ℝ≥0∞) • μ.map fun R => (offDiag[n, R], R j n)).map e)
    (M' := ((μ.map fun R => offDiag[n, R]).prod (μ.map fun R => R 0 1) +
      ∑ l ∈ univ.erase j, μ.map fun R => (offDiag[n, R], R j l)).map e)
    ((ae_map_iff he.aemeasurable hBy).2
      (Measure.ae_smul_measure (hjoint j n j.2.ne) _))
    ((ae_map_iff he.aemeasurable hBy).2 (ae_add_measure_iff.2 ⟨hprod, hsum⟩))
    fun m => by
      have hmm : ∀ ρ : Measure (Option {p : Fin n × Fin n // p.1 ≠ p.2} → ℝ),
          AEStronglyMeasurable (fun y => ∏ a, y a ^ m a) ρ := fun ρ =>
        Measurable.aestronglyMeasurable (by fun_prop)
      have hmap : ∀ l : ℕ, ∫ x, ∏ a, e x a ^ m a ∂(μ.map fun R => (offDiag[n, R], R j l)) =
          ∫ R, (∏ q, offDiag[n, R] q ^ m (some q)) * R j l ^ m none ∂μ := fun l => by
        simp only [hmon]
        exact integral_map (Measurable.aemeasurable (by fun_prop))
          (Measurable.aestronglyMeasurable (by fun_prop))
      have hs := (integral_finsetSum_measure (s := univ.erase j) fun l hl => hint m _
        (hjoint j l fun hjl => ne_of_mem_erase hl (Fin.ext hjl.symm))).trans
          (sum_congr rfl fun l _ => hmap l)
      rw [integral_map he.aemeasurable (hmm _), integral_map he.aemeasurable (hmm _),
        integral_smul_measure, integral_add_measure (hint m _ hprod) (hint m _ hsum), hs,
        hmap]
      simp only [hmon, ENNReal.toReal_natCast, smul_eq_mul]
      rw [integral_prod_mul (fun x : {p : Fin n × Fin n // p.1 ≠ p.2} → ℝ =>
        ∏ q, x q ^ m (some q)) fun y : ℝ => y ^ m none,
        integral_map (Measurable.aemeasurable (by fun_prop))
          (Measurable.aestronglyMeasurable (by fun_prop)),
        integral_map (Measurable.aemeasurable (by fun_prop))
          (Measurable.aestronglyMeasurable (by fun_prop))]
      exact h n j (fun q => m (some q)) (m none)
  have := congrArg (Measure.map fun y : Option {p : Fin n × Fin n // p.1 ≠ p.2} → ℝ =>
    ((fun q => y (some q)), y none)) key
  rw [Measure.map_map hd he, Measure.map_map hd he] at this
  exact (Measure.map_id (α := ({p : Fin n × Fin n // p.1 ≠ p.2} → ℝ) × ℝ)).symm.trans
    (this.trans Measure.map_id)

/-- **Asymptotic Ghirlanda–Guerra identities are exact in the limit.**  Let `μ i → ν` weakly, with
entries off the diagonal bounded by `K`.  If for every monomial `f` in the entries `R l l'`,
`l ≠ l' < n`, and every `p ≥ 1` the two sides of the identity for `f` and `x ^ p` differ by a quantity
that tends to `0`, then `ν` satisfies the Ghirlanda–Guerra identities. -/
theorem ghirlandaGuerra_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ : ι → ProbabilityMeasure (ℕ → ℕ → ℝ)} {ν : ProbabilityMeasure (ℕ → ℕ → ℝ)}
    (hl : Tendsto μ l (𝓝 ν)) {K : ℝ}
    (hK : ∀ i k k', k ≠ k' → ∀ᵐ R ∂(μ i : Measure (ℕ → ℕ → ℝ)), |R k k'| ≤ K)
    (h : ∀ (n : ℕ) (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ) (p : ℕ), 0 < p →
      Tendsto (fun i => (n : ℝ) * ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j n ^ p ∂(μ i : Measure (ℕ → ℕ → ℝ)) -
        ((∫ R, ∏ q, offDiag[n, R] q ^ m q ∂(μ i : Measure (ℕ → ℕ → ℝ))) * (∫ R, R 0 1 ^ p ∂(μ i : Measure (ℕ → ℕ → ℝ))) +
          ∑ k ∈ univ.erase j, ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R j k ^ p ∂(μ i : Measure (ℕ → ℕ → ℝ)))) l (𝓝 0)) :
    GhirlandaGuerra (ν : Measure (ℕ → ℕ → ℝ)) := by
  have hν : ∀ k k', k ≠ k' → ∀ᵐ R ∂(ν : Measure (ℕ → ℕ → ℝ)), |R k k'| ≤ K := fun k k' hk =>
    (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl (g := fun R : ℕ → ℕ → ℝ => R k k')
      (by fun_prop) (hK · k k' hk)).1
  refine ghirlandaGuerra_of_integral_prod_pow_mul_pow hν fun n j m p => ?_
  rcases p.eq_zero_or_pos with rfl | hp
  · simp only [pow_zero, mul_one, integral_const, probReal_univ, smul_eq_mul, sum_const,
      card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (Nat.one_le_of_lt j.2), Nat.cast_one]
    ring
  have hoff : ∀ i, ∀ᵐ R ∂(μ i : Measure (ℕ → ℕ → ℝ)), |∏ q, offDiag[n, R] q ^ m q| ≤ ∏ q, K ^ m q :=
    fun i => by
      filter_upwards [ae_all_iff.2 fun q : {p : Fin n × Fin n // p.1 ≠ p.2} =>
        hK i q.1.1 q.1.2 fun hq => q.2 (Fin.ext hq)] with R hR
      rw [abs_prod]
      exact Finset.prod_le_prod₀ (fun q _ => abs_nonneg _) fun q _ => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hR q) _
  have hpow : ∀ i k k', k ≠ k' → ∀ᵐ R ∂(μ i : Measure (ℕ → ℕ → ℝ)), |R k k' ^ p| ≤ K ^ p :=
    fun i k k' hk => (hK i k k' hk).mono fun R hR => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hR _
  have hmul : ∀ k k' : ℕ, k ≠ k' →
      Tendsto (fun i => ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R k k' ^ p ∂(μ i : Measure (ℕ → ℕ → ℝ))) l
        (𝓝 (∫ R, (∏ q, offDiag[n, R] q ^ m q) * R k k' ^ p ∂(ν : Measure (ℕ → ℕ → ℝ)))) := fun k k' hk =>
    (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl (K := (∏ q, K ^ m q) * K ^ p)
      (by fun_prop) fun i => by
        filter_upwards [hoff i, hpow i k k' hk] with R h1 h2
        rw [abs_mul]
        exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)).2
  have h1 := (hmul j n j.2.ne).const_mul (n : ℝ)
  have h2 := (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl (by fun_prop) hoff).2.mul
    (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl (by fun_prop)
      (hpow · 0 1 zero_ne_one)).2
  have h3 := tendsto_finsetSum (univ.erase j) fun k hk => hmul j k fun hjk =>
    ne_of_mem_erase hk (Fin.ext hjk.symm)
  exact sub_eq_zero.1 (tendsto_nhds_unique (h1.sub (h2.add h3)) (h n j m p hp))

end ProbabilityTheory
