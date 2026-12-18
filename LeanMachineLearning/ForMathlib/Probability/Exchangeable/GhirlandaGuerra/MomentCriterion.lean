/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfDenseSpan
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfMomentsSeparating
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.Portmanteau
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
public import Mathlib.Topology.ContinuousMap.Polynomial

/-!
# The Ghirlanda–Guerra identities from moments

For arrays with bounded entries the identities follow from their special case for monomials: a
finite measure on a bounded subset of `ℝ^A` is determined by its moments. This is the form in which
the identities come out of a perturbation of a Hamiltonian, where they first hold up to an error
that vanishes in the limit.

## Main declarations

* `ProbabilityTheory.ghirlandaGuerra_of_integral_prod_pow_mul_pow`: monomials suffice.
* `ProbabilityTheory.ghirlandaGuerra_of_dense_span_pow`: for the last entry it is enough to take
  powers `x ^ p` with a dense span, as in the condition (G) of the book.
* `ProbabilityTheory.ghirlandaGuerra_of_tendsto`: identities that hold asymptotically for monomials
  hold exactly for weak limits.
* `ProbabilityTheory.ghirlandaGuerra_prod_of_integral_prod_pow_mul_pow`,
  `ProbabilityTheory.ghirlandaGuerra_prod_of_tendsto`: the same for arrays of pairs `(R, T)` in
  `ℝ × ℝ` and mixed monomials `R ^ p₁ * T ^ p₂`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Sections 3.2, 3.6 and 3.7.
-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

open Set (Icc projIcc projIcc_of_mem image)

/-- **The Ghirlanda–Guerra identities for monomials suffice.**  If the entries off the diagonal are
almost surely bounded by `K`, it is enough to know the identities for monomials `f` in the entries
`R l l'`, `l ≠ l' < n`, and for `ψ(x) = x ^ p`, `p ≠ 0`. -/
theorem ghirlandaGuerra_of_integral_prod_pow_mul_pow {μ : Measure (ℕ → ℕ → ℝ)}
    [IsProbabilityMeasure μ] {K : ℝ} (hK : ∀ l l', l ≠ l' → ∀ᵐ R ∂μ, |R l l'| ≤ K)
    (h : ∀ (n : ℕ) (j : Fin n) (m : {p : Fin n × Fin n // p.1 ≠ p.2} → ℕ), ∀ p ≠ 0,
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
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (∏ a, K ^ m a) <|
      hρ.mono fun x hx => by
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
      rcases eq_or_ne (m none) 0 with h0 | h0
      · -- the identity for `ψ = 1`
        simp only [h0, pow_zero, mul_one, integral_const, probReal_univ, smul_eq_mul, sum_const,
          card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (Nat.one_le_of_lt j.2), Nat.cast_one]
        ring
      · exact h n j (fun q => m (some q)) (m none) h0
  have := congrArg (Measure.map fun y : Option {p : Fin n × Fin n // p.1 ≠ p.2} → ℝ =>
    ((fun q => y (some q)), y none)) key
  rw [Measure.map_map hd he, Measure.map_map hd he] at this
  exact (Measure.map_id (α := ({p : Fin n × Fin n // p.1 ≠ p.2} → ℝ) × ℝ)).symm.trans
    (this.trans Measure.map_id)

/-- **The theorem of Weierstrass for monomials:** the span of the functions `x ^ p`, `p ∈ ℕ`, is
dense in `C([a, b], ℝ)`. -/
theorem _root_.Polynomial.dense_span_range_toContinuousMapOn_X_pow (a b : ℝ) :
    Dense (Submodule.span ℝ (Set.range fun p : ℕ =>
      Polynomial.toContinuousMapOn (Polynomial.X ^ p) (Icc a b)) : Set C(Icc a b, ℝ)) := by
  refine Dense.mono (s₁ := (polynomialFunctions (Icc a b) : Set C(Icc a b, ℝ))) ?_
    (dense_iff_closure_eq.2 ?_)
  · rw [polynomialFunctions_coe]
    rintro _ ⟨P, rfl⟩
    have e : Polynomial.toContinuousMapOnAlgHom (Icc a b) P = ∑ p ∈ P.support,
        P.coeff p • Polynomial.toContinuousMapOn (Polynomial.X ^ p) (Icc a b) := by
      ext x
      simp [Polynomial.eval_eq_sum, Polynomial.sum]
    rw [e]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))
  · rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions_closure_eq_top]
    rfl

/-- The monomials `x ^ p` with `p` in the set `T`, as functions on `[-1, 1]`. -/
scoped notation "monomials[" T "]" =>
  (fun p : ℕ => Polynomial.toContinuousMapOn (Polynomial.X ^ p) (Icc (-1 : ℝ) 1)) '' T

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
  -- for a fixed `f`, both sides of the identity are continuous linear functions of `ψ`
  have hw : Integrable (fun R => ∏ q, offDiag[n, R] q ^ m q) μ := by
    refine .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards [ae_all_iff.2 fun q : {p : Fin n × Fin n // p.1 ≠ p.2} =>
      hK q.1.1 q.1.2 fun hq => q.2 (Fin.ext hq)] with R hR
    rw [Real.norm_eq_abs, abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hR q)
  have hY : ∀ k k' : ℕ, Measurable fun R : ℕ → ℕ → ℝ =>
      projIcc (-1 : ℝ) 1 (by norm_num) (R k k') := fun k k' =>
    continuous_projIcc.measurable.comp (by fun_prop)
  choose L hL using fun k k' => exists_continuousLinearMap_eq_integral_mul_comp hw (hY k k')
  obtain ⟨L₀, hL₀⟩ := exists_continuousLinearMap_eq_integral_mul_comp
    (integrable_const (μ := μ) 1) (hY 0 1)
  -- the values on the monomials
  have hpow : ∀ k k' : ℕ, k ≠ k' → ∀ p : ℕ, ∀ᵐ R ∂μ, Polynomial.toContinuousMapOn (Polynomial.X ^ p)
      (Icc (-1 : ℝ) 1) (projIcc (-1 : ℝ) 1 (by norm_num) (R k k')) = R k k' ^ p :=
    fun k k' hk p => (hK k k' hk).mono fun R hR => by
      simp [projIcc_of_mem _ (abs_le.1 hR)]
  have e : ∀ k k' : ℕ, k ≠ k' → ∀ p : ℕ, L k k' (Polynomial.toContinuousMapOn (Polynomial.X ^ p)
      (Icc (-1 : ℝ) 1)) = ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R k k' ^ p ∂μ := fun k k' hk p =>
    (hL k k' _).trans (integral_congr_ae ((hpow k k' hk p).mono fun R hR => by simp only [hR]))
  have e₀ : ∀ p : ℕ, L₀ (Polynomial.toContinuousMapOn (Polynomial.X ^ p)
      (Icc (-1 : ℝ) 1)) = ∫ R, R 0 1 ^ p ∂μ := fun p =>
    (hL₀ _).trans (integral_congr_ae ((hpow 0 1 zero_ne_one p).mono fun R hR => by
      simp only [hR, one_mul]))
  have hj : ∀ k ∈ univ.erase j, (j : ℕ) ≠ k := fun k hk hjk =>
    ne_of_mem_erase hk (Fin.ext hjk.symm)
  have key : (n : ℝ) • L j n = (∫ R, ∏ q, offDiag[n, R] q ^ m q ∂μ) • L₀ +
      ∑ k ∈ univ.erase j, L j k := by
    refine ContinuousLinearMap.ext_on hT ?_
    rintro _ ⟨p, hp, rfl⟩
    simp only [_root_.smul_apply, _root_.add_apply, _root_.sum_apply, smul_eq_mul]
    rw [e _ _ j.2.ne, e₀, sum_congr rfl fun k hk => e _ _ (hj k hk) p]
    rcases eq_or_ne p 0 with rfl | hp0
    · simp only [pow_zero, mul_one, integral_const, probReal_univ, smul_eq_mul, sum_const,
        card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (Nat.one_le_of_lt j.2), Nat.cast_one]
      ring
    · exact h n j m p hp hp0
  have := congrArg (· (Polynomial.toContinuousMapOn (Polynomial.X ^ p) (Icc (-1 : ℝ) 1))) key
  simp only [_root_.smul_apply, _root_.add_apply, _root_.sum_apply, smul_eq_mul] at this
  rwa [e _ _ j.2.ne, e₀, sum_congr rfl fun k hk => e _ _ (hj k hk) p] at this

/-- **An asymptotic identity for one monomial is exact in the limit.**  Let `μ i → ν` weakly, with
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
  have hoff : ∀ᶠ i in l, ∀ᵐ R ∂(μ i).toMeasure, |∏ q, offDiag[n, R] q ^ m q| ≤ ∏ q, K ^ m q :=
    hK.mono fun i hK => by
      filter_upwards [ae_all_iff.2 fun q : {p : Fin n × Fin n // p.1 ≠ p.2} =>
        hK q.1.1 q.1.2 fun hq => q.2 (Fin.ext hq)] with R hR
      rw [abs_prod]
      exact Finset.prod_le_prod₀ (fun q _ => abs_nonneg _) fun q _ => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hR q) _
  have hpow : ∀ᶠ i in l, ∀ k k', k ≠ k' → ∀ᵐ R ∂(μ i).toMeasure, |R k k' ^ p| ≤ K ^ p :=
    hK.mono fun i hK k k' hk => (hK k k' hk).mono fun R hR => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hR _
  have hmul : ∀ k k' : ℕ, k ≠ k' →
      Tendsto (fun i => ∫ R, (∏ q, offDiag[n, R] q ^ m q) * R k k' ^ p ∂(μ i).toMeasure) l
        (𝓝 (∫ R, (∏ q, offDiag[n, R] q ^ m q) * R k k' ^ p ∂ν.toMeasure)) := fun k k' hk =>
    (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl (K := (∏ q, K ^ m q) * K ^ p)
      (by fun_prop) (by
        filter_upwards [hoff, hpow] with i hoff hpow
        filter_upwards [hoff, hpow k k' hk] with R h1 h2
        exact abs_mul_le_mul_of_abs_le h1 h2)).2
  have h1 := (hmul j n j.2.ne).const_mul (n : ℝ)
  have h2 := (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl (by fun_prop) hoff).2.mul
    (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl (by fun_prop)
      (hpow.mono fun i h => h 0 1 zero_ne_one)).2
  have h3 := tendsto_finsetSum (univ.erase j) fun k hk => hmul j k fun hjk =>
    ne_of_mem_erase hk (Fin.ext hjk.symm)
  exact sub_eq_zero.1 (tendsto_nhds_unique (h1.sub (h2.add h3)) h)

/-- **Asymptotic Ghirlanda–Guerra identities are exact in the limit.**  Let `μ i → ν` weakly, with
entries off the diagonal bounded by `K`.  If for every monomial `f` in the entries `R l l'`,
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
  intro n j
  have hoff : ∀ᵐ B ∂μ, ∀ q, |(offDiag[n, B] q).1| ≤ K ∧ |(offDiag[n, B] q).2| ≤ K :=
    ae_all_iff.2 fun q => hK _ _ fun hq => q.2 (Fin.ext hq)
  let I := Option {p : Fin n × Fin n // p.1 ≠ p.2} × Bool
  let e : (({p : Fin n × Fin n // p.1 ≠ p.2} → ℝ × ℝ) × (ℝ × ℝ)) → I → ℝ :=
    fun x a => match a.1, a.2 with
      | some q, false => (x.1 q).1
      | some q, true => (x.1 q).2
      | none, false => x.2.1
      | none, true => x.2.2
  have he : Measurable e := measurable_pi_iff.2 fun ⟨a, b⟩ => by
    cases a <;> cases b <;> dsimp only [e] <;> fun_prop
  let d : (I → ℝ) → (({p : Fin n × Fin n // p.1 ≠ p.2} → ℝ × ℝ) × (ℝ × ℝ)) :=
    fun y => (fun q => (y (some q, false), y (some q, true)), (y (none, false), y (none, true)))
  have hd : Measurable d := by fun_prop
  have hde : ∀ x, d (e x) = x := fun x => by ext <;> rfl
  have hBy : MeasurableSet {y : I → ℝ | ∀ a, |y a| ≤ K} := by
    rw [Set.ofPred_forall]
    exact .iInter fun a => measurableSet_le (by fun_prop) measurable_const
  have hB : MeasurableSet {x : ({p : Fin n × Fin n // p.1 ≠ p.2} → ℝ × ℝ) × (ℝ × ℝ) |
      ∀ a, |e x a| ≤ K} := he hBy
  have hjoint : ∀ i l : ℕ, i ≠ l →
      ∀ᵐ x ∂μ.map fun B => (offDiag[n, B], B i l), ∀ a, |e x a| ≤ K := fun i l hil => by
    refine (ae_map_iff (Measurable.aemeasurable (by fun_prop)) hB).2 ?_
    filter_upwards [hoff, hK i l hil] with B h1 h2 ⟨a, b⟩
    cases a <;> cases b
    · exact h2.1
    · exact h2.2
    · exact (h1 _).1
    · exact (h1 _).2
  have hprod : ∀ᵐ x ∂(μ.map fun B => offDiag[n, B]).prod (μ.map fun B => B 0 1),
      ∀ a, |e x a| ≤ K := by
    rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
    refine (ae_map_iff (Measurable.aemeasurable (by fun_prop)) hB).2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hoff,
      Measure.quasiMeasurePreserving_snd.ae (hK 0 1 zero_ne_one)] with B h1 h2 ⟨a, b⟩
    cases a <;> cases b
    · exact h2.1
    · exact h2.2
    · exact (h1 _).1
    · exact (h1 _).2
  have hsum : ∀ᵐ x ∂∑ l ∈ univ.erase j, μ.map fun B => (offDiag[n, B], B j l),
      ∀ a, |e x a| ≤ K := by
    rw [ae_finsetSum_measure_iff]
    exact fun l hl => hjoint j l fun hjl => ne_of_mem_erase hl (Fin.ext hjl.symm)
  have hmon : ∀ (m : I → ℕ) (x : ({p : Fin n × Fin n // p.1 ≠ p.2} → ℝ × ℝ) × (ℝ × ℝ)),
      ∏ a, e x a ^ m a =
        (∏ q, (x.1 q).1 ^ m (some q, false) * (x.1 q).2 ^ m (some q, true)) *
          (x.2.1 ^ m (none, false) * x.2.2 ^ m (none, true)) := fun m x => by
    rw [Fintype.prod_prod_type, Fintype.prod_option]
    simp only [Fintype.prod_bool, e, mul_comm (x.2.2 ^ _), mul_comm (x.2.1 ^ _ * _)]
    congr 1
    exact prod_congr rfl fun q _ => mul_comm _ _
  have hint : ∀ (m : I → ℕ)
      (ρ : Measure (({p : Fin n × Fin n // p.1 ≠ p.2} → ℝ × ℝ) × (ℝ × ℝ))) [IsFiniteMeasure ρ],
      (∀ᵐ x ∂ρ, ∀ a, |e x a| ≤ K) → Integrable (fun x => ∏ a, e x a ^ m a) ρ := fun m ρ _ hρ =>
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) (∏ a, K ^ m a) <|
      hρ.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_prod]
      exact Finset.prod_le_prod₀ (fun a _ => abs_nonneg _) fun a _ => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx a) _
  have hfin : IsFiniteMeasure ((n : ℝ≥0∞) • μ.map fun B => (offDiag[n, B], B j n)) :=
    Measure.smul_finite _ (ENNReal.natCast_ne_top n)
  have key := Measure.ext_of_integral_prod_pow_eq (K := K)
    (M := ((n : ℝ≥0∞) • μ.map fun B => (offDiag[n, B], B j n)).map e)
    (M' := ((μ.map fun B => offDiag[n, B]).prod (μ.map fun B => B 0 1) +
      ∑ l ∈ univ.erase j, μ.map fun B => (offDiag[n, B], B j l)).map e)
    ((ae_map_iff he.aemeasurable hBy).2
      (Measure.ae_smul_measure (hjoint j n j.2.ne) _))
    ((ae_map_iff he.aemeasurable hBy).2 (ae_add_measure_iff.2 ⟨hprod, hsum⟩))
    fun m => by
      have hmm : ∀ ρ : Measure (I → ℝ),
          AEStronglyMeasurable (fun y => ∏ a, y a ^ m a) ρ := fun ρ =>
        Measurable.aestronglyMeasurable (by fun_prop)
      have hmap : ∀ l : ℕ, ∫ x, ∏ a, e x a ^ m a ∂(μ.map fun B => (offDiag[n, B], B j l)) =
          ∫ B, (∏ q, (offDiag[n, B] q).1 ^ m (some q, false) *
              (offDiag[n, B] q).2 ^ m (some q, true)) *
            ((B j l).1 ^ m (none, false) * (B j l).2 ^ m (none, true)) ∂μ := fun l => by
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
      rw [integral_prod_mul (fun x : {p : Fin n × Fin n // p.1 ≠ p.2} → ℝ × ℝ =>
        ∏ q, (x q).1 ^ m (some q, false) * (x q).2 ^ m (some q, true))
        (fun y : ℝ × ℝ => y.1 ^ m (none, false) * y.2 ^ m (none, true)),
        integral_map (Measurable.aemeasurable (by fun_prop))
          (Measurable.aestronglyMeasurable (by fun_prop)),
        integral_map (Measurable.aemeasurable (by fun_prop))
          (Measurable.aestronglyMeasurable (by fun_prop))]
      rcases eq_or_ne (m (none, false) + m (none, true)) 0 with h0 | h0
      · have h01 : m (none, false) = 0 := Nat.eq_zero_of_add_eq_zero_right h0
        have h02 : m (none, true) = 0 := Nat.eq_zero_of_add_eq_zero_left h0
        simp only [h01, h02, pow_zero, mul_one, integral_const, probReal_univ, smul_eq_mul,
          sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (Nat.one_le_of_lt j.2), Nat.cast_one]
        ring
      · exact h n j (fun q => m (some q, false)) (fun q => m (some q, true))
          (m (none, false)) (m (none, true)) h0
  have := congrArg (Measure.map d) key
  rw [Measure.map_map hd he, Measure.map_map hd he] at this
  have hcomp : d ∘ e = id := funext hde
  rw [hcomp, Measure.map_id, Measure.map_id] at this
  exact this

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
  have hν : ∀ k k', k ≠ k' → ∀ᵐ B ∂ν.toMeasure, |(B k k').1| ≤ K ∧ |(B k k').2| ≤ K :=
    fun k k' hk =>
      ((ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl
        (g := fun B : ℕ → ℕ → ℝ × ℝ => (B k k').1) (by fun_prop)
        (hK.mono fun i hi => (hi k k' hk).mono fun _ hB => hB.1)).1).and
      ((ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl
        (g := fun B : ℕ → ℕ → ℝ × ℝ => (B k k').2) (by fun_prop)
        (hK.mono fun i hi => (hi k k' hk).mono fun _ hB => hB.2)).1)
  refine ghirlandaGuerra_prod_of_integral_prod_pow_mul_pow hν fun n j m₁ m₂ p₁ p₂ hp => ?_
  have hoff : ∀ᶠ i in l, ∀ᵐ B ∂(μ i).toMeasure,
      |∏ q, (offDiag[n, B] q).1 ^ m₁ q * (offDiag[n, B] q).2 ^ m₂ q| ≤
        ∏ q, K ^ m₁ q * K ^ m₂ q :=
    hK.mono fun i hK => by
      filter_upwards [ae_all_iff.2 fun q : {p : Fin n × Fin n // p.1 ≠ p.2} =>
        hK q.1.1 q.1.2 fun hq => q.2 (Fin.ext hq)] with B hB
      rw [abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun q _ => by
        rw [abs_mul, abs_pow, abs_pow]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hB q).1 _)
          (pow_le_pow_left₀ (abs_nonneg _) (hB q).2 _) (pow_nonneg (abs_nonneg _) _)
          (pow_nonneg ((abs_nonneg _).trans (hB q).1) _)
  have hpow : ∀ᶠ i in l, ∀ k k', k ≠ k' →
      ∀ᵐ B ∂(μ i).toMeasure, |(B k k').1 ^ p₁ * (B k k').2 ^ p₂| ≤ K ^ p₁ * K ^ p₂ :=
    hK.mono fun i hK k k' hk => (hK k k' hk).mono fun B hB => by
      rw [abs_mul, abs_pow, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hB.1 _)
        (pow_le_pow_left₀ (abs_nonneg _) hB.2 _) (pow_nonneg (abs_nonneg _) _)
        (pow_nonneg ((abs_nonneg _).trans hB.1) _)
  have hmul : ∀ k k' : ℕ, k ≠ k' →
      Tendsto (fun i =>
        ∫ B, (∏ q, (offDiag[n, B] q).1 ^ m₁ q * (offDiag[n, B] q).2 ^ m₂ q) *
          ((B k k').1 ^ p₁ * (B k k').2 ^ p₂) ∂(μ i).toMeasure) l
        (𝓝 (∫ B, (∏ q, (offDiag[n, B] q).1 ^ m₁ q * (offDiag[n, B] q).2 ^ m₂ q) *
          ((B k k').1 ^ p₁ * (B k k').2 ^ p₂) ∂ν.toMeasure)) := fun k k' hk =>
    (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl
      (K := (∏ q, K ^ m₁ q * K ^ m₂ q) * (K ^ p₁ * K ^ p₂)) (by fun_prop) (by
        filter_upwards [hoff, hpow] with i hoff hpow
        filter_upwards [hoff, hpow k k' hk] with B h1 h2
        exact abs_mul_le_mul_of_abs_le h1 h2)).2
  have h1 := (hmul j n j.2.ne).const_mul (n : ℝ)
  have h2 := (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl (by fun_prop) hoff).2.mul
    (ProbabilityMeasure.tendsto_integral_of_ae_abs_le hl (by fun_prop)
      (hpow.mono fun i h => h 0 1 zero_ne_one)).2
  have h3 := tendsto_finsetSum (univ.erase j) fun k hk => hmul j k fun hjk =>
    ne_of_mem_erase hk (Fin.ext hjk.symm)
  exact sub_eq_zero.1 (tendsto_nhds_unique (h1.sub (h2.add h3))
    (h n j m₁ m₂ p₁ p₂ (Nat.pos_of_ne_zero hp)))

end ProbabilityTheory
