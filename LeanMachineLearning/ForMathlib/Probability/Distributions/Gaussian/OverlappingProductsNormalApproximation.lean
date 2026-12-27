/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.LocalDependence
import LeanMachineLearning.ForMathlib.Probability.Independence.IntegralIndepFun
import LeanMachineLearning.ForMathlib.Probability.Moments.OverlappingProducts

/-!
# Normal approximation of sums of products over overlapping index sets

Let `ξ e` be independent random variables with values in `[0, 1]` and means `p e`, let `E i` be
finite sets of at most `k` indices, and `Y i = ∏ e ∈ E i, ξ e`. The sum `∑ i, Y i` is close to a
Gaussian variable if the sets do not overlap too much. The condition is a bound `D` for
`∑ i, ∏ e ∈ E i \ H, p e`, over the sets `E i` that meet a given set `H` of at most `3 k` indices:
this is the expected number of `i` with `Y i = 1` near `H`, if all variables in `H` are `1`.

The proof uses Stein's method for sums with dependency neighbourhoods, from Tau Ceti. Its error
terms are sums over three and four sets `E i`, each of which meets the union of the previous ones.
Adding one set to such a chain costs a factor `D`, so these sums are at most `M D ^ 2` and
`M D ^ 3` up to constants, where `M` is the mean of `∑ i, Y i`.

## Main results

* `Finset.sum_prod_union_le`, `Finset.sum_sum_prod_union_le`: the cost of adding one or two sets.
* `ProbabilityTheory.iIndepFun.wassersteinEDist_map_sum_prod_le`: the normal approximation in the
  `1`-Wasserstein distance, with explicit constants.

## References

* R. van Handel, *Probability in High Dimension*, Problem 9.8(b)–(e), for the number of triangles
  of a random graph.
* A. D. Barbour, M. Karoński, A. Ruciński, *A central limit theorem for decomposable random
  variables with applications to random graphs*, J. Combin. Theory Ser. B 47 (1989), 125–145,
  the source of that problem.
-/

open MeasureTheory Finset

public section

namespace Finset

variable {ι κ R : Type*} [DecidableEq ι] [Fintype κ] [CommSemiring R] [PartialOrder R]
  [IsOrderedRing R] {E : κ → Finset ι} {p : ι → R} {D : R} {k : ℕ}

/-- Adding to `H` one more set of the family that meets it multiplies the weight by at most `D`. -/
theorem sum_prod_union_le {H : Finset ι} (hp : ∀ e, 0 ≤ p e)
    (hD : ∑ i with ¬Disjoint (E i) H, ∏ e ∈ E i \ H, p e ≤ D) :
    ∑ i with ¬Disjoint (E i) H, ∏ e ∈ H ∪ E i, p e ≤ (∏ e ∈ H, p e) * D := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hD (prod_nonneg fun e _ ↦ hp e))
  rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [← prod_union disjoint_sdiff, union_sdiff_self_eq_union]

/-- Adding to `H` a set that meets it, and then a set that meets the first one, multiplies the
weight by at most `D ^ 2`. -/
theorem sum_sum_prod_union_le {H : Finset ι} (hp : ∀ e, 0 ≤ p e) (hD0 : 0 ≤ D)
    (hk : ∀ i, #(E i) ≤ k) (hH : #H ≤ 2 * k)
    (hD : ∀ H : Finset ι, #H ≤ 3 * k → ∑ i with ¬Disjoint (E i) H, ∏ e ∈ E i \ H, p e ≤ D) :
    ∑ i with ¬Disjoint (E i) H, ∑ j with ¬Disjoint (E j) (E i), ∏ e ∈ H ∪ E i ∪ E j, p e ≤
      (∏ e ∈ H, p e) * D ^ 2 := by
  have hstep (i : κ) : ∑ j with ¬Disjoint (E j) (E i), ∏ e ∈ H ∪ E i ∪ E j, p e ≤
      (∏ e ∈ H ∪ E i, p e) * D := by
    have hcard : #(H ∪ E i) ≤ 3 * k := by
      have := card_union_le H (E i)
      have := hk i
      omega
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦
      prod_nonneg fun e _ ↦ hp e) (sum_prod_union_le hp (hD _ hcard))
    rw [mem_filter_univ] at hj ⊢
    exact fun h ↦ hj (h.mono_right subset_union_right)
  calc _ ≤ ∑ i with ¬Disjoint (E i) H, (∏ e ∈ H ∪ E i, p e) * D := sum_le_sum fun i _ ↦ hstep i
    _ ≤ (∏ e ∈ H, p e) * D * D := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_prod_union_le hp (hD H (by omega))) hD0
    _ = _ := by ring

end Finset

namespace ProbabilityTheory

variable {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {E : κ → Finset ι} {p : ι → ℝ} {D : ℝ} {k : ℕ} {X : κ → Ω → ℝ}

/-- `∏ e ∈ E i, ξ e - m i` is independent of the family of these variables over all sets `E j`
that do not meet `E i`. -/
private theorem iIndepFun.indepFun_prod_sub_neighbours [Fintype κ] [DecidableEq ι]
    {ξ : ι → Ω → ℝ} (hξ : iIndepFun ξ P)
    (hm : ∀ e, AEMeasurable (ξ e) P) (m : κ → ℝ) (i : κ) :
    IndepFun (fun ω ↦ ∏ e ∈ E i, ξ e ω - m i)
      (fun ω (j : {j // j ∉ ({j | ¬Disjoint (E j) (E i)} : Finset κ)}) ↦
        ∏ e ∈ E j, ξ e ω - m j) P := by
  have h := hξ.indepFun_finset_prod_of_disjoint hm (E := E) (A := {i})
    (B := {j | Disjoint (E j) (E i)}) (by simp [disjoint_comm])
  let φ (u : ({i} : Finset κ) → ℝ) : ℝ := u ⟨i, mem_singleton_self i⟩ - m i
  let ψ (u : ({j | Disjoint (E j) (E i)} : Finset κ) → ℝ)
      (j : {j // j ∉ ({j | ¬Disjoint (E j) (E i)} : Finset κ)}) : ℝ :=
    u ⟨j, by simpa using j.property⟩ - m j
  exact h.comp (φ := φ) (ψ := ψ) (by fun_prop) (by fun_prop)

/-- Products of two of the variables `∏ e ∈ E i, ξ e - m i` are independent if the unions of
their index sets are disjoint. -/
private theorem iIndepFun.indepFun_mul_prod_sub [DecidableEq ι] {ξ : ι → Ω → ℝ} (hξ : iIndepFun ξ P)
    (hm : ∀ e, AEMeasurable (ξ e) P) (m : κ → ℝ) {i j i' j' : κ}
    (hd : Disjoint (E i ∪ E j) (E i' ∪ E j')) :
    IndepFun (fun ω ↦ (∏ e ∈ E i, ξ e ω - m i) * (∏ e ∈ E j, ξ e ω - m j))
      (fun ω ↦ (∏ e ∈ E i', ξ e ω - m i') * (∏ e ∈ E j', ξ e ω - m j')) P := by
  classical
  have h := hξ.indepFun_finset_prod_of_disjoint hm (E := E) (A := {i, j}) (B := {i', j'}) (by
    simp only [disjoint_union_left, disjoint_union_right] at hd
    simp [hd])
  let φ (a b : κ) (u : ({a, b} : Finset κ) → ℝ) : ℝ :=
    (u ⟨a, mem_insert_self _ _⟩ - m a) *
      (u ⟨b, mem_insert_of_mem (mem_singleton_self b)⟩ - m b)
  have hφ (a b : κ) : Measurable (φ a b) := by fun_prop
  exact h.comp (hφ i j) (hφ i' j')

variable [IsProbabilityMeasure P]

/-- Products of variables bounded by `1` are integrable. -/
private theorem integrable_prod_abs (hXm : ∀ i, AEMeasurable (X i) P)
    (hX1 : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 1) {n : ℕ} (a : Fin n → κ) :
    Integrable (fun ω ↦ ∏ r, X (a r) ω) P := by
  refine .of_bound (Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦
    (hXm (a r)).aestronglyMeasurable) 1 ?_
  filter_upwards [ae_all_iff.2 fun r ↦ hX1 (a r)] with ω h
  rw [Real.norm_eq_abs, abs_prod]
  exact prod_le_one₀ (fun r _ ↦ abs_nonneg _) fun r _ ↦ h r

/-- The product of two variables bounded by `1` is square integrable. -/
private theorem memLp_two_mul (hXm : ∀ i, AEMeasurable (X i) P)
    (hX1 : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 1) (i j : κ) : MemLp (fun ω ↦ X i ω * X j ω) 2 P := by
  refine .of_bound ((hXm i).mul (hXm j)).aestronglyMeasurable 1 ?_
  filter_upwards [hX1 i, hX1 j] with ω h h'
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul h h' (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

variable [DecidableEq ι]

/-- The covariance of two products of two variables, one pair being indexed by `i, j` and the other
by `i', j'`. -/
private theorem covariance_mul_mul_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    (hXm : ∀ i, AEMeasurable (X i) P) (hX1 : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 1)
    (hmom : ∀ (n : ℕ) (a : Fin n → κ), ∫ ω, ∏ r, |X (a r) ω| ∂P ≤
      2 ^ n * ∏ e ∈ univ.biUnion fun r ↦ E (a r), p e)
    (hind : ∀ i j i' j', Disjoint (E i ∪ E j) (E i' ∪ E j') →
      IndepFun (fun ω ↦ X i ω * X j ω) (fun ω ↦ X i' ω * X j' ω) P) (i j i' j' : κ) :
    cov[fun ω ↦ X i ω * X j ω, fun ω ↦ X i' ω * X j' ω; P] ≤
      (if ¬Disjoint (E i') (E i ∪ E j) then 32 * ∏ e ∈ E i ∪ E j ∪ E i' ∪ E j', p e else 0) +
        if ¬Disjoint (E j') (E i ∪ E j) then 32 * ∏ e ∈ E i ∪ E j ∪ E i' ∪ E j', p e else 0 := by
  have hL := memLp_two_mul hXm hX1
  have h2 (i j : κ) : |∫ ω, X i ω * X j ω ∂P| ≤ 4 * ∏ e ∈ E i ∪ E j, p e := by
    have h := hmom 2 ![i, j]
    have hU : (univ.biUnion fun r ↦ E (![i, j] r)) = E i ∪ E j := by
      ext e
      simp [Fin.exists_fin_succ]
    rw [hU] at h
    norm_num [Fin.prod_univ_two] at h
    exact abs_integral_le_integral_abs.trans (by simpa only [abs_mul] using h)
  have h4 : |∫ ω, X i ω * X j ω * (X i' ω * X j' ω) ∂P| ≤
      16 * ∏ e ∈ E i ∪ E j ∪ E i' ∪ E j', p e := by
    have h := hmom 4 ![i, j, i', j']
    have hU : (univ.biUnion fun r ↦ E (![i, j, i', j'] r)) = E i ∪ E j ∪ E i' ∪ E j' := by
      ext e
      simp [Fin.exists_fin_succ]
    rw [hU] at h
    norm_num [Fin.prod_univ_four, -union_assoc] at h
    exact abs_integral_le_integral_abs.trans (by simpa only [abs_mul, mul_assoc] using h)
  set w := ∏ e ∈ E i ∪ E j ∪ E i' ∪ E j', p e with hw
  have hw0 : 0 ≤ w := prod_nonneg fun e _ ↦ hp e
  by_cases hd : Disjoint (E i ∪ E j) (E i' ∪ E j')
  · rw [(hind i j i' j' hd).covariance_eq_zero (hL i j) (hL i' j')]
    positivity
  have hle : cov[fun ω ↦ X i ω * X j ω, fun ω ↦ X i' ω * X j' ω; P] ≤ 32 * w := by
    have hprod : (4 * ∏ e ∈ E i ∪ E j, p e) * (4 * ∏ e ∈ E i' ∪ E j', p e) ≤ 16 * w := by
      have h := prod_mul_prod_le_prod_union (s := E i ∪ E j) (t := E i' ∪ E j')
        (fun e _ ↦ hp e) fun e _ ↦ hp1 e
      rw [← union_assoc] at h
      linarith
    have hm := (abs_mul (∫ ω, X i ω * X j ω ∂P) (∫ ω, X i' ω * X j' ω ∂P)).trans_le
      (mul_le_mul (h2 i j) (h2 i' j') (abs_nonneg _) ((abs_nonneg _).trans (h2 i j)))
    rw [covariance_eq_sub (hL i j) (hL i' j')]
    simp only [Pi.mul_apply]
    linarith [(abs_le.1 h4).2, (abs_le.1 hm).1]
  rw [disjoint_union_right, not_and_or, disjoint_comm, disjoint_comm (b := E j')] at hd
  rcases hd with hd | hd
  · rw [ite_eq_left hd]
    exact hle.trans (le_add_of_nonneg_right (by positivity))
  · rw [ite_eq_left hd]
    exact hle.trans (le_add_of_nonneg_left (by positivity))

variable [Fintype κ]

/-- The remainder term of the normal approximation. -/
private theorem sum_integral_abs_mul_sum_sq_le (hp : ∀ e, 0 ≤ p e) (hD0 : 0 ≤ D)
    (hk : ∀ i, #(E i) ≤ k)
    (hD : ∀ H : Finset ι, #H ≤ 3 * k → ∑ i with ¬Disjoint (E i) H, ∏ e ∈ E i \ H, p e ≤ D)
    (hXm : ∀ i, AEMeasurable (X i) P) (hX1 : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 1)
    (hmom : ∀ (n : ℕ) (a : Fin n → κ), ∫ ω, ∏ r, |X (a r) ω| ∂P ≤
      2 ^ n * ∏ e ∈ univ.biUnion fun r ↦ E (a r), p e) :
    ∑ i, ∫ ω, |X i ω| * (∑ j with ¬Disjoint (E j) (E i), X j ω) ^ 2 ∂P ≤
      8 * ((∑ i, ∏ e ∈ E i, p e) * D ^ 2) := by
  have hint (i j l : κ) : Integrable (fun ω ↦ |X i ω| * |X j ω| * |X l ω|) P := by
    simpa [Fin.prod_univ_three, abs_mul] using (integrable_prod_abs hXm hX1 ![i, j, l]).abs
  have h3 (i j l : κ) : ∫ ω, |X i ω| * |X j ω| * |X l ω| ∂P ≤
      8 * ∏ e ∈ E i ∪ E j ∪ E l, p e := by
    have h := hmom 3 ![i, j, l]
    have hU : (univ.biUnion fun r ↦ E (![i, j, l] r)) = E i ∪ E j ∪ E l := by
      ext e
      simp [Fin.exists_fin_succ]
    rw [hU] at h
    norm_num [Fin.prod_univ_three, -union_assoc] at h
    exact h
  have hterm (i : κ) : ∫ ω, |X i ω| * (∑ j with ¬Disjoint (E j) (E i), X j ω) ^ 2 ∂P ≤
      ∑ j with ¬Disjoint (E j) (E i), ∑ l with ¬Disjoint (E l) (E i),
        8 * ∏ e ∈ E i ∪ E j ∪ E l, p e := by
    calc _ ≤ ∫ ω, ∑ j with ¬Disjoint (E j) (E i), ∑ l with ¬Disjoint (E l) (E i),
          |X i ω| * |X j ω| * |X l ω| ∂P := by
          refine integral_mono_of_nonneg (.of_forall fun ω ↦ by positivity)
            (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hint i j l)
            (.of_forall fun ω ↦ ?_)
          have h := pow_le_pow_left₀ (abs_nonneg _)
            (abs_sum_le_sum_abs (fun j ↦ X j ω) {j | ¬Disjoint (E j) (E i)}) 2
          rw [sq_abs] at h
          refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (le_of_eq ?_)
          rw [sq, sum_mul_sum]
          simp only [mul_sum, mul_assoc]
      _ ≤ _ := by
          rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun l _ ↦ hint i j l]
          refine sum_le_sum fun j _ ↦ ?_
          rw [integral_finsetSum _ fun l _ ↦ hint i j l]
          exact sum_le_sum fun l _ ↦ h3 i j l
  have hinner (i j : κ) : ∑ l with ¬Disjoint (E l) (E i), ∏ e ∈ E i ∪ E j ∪ E l, p e ≤
      (∏ e ∈ E i ∪ E j, p e) * D := by
    have hcard : #(E i ∪ E j) ≤ 3 * k :=
      (card_union_le _ _).trans ((add_le_add (hk i) (hk j)).trans (by omega))
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l _ _ ↦
      prod_nonneg fun e _ ↦ hp e) (sum_prod_union_le hp (hD _ hcard))
    rw [mem_filter_univ] at hl ⊢
    exact fun h ↦ hl (h.mono_right subset_union_left)
  rw [sum_mul, mul_sum]
  refine sum_le_sum fun i _ ↦ (hterm i).trans ?_
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc _ ≤ ∑ j with ¬Disjoint (E j) (E i), (∏ e ∈ E i ∪ E j, p e) * D :=
        sum_le_sum fun j _ ↦ hinner i j
    _ ≤ (∏ e ∈ E i, p e) * D * D := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          (sum_prod_union_le hp (hD _ ((hk i).trans (by omega)))) hD0
    _ = _ := by ring

/-- The variance term of the normal approximation. -/
private theorem variance_sum_mul_sum_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) (hD0 : 0 ≤ D)
    (hk : ∀ i, #(E i) ≤ k)
    (hD : ∀ H : Finset ι, #H ≤ 3 * k → ∑ i with ¬Disjoint (E i) H, ∏ e ∈ E i \ H, p e ≤ D)
    (hXm : ∀ i, AEMeasurable (X i) P) (hX1 : ∀ i, ∀ᵐ ω ∂P, |X i ω| ≤ 1)
    (hmom : ∀ (n : ℕ) (a : Fin n → κ), ∫ ω, ∏ r, |X (a r) ω| ∂P ≤
      2 ^ n * ∏ e ∈ univ.biUnion fun r ↦ E (a r), p e)
    (hind : ∀ i j i' j', Disjoint (E i ∪ E j) (E i' ∪ E j') →
      IndepFun (fun ω ↦ X i ω * X j ω) (fun ω ↦ X i' ω * X j' ω) P) :
    Var[fun ω ↦ ∑ i, X i ω * ∑ j with ¬Disjoint (E j) (E i), X j ω; P] ≤
      64 * ((∑ i, ∏ e ∈ E i, p e) * D ^ 3) := by
  have hL := memLp_two_mul hXm hX1
  have hpair (i j : κ) : ∑ i', ∑ j' with ¬Disjoint (E j') (E i'),
      cov[fun ω ↦ X i ω * X j ω, fun ω ↦ X i' ω * X j' ω; P] ≤
        64 * ((∏ e ∈ E i ∪ E j, p e) * D ^ 2) := by
    have hcard : #(E i ∪ E j) ≤ 2 * k :=
      (card_union_le _ _).trans ((add_le_add (hk i) (hk j)).trans (by omega))
    have hS := sum_sum_prod_union_le hp hD0 hk hcard hD
    have hS' : ∑ i', ∑ j' with ¬Disjoint (E j') (E i'), (if ¬Disjoint (E j') (E i ∪ E j) then
        32 * ∏ e ∈ E i ∪ E j ∪ E i' ∪ E j', p e else 0) =
        ∑ i', ∑ j' with ¬Disjoint (E j') (E i'), (if ¬Disjoint (E i') (E i ∪ E j) then
        32 * ∏ e ∈ E i ∪ E j ∪ E i' ∪ E j', p e else 0) := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
      have hab : Disjoint (E a) (E b) ↔ Disjoint (E b) (E a) := disjoint_comm
      simp only [hab, union_right_comm _ (E b) (E a)]
    have hS1 : ∑ i', ∑ j' with ¬Disjoint (E j') (E i'), (if ¬Disjoint (E i') (E i ∪ E j) then
        32 * ∏ e ∈ E i ∪ E j ∪ E i' ∪ E j', p e else 0) ≤
        32 * ((∏ e ∈ E i ∪ E j, p e) * D ^ 2) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hS (by norm_num))
      rw [mul_sum, sum_filter]
      refine sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> simp [mul_sum]
    refine (sum_le_sum fun i' _ ↦ sum_le_sum fun j' _ ↦
      covariance_mul_mul_le hp hp1 hXm hX1 hmom hind i j i' j').trans ?_
    simp only [sum_add_distrib]
    linarith
  simp only [mul_sum]
  rw [variance_fun_sum fun i ↦ memLp_finsetSum _ fun j _ ↦ hL i j]
  calc _ = ∑ i, ∑ j with ¬Disjoint (E j) (E i), ∑ i', ∑ j' with ¬Disjoint (E j') (E i'),
          cov[fun ω ↦ X i ω * X j ω, fun ω ↦ X i' ω * X j' ω; P] := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun i' _ ↦
          covariance_fun_sum_fun_sum' (fun j _ ↦ hL i j) fun j' _ ↦ hL i' j'
    _ ≤ ∑ i, ∑ j with ¬Disjoint (E j) (E i), 64 * ((∏ e ∈ E i ∪ E j, p e) * D ^ 2) :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hpair i j
    _ ≤ ∑ i, 64 * ((∏ e ∈ E i, p e) * D) * D ^ 2 := by
        refine sum_le_sum fun i _ ↦ ?_
        have h := sum_prod_union_le hp (hD (E i) ((hk i).trans (by omega)))
        simp only [← mul_sum, ← sum_mul]
        nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg D)]
    _ = _ := by
        simp only [← mul_sum, ← sum_mul]
        ring

/-- **Normal approximation of a sum of products over overlapping index sets.** Let `ξ e` be
independent with values in `[0, 1]` and means `p e`, let `E i` be finite sets of at most `k`
indices, and `Y i = ∏ e ∈ E i, ξ e`. Suppose that `∑ i, ∏ e ∈ E i \ H, p e ≤ D`, the sum being
over the `i` such that `E i` meets `H`, for all sets `H` of at most `3 k` indices. If `∑ i, Y i`
has mean `M = ∑ i, ∏ e ∈ E i, p e` and variance `σ ^ 2 > 0`, then the law of `(∑ i, Y i - M) / σ`
is within `8 M D ^ 2 / σ ^ 3 + 8 √(M D ^ 3) / σ ^ 2` of the standard Gaussian law, in the
`1`-Wasserstein distance. -/
theorem iIndepFun.wassersteinEDist_map_sum_prod_le {ξ : ι → Ω → ℝ} (hξ : iIndepFun ξ P)
    (hm : ∀ e, AEMeasurable (ξ e) P) (h01 : ∀ e, ∀ᵐ ω ∂P, ξ e ω ∈ Set.Icc (0 : ℝ) 1)
    (hk : ∀ i, #(E i) ≤ k)
    (hD : ∀ H : Finset ι, #H ≤ 3 * k →
      ∑ i with ¬Disjoint (E i) H, ∏ e ∈ E i \ H, P[ξ e] ≤ D)
    {σ : ℝ} (hσ : 0 < σ) (hvar : Var[fun ω ↦ ∑ i, ∏ e ∈ E i, ξ e ω; P] = σ ^ 2) :
    TauCeti.wassersteinEDist 1
        (P.map fun ω ↦ (∑ i, ∏ e ∈ E i, ξ e ω - ∑ i, ∏ e ∈ E i, P[ξ e]) / σ)
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (8 * ((∑ i, ∏ e ∈ E i, P[ξ e]) * D ^ 2) / σ ^ 3 +
        8 * √((∑ i, ∏ e ∈ E i, P[ξ e]) * D ^ 3) / σ ^ 2) := by
  have hp0 (e : ι) : 0 ≤ P[ξ e] := integral_nonneg_of_ae ((h01 e).mono fun ω h ↦ h.1)
  have hp1 (e : ι) : P[ξ e] ≤ 1 := by
    simpa using integral_mono_of_nonneg ((h01 e).mono fun ω h ↦ h.1) (integrable_const (1 : ℝ))
      ((h01 e).mono fun ω h ↦ h.2)
  have hD0 : 0 ≤ D := by simpa using hD ∅ (by simp)
  set m : κ → ℝ := fun i ↦ ∏ e ∈ E i, P[ξ e] with hmdef
  have hm0 (i : κ) : 0 ≤ m i := prod_nonneg fun e _ ↦ hp0 e
  have hm1 (i : κ) : m i ≤ 1 := prod_le_one₀ (fun e _ ↦ hp0 e) fun e _ ↦ hp1 e
  set X : κ → Ω → ℝ := fun i ω ↦ ∏ e ∈ E i, ξ e ω - m i with hX
  have hYm (i : κ) : AEMeasurable (fun ω ↦ ∏ e ∈ E i, ξ e ω) P :=
    Finset.aemeasurable_fun_prod _ fun e _ ↦ hm e
  have hXm (i : κ) : AEMeasurable (X i) P := (hYm i).sub_const _
  have hX1 (i : κ) : ∀ᵐ ω ∂P, |X i ω| ≤ 1 := by
    filter_upwards [ae_prod_mem_Icc fun e (_ : e ∈ E i) ↦ h01 e] with ω h
    exact abs_le.2 ⟨by linarith [h.1, hm1 i], by linarith [h.2, hm0 i]⟩
  have hX4 (i : κ) : MemLp (X i) 4 P := .of_bound (hXm i).aestronglyMeasurable 1 (hX1 i)
  have hYi (i : κ) : Integrable (fun ω ↦ ∏ e ∈ E i, ξ e ω) P := by
    refine (((hX4 i).integrable (by norm_num)).add (integrable_const (m i))).congr
      (.of_forall fun ω ↦ ?_)
    simp [hX]
  have hc (i : κ) : P[X i] = 0 := by
    rw [hX, integral_sub (hYi i) (integrable_const _), hξ.integral_finsetProd _ fun e _ ↦ hm e]
    simp [hmdef]
  have hmom (n : ℕ) (a : Fin n → κ) : ∫ ω, ∏ r, |X (a r) ω| ∂P ≤
      2 ^ n * ∏ e ∈ univ.biUnion fun r ↦ E (a r), P[ξ e] := by
    simpa using hξ.integral_prod_abs_sub_le (E := fun r ↦ E (a r)) hm h01 univ
  have hsum (ω : Ω) : ∑ i, X i ω = ∑ i, ∏ e ∈ E i, ξ e ω - ∑ i, m i := sum_sub_distrib _ _
  have hvar' : Var[fun ω ↦ ∑ i, X i ω; P] = σ ^ 2 := by
    simp only [hsum]
    rw [variance_sub_const (Finset.aemeasurable_fun_sum _ fun i _ ↦ hYm i).aestronglyMeasurable,
      hvar]
  have h := TauCeti.Probability.wassersteinEDist_map_sum_le_of_dependencyNeighbourhoods
    (N := fun i ↦ {j | ¬Disjoint (E j) (E i)}) hX4 hc
    (hξ.indepFun_prod_sub_neighbours hm m) hσ hvar'
  simp only [hsum] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_))
  · exact div_le_div_of_nonneg_right
      (sum_integral_abs_mul_sum_sq_le hp0 hD0 hk hD hXm hX1 hmom) (by positivity)
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hV := Real.sqrt_le_sqrt (variance_sum_mul_sum_le hp0 hp1 hD0 hk hD hXm hX1 hmom
      fun i j i' j' ↦ hξ.indepFun_mul_prod_sub hm m)
    rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)] at hV
    have h1 : √(2 / Real.pi) ≤ 1 :=
      Real.sqrt_le_one.2 ((div_le_one Real.pi_pos).2 Real.two_le_pi)
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) h1).trans hV

end ProbabilityTheory
