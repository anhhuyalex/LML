/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.PosSemidef
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.PointDuplication
public import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.Identities
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.GhirlandaGuerra.RandomMeasure
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture

/-!
# Ultrametricity

Let `σ` be an i.i.d. sample from a random measure, and let `R l l' = K (σ l) (σ l')` for a positive
semidefinite kernel `K`.  If the law of `R` satisfies the Ghirlanda–Guerra identities, then `R` is
ultrametric: `R l₁ l₂ ≥ min (R l₁ l₃) (R l₂ l₃)` for all distinct `l₁`, `l₂`, `l₃`.

## Main declarations

* `ProbabilityTheory.GhirlandaGuerra.measure_forall_mem_groups_ne_zero`: a configuration of `r`
  points can be enlarged to a configuration of groups of points.
* `ProbabilityTheory.GhirlandaGuerra.ae_min_le`: Theorem 2.14.
* `ProbabilityTheory.GhirlandaGuerra.ae_min_inner_le`: the case of a Hilbert space.

## Proof

Suppose that `(a, b, c)` with `a < min b c` is in the support of the law of `(R 0 1, R 0 2, R 1 2)`.
By Theorem 2.20 each of the three points can be duplicated many times, so that the overlaps between
the groups are close to `a`, `b`, `c` and the overlaps inside a group are not much larger than
`max b c`.  If `b ≤ c`, the averages of the groups `1` and `2` are then close to each other, so they
have almost the same scalar product with the average of group `0`.  But these scalar products are
close to `a` and `b`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.5, Theorem 2.14.
-/

@[expose] public section

open MeasureTheory Function Finset Filter Topology

namespace ProbabilityTheory

section Groups

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)]
  {K : X → X → E} {Λ : Measure (ℕ → ℕ → E)}

/-- **Groups of replicas.**  Let `g` assign a group to every replica, such that every replica
`n ≥ r` is in the group of a previous one, and let `U i j` be sets with `U i j ⊆ U i i`.  If with
positive probability the overlaps `R l l'` of the first `r` replicas are in `U (g l) (g l')` for all
`l ≠ l'`, then this holds with positive probability for any number `n ≥ r` of replicas.  This is the
repeated use of Theorem 2.20. -/
theorem GhirlandaGuerra.measure_forall_mem_groups_ne_zero [MeasurableEq E] (hG : Measurable G)
    (hK : Measurable (uncurry K)) (hsymm : ∀ x y, K x y = K y x)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) (h : GhirlandaGuerra Λ) {ι : Type*} {U : ι → ι → Set E}
    (hUm : ∀ i j, MeasurableSet (U i j)) (hU : ∀ i j, U i j ⊆ U i i) {g : ℕ → ι} {r : ℕ}
    (hr : 2 ≤ r) (hg : ∀ n, r ≤ n → ∃ k < n, g k = g n)
    (h0 : Λ {R | ∀ l < r, ∀ l' < r, l ≠ l' → R l l' ∈ U (g l) (g l')} ≠ 0) {n : ℕ} (hn : r ≤ n) :
    Λ {R | ∀ l < n, ∀ l' < n, l ≠ l' → R l l' ∈ U (g l) (g l')} ≠ 0 := by
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    obtain ⟨k, hk, hkn⟩ := hg n hn
    let D : Set ({p : Fin n × Fin n // p.1 ≠ p.2} → E) :=
      {x | ∀ p, x p ∈ U (g p.val.1) (g p.val.2)}
    have hD : MeasurableSet D := by
      simp only [D, Set.ofPred_forall]
      exact MeasurableSet.iInter fun p => measurable_pi_apply p (hUm _ _)
    have hDiff : ∀ R : ℕ → ℕ → E, offDiag[n, R] ∈ D ↔
        ∀ l < n, ∀ l' < n, l ≠ l' → R l l' ∈ U (g l) (g l') := fun R =>
      ⟨fun hR l hl l' hl' hne => hR ⟨(⟨l, hl⟩, ⟨l', hl'⟩), fun h => hne (congrArg Fin.val h)⟩,
        fun hR p => hR _ p.val.1.isLt _ p.val.2.isLt fun h => p.property (Fin.ext h)⟩
    have h1 := h.measure_duplicate_ne_zero hG hK hΛ (hr.trans hn) ⟨k, hk⟩ (hUm (g k) (g k)).compl hD
      (fun R hR l hl => not_not.2 (hU _ _ (hR ⟨(⟨k, hk⟩, l), hl.symm⟩)))
      (by simpa only [hDiff] using ih)
    refine fun hzero => h1 (measure_mono_null_ae ?_ hzero)
    filter_upwards [ae_symm_of_eq_map_bind hK hsymm hΛ] with R hR ⟨h2, h3, h4⟩
    replace h2 := (hDiff R).1 h2
    replace h3 := (hDiff fun l l' => R (update id k n l) (update id k n l')).1 h3
    have h4' : R k n ∈ U (g k) (g k) := not_not.1 h4
    have h5 : ∀ l < n, l ≠ k → R l n ∈ U (g l) (g n) ∧ R n l ∈ U (g n) (g l) := fun l hl hlk => by
      have a1 := h3 l hl k hk hlk
      have a2 := h3 k hk l hl hlk.symm
      simp only [update_self, update_of_ne hlk, id] at a1 a2
      exact ⟨hkn ▸ a1, hkn ▸ a2⟩
    intro l hl l' hl' hne
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with hl' | rfl
    · exact h2 l hl l' hl' hne
    · by_cases hlk : l = k
      · subst hlk; rwa [← hkn]
      · exact (h5 l hl hlk).1
    · by_cases hlk : l' = k
      · subst hlk; rwa [← hkn, hR]
      · exact (h5 l' hl' hlk).2
    · exact absurd rfl hne

end Groups

section Ultrametric

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → Measure X} [∀ ω, IsProbabilityMeasure (G ω)]
  {K : X → X → ℝ} {Λ : Measure (ℕ → ℕ → ℝ)}

/-- If the overlaps of three points are close to `a ≤ min b c`, `b` and `c` with positive
probability, then there are three groups of `m` points with the same overlaps between the groups,
and with overlaps inside each group that are not much larger than `max b c`. -/
private theorem GhirlandaGuerra.exists_three_groups (hG : Measurable G)
    (hK : Measurable (uncurry K))
    (hsymm : ∀ x y, K x y = K y x)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) (h : GhirlandaGuerra Λ) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ᵐ x ∂G ω, K x x ≤ C) {a b c : ℝ} (ha : a ≤ min b c) {ε : ℝ}
    (habc : Λ {R | |R 0 1 - a| < ε ∧ |R 0 2 - b| < ε ∧ |R 1 2 - c| < ε} ≠ 0) (m : ℕ) :
    ∃ x : Fin 3 → Fin m → X, (∀ g i, K (x g i) (x g i) ≤ C) ∧
      (∀ i j, |K (x 0 i) (x 1 j) - a| < ε) ∧ (∀ i j, |K (x 0 i) (x 2 j) - b| < ε) ∧
      (∀ i j, |K (x 1 i) (x 2 j) - c| < ε) ∧
      ∀ g i j, i ≠ j → K (x g i) (x g j) < max b c + ε := by
  let V : Fin 3 → Fin 3 → ℝ := !![0, a, b; a, 0, c; b, c, 0]
  let U : Fin 3 → Fin 3 → Set ℝ := fun i j =>
    if i = j then Set.Iio (max b c + ε) else {y | |y - V i j| < ε}
  have hUm : ∀ i j, MeasurableSet (U i j) := fun i j => by
    simp only [U]
    split_ifs
    · exact measurableSet_Iio
    · exact measurableSet_lt (by fun_prop) measurable_const
  have hV : ∀ i j, i ≠ j → V i j ≤ max b c := fun i j hij => by
    have h1 := ha.trans min_le_max
    fin_cases i <;> fin_cases j <;> simp_all [V]
  have hU : ∀ i j, U i j ⊆ U i i := fun i j y hy => by
    by_cases hij : i = j
    · rwa [← hij] at hy
    · simp only [U, hij, ite_false, Set.mem_ofPred_eq] at hy
      simp only [U, ite_true, Set.mem_Iio]
      linarith [(abs_lt.1 hy).2, hV i j hij]
  let g : ℕ → Fin 3 := fun l => Fin.ofNat 3 l
  have hbase : Λ {R | ∀ l < 3, ∀ l' < 3, l ≠ l' → R l l' ∈ U (g l) (g l')} ≠ 0 := by
    refine fun hzero => habc (measure_mono_null_ae ?_ hzero)
    filter_upwards [ae_symm_of_eq_map_bind hK hsymm hΛ] with R hR ⟨h1, h2, h3⟩ l hl l' hl' hne
    have h1' := hR 0 1 ▸ h1
    have h2' := hR 0 2 ▸ h2
    have h3' := hR 1 2 ▸ h3
    interval_cases l <;> interval_cases l' <;>
      first | contradiction | exact h1 | exact h2 | exact h3 | exact h1' | exact h2' | exact h3'
  have hgroups := h.measure_forall_mem_groups_ne_zero hG hK hsymm hΛ hUm hU (g := g) (by norm_num)
    (fun n hn => ⟨n - 3, by omega, by simp [g, Fin.ext_iff]; omega⟩) hbase
    (show 3 ≤ 3 * m + 3 by omega)
  have hT : MeasurableSet {R : ℕ → ℕ → ℝ | ∀ l < 3 * m + 3, ∀ l' < 3 * m + 3, l ≠ l' →
      R l l' ∈ U (g l) (g l')} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun l => .iInter fun _ => .iInter fun l' => .iInter fun _ => .iInter fun _ =>
      (show Measurable fun R : ℕ → ℕ → ℝ => R l l' by fun_prop) (hUm _ _)
  rw [hΛ] at hgroups
  have hne := fun h0 => hgroups ((Measure.map_apply (measurable_array_of_uncurry hK) hT).trans h0)
  obtain ⟨σ, hσ, hσC⟩ := ((frequently_ae_mem_iff.2 hne).and_eventually
    (Measure.ae_bind_infinitePi_forall_mem (ι := ℕ) hG
      (measurableSet_le (hK.comp (measurable_id.prodMk measurable_id)) measurable_const)
        hC)).exists
  have hg : ∀ (q : Fin 3) (i : Fin m), g (3 * i + q) = q := fun q i => by
    simp [g, Fin.ext_iff]
  have hσ' : ∀ (q q' : Fin 3) (i j : Fin m), (q ≠ q' ∨ i ≠ j) →
      K (σ (3 * i + q)) (σ (3 * j + q')) ∈ U q q' := fun q q' i j hij => by
    have := hσ (3 * i + q) (by omega) (3 * j + q') (by omega) (by omega)
    rwa [hg, hg] at this
  refine ⟨fun q i => σ (3 * i + q), fun q i => hσC _, fun i j => hσ' 0 1 i j (.inl (by decide)),
    fun i j => hσ' 0 2 i j (.inl (by decide)), fun i j => hσ' 1 2 i j (.inl (by decide)),
    fun q i j hij => ?_⟩
  simpa only [U, ite_true, Set.mem_Iio] using hσ' q q i j (.inr hij)

omit [MeasurableSpace X] in
/-- The inequality for the averages of three groups of `m + 1` points whose overlaps are close to
`a`, `b` and `c` between the groups and at most `c + ε` inside them. -/
private theorem zero_le_of_three_groups
    (hpsd : ∀ (k : ℕ) (x : Fin k → X), (Matrix.of fun i j => K (x i) (x j)).PosSemidef)
    {m : ℕ} (x : Fin 3 → Fin (m + 1) → X) {C a b c ε : ℝ} (hC : ∀ g i j, K (x g i) (x g j) ≤ C)
    (h01 : ∀ i j, |K (x 0 i) (x 1 j) - a| < ε) (h02 : ∀ i j, |K (x 0 i) (x 2 j) - b| < ε)
    (h12 : ∀ i j, |K (x 1 i) (x 2 j) - c| < ε)
    (hd : ∀ g i j, i ≠ j → K (x g i) (x g j) < c + ε) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ C + 2 * s * ((a + ε) - (b - ε)) +
      s ^ 2 * (2 * ((c + ε) - (c - ε)) + 2 * (C - (c + ε)) / (m + 1 : ℕ)) := by
  have hp : (Matrix.of fun p q : Fin 3 × Fin (m + 1) =>
      K (x p.1 p.2) (x q.1 q.2)).PosSemidef := by
    have := (hpsd _ ((fun p : Fin 3 × Fin (m + 1) => x p.1 p.2) ∘
      (Fintype.equivFin _).symm)).submatrix (Fintype.equivFin _)
    convert this using 1
    ext p q
    simp
  refine hp.add_mul_sub_add_sq_mul_nonneg_of_three_groups (Nat.succ_ne_zero m) (fun i j => ?_)
    (fun i j => ?_) (fun i j => ?_) (fun g i j => hC g i j) (fun g i j hij => (hd g i j hij).le) hs
  · simp only [Matrix.of_apply]; linarith [abs_lt.1 (h01 i j)]
  · simp only [Matrix.of_apply]; linarith [abs_lt.1 (h02 i j)]
  · simp only [Matrix.of_apply]; linarith [abs_lt.1 (h12 i j)]

/-- If `(a, b, c)` is in the support of the law of `(R 0 1, R 0 2, R 1 2)`, then `min b c ≤ a`. -/
theorem GhirlandaGuerra.min_le_of_forall_measure_ne_zero (hG : Measurable G)
    (hK : Measurable (uncurry K))
    (hpsd : ∀ (k : ℕ) (x : Fin k → X), (Matrix.of fun i j => K (x i) (x j)).PosSemidef)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) (h : GhirlandaGuerra Λ) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ᵐ x ∂G ω, K x x ≤ C) {a b c : ℝ}
    (habc : ∀ ε > 0, Λ {R | |R 0 1 - a| < ε ∧ |R 0 2 - b| < ε ∧ |R 1 2 - c| < ε} ≠ 0) :
    min b c ≤ a := by
  have hsymm : ∀ x y, K x y = K y x := fun x y => by
    simpa using (hpsd 2 ![x, y]).isHermitian.apply 1 0
  by_contra! hlt
  -- samples with entries close to `a`, `b`, `c` between three groups of `m` points
  have key : ∀ ε > 0, ∀ m : ℕ, ∃ x : Fin 3 → Fin m → X, (∀ g i, K (x g i) (x g i) ≤ C) ∧
      (∀ i j, |K (x 0 i) (x 1 j) - a| < ε) ∧ (∀ i j, |K (x 0 i) (x 2 j) - b| < ε) ∧
      (∀ i j, |K (x 1 i) (x 2 j) - c| < ε) ∧
      ∀ g i j, i ≠ j → K (x g i) (x g j) < max b c + ε := fun ε hε m =>
    h.exists_three_groups hG hK hsymm hΛ hC hlt.le (habc ε hε) m
  set μ := min b c
  set C' := max C (max b c + 1)
  have hbound : ∀ s : ℝ, 0 ≤ s → ∀ m : ℕ, 0 ≤ C' + 2 * s * ((a + 1 / ((m : ℝ) + 1)) -
      (μ - 1 / ((m : ℝ) + 1))) + s ^ 2 * (2 * ((max b c + 1 / ((m : ℝ) + 1)) -
        (max b c - 1 / ((m : ℝ) + 1))) +
          2 * (C' - (max b c + 1 / ((m : ℝ) + 1))) / (m + 1 : ℕ)) := fun s hs m => by
    obtain ⟨x, hxC, h01, h02, h12, hxd⟩ := key (1 / ((m : ℝ) + 1)) (by positivity) (m + 1)
    have hε1 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hdiag : ∀ g i j, K (x g i) (x g j) ≤ C' := fun g i j => by
      by_cases hij : i = j
      · subst hij; exact (hxC g i).trans (le_max_left _ _)
      · exact ((hxd g i j hij).le.trans (by linarith)).trans (le_max_right _ _)
    rcases le_total b c with hbc | hbc
    · simp only [μ, min_eq_left hbc, max_eq_right hbc] at hxd ⊢
      exact zero_le_of_three_groups hpsd x hdiag h01 h02 h12 hxd hs
    · simp only [μ, min_eq_right hbc, max_eq_left hbc] at hxd ⊢
      exact zero_le_of_three_groups hpsd (fun g => x (Equiv.swap 0 1 g)) (fun g => hdiag _)
        (fun i j => hsymm (x 0 j) (x 1 i) ▸ h01 j i) h12 h02 (fun g => hxd _) hs
  -- let the groups grow
  have hlim : ∀ s : ℝ, 0 ≤ s → 0 ≤ C' + 2 * s * (a - μ) := fun s hs => by
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h1 := (((h0.const_add a).sub (h0.const_sub μ)).const_mul (2 * s)).const_add C'
    have h2 := ((((h0.const_add (max b c)).sub (h0.const_sub (max b c))).const_mul 2).add
      ((((h0.const_add (max b c)).const_sub C').const_mul 2).mul h0)).const_mul (s ^ 2)
    have h3 := h1.add h2
    simp only [add_zero, sub_zero, sub_self, mul_zero] at h3
    refine ge_of_tendsto h3 (Eventually.of_forall fun m => (hbound s hs m).trans_eq ?_)
    push_cast
    ring
  have h1 := hlim ((|C'| + 1) / (2 * (μ - a))) (by positivity)
  have h2 : 2 * ((|C'| + 1) / (2 * (μ - a))) * (a - μ) = -(|C'| + 1) := by
    field_simp
    ring
  linarith [le_abs_self C']

/-- **Theorem 2.14 (Panchenko): ultrametricity.**  Let `σ` be an i.i.d. sample from the random
measure `G`, let `K` be a positive semidefinite kernel that is bounded on the diagonal, and suppose
that the law `Λ` of the array `R l l' = K (σ l) (σ l')` satisfies the Ghirlanda–Guerra identities.
Then almost surely `R l₁ l₂ ≥ min (R l₁ l₃) (R l₂ l₃)` for all distinct `l₁`, `l₂`, `l₃`.

The kernel does not have to be continuous, and its values on the diagonal do not have to be
constant. -/
theorem GhirlandaGuerra.ae_min_le (hG : Measurable G) (hK : Measurable (uncurry K))
    (hpsd : ∀ (k : ℕ) (x : Fin k → X), (Matrix.of fun i j => K (x i) (x j)).PosSemidef)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => K (σ l) (σ l')) (h : GhirlandaGuerra Λ) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ᵐ x ∂G ω, K x x ≤ C) :
    ∀ᵐ R ∂Λ, ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂ := by
  -- three replicas
  have h3 : ∀ᵐ R ∂Λ, min (R 0 2) (R 1 2) ≤ R 0 1 := by
    let Y : (ℕ → ℕ → ℝ) → ℝ × ℝ × ℝ := fun R => (R 0 1, R 0 2, R 1 2)
    have hY : Measurable Y := by fun_prop
    have hs : MeasurableSet {y : ℝ × ℝ × ℝ | min y.2.1 y.2.2 ≤ y.1} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    refine (ae_map_iff hY.aemeasurable hs).1 ?_
    by_contra hne
    obtain ⟨⟨a, b, c⟩, hy, hsupp⟩ := Measure.nonempty_inter_support_of_pos
      (pos_iff_ne_zero.2 (show Λ.map Y {y | ¬ min y.2.1 y.2.2 ≤ y.1} ≠ 0 from hne))
    refine hy (h.min_le_of_forall_measure_ne_zero hG hK hpsd hΛ hC fun ε hε hzero => ?_)
    have hball : {y : ℝ × ℝ × ℝ | |y.1 - a| < ε ∧ |y.2.1 - b| < ε ∧ |y.2.2 - c| < ε} ∈
        𝓝 (a, b, c) := by
      filter_upwards [Metric.ball_mem_nhds (a, b, c) hε] with y hy
      simpa [Prod.dist_eq, Real.dist_eq] using hy
    have hbm : MeasurableSet
        {y : ℝ × ℝ × ℝ | |y.1 - a| < ε ∧ |y.2.1 - b| < ε ∧ |y.2.2 - c| < ε} := by measurability
    exact (Measure.mem_support_iff_forall _ |>.1 hsupp _ hball).ne'
      ((Measure.map_apply hY hbm).trans hzero)
  simp only [ae_all_iff]
  intro l₁ l₂ l₃ h12 h13 h23
  let e : ℕ → ℕ := fun m => if m = 0 then l₁ else if m = 1 then l₂ else if m = 2 then l₃ else
    m + l₁ + l₂ + l₃
  have he : Injective e := fun m m' h => by
    simp only [e] at h
    split_ifs at h <;> omega
  rw [← map_comp_injective_of_eq_map_bind hG hK hΛ he] at h3
  exact ae_of_ae_map (f := fun (R : ℕ → ℕ → ℝ) l l' => R (e l) (e l'))
    (Measurable.aemeasurable (by fun_prop)) h3

end Ultrametric

section Hilbert

open scoped RealInnerProductSpace

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {P : Measure Ω}
  [IsProbabilityMeasure P] {G : Ω → Measure H} [∀ ω, IsProbabilityMeasure (G ω)]
  {Λ : Measure (ℕ → ℕ → ℝ)}

/-- **Theorem 2.14 (Panchenko) for a Hilbert space.**  Let `G` be a random probability measure on a
separable Hilbert space, carried by a ball.  If the Gram matrix of an i.i.d. sample from `G`
satisfies the Ghirlanda–Guerra identities, then it is ultrametric. -/
theorem GhirlandaGuerra.ae_min_inner_le (hG : Measurable G)
    (hΛ : Λ = (P.bind fun ω => Measure.infinitePi fun _ : ℕ => G ω).map
      fun σ l l' => ⟪σ l, σ l'⟫) (h : GhirlandaGuerra Λ) {C : ℝ}
    (hC : ∀ᵐ ω ∂P, ∀ᵐ σ ∂G ω, ‖σ‖ ≤ C) :
    ∀ᵐ R ∂Λ, ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₁ ≠ l₃ → l₂ ≠ l₃ → min (R l₁ l₃) (R l₂ l₃) ≤ R l₁ l₂ :=
  h.ae_min_le (K := fun x y => ⟪x, y⟫) hG (by fun_prop) (fun k x => Matrix.posSemidef_gram ℝ x) hΛ
    (C := C ^ 2) (hC.mono fun ω hω => hω.mono fun x hx => by
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg x) hx 2)

end Hilbert

end ProbabilityTheory
