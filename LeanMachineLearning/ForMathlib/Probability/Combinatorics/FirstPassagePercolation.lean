/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Combinatorics.FriedgutKalai
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Fluctuations of first passage times

Give each edge of a finite graph, independently, the weight `b` with probability `p` and the
weight `a ≤ b` otherwise, `0 < a`. The first passage time `Z` is the minimal weight of a path in a
family `Γ`. If the weight of an edge matters for `Z`, then the edge belongs to every path of
minimal weight, as soon as its own weight is `a`. So on average only `L = b ℓ / (a (1 - p))` edges
matter, where `ℓ` is the number of edges of some path in `Γ`. If the graph has enough symmetries,
each edge matters only with small probability, and Talagrand's `L¹`-`L²` inequality bounds the
variance of `Z` by `L / log (k / L)`, up to constants, where `k` is the number of images of an
edge.

A graph with a family of paths enters only through the family `Γ` of finite sets of edges.

## Main definitions

* `ProbabilityTheory.torusWindingCycles`: the closed walks which wind around a discrete torus.

## Main results

* `ProbabilityTheory.variance_firstPassageTime_le`: the bound for any family with symmetries.
* `ProbabilityTheory.variance_firstPassageTime_torus_le`: families on the torus `(ℤ / m) ^ ι` which
  are invariant under translations.
* `ProbabilityTheory.variance_torus_circumference_le` and
  `ProbabilityTheory.variance_torus_circumference_le_div_log`: the circumference of the torus.

## References

* R. van Handel, *Probability in High Dimension*, Example 8.21.
* I. Benjamini, G. Kalai and O. Schramm, *First passage percolation has sublinear distance
  variance*, Annals of Probability 31 (2003), 1970-1978.
-/

public section

open Finset Function MeasureTheory unitInterval

namespace ProbabilityTheory

variable {κ : Type*} {Γ : Finset (Finset κ)}

/-- Raising the weight of one edge `e` from `s` to `t` raises the minimal weight by at most
`t - s`. If it does so at all, every set of minimal weight contains `e`. -/
private theorem inf'_sum_update [DecidableEq κ] (hΓ : Γ.Nonempty) (w : κ → ℝ) (e : κ) {s t : ℝ}
    (hst : s ≤ t) :
    Γ.inf' hΓ (fun γ ↦ ∑ i ∈ γ, update w e s i) ≤ Γ.inf' hΓ (fun γ ↦ ∑ i ∈ γ, update w e t i) ∧
    Γ.inf' hΓ (fun γ ↦ ∑ i ∈ γ, update w e t i) ≤
      Γ.inf' hΓ (fun γ ↦ ∑ i ∈ γ, update w e s i) + (t - s) ∧
    (Γ.inf' hΓ (fun γ ↦ ∑ i ∈ γ, update w e t i) ≠ Γ.inf' hΓ (fun γ ↦ ∑ i ∈ γ, update w e s i) →
      ∀ γ ∈ Γ, ∑ i ∈ γ, update w e s i = Γ.inf' hΓ (fun γ ↦ ∑ i ∈ γ, update w e s i) → e ∈ γ) := by
  have hle (i : κ) : update w e s i ≤ update w e t i := by
    rcases eq_or_ne i e with rfl | h
    · simpa using hst
    · simp [h]
  have h1 : Γ.inf' hΓ (fun γ ↦ ∑ i ∈ γ, update w e s i) ≤
      Γ.inf' hΓ (fun γ ↦ ∑ i ∈ γ, update w e t i) :=
    le_inf' _ _ fun γ hγ ↦ (inf'_le _ hγ).trans (sum_le_sum fun i _ ↦ hle i)
  refine ⟨h1, ?_, fun hne γ hγ hmin ↦ ?_⟩
  · obtain ⟨γ, hγ, hmin⟩ := exists_mem_eq_inf' hΓ fun γ ↦ ∑ i ∈ γ, update w e s i
    rw [hmin]
    refine (inf'_le _ hγ).trans ?_
    by_cases he : e ∈ γ
    · rw [sum_update_of_mem he, sum_update_of_mem he]
      linarith
    · rw [sum_update_of_notMem he, sum_update_of_notMem he]
      linarith
  · by_contra he
    refine hne (le_antisymm ?_ h1)
    rw [← hmin, sum_update_of_notMem he]
    exact (inf'_le _ hγ).trans_eq (sum_update_of_notMem he _ _)

/-- A permutation of the edges which maps the family into itself does not change the minimal
weight. -/
private theorem inf'_sum_comp_perm (hΓ : Γ.Nonempty) (w : κ → ℝ) (τ : Equiv.Perm κ)
    (hτ : ∀ γ ∈ Γ, γ.map τ.toEmbedding ∈ Γ) :
    Γ.inf' hΓ (fun γ ↦ ∑ i ∈ γ, w (τ i)) = Γ.inf' hΓ (fun γ ↦ ∑ i ∈ γ, w i) := by
  classical
  have himg : Γ.image (fun γ ↦ γ.map τ.toEmbedding) = Γ :=
    eq_of_subset_of_card_le (image_subset_iff.2 hτ)
      (card_image_of_injective _ (map_injective τ.toEmbedding)).ge
  refine le_antisymm (le_inf' _ _ fun γ hγ ↦ ?_) (le_inf' _ _ fun γ hγ ↦ ?_)
  · rw [← himg] at hγ
    obtain ⟨γ', hγ', rfl⟩ := mem_image.1 hγ
    exact (inf'_le _ hγ').trans_eq (by simp)
  · exact (inf'_le _ (hτ γ hγ)).trans_eq (by simp)

variable {a b : ℝ} {p : I}

private theorem weight_update [DecidableEq κ] (x : κ → Bool) (e : κ) (t : Bool) :
    (fun i ↦ bif update x e t i then b else a) =
      update (fun i ↦ bif x i then b else a) e (bif t then b else a) := by
  funext i
  rcases eq_or_ne i e with rfl | h <;> simp [*]

/-- Changing the weight of one edge from `a` to `b` raises the minimal weight by at most `b - a`. -/
private theorem sub_mem_Icc [DecidableEq κ] (hΓ : Γ.Nonempty) (hab : a ≤ b) {Z : (κ → Bool) → ℝ}
    (hZ : ∀ x, Z x = Γ.inf' hΓ fun γ ↦ ∑ e ∈ γ, bif x e then b else a) (x : κ → Bool) (e : κ) :
    Z (update x e true) - Z (update x e false) ∈ Set.Icc 0 (b - a) := by
  have h := inf'_sum_update hΓ (fun i ↦ bif x i then b else a) e hab
  simp only [hZ, funext_iff.1 (weight_update x e _), Bool.cond_true, Bool.cond_false]
  constructor <;> linarith [h.1, h.2.1]

variable [Fintype κ] [DecidableEq κ]

/-- **Few edges matter**: in the configuration `x`, the edges of weight `a` whose weight changes the
minimal weight belong to every set of minimal weight. So there are at most `b ℓ / a` of them, if the
family has a set with at most `ℓ` edges. -/
private theorem mul_card_filter_le (hΓ : Γ.Nonempty) (ha : 0 < a) (hab : a ≤ b) {ℓ : ℕ}
    (hℓ : ∃ γ ∈ Γ, #γ ≤ ℓ) {Z : (κ → Bool) → ℝ}
    (hZ : ∀ x, Z x = Γ.inf' hΓ fun γ ↦ ∑ e ∈ γ, bif x e then b else a) (x : κ → Bool) :
    a * #{e | x e = false ∧ Z (update x e true) ≠ Z (update x e false)} ≤ b * ℓ := by
  obtain ⟨γ, hγ, hmin⟩ := exists_mem_eq_inf' hΓ fun γ ↦ ∑ e ∈ γ, bif x e then b else a
  obtain ⟨γ₀, hγ₀, hcard⟩ := hℓ
  have hsub : ({e | x e = false ∧ Z (update x e true) ≠ Z (update x e false)} : Finset κ) ⊆ γ := by
    intro e he
    obtain ⟨hxe, hne⟩ := (mem_filter.1 he).2
    have hself : update (fun i ↦ bif x i then b else a) e a = fun i ↦ bif x i then b else a :=
      update_eq_self_iff.2 (by simp [hxe])
    have h := (inf'_sum_update hΓ (fun i ↦ bif x i then b else a) e hab).2.2
    simp only [hself] at h
    refine h ?_ γ hγ hmin.symm
    simpa only [hZ, funext_iff.1 (weight_update x e _), Bool.cond_true, Bool.cond_false,
      hself] using hne
  calc a * #{e | x e = false ∧ Z (update x e true) ≠ Z (update x e false)} ≤ a * #γ := by
        gcongr
    _ ≤ ∑ e ∈ γ, bif x e then b else a := by
        rw [mul_comm, ← nsmul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun e _ ↦ ?_
        cases x e <;> simp [hab]
    _ ≤ ∑ e ∈ γ₀, bif x e then b else a := hmin.symm.trans_le (inf'_le _ hγ₀)
    _ ≤ #γ₀ • b := sum_le_card_nsmul _ _ _ fun e _ ↦ by cases x e <;> simp [hab]
    _ ≤ b * ℓ := by
        rw [nsmul_eq_mul, mul_comm]
        have := ha.le.trans hab
        gcongr

/-- The event that the weight of the edge `e` matters has probability at most `b ℓ / (a (1 - p) k)`,
if `k` edges can be mapped to each other by permutations which preserve the family. -/
private theorem measureReal_ne_le (hΓ : Γ.Nonempty) (ha : 0 < a) (hab : a ≤ b) {ℓ : ℕ}
    (hℓ : ∃ γ ∈ Γ, #γ ≤ ℓ) {Z : (κ → Bool) → ℝ}
    (hZ : ∀ x, Z x = Γ.inf' hΓ fun γ ↦ ∑ e ∈ γ, bif x e then b else a) :
    (a * (1 - p) * ∑ e, (Measure.pi fun _ : κ ↦ Ber(true, false, p)).real
        {x | Z (update x e true) ≠ Z (update x e false)} ≤ b * ℓ) ∧
    ∀ (τ : Equiv.Perm κ), (∀ γ ∈ Γ, γ.map τ.toEmbedding ∈ Γ) → ∀ e,
      (Measure.pi fun _ : κ ↦ Ber(true, false, p)).real
        {x | Z (update x (τ e) true) ≠ Z (update x (τ e) false)} =
      (Measure.pi fun _ : κ ↦ Ber(true, false, p)).real
        {x | Z (update x e true) ≠ Z (update x e false)} := by
  set μ : Measure (κ → Bool) := Measure.pi fun _ ↦ Ber(true, false, p)
  have hm (A : Set (κ → Bool)) : MeasurableSet A := (Set.toFinite A).measurableSet
  refine ⟨?_, fun τ hτ e ↦ ?_⟩
  · -- the event does not depend on the weight of `e`, which is `a` with probability `1 - p`
    have h1 (e : κ) : (1 - p) * μ.real {x | Z (update x e true) ≠ Z (update x e false)} =
        ∫ x, if x e = false ∧ Z (update x e true) ≠ Z (update x e false) then (1 : ℝ) else 0
          ∂μ := by
      rw [integral_pi_eq_integral_update (fun _ ↦ Ber(true, false, p)) e .of_finite,
        ← integral_indicator_one (hm _), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases h : Z (update x e true) = Z (update x e false) <;>
        simp [integral_bernoulliMeasure, h]
    rw [mul_assoc, mul_sum]
    simp only [h1]
    rw [← integral_finsetSum _ fun _ _ ↦ .of_finite, ← integral_const_mul]
    refine (integral_mono .of_finite .of_finite fun x ↦ ?_).trans_eq
      (integral_const (μ := μ) (b * ℓ)) |>.trans_eq (by simp)
    simpa using mul_card_filter_le hΓ ha hab hℓ hZ x
  · have hmp := measurePreserving_pi_comp_injective Ber(true, false, p) τ.injective
    rw [← hmp.measureReal_preimage
      (hm {x | Z (update x e true) ≠ Z (update x e false)}).nullMeasurableSet]
    congr 1
    ext x
    have h (t : Bool) : Z (update (fun i ↦ x (τ i)) e t) = Z (update x (τ e) t) := by
      have : update (fun i ↦ x (τ i)) e t = fun i ↦ update x (τ e) t (τ i) := by
        funext i
        rcases eq_or_ne i e with rfl | h
        · simp
        · simp [h]
      rw [this, hZ, hZ]
      exact inf'_sum_comp_perm hΓ (fun i ↦ bif update x (τ e) t i then b else a) τ hτ
    simp [h]

omit [DecidableEq κ] in
/-- **Fluctuations of first passage times** (van Handel, Example 8.21; Benjamini, Kalai and
Schramm). Each edge in a finite set gets, independently, the weight `b` with probability `p` and
the weight `a ≤ b` otherwise. Let `Z` be the minimal weight of a set in the family `Γ`, let some set
in `Γ` have at most `ℓ` edges, and let each edge have at least `k` images under permutations which
map `Γ` into itself. Then `Var Z ≤ (b - a)² L / (1 + log (k / L) / 2)`, `L = b ℓ / (a (1 - p))`. -/
theorem variance_firstPassageTime_le (hΓ : Γ.Nonempty) (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hab : a ≤ b) {ℓ k : ℕ} (hℓ0 : ℓ ≠ 0) (hℓ : ∃ γ ∈ Γ, #γ ≤ ℓ)
    (hk : ∀ e, ∃ T : Finset κ, k ≤ #T ∧ ∀ e' ∈ T, ∃ τ : Equiv.Perm κ,
      (∀ γ ∈ Γ, γ.map τ.toEmbedding ∈ Γ) ∧ τ e = e')
    {L : ℝ} (hL : L = b * ℓ / (a * (1 - p))) (hLk : L ≤ k) :
    Var[fun x : κ → Bool ↦ Γ.inf' hΓ fun γ ↦ ∑ e ∈ γ, bif x e then b else a;
        Measure.pi fun _ ↦ Ber(true, false, p)] ≤
      3 / 5 * (b - a) ^ 2 * L / (1 + Real.log (k / L) / 2) := by
  classical
  set μ : Measure (κ → Bool) := Measure.pi fun _ ↦ Ber(true, false, p)
  set Z : (κ → Bool) → ℝ := fun x ↦ Γ.inf' hΓ fun γ ↦ ∑ e ∈ γ, bif x e then b else a with hZ
  set J : κ → ℝ := fun e ↦ μ.real {x | Z (update x e true) ≠ Z (update x e false)}
  have hp1 : 0 < 1 - (p : ℝ) := sub_pos.2 hp.2
  have hL0 : 0 < L := by
    have : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0.bot_lt
    have := ha.trans_le hab
    rw [hL]
    positivity
  have hk0 : (0 : ℝ) < k := hL0.trans_le hLk
  obtain ⟨hsum, hinv⟩ := measureReal_ne_le (p := p) hΓ ha hab hℓ (Z := Z) fun x ↦ rfl
  have hJ : ∑ e, J e ≤ L := by
    rw [hL, le_div_iff₀ (by positivity), mul_comm]
    exact hsum
  -- by symmetry each edge matters with probability at most `L / k`
  have hJk (e : κ) : J e ≤ L / k := by
    obtain ⟨T, hT, hT'⟩ := hk e
    rw [le_div_iff₀ hk0, mul_comm]
    calc k * J e ≤ #T • J e := by
          rw [nsmul_eq_mul]
          gcongr
      _ = ∑ e' ∈ T, J e' := by
          rw [← sum_const]
          refine sum_congr rfl fun e' he' ↦ ?_
          obtain ⟨τ, hτ, rfl⟩ := hT' e' he'
          exact (hinv τ hτ e).symm
      _ ≤ ∑ e', J e' :=
          sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ ↦ measureReal_nonneg
      _ ≤ L := hJ
  -- the square of a difference is at most `(b - a)²`
  have hD (e : κ) : ∫ x, |Z (update x e true) - Z (update x e false)| ^ 2 ∂μ ≤
      (b - a) ^ 2 * J e := by
    change _ ≤ _ * μ.real _
    rw [← integral_indicator_one (Set.toFinite _).measurableSet, ← integral_const_mul]
    refine integral_mono .of_finite .of_finite fun x ↦ ?_
    by_cases h : Z (update x e true) = Z (update x e false)
    · simp [h]
    · have h2 := sub_mem_Icc hΓ hab (Z := Z) (fun x ↦ rfl) x e
      simp only [Set.indicator, Set.mem_ofPred_eq, ne_eq, h, not_false_iff, ite_true, Pi.one_apply,
        mul_one, sq_abs]
      exact pow_le_pow_left₀ h2.1 h2.2 2
  have hlog : 0 ≤ Real.log (k / L) := Real.log_nonneg ((one_le_div hL0).2 hLk)
  refine (variance_pi_bernoulli_le_sum_div_one_add_log hp Z (div_pos hL0 hk0)
    ((div_le_one hk0).2 hLk) hJk).trans ?_
  rw [one_div_div, mul_assoc (3 / 5) ((b - a) ^ 2)]
  gcongr
  calc _ ≤ ∑ e, (b - a) ^ 2 * J e := sum_le_sum fun e _ ↦ hD e
    _ ≤ _ := by rw [← mul_sum]; gcongr

section Torus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} [NeZero m]

/-- **First passage percolation on a torus.** The pair `(v, j)` is the edge from `v` to `v + e_j` of
the discrete torus `(ℤ / m)^ι`. For a family of sets of edges which is invariant under translations
and contains a set with at most `ℓ` edges, the bound holds with `k = m ^ |ι|`. -/
theorem variance_firstPassageTime_torus_le {Γ : Finset (Finset ((ι → ZMod m) × ι))}
    (hΓ : Γ.Nonempty) (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) (hab : a ≤ b) {ℓ : ℕ}
    (hℓ0 : ℓ ≠ 0) (hℓ : ∃ γ ∈ Γ, #γ ≤ ℓ)
    (hinv : ∀ u : ι → ZMod m, ∀ γ ∈ Γ,
      γ.map ((Equiv.addRight u).prodCongr (Equiv.refl ι)).toEmbedding ∈ Γ)
    {L : ℝ} (hL : L = b * ℓ / (a * (1 - p))) (hLk : L ≤ (m : ℝ) ^ Fintype.card ι) :
    Var[fun x : (ι → ZMod m) × ι → Bool ↦ Γ.inf' hΓ fun γ ↦ ∑ e ∈ γ, bif x e then b else a;
        Measure.pi fun _ ↦ Ber(true, false, p)] ≤
      3 / 5 * (b - a) ^ 2 * L / (1 + Real.log ((m : ℝ) ^ Fintype.card ι / L) / 2) := by
  have h := variance_firstPassageTime_le hΓ hp ha hab (k := m ^ Fintype.card ι) hℓ0 hℓ
    (fun e ↦ ⟨univ ×ˢ {e.2}, by simp [ZMod.card], fun e' he' ↦
      ⟨(Equiv.addRight (e'.1 - e.1)).prodCongr (Equiv.refl ι), hinv _, ?_⟩⟩) hL (by simpa using hLk)
  · simpa using h
  · obtain ⟨v, rfl⟩ : ∃ v, (v, e.2) = e' := by simpa using he'
    exact Prod.ext (add_sub_cancel e.1 v) rfl

open scoped Classical in
/-- The sets of edges of the closed walks which wind around the discrete torus `(ℤ / m)^ι` in the
direction `j`. The walk is given by its lift `c` to `ℤ^ι`, which makes `n` steps between neighbours
and ends at `c 0 + m • w` with `w j ≠ 0`. -/
noncomputable def torusWindingCycles (m : ℕ) [NeZero m] (j : ι) :
    Finset (Finset ((ι → ZMod m) × ι)) :=
  {γ | ∃ (n : ℕ) (c : ℕ → ι → ℤ) (w : ι → ℤ), w j ≠ 0 ∧ c n = c 0 + (m : ℤ) • w ∧
    (∀ i < n, ∃ j', c (i + 1) = c i + Pi.single j' 1 ∨ c i = c (i + 1) + Pi.single j' 1) ∧
    ∀ e, e ∈ γ ↔ ∃ i < n, (c (i + 1) = c i + Pi.single e.2 1 ∧ e.1 = fun l ↦ (c i l : ZMod m)) ∨
      (c i = c (i + 1) + Pi.single e.2 1 ∧ e.1 = fun l ↦ (c (i + 1) l : ZMod m))}

theorem mem_torusWindingCycles {j : ι} {γ : Finset ((ι → ZMod m) × ι)} :
    γ ∈ torusWindingCycles m j ↔ ∃ (n : ℕ) (c : ℕ → ι → ℤ) (w : ι → ℤ),
      w j ≠ 0 ∧ c n = c 0 + (m : ℤ) • w ∧
      (∀ i < n, ∃ j', c (i + 1) = c i + Pi.single j' 1 ∨ c i = c (i + 1) + Pi.single j' 1) ∧
      ∀ e, e ∈ γ ↔ ∃ i < n, (c (i + 1) = c i + Pi.single e.2 1 ∧ e.1 = fun l ↦ (c i l : ZMod m)) ∨
        (c i = c (i + 1) + Pi.single e.2 1 ∧ e.1 = fun l ↦ (c (i + 1) l : ZMod m)) := by
  simp only [torusWindingCycles, mem_filter, mem_univ, true_and]

/-- Translations preserve the winding cycles. -/
theorem map_mem_torusWindingCycles {j : ι} {γ : Finset ((ι → ZMod m) × ι)}
    (hγ : γ ∈ torusWindingCycles m j) (u : ι → ZMod m) :
    γ.map ((Equiv.addRight u).prodCongr (Equiv.refl ι)).toEmbedding ∈ torusWindingCycles m j := by
  obtain ⟨n, c, w, hw, hn, hc, hγ⟩ := mem_torusWindingCycles.1 hγ
  have hcast (e : (ι → ZMod m) × ι) (f : ι → ℤ) :
      e.1 = (fun l ↦ ((f + fun l ↦ ((u l).val : ℤ)) l : ZMod m)) ↔
        e.1 - u = fun l ↦ (f l : ZMod m) := by
    rw [sub_eq_iff_eq_add]
    simp [funext_iff]
  refine mem_torusWindingCycles.2 ⟨n, fun i ↦ c i + fun l ↦ ((u l).val : ℤ), w, hw, ?_, ?_, ?_⟩
  · simp only [hn, add_right_comm]
  · simpa only [add_right_comm _ (fun l ↦ ((u l).val : ℤ)), add_left_inj] using hc
  · intro e
    rw [mem_map_equiv]
    simp only [add_right_comm _ (fun l ↦ ((u l).val : ℤ)), add_left_inj, hcast]
    have he : ((Equiv.addRight u).prodCongr (Equiv.refl ι)).symm e = (e.1 - u, e.2) :=
      Prod.ext (sub_eq_add_neg _ _).symm rfl
    rw [he]
    exact hγ (e.1 - u, e.2)

/-- The straight cycle in the direction `j` has at most `m` edges. -/
theorem exists_mem_torusWindingCycles_card_le (m : ℕ) [NeZero m] (j : ι) :
    ∃ γ ∈ torusWindingCycles m j, #γ ≤ m := by
  refine ⟨(range m).image fun i : ℕ ↦ (fun l ↦ ((Pi.single j (i : ℤ) : ι → ℤ) l : ZMod m), j),
    mem_torusWindingCycles.2 ⟨m, fun i ↦ Pi.single j (i : ℤ), Pi.single j 1, by simp, ?_, ?_, ?_⟩,
    card_image_le.trans_eq (card_range m)⟩
  · simp [← Pi.single_smul]
  · exact fun i _ ↦ ⟨j, .inl (by rw [← Pi.single_add]; push_cast; rfl)⟩
  · intro e
    have h1 (i : ℕ) : (Pi.single j ((i + 1 : ℕ) : ℤ) : ι → ℤ) =
        Pi.single j (i : ℤ) + Pi.single e.2 1 ↔ j = e.2 := by
      rw [Nat.cast_add, Pi.single_add, add_right_inj]
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Nat.cast_one]⟩
      by_contra hne
      simpa [Pi.single_eq_of_ne hne] using congrFun h j
    have h2 (i : ℕ) :
        ¬ (Pi.single j (i : ℤ) : ι → ℤ) = Pi.single j ((i + 1 : ℕ) : ℤ) + Pi.single e.2 1 := by
      intro h
      have h3 := congrFun h j
      have h4 : (0 : ℤ) ≤ (Pi.single e.2 1 : ι → ℤ) j := 
        (Pi.single_nonneg (α := fun _ : ι ↦ ℤ) (i := e.2)).2 zero_le_one j
      simp only [Pi.add_apply, Pi.single_eq_same] at h3
      lia
    simp only [mem_image, mem_range, h1, h2, false_and, or_false, Prod.ext_iff, and_comm,
      eq_comm (a := e.1), eq_comm (a := j)]

/-- **The circumference of a random torus** (van Handel, Example 8.21): `Z` is the minimal weight of
a closed walk which winds around the torus `(ℤ / m)^ι` in the direction `j`, for independent weights
`b` and `a` with probabilities `p` and `1 - p`. In dimension two the variance of `Z` is at most of
order `m / log m`. -/
theorem variance_torus_circumference_le (j : ι) (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a)
    (hab : a ≤ b) {C : ℝ} (hC : C = b / (a * (1 - p)))
    (hm : C * m ≤ (m : ℝ) ^ Fintype.card ι) :
    Var[fun x : (ι → ZMod m) × ι → Bool ↦ (torusWindingCycles m j).inf'
          ((exists_mem_torusWindingCycles_card_le m j).imp fun _ h ↦ h.1)
          fun γ ↦ ∑ e ∈ γ, bif x e then b else a;
        Measure.pi fun _ ↦ Ber(true, false, p)] ≤
      3 / 5 * (b - a) ^ 2 * (C * m) / (1 + Real.log ((m : ℝ) ^ Fintype.card ι / (C * m)) / 2) :=
  variance_firstPassageTime_torus_le _ hp ha hab (NeZero.ne m)
    (exists_mem_torusWindingCycles_card_le m j) (fun u _ hγ ↦ map_mem_torusWindingCycles hγ u)
    (by rw [hC]; ring) hm

/-- **The variance is of smaller order than the mean** (van Handel, Example 8.21): in dimension at
least two the variance of the circumference is at most `(12 / 5) (b - a)² C m / log m` for `m ≥ C²`,
`C = b / (a (1 - p))`, while the circumference is at least `a m`. -/
theorem variance_torus_circumference_le_div_log (j : ι) (hι : 2 ≤ Fintype.card ι)
    (hp : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) (hab : a ≤ b) {C : ℝ}
    (hC : C = b / (a * (1 - p))) (hm1 : 1 < m) (hm : C ^ 2 ≤ m) :
    Var[fun x : (ι → ZMod m) × ι → Bool ↦ (torusWindingCycles m j).inf'
          ((exists_mem_torusWindingCycles_card_le m j).imp fun _ h ↦ h.1)
          fun γ ↦ ∑ e ∈ γ, bif x e then b else a;
        Measure.pi fun _ ↦ Ber(true, false, p)] ≤
      12 / 5 * (b - a) ^ 2 * C * m / Real.log m := by
  have hm1' : (1 : ℝ) < m := by exact_mod_cast hm1
  have hp1 : 0 < 1 - (p : ℝ) := sub_pos.2 hp.2
  have hC1 : 1 ≤ C := by
    rw [hC, one_le_div (by positivity)]
    exact (mul_le_of_le_one_right ha.le (sub_le_self _ hp.1.le)).trans hab
  have hpow : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ Fintype.card ι := pow_le_pow_right₀ hm1'.le hι
  have hCm : C ≤ m := (le_self_pow₀ hC1 two_ne_zero).trans hm
  refine (variance_torus_circumference_le j hp ha hab hC
    ((mul_le_mul_of_nonneg_right hCm m.cast_nonneg).trans ((sq _).symm.trans_le hpow))).trans ?_
  have hlog : 0 < Real.log m := Real.log_pos hm1'
  have hlog2 : Real.log m / 2 ≤ Real.log ((m : ℝ) ^ Fintype.card ι / (C * m)) := by
    rw [← Real.log_sqrt m.cast_nonneg]
    refine Real.log_le_log (by positivity) ?_
    rw [le_div_iff₀ (by positivity)]
    calc √m * (C * m) ≤ √m * (√m * m) := by gcongr; exact Real.le_sqrt_of_sq_le hm
      _ = (m : ℝ) ^ 2 := by rw [← mul_assoc, Real.mul_self_sqrt m.cast_nonneg, sq]
      _ ≤ _ := hpow
  rw [div_le_div_iff₀ (by linarith) hlog]
  have h0 : 0 ≤ (b - a) ^ 2 * (C * m) := by positivity
  linarith [mul_le_mul_of_nonneg_left
    (show Real.log m ≤ 4 * (1 + Real.log ((m : ℝ) ^ Fintype.card ι / (C * m)) / 2) by linarith) h0]

end Torus

end ProbabilityTheory
