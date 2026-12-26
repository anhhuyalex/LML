/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ExtOfMomentsSeparating
public import LeanMachineLearning.ForMathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Order.Compact

/-!
# The law of a decreasing sequence of random weights is determined by its power sums

The decreasing sequences of nonnegative numbers with sum at most one form a compact space `𝕍` in the
product topology. The sum of the weights is not continuous on this space, but the power sums
`∑ j, x j ^ s` with `s ≥ 2` are continuous, and they separate the points. By the theorem of Stone
and Weierstrass the expectations of the products of these power sums determine the law of a random
element of `𝕍`.

## Main results

* `ProbabilityTheory.poissonDirichletSimplex_eq_of_powerSums_eq`: the power sums separate the
  points. The proof finds the largest weight, removes it, and continues.
* `ProbabilityTheory.identDistrib_of_poissonDirichlet_powerSum_products`: two random decreasing
  sequences of weights have the same law if the expectations of the products of the power sums
  agree.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 2.2, the proof of
  Theorem 2.8.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

/-- Panchenko's compact simplex `V` of decreasing subprobability sequences, as notation
for an explicit set (no definition is introduced). The sum is bounded by one, not required
to equal one: mass may escape to zero in the product topology. -/
scoped notation "𝕍" =>
  Set.ofPred fun x : ℕ → ℝ => 0 ≤ x ∧ Antitone x ∧ ∑' j, ENNReal.ofReal (x j) ≤ 1

/-- The zero sequence belongs to the simplex. -/
theorem zero_mem_poissonDirichletSimplex : (fun _ : ℕ => (0 : ℝ)) ∈ 𝕍 :=
  ⟨fun _ => le_rfl, fun _ _ _ => le_rfl, by simp⟩

/-- Every coordinate of the decreasing subprobability simplex lies in `[0,1]`. -/
theorem poissonDirichletSimplex_coordinate_mem {x : ℕ → ℝ}
    (hx : x ∈ 𝕍) (j : ℕ) : x j ∈ Set.Icc 0 1 := by
  obtain ⟨hpos, _, hsum⟩ := hx
  refine ⟨hpos j, ?_⟩
  have hle : ENNReal.ofReal (x j) ≤ 1 :=
    (le_tsum _ j).trans hsum
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp
    (by simpa only [ENNReal.ofReal_one] using hle)

/-- The simplex is closed in the product topology. The ENNReal summability
bound is the intersection of the closed finite-partial-sum constraints. -/
theorem isClosed_poissonDirichletSimplex : IsClosed 𝕍 := by
  have hpos : IsClosed {x : ℕ → ℝ | ∀ j, 0 ≤ x j} := by
    simp only [show {x : ℕ → ℝ | ∀ j, 0 ≤ x j} =
      ⋂ j, {x | 0 ≤ x j} from Set.ext fun x => by simp]
    exact isClosed_iInter (fun j => isClosed_le continuous_const (continuous_apply j))
  have hanti : IsClosed {x : ℕ → ℝ | Antitone x} := by
    have heq : {x : ℕ → ℝ | Antitone x} =
        ⋂ i : ℕ, ⋂ j : ℕ, if i ≤ j then {x | x j ≤ x i} else Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hx i j
        split_ifs with hij
        · exact hx hij
        · trivial
      · intro hx i j hij
        simpa [hij] using hx i j
    rw [heq]
    exact isClosed_iInter fun i => isClosed_iInter fun j => by
      split_ifs
      · exact isClosed_le (continuous_apply j) (continuous_apply i)
      · exact isClosed_univ
  have hsum : IsClosed {x : ℕ → ℝ |
      (∑' j, ENNReal.ofReal (x j)) ≤ 1} := by
    have hlim (x : ℕ → ℝ) :
        (∑' j, ENNReal.ofReal (x j)) ≤ 1 ↔
        ∀ s : Finset ℕ, (∑ j ∈ s, ENNReal.ofReal (x j)) ≤ 1 := by
      constructor
      · intro h s
        exact (sum_le_tsum s).trans h
      · intro h
        exact ENNReal.tsum_le_of_sum_range_le fun n => by
          simpa using h (Finset.range n)
    have heq : {x : ℕ → ℝ | (∑' j, ENNReal.ofReal (x j)) ≤ 1} =
        ⋂ s : Finset ℕ, {x | (∑ j ∈ s, ENNReal.ofReal (x j)) ≤ 1} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, hlim]
    rw [heq]
    apply isClosed_iInter
    intro s
    exact isClosed_le (continuous_finsetSum _ fun j hj =>
      ENNReal.continuous_ofReal.comp (continuous_apply j)) continuous_const
  convert (hpos.inter hanti).inter hsum using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  tauto

/-- The decreasing subprobability simplex is compact. -/
theorem isCompact_poissonDirichletSimplex : IsCompact 𝕍 := by
  have hc : IsCompact {x : ℕ → ℝ | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := by
    convert isCompact_univ_pi (fun _ : ℕ =>
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))) using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_Icc]
  apply hc.of_isClosed_subset isClosed_poissonDirichletSimplex
  intro x hx j
  exact poissonDirichletSimplex_coordinate_mem hx j

/-- Higher power sums are well-defined on the compact simplex. -/
theorem poissonDirichletSimplex_summable_pow (x : 𝕍)
    (s : ℕ) (hs : 1 ≤ s) : Summable (fun j => (x.val j) ^ s) := by
  have hbase : Summable (fun j => x.val j) :=
    summable_of_tsum_ofReal_lt_top x.property.1
      (lt_of_le_of_lt x.property.2.2 ENNReal.one_lt_top)
  apply Summable.of_nonneg_of_le (fun j => pow_nonneg (x.property.1 j) _)
    (fun j => ?_) hbase
  have hbound := poissonDirichletSimplex_coordinate_mem x.property j
  exact pow_le_of_le_one hbound.1 hbound.2 (by omega)

/-- The real-valued total mass on the simplex is at most one. -/
theorem poissonDirichletSimplex_tsum_le_one (x : 𝕍) :
    (∑' j, x.val j) ≤ 1 := by
  have hs : Summable (fun j => x.val j) := by
    simpa only [pow_one] using poissonDirichletSimplex_summable_pow x 1 le_rfl
  rw [← ENNReal.toReal_ofReal (tsum_nonneg x.property.1),
    ENNReal.ofReal_tsum_of_nonneg x.property.1 hs]
  exact ENNReal.toReal_mono ENNReal.one_ne_top x.property.2.2

/-- The simplex condition gives the uniform coordinate decay `x_j ≤ 1/(j+1)`.
This is the key quantitative input for uniform convergence of power sums
of degree at least two. -/
theorem poissonDirichletSimplex_coordinate_le_inv (x : 𝕍)
    (j : ℕ) : x.val j ≤ 1 / ((j : ℝ) + 1) := by
  have hsum := poissonDirichletSimplex_tsum_le_one x
  have hprefix : ∑ k ∈ Finset.range (j + 1), x.val k ≤ 1 :=
    (Summable.sum_le_tsum (Finset.range (j + 1))
      (fun k _ => x.property.1 k)
      (by simpa only [pow_one] using
        poissonDirichletSimplex_summable_pow x 1 (by omega))).trans hsum
  have hanti : ∀ k ∈ Finset.range (j + 1), x.val j ≤ x.val k := by
    intro k hk
    exact x.property.2.1 (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have hle : ((j : ℝ) + 1) * x.val j ≤ 1 := by
    have h := Finset.sum_le_sum hanti
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] using h.trans hprefix
  exact (le_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).2
    (by simpa only [mul_comm] using hle)

/-- Power sums of degree at least two are continuous on the compact simplex
in the product topology: the uniform envelope is `(j+1)⁻²`. -/
theorem continuousOn_poissonDirichletSimplex_powerSum (s : ℕ) (hs : 2 ≤ s) :
    ContinuousOn (fun x : ℕ → ℝ => ∑' j, (x j) ^ s)
      𝕍 := by
  have hmajor : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) := by
    convert (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num) using 1
    ext j
    simp only [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)]
    norm_num [Real.rpow_natCast]
  apply continuousOn_tsum
    (fun j => ((continuous_apply j).pow s).continuousOn) hmajor
  intro j x hx
  change ‖x j ^ s‖ ≤ 1 / ((j : ℝ) + 1) ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hx.1 j) _)]
  have hbound : 0 ≤ 1 / ((j : ℝ) + 1) ∧ 1 / ((j : ℝ) + 1) ≤ 1 := by
    constructor
    · positivity
    · exact (div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).2
        (by nlinarith [Nat.cast_nonneg (α := ℝ) j])
  calc
    x j ^ s ≤ (1 / ((j : ℝ) + 1)) ^ s :=
      pow_le_pow_left₀ (hx.1 j)
        (poissonDirichletSimplex_coordinate_le_inv ⟨x, hx⟩ j) _
    _ ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
      simpa only [one_div_pow] using pow_le_pow_of_le_one hbound.1 hbound.2 hs

/-- A power sum is at least the power of the largest coordinate. -/
theorem poissonDirichletSimplex_first_pow_le_powerSum
    (x : 𝕍) (s : ℕ) (hs : 1 ≤ s) :
    x.val 0 ^ s ≤ ∑' j, x.val j ^ s := by
  simpa using (poissonDirichletSimplex_summable_pow x s hs).sum_le_tsum
    {0} (fun j hj => pow_nonneg (x.property.1 j) _)

/-- The total-mass constraint controls all higher moments by the first
coordinate: `p_(s+1)(x) ≤ x₀^s`. -/
theorem poissonDirichletSimplex_powerSum_le_first_pow
    (x : 𝕍) (s : ℕ) :
    (∑' j, x.val j ^ (s + 1)) ≤ x.val 0 ^ s := by
  have hs := poissonDirichletSimplex_summable_pow x (s + 1) (by omega)
  have hbase := poissonDirichletSimplex_summable_pow x 1 (by omega)
  have hmass := poissonDirichletSimplex_tsum_le_one x
  calc
    (∑' j, x.val j ^ (s + 1)) ≤ ∑' j, x.val 0 ^ s * x.val j := by
      apply hs.tsum_le_tsum (fun j => by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (x.property.1 j) (x.property.2.1 (Nat.zero_le j)) s)
          (x.property.1 j))
      simpa only [pow_one] using hbase.mul_left (x.val 0 ^ s)
    _ = x.val 0 ^ s * ∑' j, x.val j := by rw [tsum_mul_left]
    _ ≤ x.val 0 ^ s := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hmass (pow_nonneg (x.property.1 0) _)

/-- A strict inequality between the largest coordinates is incompatible
with equality of all higher power sums. -/
private theorem poissonDirichletSimplex_first_not_lt_of_powerSums_eq
    (x y : 𝕍)
    (h : ∀ s : ℕ, 2 ≤ s →
      (∑' j, x.val j ^ s) = ∑' j, y.val j ^ s) :
    ¬ y.val 0 < x.val 0 := by
  intro hlt
  have hypos : 0 < x.val 0 := lt_of_le_of_lt (y.property.1 0) hlt
  have hr : 0 ≤ y.val 0 / x.val 0 := div_nonneg (y.property.1 0) hypos.le
  have hrlt : y.val 0 / x.val 0 < 1 := (div_lt_one hypos).2 hlt
  have hbound (s : ℕ) :
      x.val 0 ^ (s + 2) ≤ y.val 0 ^ (s + 1) := by
    calc
      x.val 0 ^ (s + 2) ≤ ∑' j, x.val j ^ (s + 2) :=
        poissonDirichletSimplex_first_pow_le_powerSum x _ (by omega)
      _ = ∑' j, y.val j ^ (s + 2) := h _ (by omega)
      _ ≤ y.val 0 ^ (s + 1) :=
        poissonDirichletSimplex_powerSum_le_first_pow y _
  have hratio (s : ℕ) : x.val 0 ≤ (y.val 0 / x.val 0) ^ s := by
    have hb := hbound s
    have hs : 0 < x.val 0 ^ (s + 1) := pow_pos hypos _
    have hd : x.val 0 ≤ (y.val 0 ^ (s + 1)) / (x.val 0 ^ (s + 1)) := by
      apply (le_div_iff₀ hs).2
      nlinarith [pow_succ (x.val 0) (s + 1)]
    calc
      x.val 0 ≤ (y.val 0 / x.val 0) ^ (s + 1) := by
        simpa only [div_pow] using hd
      _ ≤ (y.val 0 / x.val 0) ^ s := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hr _) hrlt.le
  have hz := ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hr hrlt)
    (Filter.Eventually.of_forall hratio)
  exact (not_le_of_gt hypos) hz

/-- Equality of all higher power sums identifies the largest coordinate.
Together with tail subtraction, this is an alternative to the atomic-measure
moment argument for separating points of the simplex. -/
theorem poissonDirichletSimplex_first_eq_of_powerSums_eq
    (x y : 𝕍)
    (h : ∀ s : ℕ, 2 ≤ s →
      (∑' j, x.val j ^ s) = ∑' j, y.val j ^ s) :
    x.val 0 = y.val 0 := by
  apply le_antisymm
  · exact le_of_not_gt (poissonDirichletSimplex_first_not_lt_of_powerSums_eq x y h)
  · exact le_of_not_gt (poissonDirichletSimplex_first_not_lt_of_powerSums_eq
      y x (fun s hs => (h s hs).symm))

/-- Removing the first coordinate preserves the decreasing subprobability simplex. -/
theorem poissonDirichletSimplex_tail (x : 𝕍) :
    (fun j => x.val (j + 1)) ∈ 𝕍 := by
  refine ⟨(fun j => x.property.1 (j + 1)), ?_, ?_⟩
  · intro i j hij
    exact x.property.2.1 (Nat.add_le_add_right hij 1)
  · have hsum : (∑' j, ENNReal.ofReal (x.val (j + 1))) ≤
        ∑' j, ENNReal.ofReal (x.val j) :=
      (CompleteLattice.summable
        (f := fun j : ℕ => ENNReal.ofReal (x.val (j + 1)))).tsum_le_tsum_of_inj
        (fun j : ℕ => j + 1) (fun i j hij => Nat.add_right_cancel hij)
        (fun _ _ => zero_le) (fun _ => le_rfl) CompleteLattice.summable
    exact hsum.trans x.property.2.2

/-- Equal higher power sums and equal first coordinates pass to the tails. -/
theorem poissonDirichletSimplex_tail_powerSums_eq
    (x y : 𝕍) (hfirst : x.val 0 = y.val 0)
    (h : ∀ s : ℕ, 2 ≤ s →
      (∑' j, x.val j ^ s) = ∑' j, y.val j ^ s) :
    ∀ s : ℕ, 2 ≤ s →
      (∑' j, x.val (j + 1) ^ s) = ∑' j, y.val (j + 1) ^ s := by
  intro s hs
  have hx := (poissonDirichletSimplex_summable_pow x s (by omega)).tsum_eq_zero_add
  have hy := (poissonDirichletSimplex_summable_pow y s (by omega)).tsum_eq_zero_add
  have heq := h s hs
  rw [hx, hy, hfirst] at heq
  exact add_left_cancel heq

/-- All higher power sums separate points of the decreasing simplex.
The proof successively recovers the maximum and removes it; it does not need
any moment-determinacy theorem for an auxiliary atomic measure. -/
theorem poissonDirichletSimplex_eq_of_powerSums_eq
    (x y : 𝕍)
    (h : ∀ s : ℕ, 2 ≤ s →
      (∑' j, x.val j ^ s) = ∑' j, y.val j ^ s) : x = y := by
  have hcoord (k : ℕ) : x.val k = y.val k := by
    induction k generalizing x y with
    | zero => exact poissonDirichletSimplex_first_eq_of_powerSums_eq x y h
    | succ k ih =>
      let xt : 𝕍 := ⟨_, poissonDirichletSimplex_tail x⟩
      let yt : 𝕍 := ⟨_, poissonDirichletSimplex_tail y⟩
      exact ih xt yt (poissonDirichletSimplex_tail_powerSums_eq x y
        (poissonDirichletSimplex_first_eq_of_powerSums_eq x y h) h)
  exact Subtype.ext (funext hcoord)

/-- The continuous higher power-sum observable on the compact simplex. -/
noncomputable def poissonDirichletPowerSum (s : ℕ) (hs : 2 ≤ s) :
    C(𝕍, ℝ) :=
  ⟨fun x => ∑' j, x.val j ^ s,
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_poissonDirichletSimplex_powerSum s hs)⟩

/-- The closed simplex is compact as a space. -/
instance : CompactSpace 𝕍 :=
  isCompact_iff_compactSpace.mp isCompact_poissonDirichletSimplex

/-- The expectations of the products of the higher power sums determine a finite measure on the
compact simplex. The power sums are bounded by one and separate the points, so this is a case of
`ext_of_integral_prod_eq_of_isTight`. -/
theorem poissonDirichletSimplex_measure_ext_of_powerSum_products
    (μ ν : Measure 𝕍) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (k : ℕ) (s : Fin k → ℕ) (hs : ∀ i, 2 ≤ s i),
      (∫ x, ∏ i, (poissonDirichletPowerSum (s i) (hs i)) x ∂μ) =
      ∫ x, ∏ i, (poissonDirichletPowerSum (s i) (hs i)) x ∂ν) : μ = ν := by
  let _ : MetricSpace 𝕍 := TopologicalSpace.metrizableSpaceMetric 𝕍
  refine ext_of_integral_prod_eq_of_isTight
    (fun s : {s : ℕ // 2 ≤ s} => poissonDirichletPowerSum s.val s.property) (fun s x => ?_)
    (fun x y hxy => ?_) μ ν (fun ε hε => ⟨Set.univ, isCompact_univ, by simpa using hε.le⟩)
    (fun ε hε => ⟨Set.univ, isCompact_univ, by simpa using hε.le⟩) fun l => ?_
  · obtain ⟨k, hk⟩ : ∃ k, s.val = k + 1 := ⟨s.val - 1, by have := s.property; omega⟩
    have hx : poissonDirichletPowerSum s.val s.property x = ∑' j, x.val j ^ s.val := rfl
    rw [hx, abs_of_nonneg (tsum_nonneg fun j => pow_nonneg (x.property.1 j) _), hk]
    exact (poissonDirichletSimplex_powerSum_le_first_pow x k).trans
      (pow_le_one₀ (x.property.1 0) (poissonDirichletSimplex_coordinate_mem x.property 0).2)
  · by_contra hc
    push Not at hc
    exact hxy (poissonDirichletSimplex_eq_of_powerSums_eq x y fun s hs => hc ⟨s, hs⟩)
  · have e : ∀ x : 𝕍, (l.map fun f => poissonDirichletPowerSum f.val f.property x).prod =
        ∏ i : Fin l.length, poissonDirichletPowerSum (l.get i).val (l.get i).property x := fun x =>
      (Fin.prod_univ_fun_getElem l fun f => poissonDirichletPowerSum f.val f.property x).symm
    simp only [e]
    exact h l.length (fun i => (l.get i).val) fun i => (l.get i).property

/-- Pass a random sequence supported almost surely on the compact simplex to a
measurable simplex-valued version, preserving its law and integrals of observables. -/
theorem exists_measurable_poissonDirichletSimplex_version
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (v : Ω → ℕ → ℝ) (hv : AEMeasurable v P)
    (hV : ∀ᵐ ω ∂P, v ω ∈ 𝕍) :
    ∃ u : Ω → 𝕍,
      Measurable u ∧ (fun ω => (u ω : ℕ → ℝ)) =ᵐ[P] v := by
  have hne : Set.Nonempty 𝕍 := ⟨_, zero_mem_poissonDirichletSimplex⟩
  obtain ⟨g, hg, hmem, hvg⟩ :=
    hv.exists_ae_eq_range_subset hV hne
  refine ⟨fun ω => ⟨g ω, hmem (Set.mem_range_self ω)⟩, hg.subtype_mk, ?_⟩
  exact hvg.symm

/-- A convenient measure-determination criterion for random decreasing weights:
compare mixed higher power sums on the original probability spaces, without
having to construct the simplex-valued versions explicitly. -/
theorem identDistrib_of_poissonDirichlet_powerSum_products
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (v : Ω → ℕ → ℝ) (v' : Ω' → ℕ → ℝ)
    (hv : AEMeasurable v P) (hv' : AEMeasurable v' P')
    (hV : ∀ᵐ ω ∂P, v ω ∈ 𝕍)
    (hV' : ∀ᵐ ω ∂P', v' ω ∈ 𝕍)
    (h : ∀ (k : ℕ) (s : Fin k → ℕ), (∀ i, 2 ≤ s i) →
      (∫ ω, ∏ i, (∑' j, v ω j ^ s i) ∂P) =
        ∫ ω, ∏ i, (∑' j, v' ω j ^ s i) ∂P') :
    IdentDistrib v v' P P' := by
  obtain ⟨u, hu, hvee⟩ :=
    exists_measurable_poissonDirichletSimplex_version P v hv hV
  obtain ⟨u', hu', hvee'⟩ :=
    exists_measurable_poissonDirichletSimplex_version P' v' hv' hV'
  have heq : P.map u = P'.map u' := by
    apply poissonDirichletSimplex_measure_ext_of_powerSum_products
    intro k s hs
    rw [integral_map hu.aemeasurable (by fun_prop),
      integral_map hu'.aemeasurable (by fun_prop)]
    have ha : (fun ω => ∏ i, (poissonDirichletPowerSum (s i) (hs i)) (u ω)) =ᵐ[P]
        fun ω => ∏ i, (∑' j, v ω j ^ s i) := by
      filter_upwards [hvee] with ω hω
      rw [← hω]
      rfl
    have hb : (fun ω => ∏ i, (poissonDirichletPowerSum (s i) (hs i)) (u' ω)) =ᵐ[P']
        fun ω => ∏ i, (∑' j, v' ω j ^ s i) := by
      filter_upwards [hvee'] with ω hω
      rw [← hω]
      rfl
    rw [integral_congr_ae ha, integral_congr_ae hb]
    exact h k s hs
  have heq' : P.map (fun ω => (u ω : ℕ → ℝ)) =
      P'.map (fun ω => (u' ω : ℕ → ℝ)) := by
    calc
      _ = (P.map u).map Subtype.val := (Measure.map_map
        measurable_subtypeVal hu).symm
      _ = (P'.map u').map Subtype.val := by rw [heq]
      _ = _ := Measure.map_map
        measurable_subtypeVal hu'
  refine ⟨hv, hv', ?_⟩
  calc
    P.map v = P.map (fun ω => (u ω : ℕ → ℝ)) :=
      Measure.map_congr hvee.symm
    _ = P'.map (fun ω => (u' ω : ℕ → ℝ)) := heq'
    _ = P'.map v' := Measure.map_congr hvee'

end ProbabilityTheory
