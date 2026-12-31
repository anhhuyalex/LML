/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.InducedImage
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingDoubleCurrent
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingCriticalDecay
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingUniqueness
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingDualBox
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingYang
public import LeanMachineLearning.ForMathlib.Probability.Percolation.NoPercolation
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.BoxContours
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Probability.Gibbs.Ising.Magnetization

/-!
# Continuity of the spontaneous magnetization of the Ising model

If the second moments of the magnetization of large boxes are small in every finite volume with
free boundary condition, then the plus state at zero field has zero magnetization. The infrared
bound gives this at `β_c` in dimension at least three, and Yang's formula gives it in the plane. So
  for
`d ≥ 2` the magnetization is continuous and vanishes at `β_c`, and the Gibbs measure is unique
there.

The proof compares, on the box of side `4 k + 1`, the plus and the free two-point functions through
the double random current: their difference is small when a site is unlikely to be connected to
the boundary. The percolations of the double currents, averaged over translations, are insertion
tolerant, asymptotically translation invariant and have small average connections, so they do not
percolate. No infinite-volume current is constructed.

## Main results

* `TauCeti.IsPlusState.integral_spin_eq_zero_of_free_decay`: **decay of the free two-point
  function on average implies that the spontaneous magnetization vanishes**, in every dimension.
* `TauCeti.IsPlusState.integral_spin_criticalBeta_eq_zero`: **the spontaneous magnetization
  vanishes at `β_c`** in dimension at least two.
* `TauCeti.existsUnique_isIsingGibbs_criticalBeta`: the Gibbs measure is unique at `β_c` in
  dimension at least two.
* `TauCeti.continuousWithinAt_integral_spin_Ici`: the magnetization of the plus state is
  right-continuous in `β`, in every dimension and nonnegative field.
* `TauCeti.continuousAt_integral_spin_criticalBeta`: **the spontaneous magnetization is continuous
  at `β_c`** in dimension at least two.
* `TauCeti.IsPlusState.sq_integral_spin_two`: **Yang's formula at every `β ≥ 0`**.

## References

* M. Aizenman, H. Duminil-Copin, V. Sidoravicius, *Random currents and continuity of Ising model's
  spontaneous magnetization*, Comm. Math. Phys. 334 (2015), 719-742: the theorem and the method of
  double random currents. The averaging over translations replaces their infinite-volume currents.
* C. N. Yang, *The spontaneous magnetization of a two-dimensional Ising model*, Phys. Rev. 85
  (1952), 808-816: the plane.
-/

public section

open MeasureTheory Filter Real Finset SimpleGraph Function TauCeti.LatticeFieldTheory
open scoped Topology ENNReal

namespace TauCeti

variable {d : ℕ} {β : ℝ}

/-- The box of radius `n`. -/
local notation "B[" n "]" =>
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(Nat.cast (R := ℤ) (n))) (Nat.cast (R := ℤ) (n)))

/-- The nearest-neighbour graph induced on a finite volume. -/
local notation "𝔾[" Δ "]" =>
  (SimpleGraph.comap (Subtype.val : ↥Δ → Site d) (latticeGraph d))

/-- The number of neighbours of `v` outside `Δ`. -/
local notation "∂#[" Δ ", " v "]" =>
  (Finset.card (SimpleGraph.neighborFinset (latticeGraph d) v \ Δ))

/-- The free model on the volume `Δ`. -/
local notation "ν[" Δ ", " β "]" =>
  Measure.count.tilted (SimpleGraph.isingEnergy 𝔾[Δ] 0 fun _ ↦ (β : ℝ))

/-- The double current percolation of the box `B[2 k]` with plus boundary condition. -/
local notation "P[" β ", " k "]" =>
  SimpleGraph.doubleCurrentPercolation 𝔾[B[2 * k]]
    (fun v ↦ (β : ℝ) * ∂#[B[2 * k], Subtype.val v]) fun _ ↦ (β : ℝ)

/-- A percolation of a volume as a percolation of `ℤ^d`, translated by `-a`. -/
local notation "τ[" a "]" =>
  (fun H ↦ SimpleGraph.comap (· + (a : Site d))
    (SimpleGraph.map (Function.Embedding.subtype _) H))

/-- The average over the translations by `a ∈ B[k]` of the double current percolations. -/
local notation "M[" β ", " k "]" =>
  ((#B[k] : ℝ≥0∞))⁻¹ • ∑ a ∈ B[k], Measure.map τ[a] P[β, k]

private lemma mem_box {x : Site d} {n : ℕ} : x ∈ B[n] ↔ ∀ i, -(n : ℤ) ≤ x i ∧ x i ≤ n := by
  simp [Fintype.mem_piFinset]

private lemma box_nonempty (n : ℕ) : (B[n]).Nonempty :=
  ⟨0, mem_box.2 fun _ ↦ by simp⟩

private lemma add_mem_box {x y : Site d} {m n l : ℕ} (hx : x ∈ B[m]) (hy : y ∈ B[n])
    (h : m + n ≤ l) : x + y ∈ B[l] :=
  mem_box.2 fun i ↦ by
    have h1 := mem_box.1 hx i
    have h2 := mem_box.1 hy i
    rw [Pi.add_apply]
    omega

private lemma card_box (n : ℕ) : #B[n] = (2 * n + 1) ^ d := by
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

/-- Translating a box changes a vanishing proportion of it. -/
private lemma tendsto_card_box_sdiff (d n : ℕ) :
    Tendsto (fun k : ℕ ↦ 1 - ((2 * (k - n : ℕ) + 1 : ℝ) / (2 * k + 1)) ^ d) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ ↦ (2 * (k - n : ℕ) + 1 : ℝ) / (2 * k + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ 1 - (2 * n : ℝ) * (1 / (2 * (k : ℝ) + 1))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / (2 * (k : ℝ) + 1)) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds (tendsto_atTop_add_const_right _ _
          (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
      simpa using tendsto_const_nhds.sub (h1.const_mul (2 * n : ℝ))
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    have : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.cast_sub hk]
    field_simp
    ring
  have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub (h.pow d)
  rwa [one_pow, sub_self] at h'

/-- The sum of a function with values in `[0, 1]` over a box and over its translate differ by a
vanishing proportion of the box. -/
private lemma eventually_sum_box_shift_le (v : Site d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ f : Site d → ℝ, (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      |∑ a ∈ B[k], f (a + v) - ∑ a ∈ B[k], f a| ≤ ε * #B[k] := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v ∈ B[n] :=
    ⟨univ.sup fun i ↦ (v i).natAbs, mem_box.2 fun i ↦ by
      have := le_sup (f := fun j ↦ (v j).natAbs) (mem_univ i)
      omega⟩
  filter_upwards [(tendsto_card_box_sdiff d n).eventually (gt_mem_nhds hε),
    eventually_ge_atTop n] with k hk hnk f hf0 hf1
  set T := (B[k]).map (addRightEmbedding v) with hT
  have hsum : ∑ a ∈ B[k], f (a + v) = ∑ a ∈ T, f a := by simp [hT]
  have hcore : B[k - n] ⊆ B[k] ∩ T := fun x hx ↦ by
    refine mem_inter.2 ⟨mem_box.2 fun i ↦ ?_, ?_⟩
    · have := mem_box.1 hx i
      omega
    · refine mem_map.2 ⟨x - v, mem_box.2 fun i ↦ ?_, sub_add_cancel x v⟩
      have h1 := mem_box.1 hx i
      have h2 := mem_box.1 hn i
      rw [Pi.sub_apply]
      omega
  have hsd (S U : Finset (Site d)) (hS : #S = #B[k]) (hSU : B[k - n] ⊆ S ∩ U) :
      ∑ a ∈ S \ U, f a ≤ #B[k] - #B[k - n] := by
    refine (sum_le_sum fun a _ ↦ hf1 a).trans ?_
    have h := card_sdiff_add_card_inter S U
    have h' := card_le_card hSU
    rw [sum_const, nsmul_one]
    have : #(S \ U) + #B[k - n] ≤ #B[k] := by omega
    exact le_sub_iff_add_le.2 (by exact_mod_cast this)
  have h1 := hsd T B[k] (card_map _) (by rwa [inter_comm])
  have h2 := hsd B[k] T rfl hcore
  have hle : (#B[k] : ℝ) - #B[k - n] ≤ ε * #B[k] := by
    have hpos : (0 : ℝ) < #B[k] := Nat.cast_pos.2 (box_nonempty k).card_pos
    have heq : (#B[k] : ℝ) - #B[k - n] =
        (1 - ((2 * (k - n : ℕ) + 1 : ℝ) / (2 * k + 1)) ^ d) * #B[k] := by
      rw [card_box, card_box, div_pow]
      push_cast
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right hk.le hpos.le
  have h3 := sum_nonneg fun a (_ : a ∈ T \ B[k]) ↦ hf0 a
  have h4 := sum_nonneg fun a (_ : a ∈ B[k] \ T) ↦ hf0 a
  rw [hsum, ← sum_sdiff_sub_sum_sdiff, abs_le]
  constructor <;> linarith

private lemma isProbabilityMeasure_perc (hβ : 0 ≤ β) (k : ℕ) :
    IsProbabilityMeasure (P[β, k]) :=
  isProbabilityMeasure_doubleCurrentPercolation
    (fun _ ↦ mul_nonneg hβ (Nat.cast_nonneg _)) fun _ _ ↦ hβ

private lemma isProbabilityMeasure_average (hβ : 0 ≤ β) (k : ℕ) :
    IsProbabilityMeasure (M[β, k] : Measure (SimpleGraph (Site d))) := by
  have := isProbabilityMeasure_perc (d := d) hβ k
  refine ⟨?_⟩
  have h (a : Site d) : Measure.map τ[a] P[β, k] Set.univ = 1 := by
    rw [Measure.map_apply (.of_discrete) .univ, Set.preimage_univ, measure_univ]
  rw [smul_apply, sum_apply, sum_congr rfl fun a _ ↦ h a, sum_const,
    nsmul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (box_nonempty k).card_pos.ne')
    (ENNReal.natCast_ne_top _)

private lemma real_average (hβ : 0 ≤ β) (k : ℕ) {E : Set (SimpleGraph (Site d))}
    (hE : MeasurableSet E) :
    (M[β, k] : Measure (SimpleGraph (Site d))).real E =
      (#B[k] : ℝ)⁻¹ * ∑ a ∈ B[k], (P[β, k]).real (τ[a] ⁻¹' E) := by
  have := isProbabilityMeasure_perc (d := d) hβ k
  have h (a : Site d) : Measure.map τ[a] P[β, k] E = P[β, k] (τ[a] ⁻¹' E) :=
    Measure.map_apply (.of_discrete) hE
  rw [measureReal_def, smul_apply, sum_apply,
    sum_congr rfl fun a _ ↦ h a, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun a _ ↦ measure_ne_top _ _]
  rfl

private lemma ae_le_average (k : ℕ) :
    ∀ᵐ G ∂(M[β, k] : Measure (SimpleGraph (Site d))), G ≤ latticeGraph d := by
  refine Measure.ae_smul_measure (ae_finsetSum_measure_iff.2 fun a _ ↦ ?_) _
  have hm : MeasurableSet {G : SimpleGraph (Site d) | ¬G ≤ latticeGraph d} := by
    have : {G : SimpleGraph (Site d) | G ≤ latticeGraph d} =
        ⋂ x, ⋂ y, {G | G.Adj x y → (latticeGraph d).Adj x y} := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h a b ↦ @h a b, fun h a b ↦ h a b⟩
    refine MeasurableSet.compl (s := {G : SimpleGraph (Site d) | G ≤ latticeGraph d}) ?_
    rw [this]
    exact .iInter fun x ↦ .iInter fun y ↦ measurableSet_setOfPred.2
      ((by fun_prop : Measurable fun G : SimpleGraph (Site d) ↦ G.Adj x y).imp measurable_const)
  rw [ae_iff, Measure.map_apply (.of_discrete) hm, ← nonpos_iff_eq_zero]
  refine (measure_mono_ae ?_).trans_eq (measure_empty (μ := P[β, k]))
  filter_upwards [ae_le_doubleCurrentPercolation (G := 𝔾[B[2 * k]])
    (h := fun v ↦ β * ∂#[B[2 * k], v.val]) (J := fun _ ↦ β)] with H hH hbad
  refine absurd (fun x y hxy ↦ ?_) hbad
  simp only [comap_adj, map_adj] at hxy
  obtain ⟨u, v, huv, hu, hv⟩ := hxy
  have h : (latticeGraph d).Adj (x + a) (y + a) := by
    have h' := hH huv
    rw [comap_adj] at h'
    simp only [Function.Embedding.subtype_apply] at hu hv
    rwa [hu, hv] at h'
  rw [latticeGraph_adj] at h ⊢
  simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using h

/-- Adding to a percolation of a volume the bonds inside a translate of `S` is, after the
translation, adding the bonds inside `S`. -/
private lemma map_sup_eq {S : Finset (Site d)} {n k : ℕ} (hn : S ⊆ B[n]) (hk : n ≤ k)
    {a : Site d} (ha : a ∈ B[k]) (H : SimpleGraph (B[2 * k]))
    (T : Finset (𝔾[B[2 * k]]).edgeSet)
    (hT : ∀ e, e ∈ T ↔ ∀ v ∈ (e : Sym2 (B[2 * k])), v.val - a ∈ S) :
    τ[a] (H ⊔ fromEdgeSet (Subtype.val '' (T : Set (𝔾[B[2 * k]]).edgeSet))) =
      τ[a] H ⊔ (latticeGraph d ⊓ SimpleGraph.fromRel fun u v ↦ u ∈ S ∧ v ∈ S) := by
  have hmem {x : Site d} (hx : x ∈ S) : x + a ∈ B[2 * k] :=
    add_mem_box (hn hx) ha (by omega)
  have hlat (x y : Site d) : (latticeGraph d).Adj (x + a) (y + a) ↔ (latticeGraph d).Adj x y := by
    simp only [latticeGraph_adj, Pi.add_apply, add_sub_add_right_eq_sub]
  have hF : SimpleGraph.comap (· + a) (SimpleGraph.map (Function.Embedding.subtype _)
      (fromEdgeSet (Subtype.val '' (T : Set (𝔾[B[2 * k]]).edgeSet)))) =
      latticeGraph d ⊓ SimpleGraph.fromRel fun u v ↦ u ∈ S ∧ v ∈ S := by
    ext x y
    simp only [comap_adj, map_adj, fromEdgeSet_adj, inf_adj, fromRel_adj, Set.mem_image,
      mem_coe]
    constructor
    · rintro ⟨u, v, ⟨⟨e, he, heq⟩, -⟩, hu, hv⟩
      have hadj : (𝔾[B[2 * k]]).Adj u v := by
        have := e.property
        rwa [heq] at this
      have h := (hT e).1 he
      rw [heq] at h
      have hxS := h u (Sym2.mem_mk_left _ _)
      have hyS := h v (Sym2.mem_mk_right _ _)
      simp only [Function.Embedding.subtype_apply] at hu hv
      rw [hu, add_sub_cancel_right] at hxS
      rw [hv, add_sub_cancel_right] at hyS
      rw [comap_adj, hu, hv, hlat] at hadj
      exact ⟨hadj, hadj.ne, .inl ⟨hxS, hyS⟩⟩
    · rintro ⟨hadj, hne, h⟩
      have hS : x ∈ S ∧ y ∈ S := h.elim id And.symm
      have hG : (𝔾[B[2 * k]]).Adj ⟨x + a, hmem hS.1⟩ ⟨y + a, hmem hS.2⟩ := (hlat x y).2 hadj
      refine ⟨_, _, ⟨⟨⟨s(_, _), hG⟩, (hT _).2 fun v hv ↦ ?_, rfl⟩, hG.ne⟩, rfl, rfl⟩
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · simpa using hS.1
      · simpa using hS.2
  rw [← hF]
  ext x y
  simp only [comap_adj, sup_adj, map_adj]
  exact ⟨fun ⟨u, v, h, hu, hv⟩ ↦ h.imp (fun h ↦ ⟨u, v, h, hu, hv⟩) fun h ↦ ⟨u, v, h, hu, hv⟩,
    fun h ↦ h.elim (fun ⟨u, v, h, hu, hv⟩ ↦ ⟨u, v, .inl h, hu, hv⟩)
      fun ⟨u, v, h, hu, hv⟩ ↦ ⟨u, v, .inr h, hu, hv⟩⟩

/-- The number of bonds of a volume joining sites of a translate of `S` is at most `#S ^ 2`. -/
private lemma card_edges_le {S Δ : Finset (Site d)} {a : Site d} (T : Finset (𝔾[Δ]).edgeSet)
    (hT : ∀ e ∈ T, ∀ v ∈ (e : Sym2 Δ), v.val - a ∈ S) : #T ≤ #S ^ 2 := by
  classical
  have hmaps : Set.MapsTo (fun e : (𝔾[Δ]).edgeSet ↦ (e : Sym2 Δ).map fun v ↦ v.val - a)
      T (S.sym2) := fun e he ↦ by
    refine mem_sym2_iff.2 fun y hy ↦ ?_
    obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.1 hy
    exact hT e he v hv
  refine (card_le_card_of_injOn _ hmaps fun e _ e' _ h ↦ ?_).trans ?_
  · exact Subtype.ext (Sym2.map.injective
      (fun u v h ↦ Subtype.val_injective (sub_left_injective h)) h)
  · rw [card_sym2, Nat.choose_two_right, sq]
    refine Nat.div_le_of_le_mul ?_
    rcases Nat.eq_zero_or_pos #S with h | h
    · simp [h]
    · rw [Nat.add_sub_cancel]
      nlinarith

/-- The averaged percolations are insertion tolerant, uniformly. -/
private lemma average_insertion (hβ : 0 < β) (S : Finset (Site d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ E : Set (SimpleGraph (Site d)), MeasurableSet E →
      (M[β, k] : Measure (SimpleGraph (Site d))).real
          ((fun G ↦ G ⊔ (latticeGraph d ⊓ SimpleGraph.fromRel fun u v ↦ u ∈ S ∧ v ∈ S)) ⁻¹' E) ≤
        C * (M[β, k] : Measure (SimpleGraph (Site d))).real E := by
  classical
  set C : ℝ := (1 + 2 / β ^ 2) ^ (#S ^ 2) with hC
  have hC1 : 1 ≤ 1 + 2 / β ^ 2 := le_add_of_nonneg_right (by positivity)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, S ⊆ B[n] :=
    ⟨S.sup fun x ↦ univ.sup fun i ↦ (x i).natAbs, fun x hx ↦ mem_box.2 fun i ↦ by
      have := (le_sup (f := fun j ↦ (x j).natAbs) (mem_univ i)).trans
        (le_sup (f := fun y : Site d ↦ univ.sup fun j ↦ (y j).natAbs) hx)
      omega⟩
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop n] with k hk E hE
  have hsup : Measurable fun G : SimpleGraph (Site d) ↦
      G ⊔ (latticeGraph d ⊓ SimpleGraph.fromRel fun u v ↦ u ∈ S ∧ v ∈ S) :=
    SimpleGraph.measurable_iff_adj.2 fun u v ↦ by
      simp only [sup_adj]
      exact (by fun_prop : Measurable fun G : SimpleGraph (Site d) ↦ G.Adj u v).or
        measurable_const
  rw [real_average hβ.le k (hsup hE), real_average hβ.le k hE, mul_left_comm, mul_sum _ _ C]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a ha ↦ ?_) (by positivity)
  set T : Finset (𝔾[B[2 * k]]).edgeSet :=
    {e | ∀ v ∈ (e : Sym2 (B[2 * k])), v.val - a ∈ S} with hT
  have hTcard : #T ≤ #S ^ 2 := card_edges_le T fun e he ↦ (mem_filter.1 he).2
  have hkey := real_sup_doubleCurrentPercolation_le (G := 𝔾[B[2 * k]])
    (h := fun v ↦ β * ∂#[B[2 * k], v.val]) (J := fun _ ↦ β)
    (fun v ↦ mul_nonneg hβ.le (Nat.cast_nonneg _)) (fun _ _ ↦ hβ.le) T (fun _ _ ↦ hβ)
    (τ[a] ⁻¹' E)
  rw [prod_const] at hkey
  have hset : τ[a] ⁻¹' ((fun G ↦ G ⊔ (latticeGraph d ⊓
        SimpleGraph.fromRel fun u v ↦ u ∈ S ∧ v ∈ S)) ⁻¹' E) =
      {H | H ⊔ fromEdgeSet (Subtype.val '' (T : Set (𝔾[B[2 * k]]).edgeSet)) ∈ τ[a] ⁻¹' E} := by
    ext H
    have hmap : τ[a] (H ⊔ fromEdgeSet (Subtype.val '' (T : Set (𝔾[B[2 * k]]).edgeSet))) =
        τ[a] H ⊔ (latticeGraph d ⊓ SimpleGraph.fromRel fun u v ↦ u ∈ S ∧ v ∈ S) :=
      map_sup_eq hn hk ha H T fun e ↦ by simp [hT]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmap]
  rw [hset]
  exact hkey.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hC1 hTcard) measureReal_nonneg)

/-- The averaged percolations are asymptotically translation invariant. -/
private lemma average_invariant (hβ : 0 ≤ β) (v : Site d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ E : Set (SimpleGraph (Site d)), MeasurableSet E →
      |(M[β, k] : Measure (SimpleGraph (Site d))).real
            ((fun G ↦ G.comap (· + v)) ⁻¹' E) -
          (M[β, k] : Measure (SimpleGraph (Site d))).real E| ≤ ε := by
  filter_upwards [eventually_sum_box_shift_le v hε] with k hk E hE
  have := isProbabilityMeasure_perc (d := d) hβ k
  have hm : Measurable fun G : SimpleGraph (Site d) ↦ G.comap (· + v) :=
    SimpleGraph.measurable_iff_adj.2 fun x y ↦ by
      simp only [comap_adj]
      fun_prop
  have hshift (a : Site d) :
      (τ[a] : SimpleGraph (B[2 * k]) → SimpleGraph (Site d)) ⁻¹'
          ((fun G ↦ G.comap (· + v)) ⁻¹' E) =
        (τ[a + v] : SimpleGraph (B[2 * k]) → SimpleGraph (Site d)) ⁻¹' E := by
    ext H
    have h : (SimpleGraph.comap (· + v) (τ[a] H)) = τ[a + v] H := by
      ext x y
      simp only [comap_adj, add_assoc, add_comm v a]
    simp only [Set.mem_preimage, h]
  have h := hk (fun a ↦ (P[β, k]).real (τ[a] ⁻¹' E)) (fun _ ↦ measureReal_nonneg)
    fun _ ↦ measureReal_le_one
  have hN : (0 : ℝ) < #B[k] := Nat.cast_pos.2 (box_nonempty k).card_pos
  rw [real_average hβ k (hm hE), real_average hβ k hE,
    sum_congr rfl fun a _ ↦ by rw [hshift a], ← mul_sub, abs_mul, abs_inv, abs_of_pos hN,
    inv_mul_le_iff₀ hN]
  exact h.trans_eq (mul_comm _ _)

private lemma integral_spin_mul_spin_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {J : ℝ} (hJ : 0 ≤ J) (u v : V) :
    0 ≤ ∫ z, ((z u : ℤˣ) : ℝ) * ((z v : ℤˣ) : ℝ)
      ∂Measure.count.tilted (G.isingEnergy 0 fun _ ↦ J) := by
  have h := abs_integral_tilted_isingEnergy_le (G := G) (G' := G) (h := 0) (h' := 0)
    (J := fun _ ↦ J) (J' := fun _ ↦ J) le_rfl (fun _ ↦ by simp) (fun _ _ ↦ hJ)
    (fun _ _ ↦ (abs_of_nonneg hJ).le)
    (Pi.evalMonoidHom (fun _ : V ↦ ℤˣ) u * Pi.evalMonoidHom (fun _ : V ↦ ℤˣ) v)
  simp only [mul_apply, Pi.evalMonoidHom_apply, Units.val_mul, Int.cast_mul] at h
  exact (abs_nonneg _).trans h

/-- The connection probabilities of the double current percolation are at most the free two-point
function. -/
private lemma real_reachable_perc_le (hβ : 0 ≤ β) (k : ℕ) (u v : B[2 * k]) :
    (P[β, k]).real {H | H.Reachable u v} ≤
      ∫ z, ((z u : ℤˣ) : ℝ) * ((z v : ℤˣ) : ℝ) ∂ν[B[2 * k], β] := by
  rw [real_reachable_doubleCurrentPercolation (fun _ ↦ mul_nonneg hβ (Nat.cast_nonneg _))
    fun _ _ ↦ hβ]
  refine mul_le_of_le_one_left (integral_spin_mul_spin_nonneg _ hβ u v) ?_
  have := isProbabilityMeasure_tilted (μ := (Measure.count : Measure (B[2 * k] → ℤˣ)))
    (f := (𝔾[B[2 * k]]).isingEnergy (fun w ↦ β * ∂#[B[2 * k], w.val]) fun _ ↦ β)
    Integrable.of_finite
  have hle (z : B[2 * k] → ℤˣ) : ((z u : ℤˣ) : ℝ) * ((z v : ℤˣ) : ℝ) ≤ 1 := by
    rcases Int.units_eq_one_or (z u) with h | h <;>
      rcases Int.units_eq_one_or (z v) with h' | h' <;> simp [h, h']
  exact (integral_mono Integrable.of_finite (integrable_const 1) hle).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- The second moment of the magnetization of a translate of `B[m]` as a double sum. -/
private lemma sum_free_eq {Δ : Finset (Site d)} {m : ℕ} {a : Site d}
    (h : (B[m]).map (addRightEmbedding a) ⊆ Δ) (g : Site d → Site d → ℝ)
    (hg : ∀ x (hx : x ∈ Δ) y (hy : y ∈ Δ),
      g x y = ∫ z, ((z ⟨x, hx⟩ : ℤˣ) : ℝ) * ((z ⟨y, hy⟩ : ℤˣ) : ℝ) ∂ν[Δ, β]) :
    ∑ x ∈ B[m], ∑ y ∈ B[m], g (x + a) (y + a) =
      ∫ z, (∑ x ∈ ((B[m]).map (addRightEmbedding a)).attach,
        ((z ⟨x.val, h x.property⟩ : ℤˣ) : ℝ)) ^ 2 ∂ν[Δ, β] := by
  set S := (B[m]).map (addRightEmbedding a) with hS
  have hsum (f : Site d → ℝ) : ∑ x ∈ B[m], f (x + a) = ∑ x ∈ S.attach, f x.val := by
    rw [sum_attach S f, hS, sum_map]
    rfl
  rw [sum_congr rfl fun x _ ↦ hsum (g (x + a)), hsum fun x ↦ ∑ y ∈ S.attach, g x y.val]
  simp only [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  exact sum_congr rfl fun y _ ↦ hg _ _ _ _

/-- The average connection probabilities of the averaged percolations are small. -/
private lemma average_decay (hβ : 0 ≤ β) {m : ℕ} {ε : ℝ}
    (hm : ∀ (a : Site d) (Δ : Finset (Site d)) (h : (B[m]).map (addRightEmbedding a) ⊆ Δ),
      ∫ z, (∑ x ∈ ((B[m]).map (addRightEmbedding a)).attach,
        ((z ⟨x.val, h x.property⟩ : ℤˣ) : ℝ)) ^ 2
        ∂ν[Δ, β] ≤ ε * #B[m] ^ 2) :
    ∀ᶠ k : ℕ in atTop, ∑ x ∈ B[m], ∑ y ∈ B[m],
      (M[β, k] : Measure (SimpleGraph (Site d))).real {G | G.Reachable x y} ≤
        ε * #B[m] ^ 2 := by
  filter_upwards [eventually_ge_atTop m] with k hk
  have := isProbabilityMeasure_perc (d := d) hβ k
  have hN : (0 : ℝ) < #B[k] := Nat.cast_pos.2 (box_nonempty k).card_pos
  simp only [real_average hβ k (measurableSet_setOf_reachable _ _), ← mul_sum]
  rw [inv_mul_le_iff₀ hN, sum_congr rfl fun x _ ↦ sum_comm, sum_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun a ha ↦ ?_
  have hsub : (B[m]).map (addRightEmbedding a) ⊆ B[2 * k] := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    exact add_mem_box hy ha (by omega)
  refine le_trans ?_ (hm a _ hsub)
  set g : Site d → Site d → ℝ := fun x y ↦
    if h : x ∈ B[2 * k] ∧ y ∈ B[2 * k] then
      ∫ z, ((z ⟨x, h.1⟩ : ℤˣ) : ℝ) * ((z ⟨y, h.2⟩ : ℤˣ) : ℝ) ∂ν[B[2 * k], β]
    else 0 with hg
  have hle : ∀ x ∈ B[m], ∀ y ∈ B[m],
      (P[β, k]).real (τ[a] ⁻¹' {G | G.Reachable x y}) ≤ g (x + a) (y + a) := fun x hx y hy ↦ by
    have hx' : x + a ∈ B[2 * k] := add_mem_box hx ha (by omega)
    have hy' : y + a ∈ B[2 * k] := add_mem_box hy ha (by omega)
    rw [hg]
    simp only [dite_eq_left (And.intro hx' hy')]
    refine (measureReal_mono fun H hH ↦ ?_).trans (real_reachable_perc_le hβ k _ _)
    have h : (τ[a] H).Reachable x y := hH
    have h' := h.map (Iso.comap (Equiv.addRight a)
      (H.map (Function.Embedding.subtype _))).toHom
    obtain ⟨w, hw, hr⟩ := (H.reachable_map_iff (Function.Embedding.subtype _)
      ⟨x + a, hx'⟩ (y + a)).1 h'
    rwa [show w = ⟨y + a, hy'⟩ from Subtype.ext hw] at hr
  refine (sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦ hle x hx y hy).trans_eq ?_
  exact sum_free_eq hsub g fun x hx y hy ↦ by simp only [hg, dite_eq_left (And.intro hx hy)]

/-- Two sites of a translate of `B[m]` are joined, in a box containing it, by a path shorter than
the number of sites of `B[m]`. -/
private lemma exists_isPath_box {m k : ℕ} (hmk : m ≤ k) {a q q' : Site d} (ha : a ∈ B[k])
    (hq : q ∈ B[m]) (hq' : q' ∈ B[m]) {hu : q + a ∈ B[2 * k]} {hv : q' + a ∈ B[2 * k]} :
    ∃ p : (𝔾[B[2 * k]]).Walk ⟨q + a, hu⟩ ⟨q' + a, hv⟩, p.IsPath ∧ p.length ≤ #B[m] := by
  classical
  set c : Site d := fun _ ↦ (m : ℤ) with hc
  set C : Finset (Site d) := Fintype.piFinset fun _ ↦ Finset.Ico (0 : ℤ) (2 * m + 1 : ℕ) with hC
  have hmem {x : Site d} : x ∈ C ↔ x - c ∈ B[m] := by
    simp only [hC, Fintype.mem_piFinset, mem_Ico, hc]
    simp only [mem_Icc]
    refine forall_congr' fun i ↦ ?_
    change _ ↔ (-(m : ℤ) ≤ x i - m ∧ x i - m ≤ m)
    omega
  have hadd (x : C) : x.val - c + a ∈ B[2 * k] :=
    add_mem_box (hmem.1 x.property) ha (by omega)
  let φ : SimpleGraph.comap (Subtype.val : C → Site d) (latticeGraph d) →g 𝔾[B[2 * k]] :=
    ⟨fun x ↦ ⟨x.val - c + a, hadd x⟩, fun {x y} h ↦ by
      simp only [comap_adj, latticeGraph_adj, Pi.add_apply, Pi.sub_apply,
        add_sub_add_right_eq_sub, sub_sub_sub_cancel_right] at h ⊢
      exact h⟩
  have hφ : Function.Injective φ := fun x y h ↦
    Subtype.ext (sub_left_injective (add_right_cancel (Subtype.ext_iff.1 h)))
  have hcube (x : Site d) (hx : x ∈ B[m]) : x + c ∈ C := hmem.2 (by rwa [add_sub_cancel_right])
  obtain ⟨w⟩ := preconnected_box (d := d) (n := 2 * m + 1) (by omega)
    ⟨q + c, hcube q hq⟩ ⟨q' + c, hcube q' hq'⟩
  have himg (x : Site d) (hx : x ∈ B[m]) (h : x + a ∈ B[2 * k]) :
      φ ⟨x + c, hcube x hx⟩ = ⟨x + a, h⟩ :=
    Subtype.ext (by
      change x + c - c + a = x + a
      rw [add_sub_cancel_right])
  refine ⟨(w.toPath.val.map φ).copy (himg q hq hu) (himg q' hq' hv), ?_, ?_⟩
  · rw [Walk.isPath_copy]
    exact w.toPath.property.map hφ
  · rw [Walk.length_copy, Walk.length_map]
    refine w.toPath.property.length_lt.le.trans_eq ?_
    rw [Fintype.card_coe, card_box, Fintype.card_piFinset, prod_const, card_univ,
      Fintype.card_fin, Int.card_Ico, sub_zero, Int.toNat_natCast]

/-- The square of the spontaneous magnetization is at most the free two-point function of two sites
of a translate of `B[m]`, up to the probability that one of them is connected to the boundary. -/
private lemma IsPlusState.sq_integral_spin_le (hβ : 0 < β) {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β 0 μ) {m k : ℕ} (hmk : m ≤ k) {a q q' : Site d} (ha : a ∈ B[k])
    (hq : q ∈ B[m]) (hq' : q' ∈ B[m]) (hu : q + a ∈ B[2 * k]) (hv : q' + a ∈ B[2 * k]) :
    (∫ ω, spin ω.val 0 ∂μ) ^ 2 ≤
      (∫ z, ((z ⟨q + a, hu⟩ : ℤˣ) : ℝ) * ((z ⟨q' + a, hv⟩ : ℤˣ) : ℝ) ∂ν[B[2 * k], β]) +
        √((1 + β⁻¹) ^ #B[m]) * √((P[β, k]).real
          {H | ∃ w : B[2 * k], β * ∂#[B[2 * k], w.val] ≠ 0 ∧ H.Reachable ⟨q + a, hu⟩ w}) := by
  set u : B[2 * k] := ⟨q + a, hu⟩ with hudef
  set v : B[2 * k] := ⟨q' + a, hv⟩ with hvdef
  have hh (w : B[2 * k]) : 0 ≤ β * ∂#[B[2 * k], w.val] := mul_nonneg hβ.le (Nat.cast_nonneg _)
  have hplus (w : B[2 * k]) : ∫ ω, spin ω.val 0 ∂μ ≤ ∫ z, ((z w : ℤˣ) : ℝ) ∂Measure.count.tilted
      ((𝔾[B[2 * k]]).isingEnergy (fun w ↦ β * ∂#[B[2 * k], w.val]) fun _ ↦ β) := by
    refine (hμ.integral_spin_le_integral_gibbsDistribution hβ.le (B[2 * k]) w.val).trans_eq ?_
    rw [integral_gibbsDistribution_isingPotential_bot]
    simp only [zero_add]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    change spin (updateFinset (⊥ : Site d → Bool) (B[2 * k]) fun v ↦ decide (z v = -1)) w.val = _
    rw [spin_def, updateFinset_def]
    beta_reduce
    rw [dite_eq_left w.property]
    rcases Int.units_eq_one_or (z w) with h | h <;>
      simp [h, show (1 : ℤˣ) ≠ -1 by decide]
  have hm0 := hμ.integral_spin_nonneg hβ.le le_rfl
  have hgks := (mul_le_mul (hplus u) (hplus v) hm0 (hm0.trans (hplus u))).trans
    (integral_spin_mul_integral_spin_le 𝔾[B[2 * k]] (J := fun _ ↦ β) hh (fun _ _ ↦ hβ.le) u v)
  obtain ⟨p, hp, hlen⟩ := exists_isPath_box hmk ha hq hq'
  have hpath := integral_spin_mul_spin_sub_le_sqrt (G := 𝔾[B[2 * k]]) (J := fun _ ↦ β) hh
    (fun _ _ ↦ hβ.le) hp fun _ _ ↦ hβ
  rw [← sq] at hgks
  refine hgks.trans (sub_le_iff_le_add'.1 (hpath.trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))))
  rw [prod_const]
  refine pow_le_pow_right₀ (le_add_of_nonneg_right (inv_nonneg.2 hβ.le)) (le_trans ?_ hlen)
  refine (card_le_card_of_injOn (t := p.edges.toFinset) Subtype.val (fun e he ↦ ?_)
    Subtype.val_injective.injOn).trans (p.edges.toFinset_card_le.trans p.length_edges.le)
  exact List.mem_toFinset.2 (by simpa only [coe_filter, mem_univ, true_and,
    Set.mem_ofPred_eq, mem_coe, mem_filter] using he)

/-- If a number is at most `g a q q' + K r a q` for all `a`, `q`, `q'`, and the averages of
`g` and of `r` are at most `ε` and `c`, then it is at most `ε + K c`. -/
private lemma le_add_of_averages {α κ : Type*} {A : Finset α} {Q : Finset κ} (hA : A.Nonempty)
    (hQ : Q.Nonempty) (g : α → κ → κ → ℝ) (r : α → κ → ℝ) {t K ε c : ℝ} (hK : 0 ≤ K)
    (h : ∀ a ∈ A, ∀ q ∈ Q, ∀ q' ∈ Q, t ≤ g a q q' + K * r a q)
    (hg : ∀ a ∈ A, ∑ q ∈ Q, ∑ q' ∈ Q, g a q q' ≤ ε * #Q ^ 2)
    (hr : ∀ q ∈ Q, ∑ a ∈ A, r a q ≤ #A * c) : t ≤ ε + K * c := by
  have hA' : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hQ' : (0 : ℝ) < #Q := Nat.cast_pos.2 hQ.card_pos
  have h1 : ∑ a ∈ A, ∑ q ∈ Q, ∑ _q' ∈ Q, t ≤
      ∑ a ∈ A, ∑ q ∈ Q, ((∑ q' ∈ Q, g a q q') + #Q * (K * r a q)) :=
    sum_le_sum fun a ha ↦ sum_le_sum fun q hq ↦ by
      refine (sum_le_sum fun q' hq' ↦ h a ha q hq q' hq').trans_eq ?_
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have h2 : ∑ a ∈ A, ∑ q ∈ Q, ∑ q' ∈ Q, g a q q' ≤ #A * (ε * #Q ^ 2) := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ hg
  have h3 : ∑ a ∈ A, ∑ q ∈ Q, r a q ≤ #Q * (#A * c) := by
    rw [sum_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ hr
  simp only [sum_add_distrib, ← mul_sum] at h1
  have h4 := h1.trans (add_le_add h2 (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h3 hK) hQ'.le))
  simp only [sum_const, nsmul_eq_mul] at h4
  refine le_of_mul_le_mul_left (a := (#A : ℝ) * #Q ^ 2) ?_ (mul_pos hA' (pow_pos hQ' 2))
  linear_combination h4

/-- A site of the box which is connected to the boundary of the volume `B[2 k]` is, seen from
its translate, connected to the outside of a large box. -/
private lemma setOf_reachable_boundary_subset {m n k : ℕ} (hk : n + m + 1 ≤ k) {a q : Site d}
    (ha : a ∈ B[k]) (hq : q ∈ B[m]) (hu : q + a ∈ B[2 * k]) :
    {H : SimpleGraph (B[2 * k]) |
        ∃ w : B[2 * k], β * ∂#[B[2 * k], w.val] ≠ 0 ∧ H.Reachable ⟨q + a, hu⟩ w} ⊆
      (τ[a + q] : SimpleGraph (B[2 * k]) → SimpleGraph (Site d)) ⁻¹'
        {G | ∃ y ∉ B[n], G.Reachable 0 y} := by
  rintro H ⟨w, hw, hr⟩
  obtain ⟨z, hz⟩ : (SimpleGraph.neighborFinset (latticeGraph d) w.val \ B[2 * k]).Nonempty :=
    card_ne_zero.1 fun h ↦ hw (by rw [h, Nat.cast_zero, mul_zero])
  replace hz := mem_sdiff.1 hz
  rw [mem_neighborFinset] at hz
  refine ⟨w.val - (a + q), fun hy ↦ hz.2 (mem_box.2 fun i ↦ ?_), ?_⟩
  · have h1 := mem_box.1 hy i
    have h2 := mem_box.1 ha i
    have h3 := mem_box.1 hq i
    have h4 : |w.val i - z i| ≤ 1 := by
      rw [← (latticeGraph_adj.1 hz.1)]
      exact single_le_sum (f := fun j ↦ |w.val j - z j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i)
    rw [abs_le] at h4
    simp only [Pi.sub_apply, Pi.add_apply] at h1
    omega
  · have h := hr.map (Embedding.map (Function.Embedding.subtype _) H).toHom
    have h' := h.map (Iso.comap (Equiv.addRight (a + q))
      (H.map (Function.Embedding.subtype _))).symm.toHom
    have h0 : (Equiv.addRight (a + q)).symm (q + a) = 0 := by
      rw [add_comm q]
      exact (Equiv.addRight (a + q)).symm_apply_eq.2 (zero_add _).symm
    have h1 : (Equiv.addRight (a + q)).symm w.val = w.val - (a + q) :=
      (Equiv.addRight (a + q)).symm_apply_eq.2 (sub_add_cancel _ _).symm
    change (τ[a + q] H).Reachable ((Equiv.addRight (a + q)).symm (q + a))
      ((Equiv.addRight (a + q)).symm w.val) at h'
    rwa [h0, h1] at h'

/-- Cauchy-Schwarz for the average of square roots. -/
private lemma sum_sqrt_le_card_mul {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    {c : ℝ} (hc : 0 ≤ c) (h : ∑ i ∈ s, f i ≤ #s * c) : ∑ i ∈ s, √(f i) ≤ #s * √c := by
  have h1 : (∑ i ∈ s, √(f i)) ^ 2 ≤ #s * ∑ i ∈ s, f i :=
    (sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ √(f i))).trans_eq
      (by simp only [Real.sq_sqrt (hf _)])
  refine le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (h1.trans ?_)
  rw [mul_pow, Real.sq_sqrt hc, sq (#s : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- At a large scale `k`, with small connection probabilities to the outside of a box and small
average free two-point function, the spontaneous magnetization is small. -/
private lemma IsPlusState.sq_integral_spin_le_add (hβ : 0 < β) {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β 0 μ) {m n k : ℕ} (hk : n + m + 1 ≤ k) {ε η : ℝ} (hη : 0 ≤ η)
    (hfree : ∀ (a : Site d) (Δ : Finset (Site d)) (h : (B[m]).map (addRightEmbedding a) ⊆ Δ),
      ∫ z, (∑ x ∈ ((B[m]).map (addRightEmbedding a)).attach,
        ((z ⟨x.val, h x.property⟩ : ℤˣ) : ℝ)) ^ 2 ∂ν[Δ, β] ≤ ε * #B[m] ^ 2)
    (hout : (M[β, k] : Measure (SimpleGraph (Site d))).real
      {G | ∃ y ∉ B[n], G.Reachable 0 y} ≤ η)
    (hinv : ∀ q ∈ B[m], ∀ E : Set (SimpleGraph (Site d)), MeasurableSet E →
      |(M[β, k] : Measure (SimpleGraph (Site d))).real ((fun G ↦ G.comap (· + q)) ⁻¹' E) -
        (M[β, k] : Measure (SimpleGraph (Site d))).real E| ≤ η)
    (hE : MeasurableSet {G : SimpleGraph (Site d) | ∃ y ∉ B[n], G.Reachable 0 y}) :
    (∫ ω, spin ω.val 0 ∂μ) ^ 2 ≤ ε + √((1 + β⁻¹) ^ #B[m]) * √(2 * η) := by
  set t := (∫ ω, spin ω.val 0 ∂μ) ^ 2 with ht
  set K := √((1 + β⁻¹) ^ #B[m]) with hK
  set E := {G : SimpleGraph (Site d) | ∃ y ∉ B[n], G.Reachable 0 y} with hEdef
  have hmem {x a : Site d} (hx : x ∈ B[m]) (ha : a ∈ B[k]) : x + a ∈ B[2 * k] :=
    add_mem_box hx ha (by omega)
  have hN : (0 : ℝ) < #B[k] := Nat.cast_pos.2 (box_nonempty k).card_pos
  have hQ : (0 : ℝ) < #B[m] := Nat.cast_pos.2 (box_nonempty m).card_pos
  set p : Site d → Site d → ℝ := fun a q ↦
    (P[β, k]).real ((τ[a + q] : SimpleGraph (B[2 * k]) → SimpleGraph (Site d)) ⁻¹' E) with hp
  set g : Site d → Site d → ℝ := fun x y ↦
    if h : x ∈ B[2 * k] ∧ y ∈ B[2 * k] then
      ∫ z, ((z ⟨x, h.1⟩ : ℤˣ) : ℝ) * ((z ⟨y, h.2⟩ : ℤˣ) : ℝ) ∂ν[B[2 * k], β]
    else 0 with hg
  have hpoint : ∀ a ∈ B[k], ∀ q ∈ B[m], ∀ q' ∈ B[m], t ≤ g (q + a) (q' + a) + K * √(p a q) := by
    intro a ha q hq q' hq'
    refine (hμ.sq_integral_spin_le hβ (by omega : m ≤ k) ha hq hq' (hmem hq ha)
      (hmem hq' ha)).trans (add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)))
    · rw [hg]
      simp only [dite_eq_left (And.intro (hmem hq ha) (hmem hq' ha))]
    · have := isProbabilityMeasure_perc (d := d) hβ.le k
      exact measureReal_mono (setOf_reachable_boundary_subset hk ha hq _)
  have hfree' : ∀ a ∈ B[k], ∑ q ∈ B[m], ∑ q' ∈ B[m], g (q + a) (q' + a) ≤ ε * #B[m] ^ 2 :=
    fun a ha ↦ by
      have hsub : (B[m]).map (addRightEmbedding a) ⊆ B[2 * k] := fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
        exact hmem hy ha
      exact (sum_free_eq hsub g fun x hx y hy ↦ by simp only [hg, dite_eq_left
        (And.intro hx hy)]).trans_le (hfree a _ hsub)
  have hsqrt : ∀ q ∈ B[m], ∑ a ∈ B[k], √(p a q) ≤ #B[k] * √(2 * η) := fun q hq ↦ by
    refine sum_sqrt_le_card_mul _ (fun _ ↦ measureReal_nonneg) (by positivity) ?_
    have hm : Measurable fun G : SimpleGraph (Site d) ↦ G.comap (· + q) :=
      SimpleGraph.measurable_iff_adj.2 fun x y ↦ by
        simp only [comap_adj]
        fun_prop
    have h1 := (le_abs_self _).trans (hinv q hq E hE)
    have h2 : (M[β, k] : Measure (SimpleGraph (Site d))).real
        ((fun G ↦ G.comap (· + q)) ⁻¹' E) ≤ 2 * η := by linarith
    rw [real_average hβ.le k (hm hE), inv_mul_le_iff₀ hN] at h2
    refine (sum_congr rfl fun a _ ↦ ?_).trans_le h2
    have h : (τ[a + q] : SimpleGraph (B[2 * k]) → SimpleGraph (Site d)) ⁻¹' E =
        τ[a] ⁻¹' ((fun G ↦ G.comap (· + q)) ⁻¹' E) := by
      ext H
      have h : (SimpleGraph.comap (· + q) (τ[a] H)) = τ[a + q] H := by
        ext x y
        simp only [comap_adj, add_assoc, add_comm q a]
      simp only [Set.mem_preimage, h]
    simp only [h]
  exact le_add_of_averages (box_nonempty k) (box_nonempty m) (fun a q q' ↦ g (q + a) (q' + a))
    (fun a q ↦ √(p a q)) (Real.sqrt_nonneg _) hpoint hfree' hsqrt

private lemma measurableSet_outside (n : ℕ) :
    MeasurableSet {G : SimpleGraph (Site d) | ∃ y ∉ B[n], G.Reachable 0 y} := by
  have : {G : SimpleGraph (Site d) | ∃ y ∉ B[n], G.Reachable 0 y} =
      ⋃ y ∈ {y : Site d | y ∉ B[n]}, {G | G.Reachable 0 y} := by
    ext G
    simp
  rw [this]
  exact .biUnion (Set.to_countable _) fun y _ ↦ measurableSet_setOf_reachable 0 y

/-- **Decay of the free two-point function on average implies that the spontaneous magnetization
vanishes**: if for every `ε > 0` there is a box such that the second moment of the magnetization of
its translates is at most `ε` times the square of its volume, in every finite volume with free
boundary condition, then the plus state at zero field has zero magnetization. -/
theorem IsPlusState.integral_spin_eq_zero_of_free_decay (hβ : 0 < β)
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ (a : Site d) (Δ : Finset (Site d))
      (h : (B[m]).map (addRightEmbedding a) ⊆ Δ),
      ∫ z, (∑ x ∈ ((B[m]).map (addRightEmbedding a)).attach,
        ((z ⟨x.val, h x.property⟩ : ℤˣ) : ℝ)) ^ 2
        ∂ν[Δ, β] ≤ ε * #B[m] ^ 2)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β 0 μ) :
    ∫ ω, spin ω.val 0 ∂μ = 0 := by
  set t := ∫ ω, spin ω.val 0 ∂μ with ht
  refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg t))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add, ← add_halves ε]
  obtain ⟨m, hm⟩ := hdecay (ε / 2) (half_pos hε)
  set K : ℝ := √((1 + β⁻¹) ^ #B[m]) with hK
  have hK0 : 0 < K := Real.sqrt_pos.2 (pow_pos (by positivity) _)
  set η : ℝ := (ε / 2 / K) ^ 2 / 2 with hη
  have hη0 : 0 < η := by positivity
  have (k : ℕ) := isProbabilityMeasure_average (d := d) hβ.le k
  obtain ⟨n, hn⟩ := eventually_real_reachable_outside_le
    (fun k ↦ (M[β, k] : Measure (SimpleGraph (Site d)))) (ae_le_average)
    (average_insertion hβ) (fun a _ h ↦ average_invariant hβ.le a h)
    (fun e he ↦ by
      obtain ⟨m', hm'⟩ := hdecay e he
      exact ⟨B[m'], box_nonempty m', average_decay hβ.le hm'⟩) η hη0
  obtain ⟨k, hkn, hkinv, hkm⟩ := (hn.and (((B[m]).eventually_all.2 fun q _ ↦
    average_invariant (d := d) hβ.le q hη0).and (eventually_ge_atTop (n + m + 1)))).exists
  refine (hμ.sq_integral_spin_le_add hβ hkm hη0.le hm hkn hkinv
    (measurableSet_outside n)).trans_eq ?_
  have h2 : √(2 * η) = ε / 2 / K := by
    rw [hη, mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq (by positivity)]
  rw [h2, ← hK, mul_div_cancel₀ _ hK0.ne']

/-- At `β_c`, in dimension at least three, the second moment of the magnetization of a large box
is a small fraction of the square of its volume. -/
private lemma free_decay_criticalBeta (hd : 3 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∀ (a : Site d) (Δ : Finset (Site d)) (h : (B[m]).map (addRightEmbedding a) ⊆ Δ),
      ∫ z, (∑ x ∈ ((B[m]).map (addRightEmbedding a)).attach,
        ((z ⟨x.val, h x.property⟩ : ℤˣ) : ℝ)) ^ 2
        ∂ν[Δ, (isingCriticalBeta d).toReal] ≤ ε * #B[m] ^ 2 := by
  set b := (isingCriticalBeta d).toReal with hb
  have hb0 : 0 < b := ENNReal.toReal_pos (isingCriticalBeta_pos d).ne'
    (isingCriticalBeta_lt_top (by omega)).ne
  set c : ℝ := d * 3 ^ (d - 1) / (2 ^ (d + 1) * b) with hc
  have hc0 : 0 ≤ c := by positivity
  set δ : ℝ := min 1 (ε / 2 / (c + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / (ε / 2 * (b * (4 * δ ^ 2))))
  refine ⟨m, fun a Δ h ↦ (integral_sq_sum_spin_criticalBeta_le hd hδ0 h).trans ?_⟩
  rw [card_map, ← hb]
  set N : ℝ := (#B[m] : ℝ) with hN
  have hmN : (m : ℝ) ≤ N := by
    rw [hN, card_box]
    exact_mod_cast (by omega : m ≤ 2 * m + 1).trans (Nat.le_self_pow (by omega) _)
  have h1 : N / (b * (4 * δ ^ 2)) ≤ ε / 2 * N ^ 2 := by
    have h := hm.trans hmN
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ (by positivity)]
    calc N = N * 1 := (mul_one N).symm
      _ ≤ N * (N * (ε / 2 * (b * (4 * δ ^ 2)))) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = ε / 2 * N ^ 2 * (b * (4 * δ ^ 2)) := by ring
  have h2 : d * 3 ^ (d - 1) * δ ^ (d - 2) * N ^ 2 / (2 ^ (d + 1) * b) ≤ ε / 2 * N ^ 2 := by
    have hpow : δ ^ (d - 2) ≤ δ := pow_le_of_le_one hδ0.le (min_le_left _ _) (by omega)
    have hcδ : c * δ ^ (d - 2) ≤ ε / 2 := by
      refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) (hpow.trans (min_le_right _ _))
        (by positivity) (by positivity)).trans_eq ?_
      exact mul_div_cancel₀ _ (by positivity)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hcδ (sq_nonneg N))
    rw [hc]
    ring
  linarith

/-- In the plane the spontaneous magnetization vanishes at `β_c`: it is at most its value above
`β_c`, which Yang's formula sends to zero. -/
private lemma integral_spin_eq_zero_two {μ : Measure (IsingConfig 2)}
    (hμ : IsPlusState 2 (log (1 + √2) / 2) 0 μ) : ∫ ω, spin ω.val 0 ∂μ = 0 := by
  set b := log (1 + √2) / 2 with hb
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hb0 : 0 ≤ b := div_nonneg (log_nonneg (by linarith)) zero_le_two
  have hsinh : sinh (2 * b) = 1 := by
    have hinv : (1 + √2)⁻¹ = √2 - 1 := inv_eq_of_mul_eq_one_right (by
      linear_combination Real.sq_sqrt (zero_le_two (α := ℝ)))
    rw [hb, mul_div_cancel₀ _ two_ne_zero, sinh_log (by linarith), hinv]
    ring
  set f : ℝ → ℝ := fun β ↦ (1 - (sinh (2 * β) ^ 4)⁻¹) ^ (1 / 4 : ℝ) with hf
  have hfb : f b = 0 := by
    simp only [hf, hsinh, one_pow, inv_one, sub_self]
    exact zero_rpow (by norm_num)
  have hcont : ContinuousAt f b := by
    refine ContinuousAt.rpow_const (continuousAt_const.sub (ContinuousAt.inv₀ (by fun_prop) ?_))
      (.inr (by norm_num))
    rw [hsinh, one_pow]
    exact one_ne_zero
  have hm0 := hμ.integral_spin_nonneg hb0 le_rfl
  have hle : (∫ ω, spin ω.val 0 ∂μ) ^ 2 ≤ f b := by
    refine ge_of_tendsto (hcont.mono_left (nhdsWithin_le_nhds (s := Set.Ioi b))) ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    have hβ0 : 0 ≤ β := hb0.trans (le_of_lt hβ)
    obtain ⟨ν, hν, -⟩ := exists_isPlusState (d := 2) hβ0 0
    rw [hf]
    dsimp only
    rw [← sq_integral_spin_isPlusState_eq hβ hν]
    exact pow_le_pow_left₀ hm0 (hμ.integral_spin_mono hb0 (le_of_lt hβ) le_rfl le_rfl hν) 2
  rw [hfb] at hle
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hle (sq_nonneg _))

/-- **Continuity of the spontaneous magnetization**: in dimension at least two the spontaneous
magnetization vanishes at `β_c` (Yang in the plane; Aizenman, Duminil-Copin and Sidoravicius in
dimension at least three). -/
theorem IsPlusState.integral_spin_criticalBeta_eq_zero (hd : 2 ≤ d)
    {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d (isingCriticalBeta d).toReal 0 μ) :
    ∫ ω, spin ω.val 0 ∂μ = 0 := by
  rcases hd.eq_or_lt with rfl | hd
  · have h : (isingCriticalBeta 2).toReal = log (1 + √2) / 2 := by
      rw [isingCriticalBeta_two_eq, ENNReal.toReal_ofReal]
      exact div_nonneg (log_nonneg (le_add_of_nonneg_right (Real.sqrt_nonneg _))) zero_le_two
    rw [h] at hμ
    exact integral_spin_eq_zero_two hμ
  · exact hμ.integral_spin_eq_zero_of_free_decay (ENNReal.toReal_pos
      (isingCriticalBeta_pos d).ne' (isingCriticalBeta_lt_top (by omega)).ne)
      (free_decay_criticalBeta hd)

/-- **The Gibbs measure of the Ising model is unique at `β_c`** in dimension at least two. -/
theorem existsUnique_isIsingGibbs_criticalBeta (hd : 2 ≤ d) :
    ∃! ν, IsIsingGibbs d (isingCriticalBeta d).toReal 0 ν := by
  have hβ : 0 ≤ (isingCriticalBeta d).toReal := ENNReal.toReal_nonneg
  obtain ⟨μ, hμ, -⟩ := exists_isPlusState (d := d) hβ 0
  exact (existsUnique_isIsingGibbs_iff_integral_spin_eq_zero hβ hμ).2
    (hμ.integral_spin_criticalBeta_eq_zero hd)

/-- The magnetization of the plus state is right-continuous in `β`: it is nondecreasing and the
infimum of the finite-volume magnetizations, which are continuous. -/
theorem continuousWithinAt_integral_spin_Ici {h β₀ : ℝ} (hh : 0 ≤ h) (hβ₀ : 0 ≤ β₀)
    {μ : ℝ → Measure (IsingConfig d)} (hμ : ∀ β, 0 ≤ β → IsPlusState d β h (μ β)) :
    ContinuousWithinAt (fun β ↦ ∫ ω, spin ω.val 0 ∂μ β) (Set.Ici β₀) β₀ := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    exact ha.trans_le ((hμ β₀ hβ₀).integral_spin_mono hβ₀ hβ hh le_rfl (hμ β (hβ₀.trans hβ)))
  · obtain ⟨Δ, hΔ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
    obtain ⟨n, hn⟩ := (((hμ β₀ hβ₀).tendsto_integral_spin hΔ 0).eventually
      (gt_mem_nhds ha)).exists
    have hc : Continuous fun β : ℝ ↦
        ∫ ω, spin ω 0 ∂(isingPotential d β h).gibbsDistribution (Δ n) ⊥ := by
      simp only [integral_gibbsDistribution_isingPotential_bot]
      exact continuous_integral_tilted_isingEnergy _ (by fun_prop) (by fun_prop) _
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hc.continuousAt.eventually (gt_mem_nhds hn))] with β hβ hlt
    exact ((hμ β (hβ₀.trans hβ)).integral_spin_le_integral_gibbsDistribution (hβ₀.trans hβ)
      (Δ n) 0).trans_lt hlt

/-- **The spontaneous magnetization is continuous at `β_c`** in dimension at least two. -/
theorem continuousAt_integral_spin_criticalBeta (hd : 2 ≤ d)
    {μ : ℝ → Measure (IsingConfig d)} (hμ : ∀ β, 0 ≤ β → IsPlusState d β 0 (μ β)) :
    ContinuousAt (fun β ↦ ∫ ω, spin ω.val 0 ∂μ β) (isingCriticalBeta d).toReal := by
  set b := (isingCriticalBeta d).toReal with hb
  have hb0 : 0 < b := ENNReal.toReal_pos (isingCriticalBeta_pos d).ne'
    (isingCriticalBeta_lt_top hd).ne
  have hzero : ∫ ω, spin ω.val 0 ∂μ b = 0 := (hμ b hb0.le).integral_spin_criticalBeta_eq_zero hd
  refine continuousAt_iff_continuous_left_right.2
    ⟨?_, continuousWithinAt_integral_spin_Ici le_rfl hb0.le hμ⟩
  refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ hzero
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hb0)] with β hβ hβ0
  have hβ' : 0 ≤ β := le_of_lt hβ0
  exact le_antisymm (((hμ β hβ').integral_spin_mono hβ' hβ le_rfl le_rfl (hμ b hb0.le)).trans_eq
    hzero) ((hμ β hβ').integral_spin_nonneg hβ' le_rfl)

/-- **Yang's formula at every temperature**: the square of the spontaneous magnetization of the
square lattice is zero up to `β_c` and `(1 - sinh⁻⁴ 2β) ^ (1 / 4)` above it. -/
theorem IsPlusState.sq_integral_spin_two {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (IsingConfig 2)}
    (hμ : IsPlusState 2 β 0 μ) :
    (∫ ω, spin ω.val 0 ∂μ) ^ 2 =
      if β ≤ log (1 + √2) / 2 then 0 else (1 - (sinh (2 * β) ^ 4)⁻¹) ^ (1 / 4 : ℝ) := by
  split_ifs with h
  · have hb : 0 ≤ log (1 + √2) / 2 := hβ.trans h
    obtain ⟨ν, hν, -⟩ := exists_isPlusState (d := 2) hb 0
    have hle := (hμ.integral_spin_mono hβ h le_rfl le_rfl hν).trans_eq
      (integral_spin_eq_zero_two hν)
    rw [le_antisymm hle (hμ.integral_spin_nonneg hβ le_rfl), zero_pow two_ne_zero]
  · exact sq_integral_spin_isPlusState_eq (not_le.1 h) hμ

/-- **Yang's formula for the spontaneous magnetization** of the square lattice at every
temperature (Yang, Phys. Rev. 85 (1952), 808), from `sq_integral_spin_two` and Griffiths'
inequality. This is the statement of `ising2D_magnetization_eq_yang_of_nonneg` in the Atlas fork
of ChironTheCentaur, with an independent proof. -/
theorem IsPlusState.integral_spin_two {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (IsingConfig 2)}
    (hμ : IsPlusState 2 β 0 μ) :
    ∫ ω, spin ω.val 0 ∂μ =
      if β ≤ log (1 + √2) / 2 then 0 else (1 - (sinh (2 * β) ^ 4)⁻¹) ^ (1 / 8 : ℝ) := by
  rw [← sqrt_sq (hμ.integral_spin_nonneg hβ le_rfl), hμ.sq_integral_spin_two hβ]
  split_ifs with h
  · exact sqrt_zero
  have h1 : 1 ≤ sinh (2 * β) := (one_lt_sinh_two_mul (not_le.1 h)).le
  have h0 : 0 ≤ 1 - (sinh (2 * β) ^ 4)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ h1))
  rw [sqrt_eq_rpow, ← rpow_mul h0]
  norm_num

end TauCeti
