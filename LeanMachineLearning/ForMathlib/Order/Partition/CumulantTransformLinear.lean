/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Order.Partition.CumulantTransform
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The cumulant transform on small sets and its linearity

The cumulant transform of a function `f` of finite sets is the Möbius transform of `f` over the
partitions of a set. This file computes it on sets with one, two and four elements, transports it
along equivalences and subtypes, and proves that it is additive and homogeneous in one position.

## Main results

* `Finpartition.partitionTransform_cumulantTransform_univ`: Möbius inversion on the whole type.
* `Finpartition.cumulantTransform_pair_of_singleton_vanish` and
  `Finpartition.cumulantTransform_fin_four_of_singleton_vanish`: the second and fourth order.
* `Finpartition.cumulantTransform_add`, `Finpartition.cumulantTransform_smul`: linearity.
-/

@[expose] public section

namespace Finpartition

variable {ι κ : Type*}

/-- The cumulant transform on a finite set `B` is the cumulant transform on the full subtype `B`.
This is `cumulantTransform_map` for the inclusion of `B`. -/
lemma cumulantTransform_subtype [DecidableEq ι] (B : Finset ι) {R : Type*} [CommRing R]
    (f : Finset ι → R) :
    cumulantTransform f B =
      cumulantTransform
        (fun s : Finset B ↦ f (s.map (Function.Embedding.subtype _))) Finset.univ := by
  rw [← cumulantTransform_map (Function.Embedding.subtype (· ∈ B)) f Finset.univ,
    Finset.univ_eq_attach, Finset.attach_map_val]

/-- Applying the partition transform to the cumulant transform recovers the original block
function at `univ`.

Informal proof: By `partitionTransform_cumulantTransform`, Möbius inversion on the
partition lattice is an involution. -/
lemma partitionTransform_cumulantTransform_univ [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommRing R]
    (f : Finset ι → R) (h_empty : f ∅ = 1) :
    partitionTransform (cumulantTransform f) Finset.univ =
      f Finset.univ := by
  have h := partitionTransform_cumulantTransform (R := R) f h_empty
  simpa using congrFun h Finset.univ

/-- A nonempty subset of a singleton is the singleton itself. -/
private lemma singleton_part_eq {α : Type*} {x : α} {B : Finset α}
    (hB_sub : B ⊆ ({x} : Finset α)) (hB_ne : B ≠ ∅) : B = {x} := by
  apply le_antisymm hB_sub
  intro z hz
  rw [Finset.mem_singleton.mp hz]
  rcases Finset.ne_empty_iff_nonempty.mp hB_ne with ⟨x0, hx0⟩
  have hx0_x : x0 = x := Finset.mem_singleton.mp (hB_sub hx0)
  simpa [hx0_x] using hx0

/-- The parts of any partition of a singleton are exactly the singleton of that singleton. -/
private lemma singleton_parts_eq {α : Type*} [DecidableEq α] {x : α}
    (P : Finpartition ({x} : Finset α)) : P.parts = {{x}} := by
  ext B
  constructor
  · intro hB
    rw [Finset.mem_singleton]
    exact singleton_part_eq (P.le hB) (P.ne_empty hB)
  · intro hB
    rw [Finset.mem_singleton] at hB
    rw [hB]
    have hne : P.parts.Nonempty := parts_nonempty P (by simp)
    rcases hne with ⟨C, hC⟩
    have hC_eq : C = {x} := Finset.mem_singleton.mp (by
      rw [Finset.mem_singleton]
      exact singleton_part_eq (P.le hC) (P.ne_empty hC))
    rwa [hC_eq] at hC

/-- The sum over partitions of a singleton evaluates to the value at `⊤`.
Informal proof: There is only one partition of a singleton, which is `⊤`. -/
lemma sum_finpartition_singleton {α : Type*} [DecidableEq α] (x : α)
    {R : Type*} [AddCommMonoid R]
    (f : Finpartition ({x} : Finset α) → R) :
    ∑ P, f P = f ⊤ := by
  rw [Fintype.sum_eq_single ⊤]
  · intro P hP
    exfalso
    apply hP
    apply Finpartition.ext
    rw [singleton_parts_eq P, parts_top (by simp : ({x} : Finset α) ≠ ∅)]

/-- The cumulant coefficient of the top partition is 1.

Informal proof: The top partition has 1 block, so the formula `(-1)^(1-1) * (1-1)!` gives 1. -/
lemma cumulantCoefficient_top {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    {s : Finset α} (hs : s.Nonempty) :
    (cumulantCoefficient (⊤ : Finpartition s) : R) = 1 := by
  dsimp [cumulantCoefficient]
  rw [parts_top (Finset.ne_empty_iff_nonempty.mpr hs)]
  simp

/-- The sum over partitions of a two-element set evaluates to the value at `⊤` plus the value at
`⊥`.

Informal proof: There are exactly two partitions of a two-element set: the discrete partition `⊥`
and the indiscrete partition `⊤`. -/
lemma sum_finpartition_pair {α : Type*} [DecidableEq α] (x y : α) (hxy : x ≠ y)
    {R : Type*} [AddCommMonoid R]
    (f : Finpartition ({x, y} : Finset α) → R) :
    ∑ P, f P = f ⊤ + f ⊥ := by
  have huniv : (Finset.univ : Finset (Finpartition ({x, y} : Finset α))) = {⊤, ⊥} := by
    ext P
    simpa [or_comm] using P.eq_bot_or_eq_top_of_card_le_two Finset.card_le_two
  have hne : (⊤ : Finpartition ({x, y} : Finset α)) ≠ ⊥ := fun h ↦ by
    have hcard := congrArg (fun P : Finpartition ({x, y} : Finset α) ↦ P.parts.card) h
    simp [parts_top, hxy] at hcard
  rw [huniv, Finset.sum_pair hne]

/-- The cumulant coefficient of the discrete partition of a two-element set is -1.

Informal proof: The discrete partition has 2 blocks, so the formula `(-1)^(2-1) * (2-1)!` gives
`-1`. -/
lemma cumulantCoefficient_bot_pair {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (x y : α) (hxy : x ≠ y) :
    (cumulantCoefficient (⊥ : Finpartition ({x, y} : Finset α)) : R) = -1 := by
  dsimp [cumulantCoefficient]
  rw [Finset.card_map]
  simp [hxy]

/-- The block product of a function on the discrete partition of a two-element set is the product
of the function on the singletons.

Informal proof: The discrete partition has exactly two blocks, `{x}` and `{y}`. The product over
its parts is `f {x} * f {y}`. -/
lemma blockProduct_bot_pair {α : Type*} [DecidableEq α] (x y : α) (hxy : x ≠ y)
    {R : Type*} [CommMonoid R]
    (f : Finset α → R) :
    (⊥ : Finpartition ({x, y} : Finset α)).blockProduct f = f {x} * f {y} := by
  dsimp [blockProduct]
  rw [Finset.prod_map]
  exact Finset.prod_pair hxy

/-- If a block weight vanishes on singletons, its cumulant transform on a pair is its value. -/
lemma cumulantTransform_pair_of_singleton_vanish {R : Type*} [CommRing R]
    [DecidableEq ι] {f : Finset ι → R} (hsingle : ∀ i, f {i} = 0) (a b : ι) :
    cumulantTransform f {a, b} = f {a, b} := by
  rw [← cumulantTransform_add_sum_powerset f {a, b} a (by simp),
    Finset.sum_eq_zero, add_zero]
  intro B hB
  simp only [Finset.mem_filter, Finset.mem_powerset] at hB
  have hbB : b ∉ B := fun hb =>
    hB.2.2 (hB.1.antisymm (by simp [Finset.insert_subset_iff, hB.2.1, hb]))
  have hdiff : {a, b} \ B = {b} := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.1.resolve_left fun hx => h.2 (hx ▸ hB.2.1), fun h => ⟨.inr h, h ▸ hbB⟩⟩
  rw [hdiff, hsingle, mul_zero]

/-- Fourth-order cumulant expansion for any block weight whose singleton weights vanish.

This is the purely finite combinatorial core of the centered fourth-cumulant formula.  Informal
proof: apply the recursion `cumulantTransform_add_sum_powerset` with the fixed element
`0`.  The complement of a three-element block is a singleton, and the transform of `{0}` is
`f {0} = 0`, so only the blocks `{0, 1}`, `{0, 2}` and `{0, 3}` contribute; on them the transform
equals `f`, by the same recursion.

References for the coefficient and partition expansion: Rota's Möbius-function formula for the
partition lattice, <https://doi.org/10.1007/BF00531932>, and McCullagh--Kolassa, "Cumulants",
Scholarpedia 4(3):4699 (2009), <http://www.scholarpedia.org/article/Cumulants>. -/
lemma cumulantTransform_fin_four_of_singleton_vanish {R : Type*} [CommRing R]
    (f : Finset (Fin 4) → R) (hsingle : ∀ i : Fin 4, f {i} = 0) :
    cumulantTransform f Finset.univ =
      f {0, 1, 2, 3}
      - f {0, 1} * f {2, 3}
      - f {0, 2} * f {1, 3}
      - f {0, 3} * f {1, 2} := by
  have h := cumulantTransform_add_sum_powerset f Finset.univ (0 : Fin 4)
    (Finset.mem_univ 0)
  have hblocks : (Finset.univ : Finset (Fin 4)).powerset.filter
      (fun B => 0 ∈ B ∧ B ≠ Finset.univ) =
        {{0}, {0, 1}, {0, 2}, {0, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}} := by decide
  have h₀ : cumulantTransform f {(0 : Fin 4)} = 0 := by
    have hfilter : ({0} : Finset (Fin 4)).powerset.filter (fun B => 0 ∈ B ∧ B ≠ {0}) = ∅ := by
      decide
    simpa [hfilter, hsingle] using
      cumulantTransform_add_sum_powerset f {(0 : Fin 4)} 0 (by simp)
  rw [hblocks] at h
  iterate 6 rw [Finset.sum_insert (by decide)] at h
  -- the complements of the seven blocks; three of them are single points
  have hcompl : (Finset.univ \ {0, 1} = ({2, 3} : Finset (Fin 4)) ∧
      Finset.univ \ {0, 2} = ({1, 3} : Finset (Fin 4)) ∧
      Finset.univ \ {0, 3} = ({1, 2} : Finset (Fin 4))) ∧
      Finset.univ \ {0, 1, 2} = ({3} : Finset (Fin 4)) ∧
      Finset.univ \ {0, 1, 3} = ({2} : Finset (Fin 4)) ∧
      Finset.univ \ {0, 2, 3} = ({1} : Finset (Fin 4)) := by decide
  simp only [Finset.sum_singleton, h₀, cumulantTransform_pair_of_singleton_vanish hsingle, hcompl,
    hsingle] at h
  rw [show ({0, 1, 2, 3} : Finset (Fin 4)) = Finset.univ by decide]
  linear_combination h

lemma cumulantTransform_equiv [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {R : Type*} [CommRing R]
    (e : ι ≃ κ) (f : Finset ι → R) :
    cumulantTransform (fun s : Finset κ ↦ f (s.map e.symm.toEmbedding)) Finset.univ =
      cumulantTransform f Finset.univ := by
  rw [← cumulantTransform_map, Finset.map_univ_equiv]

lemma blockProduct_eq_part_mul_rest [Fintype ι] [DecidableEq ι]
    {R : Type*} [CommMonoid R]
    (P : Finpartition (Finset.univ : Finset ι)) (f : Finset ι → R) (i : ι) :
    P.blockProduct f = f (P.part i) * ∏ B ∈ P.parts.erase (P.part i), f B := by
  dsimp [blockProduct]
  have ha_mem : P.part i ∈ P.parts := P.part_mem.2 (Finset.mem_univ i)
  conv_lhs => rw [← Finset.insert_erase ha_mem]
  exact Finset.prod_insert (Finset.notMem_erase (P.part i) P.parts)

lemma blockProduct_add [Fintype ι] [DecidableEq ι] {R : Type*} [CommSemiring R]
    (P : Finpartition (Finset.univ : Finset ι)) (f g h : Finset ι → R) (i : ι)
    (h_add : ∀ s, f s = if i ∈ s then g s + h s else g s)
    (h_id : ∀ s, i ∉ s → h s = g s) :
    P.blockProduct f = P.blockProduct g + P.blockProduct h := by
  let a : Finset ι := P.part i
  have ha_mem : a ∈ P.parts := P.part_mem.2 (Finset.mem_univ i)
  have hi_mem_a : i ∈ a := P.mem_part (Finset.mem_univ i)
  let rest : R := ∏ B ∈ P.parts.erase a, g B
  have hf : P.blockProduct f = (g a + h a) * rest := by
    rw [blockProduct_eq_part_mul_rest P f i, h_add a]
    rw [ite_eq_left hi_mem_a]
    congr 1
    apply Finset.prod_congr rfl
    intro B hB
    have hiB : i ∉ B := fun hiB => (Finset.mem_erase.mp hB).1 (P.eq_of_mem_parts
      (Finset.mem_erase.mp hB).2 ha_mem hiB hi_mem_a)
    simp [h_add B, hiB]
  have hg : P.blockProduct g = g a * rest := by
    rw [blockProduct_eq_part_mul_rest P g i]
  have hh : P.blockProduct h = h a * rest := by
    rw [blockProduct_eq_part_mul_rest P h i]
    congr 1
    apply Finset.prod_congr rfl
    intro B hB
    have hiB : i ∉ B := fun hiB => (Finset.mem_erase.mp hB).1 (P.eq_of_mem_parts
      (Finset.mem_erase.mp hB).2 ha_mem hiB hi_mem_a)
    exact h_id B hiB
  calc
    P.blockProduct f = (g a + h a) * rest := hf
    _ = g a * rest + h a * rest := by ring
    _ = P.blockProduct g + P.blockProduct h := by rw [hg, hh]

lemma cumulantTransform_add [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (f g h : Finset ι → R) (i : ι)
    (h_add : ∀ s, f s = if i ∈ s then g s + h s else g s)
    (h_id : ∀ s, i ∉ s → h s = g s) :
    cumulantTransform f Finset.univ =
      cumulantTransform g Finset.univ +
        cumulantTransform h Finset.univ := by
  by_cases huniv : (Finset.univ : Finset ι) = ∅
  · simp [cumulantTransform, huniv]
  · simp only [cumulantTransform, ite_eq_right huniv]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro P hP
    rw [blockProduct_add P f g h i h_add h_id, mul_add]

lemma blockProduct_smul [Fintype ι] [DecidableEq ι] {R : Type*} [CommMonoid R]
    (P : Finpartition (Finset.univ : Finset ι)) (f : Finset ι → R) (c : R) (i : ι) :
    P.blockProduct (fun s => if i ∈ s then c * f s else f s) =
      c * P.blockProduct f := by
  let a : Finset ι := P.part i
  have ha_mem : a ∈ P.parts := P.part_mem.2 (Finset.mem_univ i)
  have hi_mem_a : i ∈ a := P.mem_part (Finset.mem_univ i)
  let rest : R := ∏ B ∈ P.parts.erase a, f B
  have hf : P.blockProduct (fun s => if i ∈ s then c * f s else f s) = (c * f a) * rest := by
    rw [blockProduct_eq_part_mul_rest P _ i]
    simp only [P.mem_part (Finset.mem_univ i), ↓reduceIte]
    congr 1
    apply Finset.prod_congr rfl
    intro B hB
    have hiB : i ∉ B := fun hiB => (Finset.mem_erase.mp hB).1 (P.eq_of_mem_parts
      (Finset.mem_erase.mp hB).2 ha_mem hiB hi_mem_a)
    simp only [hiB, ↓reduceIte]
  have hg : P.blockProduct f = f a * rest := by
    rw [blockProduct_eq_part_mul_rest P f i]
  calc
    P.blockProduct (fun s => if i ∈ s then c * f s else f s) = (c * f a) * rest := hf
    _ = c * (f a * rest) := mul_assoc _ _ _
    _ = c * P.blockProduct f := by rw [hg]

lemma cumulantTransform_smul [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (f : Finset ι → R) (c : R) (i : ι) :
    cumulantTransform (fun s => if i ∈ s then c * f s else f s) Finset.univ =
      c * cumulantTransform f Finset.univ := by
  by_cases huniv : (Finset.univ : Finset ι) = ∅
  · simp [cumulantTransform, huniv]
  · simp only [cumulantTransform, ite_eq_right huniv]
    rw [show (∑ P : Finpartition (Finset.univ : Finset ι),
          (P.cumulantCoefficient : R) * P.blockProduct (fun s => if i ∈ s then c * f s else f s)) =
        (∑ P : Finpartition (Finset.univ : Finset ι),
          c * ((P.cumulantCoefficient : R) * P.blockProduct f)) by
      apply Finset.sum_congr rfl
      intro P hP
      rw [blockProduct_smul P f c i]
      ring]
    rw [← Finset.mul_sum Finset.univ (fun P : Finpartition (Finset.univ : Finset ι) =>
      (P.cumulantCoefficient : R) * P.blockProduct f)]

end Finpartition
