/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Artanh
public import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.SelfAvoidingRecursion
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TreeCavity

/-!
# Magnetizations of a ferromagnet between two tree recursions

For the ferromagnetic Ising model with fields `h ≥ 0` and coupling `J ≥ 0`, run the cavity
recursion `u v = artanh (tanh J * tanh (h v + ∑ k, u k))` along the self-avoiding paths from the
neighbours of `v`, from the free boundary `0` or from the plus boundary `J`. If the ball around
`v` is a tree, `tanh (h v + ∑ k, u k)` computed from `0` is a lower bound for the magnetization
`⟨x v⟩`, and computed from `J` an upper bound, **whatever the rest of the graph looks like**
(Krzakala–Zdeborová, Sections 4.3.3–4.3.4). The upper bound holds conditionally on the spins
outside the ball, so it also controls correlations with far away spins.

## Main results

* `SimpleGraph.IsTree.integral_tilted_isingEnergy_mem_Icc`: on a tree the magnetization lies
  between the two recursions at every depth;
* `SimpleGraph.tanh_le_integral_tilted_isingEnergy` and
  `SimpleGraph.integral_tilted_isingEnergy_mul_le_tanh`: the two bounds on any graph whose ball
  around `v` is a tree;
* `SimpleGraph.integral_tilted_isingEnergy_mem_Icc_of_isRegular`: on a `d`-regular neighbourhood
  in a constant field the two bounds are scalar iterations.
-/

@[expose] public section

open MeasureTheory Real Function Finset
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {h : V → ℝ} {J : ℝ}

/-- **On a tree** the magnetization is between the recursions from the free and from the plus
boundary, at every depth. -/
theorem IsTree.integral_tilted_isingEnergy_mem_Icc (hG : G.IsTree) (hh : ∀ v, 0 ≤ h v)
    (hJ : 0 ≤ J) (n : ℕ) (v : V) :
    ∫ x, ((x v : ℤˣ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h fun _ => J) ∈
      Set.Icc
        (tanh (h v + ∑ k ∈ G.neighborFinset v, G.selfAvoidingRecursion
          (fun w y => artanh (tanh J * tanh (h w + y))) 0 n {v} k))
        (tanh (h v + ∑ k ∈ G.neighborFinset v, G.selfAvoidingRecursion
          (fun w y => artanh (tanh J * tanh (h w + y))) J n {v} k)) := by
  classical
  set g : V → ℝ → ℝ := fun w y => artanh (tanh J * tanh (h w + y)) with hg
  have htJ : 0 ≤ tanh J := Real.tanh_nonneg hJ
  have htJ1 : tanh J ≤ 1 := (abs_lt.1 (abs_tanh_lt_one _)).2.le
  -- the belief propagation messages
  set B := fun (m : V → V → ℤˣ → ℝ≥0∞) i j =>
    bpProduct (fun i (s : ℤˣ) => ENNReal.ofReal (exp (h i * (s : ℝ))))
      (fun _ _ (s t : ℤˣ) => ENNReal.ofReal (exp (J * (s : ℝ) * (t : ℝ))))
      (fun _ => Measure.count) m i ((G.neighborFinset i).erase j) with hB
  obtain ⟨m, hm, -⟩ := hG.isAcyclic.existsUnique_isFixedPt_messagePassing (F := B)
    fun i j m m' hmm => by
      simp only [hB]
      exact bpProduct_congr hmm
  have hm' : ∀ i j, m i j = B m i j := fun i j => (congrFun (congrFun hm i) j).symm
  have hm0 : ∀ a b t, m a b t ≠ 0 ∧ m a b t ≠ ∞ :=
    hG.isAcyclic.message_ne_zero_ne_top (fun a s => ⟨by simp [exp_pos], ENNReal.ofReal_ne_top⟩)
      (fun a b s => ⟨fun t => ENNReal.ofReal_ne_top, 1, by simp [exp_pos]⟩) hm'
  -- and the fields they carry
  set a : V → V → ℝ := fun i j => ((m i j 1).toReal - (m i j (-1)).toReal) /
    ((m i j 1).toReal + (m i j (-1)).toReal) with ha
  set u : V → V → ℝ := fun i j => artanh (a i j * tanh J) with hu
  set F : (V → V → ℝ) → V → V → ℝ := fun w i j => g i (∑ k ∈ (G.neighborFinset i).erase j, w k i)
    with hF
  have hFu : IsFixedPt F u := funext₂ fun i j => by
    have h1 : a i j = tanh (h i + ∑ k ∈ (G.neighborFinset i).erase j, u k i) :=
      cavityMagnetization_eq_tanh (h := h) (J := fun _ _ => J) (m := m) hm0 (c := 1) one_ne_zero
        ENNReal.one_ne_top fun s => by
          rw [one_mul]
          exact congrFun (hm' i j) s
    simp only [hF, hg, hu]
    rw [h1, mul_comm]
  have hFdep : ∀ i j (w w' : V → V → ℝ), (∀ k ∈ (G.neighborFinset i).erase j, w k i = w' k i) →
      F w i j = F w' i j := fun i j w w' hww => by
    simp only [hF]
    rw [sum_congr rfl hww]
  have hmono : Monotone F := fun w w' hww i j =>
    monotone_artanh_mul_tanh htJ htJ1 (add_le_add_right (sum_le_sum fun k _ => hww k i) _)
  have hbox : ∀ N, F^[N] (fun _ _ => 0) ∈ Set.Icc (fun _ _ => (0 : ℝ)) fun _ _ => J := by
    intro N
    induction N with
    | zero => exact ⟨le_rfl, fun _ _ => hJ⟩
    | succ N ih =>
      rw [iterate_succ_apply']
      have key := fun i j => artanh_tanh_mul_tanh_mem_Icc (J := J)
        (x := h i + ∑ k ∈ (G.neighborFinset i).erase j, F^[N] (fun _ _ => 0) k i) hJ
        (add_nonneg (hh i) (sum_nonneg fun k _ => ih.1 k i))
      exact ⟨fun i j => (key i j).1, fun i j => (key i j).2⟩
  have hubox : u ∈ Set.Icc (fun _ _ => (0 : ℝ)) fun _ _ => J := by
    have : F^[Fintype.card V] (fun _ _ => 0) = u := funext₂ fun i j =>
      hG.isAcyclic.iterate_messagePassing_eq_of_isFixedPt hFdep hFu (card_le_univ _) _
    exact this ▸ hbox _
  have hrec : ∀ c : ℝ, ∀ k ∈ G.neighborFinset v,
      G.selfAvoidingRecursion g c n {v} k = F^[n] (fun _ _ => c) k v := fun c k hk =>
    hG.isAcyclic.selfAvoidingRecursion_eq_iterate g c (fun _ _ _ => rfl) n
      ((mem_neighborFinset ..).1 hk).symm
  have hmag : ∫ x, ((x v : ℤˣ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h fun _ => J) =
      tanh (h v + ∑ k ∈ G.neighborFinset v, u k v) :=
    hG.integral_tilted_ising_eq_tanh (h := h) (m := m) (J := fun _ => J) hm' v
  rw [hmag, sum_congr rfl (hrec 0), sum_congr rfl (hrec J)]
  have hlo : F^[n] (fun _ _ => 0) ≤ u :=
    (hmono.iterate n hubox.1).trans_eq (hFu.iterate n)
  have hhi : u ≤ F^[n] (fun _ _ => J) :=
    (hFu.iterate n).symm.trans_le (hmono.iterate n hubox.2)
  exact ⟨Real.strictMono_tanh.monotone (add_le_add_right (sum_le_sum fun k _ => hlo k v) _),
    Real.strictMono_tanh.monotone (add_le_add_right (sum_le_sum fun k _ => hhi k v) _)⟩

omit [DecidableRel G.Adj] in
/-- Inside the ball of radius `n + 1` around `v`, the recursions from the neighbours of `v` are
those of the induced graph. -/
private theorem selfAvoidingRecursion_eq_induce {M : Type*} [AddCommMonoid M] (g : V → M → M)
    (c : M) (n : ℕ) {v : V} {S : Finset V} (hS : ∀ x, x ∈ S ↔ G.edist v x ≤ (n + 1 : ℕ))
    (hv : v ∈ (S : Set V)) {k : V} (hk : G.Adj v k) (hkS : k ∈ (S : Set V)) :
    G.selfAvoidingRecursion g c n {v} k =
      (G.induce (S : Set V)).selfAvoidingRecursion (fun w => g w) c n {⟨v, hv⟩} ⟨k, hkS⟩ := by
  classical
  have h1 : G.selfAvoidingRecursion g c n {v} k = G.selfAvoidingRecursion g c n ({v} ∪ Sᶜ) k := by
    refine G.selfAvoidingRecursion_eq_of_lt_edist g c n subset_union_left fun b hb hbv => ?_
    have hbS : b ∉ S := mem_compl.1 ((mem_union.1 hb).resolve_left hbv)
    rw [hS, not_le] at hbS
    have h2 : G.edist v b ≤ 1 + G.edist k b := by
      refine (G.edist_triangle (v := k)).trans_eq ?_
      rw [edist_eq_one_iff_adj.2 hk]
    have h3 := hbS.trans_le h2
    rw [Nat.cast_add, Nat.cast_one, add_comm (1 : ℕ∞)] at h3
    exact (ENat.add_lt_add_iff_right ENat.one_ne_top).1 h3
  rw [h1]
  refine G.selfAvoidingRecursion_eq_comap g c (Function.Embedding.subtype (· ∈ (S : Set V))) n
    (B := {⟨v, hv⟩}) (w := ⟨k, hkS⟩) (fun x => ?_) (by simpa [Subtype.ext_iff] using hk.ne')
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_compl, not_or, not_not]
  constructor
  · rintro ⟨hxv, hxS⟩
    exact ⟨⟨x, hxS⟩, fun e => hxv (congrArg Subtype.val e), rfl⟩
  · rintro ⟨⟨w, hw⟩, hne, rfl⟩
    exact ⟨fun e => hne (Subtype.ext e), hw⟩

/-- The sum over the neighbours of `v` of their recursions is the same in the graph and in the
ball. -/
private theorem sum_selfAvoidingRecursion_eq_induce {M : Type*} [AddCommMonoid M]
    (g : V → M → M) (c : M) (n : ℕ) {v : V} {S : Finset V}
    (hS : ∀ x, x ∈ S ↔ G.edist v x ≤ (n + 1 : ℕ)) (hv : v ∈ (S : Set V))
    (hN : ∀ k, G.Adj v k → k ∈ (S : Set V))
    [Fintype ((G.induce (S : Set V)).neighborSet ⟨v, hv⟩)] :
    ∑ k ∈ G.neighborFinset v, G.selfAvoidingRecursion g c n {v} k =
      ∑ k ∈ (G.induce (S : Set V)).neighborFinset ⟨v, hv⟩,
        (G.induce (S : Set V)).selfAvoidingRecursion (fun w => g w) c n {⟨v, hv⟩} k := by
  classical
  rw [← map_neighborFinset_induce_of_neighborSet_subset (G := G) (v := ⟨v, hv⟩) hN, sum_map]
  refine Finset.sum_congr (by ext; simp) fun k hk => ?_
  have hadj : G.Adj v k.1 := (mem_neighborFinset (G.induce (S : Set V)) _ _).1 hk
  exact selfAvoidingRecursion_eq_induce (G := G) (k := k.1) g c n hS hv hadj k.2

/-- **The free boundary is a lower bound.** On any graph whose ball of radius `n + 1` around `v`
is a tree. -/
theorem tanh_le_integral_tilted_isingEnergy (hh : ∀ v, 0 ≤ h v) (hJ : 0 ≤ J) (n : ℕ) (v : V)
    (hT : (G.induce {w | G.edist v w ≤ (n + 1 : ℕ)}).IsTree) :
    tanh (h v + ∑ k ∈ G.neighborFinset v, G.selfAvoidingRecursion
        (fun w y => artanh (tanh J * tanh (h w + y))) 0 n {v} k) ≤
      ∫ x, ((x v : ℤˣ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h fun _ => J) := by
  classical
  set S : Finset V := {w | G.edist v w ≤ (n + 1 : ℕ)} with hSdef
  have hS : ∀ x, x ∈ S ↔ G.edist v x ≤ (n + 1 : ℕ) := fun x => by simp [hSdef]
  have hT' : (G.induce (S : Set V)).IsTree := by
    have : (S : Set V) = {w | G.edist v w ≤ (n + 1 : ℕ)} := Set.ext hS
    rw [this]
    exact hT
  have hv : v ∈ (S : Set V) := (hS v).2 (by simp)
  have hN : ∀ k, G.Adj v k → k ∈ (S : Set V) := fun k hk => (hS k).2 <| by
    rw [edist_eq_one_iff_adj.2 hk]
    exact_mod_cast Nat.le_add_left 1 n
  -- drop the edges leaving the ball and the fields outside it
  have h1 : ∫ x, ((x v : ℤˣ) : ℝ) ∂Measure.count.tilted (G.isingEnergy
        (fun i => if i ∈ S then h i else 0) fun e => if e ∈ S.sym2 then J else 0) ≤
      ∫ x, ((x v : ℤˣ) : ℝ) ∂Measure.count.tilted (G.isingEnergy h fun _ => J) := by
    refine (le_abs_self _).trans (abs_integral_tilted_isingEnergy_le le_rfl (fun i => ?_)
      (fun _ _ => hJ) (fun _ _ => ?_) (Pi.evalMonoidHom (fun _ => ℤˣ) v))
    · split_ifs
      exacts [(abs_of_nonneg (hh i)).le, abs_zero.le.trans (hh i)]
    · split_ifs
      exacts [(abs_of_nonneg hJ).le, abs_zero.le.trans hJ]
  refine le_trans ?_ h1
  rw [G.integral_tilted_isingEnergy_induce S (fun _ => J) (fun i hi => ite_eq_right hi)
    fun y => ((y ⟨v, hv⟩ : ℤˣ) : ℝ)]
  have key := (hT'.integral_tilted_isingEnergy_mem_Icc (h := fun i : ↥(S : Set V) => h i.1)
    (fun i => hh i.1) hJ n ⟨v, hv⟩).1
  have hfield : (fun i : ↥(S : Set V) => if i.1 ∈ S then h i.1 else 0) =
      fun i : ↥(S : Set V) => h i.1 :=
    funext fun i => ite_eq_left i.2
  rw [hfield]
  refine le_of_eq_of_le (congrArg (fun z => tanh (h v + z)) ?_) key
  exact sum_selfAvoidingRecursion_eq_induce _ 0 n hS hv hN

/-- **The plus boundary is an upper bound**, conditionally on the spins outside the ball: if the
ball of radius `n + 1` around `v` is a tree and `φ ≥ 0` depends only on the spins outside it, then
`⟨x v φ⟩ ≤ tanh (h v + ∑ k, u k) ⟨φ⟩` with `u` computed from the plus boundary. -/
theorem integral_tilted_isingEnergy_mul_le_tanh (hh : ∀ v, 0 ≤ h v) (hJ : 0 ≤ J) (n : ℕ) (v : V)
    (hT : (G.induce {w | G.edist v w ≤ (n + 1 : ℕ)}).IsTree) {φ : (V → ℤˣ) → ℝ}
    (hφ : DependsOn φ {w | G.edist v w ≤ (n + 1 : ℕ)}ᶜ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ x, ((x v : ℤˣ) : ℝ) * φ x ∂Measure.count.tilted (G.isingEnergy h fun _ => J) ≤
      tanh (h v + ∑ k ∈ G.neighborFinset v, G.selfAvoidingRecursion
          (fun w y => artanh (tanh J * tanh (h w + y))) J n {v} k) *
        ∫ x, φ x ∂Measure.count.tilted (G.isingEnergy h fun _ => J) := by
  classical
  set S : Finset V := {w | G.edist v w ≤ (n + 1 : ℕ)} with hSdef
  have hS : ∀ x, x ∈ S ↔ G.edist v x ≤ (n + 1 : ℕ) := fun x => by simp [hSdef]
  have hSset : (S : Set V) = {w | G.edist v w ≤ (n + 1 : ℕ)} := Set.ext hS
  have hT' : (G.induce (S : Set V)).IsTree := by
    rw [hSset]
    exact hT
  have hv : v ∈ (S : Set V) := (hS v).2 (by simp)
  have hN : ∀ k, G.Adj v k → k ∈ (S : Set V) := fun k hk => (hS k).2 <| by
    rw [edist_eq_one_iff_adj.2 hk]
    exact_mod_cast Nat.le_add_left 1 n
  set hp : V → ℝ := fun i =>
    if i ∈ S then h i + ∑ k ∈ G.neighborFinset i with k ∉ S, J else 0 with hhp
  have h1 := G.integral_tilted_isingEnergy_mul_le S (J := fun _ => J) hh (fun _ _ => hJ)
    (ψ := Pi.evalMonoidHom (fun _ => ℤˣ) v) (fun x y hxy => hxy v hv) (hSset.symm ▸ hφ) hφ0
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg hφ0))
  rw [show (fun x : V → ℤˣ => ((Pi.evalMonoidHom (fun _ => ℤˣ) v x : ℤˣ) : ℝ)) =
      fun x => (fun y : ↥(S : Set V) → ℤˣ => ((y ⟨v, hv⟩ : ℤˣ) : ℝ)) (fun i => x i) from rfl,
    G.integral_tilted_isingEnergy_induce S (fun _ => J) (h := hp) (fun i hi => ite_eq_right hi)
      fun y => ((y ⟨v, hv⟩ : ℤˣ) : ℝ)]
  have hp0 : ∀ i : ↥(S : Set V), 0 ≤ hp i := fun i => by
    rw [hhp]
    simp only [ite_eq_left (show (i : V) ∈ S from i.2)]
    exact add_nonneg (hh _) (sum_nonneg fun _ _ => hJ)
  have key := (hT'.integral_tilted_isingEnergy_mem_Icc (h := fun i : ↥(S : Set V) => hp i)
    hp0 hJ n ⟨v, hv⟩).2
  refine key.trans_eq ?_
  -- the raised fields are those of `G` except at distance `n + 1`, which the recursion ignores
  have hfield : ∀ i : V, G.edist v i ≤ (n : ℕ) → hp i = h i := fun i hi => by
    have hiS : i ∈ S := (hS i).2 (hi.trans (by exact_mod_cast n.le_succ))
    have : {k ∈ G.neighborFinset i | k ∉ S} = ∅ := filter_eq_empty_iff.2 fun k hk hkS => by
      refine hkS ((hS k).2 ((G.edist_triangle (v := i)).trans ?_))
      rw [edist_eq_one_iff_adj.2 ((mem_neighborFinset ..).1 hk), Nat.cast_add, Nat.cast_one]
      gcongr
    simp only [hhp, ite_eq_left hiS, this, sum_empty, add_zero]
  rw [hfield v (by simp), sum_selfAvoidingRecursion_eq_induce _ J n hS hv hN]
  refine congrArg (fun z => tanh (h v + z)) (Finset.sum_congr rfl fun k hk => ?_)
  have hadj : G.Adj v k.1 := (mem_neighborFinset (G.induce (S : Set V)) _ _).1 hk
  refine (G.induce (S : Set V)).selfAvoidingRecursion_congr _ J n _ fun x hx => ?_
  funext y
  have hx' : G.edist v x ≤ (n : ℕ) := by
    have h2 : G.edist k x ≤ (G.induce (S : Set V)).edist k x :=
      (Embedding.induce (G := G) (S : Set V)).toHom.edist_le k x
    refine (G.edist_triangle (v := (k : V))).trans ?_
    rw [edist_eq_one_iff_adj.2 hadj, add_comm]
    exact Order.add_one_le_of_lt (h2.trans_lt hx)
  rw [hfield x hx']

/-- **The magnetization of a `d`-regular ferromagnet between two scalar iterations**: if the ball
of radius `n + 1` around `v` is a tree whose vertices within distance `n` of `v` have degree `d`,
and the field is constant, `⟨x v⟩` lies between `tanh (B + d u n)` for the iteration
`u ↦ artanh (tanh J tanh (B + (d - 1) u))` started at `0` and at `J`. -/
theorem integral_tilted_isingEnergy_mem_Icc_of_isRegular {B : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J) {d : ℕ}
    (n : ℕ) (v : V) (hT : (G.induce {w | G.edist v w ≤ (n + 1 : ℕ)}).IsTree)
    (hd : ∀ w, G.edist v w ≤ (n : ℕ) → G.degree w = d) :
    ∫ x, ((x v : ℤˣ) : ℝ) ∂Measure.count.tilted (G.isingEnergy (fun _ => B) fun _ => J) ∈
      Set.Icc
        (tanh (B + d * (fun u => artanh (tanh J * tanh (B + ((d - 1 : ℕ) : ℝ) * u)))^[n] 0))
        (tanh (B + d * (fun u => artanh (tanh J * tanh (B + ((d - 1 : ℕ) : ℝ) * u)))^[n] J)) := by
  classical
  set S : Finset V := {w | G.edist v w ≤ (n + 1 : ℕ)} with hSdef
  have hS : ∀ x, x ∈ S ↔ G.edist v x ≤ (n + 1 : ℕ) := fun x => by simp [hSdef]
  have hT' : (G.induce (S : Set V)).IsTree := by
    rw [show (S : Set V) = {w | G.edist v w ≤ (n + 1 : ℕ)} from Set.ext hS]
    exact hT
  have hv : v ∈ (S : Set V) := (hS v).2 (by simp)
  have hN : ∀ k, G.Adj v k → k ∈ (S : Set V) := fun k hk => (hS k).2 <| by
    rw [edist_eq_one_iff_adj.2 hk]
    exact_mod_cast Nat.le_add_left 1 n
  -- each neighbour of `v` carries the scalar iteration
  have hrec (c : ℝ) : ∑ k ∈ G.neighborFinset v, G.selfAvoidingRecursion
      (fun _ y => artanh (tanh J * tanh (B + y))) c n {v} k =
        d * (fun u => artanh (tanh J * tanh (B + ((d - 1 : ℕ) : ℝ) * u)))^[n] c := by
    have hterm (k : V) (hk : k ∈ G.neighborFinset v) : G.selfAvoidingRecursion
        (fun _ y => artanh (tanh J * tanh (B + y))) c n {v} k =
          (fun u => artanh (tanh J * tanh (B + ((d - 1 : ℕ) : ℝ) * u)))^[n] c := by
      have hadj : G.Adj v k := (mem_neighborFinset _ _ _).1 hk
      have hadj' : (G.induce (S : Set V)).Adj ⟨k, hN k hadj⟩ ⟨v, hv⟩ := hadj.symm
      rw [selfAvoidingRecursion_eq_induce (G := G) _ c n hS hv hadj (hN k hadj),
        hT'.isAcyclic.selfAvoidingRecursion_eq_iterate_of_degree c
          (fun y => artanh (tanh J * tanh (B + y))) (d := d) n hadj' fun w hw => ?_]
      · simp only [nsmul_eq_mul]
      -- a vertex close to `k` in the ball is close to `v`, so all its neighbours are in the ball
      have hw' : G.edist v w ≤ (n : ℕ) := by
        have h2 : G.edist k w ≤ (G.induce (S : Set V)).edist ⟨k, hN k hadj⟩ w :=
          (Embedding.induce (G := G) (S : Set V)).toHom.edist_le ⟨k, hN k hadj⟩ w
        refine (G.edist_triangle (v := k)).trans ?_
        rw [edist_eq_one_iff_adj.2 hadj, add_comm]
        exact Order.add_one_le_of_lt (h2.trans_lt hw)
      have hwN : G.neighborSet w ⊆ (S : Set V) := fun x hx => (hS x).2 <| by
        refine (G.edist_triangle (v := (w : V))).trans ?_
        rw [edist_eq_one_iff_adj.2 ((mem_neighborSet ..).1 hx), Nat.cast_add, Nat.cast_one]
        gcongr
      have hcard := congrArg Finset.card
        (map_neighborFinset_induce_of_neighborSet_subset (G := G) (v := w) hwN)
      rw [card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
      rw [← hd w hw']
      convert hcard
    rw [sum_congr rfl hterm, sum_const, card_neighborFinset_eq_degree, hd v (by simp),
      nsmul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [← hrec 0]
    exact tanh_le_integral_tilted_isingEnergy (h := fun _ => B) (fun _ => hB) hJ n v hT
  · rw [← hrec J]
    have := integral_tilted_isingEnergy_mul_le_tanh (G := G) (h := fun _ => B) (fun _ => hB) hJ n v
      hT (φ := fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one)
    have hprob : IsProbabilityMeasure
        (Measure.count.tilted (G.isingEnergy (fun _ => B) fun _ => J)) :=
      isProbabilityMeasure_tilted .of_finite
    simpa using this

end SimpleGraph
