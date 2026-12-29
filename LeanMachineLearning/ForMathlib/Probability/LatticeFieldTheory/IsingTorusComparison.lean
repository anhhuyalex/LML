/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LatticeGraph
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingVolume
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingSharpnessLattice
public import Mathlib.Combinatorics.SimpleGraph.Cayley
import LeanMachineLearning.ForMathlib.Combinatorics.SimpleGraph.InducedImage
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingDecay
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingSharpness

/-!
# The Ising model on a torus compared with the model on `ℤ^d`

A finite set of sites of `ℤ^d` whose coordinates differ by at most `2 n - 2` sits inside the torus
`(ℤ / 2 n ℤ)^d` with the same bonds. Hence its free correlations are at most those of the torus
(Griffiths), and a set with flux below `1` in `ℤ^d` has the same flux on the torus, so that the
susceptibility of the torus is bounded uniformly in its side below the critical temperature.

## Main results

* `TauCeti.integral_spin_mul_spin_box_le_torus`: free correlations are at most torus correlations.
* `TauCeti.integral_sq_sum_spin_torus_le_of_flux_lt_one`: a set with flux `q < 1` bounds the second
  moment of the total magnetization by `|G| |S| / (1 - q)`.

## References

* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725-745.
-/

public section

open MeasureTheory Real Finset SimpleGraph

namespace TauCeti

variable {d n : ℕ}

/-- The torus `(ℤ / 2 n ℤ)^d`. -/
local notation "𝕋" => Fin d → ZMod (2 * n)

/-- The nearest-neighbour graph of the torus. -/
local notation "T" =>
  (SimpleGraph.addCayley (Set.range fun i ↦ (Pi.single i 1 : Fin d → ZMod (2 * n))))

/-- The spin at `x`. -/
local notation "σ[" x ", " v "]" => (((x v : ℤˣ) : ℤ) : ℝ)

/-- The free model on the vertices of `S` at the coupling `β`. -/
local notation "μ[" G ", " S ", " β "]" =>
  Measure.count.tilted
    (SimpleGraph.isingEnergy (SimpleGraph.induce (SetLike.coe (S : Finset _)) G) 0 fun _ ↦ (β : ℝ))

/-- The quotient map from `ℤ^d` to the torus. -/
local notation "π[" x "]" => (fun i ↦ ((x i : ℤ) : ZMod (2 * n)))

/-- A step along a coordinate on the torus is a step in `ℤ^d`, for points with coordinates within
`2 n - 2` of each other. -/
private lemma torus_add_single_eq {x y : Fin d → ℤ} (h : ∀ i, |x i - y i| ≤ 2 * (n : ℤ) - 2)
    (i : Fin d) : (π[x] : 𝕋) + Pi.single i 1 = π[y] ↔ y = x + Pi.single i 1 := by
  have hcast : (π[x] : 𝕋) + Pi.single i 1 = π[(x + Pi.single i 1 : Fin d → ℤ)] := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  refine ⟨fun hh ↦ funext fun j ↦ ?_, fun hh ↦ by rw [hcast, hh]⟩
  rw [Pi.add_apply]
  have hj : ((y j - x j : ℤ) : ZMod (2 * n)) =
      ((Pi.single i 1 : Fin d → ℤ) j : ZMod (2 * n)) := by
    have := congrFun (hcast.symm.trans hh) j
    push_cast [Pi.add_apply] at this ⊢
    rw [← this]
    ring
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hj
  have h1 := Int.eq_zero_of_abs_lt_dvd hj (by
    have h2 : |(Pi.single i 1 : Fin d → ℤ) j| ≤ 1 := by
      rcases eq_or_ne j i with rfl | hj' <;> simp [*]
    have := abs_sub ((Pi.single i 1 : Fin d → ℤ) j) (y j - x j)
    have := h j
    rw [abs_sub_comm] at this
    push_cast
    omega)
  omega

/-- Two points with coordinates within `2 n - 2` of each other have equal images only if equal, and
adjacent images only if adjacent. -/
private lemma torus_eq_adj {x y : Fin d → ℤ}
    (h : ∀ i, |x i - y i| ≤ 2 * (n : ℤ) - 2) :
    ((π[x] : 𝕋) = π[y] ↔ x = y) ∧ ((T).Adj π[x] π[y] ↔ (latticeGraph d).Adj x y) := by
  classical
  have key (i : Fin d) (a : ℤ) (ha : |a| ≤ 1)
      (hi : ((x i - y i : ℤ) : ZMod (2 * n)) = (a : ZMod (2 * n))) : x i - y i = a := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
    have h1 := Int.eq_zero_of_abs_lt_dvd hi (by
      have := abs_sub a (x i - y i)
      have := h i
      push_cast
      omega)
    omega
  have heq : (π[x] : 𝕋) = π[y] ↔ x = y := by
    refine ⟨fun hxy ↦ funext fun i ↦ sub_eq_zero.1 (key i 0 (by simp) ?_), fun h ↦ by rw [h]⟩
    push_cast
    rw [sub_eq_zero]
    exact congrFun hxy i
  refine ⟨heq, ?_⟩
  have h1 := torus_add_single_eq (n := n) h
  have h2 := torus_add_single_eq (n := n) (x := y) (y := x) fun i ↦ by rw [abs_sub_comm]; exact h i
  have hx (i : Fin d) : y = x - Pi.single i 1 ↔ x = y + Pi.single i 1 := by
    rw [eq_sub_iff_add_eq, eq_comm]
  rw [addCayley_adj', latticeGraph_adj_iff_exists, ne_eq, heq]
  simp only [Set.exists_range_iff, eq_comm (a := (π[x] : 𝕋)), h1, h2, hx]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨(latticeGraph_adj_iff_exists.2 ?_).ne, h⟩⟩
  simpa only [hx] using h

/-- **The energy of the torus graph** of side at least `4` is the sum over the sites and the
coordinates: no bond is counted twice. -/
theorem isingEnergy_torus [NeZero n] (hn : 2 ≤ n) [Fintype (T).edgeSet] (β : ℝ) (x : 𝕋 → ℤˣ) :
    SimpleGraph.isingEnergy T 0 (fun _ ↦ β) x =
      β * ∑ k : 𝕋 × Fin d, σ[x, k.1] * σ[x, k.1 + Pi.single k.2 1] := by
  have : Fact (1 < 2 * n) := ⟨by omega⟩
  have h2 : (2 : ZMod (2 * n)) ≠ 0 := by
    intro h
    have h1 := (ZMod.natCast_eq_zero_iff 2 (2 * n)).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos h1
    omega
  have hne (i : Fin d) : (Pi.single i 1 : 𝕋) ≠ 0 := by simp
  have hopp (i j : Fin d) : (Pi.single i 1 : 𝕋) + Pi.single j 1 ≠ 0 := fun h ↦ by
    have h1 := congrFun h i
    rcases eq_or_ne i j with rfl | hij
    · exact h2 (by simpa [one_add_one_eq_two] using h1)
    · simp [hij] at h1
  rw [isingEnergy_apply, mul_sum]
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
  refine (sum_bij (fun (k : 𝕋 × Fin d) _ ↦ s(k.1, k.1 + Pi.single k.2 1)) (fun k _ ↦ ?_)
    (fun k _ l _ h ↦ ?_) (fun e he ↦ ?_) fun k _ ↦ by simp).symm
  · rw [mem_edgeFinset, mem_edgeSet, addCayley_adj']
    exact ⟨fun h ↦ hne k.2 (left_eq_add.1 h), _, ⟨k.2, rfl⟩, .inl rfl⟩
  · rcases Sym2.eq_iff.1 h with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · rw [h1, add_right_inj] at h3
      have h4 : k.2 = l.2 := by
        by_contra hkl
        simpa [hkl] using congrFun h3 k.2
      exact Prod.ext h1 h4
    · rw [h1, add_assoc, add_eq_left] at h3
      exact (hopp _ _ h3).elim
  · induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, addCayley_adj'] at he
      obtain ⟨-, g, ⟨i, rfl⟩, h | h⟩ := he
      · exact ⟨(u, i), mem_univ _, by dsimp only; rw [h]⟩
      · exact ⟨(v, i), mem_univ _, by dsimp only; rw [← h, Sym2.eq_swap]⟩

/-- Every neighbour of the image of `x` on the torus is the image of a neighbour of `x`. -/
private lemma exists_lattice_adj_torus (x : Fin d → ℤ) {v : 𝕋} (hv : (T).Adj π[x] v) :
    ∃ y, (latticeGraph d).Adj x y ∧ (π[y] : 𝕋) = v := by
  have hcast (i : Fin d) (a : ℤ) :
      (π[(x + Pi.single i a : Fin d → ℤ)] : 𝕋) = π[x] + Pi.single i (a : ZMod (2 * n)) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  obtain ⟨-, g, ⟨i, rfl⟩, h | h⟩ := (addCayley_adj' ..).1 hv
  · refine ⟨x + Pi.single i 1, latticeGraph_adj_iff_exists.2 ⟨i, .inl rfl⟩, ?_⟩
    rw [hcast, Int.cast_one, h]
  · refine ⟨x - Pi.single i 1, latticeGraph_adj_iff_exists.2 ⟨i, .inr rfl⟩, ?_⟩
    rw [sub_eq_add_neg, ← Pi.single_neg, hcast, Int.cast_neg, Int.cast_one, Pi.single_neg, h,
      add_neg_cancel_right]

/-- The model on the torus graph induced on all sites is the model on the torus graph. -/
private lemma integral_induce_univ [NeZero n] (β : ℝ) (f : (𝕋 → ℤˣ) → ℝ) :
    ∫ x, f x ∂Measure.count.tilted (SimpleGraph.isingEnergy T 0 fun _ ↦ β) =
      ∫ y, f (fun v ↦ y ⟨v, mem_univ v⟩) ∂μ[T, univ, β] := by
  classical
  let φ : (T).induce (SetLike.coe (univ : Finset 𝕋) : Set 𝕋) ≃g T :=
    ⟨Equiv.subtypeUnivEquiv fun v ↦ mem_univ v, Iff.rfl⟩
  exact (T).integral_tilted_isingEnergy_iso φ 0 (fun _ ↦ β) f

/-- **Free correlations are at most torus correlations**: for a finite set of sites of `ℤ^d` with
coordinates within `2 n - 2` of each other, by Griffiths' inequalities. -/
theorem integral_spin_mul_spin_box_le_torus [NeZero n] {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset (Fin d → ℤ)) (hΛ : ∀ x ∈ Λ, ∀ y ∈ Λ, ∀ i, |x i - y i| ≤ 2 * (n : ℤ) - 2)
    (a b : (SetLike.coe Λ : Set (Fin d → ℤ))) :
    ∫ z, σ[z, a] * σ[z, b] ∂μ[latticeGraph d, Λ, β] ≤
      ∫ z, σ[z, π[a.val]] * σ[z, π[b.val]]
        ∂Measure.count.tilted (SimpleGraph.isingEnergy T 0 fun _ ↦ β) := by
  classical
  set Λ' : Finset 𝕋 := Λ.image fun x : Fin d → ℤ ↦ (π[x] : 𝕋) with hΛ'
  obtain ⟨φ, hφ⟩ := exists_induce_image_iso (latticeGraph d) T (fun x : Fin d → ℤ ↦ (π[x] : 𝕋)) Λ
    (fun x hx y hy h ↦ (torus_eq_adj (hΛ x hx y hy)).1.1 h)
    (fun x hx y hy ↦ (torus_eq_adj (hΛ x hx y hy)).2)
  let ψ : (Set.Elem (SetLike.coe Λ' : Set 𝕋) → ℤˣ) →* ℤˣ :=
    Pi.evalMonoidHom (fun _ ↦ ℤˣ) (φ a) * Pi.evalMonoidHom (fun _ ↦ ℤˣ) (φ b)
  have hmono := (T).integral_tilted_isingEnergy_induce_mono (subset_univ Λ')
    (h := 0) (J := fun _ ↦ β) (fun _ ↦ le_rfl) (fun _ _ ↦ hβ) ψ
  rw [integral_induce_univ]
  have hH : ∫ z, σ[z, a] * σ[z, b] ∂μ[latticeGraph d, Λ, β] =
      ∫ y, ((ψ y : ℤ) : ℝ) ∂μ[T, Λ', β] := by
    have h' := ((T).induce (SetLike.coe Λ' : Set 𝕋)).integral_tilted_isingEnergy_iso φ 0
      (fun _ ↦ β) (fun y ↦ ((ψ y : ℤ) : ℝ))
    rw [h']
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [ψ]
  rw [hH]
  refine hmono.trans_eq (integral_congr_ae (.of_forall fun y ↦ ?_))
  have hval (c : (SetLike.coe Λ : Set (Fin d → ℤ))) :
      (⟨(φ c).val, mem_univ _⟩ : (SetLike.coe (univ : Finset 𝕋) : Set 𝕋)) =
        ⟨π[c.val], mem_univ _⟩ := Subtype.ext (hφ c)
  simp [ψ, hval]

/-- The flux of `S` around `o` in the graph `G` at the coupling `β`. -/
local notation "φ[" G ", " β ", " S ", " o ", " ho "]" =>
  ∑ x : (SetLike.coe (S : Finset _) : Set _), (∑ _y ∈ SimpleGraph.neighborFinset G x \ S, (β : ℝ)) *
    ∫ z, (((z ⟨o, ho⟩ : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) ∂μ[G, S, β]

/-- A set with its neighbours within `2 n - 2` of each other has the same flux on the torus. -/
private lemma flux_torus_eq [(T).LocallyFinite] (β : ℝ) (S : Finset (Fin d → ℤ))
    (h0 : 0 ∈ S) (U : Finset (Fin d → ℤ)) (hSU : S ⊆ U)
    (hNU : ∀ x ∈ S, ∀ y, (latticeGraph d).Adj x y → y ∈ U)
    (hU : ∀ x ∈ U, ∀ y ∈ U, ∀ i, |x i - y i| ≤ 2 * (n : ℤ) - 2)
    (ho : (π[(0 : Fin d → ℤ)] : 𝕋) ∈ S.image fun x : Fin d → ℤ ↦ (π[x] : 𝕋)) :
    φ[T, β, S.image fun x : Fin d → ℤ ↦ (π[x] : 𝕋), π[(0 : Fin d → ℤ)], ho] =
      φ[latticeGraph d, β, S, (0 : Fin d → ℤ), h0] := by
  classical
  have hinj : Set.InjOn (fun x : Fin d → ℤ ↦ (π[x] : 𝕋)) U := fun x hx y hy h ↦
    (torus_eq_adj (hU x hx y hy)).1.1 h
  obtain ⟨e, he⟩ := exists_induce_image_iso (latticeGraph d) T (fun x : Fin d → ℤ ↦ (π[x] : 𝕋)) S
    (hinj.mono (coe_subset.2 hSU)) fun x hx y hy ↦ (torus_eq_adj (hU x (hSU hx) y (hSU hy))).2
  refine (Fintype.sum_equiv e.toEquiv _ _ fun x ↦ congrArg₂ (· * ·) ?_ ?_).symm
  · have hxS : x.val ∈ S := x.property
    have hN : (T).neighborFinset (π[x.val] : 𝕋) =
        ((latticeGraph d).neighborFinset x.val).image fun x : Fin d → ℤ ↦ (π[x] : 𝕋) := by
      ext v
      simp only [mem_neighborFinset, mem_image]
      refine ⟨fun hv ↦ ?_, ?_⟩
      · obtain ⟨y, hy, rfl⟩ := exists_lattice_adj_torus x.val hv
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact (torus_eq_adj (hU _ (hSU hxS) _ (hNU _ hxS _ hy))).2.2 hy
    have himg : (T).neighborFinset (e.toEquiv x).val \ (S.image fun x : Fin d → ℤ ↦ (π[x] : 𝕋)) =
        ((latticeGraph d).neighborFinset x.val \ S).image fun x : Fin d → ℤ ↦ (π[x] : 𝕋) := by
      have hsub : (latticeGraph d).neighborFinset x.val ⊆ U := fun y hy ↦
        hNU _ hxS _ ((mem_neighborFinset ..).1 hy)
      rw [show (e.toEquiv x).val = π[x.val] from he x, hN]
      ext v
      simp only [mem_sdiff, mem_image]
      refine ⟨fun ⟨⟨y, hy, hv⟩, h⟩ ↦ ⟨y, ⟨hy, fun hyS ↦ h ⟨y, hyS, hv⟩⟩, hv⟩,
        fun ⟨y, ⟨hy, hyS⟩, hv⟩ ↦ ⟨⟨y, hy, hv⟩, fun ⟨w, hw, hwv⟩ ↦ hyS ?_⟩⟩
      rwa [← hinj (hSU hw) (hsub hy) (hwv.trans hv.symm)]
    rw [himg, sum_const, sum_const, card_image_of_injOn]
    exact hinj.mono (coe_subset.2 fun y hy ↦
      hNU _ hxS _ ((mem_neighborFinset ..).1 (mem_sdiff.1 hy).1))
  · have h := ((T).induce (SetLike.coe (S.image fun x : Fin d → ℤ ↦ (π[x] : 𝕋)) : Set 𝕋))
      |>.integral_tilted_isingEnergy_iso e 0 (fun _ ↦ β)
        fun z ↦ σ[z, ⟨π[(0 : Fin d → ℤ)], ho⟩] * σ[z, e.toEquiv x]
    rw [h]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have h1 : e.symm ⟨π[(0 : Fin d → ℤ)], ho⟩ = ⟨0, h0⟩ :=
      e.toEquiv.symm_apply_eq.2 (Subtype.ext (he ⟨0, h0⟩).symm)
    have h2 : e.symm (e.toEquiv x) = x := e.toEquiv.symm_apply_apply x
    simp only [h1, h2]

/-- **A set with flux below `1` bounds the susceptibility of large tori.** If `S ∋ 0` has flux
`q < 1` in `ℤ^d` and `S` with its neighbours lies within `2 n - 2`, then the second moment of the
total magnetization of the torus `(ℤ / 2 n ℤ)^d` is at most `|G| |S| / (1 - q)`. -/
theorem integral_sq_sum_spin_torus_le_of_flux_lt_one [NeZero n] {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset (Fin d → ℤ)) (h0 : 0 ∈ S) (hq : φ[latticeGraph d, β, S, (0 : Fin d → ℤ), h0] < 1)
    (U : Finset (Fin d → ℤ)) (hSU : S ⊆ U)
    (hNU : ∀ x ∈ S, ∀ y, (latticeGraph d).Adj x y → y ∈ U)
    (hU : ∀ x ∈ U, ∀ y ∈ U, ∀ i, |x i - y i| ≤ 2 * (n : ℤ) - 2) :
    ∫ z, (∑ x, σ[z, x]) ^ 2 ∂Measure.count.tilted (SimpleGraph.isingEnergy T 0 fun _ ↦ β) ≤
      Fintype.card 𝕋 * (#S / (1 - φ[latticeGraph d, β, S, (0 : Fin d → ℤ), h0])) := by
  classical
  set q := φ[latticeGraph d, β, S, (0 : Fin d → ℤ), h0] with hqdef
  set P : Finset 𝕋 := S.image fun x : Fin d → ℤ ↦ (π[x] : 𝕋) with hP
  have ho : (π[(0 : Fin d → ℤ)] : 𝕋) ∈ P := mem_image_of_mem _ h0
  have hπ0 : (π[(0 : Fin d → ℤ)] : 𝕋) = 0 := funext fun _ ↦ Int.cast_zero
  let ψ (a : 𝕋) : T ≃g T := ⟨Equiv.addLeft a, fun {u v} ↦ by
    simp [addCayley_adj', add_assoc]⟩
  have ha (a : 𝕋) : ψ a π[(0 : Fin d → ℤ)] = a := by
    rw [hπ0]
    exact add_zero a
  have hmem (a : 𝕋) : a ∈ P.map (ψ a).toEquiv.toEmbedding :=
    mem_map.2 ⟨_, ho, ha a⟩
  have hsum := (T).sum_integral_spin_mul_spin_le_div_induce univ (J := fun _ ↦ β)
    (fun _ _ ↦ hβ) hq (N := #S) (fun a ↦ P.map (ψ a).toEquiv.toEmbedding) hmem
    (fun a ↦ (card_map _).trans_le card_image_le) fun a ↦ by
      have key : ∀ c (hc : c ∈ P.map (ψ a).toEquiv.toEmbedding), c = ψ a π[(0 : Fin d → ℤ)] →
          φ[T, β, P.map (ψ a).toEquiv.toEmbedding, c, hc] ≤ q := by
        rintro c hc rfl
        refine ((T).sum_flux_map_iso (ψ a) P ho β).trans_le ?_
        exact (flux_torus_eq β S h0 U hSU hNU hU ho).le
      exact key a (hmem a) (ha a).symm
  have hint (x y : 𝕋) : ∫ z, σ[z, x] * σ[z, y]
        ∂Measure.count.tilted (SimpleGraph.isingEnergy T 0 fun _ ↦ β) =
      ∫ z, σ[z, ⟨x, mem_univ x⟩] * σ[z, ⟨y, mem_univ y⟩] ∂μ[T, univ, β] :=
    integral_induce_univ β _
  simp only [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  refine (sum_le_card_nsmul univ _ (#S / (1 - q)) fun x _ ↦ ?_).trans_eq (nsmul_eq_mul _ _)
  rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
  refine (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun v : 𝕋 ↦ mem_univ v).symm _ _
    fun y ↦ hint x y).trans_le (hsum ⟨x, mem_univ x⟩)

end TauCeti
