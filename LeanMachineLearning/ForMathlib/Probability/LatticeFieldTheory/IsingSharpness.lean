/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingDecay
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingMagnetizationBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Probability.Moments.Variance

/-!
# The two sides of the sharpness criterion on a vertex-transitive graph

On a locally finite vertex-transitive graph, with coupling `β` on every bond, let the flux of a
finite set `S` around the site `o` be `∑_{x ∈ S} ∑_{y ∈ N x \\ S} β ⟨σ_o σ_x⟩_S`. If one set has
flux below `1`, the magnetization in every finite volume is at most a multiple of the field. If
on the other hand every set has flux at least `1` for the couplings in `[β₁, β₂]`, then in every
positive field some finite volume has a magnetization close to `√(L / (1 + L))` or larger,
`L = log (β₂ / β₁)`.

## Main results

* `SimpleGraph.sum_flux_map_iso`: the flux is invariant under automorphisms.
* `SimpleGraph.integral_spin_le_div_of_flux_lt_one`,
  `SimpleGraph.exists_integral_spin_mul_spin_le_pow_of_flux_lt_one`: small flux.
* `SimpleGraph.exists_lt_integral_spin_of_one_le_flux`: large flux.

## References

* H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli
  percolation and the Ising model*, Comm. Math. Phys. 343 (2016), 725–745.
* M. Aizenman, D. J. Barsky, R. Fernández, *The phase transition in a general class of Ising-type
  models is sharp*, J. Stat. Phys. 47 (1987), 343–374.
-/

public section

open Finset MeasureTheory Real

namespace SimpleGraph

variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- The model on the vertices of `S` with field `h` and coupling `β`. -/
local notation "μ[" S ", " β ", " h "]" =>
  Measure.count.tilted (SimpleGraph.isingEnergy (SimpleGraph.induce (SetLike.coe (S : Finset α)) G)
    (fun _ ↦ h) fun _ ↦ β)

/-- The flux of `S` around `o` at the coupling `β`. -/
local notation "φ[" β "] " S:max o:max ho:max =>
  ∑ x : (SetLike.coe (S : Finset α) : Set α), (∑ _y ∈ G.neighborFinset x \ S, (β : ℝ)) *
    ∫ z, (((z ⟨o, ho⟩ : ℤˣ) : ℤ) : ℝ) * (((z x : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
      (SimpleGraph.isingEnergy (SimpleGraph.induce (SetLike.coe (S : Finset α)) G) 0 fun _ ↦ β)

omit [DecidableEq α] [DecidableRel G.Adj] in
/-- An automorphism identifies the graph induced on `S` with the one induced on its image. -/
private lemma exists_induce_iso (ψ : G ≃g G) (S : Finset α) :
    ∃ e : G.induce (SetLike.coe S : Set α) ≃g
        G.induce (SetLike.coe (S.map ψ.toEquiv.toEmbedding) : Set α),
      ∀ x, (e x).val = ψ x.val := by
  have h : Set.BijOn ψ (S : Set α) (S.map ψ.toEquiv.toEmbedding : Set α) := by
    rw [coe_map]
    exact ψ.injective.injOn.bijOn_image
  exact ⟨ψ.induce h, fun _ ↦ rfl⟩

/-- **The flux is invariant under automorphisms** of the graph. -/
theorem sum_flux_map_iso [G.LocallyFinite] (ψ : G ≃g G) (S : Finset α) {o : α} (ho : o ∈ S)
    (β : ℝ) :
    φ[β] (S.map ψ.toEquiv.toEmbedding) (ψ o) (mem_map_of_mem ψ.toEquiv.toEmbedding ho) =
      φ[β] S o ho := by
  obtain ⟨e, he⟩ := exists_induce_iso G ψ S
  refine (Fintype.sum_equiv e.toEquiv _ _ fun x ↦ congrArg₂ (· * ·) ?_ ?_).symm
  · have hN : G.neighborFinset (ψ x.val) \ S.map ψ.toEquiv.toEmbedding =
        (G.neighborFinset x.val \ S).map ψ.toEquiv.toEmbedding := by
      ext y
      obtain ⟨z, rfl⟩ := ψ.surjective y
      rw [show ψ z = ψ.toEquiv.toEmbedding z from rfl, mem_map', mem_sdiff, mem_sdiff, mem_map',
        mem_neighborFinset, mem_neighborFinset]
      exact and_congr_left' ψ.map_adj_iff
    rw [show ((e.toEquiv x).val : α) = ψ x.val from he x, hN, sum_map]
  · rw [(G.induce (SetLike.coe (S.map ψ.toEquiv.toEmbedding) : Set α)
      ).integral_tilted_isingEnergy_iso e]
    have h1 : (⟨ψ o, mem_coe.2 (mem_map_of_mem ψ.toEquiv.toEmbedding ho)⟩ :
        Set.Elem (SetLike.coe (S.map ψ.toEquiv.toEmbedding) : Set α)) = e ⟨o, ho⟩ :=
      Subtype.ext (he ⟨o, ho⟩).symm
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [h1, RelIso.symm_apply_apply, show e.toEquiv x = e x from rfl]

omit [DecidableEq α] in
/-- **The magnetization is invariant under automorphisms** of the graph. -/
theorem integral_spin_map_iso (ψ : G ≃g G) (S : Finset α) {o : α} (ho : o ∈ S) (β h : ℝ) :
    ∫ x, (((x ⟨ψ o, mem_map_of_mem ψ.toEquiv.toEmbedding ho⟩ : ℤˣ) : ℤ) : ℝ)
        ∂μ[S.map ψ.toEquiv.toEmbedding, β, h] =
      ∫ x, (((x ⟨o, ho⟩ : ℤˣ) : ℤ) : ℝ) ∂μ[S, β, h] := by
  classical
  obtain ⟨e, he⟩ := exists_induce_iso G ψ S
  rw [(G.induce (SetLike.coe (S.map ψ.toEquiv.toEmbedding) : Set α)
    ).integral_tilted_isingEnergy_iso e]
  have h1 : (⟨ψ o, mem_coe.2 (mem_map_of_mem ψ.toEquiv.toEmbedding ho)⟩ :
      Set.Elem (SetLike.coe (S.map ψ.toEquiv.toEmbedding) : Set α)) = e ⟨o, ho⟩ :=
    Subtype.ext (he ⟨o, ho⟩).symm
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [h1, RelIso.symm_apply_apply]

/-- **Small flux.** If one finite set around `o` has flux below `1`, then in every finite volume
of a vertex-transitive graph the magnetizations are at most `|S| h / (1 - φ_β(S))`. -/
theorem integral_spin_le_div_of_flux_lt_one [G.LocallyFinite] {o : α}
    (htr : ∀ a, ∃ ψ : G ≃g G, ψ o = a) {β h : ℝ} (hβ : 0 ≤ β) (hh : 0 ≤ h) (S : Finset α)
    (ho : o ∈ S) (hflux : φ[β] S o ho < 1) (Λ : Finset α)
    (a : Set.Elem (SetLike.coe Λ : Set α)) :
    ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) ∂μ[Λ, β, h] ≤ #S * h / (1 - φ[β] S o ho) := by
  choose ψ hψ using htr
  have hmem (b : α) : b ∈ S.map (ψ b).toEquiv.toEmbedding :=
    mem_map.2 ⟨o, ho, hψ b⟩
  refine G.integral_spin_le_div_induce Λ (J := fun _ ↦ β) (fun _ _ ↦ hβ) hh hflux
    (fun b ↦ S.map (ψ b).toEquiv.toEmbedding) hmem (fun _ ↦ (card_map _).le) (fun b ↦ ?_) a
  have h1 := sum_flux_map_iso G (ψ b) S ho β
  refine le_of_eq (Eq.trans ?_ h1)
  have h2 : (⟨b, mem_coe.2 (hmem b)⟩ : Set.Elem (SetLike.coe (S.map (ψ b).toEquiv.toEmbedding) :
      Set α)) = ⟨ψ b o, mem_coe.2 (mem_map_of_mem (ψ b).toEquiv.toEmbedding ho)⟩ :=
    Subtype.ext (hψ b).symm
  rw [h2]

/-- **Finite susceptibility below the threshold.** If one finite set around `o` has flux below
`1`, then in every finite volume of a vertex-transitive graph the correlations of a site with all
sites add up to at most `|S| / (1 - φ_β(S))`. -/
theorem sum_integral_spin_mul_spin_le_div_of_flux_lt_one [G.LocallyFinite] {o : α}
    (htr : ∀ a, ∃ ψ : G ≃g G, ψ o = a) {β : ℝ} (hβ : 0 ≤ β) (S : Finset α) (ho : o ∈ S)
    (hflux : φ[β] S o ho < 1) (Λ : Finset α) (a : (SetLike.coe Λ : Set α)) :
    ∑ z, ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) * (((x z : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
        (SimpleGraph.isingEnergy (SimpleGraph.induce (SetLike.coe Λ) G) 0 fun _ ↦ β) ≤
      #S / (1 - φ[β] S o ho) := by
  choose ψ hψ using htr
  have hmem (b : α) : b ∈ S.map (ψ b).toEquiv.toEmbedding := mem_map.2 ⟨o, ho, hψ b⟩
  refine G.sum_integral_spin_mul_spin_le_div_induce Λ (J := fun _ ↦ β) (fun _ _ ↦ hβ) hflux
    (fun b ↦ S.map (ψ b).toEquiv.toEmbedding) hmem (fun _ ↦ (card_map _).le) (fun b ↦ ?_) a
  have h1 := sum_flux_map_iso G (ψ b) S ho β
  refine le_of_eq (Eq.trans ?_ h1)
  have h2 : (⟨b, mem_coe.2 (hmem b)⟩ : Set.Elem (SetLike.coe (S.map (ψ b).toEquiv.toEmbedding) :
      Set α)) = ⟨ψ b o, mem_coe.2 (mem_map_of_mem (ψ b).toEquiv.toEmbedding ho)⟩ :=
    Subtype.ext (hψ b).symm
  rw [h2]

/-- **Exponential decay below the threshold.** On a connected vertex-transitive graph, if one
finite set around `o` has flux below `1`, then the pair correlations of every finite volume decay
exponentially in the graph distance. -/
theorem exists_integral_spin_mul_spin_le_pow_of_flux_lt_one [G.LocallyFinite] {o : α}
    (hconn : G.Connected) (htr : ∀ a, ∃ ψ : G ≃g G, ψ o = a) {β : ℝ} (hβ : 0 ≤ β)
    (S : Finset α) (ho : o ∈ S) (hflux : φ[β] S o ho < 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ L : ℕ, 0 < L ∧ ∀ (Λ : Finset α) (n : ℕ)
      (a z : Set.Elem (SetLike.coe Λ : Set α)), ((n * L : ℕ) : ℕ∞) ≤ G.edist a z →
      ∫ x, (((x a : ℤˣ) : ℤ) : ℝ) * (((x z : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted
        (SimpleGraph.isingEnergy (SimpleGraph.induce (SetLike.coe Λ) G) 0 fun _ ↦ β) ≤ q ^ n := by
  choose ψ hψ using htr
  have hmem (b : α) : b ∈ S.map (ψ b).toEquiv.toEmbedding := mem_map.2 ⟨o, ho, hψ b⟩
  set L := (S.sup fun x ↦ G.dist o x) + 1 with hL
  have hrad (b : α) : ∀ x ∈ S.map (ψ b).toEquiv.toEmbedding, G.edist b x < L := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o y
    have hle : G.edist (ψ b o) (ψ b y) ≤ G.dist o y :=
      (edist_le (p.map (ψ b).toHom)).trans_eq (by rw [Walk.length_map, hp])
    rw [hψ b] at hle
    exact hle.trans_lt (ENat.natCast_lt_natCast.2
      (Nat.lt_succ_of_le (le_sup (f := fun x ↦ G.dist o x) hy)))
  have h0 : 0 ≤ φ[β] S o ho := sum_nonneg fun x _ ↦ by
    refine mul_nonneg (sum_nonneg fun _ _ ↦ hβ) ?_
    refine (abs_nonneg _).trans <|
      ((G.induce (SetLike.coe S : Set α)).abs_integral_tilted_isingEnergy_le
      le_rfl (h := 0) (h' := 0) (J := fun _ ↦ β) (J' := fun _ ↦ β) (fun _ ↦ abs_zero.le)
      (fun _ _ ↦ hβ) (fun _ _ ↦ (abs_of_nonneg hβ).le)
      (Pi.evalMonoidHom (fun _ ↦ ℤˣ) ⟨o, ho⟩ * Pi.evalMonoidHom (fun _ ↦ ℤˣ) x))
      |>.trans_eq (integral_congr_ae (.of_forall fun y ↦ by simp))
  refine ⟨_, h0, hflux, L, Nat.succ_pos _, fun Λ n a z h ↦ ?_⟩
  refine G.integral_spin_mul_spin_le_pow_induce Λ (J := fun _ ↦ β) (fun _ _ ↦ hβ)
    (fun b ↦ S.map (ψ b).toEquiv.toEmbedding) hmem hrad (fun b ↦ ?_) n a z h
  have h1 := sum_flux_map_iso G (ψ b) S ho β
  refine le_of_eq (Eq.trans ?_ h1)
  have h2 : (⟨b, mem_coe.2 (hmem b)⟩ : Set.Elem (SetLike.coe (S.map (ψ b).toEquiv.toEmbedding) :
      Set α)) = ⟨ψ b o, mem_coe.2 (mem_map_of_mem (ψ b).toEquiv.toEmbedding ho)⟩ :=
    Subtype.ext (hψ b).symm
  rw [h2]

/-- **Large flux.** If every finite set around `o` has flux at least `1` for the couplings in
`[β₁, β₂]`, then in every positive field a finite volume has magnetization larger than any `c`
with `c² < L / (1 + L)`, where `L = log (β₂ / β₁)`. -/
theorem exists_lt_integral_spin_of_one_le_flux [Countable α] [G.LocallyFinite] {o : α}
    (htr : ∀ a, ∃ ψ : G ≃g G, ψ o = a) {β₁ β₂ h c : ℝ} (hβ₁ : 0 < β₁) (hβ : β₁ ≤ β₂)
    (hh : 0 < h) (hflux : ∀ β ∈ Set.Icc β₁ β₂, ∀ (S : Finset α) (ho : o ∈ S), 1 ≤ φ[β] S o ho)
    (hc : c ^ 2 * (1 + log (β₂ / β₁)) < log (β₂ / β₁)) :
    ∃ (Λ : Finset α) (ho : o ∈ Λ),
      c < ∫ x, (((x ⟨o, ho⟩ : ℤˣ) : ℤ) : ℝ) ∂μ[Λ, β₂, h] := by
  by_contra! hcon
  choose ψ hψ using htr
  set I := {Λ : Finset α // o ∈ Λ}
  have : Nonempty I := ⟨⟨{o}, mem_singleton_self _⟩⟩
  set F : I → ℝ := fun Λ ↦ ∫ x, (((x ⟨o, Λ.property⟩ : ℤˣ) : ℤ) : ℝ) ∂μ[Λ.val, β₂, h] with hF
  have hbdd : BddAbove (Set.range F) := ⟨c, Set.forall_mem_range.2 fun Λ ↦ hcon _ _⟩
  set m := ⨆ Λ, F Λ with hm
  have hmc : m ≤ c := ciSup_le fun Λ ↦ hcon _ _
  have hL : 0 ≤ log (β₂ / β₁) := log_nonneg ((one_le_div hβ₁).2 hβ)
  have hall (Λ : Finset α) (u : Set.Elem (SetLike.coe Λ : Set α)) :
      ∫ x, (((x u : ℤˣ) : ℤ) : ℝ) ∂μ[Λ, β₂, h] ≤ m := by
    set e := (ψ u.val).symm with he
    have heu : e u.val = o := by rw [he, RelIso.symm_apply_eq, hψ]
    have hoΛ : o ∈ Λ.map e.toEquiv.toEmbedding := mem_map.2 ⟨u.val, u.property, heu⟩
    refine le_trans (le_of_eq ?_) (le_ciSup hbdd ⟨_, hoΛ⟩)
    refine (integral_spin_map_iso G e Λ (o := u.val) u.property β₂ h).symm.trans ?_
    have h2 : (⟨e u.val, mem_coe.2 (mem_map_of_mem e.toEquiv.toEmbedding u.property)⟩ :
        Set.Elem (SetLike.coe (Λ.map e.toEquiv.toEmbedding) : Set α)) = ⟨o, mem_coe.2 hoΛ⟩ :=
      Subtype.ext heu
    rw [h2]
  have key := G.one_sub_sq_mul_log_le_sq (o := o) (Δ := #(G.neighborFinset o)) (fun x ↦ ?_)
    (m := m) hβ₁ hβ hh hall (fun b hb ↦ ?_) fun β hβm S ho ↦ ?_
  · have h0 : 0 ≤ m := by
      refine le_trans ?_ (hall {o} ⟨o, by simp⟩)
      refine (abs_nonneg _).trans ((G.induce (SetLike.coe ({o} : Finset α) : Set α)
        ).abs_integral_tilted_isingEnergy_le le_rfl (h := fun _ ↦ h) (h' := fun _ ↦ h)
          (J := fun _ ↦ β₂) (J' := fun _ ↦ β₂) (fun _ ↦ (abs_of_pos hh).le)
          (fun _ _ ↦ hβ₁.le.trans hβ) (fun _ _ ↦ (abs_of_pos (hβ₁.trans_le hβ)).le)
          (Pi.evalMonoidHom (fun _ ↦ ℤˣ) ⟨o, by simp⟩))
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hmc 2) (by linarith : (0 : ℝ) ≤
      1 + log (β₂ / β₁))]
  · rw [← hψ x]
    refine le_of_eq (card_bij (fun y _ ↦ (ψ x).symm y) (fun y hy ↦ ?_)
      (fun _ _ _ _ h ↦ (ψ x).symm.injective h) fun z hz ↦ ⟨ψ x z, ?_, by simp⟩)
    · rw [mem_neighborFinset] at hy ⊢
      simpa using (ψ x).symm.map_adj_iff.2 hy
    · rw [mem_neighborFinset] at hz ⊢
      exact (ψ x).map_adj_iff.2 hz
  · obtain ⟨Λ, hΛ⟩ := exists_lt_of_lt_ciSup hb
    exact ⟨Λ.val, Λ.property, hΛ⟩
  · have h1 := hflux β hβm S ho
    simp only [sum_const, nsmul_eq_mul] at h1
    rw [inv_le_iff_one_le_mul₀ (hβ₁.trans_le hβm.1)]
    refine h1.trans_eq ?_
    rw [sum_mul]
    exact sum_congr rfl fun x _ ↦ by ring

end SimpleGraph
