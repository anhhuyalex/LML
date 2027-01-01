/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.PressureLimit
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingFreePlus
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingPressureDerivative
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivConvergence
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpDeriv
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingVolume

/-!
# Free and plus boundary conditions give the same pair correlations

Let `p β` be the limit of `log Z(Λ, β) / |Λ|` for the nearest-neighbour Ising model on `ℤ^d`
with couplings `β J`, translation invariant `J`, without field and with free boundary condition. If
`p` is differentiable at `β > 0`, then the free and the plus boundary conditions give the same pair
correlations in the limit of large volumes.

The derivative of the pressure is the average bond correlation, for both boundary conditions, so
differentiability forces the two to agree on bonds. Lebowitz's inequality along a walk then gives
agreement on all pairs of sites.

## Main results

* `TauCeti.tendsto_sub_integral_spin_mul_spin_coupling_of_differentiableAt`: for translation
  invariant ferromagnetic couplings, the difference of the plus and the free correlation of two
  sites tends to zero where the pressure is differentiable.
* `TauCeti.tendsto_sub_integral_spin_mul_spin_of_differentiableAt`: the case of one coupling.

## References

* J. L. Lebowitz, *Coexistence of phases in Ising ferromagnets*, J. Stat. Phys. 16 (1977),
  463-476.
-/

public section

open Filter Real Finset SimpleGraph MeasureTheory Function TauCeti.LatticeFieldTheory
open scoped Topology Pointwise

namespace TauCeti

variable {d : ℕ} {β : ℝ} {J : Sym2 (Site d) → ℝ}

/-- The nearest-neighbour graph induced on a finite volume. -/
local notation "𝔾[" Δ "]" =>
  (SimpleGraph.comap (Subtype.val : ↥Δ → Site d) (latticeGraph d))

/-- The number of neighbours of `v` outside `Δ`. -/
local notation "∂#[" Δ ", " v "]" =>
  (Finset.card (SimpleGraph.neighborFinset (latticeGraph d) v \ Δ))

/-- The couplings `b J` on the bonds of a finite volume. -/
local notation "𝕁[" Δ ", " J ", " b "]" =>
  (fun f : Sym2 ↥Δ ↦ b * J (Sym2.map (Subtype.val : ↥Δ → Site d) f))

/-- The total coupling of `v` to its neighbours outside `Δ`. -/
local notation "∂J[" Δ ", " J ", " v "]" =>
  (∑ w ∈ SimpleGraph.neighborFinset (latticeGraph d) v \ Δ, J s(v, w))

/-- The energy with free boundary condition. -/
local notation "H⁰[" Δ ", " J ", " b "]" =>
  (SimpleGraph.isingEnergy 𝔾[Δ] (fun _ ↦ (0 : ℝ)) 𝕁[Δ, J, b])

/-- The energy with plus boundary condition. -/
local notation "H⁺[" Δ ", " J ", " b "]" =>
  (SimpleGraph.isingEnergy 𝔾[Δ] (fun v ↦ b * ∂J[Δ, J, Subtype.val v]) 𝕁[Δ, J, b])

/-- The spin at `v`. -/
local notation "s[" x ", " v "]" => (((x v : ℤˣ) : ℤ) : ℝ)

/-- The free-boundary correlation of the two sites `a`, `b` of `Δ`. -/
local notation "F[" Δ ", " J ", " β ", " a ", " b "]" =>
  (∫ σ, s[σ, a] * s[σ, b] ∂Measure.count.tilted H⁰[Δ, J, β])

/-- The plus-boundary correlation of the two sites `a`, `b` of `Δ`. -/
local notation "P[" Δ ", " J ", " β ", " a ", " b "]" =>
  (∫ σ, s[σ, a] * s[σ, b] ∂Measure.count.tilted H⁺[Δ, J, β])

/-- **Free correlations increase with the volume.** -/
theorem integral_spin_mul_spin_free_mono (hβ : 0 ≤ β) (hJ : ∀ f, 0 ≤ J f) {S Δ : Finset (Site d)}
    (hS : S ⊆ Δ) (a b : S) :
    F[S, J, β, a, b] ≤ F[Δ, J, β, ⟨a, hS a.property⟩, ⟨b, hS b.property⟩] := by
  classical
  have := (latticeGraph d).integral_tilted_isingEnergy_induce_mono hS (h := fun _ ↦ 0)
    (J := fun f ↦ β * J f) (fun _ ↦ le_rfl) (fun _ _ ↦ mul_nonneg hβ (hJ _))
    (Pi.evalMonoidHom (fun _ ↦ ℤˣ) a * Pi.evalMonoidHom (fun _ ↦ ℤˣ) b)
  simp only [mul_apply, Pi.evalMonoidHom_apply, Units.val_mul, Int.cast_mul] at this
  exact this

private lemma sum_sdiff_subtype {S Δ : Finset (Site d)} (hS : S ⊆ Δ) (v : Δ)
    (g : Site d → ℝ) :
    ∑ w ∈ (latticeGraph d).neighborFinset v.val \ S, g w =
      ∑ w ∈ (latticeGraph d).neighborFinset v.val \ Δ, g w +
        ∑ k ∈ 𝔾[Δ].neighborFinset v with k ∉ S.subtype (· ∈ Δ), g k.val := by
  classical
  set N := (latticeGraph d).neighborFinset v.val
  have h1 : ({k ∈ 𝔾[Δ].neighborFinset v | k ∉ S.subtype (· ∈ Δ)}).map (Embedding.subtype _) =
      (N ∩ Δ) \ S := by
    ext w
    simp only [N, Finset.mem_map, Finset.mem_filter, SimpleGraph.mem_neighborFinset, comap_adj,
    Finset.mem_subtype,
      Embedding.subtype_apply, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨k, ⟨hadj, hk⟩, rfl⟩
      exact ⟨⟨hadj, k.property⟩, hk⟩
    · rintro ⟨⟨hadj, hw⟩, hwS⟩
      exact ⟨⟨w, hw⟩, ⟨hadj, hwS⟩, rfl⟩
  have h2 : N \ S = (N \ Δ) ∪ ((N ∩ Δ) \ S) := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    by_cases hw : w ∈ Δ
    · simp [hw]
    · simp [hw, mt (@hS w) hw]
  rw [h2, sum_union, ← h1, sum_map]
  · rfl
  exact disjoint_left.2 fun w hw hw' ↦ (Finset.mem_sdiff.1 hw).2 (Finset.mem_inter.1
    (Finset.mem_sdiff.1 hw').1).2

/-- **Plus correlations decrease with the volume.** -/
theorem integral_spin_mul_spin_plus_anti (hβ : 0 ≤ β) (hJ : ∀ f, 0 ≤ J f) {S Δ : Finset (Site d)}
    (hS : S ⊆ Δ) (a b : S) :
    P[Δ, J, β, ⟨a, hS a.property⟩, ⟨b, hS b.property⟩] ≤ P[S, J, β, a, b] := by
  classical
  set S' := S.subtype (· ∈ Δ) with hS'
  have hmap : S'.map (Embedding.subtype _) = S := subtype_map_of_mem fun x hx ↦ hS hx
  have hdep : DependsOn (Pi.evalMonoidHom (fun _ : Δ ↦ ℤˣ) ⟨a, hS a.property⟩ *
      Pi.evalMonoidHom (fun _ : Δ ↦ ℤˣ) ⟨b, hS b.property⟩) S' := fun σ τ h ↦ by
    simp only [mul_apply, Pi.evalMonoidHom_apply]
    rw [h _ (mem_subtype.2 a.property), h _ (mem_subtype.2 b.property)]
  have h := 𝔾[Δ].integral_tilted_isingEnergy_le_plus (h := fun v ↦ β * ∂J[Δ, J, v.val])
    (J := 𝕁[Δ, J, β]) (fun v ↦ mul_nonneg hβ (sum_nonneg fun _ _ ↦ hJ _))
    (fun _ _ ↦ mul_nonneg hβ (hJ _)) S' hdep
  simp only [mul_apply, Pi.evalMonoidHom_apply, Units.val_mul, Int.cast_mul] at h
  refine h.trans_eq (𝔾[Δ].integral_tilted_isingEnergy_indicator_eq_comap S' (latticeGraph d)
    (Embedding.subtype _) (fun _ _ _ _ ↦ Iff.rfl) hmap
    (h' := fun w ↦ β * ∂J[S, J, w]) (J' := fun f ↦ β * J f) (fun v _ ↦ ?_)
    (fun _ _ ↦ rfl) _
    (fun σ ↦ s[σ, a] * s[σ, b]) fun x y hxy ↦ ?_)
  · rw [Embedding.subtype_apply, sum_sdiff_subtype hS v fun w ↦ J s(v.val, w), mul_add]
    simp only [Finset.mul_sum]
    rfl
  · rw [← hxy ⟨a, hS a.property⟩ (mem_subtype.2 a.property) a.property, ← hxy ⟨b, hS b.property⟩
    (mem_subtype.2 b.property) b.property]
    rfl

/-- **Plus magnetizations decrease with the volume**, in a uniform field `g ≥ 0`. -/
theorem integral_spin_plus_anti (hβ : 0 ≤ β) (hJ : ∀ f, 0 ≤ J f) {g : ℝ} (hg : 0 ≤ g)
    {S Δ : Finset (Site d)} (hS : S ⊆ Δ) (a : S) :
    ∫ σ, s[σ, ⟨a, hS a.property⟩] ∂Measure.count.tilted
        (𝔾[Δ].isingEnergy (fun v ↦ β * ∂J[Δ, J, v.val] + g) 𝕁[Δ, J, β]) ≤
      ∫ σ, s[σ, a] ∂Measure.count.tilted
        (𝔾[S].isingEnergy (fun v ↦ β * ∂J[S, J, v.val] + g) 𝕁[S, J, β]) := by
  classical
  set S' := S.subtype (· ∈ Δ) with hS'
  have hmap : S'.map (Embedding.subtype _) = S := subtype_map_of_mem fun x hx ↦ hS hx
  have hdep : DependsOn (Pi.evalMonoidHom (fun _ : Δ ↦ ℤˣ) ⟨a, hS a.property⟩) S' :=
    fun σ τ h ↦ h _ (mem_subtype.2 a.property)
  have h := 𝔾[Δ].integral_tilted_isingEnergy_le_plus (h := fun v ↦ β * ∂J[Δ, J, v.val] + g)
    (J := 𝕁[Δ, J, β]) (fun v ↦ add_nonneg (mul_nonneg hβ (sum_nonneg fun _ _ ↦ hJ _)) hg)
    (fun _ _ ↦ mul_nonneg hβ (hJ _)) S' hdep
  simp only [Pi.evalMonoidHom_apply] at h
  refine h.trans_eq (𝔾[Δ].integral_tilted_isingEnergy_indicator_eq_comap S' (latticeGraph d)
    (Embedding.subtype _) (fun _ _ _ _ ↦ Iff.rfl) hmap
    (h' := fun w ↦ β * ∂J[S, J, w] + g) (J' := fun f ↦ β * J f) (fun v _ ↦ ?_)
    (fun _ _ ↦ rfl) _ (fun σ ↦ s[σ, a]) fun x y hxy ↦ ?_)
  · rw [Embedding.subtype_apply, sum_sdiff_subtype hS v fun w ↦ J s(v.val, w), mul_add]
    simp only [Finset.mul_sum]
    exact add_right_comm _ _ _
  · rw [← hxy ⟨a, hS a.property⟩ (mem_subtype.2 a.property) a.property]
    rfl

/-- The plus correlation minus the free correlation of two sites of `Δ`, and `0` for other
sites. -/
private noncomputable def gap (J : Sym2 (Site d) → ℝ) (β : ℝ) (Δ : Finset (Site d))
    (x y : Site d) : ℝ :=
  if h : x ∈ Δ ∧ y ∈ Δ then
    P[Δ, J, β, ⟨x, h.1⟩, ⟨y, h.2⟩] - F[Δ, J, β, ⟨x, h.1⟩, ⟨y, h.2⟩]
  else 0

private lemma gap_of_mem {Δ : Finset (Site d)} {x y : Site d} (hx : x ∈ Δ) (hy : y ∈ Δ) :
    gap J β Δ x y = P[Δ, J, β, ⟨x, hx⟩, ⟨y, hy⟩] - F[Δ, J, β, ⟨x, hx⟩, ⟨y, hy⟩] :=
  dite_eq_left ⟨hx, hy⟩

private lemma gap_comm (Δ : Finset (Site d)) (x y : Site d) : gap J β Δ x y = gap J β Δ y x := by
  by_cases h : x ∈ Δ ∧ y ∈ Δ
  · rw [gap_of_mem h.1 h.2, gap_of_mem h.2 h.1]
    congr 1 <;> exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  · rw [gap, gap, dite_eq_right h, dite_eq_right (mt And.symm h)]

private lemma gap_nonneg (hβ : 0 ≤ β) (hJ : ∀ f, 0 ≤ J f) (Δ : Finset (Site d)) (x y : Site d) :
    0 ≤ gap J β Δ x y := by
  classical
  by_cases h : x ∈ Δ ∧ y ∈ Δ
  · rw [gap_of_mem h.1 h.2, sub_nonneg]
    have := 𝔾[Δ].abs_integral_tilted_isingEnergy_le (G' := 𝔾[Δ])
      (h := fun v ↦ β * ∂J[Δ, J, v.val]) (h' := fun _ ↦ 0) (J := 𝕁[Δ, J, β]) (J' := 𝕁[Δ, J, β])
      le_rfl (fun v ↦ by simpa using mul_nonneg hβ (sum_nonneg fun _ _ ↦ hJ _))
      (fun _ _ ↦ mul_nonneg hβ (hJ _)) (fun _ _ ↦ (abs_of_nonneg (mul_nonneg hβ (hJ _))).le)
      (Pi.evalMonoidHom (fun _ : Δ ↦ ℤˣ) ⟨x, h.1⟩ * Pi.evalMonoidHom (fun _ : Δ ↦ ℤˣ) ⟨y, h.2⟩)
    simp only [mul_apply, Pi.evalMonoidHom_apply, Units.val_mul, Int.cast_mul] at this
    exact (le_abs_self _).trans this
  · rw [gap, dite_eq_right h]

private lemma gap_anti (hβ : 0 ≤ β) (hJ : ∀ f, 0 ≤ J f) {S Δ : Finset (Site d)} (hS : S ⊆ Δ)
    {x y : Site d} (hx : x ∈ S) (hy : y ∈ S) : gap J β Δ x y ≤ gap J β S x y := by
  rw [gap_of_mem (hS hx) (hS hy), gap_of_mem hx hy]
  exact sub_le_sub (integral_spin_mul_spin_plus_anti hβ hJ hS ⟨x, hx⟩ ⟨y, hy⟩)
    (integral_spin_mul_spin_free_mono hβ hJ hS ⟨x, hx⟩ ⟨y, hy⟩)

/-- Translating the volume and the fields translates the correlations. -/
private lemma integral_spin_mul_spin_translate (u : Site d)
    (hJu : ∀ f : Sym2 (Site d), J (f.map (· + u)) = J f) {Δ : Finset (Site d)}
    (h h' : Site d → ℝ) (hh : ∀ v ∈ Δ, h' (v + u) = h v) (x y : Δ) :
    ∫ σ, s[σ, x] * s[σ, y] ∂Measure.count.tilted (𝔾[Δ].isingEnergy (fun v ↦ h v) 𝕁[Δ, J, β]) =
      ∫ σ, s[σ, ⟨x.val + u, mem_map_of_mem (addRightEmbedding u) x.property⟩] *
          s[σ, ⟨y.val + u, mem_map_of_mem (addRightEmbedding u) y.property⟩]
        ∂Measure.count.tilted (𝔾[Δ.map (addRightEmbedding u)].isingEnergy (fun v ↦ h' v)
          𝕁[Δ.map (addRightEmbedding u), J, β]) := by
  classical
  have key := 𝔾[Δ].integral_tilted_isingEnergy_indicator_eq_comap univ (latticeGraph d)
    ((Embedding.subtype _).trans (addRightEmbedding u))
    (fun v _ w _ ↦ by simp [latticeGraph_adj])
    (T := Δ.map (addRightEmbedding u)) (by rw [← Finset.map_map, univ_eq_attach, attach_map_val])
    (h := fun v ↦ h v) (J := 𝕁[Δ, J, β]) (h' := h')
    (J' := fun f ↦ β * J f) (fun v _ ↦ hh v.val v.property)
    (fun f _ ↦ by
      refine congrArg (β * ·) (Eq.trans ?_ (hJu (f.map Subtype.val)))
      rw [Sym2.map_map]
      rfl) (fun σ ↦ s[σ, x] * s[σ, y])
    (fun σ ↦ s[σ, ⟨x.val + u, mem_map_of_mem (addRightEmbedding u) x.property⟩] *
      s[σ, ⟨y.val + u, mem_map_of_mem (addRightEmbedding u) y.property⟩])
    fun σ τ hστ ↦ by
      rw [← hστ x (mem_univ _) (mem_map_of_mem (addRightEmbedding u) x.property),
        ← hστ y (mem_univ _) (mem_map_of_mem (addRightEmbedding u) y.property)]
      rfl
  simpa only [coe_univ, Set.indicator_univ, Finset.sym2_univ] using key

/-- **Translating the volume translates the plus magnetizations**, for translation invariant
couplings. -/
theorem integral_spin_plus_translate (u : Site d)
    (hJu : ∀ f : Sym2 (Site d), J (f.map (· + u)) = J f) (g : ℝ) {Δ : Finset (Site d)} (x : Δ) :
    ∫ σ, s[σ, x] ∂Measure.count.tilted
        (𝔾[Δ].isingEnergy (fun v ↦ β * ∂J[Δ, J, v.val] + g) 𝕁[Δ, J, β]) =
      ∫ σ, s[σ, ⟨x.val + u, mem_map_of_mem (addRightEmbedding u) x.property⟩]
        ∂Measure.count.tilted (𝔾[Δ.map (addRightEmbedding u)].isingEnergy
          (fun v ↦ β * ∂J[Δ.map (addRightEmbedding u), J, v.val] + g)
          𝕁[Δ.map (addRightEmbedding u), J, β]) := by
  classical
  have key := 𝔾[Δ].integral_tilted_isingEnergy_indicator_eq_comap univ (latticeGraph d)
    ((Embedding.subtype _).trans (addRightEmbedding u))
    (fun v _ w _ ↦ by simp [latticeGraph_adj])
    (T := Δ.map (addRightEmbedding u)) (by rw [← Finset.map_map, univ_eq_attach, attach_map_val])
    (h := fun v ↦ β * ∂J[Δ, J, v.val] + g) (J := 𝕁[Δ, J, β])
    (h' := fun v ↦ β * ∂J[Δ.map (addRightEmbedding u), J, v] + g) (J' := fun f ↦ β * J f)
    (fun v _ ↦ by
      have hN : (latticeGraph d).neighborFinset (v.val + u) =
          ((latticeGraph d).neighborFinset v.val).map (addRightEmbedding u) := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, addRightEmbedding_apply]
        refine ⟨fun hw ↦ ⟨w - u, ?_, sub_add_cancel _ _⟩, fun ⟨a, ha, haw⟩ ↦ ?_⟩
        · simpa [latticeGraph_adj, sub_sub_eq_add_sub] using hw
        · simpa [← haw, latticeGraph_adj] using ha
      change β * ∂J[Δ.map (addRightEmbedding u), J, v.val + u] + g = β * ∂J[Δ, J, v.val] + g
      refine congrArg (· + g) ?_
      rw [hN, ← Finset.map_sdiff, sum_map]
      exact congrArg (β * ·) (sum_congr rfl fun w _ ↦ hJu s(v.val, w)))
    (fun f _ ↦ by
      refine congrArg (β * ·) (Eq.trans ?_ (hJu (f.map Subtype.val)))
      rw [Sym2.map_map]
      rfl)
    (fun σ ↦ s[σ, x])
    (fun σ ↦ s[σ, ⟨x.val + u, mem_map_of_mem (addRightEmbedding u) x.property⟩])
    fun σ τ hστ ↦ by
      rw [← hστ x (mem_univ _) (mem_map_of_mem (addRightEmbedding u) x.property)]
      rfl
  simpa only [coe_univ, Set.indicator_univ, Finset.sym2_univ] using key

private lemma gap_translate (u : Site d) (hJu : ∀ f : Sym2 (Site d), J (f.map (· + u)) = J f)
    {Δ : Finset (Site d)} {x y : Site d} (hx : x ∈ Δ) (hy : y ∈ Δ) :
    gap J β (Δ.map (addRightEmbedding u)) (x + u) (y + u) = gap J β Δ x y := by
  classical
  have hbd (v : Site d) :
      ∂J[Δ.map (addRightEmbedding u), J, v + u] = ∂J[Δ, J, v] := by
    have hN : (latticeGraph d).neighborFinset (v + u) =
        ((latticeGraph d).neighborFinset v).map (addRightEmbedding u) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, addRightEmbedding_apply]
      refine ⟨fun hw ↦ ⟨w - u, ?_, sub_add_cancel _ _⟩, fun ⟨a, ha, haw⟩ ↦ ?_⟩
      · simpa [latticeGraph_adj, sub_sub_eq_add_sub] using hw
      · simpa [← haw, latticeGraph_adj] using ha
    rw [hN, ← Finset.map_sdiff, sum_map]
    exact sum_congr rfl fun w _ ↦ hJu s(v, w)
  rw [gap_of_mem hx hy, gap_of_mem (x := x + u) (y := y + u)
    (mem_map_of_mem (addRightEmbedding u) hx) (mem_map_of_mem (addRightEmbedding u) hy)]
  exact (congrArg₂ (· - ·)
    (integral_spin_mul_spin_translate u hJu (fun v ↦ β * ∂J[Δ, J, v])
      (fun v ↦ β * ∂J[Δ.map (addRightEmbedding u), J, v]) (fun v _ ↦ by rw [hbd])
      ⟨x, hx⟩ ⟨y, hy⟩)
    (integral_spin_mul_spin_translate u hJu (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ rfl)
      ⟨x, hx⟩ ⟨y, hy⟩)).symm

/-- The derivative of `log ∑ exp (β a)` is the Gibbs average of `a`. -/
private lemma hasDerivAt_log_sum_exp_mul {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (a : α → ℝ) (β : ℝ) :
    HasDerivAt (fun b ↦ Real.log (∑ x, Real.exp (b * a x)))
      (∫ x, a x ∂Measure.count.tilted fun x ↦ β * a x) β := by
  have h := hasDerivAt_log_sum_exp_add_mul (fun _ ↦ 0) a β
  simp only [zero_add] at h
  refine h.congr_deriv ?_
  rw [integral_tilted, integral_count, integral_count, sum_div]
  exact sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, div_mul_eq_mul_div]

/-- The bond term of the energy. -/
local notation "A[" Δ ", " J "]" =>
  (fun σ : Δ → ℤˣ ↦ ∑ f ∈ SimpleGraph.edgeFinset 𝔾[Δ],
    J (Sym2.map Subtype.val f) * Sym2.mul (Sym2.map (fun v ↦ s[σ, v]) f))

/-- The boundary term of the plus energy. -/
local notation "B[" Δ ", " J "]" =>
  (fun σ : Δ → ℤˣ ↦ ∑ v : Δ, ∂J[Δ, J, v.val] * s[σ, v])

private lemma isingEnergy_free_eq (Δ : Finset (Site d)) (b : ℝ) :
    H⁰[Δ, J, b] = fun σ ↦ b * A[Δ, J] σ := by
  funext σ
  simp [isingEnergy_apply, mul_sum, mul_assoc]

private lemma isingEnergy_plus_eq (Δ : Finset (Site d)) (b : ℝ) :
    H⁺[Δ, J, b] = fun σ ↦ b * (A[Δ, J] σ + B[Δ, J] σ) := by
  funext σ
  simp only [isingEnergy_apply, mul_add, mul_sum]
  refine (add_comm _ _).trans (congrArg₂ (· + ·) (sum_congr rfl fun _ _ ↦ mul_assoc _ _ _)
    (sum_congr rfl fun v _ ↦ ?_))
  rw [← mul_sum, mul_assoc]

/-- The total coupling across the boundary of `Δ`, split by the direction of the bond. -/
lemma sum_sum_sdiff_eq (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f)
    (Δ : Finset (Site d)) :
    ∑ v ∈ Δ, ∂J[Δ, J, v] =
      ∑ a ∈ (latticeGraph d).neighborFinset 0, J s(0, a) * #{x ∈ Δ | x + a ∉ Δ} := by
  classical
  have h (v : Site d) : ∂J[Δ, J, v] =
      ∑ a ∈ (latticeGraph d).neighborFinset 0, if v + a ∈ Δ then 0 else J s(0, a) := by
    have hN : (latticeGraph d).neighborFinset v =
        ((latticeGraph d).neighborFinset 0).map (addLeftEmbedding v) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, addLeftEmbedding_apply]
      refine ⟨fun hw ↦ ⟨w - v, ?_, add_sub_cancel _ _⟩, fun ⟨a, ha, haw⟩ ↦ ?_⟩
      · simpa [latticeGraph_adj] using hw
      · simpa [← haw, latticeGraph_adj] using ha
    rw [sdiff_eq_filter, sum_filter, hN, sum_map]
    refine sum_congr rfl fun a _ ↦ ?_
    have ha : J s(v, v + a) = J s(0, a) := by
      simpa [add_comm] using hJu v s(0, a)
    simp only [addLeftEmbedding_apply, ha, ite_not]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_comm]

/-- The integral of the boundary term plus the bond term exceeds the free integral of the bond
term by at least the sum of the gaps of the bonds in one direction. -/
private lemma sum_gap_le (hβ : 0 ≤ β) (hJ : ∀ f, 0 ≤ J f)
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f)
    (Δ : Finset (Site d)) (i : Fin d) :
    J s(0, Pi.single i 1) *
        ∑ v ∈ Δ with v + Pi.single i 1 ∈ Δ, gap J β Δ v (v + Pi.single i 1) ≤
      (∫ σ, (A[Δ, J] σ + B[Δ, J] σ) ∂Measure.count.tilted H⁺[Δ, J, β]) -
        ∫ σ, A[Δ, J] σ ∂Measure.count.tilted H⁰[Δ, J, β] := by
  classical
  set T : Sym2 Δ → ℝ := fun f ↦ J (f.map Subtype.val) *
    ((∫ σ, (f.map fun v ↦ s[σ, v]).mul ∂Measure.count.tilted H⁺[Δ, J, β]) -
      ∫ σ, (f.map fun v ↦ s[σ, v]).mul ∂Measure.count.tilted H⁰[Δ, J, β]) with hT
  have hTgap (a b : Δ) : T s(a, b) = J s(a.val, b.val) * gap J β Δ a b := by
    rw [gap_of_mem a.property b.property]
    simp only [hT, Sym2.map_mk, Sym2.mul_mk]
  have hB : 0 ≤ ∫ σ, B[Δ, J] σ ∂Measure.count.tilted H⁺[Δ, J, β] := by
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
    refine sum_nonneg fun v _ ↦ ?_
    rw [integral_const_mul]
    exact mul_nonneg (sum_nonneg fun _ _ ↦ hJ _) (𝔾[Δ].integral_tilted_isingEnergy_nonneg
      (fun _ ↦ mul_nonneg hβ (sum_nonneg fun _ _ ↦ hJ _)) (fun _ _ ↦ mul_nonneg hβ (hJ _))
      (Pi.evalMonoidHom (fun _ : Δ ↦ ℤˣ) v))
  have hsum : ∑ f ∈ 𝔾[Δ].edgeFinset, T f =
      (∫ σ, A[Δ, J] σ ∂Measure.count.tilted H⁺[Δ, J, β]) -
        ∫ σ, A[Δ, J] σ ∂Measure.count.tilted H⁰[Δ, J, β] := by
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite, integral_finsetSum _ fun _ _ ↦ .of_finite,
      ← sum_sub_distrib]
    simp only [integral_const_mul, hT, mul_sub]
  have hT0 : ∀ f ∈ 𝔾[Δ].edgeFinset, 0 ≤ T f := fun f _ ↦ by
    induction f using Sym2.ind with
    | _ a b => exact (mul_nonneg (hJ _) (gap_nonneg hβ hJ Δ a b)).trans_eq (hTgap a b).symm
  rw [integral_add .of_finite .of_finite]
  refine le_trans ?_ (by linarith : ∑ f ∈ 𝔾[Δ].edgeFinset, T f ≤ _)
  set K := {v ∈ Δ | v + Pi.single i 1 ∈ Δ} with hK
  set φ : K → Sym2 Δ := fun v ↦
    s(⟨v.val, (mem_filter.1 v.property).1⟩, ⟨v.val + Pi.single i 1, (mem_filter.1 v.property).2⟩)
  have hφ : Set.InjOn φ K.attach := fun v _ w _ h ↦ by
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (by simpa using h1)
    · have h3 : v.val = w.val + Pi.single i 1 := by simpa using h1
      have h4 : v.val + Pi.single i 1 = w.val := by simpa using h2
      rw [h3] at h4
      have h5 := congrFun h4 i
      simp only [Pi.add_apply, Pi.single_eq_same] at h5
      omega
  have hbond (v : Site d) : J s(v, v + Pi.single i 1) = J s(0, Pi.single i 1) := by
    simpa [add_comm] using hJu v s(0, Pi.single i 1)
  rw [← sum_attach K, mul_sum]
  refine le_of_eq_of_le (sum_congr rfl (g := fun v ↦ T (φ v)) fun v _ ↦
    ((hTgap ⟨v.val, (mem_filter.1 v.property).1⟩
      ⟨v.val + Pi.single i 1, (mem_filter.1 v.property).2⟩).trans
      (congrArg (· * _) (hbond v.val))).symm) ?_
  rw [← sum_image (f := T) hφ]
  refine sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun v _ ↦ ?_) fun f hf _ ↦ hT0 f hf
  exact mem_edgeFinset.2 (latticeGraph_adj_iff_exists.2 ⟨i, .inl rfl⟩)

variable {ι : Type*} {l : Filter ι} {Λ : ι → Finset (Site d)} {p : ℝ → ℝ}

/-- The plus and the free pressure have the same derivative where the free pressure is
differentiable: the integral of the boundary and bond terms, minus that of the free bond term, is
small compared with the volume. -/
private lemma tendsto_sub_bond_integral_div (hβ : 0 < β) (hJ : ∀ f, 0 ≤ J f)
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f)
    (hF : ∀ a : Site d, Tendsto (fun n ↦ (#{x ∈ Λ n | x + a ∉ Λ n} : ℝ) / #(Λ n)) l (𝓝 0))
    (hp : ∀ b > 0, Tendsto (fun n ↦ Real.log (∫ σ, Real.exp (H⁰[Λ n, J, b] σ) ∂Measure.count) /
      #(Λ n)) l (𝓝 (p b))) (hd : DifferentiableAt ℝ p β) :
    Tendsto (fun n ↦ ((∫ σ, (A[Λ n, J] σ + B[Λ n, J] σ) ∂Measure.count.tilted H⁺[Λ n, J, β]) -
      ∫ σ, A[Λ n, J] σ ∂Measure.count.tilted H⁰[Λ n, J, β]) / #(Λ n)) l (𝓝 0) := by
  classical
  have hfree (b : ℝ) (hb : 0 < b) : Tendsto (fun n ↦ Real.log (∑ σ, Real.exp (b * A[Λ n, J] σ)) /
    #(Λ n)) l (𝓝 (p b)) := by
    refine (hp b hb).congr fun n ↦ ?_
    rw [integral_count, isingEnergy_free_eq]
  have hplus (b : ℝ) (hb : 0 < b) : Tendsto
      (fun n ↦ Real.log (∑ σ, Real.exp (b * (A[Λ n, J] σ + B[Λ n, J] σ))) / #(Λ n)) l
        (𝓝 (p b)) := by
    have hbd : Tendsto (fun n ↦ |b| * ∑ a ∈ (latticeGraph d).neighborFinset 0,
        J s(0, a) * ((#{x ∈ Λ n | x + a ∉ Λ n} : ℝ) / #(Λ n))) l (𝓝 0) := by
      simpa using (tendsto_finsetSum ((latticeGraph d).neighborFinset 0)
        fun a _ ↦ (hF a).const_mul (J s(0, a))).const_mul |b|
    have h0 : Tendsto (fun n ↦
        Real.log (∑ σ, Real.exp (b * (A[Λ n, J] σ + B[Λ n, J] σ))) / #(Λ n) -
        Real.log (∑ σ, Real.exp (b * A[Λ n, J] σ)) / #(Λ n)) l (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) hbd
      have hle (σ : Λ n → ℤˣ) : |b * B[Λ n, J] σ - 0| ≤ |b| * ∑ v ∈ Λ n, ∂J[Λ n, J, v] := by
        rw [sub_zero, abs_mul, ← sum_coe_sort (Λ n)]
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun v _ ↦ ?_)) (abs_nonneg _)
        rw [abs_mul, abs_of_nonneg (sum_nonneg fun _ _ ↦ hJ _),
          show |s[σ, v]| = 1 by rcases Int.units_eq_one_or (σ v) with h | h <;> simp [h], mul_one]
      have h1 := abs_log_sum_exp_sub_le_of_forall (fun σ ↦ b * A[Λ n, J] σ)
        (fun σ ↦ b * B[Λ n, J] σ) (fun _ ↦ 0) hle
      simp only [zero_add, ← mul_add, add_comm (B[Λ n, J] _)] at h1
      rw [sum_sum_sdiff_eq hJu] at h1
      rw [Real.norm_eq_abs, ← sub_div, abs_div, Nat.abs_cast]
      simp only [← mul_div_assoc]
      rw [← sum_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
    simpa using h0.add (hfree b hb)
  have hmem : β ∈ Set.Ioo 0 (β + 1) := ⟨hβ, by linarith⟩
  have hderiv {a : (n : ι) → (Λ n → ℤˣ) → ℝ} (ha : ∀ b > 0,
      Tendsto (fun n ↦ Real.log (∑ σ, Real.exp (b * a n σ)) / #(Λ n)) l (𝓝 (p b))) :
      Tendsto (fun n ↦ (∫ σ, a n σ ∂Measure.count.tilted fun σ ↦ β * a n σ) / #(Λ n)) l
        (𝓝 (deriv p β)) := by
    refine tendsto_deriv_of_convexOn_tendsto_of_mem_Ioo hmem
      (f := fun n b ↦ Real.log (∑ σ, Real.exp (b * a n σ)) / #(Λ n)) (.of_forall fun n ↦ ?_)
      (.of_forall fun n ↦ (hasDerivAt_log_sum_exp_mul (a n) β).div_const _) (fun b hb ↦ ha b
        hb.1) hd
    have h := (convexOn_log_sum_exp_add_mul (fun _ ↦ 0) (a n)).subset (Set.subset_univ
      (Set.Ioo 0 (β + 1))) (convex_Ioo _ _)
    simp only [zero_add] at h
    simpa only [div_eq_inv_mul, smul_eq_mul] using
      h.smul (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) #(Λ n)))
  have h := (hderiv hplus).sub (hderiv hfree)
  rw [sub_self] at h
  refine h.congr fun n ↦ ?_
  rw [isingEnergy_plus_eq, isingEnergy_free_eq, sub_div]

/-- **A bond in every direction has arbitrarily small gap** in a suitable volume. -/
private lemma exists_gap_lt [l.NeBot] (hβ : 0 < β) (hJ : ∀ f, 0 ≤ J f)
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f)
    (hΛ : ∀ᶠ n in l, (Λ n).Nonempty)
    (hF : ∀ a : Site d, Tendsto (fun n ↦ (#{x ∈ Λ n | x + a ∉ Λ n} : ℝ) / #(Λ n)) l (𝓝 0))
    (hp : ∀ b > 0, Tendsto (fun n ↦ Real.log (∫ σ, Real.exp (H⁰[Λ n, J, b] σ) ∂Measure.count) /
      #(Λ n)) l (𝓝 (p b))) (hd : DifferentiableAt ℝ p β) (i : Fin d)
    (hJi : 0 < J s(0, Pi.single i 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ : Finset (Site d), 0 ∈ Δ ∧ Pi.single i 1 ∈ Δ ∧ gap J β Δ 0 (Pi.single i 1) < ε := by
  classical
  by_contra! hcon
  set e : Site d := Pi.single i 1 with he
  have hcount : Tendsto (fun n ↦ (#{v ∈ Λ n | v + e ∈ Λ n} : ℝ) / #(Λ n)) l (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hF e)
    rw [sub_zero] at h
    refine h.congr' (hΛ.mono fun n hn ↦ ?_)
    have h0 : (#(Λ n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.card_pos.ne'
    rw [eq_comm, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h0]
    exact mod_cast card_filter_add_card_filter_not (s := Λ n) fun v ↦ v + e ∈ Λ n
  have key : J s(0, e) * ε * 1 ≤ 0 := by
    refine le_of_tendsto_of_tendsto' (hcount.const_mul (J s(0, e) * ε))
      (tendsto_sub_bond_integral_div hβ hJ hJu hF hp hd) fun n ↦ ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    refine le_trans ?_ (sum_gap_le hβ.le hJ hJu (Λ n) i)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hJ _)
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv ↦ ?_
    obtain ⟨hv1, hv2⟩ := mem_filter.1 hv
    set Δ := (Λ n).map (addRightEmbedding (-v)) with hΔ
    have h0 : (0 : Site d) ∈ Δ := Finset.mem_map.2 ⟨v, hv1, add_neg_cancel v⟩
    have h1 : e ∈ Δ := Finset.mem_map.2 ⟨v + e, hv2, add_neg_cancel_comm v e⟩
    have h := gap_translate (β := β) (-v) (hJu _) hv1 hv2
    rw [add_neg_cancel, add_neg_cancel_comm, ← hΔ] at h
    exact (hcon Δ h0 h1).trans_eq h
  linarith [mul_pos hJi hε]

private lemma tendsto_gap_bond [l.NeBot] (hβ : 0 < β) (hJ : ∀ f, 0 ≤ J f)
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f)
    (hJi : ∀ i : Fin d, 0 < J s(0, Pi.single i 1)) (hΛ : Tendsto Λ l atTop)
    (hF : ∀ a : Site d, Tendsto (fun n ↦ (#{x ∈ Λ n | x + a ∉ Λ n} : ℝ) / #(Λ n)) l (𝓝 0))
    (hp : ∀ b > 0, Tendsto (fun n ↦ Real.log (∫ σ, Real.exp (H⁰[Λ n, J, b] σ) ∂Measure.count) /
      #(Λ n)) l (𝓝 (p b))) (hd : DifferentiableAt ℝ p β) {x y : Site d}
    (hxy : (latticeGraph d).Adj x y) : Tendsto (fun n ↦ gap J β (Λ n) x y) l (𝓝 0) := by
  classical
  have hne : ∀ᶠ n in l, (Λ n).Nonempty :=
    (hΛ.eventually_ge_atTop {0}).mono fun n hn ↦ ⟨0, hn (mem_singleton_self _)⟩
  have key (x : Site d) (i : Fin d) :
      Tendsto (fun n ↦ gap J β (Λ n) x (x + Pi.single i 1)) l (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha ↦ .of_forall fun n ↦ ha.trans_le (gap_nonneg hβ.le hJ _ _ _),
      fun ε hε ↦ ?_⟩
    obtain ⟨Δ, h0, h1, hlt⟩ := exists_gap_lt hβ hJ hJu hne hF hp hd i (hJi i) hε
    have h := gap_translate (β := β) x (hJu x) h0 h1
    rw [zero_add, add_comm (Pi.single i 1) x] at h
    filter_upwards [hΛ.eventually_ge_atTop (Δ.map (addRightEmbedding x))] with n hn
    refine (gap_anti hβ.le hJ hn ?_ ?_).trans_lt (h.trans_lt hlt)
    · exact Finset.mem_map.2 ⟨0, h0, zero_add x⟩
    · exact Finset.mem_map.2 ⟨_, h1, add_comm _ _⟩
  obtain ⟨i, rfl | rfl⟩ := latticeGraph_adj_iff_exists.1 hxy
  · exact key x i
  · have h := key (x - Pi.single i 1) i
    simp only [sub_add_cancel] at h
    exact h.congr fun n ↦ gap_comm _ _ _

/-- Translation invariant couplings that are positive in the coordinate directions are positive on
every bond. -/
private lemma pos_of_adj (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f)
    (hJi : ∀ i : Fin d, 0 < J s(0, Pi.single i 1)) {a b : Site d}
    (hab : (latticeGraph d).Adj a b) : 0 < J s(a, b) := by
  have hbond (v : Site d) (i : Fin d) : 0 < J s(v, v + Pi.single i 1) := by
    have h := hJu v s(0, Pi.single i 1)
    rw [Sym2.map_mk, zero_add, add_comm (Pi.single i 1)] at h
    exact h ▸ hJi i
  obtain ⟨i, rfl | rfl⟩ := latticeGraph_adj_iff_exists.1 hab
  · exact hbond a i
  · rw [Sym2.eq_swap]
    have h := hbond (a - Pi.single i 1) i
    rwa [sub_add_cancel] at h

/-- **Free and plus correlations agree where the pressure is differentiable** (Lebowitz), for
translation invariant couplings `J ≥ 0` that are positive on the bonds of the coordinate directions.
Let `Λ` be a Følner family of volumes that exhausts `ℤ^d`, and `p b` the free pressure of the
couplings `b J` along it. If `p` is differentiable at `β > 0`, then for any two sites the plus and
the free correlation of the couplings `β J` in `Λ n` have the same limit. -/
theorem tendsto_sub_integral_spin_mul_spin_coupling_of_differentiableAt [l.NeBot] (hβ : 0 < β)
    (hJ : ∀ f, 0 ≤ J f)
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f)
    (hJi : ∀ i : Fin d, 0 < J s(0, Pi.single i 1))
    (hΛ : Tendsto Λ l atTop)
    (hF : ∀ a : Site d, Tendsto (fun n ↦ (#{x ∈ Λ n | x + a ∉ Λ n} : ℝ) / #(Λ n)) l (𝓝 0))
    (hp : ∀ b > 0, Tendsto (fun n ↦ Real.log (∫ σ, Real.exp (H⁰[Λ n, J, b] σ) ∂Measure.count) /
      #(Λ n)) l (𝓝 (p b))) (hd : DifferentiableAt ℝ p β) (x y : Site d) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ (hx : x ∈ Λ n) (hy : y ∈ Λ n),
      P[Λ n, J, β, ⟨x, hx⟩, ⟨y, hy⟩] - F[Λ n, J, β, ⟨x, hx⟩, ⟨y, hy⟩] < ε := by
  classical
  intro ε hε
  obtain ⟨w⟩ := (connected_latticeGraph (d := d)).preconnected x y
  set δ : ι → Sym2 (Site d) → ℝ := fun n f ↦ Sym2.lift ⟨gap J β (Λ n), gap_comm _⟩ f with hδ
  have hsum : Tendsto (fun n ↦ (w.edges.map (δ n)).sum) l (𝓝 0) := by
    have h := tendsto_list_sum (f := fun f n ↦ δ n f) (x := l) (a := fun _ ↦ 0) w.edges
      fun f hf ↦ by
        induction f using Sym2.ind with
        | _ a b => exact tendsto_gap_bond hβ hJ hJu hJi hΛ hF hp hd (w.adj_of_mem_edges hf)
    simpa using h
  have htanh {a b : Site d} (hab : (latticeGraph d).Adj a b) : 0 < tanh (β * J s(a, b)) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (mul_pos hβ (pos_of_adj hJu hJi hab))) (Real.cosh_pos _)
  set c : Sym2 (Site d) → ℝ := fun f ↦ tanh (β * J f) with hc
  set t := (w.edges.map c).prod with ht
  have ht0 : 0 < t := List.prod_pos fun r hr ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hr
    induction f using Sym2.ind with
    | _ a b => exact htanh (w.adj_of_mem_edges hf)
  filter_upwards [hsum.eventually_lt_const (mul_pos hε ht0),
    hΛ.eventually_ge_atTop w.support.toFinset] with n hn hsup hx hy
  have hsupp : ∀ z ∈ w.support, z ∈ (Λ n : Set (Site d)) := fun z hz ↦
    hsup (List.mem_toFinset.2 hz)
  obtain ⟨w', hedges⟩ : ∃ w' : 𝔾[Λ n].Walk ⟨x, hx⟩ ⟨y, hy⟩,
      w'.edges.map (Sym2.map Subtype.val) = w.edges := by
    refine ⟨w.induce (Λ n : Set (Site d)) hsupp, ?_⟩
    conv_rhs => rw [← w.map_induce hsupp]
    exact (Walk.edges_map (Embedding.induce (G := latticeGraph d) (Λ n : Set (Site d))).toHom
      (w.induce _ hsupp)).symm
  have h := (𝔾[Λ n].sub_integral_spin_mul_spin_mul_prod_le_sum
    (h := fun v ↦ β * ∂J[Λ n, J, v.val]) (J := 𝕁[Λ n, J, β])
    (fun v ↦ mul_nonneg hβ.le (sum_nonneg fun _ _ ↦ hJ _)) (fun _ _ ↦ mul_nonneg hβ.le (hJ _))
    (c := fun f ↦ c (f.map Subtype.val)) (δ := fun f ↦ δ n (f.map Subtype.val))
    (fun f ↦ by
      change 0 ≤ tanh (β * J (f.map Subtype.val))
      rw [tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg hβ.le (hJ _))) (Real.cosh_pos _).le)
    (fun a b hab ↦ 𝔾[Λ n].tanh_le_integral_spin_mul_spin (h := 0) (J := 𝕁[Λ n, J, β])
      (fun _ ↦ le_rfl) (fun _ _ ↦ mul_nonneg hβ.le (hJ _)) hab)
    (fun a b _ ↦ (gap_of_mem a.property b.property).ge)
    w').1
  rw [show (fun f : Sym2 (Λ n) ↦ c (f.map Subtype.val)) = c ∘ Sym2.map Subtype.val from rfl,
    show (fun f : Sym2 (Λ n) ↦ δ n (f.map Subtype.val)) = δ n ∘ Sym2.map Subtype.val from rfl,
    ← List.map_map, ← List.map_map, hedges, ← ht] at h
  exact lt_of_mul_lt_mul_right (h.trans_lt hn) ht0.le

/-- **Free and plus correlations agree where the pressure is differentiable** (Lebowitz), for the
nearest neighbour model with one coupling. -/
theorem tendsto_sub_integral_spin_mul_spin_of_differentiableAt [l.NeBot] (hβ : 0 < β)
    (hΛ : Tendsto Λ l atTop)
    (hF : ∀ a : Site d, Tendsto (fun n ↦ (#{x ∈ Λ n | x + a ∉ Λ n} : ℝ) / #(Λ n)) l (𝓝 0))
    (hp : ∀ b > 0, Tendsto (fun n ↦ Real.log (∫ σ, Real.exp (𝔾[Λ n].isingEnergy
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ b) σ) ∂Measure.count) / #(Λ n)) l (𝓝 (p b)))
    (hd : DifferentiableAt ℝ p β) (x y : Site d) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ (hx : x ∈ Λ n) (hy : y ∈ Λ n),
      (∫ σ, s[σ, ⟨x, hx⟩] * s[σ, ⟨y, hy⟩] ∂Measure.count.tilted (𝔾[Λ n].isingEnergy
          (fun v ↦ β * #((latticeGraph d).neighborFinset v.val \ Λ n)) fun _ ↦ β)) -
        ∫ σ, s[σ, ⟨x, hx⟩] * s[σ, ⟨y, hy⟩] ∂Measure.count.tilted (𝔾[Λ n].isingEnergy
          (fun _ ↦ (0 : ℝ)) fun _ ↦ β) < ε := by
  have h := tendsto_sub_integral_spin_mul_spin_coupling_of_differentiableAt (J := fun _ ↦ (1 : ℝ))
    hβ (fun _ ↦ zero_le_one) (fun _ _ ↦ rfl) (fun _ ↦ one_pos) hΛ hF
    (fun b hb ↦ by simpa only [mul_one] using hp b hb) hd x y
  simpa only [mul_one, sum_const, nsmul_eq_mul] using h

end TauCeti
