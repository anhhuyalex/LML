/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cylinder
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Int
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The plus state of a ferromagnet on a locally finite graph

On a countable locally finite graph with nonnegative fields and couplings, which may differ from
site to site and from bond to bond, the Ising models on finite volumes with plus boundary condition
converge weakly to a probability measure on all configurations: the plus state. Their correlation
functions decrease when the volume grows.

## Main results

* `SimpleGraph.integral_character_plus_anti`.
* `SimpleGraph.exists_tendsto_plusMeasure`.
* `SimpleGraph.integral_eq_integral_resample_of_tendsto_plusMeasure`: the DLR equations.
* `SimpleGraph.map_comp_eq_of_tendsto_plusMeasure`: invariance under automorphisms.

## References

* R. B. Griffiths, *Correlations in Ising ferromagnets*, J. Math. Phys. 8 (1967), 478–483.
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Theorem 3.17.
-/

public section

open MeasureTheory Filter Finset Function SymbolicDynamics
open scoped Topology

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
  {h : V → ℝ} {J : Sym2 V → ℝ}

/-- The total coupling of `v` to its neighbours outside `Δ`. -/
local notation "∂J[" Δ ", " v "]" => (∑ w ∈ SimpleGraph.neighborFinset G v \ Δ, J s(v, w))

/-- The energy of the finite volume `Δ` with plus boundary condition. -/
local notation "H⁺[" Δ "]" =>
  (SimpleGraph.isingEnergy (SimpleGraph.comap (Subtype.val : Δ → V) G)
    (fun v ↦ h (Subtype.val v) + ∂J[Δ, Subtype.val v]) fun f ↦ J (Sym2.map Subtype.val f))

/-- The neighbours of `v` outside `S` are those outside `Δ` and those in `Δ` but not in `S`. -/
private lemma sum_neighborFinset_sdiff_eq {S Δ : Finset V} (hS : S ⊆ Δ) (v : Δ) (g : V → ℝ)
    [Fintype ((G.comap (Subtype.val : Δ → V)).neighborSet v)] :
    ∑ w ∈ G.neighborFinset v.val \ S, g w =
      ∑ w ∈ G.neighborFinset v.val \ Δ, g w +
        ∑ k ∈ (G.comap (Subtype.val : Δ → V)).neighborFinset v with
          k ∉ S.subtype (· ∈ Δ), g k.val := by
  set N := G.neighborFinset v.val
  have hsplit : N \ S = N \ Δ ∪ (N ∩ Δ) \ S := by
    ext w
    simp only [Finset.mem_sdiff, mem_union, mem_inter]
    have := @hS w
    tauto
  have hmap : ((G.comap (Subtype.val : Δ → V)).neighborFinset v).map (Embedding.subtype _) =
      N ∩ Δ := by
    ext w
    simp [N, and_comm]
  rw [hsplit, sum_union (Finset.disjoint_left.2 fun w h1 h2 ↦
    (Finset.mem_sdiff.1 h1).2 (mem_inter.1 (Finset.mem_sdiff.1 h2).1).2), ← hmap]
  congr 1
  rw [sdiff_eq_filter, filter_map, sum_map]
  exact sum_congr (filter_congr fun k _ ↦ by simp) fun _ _ ↦ rfl

/-- **Plus correlation functions decrease with the volume.** For a ferromagnet with nonnegative
fields and a character `ψ` of the spins in `S ⊆ Δ`, the average of `ψ` with plus boundary condition
is smaller in `Δ` than in `S`. -/
theorem integral_character_plus_anti (hh : ∀ v, 0 ≤ h v) (hJ : ∀ f, 0 ≤ J f) {S Δ : Finset V}
    (hS : S ⊆ Δ) (ψ : (S → ℤˣ) →* ℤˣ) [Fintype (G.comap (Subtype.val : Δ → V)).edgeSet]
    [Fintype (G.comap (Subtype.val : S → V)).edgeSet] :
    ∫ σ, ((ψ (fun a ↦ σ ⟨a.val, hS a.property⟩) : ℤ) : ℝ) ∂Measure.count.tilted H⁺[Δ] ≤
      ∫ σ, ((ψ σ : ℤ) : ℝ) ∂Measure.count.tilted H⁺[S] := by
  classical
  set S' := S.subtype (· ∈ Δ) with hS'
  have hmap : S'.map (Embedding.subtype _) = S := subtype_map_of_mem fun x hx ↦ hS hx
  let r : (Δ → ℤˣ) →* (S → ℤˣ) :=
    { toFun := fun σ a ↦ σ ⟨a.val, hS a.property⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hdep : DependsOn (ψ.comp r) S' := fun σ τ hστ ↦
    congrArg ψ (funext fun a ↦ hστ _ (mem_subtype.2 a.property))
  have key := (G.comap (Subtype.val : Δ → V)).integral_tilted_isingEnergy_le_plus
    (h := fun v ↦ h v.val + ∂J[Δ, v.val]) (J := fun f ↦ J (f.map Subtype.val))
    (fun v ↦ add_nonneg (hh _) (sum_nonneg fun _ _ ↦ hJ _)) (fun _ _ ↦ hJ _) S' hdep
  refine key.trans_eq
    ((G.comap (Subtype.val : Δ → V)).integral_tilted_isingEnergy_indicator_eq_comap
    S' G (Embedding.subtype _) (fun _ _ _ _ ↦ Iff.rfl) hmap
    (h' := fun w ↦ h w + ∂J[S, w]) (J' := J) (fun v _ ↦ ?_) (fun _ _ ↦ rfl) _
    (fun σ ↦ ((ψ σ : ℤ) : ℝ)) fun x y hxy ↦ ?_)
  · rw [Embedding.subtype_apply, sum_neighborFinset_sdiff_eq G hS v fun w ↦ J s(v.val, w),
      ← add_assoc]
    rfl
  · refine congrArg (fun z : ℤˣ ↦ ((z : ℤ) : ℝ)) (congrArg ψ (funext fun a ↦ ?_))
    exact (hxy ⟨a.val, hS a.property⟩ (mem_subtype.2 a.property) a.property).symm

set_option quotPrecheck false in
/-- The configuration on all sites that is `σ` in `Δ` and plus outside. -/
local notation "ext[" Δ ", " σ "]" =>
  (fun v ↦ if hv : v ∈ (Δ : Finset V) then (σ : Δ → ℤˣ) ⟨v, hv⟩ else 1)

variable [∀ Δ : Finset V, Fintype (G.comap (Subtype.val : Δ → V)).edgeSet]

set_option quotPrecheck false in
/-- The measure of the finite volume `Δ` with plus boundary condition, on all configurations. -/
local notation "ρ[" Δ "]" =>
  (ProbabilityMeasure.map ⟨Measure.count.tilted H⁺[Δ], isProbabilityMeasure_tilted .of_finite⟩
    fun σ ↦ ext[Δ, σ])

set_option quotPrecheck false in
/-- The configuration that is `τ` in `S` and `σ` outside. -/
local notation "glue[" S ", " τ ", " σ "]" =>
  (fun v ↦ if hv : v ∈ (S : Finset V) then (τ : S → ℤˣ) ⟨v, hv⟩ else (σ : V → ℤˣ) v)

set_option quotPrecheck false in
/-- The energy of the spins in `S` in the fields created by the configuration `σ` outside `S`. -/
local notation "Hᵇ[" S ", " σ "]" =>
  (SimpleGraph.isingEnergy (SimpleGraph.comap (Subtype.val : S → V) G)
    (fun v ↦ h (Subtype.val v) + ∑ w ∈ SimpleGraph.neighborFinset G (Subtype.val v) \ S,
      J s(Subtype.val v, w) * ((((σ : V → ℤˣ) w : ℤˣ) : ℤ) : ℝ))
    fun f ↦ J (Sym2.map Subtype.val f))

/-- The correlation functions of the finite volumes with plus boundary condition converge. -/
private lemma exists_tendsto_integral_prod_ext (hh : ∀ v, 0 ≤ h v) (hJ : ∀ f, 0 ≤ J f)
    (t : Finset V) :
    ∃ c, Tendsto (fun Δ : Finset V ↦
      ∫ σ, ∏ v ∈ t, (((ext[Δ, σ] v : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted H⁺[Δ]) atTop (𝓝 c) := by
  set f : Finset V → ℝ := fun Δ ↦
    ∫ σ, ∏ v ∈ t, (((ext[Δ, σ] v : ℤˣ) : ℤ) : ℝ) ∂Measure.count.tilted H⁺[Δ]
  have hanti : ∀ S Δ : Finset V, t ⊆ S → S ⊆ Δ → f Δ ≤ f S := fun S Δ ht hS ↦ by
    let ψ : (S → ℤˣ) →* ℤˣ := ∏ v ∈ t.attach, Pi.evalMonoidHom (fun _ : S ↦ ℤˣ) ⟨v, ht v.property⟩
    have hψ (Δ' : Finset V) (hΔ : t ⊆ Δ') (σ : Δ' → ℤˣ) :
        ∏ v ∈ t, (((ext[Δ', σ] v : ℤˣ) : ℤ) : ℝ) =
          ∏ v ∈ t.attach, (((σ ⟨v, hΔ v.property⟩ : ℤˣ) : ℤ) : ℝ) := by
      rw [← prod_attach]
      exact prod_congr rfl fun v _ ↦ by simp only [dite_eq_left (hΔ v.property)]
    have hval (σ : S → ℤˣ) : ψ σ = ∏ v ∈ t.attach, σ ⟨v, ht v.property⟩ := by
      simp [ψ]
    have key := G.integral_character_plus_anti hh hJ hS ψ
    simp only [hval, Units.coe_prod, Int.cast_prod] at key
    refine (integral_congr_ae (.of_forall fun σ ↦ ?_)).trans_le
      (key.trans_eq (integral_congr_ae (.of_forall fun σ ↦ (hψ S ht σ).symm)))
    exact hψ Δ (ht.trans hS) σ
  have hbdd (Δ : Finset V) : -1 ≤ f Δ := by
    have hprob : IsProbabilityMeasure (Measure.count.tilted H⁺[Δ]) :=
      isProbabilityMeasure_tilted .of_finite
    have h1 := norm_integral_le_of_norm_le_const (μ := Measure.count.tilted H⁺[Δ]) (C := 1)
      (f := fun σ ↦ ∏ v ∈ t, (((ext[Δ, σ] v : ℤˣ) : ℤ) : ℝ)) (.of_forall fun σ ↦ by
        rw [norm_prod]
        refine (prod_eq_one fun v _ ↦ ?_).le
        rcases Int.units_eq_one_or (ext[Δ, σ] v) with h | h <;> simp [h])
    rw [probReal_univ, mul_one] at h1
    exact (abs_le.1 h1).1
  have hmono : Antitone fun Δ ↦ f (Δ ∪ t) := fun S Δ hS ↦
    hanti _ _ subset_union_right (union_subset_union_left hS)
  refine ⟨_, (tendsto_atTop_ciInf hmono ⟨-1, ?_⟩).congr' ?_⟩
  · rintro x ⟨Δ, rfl⟩
    exact hbdd _
  · filter_upwards [eventually_ge_atTop t] with Δ hΔ
    rw [union_eq_left.2 hΔ]

omit [DecidableEq V] in
/-- The indicator of a pattern of spins is a combination of products of spins. -/
private lemma indicator_eq_sum_prod_spin (s : Finset V) (η σ : V → ℤˣ) :
    (open scoped Classical in if ∀ v ∈ s, σ v = η v then (1 : ℝ) else 0) =
      ∑ t ∈ s.powerset, (2 : ℝ)⁻¹ ^ #s * (∏ v ∈ t, (((η v : ℤˣ) : ℤ) : ℝ)) *
        ∏ v ∈ t, (((σ v : ℤˣ) : ℤ) : ℝ) := by
  have h1 : (if ∀ v ∈ s, σ v = η v then (1 : ℝ) else 0) =
      ∏ v ∈ s, (2 : ℝ)⁻¹ * ((((η v : ℤˣ) : ℤ) : ℝ) * (((σ v : ℤˣ) : ℤ) : ℝ) + 1) := by
    rw [← prod_boole]
    refine prod_congr rfl fun v _ ↦ ?_
    rcases Int.units_eq_one_or (η v) with h | h <;>
      rcases Int.units_eq_one_or (σ v) with h' | h' <;> norm_num [h, h']
  rw [h1, prod_mul_distrib, prod_const, prod_add_one, mul_sum]
  exact sum_congr rfl fun t _ ↦ by rw [prod_mul_distrib, mul_assoc]

/-- **The plus state exists.** On a countable locally finite graph with nonnegative fields and
couplings, the finite volume measures with plus boundary condition, extended by plus spins outside
the volume, converge weakly. -/
theorem exists_tendsto_plusMeasure [Countable V] (hh : ∀ v, 0 ≤ h v) (hJ : ∀ f, 0 ≤ J f) :
    ∃ μ : ProbabilityMeasure (V → ℤˣ), Tendsto (fun Δ : Finset V ↦ ρ[Δ]) atTop (𝓝 μ) := by
  have hprob (Δ : Finset V) : IsProbabilityMeasure (Measure.count.tilted H⁺[Δ]) :=
    isProbabilityMeasure_tilted .of_finite
  let e (Δ : Finset V) (σ : Δ → ℤˣ) : (Set.univ : Set (V → ℤˣ)) := ⟨ext[Δ, σ], trivial⟩
  have he (Δ : Finset V) : Measurable (e Δ) := .of_discrete
  let ν (Δ : Finset V) : ProbabilityMeasure (Set.univ : Set (V → ℤˣ)) :=
    ProbabilityMeasure.map ⟨Measure.count.tilted H⁺[Δ], hprob Δ⟩ (e Δ)
  have : CompactSpace (Set.univ : Set (V → ℤˣ)) := isCompact_iff_compactSpace.1 isCompact_univ
  obtain ⟨κ, hκ⟩ : ∃ κ, Tendsto ν atTop (𝓝 κ) := by
    refine TauCeti.exists_tendsto_iff_forall_exists_tendsto_cylinder.2 fun s η ↦ ?_
    let η' (v : V) : ℤˣ := if hv : v ∈ s then η ⟨v, hv⟩ else 1
    choose c hc using G.exists_tendsto_integral_prod_ext hh hJ
    refine ⟨ENNReal.ofReal (∑ t ∈ s.powerset,
      (2 : ℝ)⁻¹ ^ #s * (∏ v ∈ t, (((η' v : ℤˣ) : ℤ) : ℝ)) * c t), ?_⟩
    refine (ENNReal.tendsto_ofReal (tendsto_finsetSum _ fun t _ ↦ (hc t).const_mul _)).congr
      fun Δ ↦ ?_
    have hset : e Δ ⁻¹' (Subtype.val ⁻¹' cylinder (α := fun _ : V ↦ ℤˣ) s {η}) =
        {σ | ∀ v ∈ s, ext[Δ, σ] v = η' v} := by
      ext σ
      simp only [Set.mem_preimage, mem_cylinder, Set.mem_singleton_iff, funext_iff,
        Set.mem_ofPred_eq]
      have hη (v : V) (hv : v ∈ s) : η' v = η ⟨v, hv⟩ := by simp only [η', dite_eq_left hv]
      refine ⟨fun h v hv ↦ (h ⟨v, hv⟩).trans (hη v hv).symm, fun h v ↦ ?_⟩
      exact (h v.val v.property).trans (hη _ v.property)
    change _ = (Measure.count.tilted H⁺[Δ]).map (e Δ) _
    rw [Measure.map_apply (he Δ)
      (measurable_subtypeVal (MeasurableSet.cylinder s .of_discrete)), hset,
      ← ofReal_measureReal, ← integral_indicator_one .of_discrete]
    congr 1
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply,
      indicator_eq_sum_prod_spin s η']
    rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
    simp only [integral_const_mul]
  refine ⟨κ.map Subtype.val,
    (((ProbabilityMeasure.continuous_map continuous_subtypeVal).tendsto κ).comp hκ).congr
      fun Δ ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  exact Measure.map_map continuous_subtypeVal.measurable (he Δ)

/-- Resampling the spins of `S ⊆ Δ` does not change the measure of the volume `Δ`. -/
private lemma integral_ext_eq_integral_resample {S Δ : Finset V} (hS : S ⊆ Δ)
    (f : (V → ℤˣ) → ℝ) :
    ∫ x, f (ext[Δ, x]) ∂Measure.count.tilted H⁺[Δ] =
      ∫ x, ∫ τ, f (glue[S, τ, ext[Δ, x]]) ∂Measure.count.tilted Hᵇ[S, ext[Δ, x]]
        ∂Measure.count.tilted H⁺[Δ] := by
  classical
  set S' := S.subtype (· ∈ Δ) with hS'
  have hmap : S'.map (Embedding.subtype _) = S := subtype_map_of_mem fun x hx ↦ hS hx
  rw [(G.comap (Subtype.val : Δ → V)).integral_tilted_isingEnergy_resample S'
    _ _ fun x ↦ f (ext[Δ, x])]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hind (a : Δ → ℝ) : (fun i ↦ if i ∈ S' then a i else 0) = Set.indicator S' a := by
    funext i
    simp only [Set.indicator_apply, mem_coe]
  have hindJ (b : Sym2 Δ → ℝ) :
      (fun e ↦ if e ∈ S'.sym2 then b e else 0) = Set.indicator S'.sym2 b := by
    funext e
    simp only [Set.indicator_apply, mem_coe]
  simp only [hind, hindJ]
  refine (G.comap (Subtype.val : Δ → V)).integral_tilted_isingEnergy_indicator_eq_comap
    S' G (Embedding.subtype _) (fun _ _ _ _ ↦ Iff.rfl) hmap
    (h' := fun v ↦ h v + ∑ w ∈ G.neighborFinset v \ S,
      J s(v, w) * (((ext[Δ, x] w : ℤˣ) : ℤ) : ℝ))
    (J' := J) (fun v _ ↦ ?_) (fun _ _ ↦ rfl) _
    (fun τ ↦ f (glue[S, τ, ext[Δ, x]])) fun y τ hy ↦ congrArg f (funext fun v ↦ ?_)
  · rw [Embedding.subtype_apply, sum_neighborFinset_sdiff_eq G hS v
      fun w ↦ J s(v.val, w) * (((ext[Δ, x] w : ℤˣ) : ℤ) : ℝ), ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg _ (sum_congr rfl fun w hw ↦ ?_))
      (sum_congr rfl fun k _ ↦ ?_)
    · simp only [dite_eq_right (Finset.mem_sdiff.1 hw).2, Units.val_one, Int.cast_one, mul_one]
    · simp only [dite_eq_left k.property, Subtype.coe_eta]
      rfl
  · by_cases hvS : v ∈ S
    · have hvΔ := hS hvS
      simp only [dite_eq_left hvS, dite_eq_left hvΔ]
      refine (piecewise_eq_of_mem _ _ _ (mem_subtype.2 hvS)).trans ?_
      exact (hy ⟨v, hvΔ⟩ (mem_subtype.2 hvS) hvS).symm
    · by_cases hvΔ : v ∈ Δ
      · simp only [dite_eq_right hvS, dite_eq_left hvΔ, piecewise_eq_of_notMem _ _ _
          (mt mem_subtype.1 hvS : ⟨v, hvΔ⟩ ∉ S')]
      · simp only [dite_eq_right hvS, dite_eq_right hvΔ]

/-- Resampling the spins of `S` preserves continuity in the configuration outside `S`. -/
private lemma continuous_integral_resample (S : Finset V) (f : C(V → ℤˣ, ℝ)) :
    Continuous fun σ : V → ℤˣ ↦
      ∫ τ, f (glue[S, τ, σ]) ∂Measure.count.tilted Hᵇ[S, σ] := by
  have hspin (w : V) : Continuous fun σ : V → ℤˣ ↦ (((σ w : ℤˣ) : ℤ) : ℝ) :=
    (continuous_of_discreteTopology (f := fun u : ℤˣ ↦ ((u : ℤ) : ℝ))).comp (continuous_apply w)
  have hE (τ : S → ℤˣ) : Continuous fun σ : V → ℤˣ ↦ Real.exp (Hᵇ[S, σ] τ) := by
    simp only [isingEnergy_apply]
    fun_prop
  have hglue (τ : S → ℤˣ) : Continuous fun σ : V → ℤˣ ↦ f (glue[S, τ, σ]) := by
    refine f.continuous.comp (continuous_pi fun v ↦ ?_)
    by_cases hv : v ∈ S
    · simp only [dite_eq_left hv]
      exact continuous_const
    · simp only [dite_eq_right hv]
      exact continuous_apply v
  simp only [integral_count_tilted_smul, smul_eq_mul]
  refine continuous_finsetSum _ fun τ _ ↦ Continuous.mul ((hE τ).div
    (continuous_finsetSum _ fun τ' _ ↦ hE τ') fun σ ↦ ?_) (hglue τ)
  exact (sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty).ne'

omit [∀ Δ : Finset V, Fintype (G.comap (Subtype.val : Δ → V)).edgeSet] in
/-- The plus boundary field moves with an automorphism preserving fields and couplings. -/
private lemma plusField_map (φ : G ≃g G) (hh : ∀ v, h (φ v) = h v)
    (hJ : ∀ e, J (e.map φ) = J e) (Δ : Finset V) (w : V) :
    h (φ w) + ∑ u ∈ G.neighborFinset (φ w) \ Δ, J s(φ w, u) =
      h w + ∑ u ∈ G.neighborFinset w \ Δ.map φ.symm.toEquiv.toEmbedding, J s(w, u) := by
  have hN : G.neighborFinset (φ w) \ Δ =
      (G.neighborFinset w \ Δ.map φ.symm.toEquiv.toEmbedding).map φ.toEquiv.toEmbedding := by
    ext u
    obtain ⟨u, rfl⟩ := φ.surjective u
    rw [show φ u = φ.toEquiv.toEmbedding u from rfl, Finset.mem_map']
    simp only [Finset.mem_sdiff, mem_neighborFinset, mem_map_equiv]
    refine and_congr φ.map_adj_iff (not_congr ?_)
    rfl
  rw [hh, hN, sum_map]
  exact congrArg _ (sum_congr rfl fun u _ ↦ hJ s(w, u))

/-- An automorphism preserving fields and couplings moves the volume measures. -/
private lemma map_comp_plusMeasure [Countable V] (φ : G ≃g G) (hh : ∀ v, h (φ v) = h v)
    (hJ : ∀ e, J (e.map φ) = J e) (Δ : Finset V) :
    (ρ[Δ] : Measure (V → ℤˣ)).map (fun σ ↦ σ ∘ φ) =
      (ρ[Δ.map φ.symm.toEquiv.toEmbedding] : Measure (V → ℤˣ)) := by
  set Δ' := Δ.map φ.symm.toEquiv.toEmbedding with hΔ'
  have hmem (v : V) : v ∈ Δ' ↔ φ v ∈ Δ := by
    rw [hΔ', mem_map_equiv]
    rfl
  let ψ : G.comap (Subtype.val : Δ' → V) ≃g G.comap (Subtype.val : Δ → V) :=
    { toEquiv := φ.toEquiv.subtypeEquiv hmem
      map_rel_iff' := φ.map_adj_iff }
  have hT : Measurable fun σ : V → ℤˣ ↦ σ ∘ φ := by fun_prop
  change ((Measure.count.tilted H⁺[Δ]).map fun σ ↦ ext[Δ, σ]).map (fun σ ↦ σ ∘ φ) =
    (Measure.count.tilted H⁺[Δ']).map fun σ ↦ ext[Δ', σ]
  rw [Measure.map_map hT .of_discrete]
  have hfield : (fun w : Δ' ↦ h (ψ w).val + ∑ u ∈ G.neighborFinset (ψ w).val \ Δ,
      J s((ψ w).val, u)) =
      fun w : Δ' ↦ h w.val + ∑ u ∈ G.neighborFinset w.val \ Δ', J s(w.val, u) :=
    funext fun w ↦ G.plusField_map φ hh hJ Δ w.val
  have hcoup : (fun e : Sym2 Δ' ↦ J ((e.map ψ).map Subtype.val)) =
      fun e ↦ J (e.map Subtype.val) := by
    funext e
    rw [← hJ (e.map Subtype.val), Sym2.map_map, Sym2.map_map]
    rfl
  ext s hs
  have hiso := (G.comap (Subtype.val : Δ → V)).integral_tilted_isingEnergy_iso ψ
    (fun v ↦ h v.val + ∑ u ∈ G.neighborFinset v.val \ Δ, J s(v.val, u))
    (fun f ↦ J (f.map Subtype.val))
    fun x ↦ s.indicator (1 : (V → ℤˣ) → ℝ) (ext[Δ, x] ∘ φ)
  rw [hfield, hcoup] at hiso
  have hext (y : Δ' → ℤˣ) : (ext[Δ, fun v ↦ y (ψ.symm v)]) ∘ φ = ext[Δ', y] := by
    funext v
    by_cases hv : v ∈ Δ'
    · have hv' := (hmem v).1 hv
      simp only [Function.comp_apply, dite_eq_left hv, dite_eq_left hv']
      exact congrArg y (ψ.symm_apply_apply ⟨v, hv⟩)
    · simp only [Function.comp_apply, dite_eq_right hv, dite_eq_right (mt (hmem v).2 hv)]
  simp only [hext] at hiso
  have hreal (Δ₀ : Finset V) (g : (Δ₀ → ℤˣ) → (V → ℤˣ))
      (ν : Measure (Δ₀ → ℤˣ)) [IsProbabilityMeasure ν] :
      ν.map g s = ENNReal.ofReal (∫ x, s.indicator (1 : (V → ℤˣ) → ℝ) (g x) ∂ν) := by
    rw [Measure.map_apply .of_discrete hs, ← ofReal_measureReal,
      ← integral_indicator_one .of_discrete]
    rfl
  have h1 : IsProbabilityMeasure (Measure.count.tilted H⁺[Δ]) :=
    isProbabilityMeasure_tilted .of_finite
  have h2 : IsProbabilityMeasure (Measure.count.tilted H⁺[Δ']) :=
    isProbabilityMeasure_tilted .of_finite
  rw [hreal Δ, hreal Δ']
  exact congrArg _ hiso

variable {μ : ProbabilityMeasure (V → ℤˣ)}

/-- **The plus state satisfies the Dobrushin–Lanford–Ruelle equations**: resampling the spins of a
finite set `S`, given the spins outside, does not change it. -/
theorem integral_eq_integral_resample_of_tendsto_plusMeasure [Countable V]
    (hμ : Tendsto (fun Δ : Finset V ↦ ρ[Δ]) atTop (𝓝 μ)) (S : Finset V) (f : C(V → ℤˣ, ℝ)) :
    ∫ σ, f σ ∂(μ : Measure (V → ℤˣ)) =
      ∫ σ, ∫ τ, f (glue[S, τ, σ]) ∂Measure.count.tilted Hᵇ[S, σ] ∂(μ : Measure (V → ℤˣ)) := by
  let F : BoundedContinuousFunction (V → ℤˣ) ℝ := BoundedContinuousFunction.mkOfCompact f
  let K : BoundedContinuousFunction (V → ℤˣ) ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨_, G.continuous_integral_resample (h := h) (J := J) S f⟩
  have hF := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ F
  have hK := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ K
  refine tendsto_nhds_unique hF (hK.congr' ?_)
  filter_upwards [eventually_ge_atTop S] with Δ hΔ
  have hmap (g : (V → ℤˣ) → ℝ) (hg : Continuous g) :
      ∫ σ, g σ ∂(ρ[Δ] : Measure (V → ℤˣ)) =
        ∫ x, g (ext[Δ, x]) ∂Measure.count.tilted H⁺[Δ] :=
    integral_map Measurable.of_discrete.aemeasurable hg.aestronglyMeasurable
  exact (hmap _ K.continuous).trans
    ((G.integral_ext_eq_integral_resample hΔ f).symm.trans (hmap _ F.continuous).symm)

/-- **The plus state is invariant under the automorphisms** of the graph that preserve the fields
and the couplings. -/
theorem map_comp_eq_of_tendsto_plusMeasure [Countable V]
    (hμ : Tendsto (fun Δ : Finset V ↦ ρ[Δ]) atTop (𝓝 μ)) (φ : G ≃g G) (hh : ∀ v, h (φ v) = h v)
    (hJ : ∀ e, J (e.map φ) = J e) :
    (μ : Measure (V → ℤˣ)).map (fun σ ↦ σ ∘ φ) = μ := by
  have hT : Continuous fun σ : V → ℤˣ ↦ σ ∘ φ := continuous_pi fun v ↦ continuous_apply (φ v)
  have hvol : Tendsto (fun Δ : Finset V ↦ Δ.map φ.symm.toEquiv.toEmbedding) atTop atTop := by
    refine tendsto_atTop.2 fun s ↦
      (eventually_ge_atTop (s.map φ.toEquiv.toEmbedding)).mono fun Δ hΔ v hv ↦ ?_
    exact mem_map.2 ⟨φ v, hΔ (mem_map_of_mem _ hv), φ.symm_apply_apply v⟩
  have heq (Δ : Finset V) : ProbabilityMeasure.map ρ[Δ] (fun σ ↦ σ ∘ φ) =
      ρ[Δ.map φ.symm.toEquiv.toEmbedding] :=
    ProbabilityMeasure.toMeasure_injective (G.map_comp_plusMeasure φ hh hJ Δ)
  have h1 := ((ProbabilityMeasure.continuous_map hT).tendsto μ).comp hμ
  have h2 := hμ.comp hvol
  exact congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique (h1.congr heq) h2)

end SimpleGraph
