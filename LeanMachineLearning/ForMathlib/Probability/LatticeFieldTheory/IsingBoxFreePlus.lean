/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingFreePlus
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingUniquenessField
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivLimitSupremum
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.LogIntegral.LogIntegralExp
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.Data.Pi.Interval

/-!
# Free and plus correlations in large boxes, in every dimension

The free pressure of the Ising model on `ℤ^d` is convex in the inverse temperature, so it is
differentiable except at countably many points. Lebowitz's theorem then shows that the free and the
plus boundary conditions give the same pair correlations in the limit of large boxes, for all but
countably many inverse temperatures.

## Main results

* `TauCeti.tendsto_sub_integral_spin_mul_spin_box_of_differentiableAt`: in the box of radius `n`,
  at a point where the pressure is differentiable.
* `TauCeti.exists_countable_tendsto_sub_integral_spin_mul_spin_box`: for all `β > 0` outside a
  countable set.

## References

* J. L. Lebowitz, *Coexistence of phases in Ising ferromagnets*, J. Stat. Phys. 16 (1977),
  463-476.
* S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
  Press, 2017, Section 3.7.
-/

public section

open Filter Real Finset SimpleGraph MeasureTheory Function TauCeti.LatticeFieldTheory
open scoped Topology

namespace TauCeti

variable {d : ℕ} {β : ℝ}

/-- **Translating the volume does not change the partition function.** -/
theorem integral_exp_isingEnergy_map_addRight {d : ℕ} (Δ : Finset (Site d)) (u : Site d)
    (h β : ℝ) :
    ∫ σ, exp (((latticeGraph d).comap (Subtype.val : Δ → Site d)).isingEnergy
        (fun _ ↦ h) (fun _ ↦ β) σ) ∂Measure.count =
      ∫ σ, exp (((latticeGraph d).comap
          (Subtype.val : Δ.map (addRightEmbedding u) → Site d)).isingEnergy
        (fun _ ↦ h) (fun _ ↦ β) σ) ∂Measure.count := by
  classical
  have hmem (v : Δ) : v.val + u ∈ Δ.map (addRightEmbedding u) :=
    mem_map_of_mem (addRightEmbedding u) v.property
  let φ : (latticeGraph d).comap (Subtype.val : Δ → Site d) ≃g
      (latticeGraph d).comap (Subtype.val : Δ.map (addRightEmbedding u) → Site d) :=
    { toEquiv := Equiv.ofBijective (fun v ↦ ⟨v.val + u, hmem v⟩)
        ⟨fun v w h ↦ Subtype.ext (add_right_cancel (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
          exact ⟨⟨v, hv⟩, rfl⟩⟩
      map_rel_iff' := fun {v w} ↦ by
        change (latticeGraph d).Adj (v.val + u) (w.val + u) ↔ (latticeGraph d).Adj v.val w.val
        simp [latticeGraph_adj] }
  exact (((latticeGraph d).comap
    (Subtype.val : Δ.map (addRightEmbedding u) → Site d)).integral_exp_isingEnergy_iso φ
    (fun _ ↦ h) fun _ ↦ β).symm

/-- The box of radius `n` around the origin. -/
local notation "Λ[" n "]" =>
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-((n : ℕ) : ℤ)) ((n : ℕ) : ℤ))

/-- The cube of side `n` with a corner at the origin. -/
local notation "C[" n "]" =>
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ))

/-- The nearest-neighbour graph induced on a finite volume. -/
local notation "𝔾[" Δ "]" =>
  (SimpleGraph.comap (Subtype.val : Δ → Site d) (latticeGraph d))

/-- The free-boundary partition function. -/
local notation "Z[" Δ ", " b "]" =>
  (∫ σ, exp (SimpleGraph.isingEnergy 𝔾[Δ] (fun _ ↦ 0) (fun _ ↦ b) σ) ∂Measure.count)

/-- The free-boundary correlation of the two sites `a`, `b` of `Δ`. -/
local notation "F[" Δ ", " β ", " a ", " b "]" =>
  (∫ σ, (((σ a : ℤˣ) : ℤ) : ℝ) * (((σ b : ℤˣ) : ℤ) : ℝ)
    ∂Measure.count.tilted (SimpleGraph.isingEnergy 𝔾[Δ] (fun _ ↦ 0) fun _ ↦ β))

/-- The plus-boundary correlation of the two sites `a`, `b` of `Δ`. -/
local notation "P[" Δ ", " β ", " a ", " b "]" =>
  (∫ σ, (((σ a : ℤˣ) : ℤ) : ℝ) * (((σ b : ℤˣ) : ℤ) : ℝ)
    ∂Measure.count.tilted (SimpleGraph.isingEnergy 𝔾[Δ]
      (fun v ↦ β * Finset.card (SimpleGraph.neighborFinset (latticeGraph d) v.val \ Δ))
      fun _ ↦ β))

/-- The centred box of radius `n` is a translate of the cube of side `2 n + 1`. -/
private lemma box_eq_map (n : ℕ) :
    (Λ[n] : Finset (Site d)) = C[2 * n + 1].map (addRightEmbedding fun _ ↦ -(n : ℤ)) := by
  ext y
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_map, Finset.mem_Ico,
    addRightEmbedding_apply]
  refine ⟨fun h ↦ ⟨fun i ↦ y i + n, fun i ↦ ?_, funext fun i ↦ by simp⟩, ?_⟩
  · have := h i
    push_cast
    omega
  · rintro ⟨x, hx, rfl⟩ i
    have := hx i
    simp only [Pi.add_apply]
    push_cast at this
    omega

/-- **The centred boxes form a Følner sequence.** -/
private lemma tendsto_card_box_filter_add_notMem_div (a : Site d) :
    Tendsto (fun n : ℕ ↦ (#{x ∈ (Λ[n] : Finset (Site d)) | x + a ∉ Λ[n]} : ℝ) /
      #(Λ[n] : Finset (Site d))) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ show n ≤ 2 * n + 1 by omega) tendsto_id
  refine ((tendsto_card_filter_add_notMem_div a).comp h2).congr fun n ↦ ?_
  have hcount : #{x ∈ (Λ[n] : Finset (Site d)) | x + a ∉ Λ[n]} =
      #{x ∈ (C[2 * n + 1] : Finset (Site d)) | x + a ∉ C[2 * n + 1]} := by
    rw [box_eq_map, filter_map, card_map]
    refine congrArg card (filter_congr fun x _ ↦ ?_)
    simp only [Function.comp_apply, addRightEmbedding_apply]
    rw [add_right_comm, ← addRightEmbedding_apply (fun _ : Fin d ↦ -(n : ℤ)) (x + a),
      Finset.mem_map']
  have hc : #(Λ[n] : Finset (Site d)) = #(C[2 * n + 1] : Finset (Site d)) := by
    rw [box_eq_map, card_map]
  rw [Function.comp_apply, hcount, hc]

/-- **Translating the volume does not change the partition function** of translation invariant
couplings. -/
private lemma integral_exp_isingEnergy_coupling_map_addRight {J : Sym2 (Site d) → ℝ}
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f) (Δ : Finset (Site d))
    (u : Site d) (b : ℝ) :
    ∫ σ, exp (SimpleGraph.isingEnergy 𝔾[Δ] (fun _ ↦ 0)
        (fun f ↦ b * J (f.map Subtype.val)) σ) ∂Measure.count =
      ∫ σ, exp (SimpleGraph.isingEnergy 𝔾[Δ.map (addRightEmbedding u)] (fun _ ↦ 0)
        (fun f ↦ b * J (f.map Subtype.val)) σ) ∂Measure.count := by
  classical
  have hmem (v : Δ) : v.val + u ∈ Δ.map (addRightEmbedding u) :=
    mem_map_of_mem (addRightEmbedding u) v.property
  let φ : 𝔾[Δ] ≃g 𝔾[Δ.map (addRightEmbedding u)] :=
    { toEquiv := Equiv.ofBijective (fun v ↦ ⟨v.val + u, hmem v⟩)
        ⟨fun v w h ↦ Subtype.ext (add_right_cancel (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hy
          exact ⟨⟨v, hv⟩, rfl⟩⟩
      map_rel_iff' := fun {v w} ↦ by
        change (latticeGraph d).Adj (v.val + u) (w.val + u) ↔ (latticeGraph d).Adj v.val w.val
        simp [latticeGraph_adj] }
  have h := 𝔾[Δ.map (addRightEmbedding u)].integral_exp_isingEnergy_iso φ (fun _ ↦ 0)
    fun f ↦ b * J (f.map Subtype.val)
  refine Eq.trans ?_ h.symm
  refine integral_congr_ae (.of_forall fun σ ↦ ?_)
  have hJ : (fun f : Sym2 Δ ↦ b * J (f.map Subtype.val)) =
      fun f ↦ b * J ((f.map φ).map Subtype.val) := by
    funext f
    rw [← hJu u (f.map Subtype.val), Sym2.map_map, Sym2.map_map]
    rfl
  exact congrArg (fun J' ↦ exp (𝔾[Δ].isingEnergy (fun _ ↦ 0) J' σ)) hJ

/-- **Free and plus correlations agree in large boxes where the pressure is differentiable**
(Lebowitz), for translation invariant couplings `J ≥ 0` positive in the coordinate directions. Here
`p b` is the free pressure of the couplings `b J` along the cubes `{0, …, n - 1}^d`. -/
theorem tendsto_sub_integral_spin_mul_spin_box_coupling_of_differentiableAt {p : ℝ → ℝ}
    {J : Sym2 (Site d) → ℝ} (hβ : 0 < β) (hJ : ∀ f, 0 ≤ J f)
    (hJu : ∀ (u : Site d) (f : Sym2 (Site d)), J (f.map (· + u)) = J f)
    (hJi : ∀ i : Fin d, 0 < J s(0, Pi.single i 1))
    (hp : ∀ b > 0, Tendsto (fun n : ℕ ↦ log (∫ σ, exp (SimpleGraph.isingEnergy 𝔾[C[n]]
      (fun _ ↦ 0) (fun f ↦ b * J (f.map Subtype.val)) σ) ∂Measure.count) /
        #(C[n] : Finset (Site d))) atTop (𝓝 (p b)))
    (hd : DifferentiableAt ℝ p β) (x y : Site d) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (hx : x ∈ Λ[n]) (hy : y ∈ Λ[n]),
      (∫ σ, (((σ ⟨x, hx⟩ : ℤˣ) : ℤ) : ℝ) * (((σ ⟨y, hy⟩ : ℤˣ) : ℤ) : ℝ)
          ∂Measure.count.tilted (SimpleGraph.isingEnergy 𝔾[Λ[n]]
            (fun v ↦ β * ∑ w ∈ SimpleGraph.neighborFinset (latticeGraph d) v.val \ Λ[n],
              J s(v.val, w)) fun f ↦ β * J (f.map Subtype.val))) -
        ∫ σ, (((σ ⟨x, hx⟩ : ℤˣ) : ℤ) : ℝ) * (((σ ⟨y, hy⟩ : ℤˣ) : ℤ) : ℝ)
          ∂Measure.count.tilted (SimpleGraph.isingEnergy 𝔾[Λ[n]] (fun _ ↦ 0)
            fun f ↦ β * J (f.map Subtype.val)) < ε := by
  refine tendsto_sub_integral_spin_mul_spin_coupling_of_differentiableAt (p := p) hβ hJ hJu hJi
    ?_ tendsto_card_box_filter_add_notMem_div (fun b hb ↦ ?_) hd x y
  · exact Pi.tendsto_Icc_neg_natCast_atTop
  · have h2 : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ show n ≤ 2 * n + 1 by omega) tendsto_id
    refine ((hp b hb).comp h2).congr fun n ↦ ?_
    have hc : #(Λ[n] : Finset (Site d)) = #(C[2 * n + 1] : Finset (Site d)) := by
      rw [box_eq_map, card_map]
    rw [Function.comp_apply, hc, integral_exp_isingEnergy_coupling_map_addRight hJu
      (C[2 * n + 1]) (fun _ ↦ -(n : ℤ)), ← box_eq_map]

/-- **Free and plus correlations agree in large boxes where the pressure is differentiable**
(Lebowitz). If `p` is the limit of the free pressure along the cubes `{0, …, n - 1}^d` at every
positive inverse temperature, and `p` is differentiable at `β > 0`, then in the box of radius `n`
the difference of the plus and the free correlation of two sites tends to `0`. -/
theorem tendsto_sub_integral_spin_mul_spin_box_of_differentiableAt {p : ℝ → ℝ} (hβ : 0 < β)
    (hp : ∀ b > 0, Tendsto (fun n : ℕ ↦ log Z[C[n], b] / #(C[n] : Finset (Site d))) atTop
      (𝓝 (p b))) (hd : DifferentiableAt ℝ p β) (x y : Site d) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (hx : x ∈ Λ[n]) (hy : y ∈ Λ[n]),
      P[Λ[n], β, ⟨x, hx⟩, ⟨y, hy⟩] - F[Λ[n], β, ⟨x, hx⟩, ⟨y, hy⟩] < ε := by
  have h := tendsto_sub_integral_spin_mul_spin_box_coupling_of_differentiableAt
    (J := fun _ ↦ (1 : ℝ)) hβ (fun _ ↦ zero_le_one) (fun _ _ ↦ rfl) (fun _ ↦ one_pos)
    (fun b hb ↦ by simpa only [mul_one] using hp b hb) hd x y
  simpa only [mul_one, sum_const, nsmul_eq_mul] using h

/-- The free partition function is log-convex in the inverse temperature. -/
private lemma convexOn_log_integral_exp_isingEnergy (Δ : Finset (Site d)) :
    ConvexOn ℝ Set.univ fun b : ℝ ↦ log Z[Δ, b] := by
  have : NeZero (Measure.count : Measure (Δ → ℤˣ)) :=
    ⟨fun h0 ↦ by simpa using congr($h0 {fun _ ↦ 1})⟩
  refine convexOn_log_integral_exp convex_univ (fun σ ↦ ?_) fun _ _ ↦ .of_finite
  set H := (latticeGraph d).comap (Subtype.val : Δ → Site d)
  have e : (fun b : ℝ ↦ H.isingEnergy (fun _ ↦ 0) (fun _ ↦ b) σ) =
      LinearMap.mulRight ℝ (H.isingEnergy (fun _ ↦ 0) (fun _ ↦ 1) σ) := by
    funext b
    simp only [isingEnergy_apply, zero_mul, sum_const_zero, zero_add, LinearMap.mulRight_apply,
      one_mul, mul_sum]
  rw [e]
  exact LinearMap.convexOn _ convex_univ

variable (d) in
/-- **Free and plus boundary conditions agree for all but countably many temperatures**: in every
dimension there is a countable set `S` of inverse temperatures such that for every `β > 0` outside
`S` the difference of the plus and the free correlation of two sites in the box of radius `n` tends
to `0`. -/
theorem exists_countable_tendsto_sub_integral_spin_mul_spin_box :
    ∃ S : Set ℝ, S.Countable ∧ ∀ β > 0, β ∉ S → ∀ x y : Site d,
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (hx : x ∈ Λ[n]) (hy : y ∈ Λ[n]),
        P[Λ[n], β, ⟨x, hx⟩, ⟨y, hy⟩] - F[Λ[n], β, ⟨x, hx⟩, ⟨y, hy⟩] < ε := by
  set f : ℕ → ℝ → ℝ := fun n b ↦ log Z[C[n], b] / #(C[n] : Finset (Site d)) with hf
  set p : ℝ → ℝ := fun b ↦ limUnder atTop fun n ↦ f n b with hpdef
  have hp (b : ℝ) (hb : 0 ≤ b) : Tendsto (fun n ↦ f n b) atTop (𝓝 (p b)) := by
    obtain ⟨q, hq, -⟩ := exists_isingPressure_and_differentiableAt_iff (d := d) hb
    exact tendsto_nhds_limUnder ⟨q 0, hq 0⟩
  have hconv : ConvexOn ℝ (Set.Ici 0) p := by
    refine convexOn_of_tendsto (.of_forall fun n ↦ ?_) fun b hb ↦ hp b hb
    refine (((convexOn_log_integral_exp_isingEnergy (C[n])).smul
      (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) #(C[n] : Finset (Site d))))).subset
      (Set.subset_univ _) (convex_Ici 0)).congr fun b _ ↦ ?_
    simp only [hf, smul_eq_mul, inv_mul_eq_div]
  refine ⟨_, hconv.countable_not_differentiableAt, fun β hβ hS x y ↦ ?_⟩
  refine tendsto_sub_integral_spin_mul_spin_box_of_differentiableAt (p := p) hβ
    (fun b hb ↦ hp b hb.le) ?_ x y
  by_contra hd
  exact hS ⟨by rwa [interior_Ici], hd⟩

end TauCeti
