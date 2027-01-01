/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingBoxFreePlus
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingOnsager
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.NearestNeighbour
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Free and plus correlations of the square lattice agree off the critical line

Onsager's formula shows that the free pressure of the square lattice with couplings `K₀`, `K₁` is
differentiable where `sinh 2K₀ sinh 2K₁ ≠ 1`. By Lebowitz's theorem the free and the plus boundary
conditions then give the same pair correlations.

## Main results

* `TauCeti.tendsto_sub_integral_spin_mul_spin_square_anisotropic`: couplings `K₀`, `K₁ > 0`.
* `TauCeti.tendsto_sub_integral_spin_mul_spin_square`: equal couplings below the critical
  temperature.

## References

* L. Onsager, *Crystal statistics. I*, Phys. Rev. 65 (1944), 117-149.
* J. L. Lebowitz, *Coexistence of phases in Ising ferromagnets*, J. Stat. Phys. 16 (1977),
  463-476.
-/

public section

open Filter Real Finset SimpleGraph MeasureTheory Function TauCeti.LatticeFieldTheory
open scoped Topology

namespace TauCeti

/-- The box of radius `n` around the origin of the plane. -/
local notation "Λ[" n "]" =>
  (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-((n : ℕ) : ℤ)) ((n : ℕ) : ℤ))

/-- The square of side `n` with a corner at the origin. -/
local notation "C[" n "]" =>
  (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ))

/-- The nearest-neighbour graph induced on a finite volume. -/
local notation "𝔾[" Δ "]" =>
  (SimpleGraph.comap (Subtype.val : Δ → Site 2) (latticeGraph 2))

/-- Onsager's pressure of the square lattice with couplings `b K₀`, `b K₁`. -/
local notation "𝔭" K =>
  (fun b : ℝ ↦ log 2 + (∫ θ in (0 : ℝ)..2 * π, ∫ φ in (0 : ℝ)..2 * π,
    log (cosh (2 * (b * K 0)) * cosh (2 * (b * K 1)) - sinh (2 * (b * K 1)) * cos θ -
      sinh (2 * (b * K 0)) * cos φ)) / (8 * π ^ 2))

/-- Equal nearest-neighbour couplings are constant on the bonds of the lattice. -/
theorem nearestNeighbourCoupling_const_of_adj {d : ℕ} (β : ℝ) {a b : Site d}
    (h : (latticeGraph d).Adj a b) :
    nearestNeighbourCoupling (fun _ : Fin d ↦ β) s(a, b) = β := by
  obtain ⟨i, rfl | rfl⟩ := latticeGraph_adj_iff_exists.1 h
  · exact nearestNeighbourCoupling_add_single _ _ _
  · rw [Sym2.eq_swap]
    have h := nearestNeighbourCoupling_add_single (fun _ : Fin d ↦ β) (a - Pi.single i 1) i
    rwa [sub_add_cancel] at h

/-- The energy of the nearest-neighbour model is the Ising energy of the induced graph. -/
private lemma isingEnergy_nearestNeighbourCoupling (K : Fin 2 → ℝ) (b : ℝ) (Δ : Finset (Site 2))
    (σ : Δ → ℤˣ) :
    𝔾[Δ].isingEnergy (fun _ ↦ 0) (fun f ↦ b * nearestNeighbourCoupling K (f.map Subtype.val)) σ =
      -hamiltonian (nearestNeighbourCoupling (fun i ↦ b * K i) ∘ Sym2.map Subtype.val)
        fun x ↦ ((σ x : ℤ) : ℝ) := by
  classical
  rw [hamiltonian_def, neg_neg, isingEnergy_apply]
  simp only [zero_mul, sum_const_zero, zero_add, comp_apply, nearestNeighbourCoupling_const_mul]
  refine sum_subset (fun f hf ↦ ?_) fun f hf hn ↦ ?_
  · exact mem_filter.2 ⟨mem_univ _, 𝔾[Δ].not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 hf)⟩
  · induction f using Sym2.ind with
    | _ x y =>
      suffices h : nearestNeighbourCoupling K s(x.val, y.val) = 0 by simp [h]
      rw [nearestNeighbourCoupling_apply]
      refine sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hn (mem_edgeFinset.2 ?_)
      refine latticeGraph_adj_iff_exists.2 ⟨i, h.imp (fun h ↦ ?_) fun h ↦ ?_⟩
      · rwa [sub_eq_iff_eq_add'] at h
      · rw [eq_sub_iff_add_eq, ← sub_eq_iff_eq_add'.1 h]

private lemma tendsto_pressure_cube (K : Fin 2 → ℝ) (b : ℝ) :
    Tendsto (fun n : ℕ ↦ log (∫ σ, exp (𝔾[C[n]].isingEnergy (fun _ ↦ 0)
        (fun f ↦ b * nearestNeighbourCoupling K (f.map Subtype.val)) σ) ∂Measure.count) /
      #(C[n])) atTop (𝓝 ((𝔭 K) b)) := by
  have hlim : Tendsto (fun n : ℕ ↦ fun _ : Fin 2 ↦ n) atTop atTop :=
    tendsto_atTop_atTop.2 fun c ↦ ⟨univ.sup c, fun n hn i ↦ (le_sup (mem_univ i)).trans hn⟩
  refine ((Ising.tendsto_log_sum_exp_square_div fun i ↦ b * K i).comp hlim).congr fun n ↦ ?_
  have hcard : (#(C[n]) : ℝ) = ∏ _i : Fin 2, (n : ℝ) := by
    simp [Fintype.card_piFinset]
  rw [Function.comp_apply, hcard, integral_count]
  congr 2
  exact sum_congr rfl fun s _ ↦ congrArg exp (isingEnergy_nearestNeighbourCoupling K b _ s).symm

/-- The symbol of Onsager's formula is positive off the critical line. -/
private lemma symbol_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : sinh x * sinh y ≠ 1) (θ φ : ℝ) :
    0 < cosh x * cosh y - sinh y * cos θ - sinh x * cos φ := by
  have hsx := sinh_pos_iff.2 hx
  have hsy := sinh_pos_iff.2 hy
  have h1 := mul_le_mul_of_nonneg_left (cos_le_one θ) hsy.le
  have h2 := mul_le_mul_of_nonneg_left (cos_le_one φ) hsx.le
  have h3 : sinh x + sinh y < cosh x * cosh y := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, cosh_sq, cosh_sq]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 h.symm)]
  linarith

private lemma differentiableAt_pressure (K : Fin 2 → ℝ) (hK : ∀ i, 0 < K i) {β : ℝ} (hβ : 0 < β)
    (hc : sinh (2 * (β * K 0)) * sinh (2 * (β * K 1)) ≠ 1) :
    DifferentiableAt ℝ (𝔭 K) β := by
  set u : Set ℝ := {b | 0 < b ∧ sinh (2 * (b * K 0)) * sinh (2 * (b * K 1)) ≠ 1}
  have huo : IsOpen u := isOpen_Ioi.inter (isOpen_ne_fun (by fun_prop) continuous_const)
  set g : ℝ → ℝ × ℝ → ℝ := fun b a ↦ cosh (2 * (b * K 0)) * cosh (2 * (b * K 1)) -
    sinh (2 * (b * K 1)) * cos a.1 - sinh (2 * (b * K 0)) * cos a.2 with hg
  have hpos : ∀ b ∈ u, ∀ a, 0 < g b a := fun b hb a ↦
    symbol_pos (mul_pos two_pos (mul_pos hb.1 (hK 0))) (mul_pos two_pos (mul_pos hb.1 (hK 1)))
      hb.2 a.1 a.2
  set k : Set (ℝ × ℝ) := Set.Icc 0 (2 * π) ×ˢ Set.Icc 0 (2 * π) with hk
  set s : Set (ℝ × ℝ) := Set.Ioc 0 (2 * π) ×ˢ Set.Ioc 0 (2 * π) with hs
  set g' : ℝ → ℝ × ℝ → ℝ := fun b a ↦
    (sinh (2 * (b * K 0)) * (2 * K 0) * cosh (2 * (b * K 1)) +
      cosh (2 * (b * K 0)) * (sinh (2 * (b * K 1)) * (2 * K 1)) -
      cosh (2 * (b * K 1)) * (2 * K 1) * cos a.1 -
      cosh (2 * (b * K 0)) * (2 * K 0) * cos a.2) / g b a with hg'
  have hderiv : ∀ b ∈ u, ∀ a, HasDerivAt (fun b ↦ log (g b a)) (g' b a) b := fun b hb a ↦ by
    have h2 (i : Fin 2) : HasDerivAt (fun b : ℝ ↦ 2 * (b * K i)) (2 * K i) b := by
      simpa using ((hasDerivAt_id b).mul_const (K i)).const_mul 2
    exact ((((h2 0).cosh.mul (h2 1).cosh).sub ((h2 1).sinh.mul_const (cos a.1))).sub
      ((h2 0).sinh.mul_const (cos a.2))).log (hpos b hb a).ne'
  have hgc : Continuous fun x : ℝ × ℝ × ℝ ↦ g x.1 x.2 := by
    simp only [hg]
    fun_prop
  have hdiff := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume.prod volume)
    (F := fun b a ↦ log (g b a)) (u := u) (k := k) (s := s) (x₀ := β) (𝕜 := ℝ)
    (huo.mem_nhds ⟨hβ, hc⟩) (isCompact_Icc.prod isCompact_Icc)
    (measurableSet_Ioc.prod measurableSet_Ioc)
    (by
      rw [hs, Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top).ne)
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    (hgc.continuousOn.log fun x hx ↦ (hpos x.1 hx.1 x.2).ne')
    (fun a _ b hb ↦ (hderiv b hb a).differentiableAt.differentiableWithinAt)
    (by
      have hg'c : ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ g' x.1 x.2) (u ×ˢ k) := by
        simp only [hg']
        refine ContinuousOn.div (by fun_prop) hgc.continuousOn fun x hx ↦ (hpos x.1 hx.1 x.2).ne'
      refine ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
        |>.comp_continuousOn hg'c).congr fun x hx ↦ ?_
      exact (hderiv x.1 hx.1 x.2).hasFDerivAt.fderiv)
  refine (((hdiff.differentiableAt.div_const (8 * π ^ 2)).const_add (log 2))).congr_of_eventuallyEq
    ?_
  filter_upwards [huo.mem_nhds ⟨hβ, hc⟩] with b hb
  have hint : IntegrableOn (fun a ↦ log (g b a)) s (volume.prod volume) := by
    have hc : Continuous fun a ↦ log (g b a) :=
      (hgc.comp (continuous_const.prodMk continuous_id)).log fun a ↦ (hpos b hb a).ne'
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le (show 0 ≤ 2 * π by positivity)]
  exact congrArg (fun z ↦ log 2 + z / (8 * π ^ 2))
    (setIntegral_prod (fun a ↦ log (g b a)) hint).symm

/-- **Free and plus correlations of the square lattice agree off the critical line**: for couplings
`K₀, K₁ > 0` with `sinh 2K₀ sinh 2K₁ ≠ 1`, the difference of the plus and the free correlation of
two sites in the box of radius `n` tends to `0` (Lebowitz, with Onsager's pressure). -/
theorem tendsto_sub_integral_spin_mul_spin_square_anisotropic (K : Fin 2 → ℝ) (hK : ∀ i, 0 < K i)
    (hc : sinh (2 * K 0) * sinh (2 * K 1) ≠ 1) (x y : Site 2) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (hx : x ∈ Λ[n]) (hy : y ∈ Λ[n]),
      (∫ σ, (((σ ⟨x, hx⟩ : ℤˣ) : ℤ) : ℝ) * (((σ ⟨y, hy⟩ : ℤˣ) : ℤ) : ℝ)
          ∂Measure.count.tilted (𝔾[Λ[n]].isingEnergy
            (fun v ↦ ∑ w ∈ (latticeGraph 2).neighborFinset v.val \ Λ[n],
              nearestNeighbourCoupling K s(v.val, w))
            fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val))) -
        ∫ σ, (((σ ⟨x, hx⟩ : ℤˣ) : ℤ) : ℝ) * (((σ ⟨y, hy⟩ : ℤˣ) : ℤ) : ℝ)
          ∂Measure.count.tilted (𝔾[Λ[n]].isingEnergy (fun _ ↦ 0)
            fun f ↦ nearestNeighbourCoupling K (f.map Subtype.val)) < ε := by
  have h := tendsto_sub_integral_spin_mul_spin_box_coupling_of_differentiableAt (d := 2)
    (p := 𝔭 K) (J := nearestNeighbourCoupling K) one_pos
    (nearestNeighbourCoupling_nonneg K fun i ↦ (hK i).le)
    (nearestNeighbourCoupling_map_add_right K) 
    (fun i ↦ (nearestNeighbourCoupling_zero_single K i).symm ▸ hK i)
    (fun b _ ↦ tendsto_pressure_cube K b)
    (differentiableAt_pressure K hK one_pos (by simpa only [one_mul] using hc)) x y
  simpa only [one_mul] using h

/-- **Free and plus correlations of the square lattice agree below the critical temperature**: for
`sinh 2β > 1` the difference of the plus and the free correlation of two sites in the box of radius
`n` tends to `0` (Lebowitz, with Onsager's pressure). -/
theorem tendsto_sub_integral_spin_mul_spin_square {β : ℝ} (hβ : 0 < β)
    (hs : 1 < sinh (2 * β)) (x y : Site 2) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ (hx : x ∈ Λ[n]) (hy : y ∈ Λ[n]),
      (∫ σ, (((σ ⟨x, hx⟩ : ℤˣ) : ℤ) : ℝ) * (((σ ⟨y, hy⟩ : ℤˣ) : ℤ) : ℝ)
          ∂Measure.count.tilted (((latticeGraph 2).comap
            (Subtype.val : Λ[n] → Site 2)).isingEnergy
            (fun v ↦ β * #((latticeGraph 2).neighborFinset v.val \ Λ[n])) fun _ ↦ β)) -
        ∫ σ, (((σ ⟨x, hx⟩ : ℤˣ) : ℤ) : ℝ) * (((σ ⟨y, hy⟩ : ℤˣ) : ℤ) : ℝ)
          ∂Measure.count.tilted (((latticeGraph 2).comap
            (Subtype.val : Λ[n] → Site 2)).isingEnergy (fun _ ↦ 0) fun _ ↦ β) < ε := by
  have hadj {a b : Site 2} (h : (latticeGraph 2).Adj a b) :
      nearestNeighbourCoupling (fun _ : Fin 2 ↦ β) s(a, b) = β :=
    nearestNeighbourCoupling_const_of_adj β h
  have hE (Δ : Finset (Site 2)) (h : Δ → ℝ) :
      𝔾[Δ].isingEnergy h (fun f ↦ nearestNeighbourCoupling (fun _ : Fin 2 ↦ β)
        (f.map Subtype.val)) = 𝔾[Δ].isingEnergy h fun _ ↦ β := by
    funext σ
    simp only [isingEnergy_apply]
    refine congrArg _ (sum_congr rfl fun f hf ↦ ?_)
    induction f using Sym2.ind with
    | _ v w => rw [Sym2.map_mk, hadj (mem_edgeFinset.1 hf)]
  have hF (Δ : Finset (Site 2)) : (fun v : Δ ↦ ∑ w ∈ (latticeGraph 2).neighborFinset v.val \ Δ,
      nearestNeighbourCoupling (fun _ : Fin 2 ↦ β) s(v.val, w)) =
        fun v : Δ ↦ β * #((latticeGraph 2).neighborFinset v.val \ Δ) := by
    funext v
    rw [sum_congr rfl fun w hw ↦ hadj ((mem_neighborFinset _ _ _).1 (mem_sdiff.1 hw).1),
      sum_const, nsmul_eq_mul, mul_comm]
  have h1 : 1 < sinh (2 * β) * sinh (2 * β) := one_lt_mul_of_lt_of_le hs hs.le
  have h := tendsto_sub_integral_spin_mul_spin_square_anisotropic (fun _ ↦ β) (fun _ ↦ hβ)
    h1.ne' x y
  simpa only [hE, hF] using h

end TauCeti
