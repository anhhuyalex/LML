/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingFreePlus
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingOnsager
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingUniquenessField
import Mathlib.Analysis.Calculus.ParametricIntegral
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units

/-!
# Free and plus correlations of the square lattice agree below the critical temperature

Onsager's formula shows that the free pressure of the square lattice is differentiable where
`sinh 2β > 1`. By Lebowitz's theorem the free and the plus boundary conditions then give the same
pair correlations.

## Main results

* `TauCeti.tendsto_sub_integral_spin_mul_spin_square`.

## References

* L. Onsager, *Crystal statistics. I*, Phys. Rev. 65 (1944), 117-149.
* J. L. Lebowitz, *Coexistence of phases in Ising ferromagnets*, J. Stat. Phys. 16 (1977),
  463-476.
-/

public section

open Filter Real Finset SimpleGraph MeasureTheory Function TauCeti.LatticeFieldTheory
open scoped Topology

namespace TauCeti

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
  rw [integral_count, integral_count]
  refine (Fintype.sum_equiv (φ.toEquiv.arrowCongr (Equiv.refl ℤˣ)) _ _ fun σ ↦ ?_)
  refine congrArg exp ?_
  rw [isingEnergy_iso _ φ]
  have h1 : (fun w ↦ (φ.toEquiv.arrowCongr (Equiv.refl ℤˣ)) σ (φ w)) = σ :=
    funext fun w ↦ congrArg σ (φ.symm_apply_apply w)
  rw [h1]

/-- The box of radius `n` around the origin of the plane. -/
local notation "Λ[" n "]" =>
  (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-((n : ℕ) : ℤ)) ((n : ℕ) : ℤ))

/-- The square of side `2 n + 1` with a corner at the origin. -/
local notation "C[" n "]" =>
  (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Ico (0 : ℤ) ((2 * (n : ℕ) + 1 : ℕ) : ℤ))

private lemma box_eq_map (n : ℕ) : Λ[n] = C[n].map (addRightEmbedding fun _ ↦ -(n : ℤ)) := by
  ext y
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_map, Finset.mem_Ico,
    addRightEmbedding_apply]
  refine ⟨fun h ↦ ⟨fun i ↦ y i + n, fun i ↦ ?_, funext fun i ↦ by simp⟩, fun ⟨x, hx, hxy⟩ i ↦ ?_⟩
  · have := h i
    push_cast
    omega
  · have := hx i
    push_cast at this
    rw [← hxy, Pi.add_apply]
    omega

/-- Onsager's pressure of the square lattice. -/
local notation "𝔭" =>
  (fun b : ℝ ↦ log 2 + (∫ k₁ in -π..π, ∫ k₂ in -π..π,
    log (cosh (2 * b) ^ 2 - sinh (2 * b) * (cos k₁ + cos k₂))) / (8 * π ^ 2))

private lemma tendsto_pressure_box (b : ℝ) :
    Tendsto (fun n : ℕ ↦ log (∫ σ, exp (((latticeGraph 2).comap
        (Subtype.val : Λ[n] → Site 2)).isingEnergy (fun _ ↦ 0) (fun _ ↦ b) σ) ∂Measure.count) /
      #(Λ[n])) atTop (𝓝 (𝔭 b)) := by
  have hlim : Tendsto (fun n : ℕ ↦ fun _ : Fin 2 ↦ 2 * n + 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun c ↦ ⟨univ.sup c, fun n hn i ↦ by
      have := (le_sup (f := c) (mem_univ i)).trans hn
      change c i ≤ 2 * n + 1
      omega⟩
  refine ((Ising.tendsto_log_sum_exp_square_div_isotropic b).comp hlim).congr fun n ↦ ?_
  have hcard : (#(C[n]) : ℝ) = ∏ _i : Fin 2, ((2 * n + 1 : ℕ) : ℝ) := by
    simp [Fintype.card_piFinset, show (2 * (n : ℤ) + 1).toNat = 2 * n + 1 by omega]
  have hZ := sum_exp_nearestNeighbour_eq (C[n]) b 0
  rw [integral_exp_isingEnergy_map_addRight (C[n]) (fun _ ↦ -(n : ℤ)), ← box_eq_map] at hZ
  have hc : #(Λ[n]) = #(C[n]) := by rw [box_eq_map, card_map]
  rw [Function.comp_apply, hc, hcard, ← hZ]
  congr 2
  refine sum_congr rfl fun s _ ↦ congrArg exp ?_
  rw [zero_mul, add_zero, hamiltonian_def, neg_neg]

private lemma differentiableAt_pressure {β : ℝ} (hβ : 1 < sinh (2 * β)) :
    DifferentiableAt ℝ 𝔭 β := by
  set u : Set ℝ := {b | 1 < sinh (2 * b)}
  have huo : IsOpen u := isOpen_lt continuous_const (by fun_prop)
  set g : ℝ → ℝ × ℝ → ℝ := fun b a ↦ cosh (2 * b) ^ 2 - sinh (2 * b) * (cos a.1 + cos a.2)
    with hg
  have hpos : ∀ b ∈ u, ∀ a, 0 < g b a := fun b hb a ↦ by
    have h1 : cos a.1 + cos a.2 ≤ 2 := by linarith [cos_le_one a.1, cos_le_one a.2]
    have h2 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hb.le)
    have h3 := pow_pos (sub_pos.2 (show 1 < sinh (2 * b) from hb)) 2
    have h4 := cosh_sq (2 * b)
    simp only [hg]
    nlinarith
  set k : Set (ℝ × ℝ) := Set.Icc (-π) π ×ˢ Set.Icc (-π) π with hk
  set s : Set (ℝ × ℝ) := Set.Ioc (-π) π ×ˢ Set.Ioc (-π) π with hs
  set g' : ℝ → ℝ × ℝ → ℝ := fun b a ↦ (2 * cosh (2 * b) * (sinh (2 * b) * 2) -
    cosh (2 * b) * 2 * (cos a.1 + cos a.2)) / g b a with hg'
  have hderiv : ∀ b ∈ u, ∀ a, HasDerivAt (fun b ↦ log (g b a)) (g' b a) b := fun b hb a ↦ by
    have h2 : HasDerivAt (fun b : ℝ ↦ 2 * b) 2 b := by
      simpa using (hasDerivAt_id b).const_mul 2
    have h := ((h2.cosh.pow 2).sub (h2.sinh.mul_const (cos a.1 + cos a.2))).log (hpos b hb a).ne'
    simpa [hg', hg] using h
  have hgc : Continuous fun x : ℝ × ℝ × ℝ ↦ g x.1 x.2 := by
    simp only [hg]
    fun_prop
  have hdiff := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume.prod volume)
    (F := fun b a ↦ log (g b a)) (u := u) (k := k) (s := s) (x₀ := β) (𝕜 := ℝ)
    (huo.mem_nhds hβ) (isCompact_Icc.prod isCompact_Icc) (measurableSet_Ioc.prod measurableSet_Ioc)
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
  filter_upwards [huo.mem_nhds hβ] with b hb
  have hint : IntegrableOn (fun a ↦ log (g b a)) s (volume.prod volume) := by
    have hc : Continuous fun a ↦ log (g b a) :=
      (hgc.comp (continuous_const.prodMk continuous_id)).log fun a ↦ (hpos b hb a).ne'
    exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos])]
  exact congrArg (fun z ↦ log 2 + z / (8 * π ^ 2))
    (setIntegral_prod (fun a ↦ log (g b a)) hint).symm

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
  refine tendsto_sub_integral_spin_mul_spin_of_differentiableAt (p := 𝔭) hβ ?_ (fun a ↦ ?_)
    tendsto_pressure_box (differentiableAt_pressure hs) x y
  · refine tendsto_atTop_finset_of_monotone (fun r s h ↦ ?_)
      fun x ↦ ⟨∑ i, (x i).natAbs, Fintype.mem_piFinset.2 fun i ↦ ?_⟩
    · exact Fintype.piFinset_subset _ _ fun _ ↦ Finset.Icc_subset_Icc (by omega) (by omega)
    · have := single_le_sum (fun j _ ↦ Nat.zero_le (x j).natAbs) (mem_univ i)
      exact Finset.mem_Icc.2 (by omega)
  · have h2 : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ show n ≤ 2 * n + 1 by omega) tendsto_id
    refine ((tendsto_card_filter_add_notMem_div a).comp h2).congr fun n ↦ ?_
    have hcount : #{x ∈ Λ[n] | x + a ∉ Λ[n]} = #{x ∈ C[n] | x + a ∉ C[n]} := by
      rw [box_eq_map, filter_map, card_map]
      refine congrArg card (filter_congr fun x _ ↦ ?_)
      simp only [Function.comp_apply, addRightEmbedding_apply]
      rw [add_right_comm, ← addRightEmbedding_apply (fun _ : Fin 2 ↦ -(n : ℤ)) (x + a),
        Finset.mem_map']
    have hc : #(Λ[n]) = #(C[n]) := by rw [box_eq_map, card_map]
    rw [Function.comp_apply, hcount, hc]

end TauCeti
