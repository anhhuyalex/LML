/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingBoxFreePlus
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingOnsager
import Mathlib.Analysis.Calculus.ParametricIntegral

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

/-- The box of radius `n` around the origin of the plane. -/
local notation "Λ[" n "]" =>
  (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-((n : ℕ) : ℤ)) ((n : ℕ) : ℤ))

/-- The square of side `n` with a corner at the origin. -/
local notation "C[" n "]" =>
  (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ))

/-- Onsager's pressure of the square lattice. -/
local notation "𝔭" =>
  (fun b : ℝ ↦ log 2 + (∫ k₁ in -π..π, ∫ k₂ in -π..π,
    log (cosh (2 * b) ^ 2 - sinh (2 * b) * (cos k₁ + cos k₂))) / (8 * π ^ 2))

private lemma tendsto_pressure_cube (b : ℝ) :
    Tendsto (fun n : ℕ ↦ log (∫ σ, exp (((latticeGraph 2).comap
        (Subtype.val : C[n] → Site 2)).isingEnergy (fun _ ↦ 0) (fun _ ↦ b) σ) ∂Measure.count) /
      #(C[n])) atTop (𝓝 (𝔭 b)) := by
  have hlim : Tendsto (fun n : ℕ ↦ fun _ : Fin 2 ↦ n) atTop atTop :=
    tendsto_atTop_atTop.2 fun c ↦ ⟨univ.sup c, fun n hn i ↦ (le_sup (mem_univ i)).trans hn⟩
  refine ((Ising.tendsto_log_sum_exp_square_div_isotropic b).comp hlim).congr fun n ↦ ?_
  have hcard : (#(C[n]) : ℝ) = ∏ _i : Fin 2, (n : ℝ) := by
    simp [Fintype.card_piFinset]
  rw [Function.comp_apply, hcard, ← sum_exp_nearestNeighbour_eq (C[n]) b 0]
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
  exact tendsto_sub_integral_spin_mul_spin_box_of_differentiableAt (p := 𝔭) hβ
    (fun b _ ↦ tendsto_pressure_cube b) (differentiableAt_pressure hs) x y

end TauCeti
