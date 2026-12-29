/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.SplitDifference
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingUniqueness
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.IsingEnergy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Probability.Gibbs.Ising.PlusState
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingPlusBoundary
import TauCeti.Probability.Gibbs.Ising.Magnetization
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The magnetization of the plus state is the derivative of the pressure

Let `p h` be the limit of `log Z(Λ, h) / |Λ|` for the nearest-neighbour Ising model on `ℤ^d` with
free boundary condition, along any Følner family of volumes. For `β ≥ 0` the magnetization `m` of
the plus state is a subgradient of `p` at every field and is right continuous in the field, so it is
the right derivative of `p`. By spin flip the minus state gives the left derivative. Hence `p` is
differentiable at `h` if and only if there is exactly one Gibbs measure at `h`.

The free and the plus boundary conditions have the same pressure. The subgradient inequality is
Jensen's inequality in finite volume with plus boundary condition, followed by two comparisons:
the finite-volume magnetizations decrease with the volume to those of the plus state, and far from
the boundary they are at most that of a fixed volume.

## Main results

* `TauCeti.IsPlusState.mul_integral_spin_le_pressure_sub`: `m (h' - h) ≤ p h' - p h`.
* `TauCeti.IsPlusState.hasDerivWithinAt_pressure_Ioi` and
  `TauCeti.IsMinusState.hasDerivWithinAt_pressure_Iio`: the one-sided derivatives of the pressure.
* `TauCeti.differentiableAt_isingPressure_iff_existsUnique`: differentiability and uniqueness.

## References

* J. L. Lebowitz, A. Martin-Löf, *On the uniqueness of the equilibrium state for Ising spin
  systems*, Comm. Math. Phys. 25 (1972), 276–282.
* S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press
  (2017), Proposition 3.29 and Theorem 3.34.
-/

public section

open Filter Real Finset SimpleGraph MeasureTheory Function
open scoped Topology Pointwise

namespace TauCeti

variable {d : ℕ} {β h : ℝ}

/-- The nearest-neighbour graph induced on a finite volume. -/
local notation "𝔾[" Δ "]" =>
  (SimpleGraph.comap (Subtype.val : ↥Δ → Site d) (latticeGraph d))

/-- The number of neighbours of `v` outside `Δ`. -/
local notation "∂#[" Δ ", " v "]" =>
  (Finset.card (SimpleGraph.neighborFinset (latticeGraph d) v \ Δ))

/-- The energy with free boundary condition. -/
local notation "H⁰[" Δ ", " β ", " h "]" =>
  (SimpleGraph.isingEnergy 𝔾[Δ] (fun _ ↦ h) fun _ ↦ β)

/-- The energy with plus boundary condition. -/
local notation "H⁺[" Δ ", " β ", " h "]" =>
  (SimpleGraph.isingEnergy 𝔾[Δ] (fun v ↦ h + β * ∂#[Δ, Subtype.val v]) fun _ ↦ β)

/-- The logarithm of the partition function of an energy on spin configurations. -/
local notation "logZ[" H "]" => Real.log (∫ σ, Real.exp (H σ) ∂Measure.count)

/-- The magnetization at `x` of the volume `Δ` with plus boundary condition. -/
local notation "M[" Δ ", " β ", " h ", " x "]" =>
  (∫ ω : IsingConfig d, spin ω.val x ∂isingKernel d β h Δ (plusConfig d))

private lemma abs_spin_le_one (ω : Site d → Bool) (x : Site d) : |spin ω x| ≤ 1 := by
  rw [spin_def]
  cases ω x <;> simp

private lemma abs_integral_spin_le_one (μ : Measure (IsingConfig d)) [IsProbabilityMeasure μ]
    (x : Site d) : |∫ ω, spin ω.val x ∂μ| ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (Eventually.of_forall fun ω : IsingConfig d ↦
      (Real.norm_eq_abs _).trans_le (abs_spin_le_one ω.val x))
  simpa using this

private lemma antitone_spin_val (x : Site d) :
    Antitone fun ω : IsingConfig d ↦ spin ω.val x :=
  (antitone_spin x).comp_monotone fun _ _ h ↦ Subtype.coe_le_coe.2 h

/-- The finite-volume magnetization is that of the Ising model on the induced graph with plus
boundary field. -/
private lemma integral_spin_isingKernel_plus {Δ : Finset (Site d)} {x : Site d} (hx : x ∈ Δ) :
    M[Δ, β, h, x] = ∫ σ, ((σ ⟨x, hx⟩ : ℤ) : ℝ) ∂Measure.count.tilted H⁺[Δ, β, h] := by
  classical
  rw [integral_isingKernel, plusConfig_val]
  refine (integral_gibbsDistribution_isingPotential_bot Δ fun ω ↦ spin ω x).trans
    (integral_congr_ae (Eventually.of_forall fun σ ↦ ?_))
  change spin (updateFinset ⊥ Δ fun v ↦ decide (σ v = -1)) x = _
  rw [spin_def, updateFinset_def]
  beta_reduce
  rw [dite_eq_left hx]
  rcases Int.units_eq_one_or (σ ⟨x, hx⟩) with h | h <;> simp [h, show (1 : ℤˣ) ≠ -1 by decide]

private lemma continuous_integral_spin_isingKernel_plus {Δ : Finset (Site d)} {x : Site d}
    (hx : x ∈ Δ) : Continuous fun h ↦ M[Δ, β, h, x] := by
  classical
  simp_rw [integral_spin_isingKernel_plus hx, integral_tilted, integral_count, smul_eq_mul]
  have hc (σ : Δ → ℤˣ) : Continuous fun h ↦ exp (H⁺[Δ, β, h] σ) := by
    simp_rw [isingEnergy_apply]
    fun_prop
  refine continuous_finsetSum _ fun σ _ ↦ ((hc σ).div ?_ fun h ↦ ?_).mul continuous_const
  · exact continuous_finsetSum _ fun τ _ ↦ hc τ
  · exact (sum_pos (fun τ _ ↦ exp_pos _) univ_nonempty).ne'

/-- **Jensen's inequality for the plus boundary condition**: the finite-volume magnetization is a
subgradient of `log Z`. -/
private lemma mul_sum_integral_spin_le_logZ_sub (Δ : Finset (Site d)) (h h' : ℝ) :
    (h' - h) * ∑ x ∈ Δ, M[Δ, β, h, x] ≤ logZ[H⁺[Δ, β, h']] - logZ[H⁺[Δ, β, h]] := by
  classical
  have hadd (σ : Δ → ℤˣ) :
      H⁺[Δ, β, h'] σ = H⁺[Δ, β, h] σ + (h' - h) * ∑ v, ((σ v : ℤ) : ℝ) := by
    simp only [isingEnergy_apply, add_mul, sum_add_distrib, ← mul_sum]
    ring
  have key := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp
    (μ := Measure.count) (e := H⁺[Δ, β, h]) (a := fun σ ↦ (h' - h) * ∑ v, ((σ v : ℤ) : ℝ))
    Integrable.of_finite Integrable.of_finite Integrable.of_finite
  simp only [← hadd] at key
  refine le_of_eq_of_le ?_ key
  rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite,
    ← sum_attach Δ, ← univ_eq_attach]
  exact congrArg _ (sum_congr rfl fun v _ ↦ integral_spin_isingKernel_plus v.property)

/-- The free and the plus boundary conditions differ by at most the number of bonds leaving the
volume. -/
private lemma abs_logZ_plus_sub_free_le (Δ : Finset (Site d)) :
    |logZ[H⁺[Δ, β, h]] - logZ[H⁰[Δ, β, h]]| ≤ |β| * ∑ v ∈ Δ, (∂#[Δ, v] : ℝ) := by
  classical
  set a : (Δ → ℤˣ) → ℝ := fun σ ↦ ∑ v, β * ∂#[Δ, v.val] * ((σ v : ℤ) : ℝ) with ha
  have hadd (σ : Δ → ℤˣ) : H⁺[Δ, β, h] σ = H⁰[Δ, β, h] σ + a σ := by
    simp only [ha, isingEnergy_apply, add_mul, sum_add_distrib]
    ring
  have hbd (σ : Δ → ℤˣ) : |a σ| ≤ |β| * ∑ v ∈ Δ, (∂#[Δ, v] : ℝ) := by
    rw [← sum_attach Δ, ← univ_eq_attach, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ ↦ ?_)
    rcases Int.units_eq_one_or (σ v) with h | h <;> simp [h, abs_mul]
  have hmean (e : (Δ → ℤˣ) → ℝ) :
      |∫ σ, a σ ∂Measure.count.tilted e| ≤ |β| * ∑ v ∈ Δ, (∂#[Δ, v] : ℝ) := by
    have := isProbabilityMeasure_tilted (μ := Measure.count) (f := e) Integrable.of_finite
    have := norm_integral_le_of_norm_le_const (μ := Measure.count.tilted e)
      (Eventually.of_forall fun σ ↦ (Real.norm_eq_abs _).trans_le (hbd σ))
    simpa using this
  have h1 := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp
    (μ := Measure.count) (e := H⁰[Δ, β, h]) (a := a) Integrable.of_finite Integrable.of_finite
    Integrable.of_finite
  have h2 := integral_tilted_le_log_integral_exp_add_sub_log_integral_exp
    (μ := Measure.count) (e := H⁺[Δ, β, h]) (a := -a) Integrable.of_finite Integrable.of_finite
    Integrable.of_finite
  simp only [← hadd, Pi.neg_apply, integral_neg] at h1 h2
  rw [show (fun σ ↦ exp (H⁺[Δ, β, h] σ + -a σ)) = fun σ ↦ exp (H⁰[Δ, β, h] σ) from
    funext fun σ ↦ by rw [hadd, add_neg_cancel_right]] at h2
  have m1 := abs_le.1 (hmean H⁰[Δ, β, h])
  have m2 := abs_le.1 (hmean H⁺[Δ, β, h])
  exact abs_le.2 ⟨by linarith [m1.1], by linarith [m2.2]⟩

/-- The number of bonds leaving `Δ`, counted by directions. -/
private lemma sum_card_neighbors_sdiff_le (Δ : Finset (Site d)) :
    ∑ v ∈ Δ, ∂#[Δ, v] ≤
      ∑ a ∈ (latticeGraph d).neighborFinset 0, #{x ∈ Δ | x + a ∉ Δ} := by
  have hN (v : Site d) : (latticeGraph d).neighborFinset v =
      ((latticeGraph d).neighborFinset 0).image (v + ·) := by
    ext w
    simp only [mem_image, mem_neighborFinset]
    have hadj (a : Site d) : (latticeGraph d).Adj v (v + a) ↔ (latticeGraph d).Adj 0 a := by
      simp [latticeGraph_adj]
    refine ⟨fun hw ↦ ⟨w - v, ?_, add_sub_cancel _ _⟩, fun ⟨a, ha, haw⟩ ↦ haw ▸ (hadj a).2 ha⟩
    rwa [← hadj, add_sub_cancel]
  calc ∑ v ∈ Δ, ∂#[Δ, v]
      ≤ ∑ v ∈ Δ, #{a ∈ (latticeGraph d).neighborFinset 0 | v + a ∉ Δ} :=
        sum_le_sum fun v _ ↦ by
          rw [hN v]
          exact (card_le_card fun w hw ↦ by
            obtain ⟨hw, hwΔ⟩ := mem_sdiff.1 hw
            obtain ⟨a, ha, rfl⟩ := mem_image.1 hw
            exact mem_image_of_mem _ (mem_filter.2 ⟨ha, hwΔ⟩)).trans card_image_le
    _ = ∑ a ∈ (latticeGraph d).neighborFinset 0, #{x ∈ Δ | x + a ∉ Δ} := by
      simp only [card_filter]
      exact sum_comm

/-- A plus-state magnetization is at most every finite-volume magnetization. -/
private lemma integral_spin_le_isingKernel_plus (hβ : 0 ≤ β) {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) {Δ : Finset (Site d)} (x : Site d) :
    ∫ ω, spin ω.val x ∂μ ≤ M[Δ, β, h, x] := by
  obtain ⟨Λ, hΛ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  refine le_of_tendsto (hμ.tendsto_integral_spin hΛ x) ?_
  filter_upwards [hΛ.eventually_ge_atTop Δ] with n hn
  have := isingKernel_plus_antitone (d := d) hβ h hn (antitone_spin_val x)
  rwa [integral_isingKernel (Λ n), plusConfig_val] at this

/-- The magnetization of the plus state is the same at every site. -/
private lemma integral_spin_eq_zero_site {μ : Measure (IsingConfig d)}
    (hμ : IsPlusState d β h μ) (x : Site d) :
    ∫ ω, spin ω.val x ∂μ = ∫ ω, spin ω.val 0 ∂μ := by
  have := hμ.isProbabilityMeasure
  have hmap : (μ.map (translate x)).real (plusOn {0}) = μ.real (plusOn {x}) := by
    rw [map_measureReal_apply (measurable_translate x) (measurableSet_plusOn _)]
    congr 1
    ext ω
    simp [mem_plusOn, translate_apply]
  rw [hμ.map_translate] at hmap
  rw [Measure.integral_spin_eq_two_mul_measureReal_plusOn_sub_one,
    Measure.integral_spin_eq_two_mul_measureReal_plusOn_sub_one, ← hmap]

/-- Translating the volume and the site together does not change the magnetization. -/
private lemma integral_spin_isingKernel_plus_translate (B : Finset (Site d)) (x : Site d) :
    M[Multiplicative.ofAdd x • B, β, h, x] = M[B, β, h, 0] := by
  have hmap := isingKernel_map_smul (β := β) (h := h) (Multiplicative.ofAdd x) B (plusConfig d)
  rw [smul_plusConfig] at hmap
  rw [← hmap, integral_map (measurable_const_smul _).aemeasurable]
  · refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have h0 : (Multiplicative.ofAdd x • ω).val x = ω.val 0 :=
      (Subshift.smul_apply ..).trans (congrArg ω.val (neg_add_cancel x))
    simp only [spin_def, h0]
  · simp only [spin_eq_indicator_plusOn _ x]
    exact (((measurable_const.indicator (measurableSet_plusOn _)).const_mul 2).sub_const
      1).aestronglyMeasurable

/-- The total magnetization of a large volume is at most that of a fixed volume per site, up to
the sites near the boundary. -/
private lemma sum_integral_spin_isingKernel_plus_le (hβ : 0 ≤ β) (B Δ : Finset (Site d)) :
    ∑ x ∈ Δ, M[Δ, β, h, x] ≤
      #Δ * M[B, β, h, 0] + 2 * ∑ b ∈ B, (#{x ∈ Δ | x + b ∉ Δ} : ℝ) := by
  have hbad : (#{x ∈ Δ | ∃ b ∈ B, x + b ∉ Δ} : ℝ) ≤ ∑ b ∈ B, (#{x ∈ Δ | x + b ∉ Δ} : ℝ) := by
    refine mod_cast (card_le_card fun x hx ↦ ?_).trans card_biUnion_le
    obtain ⟨hx, b, hb, hxb⟩ := mem_filter.1 hx
    exact mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨hx, hxb⟩⟩
  have hterm (x : Site d) (hx : x ∈ Δ) : M[Δ, β, h, x] ≤
      M[B, β, h, 0] + 2 * if ∃ b ∈ B, x + b ∉ Δ then 1 else 0 := by
    split_ifs with hb
    · have h1 := abs_le.1 (abs_integral_spin_le_one (isingKernel d β h Δ (plusConfig d)) x)
      have h2 := abs_le.1 (abs_integral_spin_le_one (isingKernel d β h B (plusConfig d)) 0)
      linarith [h1.2, h2.1]
    push Not at hb
    have hsub : Multiplicative.ofAdd x • B ⊆ Δ := fun y hy ↦ by
      obtain ⟨b, hbB, rfl⟩ := mem_smul_finset.1 hy
      exact hb b hbB
    rw [mul_zero, add_zero, ← integral_spin_isingKernel_plus_translate B x]
    exact isingKernel_plus_antitone hβ h hsub (antitone_spin_val x)
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_boole]
  gcongr

section Pressure

variable {α : Type*} {l : Filter α} {Λ : α → Finset (Site d)} {p : ℝ → ℝ}

/-- The plus boundary condition has the same pressure as the free one. -/
private lemma tendsto_logZ_plus_div
    (hF : ∀ a : Site d, Tendsto (fun n ↦ (#{x ∈ Λ n | x + a ∉ Λ n} : ℝ) / #(Λ n)) l (𝓝 0))
    (hp : ∀ h, Tendsto (fun n ↦ logZ[H⁰[Λ n, β, h]] / #(Λ n)) l (𝓝 (p h))) (h : ℝ) :
    Tendsto (fun n ↦ logZ[H⁺[Λ n, β, h]] / #(Λ n)) l (𝓝 (p h)) := by
  have hbd : Tendsto (fun n ↦ |β| * ∑ a ∈ (latticeGraph d).neighborFinset 0,
      (#{x ∈ Λ n | x + a ∉ Λ n} : ℝ) / #(Λ n)) l (𝓝 0) := by
    simpa using (tendsto_finsetSum _ fun a _ ↦ hF a).const_mul |β|
  have hdiff : Tendsto (fun n ↦ logZ[H⁺[Λ n, β, h]] / #(Λ n) -
      logZ[H⁰[Λ n, β, h]] / #(Λ n)) l (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hbd
    rw [Real.norm_eq_abs, ← sub_div, abs_div, Nat.abs_cast, ← sum_div, ← mul_div_assoc]
    gcongr
    refine (abs_logZ_plus_sub_free_le (Λ n)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg β))
    exact mod_cast sum_card_neighbors_sdiff_le (Λ n)
  simpa using hdiff.add (hp h)

variable [l.NeBot]

/-- **The magnetization of the plus state is a subgradient of the pressure.** Here `p` is the
pressure with free boundary condition along a Følner family of volumes. -/
theorem IsPlusState.mul_integral_spin_le_pressure_sub (hβ : 0 ≤ β)
    {μ : Measure (IsingConfig d)} (hμ : IsPlusState d β h μ) (hne : ∀ᶠ n in l, (Λ n).Nonempty)
    (hF : ∀ a : Site d, Tendsto (fun n ↦ (#{x ∈ Λ n | x + a ∉ Λ n} : ℝ) / #(Λ n)) l (𝓝 0))
    (hp : ∀ h, Tendsto (fun n ↦ logZ[H⁰[Λ n, β, h]] / #(Λ n)) l (𝓝 (p h))) (h' : ℝ) :
    (h' - h) * ∫ ω, spin ω.val 0 ∂μ ≤ p h' - p h := by
  have hlim := (tendsto_logZ_plus_div hF hp h').sub (tendsto_logZ_plus_div hF hp h)
  have hcard : ∀ᶠ n in l, (0 : ℝ) < #(Λ n) := hne.mono fun n hn ↦ mod_cast card_pos.2 hn
  rcases le_total h h' with hh | hh
  · refine ge_of_tendsto hlim (hcard.mono fun n hn ↦ ?_)
    rw [← sub_div, le_div_iff₀ hn]
    refine le_trans ?_ (mul_sum_integral_spin_le_logZ_sub (Λ n) h h')
    rw [mul_assoc, mul_comm _ (#(Λ n) : ℝ), ← nsmul_eq_mul (#(Λ n))]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hh)
    refine card_nsmul_le_sum _ _ _ fun x _ ↦ ?_
    exact (integral_spin_eq_zero_site hμ x).ge.trans (integral_spin_le_isingKernel_plus hβ hμ x)
  have hB (B : Finset (Site d)) : (h' - h) * M[B, β, h, 0] ≤ p h' - p h := by
    have herr : Tendsto (fun n ↦ (h' - h) * (M[B, β, h, 0] +
        2 * ∑ b ∈ B, (#{x ∈ Λ n | x + b ∉ Λ n} : ℝ) / #(Λ n))) l
        (𝓝 ((h' - h) * M[B, β, h, 0])) := by
      simpa using (((tendsto_finsetSum _ fun b _ ↦ hF b).const_mul 2).const_add
        M[B, β, h, 0]).const_mul (h' - h)
    refine le_of_tendsto_of_tendsto herr hlim (hcard.mono fun n hn ↦ ?_)
    dsimp only
    rw [← sub_div, le_div_iff₀ hn]
    refine le_trans ?_ (mul_sum_integral_spin_le_logZ_sub (Λ n) h h')
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonpos_left
      (sum_integral_spin_isingKernel_plus_le hβ B (Λ n)) (sub_nonpos.2 hh))
    rw [← sum_div]
    field_simp
  obtain ⟨Δ, hΔ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
  refine le_of_tendsto' ((hμ.tendsto_integral_spin hΔ 0).const_mul (h' - h)) fun n ↦ ?_
  have := hB (Δ n)
  rwa [integral_isingKernel, plusConfig_val] at this

/-- **The right derivative of the pressure is the magnetization of the plus state.** -/
theorem IsPlusState.hasDerivWithinAt_pressure_Ioi (hβ : 0 ≤ β)
    {μ : ℝ → Measure (IsingConfig d)} (hμ : ∀ h, IsPlusState d β h (μ h))
    (hne : ∀ᶠ n in l, (Λ n).Nonempty)
    (hF : ∀ a : Site d, Tendsto (fun n ↦ (#{x ∈ Λ n | x + a ∉ Λ n} : ℝ) / #(Λ n)) l (𝓝 0))
    (hp : ∀ h, Tendsto (fun n ↦ logZ[H⁰[Λ n, β, h]] / #(Λ n)) l (𝓝 (p h))) (h : ℝ) :
    HasDerivWithinAt p (∫ ω, spin ω.val 0 ∂μ h) (Set.Ioi h) h := by
  set m : ℝ → ℝ := fun h ↦ ∫ ω, spin ω.val 0 ∂μ h with hm
  have hsub (a b : ℝ) : (b - a) * m a ≤ p b - p a :=
    (hμ a).mul_integral_spin_le_pressure_sub hβ hne hF hp b
  have hmono (a b : ℝ) (hab : a < b) : m a ≤ m b :=
    le_of_mul_le_mul_left (by linarith [hsub a b, hsub b a]) (sub_pos.2 hab)
  have hright : Tendsto m (𝓝[>] h) (𝓝 (m h)) := by
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with b hb using hc.trans_le (hmono h b hb)
    obtain ⟨Δ, hΔ⟩ := exists_seq_tendsto (atTop : Filter (Finset (Site d)))
    obtain ⟨n, hn, h0⟩ := (((hμ h).tendsto_integral_spin hΔ 0).eventually (Iio_mem_nhds hc)
      |>.and (hΔ.eventually_ge_atTop {0})).exists
    rw [show (∫ x, spin x 0 ∂(isingPotential d β h).gibbsDistribution (Δ n) ⊥) =
      M[Δ n, β, h, 0] by rw [integral_isingKernel, plusConfig_val]] at hn
    have hcont := (continuous_integral_spin_isingKernel_plus (β := β)
      (singleton_subset_iff.1 h0)).tendsto h
    filter_upwards [(hcont.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hn)] with b hb
    exact (integral_spin_le_isingKernel_plus hβ (hμ b) 0).trans_lt hb
  rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with b (hb : h < b) <;> rw [slope_def_field]
  · rw [le_div_iff₀ (sub_pos.2 hb), mul_comm]
    exact hsub h b
  · rw [div_le_iff₀ (sub_pos.2 hb)]
    linarith [hsub b h]

/-- The pressure is even in the field. -/
theorem isingPressure_neg
    (hp : ∀ h, Tendsto (fun n ↦ logZ[H⁰[Λ n, β, h]] / #(Λ n)) l (𝓝 (p h))) (h : ℝ) :
    p (-h) = p h := by
  classical
  have hZ (Δ : Finset (Site d)) : logZ[H⁰[Δ, β, -h]] = logZ[H⁰[Δ, β, h]] := by
    have hH (σ : Δ → ℤˣ) : H⁰[Δ, β, -h] σ = H⁰[Δ, β, h] (-σ) := by
      simp only [isingEnergy_apply, Pi.neg_apply, Units.val_neg, Int.cast_neg, neg_mul, mul_neg]
      refine congrArg _ (sum_congr rfl fun e _ ↦ ?_)
      induction e using Sym2.ind with
      | _ x y => simp
    simp_rw [hH, integral_count]
    exact congrArg _ (Equiv.sum_comp (Equiv.neg _) fun σ ↦ exp (H⁰[Δ, β, h] σ))
  exact tendsto_nhds_unique ((hp (-h)).congr fun n ↦ by rw [hZ]) (hp h)

/-- **The left derivative of the pressure is the magnetization of the minus state.** -/
theorem IsMinusState.hasDerivWithinAt_pressure_Iio (hβ : 0 ≤ β)
    {μ : ℝ → Measure (IsingConfig d)} (hμ : ∀ h, IsMinusState d β h (μ h))
    (hne : ∀ᶠ n in l, (Λ n).Nonempty)
    (hF : ∀ a : Site d, Tendsto (fun n ↦ (#{x ∈ Λ n | x + a ∉ Λ n} : ℝ) / #(Λ n)) l (𝓝 0))
    (hp : ∀ h, Tendsto (fun n ↦ logZ[H⁰[Λ n, β, h]] / #(Λ n)) l (𝓝 (p h))) (h : ℝ) :
    HasDerivWithinAt p (∫ ω, spin ω.val 0 ∂μ h) (Set.Iio h) h := by
  have hplus (x : ℝ) : IsPlusState d β x ((μ (-x)).map spinFlip) := by
    simpa using (hμ (-x)).isPlusState_map_spinFlip
  have hflip : ∫ ω, spin ω.val 0 ∂(μ h).map spinFlip = -∫ ω, spin ω.val 0 ∂μ h := by
    rw [integral_map measurable_spinFlip.aemeasurable]
    · rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [spin_def, spinFlip_apply]
      cases ω.val 0 <;> simp
    · simp only [spin_eq_indicator_plusOn _ (0 : Site d)]
      exact (((measurable_const.indicator (measurableSet_plusOn _)).const_mul 2).sub_const
        1).aestronglyMeasurable
  have h1 := IsPlusState.hasDerivWithinAt_pressure_Ioi hβ hplus hne hF hp (-h)
  rw [neg_neg, hflip] at h1
  have h2 := h1.comp h (hasDerivAt_neg h).hasDerivWithinAt (s := Set.Iio h)
    fun x (hx : x < h) ↦ neg_lt_neg hx
  rw [neg_mul_neg, mul_one] at h2
  exact h2.congr (fun x _ ↦ (isingPressure_neg hp x).symm) (isingPressure_neg hp h).symm

/-- **The pressure is differentiable exactly where the Gibbs measure is unique.** -/
theorem differentiableAt_isingPressure_iff_existsUnique (hβ : 0 ≤ β)
    (hne : ∀ᶠ n in l, (Λ n).Nonempty)
    (hF : ∀ a : Site d, Tendsto (fun n ↦ (#{x ∈ Λ n | x + a ∉ Λ n} : ℝ) / #(Λ n)) l (𝓝 0))
    (hp : ∀ h, Tendsto (fun n ↦ logZ[H⁰[Λ n, β, h]] / #(Λ n)) l (𝓝 (p h))) (h : ℝ) :
    DifferentiableAt ℝ p h ↔ ∃! ν, IsIsingGibbs d β h ν := by
  have hex (x : ℝ) : ∃ μ, IsPlusState d β x μ :=
    (exists_isPlusState hβ x).imp fun _ h ↦ h.1
  choose μp hμp using hex
  choose μm hμm using fun x ↦ exists_isMinusState (d := d) hβ x
  have := (hμp h).isProbabilityMeasure
  have := (hμm h).isProbabilityMeasure
  have hr := IsPlusState.hasDerivWithinAt_pressure_Ioi hβ hμp hne hF hp h
  have hl := IsMinusState.hasDerivWithinAt_pressure_Iio hβ hμm hne hF hp h
  have hiff : (∃! ν, IsIsingGibbs d β h ν) ↔
      ∫ ω, spin ω.val 0 ∂μp h = ∫ ω, spin ω.val 0 ∂μm h := by
    refine (existsUnique_isIsingGibbs_iff hβ (hμp h) (hμm h)).trans
      (((hμp h).eq_iff_measure_plusOn_eq hβ (hμm h)).trans ?_)
    rw [← measureReal_eq_measureReal_iff,
      Measure.integral_spin_eq_two_mul_measureReal_plusOn_sub_one,
      Measure.integral_spin_eq_two_mul_measureReal_plusOn_sub_one]
    constructor <;> intro h <;> linarith
  rw [hiff]
  refine ⟨fun hd ↦ ?_, fun heq ↦ ?_⟩
  · exact ((uniqueDiffWithinAt_Ioi h).eq_deriv _ hr hd.hasDerivAt.hasDerivWithinAt).trans
      ((uniqueDiffWithinAt_Iio h).eq_deriv _ hl hd.hasDerivAt.hasDerivWithinAt).symm
  rw [← heq] at hl
  exact (((hasDerivWithinAt_Iio_iff_Iic.1 hl).union (hasDerivWithinAt_Ioi_iff_Ici.1 hr)).hasDerivAt
    (by simp)).differentiableAt

end Pressure

end TauCeti
