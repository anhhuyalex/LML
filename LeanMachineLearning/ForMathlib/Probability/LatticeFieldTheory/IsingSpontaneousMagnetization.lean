/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Asymptotics.PowerSeriesTauberian
import LeanMachineLearning.ForMathlib.Analysis.Asymptotics.TailRatio
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpTilt
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingHighFieldSeries
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.FunctionTopology
import TauCeti.Analysis.Convex.Function.Topology
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The spontaneous magnetization and the high-field coefficients

Let the pressure of a ferromagnetic Ising model be given by its high-field series
`p h = c + log (2 cosh h) - ∑_{k ≥ 1} μ k w ^ k / (2 k)` with `w = 1 / cosh² h`. Its right
derivative at `h = 0`, the spontaneous magnetization `m`, is read off the coefficients:
`√n μ n → m / √π`, and the error made at `h = 0` by stopping the series at order `N` is
asymptotic to `m / √(π N)`. In particular the coefficients decay faster than `n ^ (-1/2)`
exactly when there is no spontaneous magnetization.

## Main results

* `Ising.exists_magnetization_asymptotics`: the statement for any non-increasing coefficients in
  `[0, 1]` whose pressure is convex.
* `Ising.exists_magnetization_asymptotics_of_tendsto`: coefficients of the limiting pressure of
  any convergent sequence of finite graphs.
* `Ising.exists_spontaneous_magnetization`: ferromagnets on `ℤ^ι` in every dimension.

## References

* Theorem `thm:magnetizationintro` of arXiv 2612.02396 (nearest neighbours, cubic lattice),
  formalized in <https://github.com/DavetheSlayer/3d-ising-formalization-evidence>. The argument
  here uses only that the coefficients are non-increasing and the pressure is convex.
* J. Karamata, J. Reine Angew. Math. 164 (1931), 27–39, for the Tauberian theorem.
-/

public section

open Filter Real Finset Set TauCeti TauCeti.LatticeFieldTheory
open scoped Topology

namespace Ising

/-- The series `∑_{k ≥ 1} aₖ wᵏ / (2 k)`. -/
local notation "S[" a ", " w "]" => ∑' k : ℕ, a (k + 1) * w ^ (k + 1) / (2 * (k + 1))

/-- The partition function in the field `h` of the graph with bonds `E` and couplings `J`. -/
local notation "Z[" E ", " J ", " h "]" => ∑ s : _ → ℤˣ, Real.exp
  (∑ e ∈ E, J e * Sym2.mul (Sym2.map (fun x ↦ ((s x : ℤ) : ℝ)) e) + h * ∑ x, ((s x : ℤ) : ℝ))

/-- A convex function on the line that is differentiable for `h > 0` with nonnegative derivative
there has a right derivative `m ≥ 0` at `0`, and `m` is the limit of the derivatives. -/
private lemma exists_tendsto_deriv_of_convexOn {p : ℝ → ℝ} (hp : ConvexOn ℝ univ p)
    (hd : ∀ h > 0, DifferentiableAt ℝ p h) (h0 : ∀ h > 0, 0 ≤ deriv p h) :
    ∃ m, 0 ≤ m ∧ Tendsto (deriv p) (𝓝[>] 0) (𝓝 m) ∧ HasDerivWithinAt p m (Ici 0) 0 := by
  have hmono : MonotoneOn (deriv p) (Ioi 0) :=
    (hp.subset (subset_univ _) (convex_Ioi 0)).monotoneOn_deriv hd
  have hbdd : BddBelow (deriv p '' Ioi 0) := ⟨0, forall_mem_image.2 h0⟩
  have hlim := hmono.tendsto_nhdsGT hbdd
  refine ⟨_, le_csInf (nonempty_Ioi.image _) (forall_mem_image.2 h0), hlim, ?_⟩
  exact hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
    (fun h hh ↦ (hd h hh).differentiableWithinAt)
    (hp.continuousOn isOpen_univ |>.continuousWithinAt (mem_univ _) |>.mono (subset_univ _))
    self_mem_nhdsWithin hlim

/-- If `tanh h (1 + ∑ₖ μₖ wᵏ)` tends to `m` as `h ↓ 0`, then `√(1 - w) ∑_{k ≥ 0} μₖ wᵏ → m` as
`w ↑ 1`. -/
private lemma tendsto_rpow_mul_tsum_of_magnetization {μ : ℕ → ℝ} (h0 : μ 0 = 1)
    (hμ : ∀ k, μ k ∈ Set.Icc (0 : ℝ) 1) {m : ℝ}
    (hm : Tendsto (fun h ↦ tanh h * (1 + ∑' k : ℕ, μ (k + 1) * (1 / cosh h ^ 2) ^ (k + 1)))
      (𝓝[>] 0) (𝓝 m)) :
    Tendsto (fun w ↦ (1 - w) ^ (1 / 2 : ℝ) * ∑' k, μ k * w ^ k) (𝓝[<] 1) (𝓝 m) := by
  have harg : Tendsto (fun w : ℝ ↦ artanh (√(1 - w))) (𝓝[<] 1) (𝓝[>] 0) := by
    have hsqrt : Tendsto (fun w : ℝ ↦ √(1 - w)) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw ↦
        sqrt_pos.2 (sub_pos.2 hw)⟩
      have : Continuous fun w : ℝ ↦ √(1 - w) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : ContinuousAt artanh 0 := by
        have : ContinuousAt (fun x : ℝ ↦ 1 / 2 * log ((1 + x) / (1 - x))) 0 :=
          continuousAt_const.mul <| ((continuousAt_const.add continuousAt_id).div
            (continuousAt_const.sub continuousAt_id) (by simp)).log (by simp)
        refine this.congr <| eventually_of_mem (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
          one_pos) fun x hx ↦ (artanh_eq_half_log hx).symm
      simpa [Function.comp_def] using hc.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hsqrt)
    · filter_upwards [hsqrt.eventually (Ioo_mem_nhdsGT one_pos)] with w hw
      exact artanh_pos hw
  refine (hm.comp harg).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (one_pos (α := ℝ))] with w hw
  have hw' : w ∈ Set.Ioc (0 : ℝ) 1 := ⟨hw.1, hw.2.le⟩
  have hs : √(1 - w) ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (sqrt_nonneg _), ?_⟩
    rw [sqrt_lt' one_pos]
    linarith [hw.1]
  have hsum : Summable fun k ↦ μ k * w ^ k :=
    (summable_geometric_of_lt_one hw.1.le hw.2).of_nonneg_of_le
      (fun k ↦ mul_nonneg (hμ k).1 (pow_nonneg hw.1.le k))
      fun k ↦ mul_le_of_le_one_left (pow_nonneg hw.1.le k) (hμ k).2
  simp only [Function.comp_apply, one_div_cosh_artanh_sq hw', tanh_artanh hs]
  rw [hsum.tsum_eq_zero_add, h0, pow_zero, mul_one, sqrt_eq_rpow]

/-- `√n μ n → m / √π` when `√(1 - w) ∑ₖ μₖ wᵏ → m` and `μ` is non-increasing. -/
private lemma tendsto_sqrt_mul_of_tendsto {μ : ℕ → ℝ} (hμ : ∀ k, μ k ∈ Set.Icc (0 : ℝ) 1)
    (hanti : Antitone μ) {m : ℝ}
    (hm : Tendsto (fun w ↦ (1 - w) ^ (1 / 2 : ℝ) * ∑' k, μ k * w ^ k) (𝓝[<] 1) (𝓝 m)) :
    Tendsto (fun n : ℕ ↦ √n * μ n) atTop (𝓝 (m / √π)) := by
  have hs (w : ℝ) (hw : w ∈ Set.Ico (0 : ℝ) 1) : Summable fun k ↦ μ k * w ^ k :=
    (summable_geometric_of_lt_one hw.1 hw.2).of_nonneg_of_le
      (fun k ↦ mul_nonneg (hμ k).1 (pow_nonneg hw.1 k))
      fun k ↦ mul_le_of_le_one_left (pow_nonneg hw.1 k) (hμ k).2
  have h1 := tendsto_sum_range_div_rpow_of_tendsto_one_sub_rpow_mul_tsum (fun k ↦ (hμ k).1)
    one_half_pos hs hm
  have h2 := tendsto_rpow_mul_of_antitone hanti one_half_pos h1
  have hG : Gamma (1 / 2 + 1) = √π / 2 := by
    rw [Gamma_add_one one_half_pos.ne', Gamma_one_half_eq]
    ring
  rw [hG, show (1 : ℝ) / 2 * (m / (√π / 2)) = m / √π by ring] at h2
  refine h2.congr fun n ↦ ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← sqrt_eq_rpow]

/-- **The spontaneous magnetization is the decay rate of the high-field coefficients.** Let
`μ k ∈ [0, 1]` be non-increasing with `μ 0 = 1`, and let
`p h = c + log (2 cosh h) - ∑_{k ≥ 1} μ k w ^ k / (2 k)`, `w = 1 / cosh² h`, be convex. Then `p`
has a right derivative `m ≥ 0` at `0`, the limit of `p'(h)` as `h ↓ 0`; `√n μ n → m / √π`; and
`√N` times the tail of order `> N` of the series at `h = 0` tends to `m / √π`. -/
theorem exists_magnetization_asymptotics {μ : ℕ → ℝ} (h0 : μ 0 = 1)
    (hμ : ∀ k, μ k ∈ Set.Icc (0 : ℝ) 1) (hanti : Antitone μ) (c : ℝ)
    (hconv : ConvexOn ℝ univ fun h ↦ c + log (2 * cosh h) - S[μ, 1 / cosh h ^ 2]) :
    ∃ m, 0 ≤ m ∧
      Tendsto (deriv fun h ↦ c + log (2 * cosh h) - S[μ, 1 / cosh h ^ 2]) (𝓝[>] 0) (𝓝 m) ∧
      HasDerivWithinAt (fun h ↦ c + log (2 * cosh h) - S[μ, 1 / cosh h ^ 2]) m (Ici 0) 0 ∧
      Tendsto (fun n : ℕ ↦ √n * μ n) atTop (𝓝 (m / √π)) ∧
      Tendsto (fun N : ℕ ↦ √N * ∑' k : ℕ, μ (k + N + 1) / (2 * ((k + N : ℕ) + 1))) atTop
        (𝓝 (m / √π)) := by
  have hder (h : ℝ) (hh : 0 < h) := hasDerivAt_highField_pressure hμ c hh.ne'
  obtain ⟨m, hm0, hlim, hright⟩ := exists_tendsto_deriv_of_convexOn hconv
    (fun h hh ↦ (hder h hh).differentiableAt) fun h hh ↦ by
      rw [(hder h hh).deriv]
      rw [tanh_eq_sinh_div_cosh]
      refine mul_nonneg (div_nonneg (sinh_pos_iff.2 hh).le (cosh_pos h).le)
        (add_nonneg zero_le_one (tsum_nonneg fun k ↦ ?_))
      exact mul_nonneg (hμ _).1 (by positivity)
  have hcoef := tendsto_sqrt_mul_of_tendsto hμ hanti <|
    tendsto_rpow_mul_tsum_of_magnetization h0 hμ <|
      hlim.congr' <| eventually_mem_nhdsWithin.mono fun h hh ↦ (hder h hh).deriv
  refine ⟨m, hm0, hlim, hright, hcoef, ?_⟩
  have hb : Tendsto (fun n : ℕ ↦ n * √n * (μ n / (2 * n))) atTop (𝓝 (m / √π / 2)) := by
    refine (hcoef.div_const 2).congr' <| (eventually_gt_atTop 0).mono fun n hn ↦ ?_
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    field_simp
  have := tendsto_sqrt_mul_tsum_nat_add hb
  rw [mul_div_cancel₀ _ two_ne_zero] at this
  simpa only [Nat.cast_add, Nat.cast_one] using this

/-- A pointwise limit of the pressures per site of finite graphs is convex in the field. -/
private lemma convexOn_of_tendsto_log_sum_exp_div {α : Type*} {l : Filter α} [l.NeBot]
    {V : α → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (E : ∀ n, Finset (Sym2 (V n)))
    (J : ∀ n, Sym2 (V n) → ℝ) {p : ℝ → ℝ}
    (hp : ∀ h, Tendsto (fun n ↦ log Z[E n, J n, h] / Fintype.card (V n)) l (𝓝 (p h))) :
    ConvexOn ℝ univ p := by
  refine TauCeti.convexOn_of_tendsto (.of_forall fun n ↦ ?_) fun h _ ↦ hp h
  have := (convexOn_log_sum_exp_add_mul
    (fun s : V n → ℤˣ ↦ ∑ e ∈ E n, J n e * Sym2.mul (Sym2.map (fun x ↦ ((s x : ℤ) : ℝ)) e))
    fun s ↦ ∑ x, ((s x : ℤ) : ℝ)).smul (inv_nonneg.2 (Nat.cast_nonneg (Fintype.card (V n))))
  refine this.congr fun h _ ↦ ?_
  simp only [smul_eq_mul, inv_mul_eq_div]

/-- **The magnetization of a convergent sequence of ferromagnets.** If the pressures per site of
finite graphs converge in every field to the series with non-increasing coefficients `μ`, the
conclusions of `exists_magnetization_asymptotics` hold: the limit is convex automatically. This
applies to any expression for the coefficients, such as the explicit cluster formula on `ℤ^ι`. -/
theorem exists_magnetization_asymptotics_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {V : α → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] (E : ∀ n, Finset (Sym2 (V n)))
    (J : ∀ n, Sym2 (V n) → ℝ) {μ : ℕ → ℝ} (h0 : μ 0 = 1) (hμ : ∀ k, μ k ∈ Set.Icc (0 : ℝ) 1)
    (hanti : Antitone μ) (c : ℝ)
    (hp : ∀ h, Tendsto (fun n ↦ log Z[E n, J n, h] / Fintype.card (V n)) l
      (𝓝 (c + log (2 * cosh h) - S[μ, 1 / cosh h ^ 2]))) :
    ∃ m, 0 ≤ m ∧
      Tendsto (deriv fun h ↦ c + log (2 * cosh h) - S[μ, 1 / cosh h ^ 2]) (𝓝[>] 0) (𝓝 m) ∧
      HasDerivWithinAt (fun h ↦ c + log (2 * cosh h) - S[μ, 1 / cosh h ^ 2]) m (Ici 0) 0 ∧
      Tendsto (fun n : ℕ ↦ √n * μ n) atTop (𝓝 (m / √π)) ∧
      Tendsto (fun N : ℕ ↦ √N * ∑' k : ℕ, μ (k + N + 1) / (2 * ((k + N : ℕ) + 1))) atTop
        (𝓝 (m / √π)) :=
  exists_magnetization_asymptotics h0 hμ hanti c (convexOn_of_tendsto_log_sum_exp_div E J hp)

section Lattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Sym2 (ι → ℤ) → ℝ)

/-- The sites of the box with side lengths `n`. -/
local notation "Λ " n:max => Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (n i)

/-- The bonds of the box. -/
local notation "E[" n "]" => Finset.univ.filter fun e : Sym2 (Λ n) ↦ ¬e.IsDiag

/-- The coupling restricted to the box. -/
local notation "J[" n "]" => J ∘ Sym2.map ((↑) : Λ n → ι → ℤ)

/-- **The spontaneous magnetization of a ferromagnet on `ℤ^ι`**, in every dimension. For a
translation invariant summable coupling `J ≥ 0` there are coefficients `μ` of the high-field
series and `m ≥ 0` such that the infinite-volume pressure `p` has right derivative `m` at
`h = 0`, `√n μ n → m / √π`, and `√N` times the error of order `N` of the series at `h = 0` tends
to `m / √π`. -/
theorem exists_spontaneous_magnetization
    (hJinv : ∀ (v : ι → ℤ) (e : Sym2 (ι → ℤ)), J (e.map (· + v)) = J e)
    (hsum : Summable fun v : ι → ℤ ↦ J s(0, v)) (hJ0 : ∀ e, 0 ≤ J e) :
    ∃ (c : ℝ) (μ : ℕ → ℝ) (p : ℝ → ℝ) (m : ℝ), 0 ≤ m ∧
      (∀ h, p h = c + log (2 * cosh h) - S[μ, 1 / cosh h ^ 2]) ∧
      (∀ h, Tendsto (fun n : ι → ℕ ↦ log Z[E[n], J[n], h] / Fintype.card (Λ n)) atTop
        (𝓝 (p h))) ∧
      Tendsto (deriv p) (𝓝[>] 0) (𝓝 m) ∧ HasDerivWithinAt p m (Ici 0) 0 ∧
      Tendsto (fun n : ℕ ↦ √n * μ n) atTop (𝓝 (m / √π)) ∧
      Tendsto (fun N : ℕ ↦ √N * ∑' k : ℕ, μ (k + N + 1) / (2 * ((k + N : ℕ) + 1))) atTop
        (𝓝 (m / √π)) := by
  obtain ⟨c, μ, h0, hμ, hcm, -, hp, -⟩ := exists_highField_series J hJinv hsum hJ0
  obtain ⟨m, hm⟩ := exists_magnetization_asymptotics_of_tendsto (V := fun n : ι → ℕ ↦ Λ n)
    (fun n ↦ E[n]) (fun n ↦ J[n]) h0 hμ hcm.antitone c hp
  exact ⟨c, μ, _, m, hm.1, fun _ ↦ rfl, hp, hm.2⟩

end Lattice

end Ising
