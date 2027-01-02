/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingExplicitSeries
public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.NearestNeighbour
public import Mathlib.RingTheory.PowerSeries.Derivative
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.CayleyCluster
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.IsingHighFieldSeries
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.LeeYang
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The fugacity series of the Ising pressure

For nearest neighbour couplings `K i ≥ 0` on `ℤ^ι` and a field `h > 0`, the pressure is
`∑ i, K i + h + ∑_{m ≥ 1} c m t^m / m` with the fugacity `t = exp (-2 h)`, where `c m` is the
cluster coefficient of the bond weights `exp (-2 K i)` and `|c m| ≤ 1`. It holds at every
temperature, since the zeros of the partition function in `t` lie on the unit circle.

## Main results

* `Ising.exists_hasSum_fugacity_series_cayley`: the pressure of a large Cayley graph.
* `Ising.hasSum_fugacity_series_pressure`: the pressure on growing cubes.

## References

* T. D. Lee and C. N. Yang, Phys. Rev. 87 (1952), 410–419.
* J. Li, Y. Li, Y. Qi, H.-Y. Sun, *An exact solution to the three-dimensional Ising model: the
  arithmetic construction*, arXiv:2612.31314 (2026), §6, for the cubic lattice with isotropic
  coupling.
-/

public section

open Finset PowerSeries Filter Real TauCeti TauCeti.LatticeFieldTheory
open scoped Topology

namespace Ising

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ι → ℝ)

/-- The cube `[-m, m]^ι`. -/
local notation "B " m:max => Fintype.piFinset fun _ : ι ↦ Icc (-((m : ℕ) : ℤ)) ((m : ℕ) : ℤ)

/-- The partition polynomial of the sites `W` with the set weight `w`. -/
local notation "E[" w ", " W "]" =>
  ∑ S ∈ Finset.powerset W, PowerSeries.monomial (Finset.card S) (w S)

/-- The `m`-th coefficient of the logarithmic derivative of the partition polynomial. -/
local notation "H[" w ", " m ", " W "]" =>
  coeff m (X * d⁄dX (E[w, W] : ℝ⟦X⟧) * (E[w, W] : ℝ⟦X⟧)⁻¹)

/-- The Möbius transform of a set function. -/
local notation "μ̂[" f ", " U "]" =>
  ∑ T ∈ Finset.powerset U, ((-1 : ℤ) ^ Finset.card (U \ T)) • f T

/-- The cut weight on the sites `ℤ^ι`, with the bonds based in the cube of side `2 m + 1`. -/
local notation "w∞[" a ", " m ", " S "]" => ∏ i, ∏ x ∈ B m,
  ite (x ∈ S ↔ x + Pi.single i 1 ∈ S) (1 : ℝ) (a i)

/-- The cluster coefficient `c m` for the bond weights `a`. -/
local notation "C[" a ", " m "]" => ∑ U ∈ Finset.powerset (B (m - 1)) with 0 ∈ U,
  (μ̂[fun W ↦ H[(fun S ↦ w∞[a, m, S]), m, W], U] : ℝ) / Finset.card U

/-- The partition function in the field `h` of the graph with bonds `E` and couplings `J`. -/
local notation "Z[" E ", " J ", " h "]" => ∑ s : _ → ℤˣ, Real.exp
  (∑ e ∈ E, J e * Sym2.mul (Sym2.map (fun x ↦ ((s x : ℤ) : ℝ)) e) + h * ∑ x, ((s x : ℤ) : ℝ))

/-- The sites of the box of side `k + 3`. -/
local notation "Λ " k:max => Fintype.piFinset fun _ : ι ↦ Ico (0 : ℤ) ((k + 3 : ℕ) : ℤ)

/-- The sites of the periodic lattice of side `k + 3`. -/
local notation "𝕋 " k:max => (ι → ZMod (k + 3))

/-- The unit vectors of the periodic lattice. -/
local notation "e[" k "]" => fun i : ι ↦ (Pi.single i 1 : ι → ZMod (k + 3))

/-- The non-diagonal pairs of sites of the box. -/
local notation "E□ " k:max => Finset.filter (fun e : Sym2 (Λ k) ↦ ¬Sym2.IsDiag e) Finset.univ

/-- The nearest neighbour coupling restricted to the box. -/
local notation "J□ " k:max => nearestNeighbourCoupling K ∘ Sym2.map ((↑) : Λ k → ι → ℤ)

/-- A field `h` in terms of the fugacity `t = exp (-2 h)`. -/
private lemma one_div_cosh_sq_and_log_two_mul_cosh (h : ℝ) :
    1 / cosh h ^ 2 = 4 * Real.exp (-2 * h) / (1 + Real.exp (-2 * h)) ^ 2 ∧
      log (2 * cosh h) = h + log (1 + Real.exp (-2 * h)) := by
  have h1 : Real.exp (-2 * h) = Real.exp (-h) / Real.exp h := by
    rw [← Real.exp_sub]
    ring_nf
  have h2 : Real.exp (-h) = (Real.exp h)⁻¹ := Real.exp_neg h
  have h3 : 2 * cosh h = Real.exp h * (1 + Real.exp (-2 * h)) := by
    rw [cosh_eq, mul_add, mul_one, ← Real.exp_add]
    ring_nf
  refine ⟨?_, by rw [h3, log_mul (Real.exp_pos h).ne' (by positivity), log_exp]⟩
  rw [cosh_eq, h1, h2]
  field_simp
  ring

/-- The terms of a fugacity series with coefficients bounded by `1` are dominated by the
geometric series. -/
private lemma norm_fugacity_term_le {t a : ℝ} (ht : 0 ≤ t) (ha : |a| ≤ 1) (m : ℕ) :
    ‖a * t ^ (m + 1) / (m + 1 : ℕ)‖ ≤ t ^ (m + 1) := by
  rw [norm_div, norm_mul, norm_pow, Real.norm_of_nonneg ht, RCLike.norm_natCast,
    Real.norm_eq_abs]
  exact (div_le_self (mul_nonneg (abs_nonneg _) (pow_nonneg ht _))
    (by exact_mod_cast Nat.succ_pos m)).trans (mul_le_of_le_one_left (pow_nonneg ht _) ha)

/-- The bonds of the Cayley graph of `g`. -/
local notation "𝔈 " g:max =>
  Finset.image (fun p : _ × ι ↦ s(Prod.fst p, Prod.fst p + g (Prod.snd p))) Finset.univ

/-- The couplings of the Cayley graph of `g`. -/
local notation "𝔍 " g:max => Function.extend
  (fun p : _ × ι ↦ s(Prod.fst p, Prod.fst p + g (Prod.snd p))) (fun p ↦ K (Prod.snd p)) 0

/-- For `z` on the unit circle and `0 ≤ t < 1`, the term of `z` in the series in
`w = 4 t / (1 + t)²` rewritten in the fugacity `t`. -/
private lemma hasSum_log_one_sub_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    HasSum (fun m : ℕ ↦ -((z ^ (m + 1)).re * t ^ (m + 1) / (m + 1 : ℕ)))
      (log (1 - (1 + z.re) / 2 * (4 * t / (1 + t) ^ 2)) / 2 + log (1 + t)) := by
  have htz : ‖(t : ℂ) * z‖ < 1 := by
    rwa [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_of_nonneg ht0]
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log htz)
  have h1 := (hasSum_nat_add_iff' 1).2 h
  simp only [range_one, sum_singleton, pow_zero, Nat.cast_zero, div_zero, Complex.zero_re,
    sub_zero] at h1
  have hne : (1 : ℂ) - t * z ≠ 0 := sub_ne_zero.2 fun h0 ↦ by
    rw [← h0, norm_one] at htz
    exact lt_irrefl _ htz
  have hsq : ‖1 - (t : ℂ) * z‖ ^ 2 =
      (1 + t) ^ 2 * (1 - (1 + z.re) / 2 * (4 * t / (1 + t) ^ 2)) := by
    have hz2 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    have ht : (1 + t) ≠ 0 := by positivity
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      add_zero, zero_sub]
    field_simp
    linear_combination (2 * t ^ 2) * hz2
  have hpos : 0 < 1 - (1 + z.re) / 2 * (4 * t / (1 + t) ^ 2) := by
    have h2 := pow_pos (norm_pos_iff.2 hne) 2
    rw [hsq] at h2
    exact pos_of_mul_pos_right h2 (by positivity)
  have hlog : (-Complex.log (1 - t * z)).re =
      -(log (1 - (1 + z.re) / 2 * (4 * t / (1 + t) ^ 2)) / 2 + log (1 + t)) := by
    have h2 := congrArg log hsq
    rw [log_pow, log_mul (by positivity) hpos.ne', log_pow] at h2
    push_cast at h2
    rw [Complex.neg_re, Complex.log_re]
    linarith
  rw [hlog] at h1
  have h3 := h1.neg
  rw [neg_neg] at h3
  refine h3.congr_fun fun m ↦ ?_
  rw [mul_pow, ← Complex.ofReal_pow, Complex.div_natCast_re, Complex.re_ofReal_mul]
  ring

/-- **The pressure of a large Cayley graph** is a series in the fugacity, with coefficients bounded
by `1`. If no nonzero `n` with `|n i| ≤ 2 m` satisfies `∑ n i • g i = 0`, the `m`-th coefficient is
the cluster coefficient. -/
theorem exists_hasSum_fugacity_series_cayley {V : Type*} [AddCommGroup V] [Fintype V]
    [DecidableEq V] (g : ι → V) (hK : ∀ i, 0 ≤ K i)
    (hg : ∀ n : ι → ℤ, (∀ i, |n i| ≤ 2) → ∑ i, n i • g i = 0 → n = 0) {h : ℝ} (hh : 0 < h) :
    ∃ c : ℕ → ℝ, (∀ m, |c m| ≤ 1) ∧
      (∀ m : ℕ, 0 < m → (∀ n : ι → ℤ, (∀ i, |n i| ≤ 2 * m) → ∑ i, n i • g i = 0 → n = 0) →
        c m = C[fun i ↦ Real.exp (-2 * K i), m]) ∧
      HasSum (fun m : ℕ ↦ c (m + 1) * Real.exp (-2 * h) ^ (m + 1) / (m + 1 : ℕ))
        (log Z[𝔈 g, 𝔍 g, h] / Fintype.card V - (∑ i, K i + h)) := by
  have hinj := injective_bond g hg
  have hV0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hJ0 : ∀ e ∈ 𝔈 g, 0 ≤ (𝔍 g) e := fun e he ↦ by
    obtain ⟨p, -, rfl⟩ := mem_image.1 he
    rw [hinj.extend_apply]
    exact hK _
  obtain ⟨r, hr1, hr⟩ := exists_sum_pow_card_mul_prod_cut_eq_prod (𝔈 g)
    (fun e ↦ Real.exp (-2 * (𝔍 g) e)) fun e he ↦ (Real.abs_exp _).le.trans
      (Real.exp_le_one_iff.2 (by linarith [hJ0 e he]))
  set c : ℕ → ℝ := fun m ↦ -(∑ x, (r x ^ m).re) / Fintype.card V with hc
  refine ⟨c, fun m ↦ ?_, fun m hm hmg ↦ ?_, ?_⟩
  · rw [hc, abs_div, abs_neg, Nat.abs_cast, div_le_one (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun x _ ↦ (Complex.abs_re_le_norm _).trans_eq
      (by rw [norm_pow, hr1, one_pow])).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  · have h1 := sum_pow_eq_neg_coeff g (fun i ↦ Real.exp (-2 * K i))
      (fun t ↦ (sum_congr rfl fun S _ ↦ by rw [prod_bond g K hinj]).symm.trans (hr t)) hm
    rw [coeff_logDeriv_cayley_eq g _ hm (hmg)] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.re_sum, Complex.neg_re, Complex.ofReal_re] at h2
    simp only [hc, h2, neg_neg]
    exact mul_div_cancel_left₀ _ hV0
  obtain ⟨hw, hlog⟩ := one_div_cosh_sq_and_log_two_mul_cosh h
  set t := Real.exp (-2 * h) with ht
  have ht0 : 0 ≤ t := (Real.exp_pos _).le
  have ht1 : t < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hsum := hasSum_sum (s := univ) fun x (_ : x ∈ (univ : Finset V)) ↦
    hasSum_log_one_sub_of_norm_eq_one (hr1 x) ht0 ht1
  have hlam0 (x : V) : 0 ≤ (1 + (r x).re) / 2 := by
    have := (abs_le.1 ((Complex.abs_re_le_norm (r x)).trans_eq (hr1 x))).1
    linarith
  have hlt (x : V) : (1 + (r x).re) / 2 * (1 / cosh h ^ 2) < 1 := by
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm (r x)).trans_eq (hr1 x))).2
    have h2 : 1 / cosh h ^ 2 < 1 :=
      (div_lt_one (pow_pos (cosh_pos h) 2)).2 (one_lt_pow₀ (one_lt_cosh.2 hh.ne') two_ne_zero)
    exact (mul_le_of_le_one_left (by positivity) (by linarith)).trans_lt h2
  have hZ := cayley_pressure_eq g K hinj hr1 hr h
  rw [(hasSum_moments_series hlam0 (by positivity) hlt).tsum_eq, hlog, hw] at hZ
  have hval : log Z[𝔈 g, 𝔍 g, h] / Fintype.card V - (∑ i, K i + h) =
      (∑ x, (log (1 - (1 + (r x).re) / 2 * (4 * t / (1 + t) ^ 2)) / 2 + log (1 + t))) /
        Fintype.card V := by
    rw [hZ, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, sum_neg_distrib]
    generalize ∑ x, log (1 - (1 + (r x).re) / 2 * (4 * t / (1 + t) ^ 2)) = L
    field_simp
    ring
  rw [hval]
  refine (hsum.div_const _).congr_fun fun m ↦ ?_
  simp only [hc, sum_neg_distrib, ← sum_div, ← sum_mul]
  ring

/-- **The fugacity series of the pressure.** For couplings `K i ≥ 0`, a field `h > 0` and
`t = exp (-2 h)`, the pressure on growing cubes is `∑ i, K i + h + ∑_{m ≥ 1} c m t^m / m` with the
cluster coefficients `c m ∈ [-1, 1]`. -/
theorem hasSum_fugacity_series_pressure (hK : ∀ i, 0 ≤ K i) {h : ℝ} (hh : 0 < h) :
    (∀ m, 0 < m → |C[fun i ↦ Real.exp (-2 * K i), m]| ≤ 1) ∧
      ∃ P : ℝ, Tendsto (fun k : ℕ ↦ log Z[E□ k, J□ k, h] / Fintype.card (Λ k)) atTop (𝓝 P) ∧
        HasSum (fun m : ℕ ↦ C[fun i ↦ Real.exp (-2 * K i), m + 1] *
          Real.exp (-2 * h) ^ (m + 1) / (m + 1 : ℕ)) (P - (∑ i, K i + h)) := by
  choose c hc1 hcC hsum using fun k : ℕ ↦ exists_hasSum_fugacity_series_cayley K e[k] hK
    (relation_periodic (k := k) (n := 1) (by omega)) hh
  obtain ⟨-, -, hbox, -⟩ := explicit_highField_series_nearestNeighbour K hK
  have hboxh := hbox h
  -- abstract the cluster coefficients, which are expensive to unfold
  obtain ⟨C, hC⟩ : ∃ C : ℕ → ℝ, ∀ m, C[fun i ↦ Real.exp (-2 * K i), m] = C m :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [hC] at hcC hboxh ⊢
  have hstab (m : ℕ) (hm : 0 < m) :
      ∀ᶠ k in atTop, c k m = C m :=
    (eventually_ge_atTop (2 * m)).mono fun k hk ↦
      hcC k m hm (relation_periodic (by omega))
  have hbound (m : ℕ) (hm : 0 < m) : |C m| ≤ 1 := by
    obtain ⟨k, hk⟩ := (hstab m hm).exists
    exact hk ▸ hc1 k m
  refine ⟨hbound, _, hboxh, ?_⟩
  set t := Real.exp (-2 * h) with ht
  have ht0 : 0 ≤ t := (Real.exp_pos _).le
  have ht1 : t < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeom : Summable fun m : ℕ ↦ t ^ (m + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one ht0 ht1)
  have hS : Summable fun m : ℕ ↦
      C (m + 1) * t ^ (m + 1) / (m + 1 : ℕ) :=
    .of_norm_bounded hgeom fun m ↦ norm_fugacity_term_le ht0 (hbound _ (Nat.succ_pos m)) m
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) hgeom
    (f := fun k m ↦ c k (m + 1) * t ^ (m + 1) / (m + 1 : ℕ))
    (g := fun m ↦ C (m + 1) * t ^ (m + 1) / (m + 1 : ℕ))
    (fun m ↦ tendsto_const_nhds.congr' ((hstab (m + 1) (Nat.succ_pos m)).mono fun k hk ↦ by
      simp only [hk]))
    (Eventually.of_forall fun k m ↦ norm_fugacity_term_le ht0 (hc1 k _) m)
  have hper : Tendsto (fun k : ℕ ↦ log Z[𝔈 e[k], 𝔍 e[k], h] / Fintype.card (𝕋 k)) atTop
      (𝓝 (∑ i, K i + log (2 * cosh h) - ∑' n : ℕ, ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) -
        2 * ∑ m ∈ Finset.Icc 1 (n + 1), (Nat.choose (2 * (n + 1)) (n + 1 + m) : ℝ) *
          C m) / 4 ^ (n + 1) *
            (1 / cosh h ^ 2) ^ (n + 1) / (2 * (n + 1)))) := by
    have h0 : Tendsto (fun k : ℕ ↦ (∑ i, K i) / (k + 3 : ℕ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3))
    have hdiff : Tendsto (fun k : ℕ ↦ log Z[𝔈 e[k], 𝔍 e[k], h] / Fintype.card (𝕋 k) -
        log Z[E□ k, J□ k, h] / Fintype.card (Λ k)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k ↦ abs_pressure_sub_le K hK k h) h0
    simpa only [sub_add_cancel, zero_add] using hdiff.add hboxh
  refine (tendsto_nhds_unique ((hper.sub_const (∑ i, K i + h)).congr
    fun k ↦ (hsum k).tsum_eq.symm) hlim) ▸ hS.hasSum

end Ising
