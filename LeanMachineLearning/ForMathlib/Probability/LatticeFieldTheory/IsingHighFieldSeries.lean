/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.NearestNeighbour
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.PressureLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.LinearAlgebra.Matrix.Hankel.Hausdorff
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.MomentSeries
import LeanMachineLearning.ForMathlib.Probability.LatticeFieldTheory.LeeYang
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Arithmetic
import TauCeti.Probability.LatticeFieldTheory.Ising.Basic

/-!
# The high-field series of the ferromagnetic Ising model

For a ferromagnetic, translation invariant, summable coupling `J` on `ℤ^ι`, in any dimension, the
pressure in a field `h` exists on growing boxes and equals
`c + log (2 cosh h) - ∑ₖ μₖ wᵏ / (2 k)`, where `w = 1 / cosh² h`, the sum is over `k ≥ 1`,
`c` is the limit of the bond energy per site and the `μₖ ∈ [0, 1]` are moments of the limiting
distribution of the Lee–Yang zeros. The series converges for every real `h`, including `h = 0`,
and stopping it at order `N` costs at most `w ^ (N + 1) / √N`.

The proof uses no cluster expansion: the Lee–Yang theorem writes each finite volume pressure as
such a series, and the existence of the limit forces the moments to converge. Only this last
property of the lattice is used, so the series holds for any convergent sequence of finite
ferromagnetic graphs.

## Main results

* `Ising.exists_highField_series_of_tendsto`: the series for any sequence of ferromagnetic finite
  graphs whose pressure converges.
* `Ising.exists_highField_series`: the lattice case, where the pressure exists.
* `Ising.exists_highField_series_nearestNeighbour`: nearest neighbours, where the constant is
  `∑ i, K i`.
* `Ising.exists_leeYang_measure`: the limiting Lee–Yang measure, with the pressure as an average
  of logarithms (Tau Ceti's Hausdorff moment theorem).
* `Ising.hasDerivAt_highField_pressure`: the magnetization series.

## References

* T. D. Lee and C. N. Yang, Phys. Rev. 87 (1952), 410–419.
* The series with this error bound, for the cubic lattice with nearest neighbour coupling, is
  Theorem `thm:pressureintro` of arXiv 2612.02396, formalized in
  <https://github.com/DavetheSlayer/3d-ising-formalization-evidence>
  (`pressure_in_magnetic_field`). The argument here is different and covers every dimension; the
  coefficients are limits of finite volume moments, not the explicit polynomials of that source.
-/

public section

open Filter MeasureTheory Real Finset TauCeti TauCeti.LatticeFieldTheory
open scoped Topology

namespace Ising

/-- The series `∑_{k ≥ 1} aₖ wᵏ / (2 k)`. -/
local notation "S[" a ", " w "]" => ∑' k : ℕ, a (k + 1) * w ^ (k + 1) / (2 * (k + 1))

/-- The partition function in the field `h` of the graph with bonds `E` and couplings `J`. -/
local notation "Z[" E ", " J ", " h "]" => ∑ s : _ → ℤˣ, Real.exp
  (∑ e ∈ E, J e * Sym2.mul (Sym2.map (fun x ↦ ((s x : ℤ) : ℝ)) e) + h * ∑ x, ((s x : ℤ) : ℝ))

/-- `w = 1 / cosh² h` lies in `(0, 1]`. -/
private lemma one_div_cosh_sq_mem (h : ℝ) : 1 / cosh h ^ 2 ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (pow_pos (cosh_pos h) 2)).2 (one_le_pow₀ (one_le_cosh h))⟩

/-- Every `w` in `(0, 1]` is `1 / cosh² h` for some field `h`. -/
theorem one_div_cosh_artanh_sq {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1) :
    1 / cosh (artanh (√(1 - w))) ^ 2 = w := by
  have h1 : √(1 - w) ∈ Set.Ioo (-1 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (sqrt_nonneg _), ?_⟩
    rw [sqrt_lt' one_pos]
    linarith [hw.1]
  rw [cosh_artanh h1, sq_sqrt (by linarith [hw.2]), div_pow, one_pow, sub_sub_cancel,
    sq_sqrt hw.1.le, one_div_one_div]

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- The series of the moments of numbers `lam x ≥ 0` with `lam x * w < 1` sums to
`-∑ x, log (1 - lam x * w) / (2 |V|)`. -/
theorem hasSum_moments_series {lam : V → ℝ} (h0 : ∀ x, 0 ≤ lam x) {w : ℝ} (hw : 0 ≤ w)
    (hlt : ∀ x, lam x * w < 1) :
    HasSum (fun k : ℕ ↦ (∑ x, lam x ^ (k + 1)) / Fintype.card V * w ^ (k + 1) / (2 * (k + 1)))
      ((∑ x, -log (1 - lam x * w)) / (2 * Fintype.card V)) := by
  have hx (x : V) : HasSum (fun k : ℕ ↦ (lam x * w) ^ (k + 1) / (k + 1))
      (-log (1 - lam x * w)) := by
    refine hasSum_pow_div_log_of_abs_lt_one ?_
    rw [abs_of_nonneg (mul_nonneg (h0 x) hw)]
    exact hlt x
  refine ((hasSum_sum fun x (_ : x ∈ univ) ↦ hx x).div_const
    (2 * (Fintype.card V : ℝ))).congr_fun fun k ↦ ?_
  rw [sum_div, sum_mul, sum_div, sum_div]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_pow]
  field_simp

/-- The pressure of a finite ferromagnetic graph as a series in `w = 1 / cosh² h`, with
coefficients the moments of the Lee–Yang zeros. -/
theorem exists_moments_of_ferromagnet (E : Finset (Sym2 V)) (J : Sym2 V → ℝ) (hJ : ∀ e ∈ E, 0 ≤ J
    e) :
    ∃ m : ℕ → ℝ, (∀ k, m k ∈ Set.Icc (0 : ℝ) 1) ∧ TauCeti.IsCompletelyMonotoneSeq m ∧
      (0 < Fintype.card V → m 0 = 1 ∧ ∀ h,
        log Z[E, J, h] / Fintype.card V =
          (∑ e ∈ E, J e) / Fintype.card V + log (2 * cosh h) - S[m, 1 / cosh h ^ 2]) ∧
      ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ M, u * ∑ k ∈ range M, m k * (1 - u ^ 2) ^ k ≤ 1 := by
  obtain ⟨lam, hlam, H, Hinv⟩ := exists_log_sum_exp_field_eq_and_sum_inv_le E J hJ
  have hle (k : ℕ) : ∑ x, lam x ^ k ≤ Fintype.card V := by
    refine (sum_le_sum fun x _ ↦ pow_le_one₀ (hlam x).1 (hlam x).2).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one]
  have h0 (k : ℕ) : 0 ≤ ∑ x, lam x ^ k := sum_nonneg fun x _ ↦ pow_nonneg (hlam x).1 _
  refine ⟨fun k ↦ (∑ x, lam x ^ k) / Fintype.card V, fun k ↦ ⟨div_nonneg (h0 k)
    (Nat.cast_nonneg _), div_le_one_of_le₀ (hle k) (Nat.cast_nonneg _)⟩,
    TauCeti.isCompletelyMonotoneSeq_sum_pow_div hlam (Nat.cast_nonneg _),
    fun hpos ↦ ?_, fun u hu M ↦ ?_⟩
  · have hV0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
    refine ⟨by simp [hV0], fun h ↦ ?_⟩
    have hser := hasSum_moments_series (w := 1 / cosh h ^ 2) (fun x ↦ (hlam x).1)
      (by positivity) fun x ↦ by
        rw [mul_one_div]
        linarith [(H h).1 x]
    simp only [mul_one_div] at hser ⊢
    rw [hser.tsum_eq, (H h).2, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div,
      sum_neg_distrib]
    field_simp
    ring
  · have hu2 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hgeom (x : V) : ∑ k ∈ range M, (lam x * (1 - u ^ 2)) ^ k ≤
        (1 - (1 - u ^ 2) * lam x)⁻¹ := by
      have h1 : lam x * (1 - u ^ 2) < 1 := by
        nlinarith [mul_le_mul_of_nonneg_right (hlam x).2 hu2, hu.1]
      rw [mul_comm (1 - u ^ 2), ← tsum_geometric_of_lt_one (mul_nonneg (hlam x).1 hu2) h1]
      exact (summable_geometric_of_lt_one (mul_nonneg (hlam x).1 hu2) h1).sum_le_tsum _
        fun k _ ↦ pow_nonneg (mul_nonneg (hlam x).1 hu2) _
    have hswap : ∑ k ∈ range M, (∑ x, lam x ^ k) / (Fintype.card V : ℝ) * (1 - u ^ 2) ^ k =
        (∑ x, ∑ k ∈ range M, (lam x * (1 - u ^ 2)) ^ k) / (Fintype.card V : ℝ) := by
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [div_mul_eq_mul_div, sum_mul]
      simp only [mul_pow]
    rw [hswap, mul_div_assoc']
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ hgeom x) hu.1.le).trans (Hinv u hu)

/-- **The magnetization of the high-field series**: for `h ≠ 0`, with `w = 1 / cosh² h`, the
derivative of `c + log (2 cosh h) - ∑ₖ aₖ wᵏ / (2 k)` is `tanh h (1 + ∑ₖ aₖ wᵏ)`. -/
theorem hasDerivAt_highField_pressure {a : ℕ → ℝ} (ha : ∀ k, a k ∈ Set.Icc (0 : ℝ) 1) (c : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    HasDerivAt (fun h ↦ c + log (2 * cosh h) - S[a, 1 / cosh h ^ 2])
      (tanh h * (1 + ∑' k : ℕ, a (k + 1) * (1 / cosh h ^ 2) ^ (k + 1))) h := by
  have hc := (cosh_pos h).ne'
  have hw : 1 / cosh h ^ 2 ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (by positivity), (div_lt_one (pow_pos (cosh_pos
        h) 2)).2
      (one_lt_pow₀ (one_lt_cosh.2 hh) two_ne_zero)⟩
  have hdw : HasDerivAt (fun h ↦ 1 / cosh h ^ 2) (-(2 * tanh h * (1 / cosh h ^ 2))) h := by
    simp only [one_div]
    refine (((hasDerivAt_cosh h).pow 2).inv (pow_ne_zero 2 hc)).congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    simp only [Pi.pow_apply]
    ring
  have hlog : HasDerivAt (fun h ↦ log (2 * cosh h)) (tanh h) h := by
    refine (((hasDerivAt_cosh h).const_mul 2).log (mul_ne_zero two_ne_zero hc)).congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh, mul_div_mul_left _ _ two_ne_zero]
  refine ((hlog.const_add c).sub
    ((hasDerivAt_moment_series ha hw).comp h hdw)).congr_deriv ?_
  have hsum : ∑' k : ℕ, a (k + 1) * (1 / cosh h ^ 2) ^ (k + 1) =
      (∑' k : ℕ, a (k + 1) * (1 / cosh h ^ 2) ^ k / 2) * (2 * (1 / cosh h ^ 2)) := by
    rw [← tsum_mul_right]
    exact tsum_congr fun k ↦ by ring
  rw [hsum]
  ring

end Finite

/-- **The high-field series of a convergent sequence of ferromagnets.** Let finite graphs with
couplings `J n ≥ 0` have convergent pressures in every uniform field. Then the limit is
`c + log (2 cosh h) - ∑_{k ≥ 1} μ k w ^ k / (2 k)` with `w = 1 / cosh² h` and `μ k ∈ [0, 1]`,
and `c` is the limit of the bond energy per site. -/
theorem exists_highField_series_of_tendsto {α : Type*} {l : Filter α} [l.NeBot]
    {V : α → Type*} [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)]
    (E : ∀ n, Finset (Sym2 (V n))) (J : ∀ n, Sym2 (V n) → ℝ) (hJ : ∀ n, ∀ e ∈ E n, 0 ≤ J n e)
    (hV : ∀ᶠ n in l, 0 < Fintype.card (V n)) {p : ℝ → ℝ}
    (hp : ∀ h, Tendsto (fun n ↦ log Z[E n, J n, h] / Fintype.card (V n)) l (𝓝 (p h))) :
    ∃ (c : ℝ) (μ : ℕ → ℝ), μ 0 = 1 ∧ (∀ k, μ k ∈ Set.Icc (0 : ℝ) 1) ∧
        TauCeti.IsCompletelyMonotoneSeq μ ∧
      Tendsto (fun n ↦ (∑ e ∈ E n, J n e) / Fintype.card (V n)) l (𝓝 c) ∧
      (∀ h, p h = c + log (2 * cosh h) - S[μ, 1 / cosh h ^ 2]) ∧
      (∀ w ∈ Set.Icc (0 : ℝ) 1, Summable fun k : ℕ ↦ μ (k + 1) * w ^ (k + 1) / (2 * (k + 1))) ∧
      ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℕ, 0 < N →
        ∑' k : ℕ, μ (k + N + 1) * w ^ (k + N + 1) / (2 * ((k + N : ℕ) + 1)) ≤
          w ^ (N + 1) / √N := by
  choose m hm hanti hbox hinv using fun n ↦ exists_moments_of_ferromagnet (E n) (J n) (hJ n)
  have htail (n : α) (N : ℕ) (hN : 0 < N) (M : ℕ) :
      ∑ k ∈ range M, m n (N + 1 + k) / (N + 1 + k : ℕ) ≤ √(π / N) :=
    sum_div_le_sqrt_pi_div (fun k ↦ (hm n k).1) ((hanti n).antitone) (hinv n) hN M
  set q : ℝ → ℝ := fun w ↦
    p (artanh (√(1 - w))) - log (2 * cosh (artanh (√(1 - w)))) with hq
  obtain ⟨c, μ, hc, hμ, H⟩ := exists_tendsto_of_tendsto_sub_tsum_moments (l := l)
    (c := fun n ↦ (∑ e ∈ E n, J n e) / Fintype.card (V n)) (q := q) hm
    (hV.mono fun n hn ↦ (hbox n hn).1) htail fun w hw ↦ by
      refine ((hp _).sub_const _).congr' (hV.mono fun n hn ↦ ?_)
      rw [(hbox n hn).2, one_div_cosh_artanh_sq hw]
      ring
  have hμm (k : ℕ) : μ k ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (tendsto_pi_nhds.1 hμ k) (Eventually.of_forall fun n ↦ hm n k)
  have hμt (N : ℕ) (hN : 0 < N) (M : ℕ) :
      ∑ k ∈ range M, μ (N + 1 + k) / (N + 1 + k : ℕ) ≤ √(π / N) :=
    le_of_tendsto' (tendsto_finsetSum _ fun k _ ↦
      (tendsto_pi_nhds.1 hμ (N + 1 + k)).div_const _) fun n ↦ htail n N hN M
  have hμ0 : μ 0 = 1 := tendsto_nhds_unique (tendsto_pi_nhds.1 hμ 0)
    (tendsto_const_nhds.congr' (hV.mono fun n hn ↦ ((hbox n hn).1).symm))
  refine ⟨c, μ, hμ0, hμm, .of_tendsto hanti (tendsto_pi_nhds.1 hμ), hc, fun h ↦ ?_,
    fun w hw ↦ summable_moment_series hμm hμt hw,
    fun w hw N hN ↦ tsum_moment_tail_le hμm hμt hw hN⟩
  -- The pressure is even in `h`, so it only depends on `w`.
  have heven : p h - log (2 * cosh h) = q (1 / cosh h ^ 2) := by
    refine tendsto_nhds_unique ((hp h).sub_const _) ?_
    refine ((hp _).sub_const _).congr' (hV.mono fun n hn ↦ ?_)
    simp only [(hbox n hn).2, one_div_cosh_artanh_sq (one_div_cosh_sq_mem h)]
    ring
  rw [eq_add_of_sub_eq heven, H _ (one_div_cosh_sq_mem h)]
  ring

section Lattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Sym2 (ι → ℤ) → ℝ)

/-- The sites of the box with side lengths `n`. -/
local notation "Λ " n:max => Fintype.piFinset fun i ↦ Ico (0 : ℤ) (n i)

/-- The coupling restricted to the box. -/
local notation "J[" n "]" => J ∘ Sym2.map ((↑) : Λ n → ι → ℤ)

/-- The bonds of the box. -/
local notation "E[" n "]" => (univ.filter fun e : Sym2 (Λ n) ↦ ¬e.IsDiag)

private lemma card_box (n : ι → ℕ) : Fintype.card (Λ n) = ∏ i, n i := by
  rw [Fintype.card_coe, Fintype.card_piFinset]
  simp

/-- **The pressure in a field exists.** -/
private lemma exists_tendsto_log_sum_exp_div
    (hJinv : ∀ (v : ι → ℤ) (e : Sym2 (ι → ℤ)), J (e.map (· + v)) = J e)
    (hsum : Summable fun v : ι → ℤ ↦ J s(0, v)) (h : ℝ) :
    ∃ p, Tendsto (fun n : ι → ℕ ↦ log Z[E[n], J[n], h] / Fintype.card (Λ n)) atTop (𝓝 p) := by
  set ρ : Measure ℝ := ENNReal.ofReal (exp h) • Measure.dirac 1 +
    ENNReal.ofReal (exp (-h)) • Measure.dirac (-1) with hρ
  set ν : Measure ℤˣ := ∑ u : ℤˣ, ENNReal.ofReal (exp (h * (u : ℤ))) • Measure.dirac u with hν
  have : IsFiniteMeasure ν :=
    ⟨by simp [hν]⟩
  have : MeasurableSingletonClass ℤˣ :=
    ⟨fun u ↦ ⟨{(u : ℤ)}, .of_discrete, by ext v; simp [Units.val_inj]⟩⟩
  have hcast : Measurable fun u : ℤˣ ↦ ((u : ℤ) : ℝ) := .of_discrete
  have hmap : ν.map (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) = ρ := by
    rw [hν, show (univ : Finset ℤˣ) = {1, -1} by decide, sum_pair (by decide),
      Measure.map_add _ _ hcast, Measure.map_smul, Measure.map_smul, Measure.map_dirac' hcast,
      Measure.map_dirac' hcast, hρ]
    · simp
    all_goals exact hcast.aemeasurable
  have : IsFiniteMeasure ρ := hmap ▸ inferInstance
  have : NeZero ρ := ⟨fun h0 ↦ by
    have := congrArg (fun m : Measure ℝ ↦ m Set.univ) h0
    simp only [hρ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one, FunLike.coe_zero, Pi.zero_apply, add_eq_zero,
      ENNReal.ofReal_eq_zero] at this
    exact absurd this.1 (not_le.2 (exp_pos h))⟩
  have hbound : ∀ᵐ x ∂ρ, |x| ≤ (1 : ℝ) := by
    rw [hρ, ae_add_measure_iff]
    constructor <;> refine Measure.ae_smul_measure ?_ _ <;> simp [ae_dirac_eq]
  have hZ (n : ι → ℕ) : (partitionFunction J[n] ρ).toReal = Z[E[n], J[n], h] := by
    have hH (s : Λ n → ℤˣ) : -hamiltonian J[n] (fun x ↦ ((s x : ℤ) : ℝ)) =
        ∑ e ∈ E[n], J[n] e * (e.map fun x ↦ ((s x : ℤ) : ℝ)).mul := by
      rw [hamiltonian_def, neg_neg]
    have hsing (s : Λ n → ℤˣ) (u : ℤˣ) : ν.real {u} = exp (h * (u : ℤ)) := by
      have : ν {u} = ENNReal.ofReal (exp (h * (u : ℤ))) := by
        rw [hν, FunLike.coe_sum, Finset.sum_apply, sum_eq_single u]
        · simp
        · intro v _ hv
          simp [hv]
        · exact fun h0 ↦ absurd (mem_univ u) h0
      rw [measureReal_def, this, ENNReal.toReal_ofReal (exp_pos _).le]
    rw [toReal_partitionFunction, ← hmap,
      ← Measure.pi_map_pi (μ := fun _ : Λ n ↦ ν) fun _ ↦ hcast.aemeasurable,
      integral_map (show Measurable fun (s : Λ n → ℤˣ) (x : Λ n) ↦ ((s x : ℤ) : ℝ) from
        measurable_pi_iff.2 fun i ↦ hcast.comp (measurable_pi_apply i)).aemeasurable
        (by fun_prop), integral_fintype .of_finite]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← hH s, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul, exp_add,
      mul_sum, exp_sum, mul_comm]
    exact congrArg _ (prod_congr rfl fun x _ ↦ hsing s (s x))
  obtain ⟨p, hp⟩ := exists_tendsto_log_partitionFunction_box_div J hJinv
    (by simpa using hsum.abs) hbound
  exact ⟨p, hp.congr fun n ↦ by rw [hZ, card_box, Nat.cast_prod]⟩

/-- **The high-field series of the ferromagnetic Ising model**, in every dimension. For a
translation invariant summable coupling `J ≥ 0` on `ℤ^ι`, the pressure on growing boxes exists in
every field and equals `c + log (2 cosh h) - ∑_{k ≥ 1} μ k w ^ k / (2 k)` with
`w = 1 / cosh² h` and `μ k ∈ [0, 1]`; the series converges on all of `[0, 1]`, and the terms of
order `> N` add up to at most `w ^ (N + 1) / √N`. -/
theorem exists_highField_series
    (hJinv : ∀ (v : ι → ℤ) (e : Sym2 (ι → ℤ)), J (e.map (· + v)) = J e)
    (hsum : Summable fun v : ι → ℤ ↦ J s(0, v)) (hJ0 : ∀ e, 0 ≤ J e) :
    ∃ (c : ℝ) (μ : ℕ → ℝ), μ 0 = 1 ∧ (∀ k, μ k ∈ Set.Icc (0 : ℝ) 1) ∧
        TauCeti.IsCompletelyMonotoneSeq μ ∧
      Tendsto (fun n : ι → ℕ ↦ (∑ e ∈ E[n], J[n] e) / Fintype.card (Λ n)) atTop (𝓝 c) ∧
      (∀ h, Tendsto (fun n : ι → ℕ ↦ log Z[E[n], J[n], h] / Fintype.card (Λ n)) atTop
        (𝓝 (c + log (2 * cosh h) - S[μ, 1 / cosh h ^ 2]))) ∧
      (∀ w ∈ Set.Icc (0 : ℝ) 1, Summable fun k : ℕ ↦ μ (k + 1) * w ^ (k + 1) / (2 * (k + 1))) ∧
      ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℕ, 0 < N →
        ∑' k : ℕ, μ (k + N + 1) * w ^ (k + N + 1) / (2 * ((k + N : ℕ) + 1)) ≤
          w ^ (N + 1) / √N := by
  choose p hp using exists_tendsto_log_sum_exp_div J hJinv hsum
  have hne : ∀ᶠ n : ι → ℕ in atTop, 0 < Fintype.card (Λ n) := by
    filter_upwards [eventually_ge_atTop fun _ ↦ 1] with n hn
    rw [card_box]
    exact prod_pos fun i _ ↦ hn i
  obtain ⟨c, μ, h0, hmem, hanti, hc, hpS, hsumm, htail⟩ := exists_highField_series_of_tendsto
    (V := fun n : ι → ℕ ↦ Λ n) (fun n ↦ E[n]) (fun n ↦ J[n]) (fun _ _ _ ↦ hJ0 _) hne hp
  exact ⟨c, μ, h0, hmem, hanti, hc, fun h ↦ hpS h ▸ hp h, hsumm, htail⟩

/-- **The Lee–Yang measure of the infinite-volume pressure**, in every dimension: a probability
measure `ν` on `[0, 1]`, the law of `cos² (θ / 2)` over the limiting zeros `exp (i θ)`, with
pressure `c + log (2 cosh h) + (∫ t, log (1 - t / cosh² h) ∂ν) / 2` in every field `h ≠ 0`. -/
theorem exists_leeYang_measure
    (hJinv : ∀ (v : ι → ℤ) (e : Sym2 (ι → ℤ)), J (e.map (· + v)) = J e)
    (hsum : Summable fun v : ι → ℤ ↦ J s(0, v)) (hJ0 : ∀ e, 0 ≤ J e) :
    ∃ (c : ℝ) (ν : Measure ℝ), IsProbabilityMeasure ν ∧ (∀ᵐ t ∂ν, t ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ h ≠ 0, Tendsto (fun n : ι → ℕ ↦ log Z[E[n], J[n], h] / Fintype.card (Λ n)) atTop
        (𝓝 (c + log (2 * cosh h) + (∫ t, log (1 - t / cosh h ^ 2) ∂ν) / 2)) := by
  obtain ⟨c, μ, h0, -, hcm, -, hp, -⟩ := exists_highField_series J hJinv hsum hJ0
  obtain ⟨ν, hrep, hν⟩ := hcm.exists_represents
  have : IsProbabilityMeasure ν := by
    have h1 := hrep.integral_pow 0
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one, h0] at h1
    exact ⟨(ENNReal.toReal_eq_one_iff _).1 h1⟩
  refine ⟨c, ν, this, hν, fun h hh ↦ ?_⟩
  have hw : 1 / cosh h ^ 2 ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (pow_pos (cosh_pos h) 2)).2
      (one_lt_pow₀ (one_lt_cosh.2 hh) two_ne_zero)⟩
  have hS := tsum_integral_pow_series_eq_neg_integral_log hν hw
  simp only [hrep.integral_pow, one_div_mul_eq_div] at hS
  have h2 := hp h
  rwa [hS, neg_div, sub_neg_eq_add] at h2

end Lattice

section NearestNeighbour

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ι → ℝ)

/-- The sites of the box with side lengths `n`. -/
local notation "Λ " n:max => Fintype.piFinset fun i ↦ Ico (0 : ℤ) (n i)

/-- The nearest neighbour coupling restricted to the box. -/
local notation "J[" n "]" => nearestNeighbourCoupling K ∘ Sym2.map ((↑) : Λ n → ι → ℤ)

/-- The number of bonds of the box in the direction `i`. -/
private lemma sum_sum_ite_eq_add_single (n : ι → ℕ) (i : ι) :
    ∑ x : Λ n, ∑ y : Λ n, (if (y : ι → ℤ) = (x : ι → ℤ) + Pi.single i 1 then (1 : ℝ) else 0) =
      (n i - 1 : ℕ) * ∏ j ∈ univ.erase i, (n j : ℝ) := by
  have h (x : Λ n) :
      ∑ y : Λ n, (if (y : ι → ℤ) = (x : ι → ℤ) + Pi.single i 1 then (1 : ℝ) else 0) =
        if (x : ι → ℤ) + Pi.single i 1 ∈ Λ n then 1 else 0 := by
    refine (sum_coe_sort (Λ n) fun y ↦
      if y = (x : ι → ℤ) + Pi.single i 1 then (1 : ℝ) else 0).trans ?_
    convert sum_ite_eq' (Λ n) ((x : ι → ℤ) + Pi.single i 1) fun _ ↦ (1 : ℝ)
  have hf : (Λ n).filter (fun x ↦ x + Pi.single i 1 ∈ Λ n) =
      Λ (Function.update n i (n i - 1)) := by
    ext x
    simp only [mem_filter, Fintype.mem_piFinset, mem_Ico, ← forall_and]
    refine forall_congr' fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hj
    · simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self]
      lia
    · simp [hj]
  have hcount : ∑ x : Λ n, (if (x : ι → ℤ) + Pi.single i 1 ∈ Λ n then (1 : ℝ) else 0) =
      ((Λ (Function.update n i (n i - 1))).card : ℝ) := by
    rw [← hf]
    have h1 := sum_coe_sort (Λ n) fun x ↦ if x + Pi.single i 1 ∈ Λ n then (1 : ℝ) else 0
    refine h1.trans ?_
    convert sum_boole (R := ℝ) (fun x ↦ x + Pi.single i 1 ∈ Λ n) (Λ n)
  rw [sum_congr rfl fun x _ ↦ h x, hcount, Fintype.card_piFinset,
    ← mul_prod_erase univ _ (mem_univ i), Nat.cast_mul, Nat.cast_prod]
  congr 1
  · simp
  · refine prod_congr rfl fun j hj ↦ ?_
    simp [ne_of_mem_erase hj]

/-- The bond energy per site of the nearest neighbour model tends to `∑ i, K i`. -/
theorem tendsto_sum_nearestNeighbourCoupling_div_card :
    Tendsto (fun n : ι → ℕ ↦ (∑ e ∈ univ.filter (fun e : Sym2 (Λ n) ↦ ¬e.IsDiag), J[n] e) /
      Fintype.card (Λ n)) atTop (𝓝 (∑ i, K i)) := by
  have hsum (n : ι → ℕ) : ∑ e ∈ univ.filter (fun e : Sym2 (Λ n) ↦ ¬e.IsDiag), J[n] e =
      ∑ i, K i * ((n i - 1 : ℕ) * ∏ j ∈ univ.erase i, (n j : ℝ)) := by
    have h := hamiltonian_nearestNeighbourCoupling K (Λ n) fun _ ↦ 1
    rw [hamiltonian_def, neg_inj] at h
    simp only [mul_one, sum_sum_ite_eq_add_single] at h
    rw [← h]
    refine sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ x y => simp
  have hlim (i : ι) : Tendsto (fun n : ι → ℕ ↦ 1 - (n i : ℝ)⁻¹) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ι → ℕ ↦ n i) atTop atTop :=
      tendsto_atTop_atTop.2 fun m ↦ ⟨fun _ ↦ m, fun n hn ↦ hn i⟩
    simpa using (tendsto_inv_atTop_nhds_zero_nat.comp h).const_sub (1 : ℝ)
  have h := tendsto_finsetSum univ fun i (_ : i ∈ univ) ↦ (hlim i).const_mul (K i)
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop fun _ ↦ 1] with n hn
  have hpos (j : ι) : (n j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (hn j))
  rw [hsum, sum_div, Fintype.card_coe, Fintype.card_piFinset]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Int.card_Ico, sub_zero, Int.toNat_natCast, Nat.cast_prod]
  rw [← mul_prod_erase univ (fun j ↦ (n j : ℝ)) (mem_univ i), Nat.cast_sub (hn i)]
  have : ∏ j ∈ univ.erase i, (n j : ℝ) ≠ 0 := prod_ne_zero_iff.2 fun j _ ↦ hpos j
  field_simp [hpos i]
  push_cast
  ring

/-- **The high-field series of the nearest neighbour ferromagnet** on `ℤ^ι`, with coupling
`K i ≥ 0` in the direction `i`: the pressure is `∑ i, K i + log (2 cosh h)` minus the series. -/
theorem exists_highField_series_nearestNeighbour (hK : ∀ i, 0 ≤ K i) :
    ∃ μ : ℕ → ℝ, μ 0 = 1 ∧ (∀ k, μ k ∈ Set.Icc (0 : ℝ) 1) ∧ TauCeti.IsCompletelyMonotoneSeq μ ∧
      (∀ h, Tendsto (fun n : ι → ℕ ↦
        log Z[univ.filter (fun e : Sym2 (Λ n) ↦ ¬e.IsDiag), J[n], h] / Fintype.card (Λ n)) atTop
          (𝓝 (∑ i, K i + log (2 * cosh h) - S[μ, 1 / cosh h ^ 2]))) ∧
      ∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ N : ℕ, 0 < N →
        ∑' k : ℕ, μ (k + N + 1) * w ^ (k + N + 1) / (2 * ((k + N : ℕ) + 1)) ≤
          w ^ (N + 1) / √N := by
  have hsum : Summable fun v : ι → ℤ ↦ nearestNeighbourCoupling K s(0, v) :=
    .of_abs (by simpa using summable_abs_nearestNeighbourCoupling_mul K fun _ ↦ 1)
  have hJ0 (e : Sym2 (ι → ℤ)) : 0 ≤ nearestNeighbourCoupling K e := by
    induction e using Sym2.ind with
    | _ x y =>
      rw [nearestNeighbourCoupling_apply]
      exact sum_nonneg fun i _ ↦ by split_ifs <;> simp [hK i]
  obtain ⟨c, μ, h0, hmem, hanti, hc, hp, -, htail⟩ := exists_highField_series
    (nearestNeighbourCoupling K) (nearestNeighbourCoupling_map_add_right K) hsum hJ0
  rw [tendsto_nhds_unique hc (tendsto_sum_nearestNeighbourCoupling_div_card K)] at hp
  exact ⟨μ, h0, hmem, hanti, hp, htail⟩

end NearestNeighbour

end Ising
