/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.OverlapConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATLowerBound
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKOverlapPowerRows

/-!
# The moments of the overlap up to the de Almeida–Thouless line

Let `h ≠ 0`, let `q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition.
For all solutions `(β', h', q')` of the fixed point equation near `(β, h, q)` and for every number
`N` of spins, the mean of `(R₁₂ - q')^{2k}` is at most `C / N^k`. The proof is by induction on `k`:
the cavity system for the powers of the overlap bounds the moment of order `2k + 2` by the moments
of orders `2k + 3` and `2k`, and the concentration of the overlap absorbs the moment of order
`2k + 3`.

## Main results

* `SpinGlasses.exists_pos_eventually_almeidaThouless_le`: the strict de Almeida–Thouless condition
  is open, with a uniform margin.
* `SpinGlasses.exists_eventually_sk_overlap_even_moment_le_of_almeidaThouless_lt_one`: the moments.

## References

* S. Kusuoka and S. Nakajima, arXiv:2608.23413, Theorem 1.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- **The de Almeida–Thouless condition is open.** If the strict condition holds at `(β, h, q)`,
then it holds with a uniform margin at all points near `(β, h, q)`. The fixed point equation is not
needed. -/
theorem exists_pos_eventually_almeidaThouless_le {β h q : ℝ}
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ δ > 0, ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (β, h, q),
      x.1 ^ 2 * ∫ z, (1 - Real.tanh (x.1 * √x.2.2 * z + x.2.1) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤
        1 - δ := by
  obtain ⟨a, ha, ha1⟩ := exists_between hAT
  have h1 : Continuous fun p : ℝ × ℝ =>
      ∫ z, (1 - Real.tanh (p.1 + p.2 • z) ^ 2) ^ 2 ∂gaussianReal 0 1 :=
    continuous_integral_comp_add_smul_of_norm_le_pow (k := 0) (memLp_id_gaussianReal _)
      (f := fun y => (1 - Real.tanh y ^ 2) ^ 2) (by fun_prop) (C := 1) fun y => by
        rw [pow_zero, mul_one, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (Real.abs_one_sub_tanh_sq_le _)
  have h2 : Continuous fun x : ℝ × ℝ × ℝ => (x.2.1, x.1 * √x.2.2) := by fun_prop
  have h3 := h1.comp h2
  have h4 : Continuous fun x : ℝ × ℝ × ℝ =>
      x.1 ^ 2 * ∫ z, (1 - Real.tanh (x.1 * √x.2.2 * z + x.2.1) ^ 2) ^ 2 ∂gaussianReal 0 1 := by
    refine (continuous_fst.pow 2).mul ?_
    simpa only [Function.comp_def, smul_eq_mul, add_comm _ (_ * _)] using h3
  refine ⟨1 - a, sub_pos.2 ha1, ?_⟩
  simpa only [sub_sub_cancel] using (h4.tendsto (β, h, q)).eventually_le_const ha

/-- **The two eigenvalues of the cavity system.** If the de Almeida–Thouless number is at most
`1 - δ`, then `1 - β² (1 - 2q + q̂)` and `1 - β² (1 - 4q + 3q̂)` are at least `δ`, where
`q̂ = 𝔼 tanh⁴ (β √q Z + h)`. -/
theorem le_abs_one_sub_of_almeidaThouless_le {β h q δ : ℝ}
    (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 ≤ 1 - δ) :
    δ ≤ |1 - β ^ 2 * (1 - 2 * q + ∫ z, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1)| ∧
      δ ≤ |1 - β ^ 2 *
        (1 - 4 * q + 3 * ∫ z, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1)| := by
  have hqq := qhat_le_of_fixedPoint β q h _ hfix rfl
  rw [integral_one_sub_tanh_sq_sq_eq, hfix] at hAT
  refine ⟨le_trans (by linarith) (le_abs_self _), le_trans ?_ (le_abs_self _)⟩
  have := mul_le_mul_of_nonneg_left (show 1 - 4 * q + 3 * ∫ z, Real.tanh (β * √q * z + h) ^ 4
    ∂gaussianReal 0 1 ≤ 1 - 2 * q + ∫ z, Real.tanh (β * √q * z + h) ^ 4 ∂gaussianReal 0 1 by
      linarith) (sq_nonneg β)
  linarith

/-- The arithmetic of the induction step for the even moments. The moment `U` of order `2k + 2` is
bounded by the odd moment `P`, by the moment `D` of order `2k` and by a power of `M⁻¹`. The odd
moment is at most `U / (2K)` up to an exponentially small tail `A`. -/
private theorem le_div_pow_of_odd_moment_le {U P A D K K₀ C c M : ℝ} (k : ℕ) (hK : 0 < K)
    (hc : 0 < c) (hC : 0 ≤ C) (hM1 : 1 ≤ M)
    (hU : U ≤ K * (P + M⁻¹ * D + M⁻¹ ^ (2 * k + 1)))
    (hP : P ≤ 2 * (4 * K)⁻¹ * U + 2 ^ (2 * k + 3) * A) (hA : A ≤ C * Real.exp (-(c * M)))
    (hD : D ≤ K₀ / M ^ k) :
    U ≤ 2 * K * (2 ^ (2 * k + 3) * (C * ((k + 1).factorial / c ^ (k + 1))) + K₀ + 1) /
      M ^ (k + 1) := by
  have hM0 : 0 < M := one_pos.trans_le hM1
  have h1 : Real.exp (-(c * M)) ≤ (k + 1).factorial / c ^ (k + 1) / M ^ (k + 1) := by
    calc Real.exp (-(c * M)) = (Real.exp (c * M))⁻¹ := Real.exp_neg _
      _ ≤ ((c * M) ^ (k + 1) / (k + 1).factorial)⁻¹ :=
          inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp _ (by positivity) _)
      _ = _ := by rw [inv_div, mul_pow, div_div]
  have h2 : M⁻¹ ^ (2 * k + 1) ≤ 1 / M ^ (k + 1) := by
    rw [one_div, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hM1) (by lia)
  have h3 := mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left h1 hC))
    (by positivity : (0 : ℝ) ≤ 2 ^ (2 * k + 3))
  have h4 := hU.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (hP.trans (add_le_add_right h3 _)) (mul_le_mul_of_nonneg_left hD (inv_nonneg.2 hM0.le))) h2)
      hK.le)
  have h5 : K * (2 * (4 * K)⁻¹ * U + 2 ^ (2 * k + 3) * (C * ((k + 1).factorial / c ^ (k + 1) /
      M ^ (k + 1))) + M⁻¹ * (K₀ / M ^ k) + 1 / M ^ (k + 1)) =
      U / 2 + (2 * K * (2 ^ (2 * k + 3) * (C * ((k + 1).factorial / c ^ (k + 1))) + K₀ + 1) /
        M ^ (k + 1)) / 2 := by
    field_simp
    ring
  linarith

/-- **The even moments of the overlap up to the de Almeida–Thouless line.** Let `h ≠ 0`, let
`q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition. For every `k` there
is a constant `K` such that `𝔼 ⟨(R₁₂ - q')^{2k}⟩ ≤ K / (N + 1)^k` for the SK model with `N + 1`
spins at the parameters `(β', h')`, for every `N` and for all solutions `(β', h', q')` of the fixed
point equation in a neighbourhood of `(β, h, q)`. -/
theorem exists_eventually_sk_overlap_even_moment_le_of_almeidaThouless_lt_one {β h q : ℝ}
    (hh : h ≠ 0) (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) (k : ℕ) :
    ∃ K ≥ 0, ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (β, h, q),
      ∫ z, Real.tanh (x.1 * √x.2.2 * z + x.2.1) ^ 2 ∂gaussianReal 0 1 = x.2.2 →
      ∀ (N : ℕ) (ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ),
        skReplicaAverage% N x.1 x.2.1 ν 2 →
      ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x.2.2) ^ (2 * k)) ≤ K / (N + 1) ^ k := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, .of_forall fun x hx N ν hν => ?_⟩
    simp only [mul_zero, pow_zero, div_one]
    exact (sk_replica_avg_const N 2 x.1 x.2.1 ν hν 1).le
  | succ k ih =>
    obtain ⟨K₀, hK₀, ih⟩ := ih
    obtain ⟨δ, hδ, hmargin⟩ := exists_pos_eventually_almeidaThouless_le hAT
    obtain ⟨K, hK, hmom⟩ := exists_forall_sk_overlap_even_moment_le (β ^ 2 + 1) hδ k
    have hε0 : 0 < (4 * K)⁻¹ := by positivity
    obtain ⟨c, hc, C, hC, htail⟩ :=
      exists_eventually_sk_overlap_tail_le_of_almeidaThouless_lt_one hh hfix hAT hε0
    have e1 : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (β, h, q), x.1 ^ 2 ≤ β ^ 2 + 1 :=
      (continuous_fst.pow 2).continuousAt.eventually_le_const (by simp)
    have e2 : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (β, h, q), |x.2.2 - q| ≤ (4 * K)⁻¹ :=
      ((continuous_snd.snd.sub continuous_const).abs).continuousAt.eventually_le_const
        (by simpa using hε0)
    have e3 := ((continuous_fst.prodMk continuous_snd.fst).tendsto (β, h, q)).eventually htail
    refine ⟨2 * K * (2 ^ (2 * k + 3) * (C * ((k + 1).factorial / c ^ (k + 1))) + K₀ + 1),
      by positivity, ?_⟩
    filter_upwards [ih, e1, e2, e3, hmargin] with x h0 h1 h2 h3 h4 hx N ν hν
    obtain ⟨β', h', q'⟩ := x
    dsimp only at h0 h1 h2 h3 h4 hx hν ⊢
    obtain ⟨hadd, hsmul, hmono, -⟩ := sk_replica_avg_calculus N 2 β' h' ν hν
    obtain ⟨h5, h5'⟩ := le_abs_one_sub_of_almeidaThouless_le hx h4
    have h6 := hmom h1 hx rfl h5 h5' N ν hν
    -- the odd moment is absorbed by the even one, up to a tail
    have h7 := average_abs_pow_succ_le_add_indicator ν hadd hsmul hmono _
      (fun σ => abs_inv_mul_units_dotProduct_sub_le_two (c := (N : ℝ) + 1) (by simp)
        (abs_fixedPoint_le_one hx) (σ 0) (σ 1)) (t := 2 * (4 * K)⁻¹) (by positivity) (2 * k + 2)
    have h8 := (hmono (fun σ => if 2 * (4 * K)⁻¹ ≤ |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) =>
        (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q'| then 1 else 0) _ fun σ => by
      split_ifs with i1 i2
      · exact le_rfl
      · refine absurd ?_ i2
        linarith [abs_sub_le ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ))) q q', abs_sub_comm q q']
      · exact zero_le_one
      · exact le_rfl).trans (h3 N ν hν)
    simp only [Even.pow_abs (even_two_mul k),
      Even.pow_abs (⟨k + 1, by ring⟩ : Even (2 * k + 2))] at h6 h7
    rw [mul_add_one]
    exact le_div_pow_of_odd_moment_le k hK hc hC (by linarith [N.cast_nonneg (α := ℝ)]) h6 h7 h8
      (h0 hx N ν hν)

end SpinGlasses
