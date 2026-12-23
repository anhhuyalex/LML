/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound
public import LeanMachineLearning.SpinGlasses.Talagrand.ATLine.OverlapConcentration
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATCovariance
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKBeyondATLowerBound
public import LeanMachineLearning.SpinGlasses.Talagrand.BeyondATLine.SKSpinProductExpansion

/-!
# Moments of the overlap of order `1 / N`, uniformly near a point

Let `h > 0`, let `q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition.
For all solutions `(β', h', q')` of the fixed point equation near `(β, h, q)` and for every number
`N` of spins, the mean of `(R₁₂ - q')²` is at most `C / N`. Then the means of `R₁₂²` and of one spin
differ from their replica symmetric values by at most `C / N`. These two numbers are the partial
derivatives of the free energy, up to simple factors.

## Main results

* `SpinGlasses.exists_pos_eventually_almeidaThouless_le`: the strict de Almeida–Thouless condition
  is open, with a uniform margin.
* `SpinGlasses.exists_eventually_sk_overlap_second_moment_le_of_almeidaThouless_lt_one`: the second
  moment.
* `SpinGlasses.exists_eventually_abs_sk_avg_overlap_sq_sub_le_of_almeidaThouless_lt_one`: the means
  of `R₁₂²` and of one spin.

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

/-- **Absorption of the third moment.** Suppose that the second moment of `R₁₂ - q'` is at most
`K / M + K (M^{-3/2} + ν(|R₁₂ - q'|³))` for `M = N + 1` spins, that `R₁₂` is close to `q` up to an
exponentially small probability, and that `q'` is close to `q`. Then the second moment is of the
order `1 / M`, for every `N`. -/
private theorem sk_overlap_second_moment_le_of_remainder_of_tail {N : ℕ} {β h q q' K c C : ℝ}
    (hK : 0 < K) (hc : 0 < c) (hC : 0 ≤ C) (hq' : |q'| ≤ 1) (h2 : |q' - q| ≤ (4 * K)⁻¹)
    {ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ} (hν : skReplicaAverage% N β h ν 2)
    (h6 : ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q') ^ 2) ≤ K / (N + 1) + K * ((√((N : ℝ) + 1))⁻¹ ^ 3 +
      ν (fun σ => |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q'| ^ 3)))
    (h7 : ν (fun σ => if (4 * K)⁻¹ ≤ |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| then 1 else 0) ≤
        C * Real.exp (-(c * (N + 1)))) :
    ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q') ^ 2) ≤ (4 * K + 16 * K * C / c) / (N + 1) := by
  have hM : (0 : ℝ) < N + 1 := by positivity
  set ε := (4 * K)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  have hadd := sk_replica_avg_add N 2 β h ν hν
  have hmono := sk_replica_avg_mono N 2 β h ν hν
  have h8 := cubic_average_le_add_indicator ν hadd (sk_replica_avg_smul N 2 β h ν hν) hmono _
    (fun σ => abs_inv_mul_units_dotProduct_sub_le_two (c := (N : ℝ) + 1) (by simp)
      (hq') (σ 0) (σ 1)) (δ := 4 * ε) (by positivity)
  have h9 := hmono (fun σ => if 4 * ε / 2 ≤ |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) =>
      (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q'| then 1 else 0)
    (fun σ => if ε ≤ |(N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
      fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q| then 1 else 0) fun σ => by
    split_ifs with i1 i2
    · exact le_rfl
    · refine absurd ?_ i2
      linarith [abs_sub_le ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ 1 i : ℝ))) q q', abs_sub_comm q q']
    · exact zero_le_one
    · exact le_rfl
  have h10 : (√((N : ℝ) + 1))⁻¹ ^ 3 ≤ 1 / (N + 1) := by
    have i1 : (√((N : ℝ) + 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [N.cast_nonneg (α := ℝ)]))
    calc (√((N : ℝ) + 1))⁻¹ ^ 3 ≤ (√((N : ℝ) + 1))⁻¹ ^ 2 :=
          pow_le_pow_of_le_one (by positivity) i1 (by norm_num)
      _ = 1 / (N + 1) := by rw [inv_pow, Real.sq_sqrt hM.le, one_div]
  have h11 : Real.exp (-(c * (N + 1))) ≤ 1 / (c * (N + 1)) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (c * ((N : ℝ) + 1))])
  set U := ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
    fun i : Fin (N + 1) => (σ 1 i : ℝ)) - q') ^ 2)
  have h12 := h9.trans (h7.trans (mul_le_mul_of_nonneg_left h11 hC))
  have h14 := mul_le_mul_of_nonneg_left (add_le_add h10 (h8.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left h12 (by norm_num : (0 : ℝ) ≤ 8)) _))) hK.le
  have h15 : K * (1 / ((N : ℝ) + 1) + (4 * ε / 2 * U + 8 * (C * (1 / (c * (N + 1)))))) =
      K / (N + 1) + U / 2 + 8 * K * C / c / (N + 1) := by
    rw [hε]
    field_simp
    ring
  have h16 : (4 * K + 16 * K * C / c) / ((N : ℝ) + 1) =
      2 * (K / (N + 1) + K / (N + 1) + 8 * K * C / c / (N + 1)) := by ring
  rw [h15] at h14
  rw [h16]
  linarith

/-- **A locally uniform bound for the second moment of the overlap.** Let `h > 0`, let
`q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition. There is a constant
`K` such that `𝔼 ⟨(R₁₂ - q')²⟩ ≤ K / (N + 1)` for the SK model with `N + 1` spins at the parameters
`(β', h')`, for every `N` and for all solutions `(β', h', q')` of the fixed point equation in a
neighbourhood of `(β, h, q)`. -/
theorem exists_eventually_sk_overlap_second_moment_le_of_almeidaThouless_lt_one {β h q : ℝ}
    (hh : 0 < h) (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ K ≥ 0, ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (β, h, q),
      ∫ z, Real.tanh (x.1 * √x.2.2 * z + x.2.1) ^ 2 ∂gaussianReal 0 1 = x.2.2 →
      ∀ (N : ℕ) (ν : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
        (_ : skReplicaAverage% N x.1 x.2.1 ν 2),
      ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ)) - x.2.2) ^ 2) ≤ K / (N + 1) := by
  obtain ⟨δ, hδ, hmargin⟩ := exists_pos_eventually_almeidaThouless_le hAT
  obtain ⟨K, hK, hrem⟩ := exists_forall_sk_overlap_second_moments_remainders (β ^ 2 + 1) hδ
  have hε0 : 0 < (4 * K)⁻¹ := by positivity
  obtain ⟨c, hc, C, hC, htail⟩ :=
    exists_eventually_sk_overlap_tail_le_of_almeidaThouless_lt_one hh hfix hAT hε0
  have e1 : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (β, h, q), x.1 ^ 2 ≤ β ^ 2 + 1 :=
    (continuous_fst.pow 2).continuousAt.eventually_le_const (by simp)
  have e2 : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (β, h, q), |x.2.2 - q| ≤ (4 * K)⁻¹ :=
    ((continuous_snd.snd.sub continuous_const).abs).continuousAt.eventually_le_const
      (by simpa using hε0)
  have e3 := (((continuous_fst.prodMk continuous_snd.fst).tendsto (β, h, q)).eventually htail)
  refine ⟨4 * K + 16 * K * C / c, by positivity, ?_⟩
  filter_upwards [e1, e2, e3, hmargin] with x h1 h2 h3 h4 hx N ν hν
  obtain ⟨β', h', q'⟩ := x
  dsimp only at h1 h2 h3 h4 hx hν ⊢
  have hM : (0 : ℝ) < N + 1 := by positivity
  have hqq := qhat_le_of_fixedPoint β' q' h' _ hx rfl
  rw [integral_one_sub_tanh_sq_sq_eq, hx] at h4
  set qhat := ∫ z, Real.tanh (β' * √q' * z + h') ^ 4 ∂gaussianReal 0 1 with hqhat
  have h5 : β' ^ 2 * (1 - 4 * q' + 3 * qhat) ≤ β' ^ 2 * (1 - 2 * q' + qhat) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  obtain ⟨ν₄, hν₄⟩ : ∃ ν₄ : ((Fin 4 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, skReplicaAverage% N β' h' ν₄ 4 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨hV, hR⟩ := hrem h1 hx hqhat.symm (le_trans (by linarith) (le_abs_self _))
    (le_trans (by linarith) (le_abs_self _)) rfl
  have h6 := (abs_le.1 (hR N ν hν ν₄ hν₄).2).2
  have h7 := h3 N ν hν
  have h8 := div_le_div_of_nonneg_right ((le_abs_self _).trans hV) hM.le
  exact sk_overlap_second_moment_le_of_remainder_of_tail hK hc hC (abs_fixedPoint_le_one hx) h2 hν
    (by linarith) h7

/-- **The overlap and the magnetization at rate `1 / N`, locally uniformly.** Let `h > 0`, let
`q = 𝔼 tanh² (β √q Z + h)`, and assume the strict de Almeida–Thouless condition. There is a constant
`C` such that, for every `N` and for all solutions `(β', h', q')` of the fixed point equation in a
neighbourhood of `(β, h, q)`, the SK model with `N + 1` spins at `(β', h')` satisfies
`|𝔼 ⟨R₁₂²⟩ - q'²| ≤ C / (N + 1)` and `|𝔼 ⟨σ_{N+1}⟩ - 𝔼 tanh (β' √q' Z + h')| ≤ C / (N + 1)`. -/
theorem exists_eventually_abs_sk_avg_overlap_sq_sub_le_of_almeidaThouless_lt_one {β h q : ℝ}
    (hh : 0 < h) (hfix : ∫ z, Real.tanh (β * √q * z + h) ^ 2 ∂gaussianReal 0 1 = q)
    (hAT : β ^ 2 * ∫ z, (1 - Real.tanh (β * √q * z + h) ^ 2) ^ 2 ∂gaussianReal 0 1 < 1) :
    ∃ C ≥ 0, ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (β, h, q),
      ∫ z, Real.tanh (x.1 * √x.2.2 * z + x.2.1) ^ 2 ∂gaussianReal 0 1 = x.2.2 →
      ∀ (N : ℕ) (ν₂ : ((Fin 2 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
        (_ : skReplicaAverage% N x.1 x.2.1 ν₂ 2)
        (ν₁ : ((Fin 1 → Fin (N + 1) → ℤˣ) → ℝ) → ℝ) (_ : skReplicaAverage% N x.1 x.2.1 ν₁ 1),
      |ν₂ (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ 1 i : ℝ))) ^ 2) - x.2.2 ^ 2| ≤ C / (N + 1) ∧
      |ν₁ (fun σ => ((σ 0 (Fin.last N) : ℤˣ) : ℝ)) -
        ∫ z, Real.tanh (x.1 * √x.2.2 * z + x.2.1) ∂gaussianReal 0 1| ≤ C / (N + 1) := by
  obtain ⟨δ, hδ, hmargin⟩ := exists_pos_eventually_almeidaThouless_le hAT
  obtain ⟨K, hK, hsecond⟩ :=
    exists_eventually_sk_overlap_second_moment_le_of_almeidaThouless_lt_one hh hfix hAT
  obtain ⟨K₁, hK₁, h1⟩ := exists_forall_abs_sk_avg_prod_last_spin_sub_le (β ^ 2 + 1) hδ 1
  obtain ⟨K₂, hK₂, h2⟩ := exists_forall_abs_sk_avg_prod_last_spin_sub_le (β ^ 2 + 1) hδ 2
  have e1 : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (β, h, q), x.1 ^ 2 ≤ β ^ 2 + 1 :=
    (continuous_fst.pow 2).continuousAt.eventually_le_const (by simp)
  refine ⟨K + 2 * (K₂ * (K + 1)) + K₁ * (K + 1), by positivity, ?_⟩
  filter_upwards [e1, hmargin, hsecond] with x hB h4 h5 hx N ν₂ hν₂ ν₁ hν₁
  obtain ⟨β', h', q'⟩ := x
  dsimp only at hB h4 h5 hx hν₂ hν₁ ⊢
  have hM : (0 : ℝ) < N + 1 := by positivity
  have hqq := qhat_le_of_fixedPoint β' q' h' _ hx rfl
  rw [integral_one_sub_tanh_sq_sq_eq, hx] at h4
  have hD : δ ≤ |1 - β' ^ 2 * (1 - 4 * q' +
      3 * ∫ z, Real.tanh (β' * √q' * z + h') ^ 4 ∂gaussianReal 0 1)| := by
    refine le_trans ?_ (le_abs_self _)
    have := mul_le_mul_of_nonneg_left (show 1 - 4 * q' + 3 * ∫ z, Real.tanh (β' * √q' * z + h') ^ 4
      ∂gaussianReal 0 1 ≤ 1 - 2 * q' + ∫ z, Real.tanh (β' * √q' * z + h') ^ 4 ∂gaussianReal 0 1 by
        linarith) (sq_nonneg β')
    linarith
  have hU := h5 hx N ν₂ hν₂
  have h6 := h1 hB hx hD N ν₁ hν₁ ν₂ hν₂
  have h7 := h2 hB hx hD N ν₂ hν₂ ν₂ hν₂
  simp only [Fin.prod_univ_one, pow_one, Fin.prod_univ_two, hx] at h6 h7
  obtain ⟨hadd, hsmul, -, hconst⟩ := sk_replica_avg_calculus N 2 β' h' ν₂ hν₂
  have h8 := sk_overlap_mul_eq_last_site_of_perm N 2 β' h' 0 ν₂ hν₂ 0 1 (fun _ => 1)
    fun _ _ => rfl
  simp only [mul_one, sub_zero] at h8
  rw [← h8] at h7
  set R : (Fin 2 → Fin (N + 1) → ℤˣ) → ℝ := fun σ => (N + 1 : ℝ)⁻¹ *
    ((fun i : Fin (N + 1) => (σ 0 i : ℝ)) ⬝ᵥ fun i : Fin (N + 1) => (σ 1 i : ℝ))
  set U := ν₂ (fun σ => (R σ - q') ^ 2)
  have h9 : ν₂ (fun σ => R σ ^ 2) - q' ^ 2 = U + 2 * q' * (ν₂ R - q') := by
    have i1 := hadd (fun σ => (R σ - q') ^ 2) fun σ => 2 * q' * R σ + -q' ^ 2
    have i2 := hadd (fun σ => 2 * q' * R σ) fun _ => -q' ^ 2
    rw [i2, hsmul, hconst] at i1
    have i3 : (fun σ => R σ ^ 2) =
        fun σ => (R σ - q') ^ 2 + (2 * q' * R σ + -q' ^ 2) := funext fun σ => by ring
    rw [i3, i1]
    ring
  have hq' := fixedPoint_mem_Icc hx
  have h10 : U + 1 / ((N : ℝ) + 1) ≤ (K + 1) / (N + 1) := by
    rw [add_div]
    exact add_le_add_left hU _
  have h11 := h7.trans (mul_le_mul_of_nonneg_left h10 hK₂)
  have h12 := h6.trans (mul_le_mul_of_nonneg_left h10 hK₁)
  have hU0 : 0 ≤ U := sk_avg_nonneg N β' h' 2 ν₂ hν₂ _ fun _ => sq_nonneg _
  have h13 : |2 * q' * (ν₂ R - q')| ≤ 2 * (K₂ * ((K + 1) / (N + 1))) := by
    rw [abs_mul, abs_of_nonneg (by linarith [hq'.1])]
    exact mul_le_mul (by linarith [hq'.2]) h11 (abs_nonneg _) zero_le_two
  have h14 : (K + 2 * (K₂ * (K + 1)) + K₁ * (K + 1)) / ((N : ℝ) + 1) =
      K / (N + 1) + 2 * (K₂ * ((K + 1) / (N + 1))) + K₁ * ((K + 1) / (N + 1)) := by ring
  have h15 : 0 ≤ K / ((N : ℝ) + 1) := by positivity
  have h16 : 0 ≤ K₁ * ((K + 1) / ((N : ℝ) + 1)) := by positivity
  have h17 : 0 ≤ K₂ * ((K + 1) / ((N : ℝ) + 1)) := by positivity
  rw [h9, h14]
  refine ⟨?_, by linarith⟩
  have h18 := abs_add_le U (2 * q' * (ν₂ R - q'))
  rw [abs_of_nonneg hU0] at h18
  linarith

end SpinGlasses
