/-
Copyright (c) 2027 Anh Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.LowRankRidgeless
import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
import LeanMachineLearning.ForMathlib.Order.Filter.DiagonalChoice
import LeanMachineLearning.ForMathlib.Order.TendstoBiSup
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.LinearImageQuadForm
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.GaussianProduct
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.OrthogonalInvariance
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.Ridge.RidgeEffectiveRegularization
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GaussianProductSingularValue
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GaussianSamplesStatistics
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.LowRankRandomLayers
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomMatrixFoundations

/-!
# The minimum norm risk of one Gaussian layer on structured data

The data have covariance `S = M²`, with `M` symmetric and `s₀ ≤ S ≤ s₁`, and the features are
`A = M G / √r`, with `G` a `d × r` standard Gaussian matrix. The target is `θ = M w / √d` with `w`
standard Gaussian. In the proportional regime `p / r → q < 1`, `d / r → β ≠ 1`, the risk of the
minimum
norm interpolant converges in probability to
`p ν / (d (1 - p / r)) + σ² ((1 - μ₀) / μ₀ + (p / r) / (1 - p / r))`,
where `tr (S (S + ν)⁻¹) = p` and `μ₀ = 1 - tr ((S (S + ν)⁻¹)²) / p`.

## Main results

* `LinearRegression.DoubleDescent.exists_tendsto_measure_structuredLowRankRisk`

## References

* J. A. Zavatone-Veth, *Statistical mechanics of learning in neural networks*, PhD thesis,
  Corollary 12.3.4 and formula (12.27), first case, at depth one; derived there with the replica
  method.
-/

public section

open Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal Topology Matrix.Norms.L2Operator

namespace LinearRegression.DoubleDescent

local notation "γ[" a ", " b "]" => Measure.pi fun _ : Fin a => Measure.pi fun _ : Fin b =>
  gaussianReal 0 1

local notation "γ[" a "]" => Measure.pi fun _ : Fin a => gaussianReal 0 1

/-- Bounds on the effective penalty of a covariance `S = M²` with `s₀ ≤ S ≤ s₁`: it is bounded above
and below, and the second trace of `Q = S (S + ν)⁻¹` stays away from `tr Q`. -/
private lemma bounds_of_trace_eq {d p : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {s0 s1 ρ ν : ℝ}
    (hM : Mᵀ = M) (hs0 : 0 < s0) (hlo : ∀ y, s0 * (y ⬝ᵥ y) ≤ (M *ᵥ y) ⬝ᵥ (M *ᵥ y))
    (hhi : ‖M‖ ^ 2 ≤ s1) (hp : 0 < p) (hρ : 0 < ρ) (hpd : (p : ℝ) ≤ ρ * d) (hν : 0 < ν)
    (heq : (M * M * (M * M + ν • 1)⁻¹).trace = p) :
    s0 * (1 - ρ) / ρ ≤ ν ∧ ν ≤ s1 * d / p ∧
      (M * M * (M * M + ν • 1)⁻¹ * (M * M * (M * M + ν • 1)⁻¹)).trace ≤
        s1 / (s1 + ν) * p := by
  have hS : (M * M).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose M
    rwa [conjTranspose_eq_transpose_of_trivial, hM] at h
  set e := hS.isHermitian.eigenvalues with he
  have heig (i : Fin d) : e i ∈ Icc s0 s1 := by
    set v : Fin d → ℝ := (hS.isHermitian.eigenvectorBasis i).ofLp with hv
    have hvv : v ⬝ᵥ v = 1 := by
      have h := hS.isHermitian.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
      simpa only [dotProduct, hv, Real.norm_eq_abs, sq_abs, ← sq] using h
    have hq : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = e i := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hM, mulVec_mulVec,
        hS.isHermitian.mulVec_eigenvectorBasis i, smul_dotProduct, ← hv, hvv, smul_eq_mul,
        mul_one]
    have hup := M.mulVec_dotProduct_mulVec_self_le v
    have h1 := hlo v
    rw [hvv, mul_one, hq] at h1
    rw [hvv, mul_one, hq] at hup
    exact ⟨h1, hup.trans hhi⟩
  have hsum : ∑ i, e i / (e i + ν) = p := (hS.trace_mul_inv_add_smul_one hν).symm.trans heq
  have hpos (i : Fin d) : 0 < e i + ν := by linarith [(heig i).1]
  refine ⟨le_of_sum_div_add_eq hs0 (fun i => (heig i).1) hp hρ hpd hν hsum, ?_, ?_⟩
  · rw [le_div_iff₀ (Nat.cast_pos.2 hp)]
    have h : (p : ℝ) ≤ d * (s1 / ν) := by
      refine hsum.symm.le.trans ((Finset.sum_le_card_nsmul _ _ (s1 / ν) fun i _ => ?_).trans_eq
        (by simp))
      exact div_le_div₀ ((hs0.le.trans (heig i).1).trans (heig i).2) (heig i).2 hν
        (by linarith [(heig i).1])
    have := mul_le_mul_of_nonneg_left h hν.le
    rwa [show ν * (d * (s1 / ν)) = s1 * d by field_simp] at this
  · have h2 : (M * M * (M * M + ν • 1)⁻¹ * (M * M * (M * M + ν • 1)⁻¹)).trace =
        ∑ i, (e i / (e i + ν)) ^ 2 := by
      rw [← sq]
      exact hS.isHermitian.trace_mul_inv_add_smul_one_pow (fun i => (hpos i).ne') 2
    rw [h2, ← hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ e i / (e i + ν) := div_nonneg (hs0.le.trans (heig i).1) (hpos i).le
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ h0
    have h1 := (heig i).2
    rw [div_le_div_iff₀ (hpos i) (by linarith [(heig i).1])]
    nlinarith [mul_le_mul_of_nonneg_right h1 hν.le]

/-- If `a - a' → 0` and `b - b' → 0` with `a' ≤ 1 - c` and `b'` bounded, then the risk equivalents
`b / (1 - a) + σ² a / (1 - a)` of `(a, b)` and `(a', b')` differ by `o(1)`. -/
private lemma tendsto_equivalent_sub {a a' b b' : ℕ → ℝ} {c B : ℝ} (σ_sq : ℝ) (hc : 0 < c)
    (ha : Tendsto (fun k => a k - a' k) atTop (𝓝 0))
    (hb : Tendsto (fun k => b k - b' k) atTop (𝓝 0)) (ha' : ∀ᶠ k in atTop, a' k ≤ 1 - c)
    (ha'0 : ∀ᶠ k in atTop, 0 ≤ a' k) (hb' : ∀ᶠ k in atTop, |b' k| ≤ B) :
    Tendsto (fun k => (b k / (1 - a k) + σ_sq * (a k / (1 - a k))) -
      (b' k / (1 - a' k) + σ_sq * (a' k / (1 - a' k)))) atTop (𝓝 0) := by
  have hlt : ∀ᶠ k in atTop, a k - a' k < c / 2 := ha.eventually_lt_const (half_pos hc)
  have hden : ∀ᶠ k in atTop, c / 2 ≤ 1 - a k ∧ c ≤ 1 - a' k := by
    filter_upwards [hlt, ha'] with k h1 h2
    constructor <;> linarith
  have hinv : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun k => (1 - a k)⁻¹ * (1 - a' k)⁻¹) := by
    refine isBoundedUnder_of_eventually_le (a := (c / 2)⁻¹ * c⁻¹) (hden.mono fun k hk => ?_)
    have h1 : 0 < 1 - a k := (half_pos hc).trans_le hk.1
    have h2 : 0 < 1 - a' k := hc.trans_le hk.2
    rw [Function.comp_apply, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (inv_anti₀ (half_pos hc) hk.1) (inv_anti₀ hc hk.2) (by positivity)
      (by positivity)
  have hbd : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun k => 1 - a' k) := by
    refine isBoundedUnder_of_eventually_le (a := 1) ?_
    filter_upwards [ha', ha'0] with k h1 h2
    rw [Function.comp_apply, Real.norm_of_nonneg (by linarith)]
    linarith
  have hb'' : IsBoundedUnder (· ≤ ·) atTop (norm ∘ b') :=
    isBoundedUnder_of_eventually_le (a := B) hb'
  have h1 := hb.zero_mul_isBoundedUnder_le hbd
  have h2 : Tendsto (fun k => b' k * (a k - a' k)) atTop (𝓝 0) := by
    refine (ha.zero_mul_isBoundedUnder_le hb'').congr fun k => mul_comm _ _
  have h3 := ((h1.add h2).add (ha.const_mul σ_sq))
  rw [mul_zero, add_zero, add_zero] at h3
  refine (h3.zero_mul_isBoundedUnder_le hinv).congr' (hden.mono fun k hk => ?_)
  have h1 : (1 : ℝ) - a k ≠ 0 := ((half_pos hc).trans_le hk.1).ne'
  have h2 : (1 : ℝ) - a' k ≠ 0 := (hc.trans_le hk.2).ne'
  field_simp
  ring

/-- Chebyshev's inequality for a normalised Gaussian quadratic form, uniformly in the matrix. -/
private lemma measure_le_abs_quadForm_sub_trace_le {d : ℕ} (hd : 0 < d)
    (B : Matrix (Fin d) (Fin d) ℝ) {b δ : ℝ} (hB : ‖B‖ ≤ b) (hδ : 0 < δ) :
    γ[d] {w | δ ≤ |(w ⬝ᵥ (B *ᵥ w) - B.trace) / d|} ≤
      ENNReal.ofReal (2 * b ^ 2 / (d * δ ^ 2)) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hset : {w : Fin d → ℝ | δ ≤ |(w ⬝ᵥ (B *ᵥ w) - B.trace) / d|} =
      {w | d * δ ≤ |w ⬝ᵥ (B *ᵥ w) - B.trace|} := by
    ext w
    simp only [Set.mem_ofPred_eq, abs_div, Nat.abs_cast, le_div_iff₀ hd0, mul_comm]
  rw [hset, ← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal
    ((measureReal_le_abs_quadForm_sub_trace B (mul_pos hd0 hδ)).trans ?_)
  have h := (sum_sq_apply_le_card_mul_sq_norm B).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hB 2) (Nat.cast_nonneg _))
  rw [Fintype.card_fin] at h
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h zero_le_two)
    (sq_nonneg _)).trans_eq ?_
  field_simp

/-- The deterministic values of the statistics for the rescaled covariance `S' = S / (ν (1 - q))` at
ridge `1`, where `ν' = (1 - q)⁻¹`, in terms of `Q = S (S + ν)⁻¹`. -/
private lemma rescaled_values {d : ℕ} {S S' T' Q : Matrix (Fin d) (Fin d) ℝ} {ν q : ℝ}
    (hS : S.PosSemidef) (hν : 0 < ν) (hq : q < 1) (hS' : S' = (ν * (1 - q))⁻¹ • S)
    (hT' : T' = (S' + (1 - q)⁻¹ • 1)⁻¹) (hQ : Q = S * (S + ν • 1)⁻¹) :
    (1 - q)⁻¹ * T'.trace = (d - Q.trace) / ν * ν ∧
      (S' * T' ^ 2).trace = (1 - q) * (Q.trace - (Q * Q).trace) ∧
      (S' * S' * T' ^ 2).trace = (Q * Q).trace ∧
      (T' * S' * T').trace = (S' * T' ^ 2).trace ∧ (S' * T' * S' * T').trace = (Q * Q).trace := by
  set R0 := (S + ν • 1)⁻¹ with hR0
  have hq' : (1 - q) ≠ 0 := (sub_pos.2 hq).ne'
  set lam := ν * (1 - q) with hlam
  have hlam0 : lam ≠ 0 := mul_ne_zero hν.ne' hq'
  have hu : IsUnit (S + ν • (1 : Matrix (Fin d) (Fin d) ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (hS.isUnit_add_smul_one hν)
  have hT : T' = lam • R0 := by
    rw [hT']
    refine Matrix.inv_eq_right_inv ?_
    have e : S' + (1 - q)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) = lam⁻¹ • (S + ν • 1) := by
      rw [hS', smul_add, smul_smul, hlam, mul_inv, mul_comm ν⁻¹, mul_assoc, inv_mul_cancel₀ hν.ne',
        mul_one]
    rw [e, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam0, one_smul, hR0,
      Matrix.mul_nonsing_inv _ hu]
  have hST : S' * T' = Q := by
    rw [hS', hT, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam0, one_smul, hQ]
  obtain ⟨hres, -, -⟩ := hS.smul_inv_add_smul_one_facts hν
  rw [← hR0, ← hQ] at hres
  have hcomm : R0 * S = S * R0 := hS.inv_add_smul_one_mul_comm hν
  have hQQ : S' * S' * T' ^ 2 = Q * Q := by
    have h : S' * T' = T' * S' := by
      rw [hS', hT, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, hcomm,
        smul_comm]
    rw [← hST, sq]
    calc S' * S' * (T' * T') = S' * (S' * T') * T' := by simp only [Matrix.mul_assoc]
      _ = S' * (T' * S') * T' := by rw [h]
      _ = S' * T' * (S' * T') := by simp only [Matrix.mul_assoc]
  have hST2 : (S' * T' ^ 2).trace = (1 - q) * (Q.trace - (Q * Q).trace) := by
    have h : Q * R0 = ν⁻¹ • (Q - Q * Q) := by
      rw [eq_inv_smul_iff₀ hν.ne', ← Matrix.mul_smul, hres, Matrix.mul_sub, Matrix.mul_one]
    rw [sq, ← Matrix.mul_assoc, hST, hT, Matrix.mul_smul, h, trace_smul, trace_smul, trace_sub,
      smul_eq_mul, smul_eq_mul, hlam]
    field_simp
  refine ⟨?_, hST2, by rw [hQQ], ?_, ?_⟩
  · have h := congrArg Matrix.trace hres
    rw [trace_smul, trace_sub, trace_one, Fintype.card_fin, smul_eq_mul] at h
    rw [hT, trace_smul, smul_eq_mul, div_mul_cancel₀ _ hν.ne', ← h, hlam]
    field_simp
  · rw [Matrix.mul_assoc, trace_mul_comm, sq, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc (S' * T'), hST]

/-- **The two traces at one point.** Let `K' = U diag(x) Uᵀ` be the rescaled feature covariance and
`R` its resolvent at ridge `1`. If `tr R / d` and `tr (K' R²) / d` are within `e` of their
deterministic values, then `tr (K' R)` and `tr ((K' R)²)` are close to their limits. -/
private lemma statistics_trace_bounds {d m r p : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {ν q e : ℝ}
    (hM : Mᵀ = M) (hd : 0 < d) (hν : 0 < ν) (hq : q < 1)
    (htr : (M * M * (M * M + ν • 1)⁻¹).trace = p) {x : Fin m → ℝ} (hx : ∀ i, 0 < x i)
    {U : Matrix (Fin d) (Fin m) ℝ} (hU : Uᵀ * U = 1)
    {S' T' K R : Matrix (Fin d) (Fin d) ℝ} (hS' : S' = (ν * (1 - q))⁻¹ • (M * M))
    (hT' : T' = (S' + (1 - q)⁻¹ • 1)⁻¹) (hK : K = U * diagonal x * Uᵀ) (hR : R = (K + 1)⁻¹)
    (h1 : |R.trace / d - (1 - q)⁻¹ * T'.trace / d| ≤ e)
    (h2 : |(K * R ^ 2).trace / d - (S' * T' ^ 2).trace / d *
      (1 - (S' * S' * T' ^ 2).trace / r)⁻¹| ≤ e) :
    |∑ i, x i / (x i + 1) - p| ≤ d * e ∧
      |∑ i, (x i / (x i + 1)) ^ 2 - (p - (1 - q) *
        (p - (M * M * (M * M + ν • 1)⁻¹ * (M * M * (M * M + ν • 1)⁻¹)).trace) /
        (1 - (M * M * (M * M + ν • 1)⁻¹ * (M * M * (M * M + ν • 1)⁻¹)).trace / r))| ≤
          2 * (d * e) := by
  have hS : (M * M).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose M
    rwa [conjTranspose_eq_transpose_of_trivial, hM] at h
  obtain ⟨v1, v2, v3, -, -⟩ := rescaled_values hS hν hq hS' hT' rfl
  set Q := M * M * (M * M + ν • 1)⁻¹ with hQ
  set τ := (Q * Q).trace with hτ
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨t1, t2, -⟩ := lowRank_resolvent_statistics hU hx one_pos hK 0
  have hKps : K.PosSemidef := by
    rw [hK]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (PosSemidef.diagonal fun i => (hx i).le).mul_mul_conjTranspose_same U
  obtain ⟨hres, hRt, -⟩ := hKps.smul_inv_add_smul_one_facts one_pos
  simp only [one_smul, ← hR] at hres hRt t1 t2
  have hKR : (K * R).trace = ∑ i, x i / (x i + 1) := t1
  have hKR2 : (K * R ^ 2).trace = ∑ i, x i / (x i + 1) - ∑ i, (x i / (x i + 1)) ^ 2 := by
    have e1 : K * R ^ 2 = K * R - K * R * (K * R) :=
      calc K * R ^ 2 = K * R * R := by rw [sq, Matrix.mul_assoc]
        _ = K * R * (1 - K * R) := by rw [← hres]
        _ = K * R - K * R * (K * R) := by rw [Matrix.mul_sub, Matrix.mul_one]
    rw [e1, trace_sub, hKR, t2]
    simp only [div_pow]
  have htrR : R.trace = d - ∑ i, x i / (x i + 1) := by
    rw [hres, trace_sub, trace_one, Fintype.card_fin, hKR]
  have hb : ∀ {y z : ℝ}, |y / d - z / d| ≤ e → |y - z| ≤ d * e := fun h => by
    rwa [← sub_div, abs_div, abs_of_pos hd0, div_le_iff₀ hd0, mul_comm] at h
  have hA : |∑ i, x i / (x i + 1) - p| ≤ d * e := by
    rw [v1, div_mul_cancel₀ _ hν.ne', htr, htrR] at h1
    have h := hb h1
    rwa [abs_sub_comm, show (d : ℝ) - p - (d - ∑ i, x i / (x i + 1)) =
      ∑ i, x i / (x i + 1) - p by ring, abs_sub_comm, abs_sub_comm] at h
  refine ⟨hA, ?_⟩
  rw [v2, v3, htr, hKR2, div_mul_eq_mul_div, ← div_eq_mul_inv] at h2
  have h := hb h2
  have := abs_sub_le (∑ i, (x i / (x i + 1)) ^ 2)
    ((∑ i, x i / (x i + 1)) - (1 - q) * (p - τ) / (1 - τ / r))
    ((p : ℝ) - (1 - q) * (p - τ) / (1 - τ / r))
  rw [sub_sub_sub_cancel_right] at this
  refine this.trans (le_of_le_of_eq (add_le_add (?_ : _ ≤ (d : ℝ) * e) hA) (by ring))
  rwa [abs_sub_comm, sub_right_comm]

/-- **The quadratic form at one point.** If `tr (R S' R) / d` is within `e` of its deterministic
value and `wᵀ B w / d`, with `B = M R² M`, is within `e` of `tr B / d`, then `|R θ|²`, with
`θ = M w / √d`, is close to its limit. -/
private lemma statistics_bias_bound {d r p : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {ν q e : ℝ}
    (hM : Mᵀ = M) (hd : 0 < d) (hν : 0 < ν) (hq : q < 1)
    (htr : (M * M * (M * M + ν • 1)⁻¹).trace = p) (w : Fin d → ℝ)
    {S' T' R : Matrix (Fin d) (Fin d) ℝ} (hS' : S' = (ν * (1 - q))⁻¹ • (M * M))
    (hT' : T' = (S' + (1 - q)⁻¹ • 1)⁻¹) (hRt : Rᵀ = R)
    (h3 : |(R * S' * R).trace / d - (1 - q)⁻¹ ^ 2 * ((T' * S' * T').trace / d) /
      (1 - (S' * T' * S' * T').trace / r)| ≤ e)
    (h4 : |(w ⬝ᵥ ((M * R * R * M) *ᵥ w) - (M * R * R * M).trace) / d| ≤ e) :
    |(R *ᵥ ((√d)⁻¹ • (M *ᵥ w))) ⬝ᵥ (R *ᵥ ((√d)⁻¹ • (M *ᵥ w))) -
        ν * (p - (M * M * (M * M + ν • 1)⁻¹ * (M * M * (M * M + ν • 1)⁻¹)).trace) /
          (d * (1 - (M * M * (M * M + ν • 1)⁻¹ * (M * M * (M * M + ν • 1)⁻¹)).trace / r))| ≤
        (1 + ν * (1 - q)) * e := by
  have hS : (M * M).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose M
    rwa [conjTranspose_eq_transpose_of_trivial, hM] at h
  obtain ⟨-, v2, -, v4, v5⟩ := rescaled_values hS hν hq hS' hT' rfl
  set Q := M * M * (M * M + ν • 1)⁻¹ with hQ
  set τ := (Q * Q).trace with hτ
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hq' : (1 - q) ≠ 0 := (sub_pos.2 hq).ne'
  have hB : (M * R * R * M).trace = ν * (1 - q) * (R * S' * R).trace := by
    have e1 : R * S' * R = (ν * (1 - q))⁻¹ • (R * M * (M * R)) := by
      rw [hS', Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    rw [e1, trace_smul, smul_eq_mul, mul_inv_cancel_left₀ (mul_ne_zero hν.ne' hq'),
      trace_mul_comm (R * M)]
    simp only [Matrix.mul_assoc]
  have hθ : (R *ᵥ ((√d)⁻¹ • (M *ᵥ w))) ⬝ᵥ (R *ᵥ ((√d)⁻¹ • (M *ᵥ w))) =
      w ⬝ᵥ ((M * R * R * M) *ᵥ w) / d := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← mul_inv, Real.mul_self_sqrt hd0.le, inv_mul_eq_div]
    congr 1
    have hRt' : Rᵀ = R := by simpa using hRt
    conv_rhs => rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, hM, dotProduct_mulVec, ← mulVec_transpose, hRt]
  have h5 : |(M * R * R * M).trace / d - ν * (p - τ) / (d * (1 - τ / r))| ≤
      ν * (1 - q) * e := by
    have h := mul_le_mul_of_nonneg_left h3 (mul_pos hν (sub_pos.2 hq)).le
    rw [← abs_of_pos (mul_pos hν (sub_pos.2 hq)), ← abs_mul, abs_of_pos
      (mul_pos hν (sub_pos.2 hq))] at h
    refine le_of_eq_of_le (congrArg _ ?_) h
    rw [hB, v4, v2, v5, htr]
    field_simp
  rw [hθ]
  rw [sub_div] at h4
  refine (abs_sub_le _ ((M * R * R * M).trace / d) _).trans ?_
  linarith

/-- The limit of the bias: `b / (1 - a) = p ν / (d (1 - q))`, with `t = tr Q² / p`. -/
private lemma equivalent_bias_eq {p d ν q t : ℝ} (hd : d ≠ 0) (hq : 1 - q ≠ 0) (ht : 1 - t ≠ 0)
  (hqt : 1 - q * t ≠ 0) :
  ν * (p * (1 - t)) / (d * (1 - q * t)) / ((1 - q) * (1 - t) / (1 - q * t)) =
    p * ν / (d * (1 - q)) := by
  field_simp
  rw [mul_comm t q]
  exact mul_div_cancel_right₀ _ hqt

/-- The limit of the noise term: `a / (1 - a) = t / (1 - t) + q / (1 - q)`. -/
private lemma equivalent_noise_eq {q t : ℝ} (hq : 1 - q ≠ 0) (ht : 1 - t ≠ 0)
  (hqt : 1 - q * t ≠ 0) :
  (1 - (1 - q) * (1 - t) / (1 - q * t)) / (1 - (1 - (1 - q) * (1 - t) / (1 - q * t))) =
    t / (1 - t) + q / (1 - q) := by
  rw [sub_sub_cancel]
  field_simp
  ring

/-- If `∑ i, x i / (x i + 1)` is within `o(r)` of `p`, then for large `k` some penalty `κ` solves
`∑ i, x i / (x i + κ) = p`, and `κ → 1`. -/
private lemma exists_penalty_tendsto_one {d r p : ℕ → ℕ} {a0 a1 D : ℝ} {e : ℕ → ℝ} (ha0 : 0 < a0)
    (x : ∀ k, Fin (r k) → ℝ) (hx : ∀ k i, x k i ∈ Icc a0 a1) (hr0 : ∀ k, 0 < r k)
    (hD : ∀ k, (d k : ℝ) / r k ≤ D) (he : Tendsto e atTop (𝓝 0))
    (hA : ∀ k, |∑ i, x k i / (x k i + 1) - p k| ≤ d k * e k) :
    ∃ κ : ℕ → ℝ, (∀ᶠ k in atTop, 0 < κ k ∧ ∑ i, x k i / (x k i + κ k) = p k) ∧
      Tendsto (fun k => |κ k - 1|) atTop (𝓝 0) := by
  have hr0' (k : ℕ) : (0 : ℝ) < r k := Nat.cast_pos.2 (hr0 k)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun k => (d k : ℝ) / r k) :=
    isBoundedUnder_of_eventually_le (a := D) (.of_forall fun k => by
      rw [Function.comp_apply, Real.norm_of_nonneg (by positivity)]
      exact hD k)
  set δ : ℕ → ℝ := fun k => (d k : ℝ) / r k * e k with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    (he.zero_mul_isBoundedUnder_le hbdd).congr fun k => mul_comm _ _
  have hη : Tendsto (fun k => δ k * (a1 + 2) ^ 2 / a0) atTop (𝓝 0) := by
    simpa using (hδ0.mul_const ((a1 + 2) ^ 2)).div_const a0
  have hex (k : ℕ) : ∃ κ : ℝ, δ k * (a1 + 2) ^ 2 / a0 ≤ 1 / 2 →
      |κ - 1| ≤ δ k * (a1 + 2) ^ 2 / a0 ∧ ∑ i, x k i / (x k i + κ) = p k := by
    by_cases h : δ k * (a1 + 2) ^ 2 / a0 ≤ 1 / 2
    · have : Nonempty (Fin (r k)) := Fin.pos_iff_nonempty.1 (hr0 k)
      have hA' : |∑ i, x k i / (x k i + 1) - p k| ≤ Fintype.card (Fin (r k)) * δ k := by
        refine (hA k).trans_eq ?_
        have := (hr0' k).ne'
        rw [Fintype.card_fin, hδ]
        field_simp
      obtain ⟨κ, hκ⟩ := exists_sum_div_add_eq_of_abs_sub_le ha0 (hx k) hA' h
      exact ⟨κ, fun _ => hκ⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose κ hκ using hex
  have hev : ∀ᶠ k in atTop, |κ k - 1| ≤ δ k * (a1 + 2) ^ 2 / a0 ∧ |κ k - 1| ≤ 1 / 2 ∧
      ∑ i, x k i / (x k i + κ k) = p k := by
    filter_upwards [hη.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with k hk
    exact ⟨(hκ k hk).1, (hκ k hk).1.trans hk, (hκ k hk).2⟩
  exact ⟨κ, hev.mono fun k hk => ⟨by linarith [(abs_le.1 hk.2.1).1], hk.2.2⟩,
    squeeze_zero' (.of_forall fun k => abs_nonneg _) (hev.mono fun k hk => hk.1) hη⟩

/-- The normalised second trace at the penalty `κ → 1` tends to its limit. -/
private lemma tendsto_second_sub {d r p : ℕ → ℕ} {a0 D : ℝ} {e κ c : ℕ → ℝ} (ha0 : 0 ≤ a0)
    (x : ∀ k, Fin (r k) → ℝ) (hx : ∀ k i, a0 ≤ x k i) (hp0 : ∀ k, 0 < p k) (hrd : ∀ k, r k ≤ d k)
    (hdp : ∀ k, (d k : ℝ) / p k ≤ D) (he : Tendsto e atTop (𝓝 0))
    (hκ : ∀ᶠ k in atTop, 0 < κ k) (hκ1 : Tendsto (fun k => |κ k - 1|) atTop (𝓝 0))
    (hB : ∀ k, |∑ i, (x k i / (x k i + 1)) ^ 2 - (p k - c k)| ≤ 2 * (d k * e k)) :
    Tendsto (fun k => (∑ i, (x k i / (x k i + κ k)) ^ 2) / p k - (1 - c k / p k)) atTop
      (𝓝 0) := by
  have hp0' (k : ℕ) : (0 : ℝ) < p k := Nat.cast_pos.2 (hp0 k)
  have h0 : Tendsto (fun k => (|κ k - 1| + e k) * (2 * ((d k : ℝ) / p k))) atTop (𝓝 0) := by
    have h1 := hκ1.add he
    rw [add_zero] at h1
    refine h1.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a := 2 * D)
      (.of_forall fun k => ?_))
    rw [Function.comp_apply, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hdp k) zero_le_two
  refine squeeze_zero_norm' (hκ.mono fun k hk => ?_) h0
  have h1 := abs_sum_sq_div_add_sub_le (fun i => ha0.trans (hx k i)) hk
  rw [Fintype.card_fin] at h1
  have h2 : (r k : ℝ) * (2 * |κ k - 1|) ≤ d k * (2 * |κ k - 1|) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hrd k)) (by positivity)
  have h3 := (abs_sub_le _ (∑ i, (x k i / (x k i + 1)) ^ 2) _).trans
    (add_le_add (h1.trans h2) (hB k))
  have e1 : (∑ i, (x k i / (x k i + κ k)) ^ 2) / p k - (1 - c k / p k) =
      (∑ i, (x k i / (x k i + κ k)) ^ 2 - (p k - c k)) / p k := by
    have := (hp0' k).ne'
    field_simp
  rw [e1, Real.norm_eq_abs, abs_div, Nat.abs_cast, div_le_iff₀ (hp0' k)]
  refine h3.trans_eq ?_
  have := (hp0' k).ne'
  field_simp

/-- The bias at the penalty `κ → 1` tends to its limit. -/
private lemma tendsto_bias_sub {d : ℕ → ℕ} {h ν1 : ℝ} {e κ ν q b : ℕ → ℝ}
    (K : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ) (hK : ∀ k, (K k).PosSemidef)
    (θ : ∀ k, Fin (d k) → ℝ) (hθ : ∀ k, θ k ⬝ᵥ θ k ≤ h) (hν : ∀ k, 0 < ν k) (hν1 : ∀ k, ν k ≤ ν1)
    (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∀ k, q k ≤ 1) (he : Tendsto e atTop (𝓝 0))
    (hκ : ∀ᶠ k in atTop, 0 < κ k) (hκ1 : Tendsto (fun k => |κ k - 1|) atTop (𝓝 0))
    (hC : ∀ k, |((K k + 1)⁻¹ *ᵥ θ k) ⬝ᵥ ((K k + 1)⁻¹ *ᵥ θ k) - b k| ≤
      (1 + ν k * (1 - q k)) * e k) :
    Tendsto (fun k => (κ k • ((K k + κ k • 1)⁻¹ *ᵥ θ k)) ⬝ᵥ
      (κ k • ((K k + κ k • 1)⁻¹ *ᵥ θ k)) - b k) atTop (𝓝 0) := by
  have h0 := (hκ1.const_mul (4 * h)).add (he.norm.const_mul (1 + ν1))
  rw [mul_zero, norm_zero, mul_zero, add_zero] at h0
  refine squeeze_zero_norm' (hκ.mono fun k hk => ?_) h0
  have h1 := (hK k).abs_ridge_bias_sub_le hk (θ k) (hθ k)
  have h0q : 0 ≤ 1 - q k := sub_nonneg.2 (hq1 k)
  have hpos : 0 < 1 + ν k * (1 - q k) := by
    have := mul_nonneg (hν k).le h0q
    linarith
  have h2 : (1 + ν k * (1 - q k)) * e k ≤ (1 + ν1) * ‖e k‖ := by
    refine mul_le_mul (add_le_add_right ?_ 1) (Real.le_norm_self _)
      (nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hC k)) hpos)
      (by linarith [(hν k).le.trans (hν1 k)])
    exact (mul_le_of_le_one_right (hν k).le (sub_le_self _ (hq0 k))).trans (hν1 k)
  rw [Real.norm_eq_abs]
  refine (abs_sub_le _ (((K k + 1)⁻¹ *ᵥ θ k) ⬝ᵥ ((K k + 1)⁻¹ *ᵥ θ k)) _).trans ?_
  exact add_le_add (h1.trans_eq (by ring)) ((hC k).trans h2)

/-- Bounds on the limits `a' = 1 - (1 - q) (1 - t) / (1 - q t)` and
`b' = ν (p - τ) / (d (1 - τ / r))`, where `q = p / r` and `t = τ / p`. -/
private lemma limit_bounds {d r p : ℕ} {ρ c ν ν1 τ : ℝ} (hρ : ρ < 1) (hc : 0 < c) (hp : 0 < p)
    (hpr : (p : ℝ) ≤ ρ * r) (hr : 0 < r) (hpd : p ≤ d) (hν : 0 < ν) (hν1 : ν ≤ ν1) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ (1 - c) * p) :
    1 - (1 - (p : ℝ) / r) * (1 - τ / p) / (1 - τ / r) ≤ 1 - (1 - ρ) * c ∧
      0 ≤ 1 - (1 - (p : ℝ) / r) * (1 - τ / p) / (1 - τ / r) ∧
      |ν * (p - τ) / (d * (1 - τ / r))| ≤ ν1 / (1 - ρ) ∧ 1 - (p : ℝ) / r ≠ 0 ∧
      1 - τ / p ≠ 0 ∧ 1 - τ / r ≠ 0 := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hd0 : (0 : ℝ) < d := hp0.trans_le (Nat.cast_le.2 hpd)
  have h1 : (p : ℝ) / r ≤ ρ := (div_le_iff₀ hr0).2 hpr
  have h2 : 0 ≤ (p : ℝ) / r := by positivity
  have h3 : τ / p ≤ 1 - c := (div_le_iff₀ hp0).2 hτ
  have h4 : 0 ≤ τ / p := div_nonneg hτ0 hp0.le
  have hτp : τ ≤ p := hτ.trans (by nlinarith)
  have h5 : 1 - ρ ≤ 1 - τ / r := by
    have : τ / r ≤ (p : ℝ) / r := by gcongr
    linarith
  have h6 : 1 - τ / r ≤ 1 := sub_le_self _ (div_nonneg hτ0 hr0.le)
  have hD0 : 0 < 1 - τ / r := (sub_pos.2 hρ).trans_le h5
  have h7 : (1 - ρ) * c ≤ (1 - (p : ℝ) / r) * (1 - τ / p) :=
    mul_le_mul (by linarith) (by linarith) hc.le (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, hD0.ne'⟩
  · have h8 := h7.trans (le_div_self ((mul_nonneg (sub_pos.2 hρ).le hc.le).trans h7) hD0 h6)
    linarith
  · rw [sub_nonneg, div_le_one hD0]
    have e1 : τ / r = (p : ℝ) / r * (τ / p) := by field_simp
    rw [e1]
    have hq1 : (p : ℝ) / r ≤ 1 := h1.trans hρ.le
    nlinarith [mul_nonneg h2 (sub_nonneg.2 (h3.trans (by linarith : 1 - c ≤ 1))),
      mul_nonneg h4 (sub_nonneg.2 hq1)]
  · have h8 : (p : ℝ) - τ ≤ d := by linarith [(Nat.cast_le (α := ℝ)).2 hpd]
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hν.le (sub_nonneg.2 hτp)) (mul_nonneg hd0.le hD0.le)),
      div_le_div_iff₀ (mul_pos hd0 hD0) (sub_pos.2 hρ), mul_assoc]
    exact mul_le_mul hν1 (mul_le_mul h8 h5 (sub_pos.2 hρ).le hd0.le)
      (mul_nonneg (sub_nonneg.2 hτp) (sub_pos.2 hρ).le) (hν.le.trans hν1)
  · exact (by linarith : 0 < 1 - (p : ℝ) / r).ne'
  · exact (by linarith : 0 < 1 - τ / p).ne'

/-- The risk equivalent `p / (p - S) · b + σ² S / (p - S)` and its limit, written with `a = S / p`
and `a' = 1 - (1 - q) (1 - t) / (1 - q t)`. -/
private lemma equivalent_eq {d r p : ℕ} {σ_sq ν τ S b : ℝ} (hd : 0 < d) (hp : 0 < p) (hr : 0 < r)
    (hq : 1 - (p : ℝ) / r ≠ 0) (hμ : 1 - τ / p ≠ 0) (hD : 1 - τ / r ≠ 0) :
    (b / (1 - S / p) + σ_sq * (S / p / (1 - S / p))) -
      (ν * (p - τ) / (d * (1 - τ / r)) /
          (1 - (1 - (1 - (p : ℝ) / r) * (1 - τ / p) / (1 - τ / r))) +
        σ_sq * ((1 - (1 - (p : ℝ) / r) * (1 - τ / p) / (1 - τ / r)) /
          (1 - (1 - (1 - (p : ℝ) / r) * (1 - τ / p) / (1 - τ / r))))) =
    (p : ℝ) / (p - S) * b + σ_sq * (S / (p - S)) -
      (p * ν / (d * (1 - (p : ℝ) / r)) +
        σ_sq * ((τ / p) / (1 - τ / p) + ((p : ℝ) / r) / (1 - (p : ℝ) / r))) := by
  have hpn : (p : ℝ) ≠ 0 := (Nat.cast_pos.2 hp).ne'
  have hrn : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
  have hdn : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
  have e5 : τ / r = (p : ℝ) / r * (τ / p) := by field_simp
  have e6 : (p : ℝ) - τ = p * (1 - τ / p) := by field_simp
  have hqt : (1 : ℝ) - (p : ℝ) / r * (τ / p) ≠ 0 := e5 ▸ hD
  have e1 : (p : ℝ) / (p - S) = (1 - S / p)⁻¹ := by rw [one_sub_div hpn, inv_div]
  have e2 : S / (p - S) = S / p / (1 - S / p) := by
    rw [one_sub_div hpn, div_div_div_cancel_right₀ hpn]
  have e3 : ν * (p - τ) / (d * (1 - τ / r)) /
      (1 - (1 - (1 - (p : ℝ) / r) * (1 - τ / p) / (1 - τ / r))) =
        p * ν / (d * (1 - (p : ℝ) / r)) := by
    rw [sub_sub_cancel, e5, e6]
    exact equivalent_bias_eq hdn hq hμ hqt
  have e4 : (1 - (1 - (p : ℝ) / r) * (1 - τ / p) / (1 - τ / r)) /
      (1 - (1 - (1 - (p : ℝ) / r) * (1 - τ / p) / (1 - τ / r))) =
        (τ / p) / (1 - τ / p) + ((p : ℝ) / r) / (1 - (p : ℝ) / r) := by
    rw [e5]
    exact equivalent_noise_eq hq hμ hqt
  rw [e1, e2, e3, e4, div_eq_inv_mul b]

/-- **The limit of the risk equivalent along good points.** The statistics of the rescaled feature
covariance `K' = U diag(x) Uᵀ` are within `e → 0` of their limits. Then the penalty `κ` with
`tr (K' (K' + κ)⁻¹) = p` exists for large `k`, and the risk equivalent at `κ` tends to
`p ν / (d (1 - p / r)) + σ² ((1 - μ₀) / μ₀ + (p / r) / (1 - p / r))`. -/
private lemma tendsto_equivalent_of_statistics {d m r p : ℕ → ℕ} (σ_sq : ℝ)
    {a0 a1 ρ ν1 c D h : ℝ} (ha0 : 0 < a0) (hρ : ρ < 1) (hc : 0 < c) {ν e τ : ℕ → ℝ}
    (x : ∀ k, Fin (m k) → ℝ) (hx : ∀ k i, x k i ∈ Icc a0 a1)
    (K : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ) (hK : ∀ k, (K k).PosSemidef)
    (θ : ∀ k, Fin (d k) → ℝ) (hθ : ∀ k, θ k ⬝ᵥ θ k ≤ h)
    (hp : ∀ k, 0 < p k) (hpr : ∀ k, (p k : ℝ) ≤ ρ * r k) (hpm : ∀ k, p k ≤ m k)
    (hmd : ∀ k, m k ≤ d k)
    (hdp : ∀ k, (d k : ℝ) ≤ D * p k) (he : Tendsto e atTop (𝓝 0))
    (hν : ∀ k, 0 < ν k) (hν1 : ∀ k, ν k ≤ ν1) (hτ0 : ∀ k, 0 ≤ τ k)
    (hτ : ∀ k, τ k ≤ (1 - c) * p k)
    (hA : ∀ k, |∑ i, x k i / (x k i + 1) - p k| ≤ d k * e k)
    (hB : ∀ k, |∑ i, (x k i / (x k i + 1)) ^ 2 -
      (p k - (1 - (p k : ℝ) / r k) * (p k - τ k) / (1 - τ k / r k))| ≤ 2 * (d k * e k))
    (hC : ∀ k, |((K k + 1)⁻¹ *ᵥ θ k) ⬝ᵥ ((K k + 1)⁻¹ *ᵥ θ k) -
      ν k * (p k - τ k) / (d k * (1 - τ k / r k))| ≤ (1 + ν k * (1 - (p k : ℝ) / r k)) * e k) :
    ∃ κ : ℕ → ℝ, (∀ᶠ k in atTop, 0 < κ k ∧ ∑ i, x k i / (x k i + κ k) = p k) ∧
      Tendsto (fun k => (p k : ℝ) / (p k - ∑ i, (x k i / (x k i + κ k)) ^ 2) *
            ((κ k • ((K k + κ k • 1)⁻¹ *ᵥ θ k)) ⬝ᵥ (κ k • ((K k + κ k • 1)⁻¹ *ᵥ θ k))) +
          σ_sq * ((∑ i, (x k i / (x k i + κ k)) ^ 2) /
            (p k - ∑ i, (x k i / (x k i + κ k)) ^ 2)) -
        (p k * ν k / (d k * (1 - (p k : ℝ) / r k)) +
          σ_sq * ((τ k / p k) / (1 - τ k / p k) +
            ((p k : ℝ) / r k) / (1 - (p k : ℝ) / r k)))) atTop (𝓝 0) := by
  have hr0 (k : ℕ) : 0 < r k := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have := hpr k
    rw [h0, Nat.cast_zero, mul_zero] at this
    exact absurd this (not_le.2 (Nat.cast_pos.2 (hp k)))
  have hp0 (k : ℕ) : (0 : ℝ) < p k := Nat.cast_pos.2 (hp k)
  have hm0 (k : ℕ) : 0 < m k := (hp k).trans_le (hpm k)
  have hpd (k : ℕ) : p k ≤ d k := (hpm k).trans (hmd k)
  have hd0 (k : ℕ) : 0 < d k := (hp k).trans_le (hpd k)
  have hpr' (k : ℕ) : (p k : ℝ) ≤ r k :=
    (hpr k).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ.le)
  have hD0 : 0 ≤ D :=
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg (d 0)).trans (hdp 0)) (hp0 0)
  have hdm (k : ℕ) : (d k : ℝ) / m k ≤ D := by
    rw [div_le_iff₀ (Nat.cast_pos.2 (hm0 k))]
    exact (hdp k).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hpm k)) hD0)
  obtain ⟨κ, hκ, hκ1⟩ := exists_penalty_tendsto_one ha0 x hx hm0 hdm he hA
  have hκpos : ∀ᶠ k in atTop, 0 < κ k := hκ.mono fun k hk => hk.1
  refine ⟨κ, hκ, ?_⟩
  have hfacts (k : ℕ) := limit_bounds hρ hc (hp k) (hpr k) (hr0 k) (hpd k) (hν k) (hν1 k) (hτ0 k)
    (hτ k)
  have haa := tendsto_second_sub (c := fun k => (1 - (p k : ℝ) / r k) * (p k - τ k) /
      (1 - τ k / r k)) ha0.le x (fun k i => (hx k i).1) hp hmd
    (fun k => (div_le_iff₀ (hp0 k)).2 (hdp k)) he hκpos hκ1 hB
  have haa' : Tendsto (fun k => (∑ i, (x k i / (x k i + κ k)) ^ 2) / p k -
      (1 - (1 - (p k : ℝ) / r k) * (1 - τ k / p k) / (1 - τ k / r k))) atTop (𝓝 0) := by
    refine haa.congr fun k => ?_
    have := (hp0 k).ne'
    have e1 : (1 - (p k : ℝ) / r k) * (p k - τ k) / (1 - τ k / r k) / p k =
        (1 - (p k : ℝ) / r k) * (1 - τ k / p k) / (1 - τ k / r k) := by
      rw [div_right_comm, mul_div_assoc, sub_div, div_self this]
    rw [e1]
  have hbb := tendsto_bias_sub (q := fun k => (p k : ℝ) / r k) K hK θ hθ hν hν1
    (fun k => by positivity)
    (fun k => div_le_one_of_le₀ (hpr' k) (Nat.cast_nonneg _)) he hκpos hκ1 hC
  refine (tendsto_equivalent_sub σ_sq (mul_pos (sub_pos.2 hρ) hc) haa' hbb
    (.of_forall fun k => (hfacts k).1) (.of_forall fun k => (hfacts k).2.1)
    (.of_forall fun k => (hfacts k).2.2.1)).congr fun k => ?_
  obtain ⟨-, -, -, hq, hμ, hD⟩ := hfacts k
  exact equivalent_eq (hd0 k) (hp k) (hr0 k) hq hμ hD

/-- The sample covariance of the columns of `B G` is `(B G) (B G)ᵀ` divided by their number. -/
private lemma sum_vecMulVec_mulVec_col {d r : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (G : Fin d → Fin r → ℝ) :
    ∑ j, vecMulVec (B *ᵥ fun i => G i j) (B *ᵥ fun i => G i j) =
      (B * Matrix.of G) * (B * Matrix.of G)ᵀ := by
  ext a b
  rw [Matrix.sum_apply]
  rfl

/-- The columns of `M' G`, for a standard Gaussian matrix `G`, are independent samples of `M' g`. -/
private lemma measurePreserving_mulVec_col {d r : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    MeasurePreserving (fun (G : Fin d → Fin r → ℝ) j => B *ᵥ fun i => G i j) (γ[d, r])
      (Measure.pi fun _ : Fin r => (γ[d]).map fun g => B *ᵥ g) := by
  have hm : Measurable fun g : Fin d → ℝ => B *ᵥ g :=
    (by fun_prop : Continuous fun g : Fin d → ℝ => B *ᵥ g).measurable
  have : IsProbabilityMeasure ((γ[d]).map fun g => B *ᵥ g) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  exact (measurePreserving_pi _ _ fun _ : Fin r => ⟨hm, rfl⟩).comp
    ⟨by fun_prop, map_gaussianMatrix_transpose _ _⟩

/-- **Singular values of one Gaussian layer.** For `r ≤ ρ d` with `ρ < 1` and `r / d` convergent, a
`d × r` standard Gaussian matrix divided by `√d` is bounded below and above with probability tending
to one. -/
private lemma exists_tendsto_measure_not_singularBounds {d r : ℕ → ℕ} {ρ c0 : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hc0 : 0 < c0) (hr : Tendsto r atTop atTop)
    (hrd : ∀ᶠ k in atTop, (r k : ℝ) ≤ ρ * d k)
    (hratio : Tendsto (fun k => (r k : ℝ) / d k) atTop (𝓝 c0)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ Tendsto (fun k => γ[d k, r k] {G |
      ¬ ((∀ x : Fin (r k) → ℝ, c * (x ⬝ᵥ x) ≤
          (((√(d k))⁻¹ • Matrix.of G) *ᵥ x) ⬝ᵥ (((√(d k))⁻¹ • Matrix.of G) *ᵥ x)) ∧
        ‖(√(d k))⁻¹ • Matrix.of G‖ ≤ C)}) atTop (𝓝 0) := by
  set n : ℕ → ℕ → ℕ := fun k j => Nat.casesOn j (r k) fun _ => d k with hn
  obtain ⟨c, hc, hlo⟩ := exists_tendsto_measure_not_forall_le_matrixProduct_mulVec n 1 hρ0 hρ1 hr
    (fun k => (1 : Matrix (Fin (r k)) (Fin (r k)) ℝ)) (fun k => by simp)
    (hrd.mono fun k h j hj => by
      obtain rfl : j = 0 := by omega
      exact h)
  obtain ⟨C, hC, hhi⟩ := exists_tendsto_measureReal_opNorm_matrixProduct n 1 (c := fun _ => c0)
    (fun _ _ => hc0) hr fun j hj => by
      obtain rfl : j = 0 := by omega
      exact hratio
  simp only [measureReal_def] at hhi
  rw [ENNReal.tendsto_toReal_zero_iff fun k => measure_ne_top _ _] at hhi
  have hsum := hlo.add hhi
  rw [add_zero] at hsum
  refine ⟨c, C, hc, hC, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun k => ?_⟩
  have hmp := measurePreserving_piUnique fun ℓ : Fin 1 => Measure.pi fun _ : Fin (n k (ℓ + 1)) =>
    Measure.pi fun _ : Fin (n k ℓ) => gaussianReal 0 1
  refine le_trans (hmp.measure_preimage_equiv _).symm.le
    (le_trans (measure_mono fun X hX => ?_) (measure_union_le _ _))
  have hprod : matrixProduct (n k) 1 X = (√(d k))⁻¹ • Matrix.of (show Fin (d k) →
      Fin (r k) → ℝ from X 0) := by
    change (√(d k))⁻¹ • (Matrix.of (show Fin (d k) → Fin (r k) → ℝ from X 0) *
      (1 : Matrix (Fin (r k)) (Fin (r k)) ℝ)) = _
    rw [Matrix.mul_one]
  rw [Set.mem_union]
  by_contra h
  simp only [not_or, Set.mem_ofPred_eq, not_not, not_lt, one_mulVec] at h
  rw [hprod] at h
  exact hX h

/-! ### The features, the rescaled covariance and the statistics -/

variable {d r p : ℕ → ℕ} {M : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ} {ν : ℕ → ℝ}

/-- The penalty `ν (1 - p / r)` by which the covariance is rescaled. -/
local notation "𝛌[" k "]" => (ν k * (1 - (p k : ℝ) / r k))

local notation "𝐌'[" k "]" => ((√𝛌[k])⁻¹ • M k)

local notation "𝐒'[" k "]" => ((𝛌[k])⁻¹ • (M k * M k))

local notation "ν'[" k "]" => ((1 - (p k : ℝ) / r k)⁻¹)

local notation "𝐓'[" k "]" => ((𝐒'[k] + ν'[k] • 1)⁻¹)

/-- The rescaled feature covariance: the sample covariance of the columns of `M' G`. -/
local notation "𝐊[" k ", " G "]" => ((r k : ℝ)⁻¹ • ∑ j, vecMulVec (𝐌'[k] *ᵥ fun i => G i j)
  (𝐌'[k] *ᵥ fun i => G i j))

local notation "𝐑[" k ", " G "]" => ((𝐊[k, G] + 1)⁻¹)

local notation "𝐁[" k ", " G "]" => (M k * 𝐑[k, G] * 𝐑[k, G] * M k)

local notation "𝐭₁[" k ", " G "]" => (Matrix.trace 𝐑[k, G] / (d k : ℝ) -
  ν'[k] * Matrix.trace 𝐓'[k] / (d k : ℝ))

local notation "𝐭₂[" k ", " G "]" => (Matrix.trace (𝐊[k, G] * 𝐑[k, G] ^ 2) / (d k : ℝ) -
  Matrix.trace (𝐒'[k] * 𝐓'[k] ^ 2) / (d k : ℝ) *
    (1 - Matrix.trace (𝐒'[k] * 𝐒'[k] * 𝐓'[k] ^ 2) / (r k : ℝ))⁻¹)

local notation "𝐭₃[" k ", " G "]" => (Matrix.trace (𝐑[k, G] * 𝐒'[k] * 𝐑[k, G]) / (d k : ℝ) -
  ν'[k] ^ 2 * (Matrix.trace (𝐓'[k] * 𝐒'[k] * 𝐓'[k]) / (d k : ℝ)) /
    (1 - Matrix.trace (𝐒'[k] * 𝐓'[k] * 𝐒'[k] * 𝐓'[k]) / (r k : ℝ)))

local notation "𝐭₄[" k ", " y "]" => ((Prod.snd y ⬝ᵥ (𝐁[k, Prod.fst y] *ᵥ Prod.snd y) -
  Matrix.trace 𝐁[k, Prod.fst y]) / (d k : ℝ))

/-- The feature matrix. -/
local notation "𝐀[" k ", " G "]" => ((√(r k))⁻¹ • (M k * Matrix.of G))

set_option quotPrecheck false in
/-- The layers whose features have a frame of rank `min r d` with spectrum in `[a, b]`. -/
local notation "𝐇[" k ", " a ", " b "]" => {G : Fin (d k) → Fin (r k) → ℝ |
  ∃ (U : Matrix (Fin (d k)) (Fin (min (r k) (d k))) ℝ) (s : Fin (min (r k) (d k)) → ℝ),
    Uᵀ * U = 1 ∧ (∀ i, s i ∈ Icc a b) ∧ 𝐀[k, G] * (𝐀[k, G])ᵀ = U * diagonal s * Uᵀ}

set_option quotPrecheck false in
/-- The good set: a layer in `H`, the four statistics within `e` and `|w|² < 2 d`. -/
local notation "𝐅[" k ", " H ", " e "]" => {y : (Fin (d k) → Fin (r k) → ℝ) ×
    (Fin (d k) → ℝ) | Prod.fst y ∈ H ∧ |𝐭₁[k, Prod.fst y]| < e ∧
  |𝐭₂[k, Prod.fst y]| < e ∧ |𝐭₃[k, Prod.fst y]| < e ∧ |𝐭₄[k, y]| < e ∧
  |(Prod.snd y ⬝ᵥ Prod.snd y - d k) / d k| < 1}

private lemma rescaled_mul_transpose {k : ℕ} (hM : (M k)ᵀ = M k) (hlam : 0 < 𝛌[k]) :
    𝐌'[k] * (𝐌'[k])ᵀ = 𝐒'[k] := by
  rw [transpose_smul, hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
    Real.mul_self_sqrt hlam.le]

private lemma posSemidef_sq {k : ℕ} (hM : (M k)ᵀ = M k) : (M k * M k).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose (M k)
  rwa [conjTranspose_eq_transpose_of_trivial, hM] at h

private lemma posSemidef_rescaled {k : ℕ} (G : Fin (d k) → Fin (r k) → ℝ) :
    𝐊[k, G].PosSemidef :=
  posSemidef_smul_sum_vecMulVec (by positivity) _

/-- The rescaled penalty `(1 - p / r)⁻¹` solves the self consistent equation at ridge `1`. -/
private lemma rescaled_penalty_eq {k : ℕ} (hM : (M k)ᵀ = M k) (hν : 0 < ν k)
    (hr : 0 < r k) (hq : (p k : ℝ) / r k < 1)
    (htr : (M k * M k * (M k * M k + ν k • 1)⁻¹).trace = (p k : ℝ)) :
    ν'[k] - 1 = ν'[k] * (𝐌'[k] * (𝐌'[k])ᵀ *
      (𝐌'[k] * (𝐌'[k])ᵀ + ν'[k] • 1)⁻¹).trace / Fintype.card (Fin (r k)) := by
  have hlam : 0 < 𝛌[k] := mul_pos hν (sub_pos.2 hq)
  have hS := posSemidef_sq hM
  have hS' : 𝐒'[k].PosSemidef := hS.smul (inv_nonneg.2 hlam.le)
  have hv := (rescaled_values hS hν hq (S' := 𝐒'[k]) (T' := 𝐓'[k])
    (Q := M k * M k * (M k * M k + ν k • 1)⁻¹) rfl rfl rfl).1
  rw [div_mul_cancel₀ _ hν.ne', htr] at hv
  have hν'0 : 0 < ν'[k] := inv_pos.2 (sub_pos.2 hq)
  rw [rescaled_mul_transpose hM hlam, trace_mul_inv_add_smul_one_eq_card_sub, Fintype.card_fin,
    Fintype.card_fin, mul_sub, hv]
  · have hr0 : (r k : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have hrp : (r k : ℝ) - p k ≠ 0 := by
      have h := (sub_pos.2 hq).ne'
      rw [one_sub_div hr0] at h
      exact (div_ne_zero_iff.1 h).1
    field_simp
    ring
  · exact (Matrix.isUnit_iff_isUnit_det _).1 (hS'.isUnit_add_smul_one hν'0)

/-- **The three statistics of the layer** deviate from their deterministic values by `δ` with
vanishing probability. -/
private lemma tendsto_measure_statistics {s β : ℝ} (hM : ∀ k, (M k)ᵀ = M k)
    (hlam : ∀ k, 0 < 𝛌[k]) (hs : ∀ k, ‖𝐌'[k] * (𝐌'[k])ᵀ‖ ≤ s) (hq : ∀ k, (p k : ℝ) / r k < 1)
    (hν : ∀ k, 0 < ν k) (hr0 : ∀ k, 0 < r k) (hd0 : ∀ k, 0 < d k)
    (htr : ∀ k, (M k * M k * (M k * M k + ν k • 1)⁻¹).trace = (p k : ℝ)) (hβ0 : 0 < β)
    (hr : Tendsto r atTop atTop) (hd : Tendsto d atTop atTop)
    (hβ : Tendsto (fun k => (d k : ℝ) / r k) atTop (𝓝 β)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k => γ[d k, r k] {G | δ ≤ |𝐭₁[k, G]|}) atTop (𝓝 0) ∧
      Tendsto (fun k => γ[d k, r k] {G | δ ≤ |𝐭₂[k, G]|}) atTop (𝓝 0) ∧
      Tendsto (fun k => γ[d k, r k] {G | δ ≤ |𝐭₃[k, G]|}) atTop (𝓝 0) := by
  have hne (k : ℕ) : Nonempty (Fin (d k)) := Fin.pos_iff_nonempty.1 (hd0 k)
  have hne' (k : ℕ) : Nonempty (Fin (r k)) := Fin.pos_iff_nonempty.1 (hr0 k)
  have he2 : Tendsto (fun k => (Fintype.card (Fin (d k)) : ℝ) /
      (Fintype.card (Fin (d k)) : ℝ) ^ 2) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hd)).congr fun k => ?_
    have := (Nat.cast_pos.2 (hd0 k) : (0 : ℝ) < d k).ne'
    simp only [Function.comp_apply, Fintype.card_fin]
    field_simp
  have hn : Tendsto (fun k => Fintype.card (Fin (r k))) atTop atTop := by simpa using hr
  have hrat : Tendsto (fun k => (Fintype.card (Fin (d k)) : ℝ) / Fintype.card (Fin (r k)))
      atTop (𝓝 β) := by simpa using hβ
  have hν'0 (k : ℕ) : 0 < ν'[k] := inv_pos.2 (sub_pos.2 (hq k))
  have heq (k : ℕ) := rescaled_penalty_eq (hM k) (hν k) (hr0 k) (hq k) (htr k)
  have hMM (k : ℕ) := rescaled_mul_transpose (hM k) (hlam k)
  have h1 := tendsto_measure_gaussianSamples_trace_resolvent (ι := fun k => Fin (r k))
    (M := fun k => 𝐌'[k]) (ν := fun k => ν'[k]) hs one_pos hν'0 heq hβ0 hn hrat he2 hδ
  have h2 := tendsto_measure_gaussianSamples_trace_cov_resolvent_sq (ι := fun k => Fin (r k))
    (M := fun k => 𝐌'[k]) (ν := fun k => ν'[k]) hs one_pos hν'0 heq hβ0 hn hrat he2 hδ
  have h3 := tendsto_measure_gaussianSamples_ridge_bias (ι := fun k => Fin (r k))
    (M := fun k => 𝐌'[k]) (ν := fun k => ν'[k]) (A := fun _ => 1) (fun _ => norm_one.le) hs
    one_pos hν'0 heq hβ0 hn hrat he2 hδ
  simp only [hMM, div_one, one_pow, one_mul, Matrix.one_mul, Fintype.card_fin,
    one_smul] at h1 h2 h3
  have hcol (k : ℕ) := measurePreserving_mulVec_col (r := r k) 𝐌'[k]
  refine ⟨?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun k => ?_
    rw [← (hcol k).map_eq]
    refine le_trans ?_ (Measure.le_map_apply (hcol k).aemeasurable _)
    exact le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun k => ?_
    rw [← (hcol k).map_eq]
    refine le_trans ?_ (Measure.le_map_apply (hcol k).aemeasurable _)
    exact le_rfl
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun k => ?_
    rw [← (hcol k).map_eq]
    refine le_trans ?_ (Measure.le_map_apply (hcol k).aemeasurable _)
    exact le_rfl

/-- The quadratic statistic is uniformly concentrated in the target. -/
private lemma prod_measure_quad_le {k : ℕ} {s1 δ : ℝ} (hd : 0 < d k) (hM : ‖M k‖ ^ 2 ≤ s1)
    (hδ : 0 < δ) :
    ((γ[d k, r k]).prod (γ[d k])) {y | δ ≤ |𝐭₄[k, y]|} ≤
      ENNReal.ofReal (2 * s1 ^ 2 / (d k * δ ^ 2)) := by
  have hRc : Continuous fun G : Fin (d k) → Fin (r k) → ℝ => 𝐑[k, G] := by
    have h := continuous_inv_add_smul_one (M := fun G : Fin (d k) → Fin (r k) → ℝ => 𝐊[k, G])
      (by fun_prop) (posSemidef_rescaled (M := M) (ν := ν) (p := p)) one_pos
    simpa only [one_smul] using h
  have hmeas : MeasurableSet {y : (Fin (d k) → Fin (r k) → ℝ) × (Fin (d k) → ℝ) |
      δ ≤ |𝐭₄[k, y]|} := by
    have hc : Continuous fun y : (Fin (d k) → Fin (r k) → ℝ) × (Fin (d k) → ℝ) => 𝐭₄[k, y] := by
      have h := hRc.comp (continuous_fst (Y := Fin (d k) → ℝ))
      unfold Function.comp at h
      fun_prop
    exact (isClosed_le continuous_const hc.abs).measurableSet
  refine (Measure.prod_apply hmeas).le.trans ?_
  refine (lintegral_mono fun G => ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  have hRn : ‖𝐑[k, G]‖ ≤ 1 := by
    have h := (posSemidef_rescaled (M := M) (ν := ν) (p := p) G).l2_opNorm_inv_add_smul_one_le
      one_pos
    rwa [one_smul, inv_one] at h
  have hBn : ‖𝐁[k, G]‖ ≤ s1 := by
    have h1 : ‖M k * 𝐑[k, G]‖ ≤ ‖M k‖ := (l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hRn)
    have h2 : ‖M k * 𝐑[k, G] * 𝐑[k, G]‖ ≤ ‖M k‖ := (l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hRn).trans h1)
    refine (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans ?_)
    rwa [← sq]
  exact measure_le_abs_quadForm_sub_trace_le hd 𝐁[k, G] hBn hδ

/-- The complement of the good set has probability at most the sum of the five failure
probabilities. -/
private lemma prod_measure_compl_good_le {k : ℕ} {s1 e : ℝ} (hd : 0 < d k)
    (hM : ‖M k‖ ^ 2 ≤ s1) (he : 0 < e) (H : Set (Fin (d k) → Fin (r k) → ℝ)) :
    ((γ[d k, r k]).prod (γ[d k])) (𝐅[k, H, e])ᶜ ≤
      γ[d k, r k] Hᶜ + (γ[d k, r k] {G | e ≤ |𝐭₁[k, G]|} +
        γ[d k, r k] {G | e ≤ |𝐭₂[k, G]|} + γ[d k, r k] {G | e ≤ |𝐭₃[k, G]|} +
          ENNReal.ofReal (2 * s1 ^ 2 / (d k * e ^ 2))) +
        ENNReal.ofReal (2 * 1 ^ 2 / (d k * 1 ^ 2)) := by
  have : Nonempty (Fin (d k)) := Fin.pos_iff_nonempty.1 hd
  have hw := measure_le_abs_quadForm_sub_trace_le hd
    (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) (b := 1) (δ := 1) norm_one.le one_pos
  simp only [one_mulVec, trace_one, Fintype.card_fin] at hw
  have hfst (A : Set (Fin (d k) → Fin (r k) → ℝ)) :
      ((γ[d k, r k]).prod (γ[d k])) (Prod.fst ⁻¹' A) = γ[d k, r k] A := by
    rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
  have hsnd (A : Set (Fin (d k) → ℝ)) :
      ((γ[d k, r k]).prod (γ[d k])) (Prod.snd ⁻¹' A) = γ[d k] A := by
    rw [← Set.univ_prod, Measure.prod_prod, measure_univ, one_mul]
  have hsub : (𝐅[k, H, e])ᶜ ⊆ Prod.fst ⁻¹' Hᶜ ∪
      (Prod.fst ⁻¹' {G | e ≤ |𝐭₁[k, G]|} ∪ Prod.fst ⁻¹' {G | e ≤ |𝐭₂[k, G]|} ∪
        Prod.fst ⁻¹' {G | e ≤ |𝐭₃[k, G]|} ∪ {y | e ≤ |𝐭₄[k, y]|}) ∪
      Prod.snd ⁻¹' {w | 1 ≤ |(w ⬝ᵥ w - d k) / d k|} := by
    intro y hy
    by_contra h
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or,
      not_le, not_not] at h
    exact hy ⟨h.1.1, h.1.2.1.1.1, h.1.2.1.1.2, h.1.2.1.2, h.1.2.2, h.2⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add (hfst _).le ?_)) ((hsnd _).le.trans hw)))
  exact (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add (hfst _).le (hfst _).le))
      (hfst _).le)) (prod_measure_quad_le hd hM he))

/-! ### Sizes, penalties and the good set -/

local notation "𝛕[" k "]" => (Matrix.trace (M k * M k * (M k * M k + ν k • 1)⁻¹ *
  (M k * M k * (M k * M k + ν k • 1)⁻¹)))

/-- The value that the risk approaches. -/
local notation "𝐑∞[" k ", " σ "]" => ((p k : ℝ) * ν k / ((d k : ℝ) * (1 - (p k : ℝ) / r k)) +
  σ * ((𝛕[k] / (p k : ℝ)) / (1 - 𝛕[k] / (p k : ℝ)) +
    ((p k : ℝ) / r k) / (1 - (p k : ℝ) / r k)))

private lemma exists_size_bounds {q β : ℝ} (hp0 : ∀ k, 0 < p k) (hpr : ∀ k, p k ≤ r k)
    (hr : Tendsto r atTop atTop) (hq0 : 0 < q)
    (hq : Tendsto (fun k => (p k : ℝ) / r k) atTop (𝓝 q))
    (hβ : Tendsto (fun k => (d k : ℝ) / r k) atTop (𝓝 β)) (hpd : ∀ k, p k ≤ d k) :
    0 < β ∧ Tendsto p atTop atTop ∧ Tendsto d atTop atTop ∧
      ∃ D : ℝ, 0 < D ∧ ∀ k, (d k : ℝ) ≤ D * p k := by
  have hp0' (k : ℕ) : (0 : ℝ) < p k := Nat.cast_pos.2 (hp0 k)
  have hr0 (k : ℕ) : (0 : ℝ) < r k := Nat.cast_pos.2 ((hp0 k).trans_le (hpr k))
  have hptop : Tendsto p atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    exact (hq.pos_mul_atTop hq0 (tendsto_natCast_atTop_atTop.comp hr)).congr fun k =>
      div_mul_cancel₀ _ (hr0 k).ne'
  have hβq : q ≤ β := le_of_tendsto_of_tendsto' hq hβ fun k =>
    div_le_div_of_nonneg_right (Nat.cast_le.2 (hpd k)) (hr0 k).le
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ k, (d k : ℝ) / p k ≤ D := by
    have h : Tendsto (fun k => (d k : ℝ) / p k) atTop (𝓝 (β / q)) :=
      (hβ.div hq hq0.ne').congr fun k => div_div_div_cancel_right₀ (hr0 k).ne' _ _
    obtain ⟨D, hD⟩ := h.bddAbove_range
    exact ⟨D, fun k => hD ⟨k, rfl⟩⟩
  replace hD (k : ℕ) : (d k : ℝ) ≤ D * p k := (div_le_iff₀ (hp0' k)).1 (hD k)
  exact ⟨hq0.trans_le hβq, hptop, tendsto_atTop_mono hpd hptop, D,
    pos_of_mul_pos_left ((Nat.cast_pos.2 ((hp0 0).trans_le (hpd 0))).trans_le (hD 0)) (hp0' 0).le,
    hD⟩

private lemma pos_of_covariance_bounds {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {s0 s1 : ℝ}
    (hn : 0 < n) (hs0 : 0 < s0) (hlo : ∀ y, s0 * (y ⬝ᵥ y) ≤ (B *ᵥ y) ⬝ᵥ (B *ᵥ y))
    (hhi : ‖B‖ ^ 2 ≤ s1) : 0 < s1 := by
  obtain ⟨i⟩ := Fin.pos_iff_nonempty.1 hn
  have h1 := hlo (Pi.single i 1)
  have h2 := B.mulVec_dotProduct_mulVec_self_le (Pi.single i 1)
  rw [single_one_dotProduct, Pi.single_eq_same] at h1 h2
  exact hs0.trans_le ((mul_one s0).symm.le.trans (h1.trans (h2.trans ((mul_one _).le.trans hhi))))

private lemma trace_sq_shrinkage_nonneg {k : ℕ} (hM : (M k)ᵀ = M k) (hν : 0 < ν k) : 0 ≤ 𝛕[k] := by
  have hS := posSemidef_sq hM
  rw [← sq]
  exact (Finset.sum_nonneg fun i _ => sq_nonneg _).trans_eq
    (hS.isHermitian.trace_mul_inv_add_smul_one_pow
      (fun i => (add_pos_of_nonneg_of_pos (hS.eigenvalues_nonneg i) hν).ne') 2).symm

/-- The effective penalties are bounded above and below, and `tr Q²` stays away from `p`. -/
private lemma exists_penalty_bounds {s0 s1 ρ D : ℝ} (hM : ∀ k, (M k)ᵀ = M k) (hs0 : 0 < s0)
    (hs1 : 0 < s1) (hlo : ∀ k y, s0 * (y ⬝ᵥ y) ≤ (M k *ᵥ y) ⬝ᵥ (M k *ᵥ y))
    (hhi : ∀ k, ‖M k‖ ^ 2 ≤ s1) (hp0 : ∀ k, 0 < p k) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hpd : ∀ k, (p k : ℝ) ≤ ρ * d k) (hν : ∀ k, 0 < ν k) (hD0 : 0 < D)
    (hD : ∀ k, (d k : ℝ) ≤ D * p k)
    (htr : ∀ k, (M k * M k * (M k * M k + ν k • 1)⁻¹).trace = (p k : ℝ)) :
    ∃ ν0 ν1 c : ℝ, 0 < ν0 ∧ 0 < ν1 ∧ 0 < c ∧
      ∀ k, ν0 ≤ ν k ∧ ν k ≤ ν1 ∧ 𝛕[k] ≤ (1 - c) * p k := by
  have hbnd (k : ℕ) := bounds_of_trace_eq (hM k) hs0 (hlo k) (hhi k) (hp0 k) hρ0 (hpd k) (hν k)
    (htr k)
  set ν0 := s0 * (1 - ρ) / (ρ) with hν0
  have hν00 : 0 < ν0 := div_pos (mul_pos hs0 (sub_pos.2 hρ)) hρ0
  refine ⟨ν0, s1 * D, ν0 / (s1 + ν0), hν00, mul_pos hs1 hD0, ?_, fun k => ?_⟩
  · exact div_pos hν00 (add_pos hs1 hν00)
  have hp0' : (0 : ℝ) < p k := Nat.cast_pos.2 (hp0 k)
  refine ⟨(hbnd k).1, (hbnd k).2.1.trans ?_, (hbnd k).2.2.trans
    (mul_le_mul_of_nonneg_right ?_ hp0'.le)⟩
  · rw [div_le_iff₀ hp0', mul_assoc]
    exact mul_le_mul_of_nonneg_left (hD k) hs1.le
  have e1 : 1 - ν0 / (s1 + ν0) = s1 / (s1 + ν0) := by
    have := (add_pos hs1 hν00).ne'
    field_simp
    ring
  rw [e1]
  exact div_le_div_of_nonneg_left hs1.le (add_pos hs1 hν00) (by linarith [(hbnd k).1])

private lemma norm_rescaled_le {k : ℕ} {s1 l0 : ℝ} (hM : (M k)ᵀ = M k) (hl0 : 0 < l0)
    (hl : l0 ≤ 𝛌[k]) (hs1 : 0 ≤ s1) (hhi : ‖M k‖ ^ 2 ≤ s1) :
    ‖𝐌'[k] * (𝐌'[k])ᵀ‖ ≤ s1 / l0 := by
  have hlam : 0 < 𝛌[k] := hl0.trans_le hl
  rw [rescaled_mul_transpose hM hlam, norm_smul, norm_inv, Real.norm_of_nonneg hlam.le,
    inv_mul_eq_div]
  refine div_le_div₀ hs1 ((l2_opNorm_mul _ _).trans ?_) hl0 hl
  rwa [← sq]

/-- A vanishing tolerance for which the good set has probability close to one. -/
private lemma exists_tolerance_good_set {s s1 β : ℝ} (hM : ∀ k, (M k)ᵀ = M k)
    (hhi : ∀ k, ‖M k‖ ^ 2 ≤ s1) (hlam : ∀ k, 0 < 𝛌[k]) (hs : ∀ k, ‖𝐌'[k] * (𝐌'[k])ᵀ‖ ≤ s)
    (hq : ∀ k, (p k : ℝ) / r k < 1) (hν : ∀ k, 0 < ν k)
    (hr0 : ∀ k, 0 < r k) (hd0 : ∀ k, 0 < d k)
    (htr : ∀ k, (M k * M k * (M k * M k + ν k • 1)⁻¹).trace = (p k : ℝ)) (hβ0 : 0 < β)
    (hr : Tendsto r atTop atTop) (hd : Tendsto d atTop atTop)
    (hβ : Tendsto (fun k => (d k : ℝ) / r k) atTop (𝓝 β))
    (H : ∀ k, Set (Fin (d k) → Fin (r k) → ℝ))
    (hG : Tendsto (fun k => γ[d k, r k] (H k)ᶜ) atTop (𝓝 0)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun k => ((γ[d k, r k]).prod (γ[d k])) (𝐅[k, H k, e k])ᶜ) atTop (𝓝 0) := by
  set Fδ : ℝ → ℕ → ℝ≥0∞ := fun δ k => γ[d k, r k] {G | δ ≤ |𝐭₁[k, G]|} +
    γ[d k, r k] {G | δ ≤ |𝐭₂[k, G]|} + γ[d k, r k] {G | δ ≤ |𝐭₃[k, G]|} +
      ENNReal.ofReal (2 * s1 ^ 2 / (d k * δ ^ 2)) with hFδ
  have hdiv {a δ : ℝ} (hδ : 0 < δ) :
      Tendsto (fun k => ENNReal.ofReal (a / (d k * δ ^ 2))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp hd).atTop_mul_const (pow_pos hδ 2)))
  have hcur : Tendsto (fun x : ℝ × ℕ => Fδ x.1 x.2) ((𝓝[>] (0 : ℝ)).curry atTop) (𝓝 0) := by
    intro t ht
    rw [mem_map, mem_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨h1, h2, h3⟩ := tendsto_measure_statistics hM hlam hs hq hν hr0 hd0 htr hβ0 hr hd
      hβ hδ
    have h := ((h1.add h2).add h3).add (hdiv (a := 2 * s1 ^ 2) hδ)
    simp only [add_zero] at h
    exact h ht
  obtain ⟨e, he, heF⟩ := hcur.exists_seq_tendsto_of_curry
  refine ⟨e, he.mono_right nhdsWithin_le_nhds, ?_⟩
  have hsum := (hG.add heF).add (hdiv (a := 2 * 1 ^ 2) one_pos)
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ => zero_le)
    ((he.eventually self_mem_nhdsWithin).mono fun k hk => ?_)
  exact prod_measure_compl_good_le (hd0 k) (hhi k) hk (H k)

/-! ### Frames, the equivalent and the transfer to the risk -/

/-- A layer narrower than the input, with bounded singular values, gives a frame of the feature
matrix. -/
private lemma exists_frame_narrow {n m l : ℕ} (hl : l = m) {B : Matrix (Fin n) (Fin n) ℝ}
    {G : Fin n → Fin m → ℝ} {s0 s1 c C D : ℝ} (hm : 0 < m) (hmn : m ≤ n) (hD : (n : ℝ) ≤ D * m)
    (hs0 : 0 < s0) (hc : 0 < c) (hlo : ∀ y, s0 * (y ⬝ᵥ y) ≤ (B *ᵥ y) ⬝ᵥ (B *ᵥ y))
    (hhi : ‖B‖ ^ 2 ≤ s1)
    (hG : ∀ x : Fin m → ℝ, c * (x ⬝ᵥ x) ≤
      (((√n)⁻¹ • Matrix.of G) *ᵥ x) ⬝ᵥ (((√n)⁻¹ • Matrix.of G) *ᵥ x))
    (hGn : ‖(√n)⁻¹ • Matrix.of G‖ ≤ C) :
    ∃ (U : Matrix (Fin n) (Fin l) ℝ) (s : Fin l → ℝ), Uᵀ * U = 1 ∧
      (∀ i, s i ∈ Icc (s0 * c) ((√D * √s1 * C) ^ 2)) ∧
      ((√m)⁻¹ • (B * Matrix.of G)) * ((√m)⁻¹ • (B * Matrix.of G))ᵀ = U * diagonal s * Uᵀ := by
  subst l
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (hm.trans_le hmn)
  set A := (√m)⁻¹ • (B * Matrix.of G) with hA
  set H := (√n)⁻¹ • Matrix.of G with hH
  have hAH : A = (√n / √m) • (B * H) := by
    have h1 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
    rw [hA, hH, Matrix.mul_smul, smul_smul]
    congr 1
    field_simp
  have h1le : (1 : ℝ) ≤ n / m := by
    rw [one_le_div hm']
    exact_mod_cast hmn
  have hlow (x : Fin m → ℝ) : s0 * c * (x ⬝ᵥ x) ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    have e1 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = n / m * ((B *ᵥ (H *ᵥ x)) ⬝ᵥ (B *ᵥ (H *ᵥ x))) := by
      rw [hAH, smul_mulVec, ← mulVec_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, div_mul_div_comm, Real.mul_self_sqrt hn'.le,
        Real.mul_self_sqrt hm'.le]
    rw [e1, mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_left (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      h1le)
    exact (mul_le_mul_of_nonneg_left (hG x) hs0.le).trans (hlo _)
  have hup : ‖A‖ ≤ √D * √s1 * C := by
    rw [hAH, norm_smul, Real.norm_of_nonneg (by positivity), ← Real.sqrt_div hn'.le, mul_assoc]
    refine mul_le_mul (Real.sqrt_le_sqrt ((div_le_iff₀ hm').2 hD)) ((l2_opNorm_mul _ _).trans
      (mul_le_mul (Real.le_sqrt_of_sq_le hhi) hGn (norm_nonneg _) (Real.sqrt_nonneg _)))
      (norm_nonneg _) (Real.sqrt_nonneg _)
  have hAt : ‖Aᵀ‖ ≤ √D * √s1 * C := by
    rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 hm
  obtain ⟨U, s, hU, hs, hUs⟩ := exists_frame_of_layer_bounds (Aᵀ)
    (1 : Matrix (Fin m) (Fin m) ℝ) (mul_pos hs0 hc) one_pos
    (fun x => by rw [transpose_transpose]; exact hlow x) (fun x => by rw [one_mulVec, one_mul])
    hAt norm_one.le
  refine ⟨U, s, hU, fun i => ?_, ?_⟩
  · simpa only [mul_one, one_pow] using hs i
  · simpa only [transpose_transpose, transpose_one, Matrix.mul_one] using hUs

/-- A layer wider than the input, with bounded singular values, gives a frame of the feature
matrix. -/
private lemma exists_frame_wide {n m l : ℕ} (hl : l = n) {B : Matrix (Fin n) (Fin n) ℝ}
    {G : Fin n → Fin m → ℝ} {s0 s1 c C : ℝ} (hs0 : 0 < s0) (hs1 : 0 ≤ s1)
    (hc : 0 < c) (hlo : ∀ y, s0 * (y ⬝ᵥ y) ≤ (B *ᵥ y) ⬝ᵥ (B *ᵥ y)) (hhi : ‖B‖ ^ 2 ≤ s1)
    (hG : ∀ x : Fin n → ℝ, c * (x ⬝ᵥ x) ≤
      (((√m)⁻¹ • Matrix.of fun j i => G i j) *ᵥ x) ⬝ᵥ
        (((√m)⁻¹ • Matrix.of fun j i => G i j) *ᵥ x))
    (hGn : ‖(√m)⁻¹ • Matrix.of fun j i => G i j‖ ≤ C) :
    ∃ (U : Matrix (Fin n) (Fin l) ℝ) (s : Fin l → ℝ), Uᵀ * U = 1 ∧
      (∀ i, s i ∈ Icc (s0 * c) (s1 * C ^ 2)) ∧
      ((√m)⁻¹ • (B * Matrix.of G)) * ((√m)⁻¹ • (B * Matrix.of G))ᵀ = U * diagonal s * Uᵀ := by
  subst l
  set H := (√m)⁻¹ • Matrix.of G with hH
  have hHt : Hᵀ = (√m)⁻¹ • Matrix.of fun j i => G i j := rfl
  have hBup (x : Fin n → ℝ) : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ s1 * (x ⬝ᵥ x) :=
    (B.mulVec_dotProduct_mulVec_self_le x).trans (mul_le_mul_of_nonneg_right hhi
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
  have hHup (x : Fin n → ℝ) : (Hᵀ *ᵥ x) ⬝ᵥ (Hᵀ *ᵥ x) ≤ C ^ 2 * (x ⬝ᵥ x) := by
    refine (Hᵀ.mulVec_dotProduct_mulVec_self_le x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hHt ▸ hGn) 2)
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _))
  obtain ⟨U, s, hU, hs, hUs⟩ := exists_frame_diagonal_mul_of_le B H hc hs0 hs1 hlo hBup
    (hHt ▸ hG) hHup
  refine ⟨U, s, hU, hs, ?_⟩
  rw [← Matrix.mul_smul]
  exact hUs

/-- The singular value bounds for a layer wider than the input, by transposition. -/
private lemma exists_tendsto_measure_not_wideBounds {d r : ℕ → ℕ} {ρ c0 : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) (hc0 : 0 < c0) (hd : Tendsto d atTop atTop)
    (hdr : ∀ᶠ k in atTop, (d k : ℝ) ≤ ρ * r k)
    (hratio : Tendsto (fun k => (d k : ℝ) / r k) atTop (𝓝 c0)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ Tendsto (fun k => γ[d k, r k] {G |
      ¬ ((∀ x : Fin (d k) → ℝ, c * (x ⬝ᵥ x) ≤
          (((√(r k))⁻¹ • Matrix.of fun j i => G i j) *ᵥ x) ⬝ᵥ
            (((√(r k))⁻¹ • Matrix.of fun j i => G i j) *ᵥ x)) ∧
        ‖(√(r k))⁻¹ • Matrix.of fun j i => G i j‖ ≤ C)}) atTop (𝓝 0) := by
  obtain ⟨c, C, hc, hC, h⟩ := exists_tendsto_measure_not_singularBounds (d := r) (r := d) hρ0 hρ1
    hc0 hd hdr hratio
  refine ⟨c, C, hc, hC, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) fun k => ?_⟩
  exact measure_preimage_transpose_le (gaussianReal 0 1) {H : Fin (r k) → Fin (d k) → ℝ |
    ¬ ((∀ x : Fin (d k) → ℝ, c * (x ⬝ᵥ x) ≤
        (((√(r k))⁻¹ • Matrix.of H) *ᵥ x) ⬝ᵥ (((√(r k))⁻¹ • Matrix.of H) *ᵥ x)) ∧
      ‖(√(r k))⁻¹ • Matrix.of H‖ ≤ C)}

/-- The layers have a frame of rank `min r d` with probability close to one, whether the width is
below or above the input dimension. -/
private lemma exists_tendsto_measure_not_frame {s0 s1 q β D : ℝ} (hs0 : 0 < s0) (hs1 : 0 ≤ s1)
    (hlo : ∀ k y, s0 * (y ⬝ᵥ y) ≤ (M k *ᵥ y) ⬝ᵥ (M k *ᵥ y))
    (hhi : ∀ k, ‖M k‖ ^ 2 ≤ s1) (hp0 : ∀ k, 0 < p k) (hr : Tendsto r atTop atTop)
    (hd : Tendsto d atTop atTop)
    (hq : Tendsto (fun k => (p k : ℝ) / r k) atTop (𝓝 q)) (hβ0 : 0 < β) (hβ1 : β ≠ 1)
    (hβ : Tendsto (fun k => (d k : ℝ) / r k) atTop (𝓝 β)) (hD0 : 0 < D)
    (hD : ∀ k, (d k : ℝ) ≤ D * p k) (hpr : ∀ k, p k ≤ r k) :
    ∃ a b qm : ℝ, 0 < a ∧
      Tendsto (fun k => (p k : ℝ) / (min (r k) (d k) : ℕ)) atTop (𝓝 qm) ∧
      Tendsto (fun k => γ[d k, r k] (𝐇[k, a, b])ᶜ) atTop (𝓝 0) := by
  have hr0 (k : ℕ) : 0 < r k := (hp0 k).trans_le (hpr k)
  have hr0' (k : ℕ) : (0 : ℝ) < r k := Nat.cast_pos.2 (hr0 k)
  rcases lt_or_gt_of_ne hβ1 with h | h
  · obtain ⟨ρ', hρ', h1⟩ := exists_between h
    have hev : ∀ᶠ k in atTop, (d k : ℝ) ≤ ρ' * r k := (hβ.eventually_le_const hρ').mono
      fun k hk => (div_le_iff₀ (hr0' k)).1 hk
    have hmin : ∀ᶠ k in atTop, min (r k) (d k) = d k := hev.mono fun k hk => by
      refine min_eq_right ?_
      exact_mod_cast hk.trans (mul_le_of_le_one_left (hr0' k).le h1.le)
    obtain ⟨c, C, hc, _, hG⟩ := exists_tendsto_measure_not_wideBounds (hβ0.trans hρ') h1 hβ0 hd
      hev hβ
    refine ⟨s0 * c, s1 * C ^ 2, q / β, mul_pos hs0 hc, ?_, ?_⟩
    · refine (hq.div hβ hβ0.ne').congr' (hmin.mono fun k hk => ?_)
      change (p k : ℝ) / r k / ((d k : ℝ) / r k) = (p k : ℝ) / (min (r k) (d k) : ℕ)
      rw [hk, div_div_div_cancel_right₀ (hr0' k).ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
      (.of_forall fun _ => zero_le) (hmin.mono fun k hk => measure_mono ?_)
    exact Set.compl_subset_comm.1 fun G hG' => exists_frame_wide (by rw [hk]) hs0 hs1 hc
      (hlo k) (hhi k) (not_not.1 hG').1 (not_not.1 hG').2
  · obtain ⟨ρ', h1, hρ'⟩ := exists_between (inv_lt_one_of_one_lt₀ h)
    have hratio : Tendsto (fun k => (r k : ℝ) / d k) atTop (𝓝 β⁻¹) := by
      simpa only [inv_div] using hβ.inv₀ hβ0.ne'
    have hd0 : ∀ᶠ k in atTop, (0 : ℝ) < d k :=
      (hd.eventually_gt_atTop 0).mono fun k hk => Nat.cast_pos.2 hk
    have hev : ∀ᶠ k in atTop, (r k : ℝ) ≤ ρ' * d k :=
      ((hratio.eventually_le_const h1).and hd0).mono fun k hk => (div_le_iff₀ hk.2).1 hk.1
    have hmin : ∀ᶠ k in atTop, min (r k) (d k) = r k := (hev.and hd0).mono fun k hk => by
      refine min_eq_left ?_
      exact_mod_cast hk.1.trans (mul_le_of_le_one_left hk.2.le hρ'.le)
    obtain ⟨c, C, hc, _, hG⟩ := exists_tendsto_measure_not_singularBounds
      ((inv_pos.2 hβ0).trans h1) hρ' (inv_pos.2 hβ0) hr hev hratio
    refine ⟨s0 * c, (√D * √s1 * C) ^ 2, q, mul_pos hs0 hc, ?_, ?_⟩
    · exact hq.congr' (hmin.mono fun k hk => by simp only [hk])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
      (.of_forall fun _ => zero_le) ((hmin.and hev).mono fun k hk => measure_mono ?_)
    have hrd : r k ≤ d k := by
      exact_mod_cast hk.2.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ'.le)
    exact Set.compl_subset_comm.1 fun G hG' => exists_frame_narrow (by rw [hk.1]) (hr0 k) hrd
      ((hD k).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hpr k)) hD0.le)) hs0 hc (hlo k)
      (hhi k) (not_not.1 hG').1 (not_not.1 hG').2

/-- The rescaled covariance in terms of the feature matrix. -/
private lemma rescaled_cov_eq {k : ℕ} (hlam : 0 < 𝛌[k]) (G : Fin (d k) → Fin (r k) → ℝ) :
    𝐊[k, G] = (𝛌[k])⁻¹ • (((√(r k))⁻¹ • (M k * Matrix.of G)) *
      ((√(r k))⁻¹ • (M k * Matrix.of G))ᵀ) := by
  rw [sum_vecMulVec_mulVec_col]
  simp only [Matrix.smul_mul, transpose_smul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [← mul_inv, ← mul_inv, ← mul_inv, Real.mul_self_sqrt hlam.le,
    Real.mul_self_sqrt (Nat.cast_nonneg _), mul_inv]
  exact mul_comm _ _

private lemma eq_mul_diagonal_div_mul {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    {s : Fin r → ℝ} {K W : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} (hK : K = lam⁻¹ • W)
    (hW : W = U * diagonal s * Uᵀ) : K = U * diagonal (fun i => s i / lam) * Uᵀ := by
  have e1 : diagonal (fun i => s i / lam) = lam⁻¹ • diagonal s := by
    rw [← diagonal_smul]
    congr 1
    funext i
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  rw [hK, hW, e1, Matrix.mul_smul, Matrix.smul_mul]

private lemma dotProduct_target_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {s1 : ℝ}
    (hn : 0 < n) (hs1 : 0 ≤ s1) (hhi : ‖B‖ ^ 2 ≤ s1) (hw : |(w ⬝ᵥ w - n) / n| < 1) :
    ((√n)⁻¹ • (B *ᵥ w)) ⬝ᵥ ((√n)⁻¹ • (B *ᵥ w)) ≤ 2 * s1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [abs_lt, lt_div_iff₀ hn', div_lt_iff₀ hn'] at hw
  have h1 := (B.mulVec_dotProduct_mulVec_self_le w).trans
    (mul_le_mul hhi (show w ⬝ᵥ w ≤ 2 * n by linarith [hw.2])
      (Finset.sum_nonneg fun i _ => mul_self_nonneg _) hs1)
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt hn'.le, inv_mul_le_iff₀ hn']
  exact h1.trans_eq (by ring)

/-- Along good points the equivalent of the risk at the rescaled spectrum approaches the limit. -/
private lemma exists_penalty_equivalent_of_good {s1 ρ c D σ0 σ1 l0 ν1 : ℝ} (σ_sq : ℝ)
    {m : ℕ → ℕ}
    (hM : ∀ k, (M k)ᵀ = M k) (hs1 : 0 ≤ s1) (hhi : ∀ k, ‖M k‖ ^ 2 ≤ s1) (hp0 : ∀ k, 0 < p k)
    (hρ : ρ < 1) (hpr : ∀ k, (p k : ℝ) ≤ ρ * r k) (hpm : ∀ k, p k ≤ m k)
    (hmd : ∀ k, m k ≤ d k) (hd0 : ∀ k, 0 < d k)
    (hD : ∀ k, (d k : ℝ) ≤ D * p k) (hq : ∀ k, (p k : ℝ) / r k < 1) (hν : ∀ k, 0 < ν k)
    (hν1 : ∀ k, ν k ≤ ν1) (hc : 0 < c) (hτ : ∀ k, 𝛕[k] ≤ (1 - c) * p k)
    (htr : ∀ k, (M k * M k * (M k * M k + ν k • 1)⁻¹).trace = (p k : ℝ))
    (hσ0 : 0 < σ0) (hl0 : 0 < l0) (hl : ∀ k, l0 ≤ 𝛌[k]) (hl1 : ∀ k, 𝛌[k] ≤ ν1) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (y : ∀ k, (Fin (d k) → Fin (r k) → ℝ) × (Fin (d k) → ℝ))
    {H : ∀ k, Set (Fin (d k) → Fin (r k) → ℝ)} (hy : ∀ k, y k ∈ 𝐅[k, H k, e k])
    (U : ∀ k, Matrix (Fin (d k)) (Fin (m k)) ℝ) (s : ∀ k, Fin (m k) → ℝ)
    (hU : ∀ k, (U k)ᵀ * U k = 1) (hs : ∀ k i, s k i ∈ Icc σ0 σ1)
    (hK : ∀ k, 𝐊[k, (y k).1] = U k * diagonal (fun i => s k i / 𝛌[k]) * (U k)ᵀ) :
    ∃ κ : ℕ → ℝ, (∀ᶠ k in atTop, 0 < κ k ∧
        ∑ i, s k i / 𝛌[k] / (s k i / 𝛌[k] + κ k) = p k) ∧
      Tendsto (fun k => (p k : ℝ) / (p k - ∑ i, (s k i / 𝛌[k] / (s k i / 𝛌[k] + κ k)) ^ 2) *
            ((κ k • ((𝐊[k, (y k).1] + κ k • 1)⁻¹ *ᵥ ((√(d k))⁻¹ • (M k *ᵥ (y k).2)))) ⬝ᵥ
              (κ k • ((𝐊[k, (y k).1] + κ k • 1)⁻¹ *ᵥ ((√(d k))⁻¹ • (M k *ᵥ (y k).2))))) +
          σ_sq * ((∑ i, (s k i / 𝛌[k] / (s k i / 𝛌[k] + κ k)) ^ 2) /
            (p k - ∑ i, (s k i / 𝛌[k] / (s k i / 𝛌[k] + κ k)) ^ 2)) - 𝐑∞[k, σ_sq])
        atTop (𝓝 0) := by
  have hlam (k : ℕ) : 0 < 𝛌[k] := hl0.trans_le (hl k)
  have hx (k : ℕ) (i : Fin (m k)) : s k i / 𝛌[k] ∈ Icc (σ0 / ν1) (σ1 / l0) :=
    ⟨div_le_div₀ (hσ0.le.trans (hs k i).1) (hs k i).1 (hlam k) (hl1 k),
      div_le_div₀ (hσ0.le.trans ((hs k i).1.trans (hs k i).2)) (hs k i).2 hl0 (hl k)⟩
  have hν10 : 0 < ν1 := (hν 0).trans_le (hν1 0)
  have hstat (k : ℕ) := statistics_trace_bounds (hM k) (hd0 k) (hν k) (hq k) (htr k)
    (x := fun i => s k i / 𝛌[k]) (fun i => (div_pos hσ0 hν10).trans_le (hx k i).1) (hU k)
    (S' := 𝐒'[k]) (T' := 𝐓'[k]) (K := 𝐊[k, (y k).1]) (R := 𝐑[k, (y k).1]) (e := e k) rfl rfl
    (hK k) rfl (hy k).2.1.le (hy k).2.2.1.le
  have hRt (k : ℕ) : (𝐑[k, (y k).1])ᵀ = 𝐑[k, (y k).1] := by
    have h := (posSemidef_rescaled (M := M) (ν := ν) (p := p) (y k).1).transpose_inv_add_smul_one
      one_pos
    rwa [one_smul] at h
  exact tendsto_equivalent_of_statistics (d := d) (m := m) (r := r) (p := p) σ_sq (a0 := σ0 / ν1)
    (a1 := σ1 / l0) (h := 2 * s1) (D := D) (ν1 := ν1) (div_pos hσ0 hν10) hρ hc (ν := ν)
    (e := e) (τ := fun k => 𝛕[k]) (fun k i => s k i / 𝛌[k]) hx (fun k => 𝐊[k, (y k).1])
    (fun k => posSemidef_rescaled _) (fun k => (√(d k))⁻¹ • (M k *ᵥ (y k).2))
    (fun k => dotProduct_target_le (hd0 k) hs1 (hhi k) (hy k).2.2.2.2.2) hp0 hpr hpm hmd hD he hν
    hν1
    (fun k => trace_sq_shrinkage_nonneg (hM k) (hν k)) hτ (fun k => (hstat k).1)
    (fun k => (hstat k).2)
    (fun k => statistics_bias_bound (hM k) (hd0 k) (hν k) (hq k) (htr k) (y k).2 (S' := 𝐒'[k])
      (T' := 𝐓'[k]) (R := 𝐑[k, (y k).1]) rfl rfl (hRt k) (hy k).2.2.2.1.le (hy k).2.2.2.2.1.le)

/-- The resolvent statistics of a matrix with a frame, read off its rescaling `K = λ⁻¹ W` at the
rescaled ridge `κ`. -/
private lemma lowRank_rescaled_statistics {n r w : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    {A : Matrix (Fin n) (Fin w) ℝ}
    {s : Fin r → ℝ} (hU : Uᵀ * U = 1) (hs : ∀ i, 0 < s i) (hA : A * Aᵀ = U * diagonal s * Uᵀ)
    {lam κ : ℝ} (hlam : 0 < lam) {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (hKA : K = lam⁻¹ • (A * Aᵀ)) (hκ : 0 < κ) (θ : Fin n → ℝ) :
    (A * Aᵀ * (A * Aᵀ + (lam * κ) • 1)⁻¹).trace = ∑ i, s i / lam / (s i / lam + κ) ∧
      (A * Aᵀ * (A * Aᵀ + (lam * κ) • 1)⁻¹ * (A * Aᵀ * (A * Aᵀ + (lam * κ) • 1)⁻¹)).trace =
        ∑ i, (s i / lam / (s i / lam + κ)) ^ 2 ∧
      (lam * κ) • ((A * Aᵀ + (lam * κ) • 1)⁻¹ *ᵥ θ) = κ • ((K + κ • 1)⁻¹ *ᵥ θ) := by
  have hl := hlam.ne'
  have hres := lowRank_resolvent_statistics hU hs (mul_pos hlam hκ) hA θ
  have hsdiv (i : Fin r) : s i / (s i + lam * κ) = s i / lam / (s i / lam + κ) := by
    rw [div_add' _ _ _ hl, div_div_div_cancel_right₀ hl, mul_comm]
  refine ⟨by rw [hres.1]; simp only [hsdiv], ?_, ?_⟩
  · rw [hres.2.1]
    exact Finset.sum_congr rfl fun i _ => by rw [← hsdiv, div_pow]
  have hW : A * Aᵀ = lam • K := by rw [hKA, smul_smul, mul_inv_cancel₀ hl, one_smul]
  have hu := (Matrix.isUnit_iff_isUnit_det _).1 (hK.isUnit_add_smul_one hκ)
  have hinv : (A * Aᵀ + (lam * κ) • 1)⁻¹ = lam⁻¹ • (K + κ • 1)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    have e1 : A * Aᵀ + (lam * κ) • 1 = lam • (K + κ • 1) := by
      rw [hW, smul_add, smul_smul lam κ]
    rw [e1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hl, one_smul,
      Matrix.mul_nonsing_inv _ hu]
  rw [hinv, smul_mulVec, smul_smul]
  congr 1
  field_simp

/-- **From the rescaled equivalent to the risk**: if `M_k M_kᵀ` has a frame with spectrum in
`[σ₀, σ₁]`, `K_k` is its multiple by `λ_k⁻¹` and the equivalent of `K_k` approaches `T_k`, then the
risk of the features `M_k` approaches `T_k` with probability close to one. -/
private lemma tendsto_measure_lowRankRisk_sub_of_rescaled {p n r w : ℕ → ℕ} {ρ h σ0 σ1 : ℝ}
    (σ_sq : ℝ) (hρ1 : ρ < 1) (hp0 : ∀ k, 0 < p k) (hr : Tendsto r atTop atTop)
    (hratio : Tendsto (fun k => (p k : ℝ) / (r k : ℝ)) atTop (𝓝 ρ)) (hσ0 : 0 < σ0)
    (A : ∀ k, Matrix (Fin (n k)) (Fin (w k)) ℝ) (U : ∀ k, Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (s : ∀ k, Fin (r k) → ℝ) (hU : ∀ k, (U k)ᵀ * U k = 1) (hs : ∀ k i, s k i ∈ Icc σ0 σ1)
    (hA : ∀ k, A k * (A k)ᵀ = U k * diagonal (s k) * (U k)ᵀ) (lam : ℕ → ℝ) (hlam : ∀ k, 0 < lam k)
    (K : ∀ k, Matrix (Fin (n k)) (Fin (n k)) ℝ) (hK : ∀ k, (K k).PosSemidef)
    (hKA : ∀ k, K k = (lam k)⁻¹ • (A k * (A k)ᵀ))
    (θ : ∀ k, Fin (n k) → ℝ) (hθ : ∀ k, θ k ⬝ᵥ θ k ≤ h) (T κ : ℕ → ℝ)
    (hκ : ∀ᶠ k in atTop, 0 < κ k ∧ ∑ i, s k i / lam k / (s k i / lam k + κ k) = p k)
    (hT : Tendsto (fun k => (p k : ℝ) / (p k - ∑ i, (s k i / lam k / (s k i / lam k + κ k)) ^ 2) *
          ((κ k • ((K k + κ k • 1)⁻¹ *ᵥ θ k)) ⬝ᵥ (κ k • ((K k + κ k • 1)⁻¹ *ᵥ θ k))) +
        σ_sq * ((∑ i, (s k i / lam k / (s k i / lam k + κ k)) ^ 2) /
          (p k - ∑ i, (s k i / lam k / (s k i / lam k + κ k)) ^ 2)) - T k) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[p k, n k] {Z | ε ≤
      |conditionalRisk σ_sq (θ k) (Matrix.of Z) (A k) - T k|}) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hκ
  have hsh := tendsto_add_atTop_nat N
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  have hκ' (k : ℕ) := hN (k + N) (Nat.le_add_left N k)
  set κo : ℕ → ℝ := fun k => lam (k + N) * κ (k + N) with hκo
  have hκo0 (k : ℕ) : 0 < κo k := mul_pos (hlam _) (hκ' k).1
  have hres (k : ℕ) := lowRank_rescaled_statistics (hU (k + N))
    (fun i => hσ0.trans_le (hs (k + N) i).1) (hA (k + N)) (hlam (k + N)) (hK (k + N))
    (hKA (k + N)) (hκ' k).1 (θ (k + N))
  have hsum1 (k : ℕ) := (hres k).1.trans (hκ' k).2
  have hlow := tendsto_measure_lowRankRisk_sub_resolvent σ_sq (ρ := ρ)
    (p := fun k => p (k + N)) (n := fun k => n (k + N)) (m := fun k => w (k + N))
    (r := fun k => r (k + N)) (s0 := σ0) (s1 := σ1) (h := h) hρ1 (fun k => hp0 _) (hr.comp hsh)
    (hratio.comp hsh) hσ0 (fun k => A (k + N))
    (fun k => ⟨U (k + N), s (k + N), hU _, hs _, hA _⟩) (fun k => θ (k + N)) (fun k => hθ _)
    (fun k => lam (k + N) * κ (k + N))
    (fun k => mul_pos (hlam _) (hκ' k).1) hsum1 (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlow
    (.of_forall fun _ => zero_le) ?_
  have hclose := (hT.comp hsh).norm
  rw [norm_zero] at hclose
  filter_upwards [hclose.eventually_lt_const (half_pos hε)] with k hk
  refine measure_mono fun Z hZ => ?_
  simp only [Set.mem_ofPred_eq, Function.comp_apply, Real.norm_eq_abs] at hZ hk ⊢
  rw [(hres k).2.1, (hres k).2.2]
  have hz := hZ.trans (abs_sub_le _ ((p (k + N) : ℝ) / (p (k + N) -
      ∑ i, (s (k + N) i / lam (k + N) / (s (k + N) i / lam (k + N) + κ (k + N))) ^ 2) *
        ((κ (k + N) • ((K (k + N) + κ (k + N) • 1)⁻¹ *ᵥ θ (k + N))) ⬝ᵥ
          (κ (k + N) • ((K (k + N) + κ (k + N) • 1)⁻¹ *ᵥ θ (k + N)))) +
      σ_sq * ((∑ i, (s (k + N) i / lam (k + N) /
          (s (k + N) i / lam (k + N) + κ (k + N))) ^ 2) /
        (p (k + N) - ∑ i, (s (k + N) i / lam (k + N) /
          (s (k + N) i / lam (k + N) + κ (k + N))) ^ 2))) _)
  linarith

/-- Along points of the good sets the risk approaches its limit. -/
private lemma tendsto_measure_risk_of_good {s1 ρ qm c D a b l0 ν1 : ℝ} (σ_sq : ℝ)
    (hM : ∀ k, (M k)ᵀ = M k) (hs1 : 0 ≤ s1) (hhi : ∀ k, ‖M k‖ ^ 2 ≤ s1) (hp0 : ∀ k, 0 < p k)
    (hρ : ρ < 1) (hpr : ∀ k, (p k : ℝ) ≤ ρ * r k) (hpm : ∀ k, p k ≤ min (r k) (d k))
    (hd0 : ∀ k, 0 < d k) (hD : ∀ k, (d k : ℝ) ≤ D * p k) (hq : ∀ k, (p k : ℝ) / r k < 1)
    (hν : ∀ k, 0 < ν k) (hν1 : ∀ k, ν k ≤ ν1) (hc : 0 < c) (hτ : ∀ k, 𝛕[k] ≤ (1 - c) * p k)
    (htr : ∀ k, (M k * M k * (M k * M k + ν k • 1)⁻¹).trace = (p k : ℝ)) (ha : 0 < a)
    (hl0 : 0 < l0) (hl : ∀ k, l0 ≤ 𝛌[k]) (hl1 : ∀ k, 𝛌[k] ≤ ν1) {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hptop : Tendsto p atTop atTop)
    (hqm : Tendsto (fun k => (p k : ℝ) / (min (r k) (d k) : ℕ)) atTop (𝓝 qm)) (hqmρ : qm ≤ ρ)
    (y : ∀ k, (Fin (d k) → Fin (r k) → ℝ) × (Fin (d k) → ℝ))
    (hy : ∀ k, y k ∈ 𝐅[k, 𝐇[k, a, b], e k]) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => γ[p k, d k] {Z | ε ≤
      |conditionalRisk σ_sq ((√(d k))⁻¹ • (M k *ᵥ (y k).2)) (Matrix.of Z) (𝐀[k, (y k).1]) -
        𝐑∞[k, σ_sq]|}) atTop (𝓝 0) := by
  have hlam (k : ℕ) : 0 < 𝛌[k] := hl0.trans_le (hl k)
  choose U s hU hs hA using fun k => (hy k).1
  have hKA (k : ℕ) := rescaled_cov_eq (M := M) (ν := ν) (p := p) (hlam k) (y k).1
  have hK (k : ℕ) := eq_mul_diagonal_div_mul (hKA k) (hA k)
  obtain ⟨κ, hκ, hlim⟩ := exists_penalty_equivalent_of_good (d := d) (r := r) (p := p) (M := M)
    (ν := ν) σ_sq (m := fun k => min (r k) (d k)) hM hs1 hhi hp0 hρ hpr hpm
    (fun k => min_le_right _ _) hd0 hD hq hν hν1 hc hτ htr ha hl0 hl hl1 he y hy U s hU hs hK
  exact tendsto_measure_lowRankRisk_sub_of_rescaled σ_sq (p := p) (n := d)
    (r := fun k => min (r k) (d k)) (ρ := qm) (hqmρ.trans_lt hρ) hp0
    (tendsto_atTop_mono hpm hptop) hqm ha (fun k => 𝐀[k, (y k).1]) U s hU hs hA (fun k => 𝛌[k])
    hlam (fun k => 𝐊[k, (y k).1]) (fun k => posSemidef_rescaled _) hKA
    (fun k => (√(d k))⁻¹ • (M k *ᵥ (y k).2))
    (fun k => dotProduct_target_le (hd0 k) hs1 (hhi k) (hy k).2.2.2.2.2)
    (fun k => 𝐑∞[k, σ_sq]) κ hκ hlim hε

/-- **The minimum norm risk of one Gaussian layer on structured data** (Corollary 12.3.4 and formula
(12.27), first case, at depth one, of Zavatone-Veth's thesis, which derives it with the replica
method). The data covariance is `M²` with `s₀ ≤ M² ≤ s₁`, the features are `M G / √r` and the
target is `M w / √d`. Both the width `r` and the input dimension `d` exceed the number `p` of
samples, in either order, and `d / r → β ≠ 1`. Outside a set of `(G, w)` of vanishing probability,
the risk is close to `p ν / (d (1 - p / r)) + σ² ((1 - μ₀) / μ₀ + (p / r) / (1 - p / r))` with data
probability close to one, uniformly. -/
theorem exists_tendsto_measure_structuredLowRankRisk {s0 s1 q β ρ : ℝ} (σ_sq : ℝ)
    (hM : ∀ k, (M k)ᵀ = M k) (hs0 : 0 < s0)
    (hlo : ∀ k y, s0 * (y ⬝ᵥ y) ≤ (M k *ᵥ y) ⬝ᵥ (M k *ᵥ y)) (hhi : ∀ k, ‖M k‖ ^ 2 ≤ s1)
    (hp0 : ∀ k, 0 < p k) (hρ : ρ < 1) (hpr : ∀ k, (p k : ℝ) ≤ ρ * r k)
    (hpd : ∀ k, (p k : ℝ) ≤ ρ * d k) (hr : Tendsto r atTop atTop) (hq0 : 0 < q)
    (hq : Tendsto (fun k => (p k : ℝ) / r k) atTop (𝓝 q))
    (hβ : Tendsto (fun k => (d k : ℝ) / r k) atTop (𝓝 β)) (hβ1 : β ≠ 1) (hν : ∀ k, 0 < ν k)
    (htr : ∀ k, (M k * M k * (M k * M k + ν k • 1)⁻¹).trace = p k) :
    ∃ F : ∀ k, Set ((Fin (d k) → Fin (r k) → ℝ) × (Fin (d k) → ℝ)),
      Tendsto (fun k => ((γ[d k, r k]).prod (γ[d k])) (F k)ᶜ) atTop (𝓝 0) ∧
      ∀ ε > 0, Tendsto (fun k => ⨆ y ∈ F k, γ[p k, d k] {Z | ε ≤
        |conditionalRisk σ_sq ((√(d k))⁻¹ • (M k *ᵥ y.2)) (Matrix.of Z) (𝐀[k, y.1]) -
          𝐑∞[k, σ_sq]|}) atTop (𝓝 0) := by
  have hp0' (k : ℕ) : (0 : ℝ) < p k := Nat.cast_pos.2 (hp0 k)
  have hρ0 : 0 < ρ := pos_of_mul_pos_left ((hp0' 0).trans_le (hpr 0)) (Nat.cast_nonneg _)
  have hle {n : ℕ → ℕ} (h : ∀ k, (p k : ℝ) ≤ ρ * n k) (k : ℕ) : p k ≤ n k := by
    exact_mod_cast (h k).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ.le)
  obtain ⟨hβ0, hptop, hdtop, D, hD0, hD⟩ :=
    exists_size_bounds hp0 (hle hpr) hr hq0 hq hβ (hle hpd)
  have hr0 (k : ℕ) : 0 < r k := (hp0 k).trans_le (hle hpr k)
  have hd0 (k : ℕ) : 0 < d k := (hp0 k).trans_le (hle hpd k)
  have hs1 := pos_of_covariance_bounds (hd0 0) hs0 (hlo 0) (hhi 0)
  obtain ⟨ν0, ν1, c, hν00, hν10, hc, hb⟩ := exists_penalty_bounds hM hs0 hs1 hlo hhi hp0 hρ0 hρ
    hpd hν hD0 hD htr
  have hq1 (k : ℕ) : (p k : ℝ) / r k ≤ ρ := (div_le_iff₀ (Nat.cast_pos.2 (hr0 k))).2 (hpr k)
  have hq1' (k : ℕ) : (p k : ℝ) / r k < 1 := (hq1 k).trans_lt hρ
  have hlam (k : ℕ) : 0 < 𝛌[k] := mul_pos (hν k) (sub_pos.2 (hq1' k))
  have hl00 : 0 < ν0 * (1 - ρ) := mul_pos hν00 (sub_pos.2 hρ)
  have hl (k : ℕ) : ν0 * (1 - ρ) ≤ 𝛌[k] :=
    mul_le_mul (hb k).1 (by linarith [hq1 k]) (sub_pos.2 hρ).le (hν k).le
  have hl1 (k : ℕ) : 𝛌[k] ≤ ν1 :=
    (mul_le_of_le_one_right (hν k).le (sub_le_self _ (by positivity))).trans (hb k).2.1
  obtain ⟨a, b, qm, ha, hqm, hG⟩ := exists_tendsto_measure_not_frame hs0 hs1.le hlo hhi hp0 hr
    hdtop hq hβ0 hβ1 hβ hD0 hD (hle hpr)
  have hpm (k : ℕ) : p k ≤ min (r k) (d k) := le_min (hle hpr k) (hle hpd k)
  have hqmρ : qm ≤ ρ := le_of_tendsto' hqm fun k => by
    rw [div_le_iff₀ (Nat.cast_pos.2 ((hp0 k).trans_le (hpm k))), Nat.cast_min,
      mul_min_of_nonneg _ _ hρ0.le]
    exact le_min (hpr k) (hpd k)
  obtain ⟨e, he, hFc⟩ := exists_tolerance_good_set (s1 := s1) hM hhi hlam
    (fun k => norm_rescaled_le (hM k) hl00 (hl k) hs1.le (hhi k)) hq1' hν hr0 hd0 htr hβ0 hr
    hdtop hβ (fun k => 𝐇[k, a, b]) hG
  refine ⟨fun k => 𝐅[k, 𝐇[k, a, b], e k], hFc, fun ε hε => ?_⟩
  refine ENNReal.tendsto_biSup_of_forall_tendsto (fun k => 𝐅[k, 𝐇[k, a, b], e k]) _
    (fun _ _ => prob_le_one) fun y hy => ?_
  have hnonempty : ∀ᶠ k in atTop, (𝐅[k, 𝐇[k, a, b], e k]).Nonempty := by
    filter_upwards [hFc.eventually_lt_const one_pos] with k hk
    refine Set.ne_empty_iff_nonempty.1 fun h => ?_
    rw [h, Set.compl_empty, measure_univ] at hk
    exact lt_irrefl _ hk
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hy.and hnonempty)
  have hsh := tendsto_add_atTop_nat N
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  have hmem (k : ℕ) : y (k + N) ∈ 𝐅[k + N, 𝐇[k + N, a, b], e (k + N)] :=
    (hN _ (Nat.le_add_left N k)).1 (hN _ (Nat.le_add_left N k)).2
  exact tendsto_measure_risk_of_good (d := fun k => d (k + N)) (r := fun k => r (k + N))
    (p := fun k => p (k + N)) (M := fun k => M (k + N)) (ν := fun k => ν (k + N)) σ_sq
    (fun k => hM _) hs1.le (fun k => hhi _) (fun k => hp0 _) hρ (fun k => hpr _) (fun k => hpm _)
    (fun k => hd0 _) (fun k => hD _) (fun k => hq1' _) (fun k => hν _) (fun k => (hb _).2.1) hc
    (fun k => (hb _).2.2) (fun k => htr _) ha hl00 (fun k => hl _) (fun k => hl1 _)
    (e := fun k => e (k + N)) (he.comp hsh) (hptop.comp hsh) (hqm.comp hsh) hqmρ
    (fun k => y (k + N)) hmem hε

end LinearRegression.DoubleDescent
