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
import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.Ridge.RidgeEffectiveRegularization
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GaussianProductSingularValue
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.GaussianSamplesStatistics
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.LowRankRandomLayers
import LeanMachineLearning.Optimization.LinearRegression.DoubleDescent.RandomMatrixFoundations

/-!
# The minimum norm risk of one Gaussian layer on structured data

The data have covariance `S = M²`, with `M` symmetric and `s₀ ≤ S ≤ s₁`, and the features are
`A = M G / √r`, with `G` a `d × r` standard Gaussian matrix. The target is `θ = M w / √d` with `w`
standard Gaussian. In the proportional regime `p / r → q < 1`, `d / r → β > 1`, the risk of the minimum
norm interpolant converges in probability to
`p ν / (d (1 - p / r)) + σ² ((1 - μ₀) / μ₀ + (p / r) / (1 - p / r))`,
where `tr (S (S + ν)⁻¹) = p` and `μ₀ = 1 - tr ((S (S + ν)⁻¹)²) / p`.

## Main results

* `LinearRegression.DoubleDescent.exists_tendsto_measure_structuredLowRankRisk`

## References

* J. A. Zavatone-Veth, *Statistical mechanics of learning in neural networks*, PhD thesis,
  Corollary 12.3.4 and formula (12.27), first case, at depth one; derived there with the replica method.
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

/-- A Gaussian quadratic form is square integrable. -/
private lemma memLp_two_quadForm_gaussian {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    MemLp (fun w => w ⬝ᵥ (B *ᵥ w)) 2 (γ[d]) := by
  have hg (j : Fin d) : MemLp (fun g : Fin d → ℝ => g j) 4 (γ[d]) :=
    (memLp_id_gaussianReal 4).comp_measurePreserving (measurePreserving_eval _ j)
  have hw (i : Fin d) : MemLp (fun g : Fin d → ℝ => (B *ᵥ g) i) 4 (γ[d]) := by
    change MemLp (fun g : Fin d → ℝ => ∑ j, B i j * g j) 4 (γ[d])
    exact memLp_finsetSum _ fun j _ => (hg j).const_mul (B i j)
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]⟩
  exact memLp_finsetSum _ fun i _ => (hg i).fun_mul (hw i)

/-- Chebyshev's inequality for a Gaussian quadratic form, uniformly in the matrix. -/
private lemma measure_le_abs_quadForm_sub_trace_le {d : ℕ} (hd : 0 < d)
    (B : Matrix (Fin d) (Fin d) ℝ) {b δ : ℝ} (hB : ‖B‖ ≤ b) (hδ : 0 < δ) :
    γ[d] {w | δ ≤ |(w ⬝ᵥ (B *ᵥ w) - B.trace) / d|} ≤
      ENNReal.ofReal (2 * b ^ 2 / (d * δ ^ 2)) := by
  have hid : (γ[d]).map (fun g => (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ g) = γ[d] := by
    simp only [one_mulVec, Measure.map_id']
  have hint := integral_sq_quadForm_sub_trace_map_mulVec_le (1 : Matrix (Fin d) (Fin d) ℝ) B
  rw [hid, transpose_one, mul_one, mul_one, Fintype.card_fin] at hint
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd
  rw [norm_one, one_pow, mul_one] at hint
  have hmem : MemLp (fun w : Fin d → ℝ => w ⬝ᵥ (B *ᵥ w) - B.trace) 2 (γ[d]) :=
    (memLp_two_quadForm_gaussian B).sub (memLp_const _)
  have hmar := mul_meas_ge_le_integral_of_nonneg (μ := γ[d]) (.of_forall fun w => sq_nonneg _)
    hmem.integrable_sq ((d * δ) ^ 2)
  have hsub : {w : Fin d → ℝ | δ ≤ |(w ⬝ᵥ (B *ᵥ w) - B.trace) / d|} ⊆
      {w | (d * δ) ^ 2 ≤ (w ⬝ᵥ (B *ᵥ w) - B.trace) ^ 2} := fun w (hw : δ ≤ _) => by
    rw [abs_div, Nat.abs_cast, le_div_iff₀ (Nat.cast_pos.2 hd), mul_comm] at hw
    exact (pow_le_pow_left₀ (by positivity) hw 2).trans_eq (sq_abs _)
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have h := hmar.trans (hint.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hB 2) (by positivity)))
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ hd0
  linear_combination h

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
  have hcomm : R0 * S = S * R0 := by
    have h := congrArg transpose hQ
    have hSt : Sᵀ = S := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hS.isHermitian.eq
    have hRt : R0ᵀ = R0 := hS.transpose_inv_add_smul_one hν
    rw [transpose_mul, hRt, hSt] at h
    rw [← h, ← hQ, ← sub_eq_zero]
    have h2 := congrArg transpose hres
    rw [transpose_smul, hRt, transpose_sub, transpose_one] at h2
    have h3 : Qᵀ = Q := by
      rw [← sub_right_inj (a := (1 : Matrix (Fin d) (Fin d) ℝ)), ← h2, hres]
    rw [h3, sub_self]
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

/-- **The statistics at one point.** Let `K' = U diag(x) Uᵀ` be the rescaled feature covariance, `R`
its resolvent at ridge `1`, and let the four statistics be within `e` of their deterministic values.
Then the first two traces of `K' R` and the quadratic form `θᵀ R² θ` are close to their limits. -/
private lemma statistics_bounds {d r p : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {ν q e : ℝ}
    (hM : Mᵀ = M) (hd : 0 < d) (hν : 0 < ν) (hq0 : 0 ≤ q) (hq : q < 1)
    (htr : (M * M * (M * M + ν • 1)⁻¹).trace = p) {x : Fin r → ℝ} (hx : ∀ i, 0 < x i)
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) (w : Fin d → ℝ)
    {S' T' K R : Matrix (Fin d) (Fin d) ℝ} (hS' : S' = (ν * (1 - q))⁻¹ • (M * M))
    (hT' : T' = (S' + (1 - q)⁻¹ • 1)⁻¹) (hK : K = U * diagonal x * Uᵀ) (hR : R = (K + 1)⁻¹)
    (h1 : |R.trace / d - (1 - q)⁻¹ * T'.trace / d| ≤ e)
    (h2 : |(K * R ^ 2).trace / d - (S' * T' ^ 2).trace / d *
      (1 - (S' * S' * T' ^ 2).trace / r)⁻¹| ≤ e)
    (h3 : |(R * S' * R).trace / d - (1 - q)⁻¹ ^ 2 * ((T' * S' * T').trace / d) /
      (1 - (S' * T' * S' * T').trace / r)| ≤ e)
    (h4 : |(w ⬝ᵥ ((M * R * R * M) *ᵥ w) - (M * R * R * M).trace) / d| ≤ e) :
    |∑ i, x i / (x i + 1) - p| ≤ d * e ∧
      |∑ i, (x i / (x i + 1)) ^ 2 - (p - (1 - q) *
        (p - (M * M * (M * M + ν • 1)⁻¹ * (M * M * (M * M + ν • 1)⁻¹)).trace) /
        (1 - (M * M * (M * M + ν • 1)⁻¹ * (M * M * (M * M + ν • 1)⁻¹)).trace / r))| ≤
          2 * (d * e) ∧
      |(R *ᵥ ((√d)⁻¹ • (M *ᵥ w))) ⬝ᵥ (R *ᵥ ((√d)⁻¹ • (M *ᵥ w))) -
        ν * (p - (M * M * (M * M + ν • 1)⁻¹ * (M * M * (M * M + ν • 1)⁻¹)).trace) /
          (d * (1 - (M * M * (M * M + ν • 1)⁻¹ * (M * M * (M * M + ν • 1)⁻¹)).trace / r))| ≤
        (1 + ν * (1 - q)) * e := by
  have hS : (M * M).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose M
    rwa [conjTranspose_eq_transpose_of_trivial, hM] at h
  obtain ⟨v1, v2, v3, v4, v5⟩ := rescaled_values hS hν hq hS' hT' rfl
  set Q := M * M * (M * M + ν • 1)⁻¹ with hQ
  set τ := (Q * Q).trace with hτ
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hq' : (1 - q) ≠ 0 := (sub_pos.2 hq).ne'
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
  refine ⟨hA, ?_, ?_⟩
  · rw [v2, v3, htr, hKR2, div_mul_eq_mul_div, ← div_eq_mul_inv] at h2
    have h := hb h2
    have := abs_sub_le (∑ i, (x i / (x i + 1)) ^ 2)
      ((∑ i, x i / (x i + 1)) - (1 - q) * (p - τ) / (1 - τ / r))
      ((p : ℝ) - (1 - q) * (p - τ) / (1 - τ / r))
    rw [sub_sub_sub_cancel_right] at this
    refine this.trans (le_of_le_of_eq (add_le_add (?_ : _ ≤ (d : ℝ) * e) hA) (by ring))
    rwa [abs_sub_comm, sub_right_comm]
  · have hB : (M * R * R * M).trace = ν * (1 - q) * (R * S' * R).trace := by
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
        ← mulVec_transpose, hM, dotProduct_mulVec, ← mulVec_transpose, hRt']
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

/-- Changing the penalty of the bias `|κ (K + κ)⁻¹ θ|²` from `1` to `κ`. -/
private lemma abs_bias_sub_le {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.PosSemidef)
    {κ h : ℝ} (hκ : 0 < κ) (θ : Fin d → ℝ) (hθ : θ ⬝ᵥ θ ≤ h) :
    |(κ • ((K + κ • 1)⁻¹ *ᵥ θ)) ⬝ᵥ (κ • ((K + κ • 1)⁻¹ *ᵥ θ)) -
      ((K + 1)⁻¹ *ᵥ θ) ⬝ᵥ ((K + 1)⁻¹ *ᵥ θ)| ≤ 4 * |κ - 1| * h := by
  have hsq {t : ℝ} (ht : 0 < t) : (t • ((K + t • 1)⁻¹ *ᵥ θ)) ⬝ᵥ (t • ((K + t • 1)⁻¹ *ᵥ θ)) =
      θ ⬝ᵥ (((t • (K + t • 1)⁻¹) ^ 2) *ᵥ θ) := by
    obtain ⟨-, hT, -⟩ := hK.smul_inv_add_smul_one_facts ht
    rw [← smul_mulVec, sq, ← mulVec_mulVec, dotProduct_mulVec θ, ← mulVec_transpose, hT]
  have h1 := hsq one_pos
  simp only [one_smul] at h1
  rw [hsq hκ, h1, ← dotProduct_sub, ← sub_mulVec]
  refine (abs_dotProduct_mulVec_le _ _ _).trans ?_
  have hθ0 : 0 ≤ θ ⬝ᵥ θ := Finset.sum_nonneg fun i _ => mul_self_nonneg (θ i)
  rw [Real.mul_self_sqrt hθ0]
  have h2 := hK.norm_smul_inv_add_smul_one_sq_sub_le hκ one_pos
  simp only [one_smul, div_one] at h2
  exact mul_le_mul h2 hθ hθ0 (by positivity)

/-- **The limit of the risk equivalent along good points.** The statistics of the rescaled feature
covariance `K' = U diag(x) Uᵀ` are within `e → 0` of their limits. Then the penalty `κ` with
`tr (K' (K' + κ)⁻¹) = p` exists for large `k`, and the risk equivalent at `κ` tends to
`p ν / (d (1 - p / r)) + σ² ((1 - μ₀) / μ₀ + (p / r) / (1 - p / r))`. -/
private lemma tendsto_equivalent_of_statistics {d r p : ℕ → ℕ} (σ_sq : ℝ)
    {a0 a1 ρ ν1 c D h : ℝ} (ha0 : 0 < a0) (hρ : ρ < 1) (hc : 0 < c) {ν e τ : ℕ → ℝ}
    (x : ∀ k, Fin (r k) → ℝ) (hx : ∀ k i, x k i ∈ Icc a0 a1)
    (K : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ) (hK : ∀ k, (K k).PosSemidef)
    (θ : ∀ k, Fin (d k) → ℝ) (hθ : ∀ k, θ k ⬝ᵥ θ k ≤ h)
    (hp : ∀ k, 0 < p k) (hpr : ∀ k, (p k : ℝ) ≤ ρ * r k) (hrd : ∀ k, r k ≤ d k)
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
  have hr0 (k : ℕ) : (0 : ℝ) < r k := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h0 => ?_
    have := hpr k
    rw [← h0, mul_zero] at this
    exact absurd this (not_le.2 (Nat.cast_pos.2 (hp k)))
  have hp0 (k : ℕ) : (0 : ℝ) < p k := Nat.cast_pos.2 (hp k)
  have hpr' (k : ℕ) : (p k : ℝ) ≤ r k := by
    have h1 := hpr k
    nlinarith [hr0 k]
  have hd0 (k : ℕ) : (0 : ℝ) < d k := (hr0 k).trans_le (Nat.cast_le.2 (hrd k))
  have hD (k : ℕ) : (d k : ℝ) / r k ≤ D := by
    rw [div_le_iff₀ (hr0 k)]
    have h1 := hdp k
    have hD0 : 0 ≤ D := nonneg_of_mul_nonneg_left ((hd0 k).le.trans h1) (hp0 k)
    exact h1.trans (mul_le_mul_of_nonneg_left (hpr' k) hD0)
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
    · have : Nonempty (Fin (r k)) := Fin.pos_iff_nonempty.1 (Nat.cast_pos.1 (hr0 k))
      have hA' : |∑ i, x k i / (x k i + 1) - p k| ≤ Fintype.card (Fin (r k)) * δ k := by
        refine (hA k).trans_eq ?_
        have := (hr0 k).ne'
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
  have hκpos : ∀ᶠ k in atTop, 0 < κ k := hev.mono fun k hk => by
    linarith [(abs_le.1 hk.2.1).1]
  have hκ1 : Tendsto (fun k => |κ k - 1|) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun k => abs_nonneg _) (hev.mono fun k hk => hk.1) hη
  refine ⟨κ, hκpos.and (hev.mono fun k hk => hk.2.2), ?_⟩
  set a := fun k => (∑ i, (x k i / (x k i + κ k)) ^ 2) / p k with ha
  set a' := fun k => 1 - (1 - (p k : ℝ) / r k) * (1 - τ k / p k) / (1 - τ k / r k) with ha'
  set b := fun k => (κ k • ((K k + κ k • 1)⁻¹ *ᵥ θ k)) ⬝ᵥ
    (κ k • ((K k + κ k • 1)⁻¹ *ᵥ θ k)) with hb
  set b' := fun k => ν k * (p k - τ k) / (d k * (1 - τ k / r k)) with hb'
  have hfacts (k : ℕ) : (p k : ℝ) / r k ≤ ρ ∧ 0 ≤ (p k : ℝ) / r k ∧ τ k / p k ≤ 1 - c ∧
      0 ≤ τ k / p k ∧ 1 - ρ ≤ 1 - τ k / r k ∧ 1 - τ k / r k ≤ 1 := by
    have h1 : (p k : ℝ) / r k ≤ ρ := (div_le_iff₀ (hr0 k)).2 (hpr k)
    have h2 : τ k ≤ p k := (hτ k).trans (by nlinarith [hp0 k])
    have h3 : τ k / r k ≤ ρ := le_trans (by gcongr) h1
    have h4 := div_nonneg (hτ0 k) (hr0 k).le
    exact ⟨h1, by positivity, (div_le_iff₀ (hp0 k)).2 (hτ k), div_nonneg (hτ0 k) (hp0 k).le,
      by linarith, by linarith⟩
  have hbdp : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun k => (d k : ℝ) / p k) :=
    isBoundedUnder_of_eventually_le (a := D) (.of_forall fun k => by
      rw [Function.comp_apply, Real.norm_of_nonneg (by positivity), div_le_iff₀ (hp0 k)]
      exact hdp k)
  have haa : Tendsto (fun k => a k - a' k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => (|κ k - 1| + e k) * (2 * ((d k : ℝ) / p k))) atTop (𝓝 0) := by
      have h1 := hκ1.add he
      rw [add_zero] at h1
      refine h1.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a := 2 * D)
        (.of_forall fun k => ?_))
      rw [Function.comp_apply, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hp0 k)).2 (hdp k)) zero_le_two
    refine squeeze_zero_norm' (hκpos.mono fun k hk => ?_) h0
    have h1 := abs_sum_sq_div_add_sub_le (fun i => (ha0.le.trans (hx k i).1)) hk
    rw [Fintype.card_fin] at h1
    have h2 : (r k : ℝ) * (2 * |κ k - 1|) ≤ d k * (2 * |κ k - 1|) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hrd k)) (by positivity)
    have h3 := (abs_sub_le _ (∑ i, (x k i / (x k i + 1)) ^ 2) _).trans
      (add_le_add (h1.trans h2) (hB k))
    have e1 : a k - a' k = (∑ i, (x k i / (x k i + κ k)) ^ 2 -
        (p k - (1 - (p k : ℝ) / r k) * (p k - τ k) / (1 - τ k / r k))) / p k := by
      simp only [ha, ha']
      have := (hp0 k).ne'
      field_simp
    rw [e1, Real.norm_eq_abs, abs_div, Nat.abs_cast, div_le_iff₀ (hp0 k)]
    refine h3.trans_eq ?_
    have := (hp0 k).ne'
    field_simp
  have hbb : Tendsto (fun k => b k - b' k) atTop (𝓝 0) := by
    have h0 := (hκ1.const_mul (4 * h)).add (he.norm.const_mul (1 + ν1))
    rw [mul_zero, norm_zero, mul_zero, add_zero] at h0
    refine squeeze_zero_norm' (hκpos.mono fun k hk => ?_) h0
    have h1 := abs_bias_sub_le (hK k) hk (θ k) (hθ k)
    have h2 : (1 + ν k * (1 - (p k : ℝ) / r k)) * e k ≤ (1 + ν1) * ‖e k‖ := by
      have hq := hfacts k
      have h0q : 0 ≤ 1 - (p k : ℝ) / r k := by linarith [hq.1]
      refine mul_le_mul (add_le_add_right ?_ 1) (Real.le_norm_self _) ?_ ?_
      · exact (mul_le_of_le_one_right (hν k).le (by linarith [hq.2.1])).trans (hν1 k)
      · have h3 := (abs_nonneg _).trans (hC k)
        exact nonneg_of_mul_nonneg_right h3 (by have := mul_nonneg (hν k).le h0q; linarith)
      · linarith [(hν k).le.trans (hν1 k)]
    rw [Real.norm_eq_abs]
    refine (abs_sub_le _ (((K k + 1)⁻¹ *ᵥ θ k) ⬝ᵥ ((K k + 1)⁻¹ *ᵥ θ k)) _).trans ?_
    exact add_le_add (h1.trans_eq (by ring)) ((hC k).trans h2)
  have ha'le : ∀ᶠ k in atTop, a' k ≤ 1 - (1 - ρ) * c := .of_forall fun k => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfacts k
    have h7 : (1 - ρ) * c ≤ (1 - (p k : ℝ) / r k) * (1 - τ k / p k) :=
      mul_le_mul (by linarith) (by linarith) hc.le (by linarith)
    have h8 := h7.trans (le_div_self ((mul_nonneg (sub_pos.2 hρ).le hc.le).trans h7)
      ((sub_pos.2 hρ).trans_le h5) h6)
    simp only [ha']
    linarith
  have ha'0 : ∀ᶠ k in atTop, 0 ≤ a' k := .of_forall fun k => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfacts k
    simp only [ha', sub_nonneg]
    rw [div_le_one ((sub_pos.2 hρ).trans_le h5)]
    have e1 : τ k / r k = (p k : ℝ) / r k * (τ k / p k) := by
      have := (hp0 k).ne'
      field_simp
    rw [e1]
    have hq1 : (p k : ℝ) / r k ≤ 1 := h1.trans hρ.le
    nlinarith [mul_nonneg h2 (sub_nonneg.2 (h3.trans (by linarith : 1 - c ≤ 1))),
      mul_nonneg h4 (sub_nonneg.2 hq1)]
  have hb'le : ∀ᶠ k in atTop, |b' k| ≤ ν1 / (1 - ρ) := .of_forall fun k => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfacts k
    have h7 : τ k ≤ p k := by
      have := (div_le_iff₀ (hp0 k)).1 (h3.trans (by linarith : 1 - c ≤ 1))
      linarith
    have hD0 : 0 < 1 - τ k / r k := (sub_pos.2 hρ).trans_le h5
    have h8 : (p k : ℝ) - τ k ≤ d k := by
      linarith [hτ0 k, hpr' k, (Nat.cast_le (α := ℝ)).2 (hrd k)]
    simp only [hb']
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (hν k).le (sub_nonneg.2 h7))
        (mul_nonneg (hd0 k).le hD0.le)), div_le_div_iff₀ (mul_pos (hd0 k) hD0) (sub_pos.2 hρ)]
    rw [mul_assoc]
    exact mul_le_mul (hν1 k) (mul_le_mul h8 h5 (sub_pos.2 hρ).le (hd0 k).le)
      (mul_nonneg (sub_nonneg.2 h7) (sub_pos.2 hρ).le) ((hν k).le.trans (hν1 k))
  refine (tendsto_equivalent_sub σ_sq (mul_pos (sub_pos.2 hρ) hc) haa hbb ha'le ha'0
    hb'le).congr fun k => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfacts k
  have hq : (1 : ℝ) - (p k : ℝ) / r k ≠ 0 := by
    have : 0 < 1 - (p k : ℝ) / r k := by linarith
    exact this.ne'
  have hμ : (1 : ℝ) - τ k / p k ≠ 0 := by
    have : 0 < 1 - τ k / p k := by linarith
    exact this.ne'
  have hD0 : (1 : ℝ) - τ k / r k ≠ 0 := ((sub_pos.2 hρ).trans_le h5).ne'
  have hpn : (p k : ℝ) ≠ 0 := (hp0 k).ne'
  have e1 : (p k : ℝ) / (p k - ∑ i, (x k i / (x k i + κ k)) ^ 2) = (1 - a k)⁻¹ := by
    simp only [ha]
    rw [one_sub_div hpn, inv_div]
  have e2 : (∑ i, (x k i / (x k i + κ k)) ^ 2) /
      (p k - ∑ i, (x k i / (x k i + κ k)) ^ 2) = a k / (1 - a k) := by
    simp only [ha]
    rw [one_sub_div hpn, div_div_div_cancel_right₀ hpn]
  have e5 : τ k / r k = (p k : ℝ) / r k * (τ k / p k) := by field_simp
  have e6 : (p k : ℝ) - τ k = p k * (1 - τ k / p k) := by field_simp
  have hqt : (1 : ℝ) - (p k : ℝ) / r k * (τ k / p k) ≠ 0 := e5 ▸ hD0
  have e3 : b' k / (1 - a' k) = p k * ν k / (d k * (1 - (p k : ℝ) / r k)) := by
    simp only [ha', hb', sub_sub_cancel]
    rw [e5, e6]
    exact equivalent_bias_eq (hd0 k).ne' hq hμ hqt
  have e4 : a' k / (1 - a' k) = (τ k / p k) / (1 - τ k / p k) +
      ((p k : ℝ) / r k) / (1 - (p k : ℝ) / r k) := by
    simp only [ha']
    rw [e5]
    exact equivalent_noise_eq hq hμ hqt
  rw [e1, e2, e3, e4, div_eq_inv_mul (b k)]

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
    (hrd : ∀ k, (r k : ℝ) ≤ ρ * d k)
    (hratio : Tendsto (fun k => (r k : ℝ) / d k) atTop (𝓝 c0)) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ Tendsto (fun k => γ[d k, r k] {G |
      ¬ ((∀ x : Fin (r k) → ℝ, c * (x ⬝ᵥ x) ≤
          (((√(d k))⁻¹ • Matrix.of G) *ᵥ x) ⬝ᵥ (((√(d k))⁻¹ • Matrix.of G) *ᵥ x)) ∧
        ‖(√(d k))⁻¹ • Matrix.of G‖ ≤ C)}) atTop (𝓝 0) := by
  set n : ℕ → ℕ → ℕ := fun k j => Nat.casesOn j (r k) fun _ => d k with hn
  obtain ⟨c, hc, hlo⟩ := exists_tendsto_measure_not_forall_le_matrixProduct_mulVec n 1 hρ0 hρ1 hr
    (fun k => (1 : Matrix (Fin (r k)) (Fin (r k)) ℝ)) (fun k => by simp)
    (.of_forall fun k j hj => by
      obtain rfl : j = 0 := by omega
      exact hrd k)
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

/-- **The minimum norm risk of one Gaussian layer on structured data** (Corollary 12.3.4 and formula
(12.27), first case, at depth one, of Zavatone-Veth's thesis, which derives it with the replica
method). The data covariance is `M²` with `s₀ ≤ M² ≤ s₁`, the features are `M G / √r` and the
target is `M w / √d`. Outside a set of `(G, w)` of vanishing probability, the risk is close to
`p ν / (d (1 - p / r)) + σ² ((1 - μ₀) / μ₀ + (p / r) / (1 - p / r))` with data probability close to
one, uniformly. -/
theorem exists_tendsto_measure_structuredLowRankRisk {d r p : ℕ → ℕ}
    {M : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ} {ν : ℕ → ℝ} {s0 s1 q β ρ ρ' : ℝ} (σ_sq : ℝ)
    (hM : ∀ k, (M k)ᵀ = M k) (hs0 : 0 < s0)
    (hlo : ∀ k y, s0 * (y ⬝ᵥ y) ≤ (M k *ᵥ y) ⬝ᵥ (M k *ᵥ y)) (hhi : ∀ k, ‖M k‖ ^ 2 ≤ s1)
    (hp0 : ∀ k, 0 < p k) (hρ : ρ < 1) (hpr : ∀ k, (p k : ℝ) ≤ ρ * r k) (hρ' : ρ' < 1)
    (hrd : ∀ k, (r k : ℝ) ≤ ρ' * d k) (hr : Tendsto r atTop atTop) (hq0 : 0 < q)
    (hq : Tendsto (fun k => (p k : ℝ) / r k) atTop (𝓝 q))
    (hβ : Tendsto (fun k => (d k : ℝ) / r k) atTop (𝓝 β)) (hν : ∀ k, 0 < ν k)
    (htr : ∀ k, (M k * M k * (M k * M k + ν k • 1)⁻¹).trace = p k) :
    ∃ F : ∀ k, Set ((Fin (d k) → Fin (r k) → ℝ) × (Fin (d k) → ℝ)),
      Tendsto (fun k => ((γ[d k, r k]).prod (γ[d k])) (F k)ᶜ) atTop (𝓝 0) ∧
      ∀ ε > 0, Tendsto (fun k => ⨆ y ∈ F k, γ[p k, d k] {Z | ε ≤
        |conditionalRisk σ_sq ((√(d k))⁻¹ • (M k *ᵥ y.2)) (Matrix.of Z)
            ((√(r k))⁻¹ • (M k * Matrix.of y.1)) -
          (p k * ν k / (d k * (1 - (p k : ℝ) / r k)) +
            σ_sq * ((M k * M k * (M k * M k + ν k • 1)⁻¹ *
                  (M k * M k * (M k * M k + ν k • 1)⁻¹)).trace / p k /
                (1 - (M k * M k * (M k * M k + ν k • 1)⁻¹ *
                  (M k * M k * (M k * M k + ν k • 1)⁻¹)).trace / p k) +
              ((p k : ℝ) / r k) / (1 - (p k : ℝ) / r k)))|}) atTop (𝓝 0) := by
  -- sizes
  have hp0' (k : ℕ) : (0 : ℝ) < p k := Nat.cast_pos.2 (hp0 k)
  have hr0 (k : ℕ) : (0 : ℝ) < r k := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h0 => ?_
    have := hpr k
    rw [← h0, mul_zero] at this
    exact absurd this (not_le.2 (hp0' k))
  have hρ0 : 0 < ρ := pos_of_mul_pos_left ((hp0' 0).trans_le (hpr 0)) (hr0 0).le
  have hd0 (k : ℕ) : (0 : ℝ) < d k := by
    refine lt_of_le_of_ne (Nat.cast_nonneg _) fun h0 => ?_
    have := hrd k
    rw [← h0, mul_zero] at this
    exact absurd this (not_le.2 (hr0 k))
  have hρ'0 : 0 < ρ' := pos_of_mul_pos_left ((hr0 0).trans_le (hrd 0)) (hd0 0).le
  have hrd' (k : ℕ) : r k ≤ d k := by
    have h := (hrd k).trans (mul_le_of_le_one_left (hd0 k).le hρ'.le)
    exact_mod_cast h
  have hpr' (k : ℕ) : (p k : ℝ) ≤ r k := (hpr k).trans (mul_le_of_le_one_left (hr0 k).le hρ.le)
  have hdtop : Tendsto d atTop atTop := tendsto_atTop_mono hrd' hr
  have hβ0 : 0 < β := by
    refine one_pos.trans_le (ge_of_tendsto' hβ fun k => ?_)
    rw [one_le_div (hr0 k)]
    exact_mod_cast hrd' k
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ k, (d k : ℝ) / p k ≤ D := by
    have h : Tendsto (fun k => (d k : ℝ) / p k) atTop (𝓝 (β / q)) :=
      (hβ.div hq hq0.ne').congr fun k => div_div_div_cancel_right₀ (hr0 k).ne' _ _
    obtain ⟨D, hD⟩ := h.bddAbove_range
    exact ⟨D, fun k => hD ⟨k, rfl⟩⟩
  replace hD (k : ℕ) : (d k : ℝ) ≤ D * p k := (div_le_iff₀ (hp0' k)).1 (hD k)
  have hD0 : 0 < D := pos_of_mul_pos_left ((hd0 0).trans_le (hD 0)) (hp0' 0).le
  -- the covariance and the effective penalty
  have hs1 : 0 < s1 := by
    have : Nonempty (Fin (d 0)) := Fin.pos_iff_nonempty.1 (Nat.cast_pos.1 (hd0 0))
    obtain ⟨i⟩ := this
    have h1 := hlo 0 (Pi.single i 1)
    have h2 := (M 0).mulVec_dotProduct_mulVec_self_le (Pi.single i 1)
    rw [single_one_dotProduct, Pi.single_eq_same] at h1 h2
    exact hs0.trans_le ((mul_one s0).symm.le.trans (h1.trans (h2.trans
      ((mul_one _).le.trans (hhi 0)))))
  set ρ2 := ρ * ρ' with hρ2
  have hρ20 : 0 < ρ2 := mul_pos hρ0 hρ'0
  have hρ21 : ρ2 < 1 := (mul_le_of_le_one_right hρ0.le hρ'.le).trans_lt hρ
  have hpd (k : ℕ) : (p k : ℝ) ≤ ρ2 * d k := by
    rw [hρ2, mul_assoc]
    exact (hpr k).trans (mul_le_mul_of_nonneg_left (hrd k) hρ0.le)
  have hbnd (k : ℕ) := bounds_of_trace_eq (hM k) hs0 (hlo k) (hhi k) (hp0 k) hρ20 (hpd k) (hν k)
    (htr k)
  set ν0 := s0 * (1 - ρ2) / ρ2 with hν0
  have hν00 : 0 < ν0 := div_pos (mul_pos hs0 (sub_pos.2 hρ21)) hρ20
  set ν1 := s1 * D with hν1
  have hνle (k : ℕ) : ν k ≤ ν1 := by
    refine (hbnd k).2.1.trans ?_
    rw [div_le_iff₀ (hp0' k), hν1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hD k) hs1.le
  have hq1 (k : ℕ) : (p k : ℝ) / r k ≤ ρ := (div_le_iff₀ (hr0 k)).2 (hpr k)
  have hq1' (k : ℕ) : (p k : ℝ) / r k < 1 := (hq1 k).trans_lt hρ
  set lam : ℕ → ℝ := fun k => ν k * (1 - (p k : ℝ) / r k) with hlam
  have hlam0 (k : ℕ) : 0 < lam k := mul_pos (hν k) (sub_pos.2 (hq1' k))
  set l0 := ν0 * (1 - ρ) with hl0
  have hl00 : 0 < l0 := mul_pos hν00 (sub_pos.2 hρ)
  have hlamlo (k : ℕ) : l0 ≤ lam k :=
    mul_le_mul (hbnd k).1 (by linarith [hq1 k]) (sub_pos.2 hρ).le (hν k).le
  have hlamhi (k : ℕ) : lam k ≤ ν1 :=
    (mul_le_of_le_one_right (hν k).le (sub_le_self _ (by positivity))).trans (hνle k)
  -- the rescaled covariance
  set M' : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ := fun k => (√(lam k))⁻¹ • M k with hM'
  set S' : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ := fun k => (lam k)⁻¹ • (M k * M k) with hS'
  have hMM (k : ℕ) : M' k * (M' k)ᵀ = S' k := by
    simp only [hM', hS', transpose_smul, hM, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← mul_inv, Real.mul_self_sqrt (hlam0 k).le]
  have hS (k : ℕ) : (M k * M k).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose (M k)
    rwa [conjTranspose_eq_transpose_of_trivial, hM] at h
  have hS'ps (k : ℕ) : (S' k).PosSemidef := (hS k).smul (inv_nonneg.2 (hlam0 k).le)
  have hS'n (k : ℕ) : ‖M' k * (M' k)ᵀ‖ ≤ s1 / l0 := by
    rw [hMM]
    simp only [hS']
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hlam0 k).le, inv_mul_eq_div]
    refine div_le_div₀ hs1.le ((l2_opNorm_mul _ _).trans ?_) hl00 (hlamlo k)
    rw [← sq]
    exact hhi k
  set ν' : ℕ → ℝ := fun k => (1 - (p k : ℝ) / r k)⁻¹ with hν'
  have hν'0 (k : ℕ) : 0 < ν' k := inv_pos.2 (sub_pos.2 (hq1' k))
  set T' : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℝ := fun k => (S' k + ν' k • 1)⁻¹ with hT'
  have hν'eq (k : ℕ) : ν' k - 1 = ν' k * (M' k * (M' k)ᵀ *
      (M' k * (M' k)ᵀ + ν' k • 1)⁻¹).trace / Fintype.card (Fin (r k)) := by
    have hv := (rescaled_values (hS k) (hν k) (hq1' k) (S' := S' k) (T' := T' k)
      (Q := M k * M k * (M k * M k + ν k • 1)⁻¹) rfl rfl rfl).1
    rw [div_mul_cancel₀ _ (hν k).ne', htr] at hv
    rw [hMM, trace_mul_inv_add_smul_one_eq_card_sub, Fintype.card_fin, Fintype.card_fin, mul_sub]
    · change ν' k - 1 = (ν' k * d k - ν' k * (ν' k * (T' k).trace)) / r k
      rw [show ν' k * (T' k).trace = d k - p k from hv]
      have hq' : (1 - (p k : ℝ) / r k) ≠ 0 := (sub_pos.2 (hq1' k)).ne'
      have hrp : (r k : ℝ) - p k ≠ 0 := by
        rw [one_sub_div (hr0 k).ne'] at hq'
        exact (div_ne_zero_iff.1 hq').1
      have := (hr0 k).ne'
      simp only [hν']
      field_simp
      ring
    · exact (Matrix.isUnit_iff_isUnit_det _).1 ((hS'ps k).isUnit_add_smul_one (hν'0 k))
  -- good events for the features
  have hc0 : Tendsto (fun k => (r k : ℝ) / d k) atTop (𝓝 β⁻¹) := by
    simpa only [inv_div] using hβ.inv₀ hβ0.ne'
  obtain ⟨cG, CG, hcG, hCG, hG⟩ := exists_tendsto_measure_not_singularBounds hρ'0 hρ'
    (inv_pos.2 hβ0) hr hrd hc0
  -- the statistics of the resolvent at ridge `1`
  set Φ : ∀ k, (Fin (d k) → Fin (r k) → ℝ) → Fin (r k) → Fin (d k) → ℝ :=
    fun k G j => M' k *ᵥ fun i => G i j with hΦ
  set K : ∀ k, (Fin (d k) → Fin (r k) → ℝ) → Matrix (Fin (d k)) (Fin (d k)) ℝ :=
    fun k G => (r k : ℝ)⁻¹ • ∑ j, vecMulVec (Φ k G j) (Φ k G j) with hK
  set R : ∀ k, (Fin (d k) → Fin (r k) → ℝ) → Matrix (Fin (d k)) (Fin (d k)) ℝ :=
    fun k G => (K k G + 1)⁻¹ with hR
  set t1 : ∀ k, (Fin (d k) → Fin (r k) → ℝ) → ℝ := fun k G =>
    (R k G).trace / d k - ν' k * (T' k).trace / d k with ht1
  set t2 : ∀ k, (Fin (d k) → Fin (r k) → ℝ) → ℝ := fun k G =>
    (K k G * R k G ^ 2).trace / d k - (S' k * T' k ^ 2).trace / d k *
      (1 - (S' k * S' k * T' k ^ 2).trace / r k)⁻¹ with ht2
  set t3 : ∀ k, (Fin (d k) → Fin (r k) → ℝ) → ℝ := fun k G =>
    (R k G * S' k * R k G).trace / d k - ν' k ^ 2 * ((T' k * S' k * T' k).trace / d k) /
      (1 - (S' k * T' k * S' k * T' k).trace / r k) with ht3
  have hKps (k : ℕ) (G : Fin (d k) → Fin (r k) → ℝ) : (K k G).PosSemidef :=
    posSemidef_smul_sum_vecMulVec (by positivity) _
  have hne (k : ℕ) : Nonempty (Fin (d k)) := Fin.pos_iff_nonempty.1 (Nat.cast_pos.1 (hd0 k))
  have hne' (k : ℕ) : Nonempty (Fin (r k)) := Fin.pos_iff_nonempty.1 (Nat.cast_pos.1 (hr0 k))
  have he2 : Tendsto (fun k => (Fintype.card (Fin (d k)) : ℝ) /
      (Fintype.card (Fin (d k)) : ℝ) ^ 2) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp hdtop)).congr fun k => ?_
    have := (hd0 k).ne'
    simp only [Function.comp_apply, Fintype.card_fin]
    field_simp
  have hn' : Tendsto (fun k => Fintype.card (Fin (r k))) atTop atTop := by simpa using hr
  have hrat' : Tendsto (fun k => (Fintype.card (Fin (d k)) : ℝ) / Fintype.card (Fin (r k)))
      atTop (𝓝 β) := by simpa using hβ
  have hpull (k : ℕ) (P : (Fin (r k) → Fin (d k) → ℝ) → Prop) :
      γ[d k, r k] {G | P (Φ k G)} ≤
        (Measure.pi fun _ : Fin (r k) => (γ[d k]).map fun g => M' k *ᵥ g) {z | P z} := by
    have h := measurePreserving_mulVec_col (r := r k) (M' k)
    exact (Measure.le_map_apply h.aemeasurable _).trans_eq (by rw [h.map_eq])
  have hT1 (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun k => γ[d k, r k] {G | δ ≤ |t1 k G|}) atTop
      (𝓝 0) := by
    have h := tendsto_measure_gaussianSamples_trace_resolvent (ι := fun k => Fin (r k)) (M := M')
      (ν := ν') hS'n one_pos hν'0 hν'eq hβ0 hn' hrat' he2 hδ
    simp only [hMM, div_one] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun k => ?_
    refine le_of_eq_of_le ?_ (hpull k _)
    simp only [ht1, hR, hK, Fintype.card_fin, hT', one_smul]
  have hT2 (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun k => γ[d k, r k] {G | δ ≤ |t2 k G|}) atTop
      (𝓝 0) := by
    have h := tendsto_measure_gaussianSamples_trace_cov_resolvent_sq (ι := fun k => Fin (r k))
      (M := M') (ν := ν') hS'n one_pos hν'0 hν'eq hβ0 hn' hrat' he2 hδ
    simp only [hMM] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun k => ?_
    refine le_of_eq_of_le ?_ (hpull k _)
    simp only [ht2, hR, hK, Fintype.card_fin, hT', one_smul]
  have hT3 (δ : ℝ) (hδ : 0 < δ) : Tendsto (fun k => γ[d k, r k] {G | δ ≤ |t3 k G|}) atTop
      (𝓝 0) := by
    have h := tendsto_measure_gaussianSamples_ridge_bias (ι := fun k => Fin (r k)) (M := M')
      (ν := ν') hS'n one_pos hν'0 hν'eq hβ0 hn' hrat' he2 hδ
    simp only [hMM, one_pow, one_mul] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun k => ?_
    refine le_of_eq_of_le ?_ (hpull k _)
    simp only [ht3, hR, hK, Fintype.card_fin, hT', one_smul]
  -- a vanishing tolerance
  set Bm : ∀ k, (Fin (d k) → Fin (r k) → ℝ) → Matrix (Fin (d k)) (Fin (d k)) ℝ :=
    fun k G => M k * R k G * R k G * M k with hBm
  set t4 : ∀ k, (Fin (d k) → Fin (r k) → ℝ) × (Fin (d k) → ℝ) → ℝ := fun k y =>
    (y.2 ⬝ᵥ (Bm k y.1 *ᵥ y.2) - (Bm k y.1).trace) / d k with ht4
  set Fδ : ℝ → ℕ → ℝ≥0∞ := fun δ k => γ[d k, r k] {G | δ ≤ |t1 k G|} +
    γ[d k, r k] {G | δ ≤ |t2 k G|} + γ[d k, r k] {G | δ ≤ |t3 k G|} +
      ENNReal.ofReal (2 * s1 ^ 2 / (d k * δ ^ 2)) with hFδ
  have hFδ0 (δ : ℝ) (hδ : 0 < δ) : Tendsto (Fδ δ) atTop (𝓝 0) := by
    have h4 : Tendsto (fun k => ENNReal.ofReal (2 * s1 ^ 2 / (d k * δ ^ 2))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hdtop).atTop_mul_const (pow_pos hδ 2)))
    simpa only [add_zero] using (((hT1 δ hδ).add (hT2 δ hδ)).add (hT3 δ hδ)).add h4
  have hcur : Tendsto (fun x : ℝ × ℕ => Fδ x.1 x.2) ((𝓝[>] (0 : ℝ)).curry atTop) (𝓝 0) := by
    intro s hs
    rw [mem_map, mem_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact hFδ0 δ hδ hs
  obtain ⟨e, he, heF⟩ := hcur.exists_seq_tendsto_of_curry
  have he0 : Tendsto e atTop (𝓝 0) := he.mono_right nhdsWithin_le_nhds
  have hepos : ∀ᶠ k in atTop, 0 < e k := he.eventually self_mem_nhdsWithin
  -- the good set
  set bad : ∀ k, Set (Fin (d k) → Fin (r k) → ℝ) := fun k => {G |
    ¬ ((∀ x : Fin (r k) → ℝ, cG * (x ⬝ᵥ x) ≤
        (((√(d k))⁻¹ • Matrix.of G) *ᵥ x) ⬝ᵥ (((√(d k))⁻¹ • Matrix.of G) *ᵥ x)) ∧
      ‖(√(d k))⁻¹ • Matrix.of G‖ ≤ CG)} with hbad
  set F : ∀ k, Set ((Fin (d k) → Fin (r k) → ℝ) × (Fin (d k) → ℝ)) := fun k => {y |
    y.1 ∉ bad k ∧ |t1 k y.1| < e k ∧ |t2 k y.1| < e k ∧ |t3 k y.1| < e k ∧ |t4 k y| < e k ∧
      |(y.2 ⬝ᵥ y.2 - d k) / d k| < 1} with hF
  have hFc : Tendsto (fun k => ((γ[d k, r k]).prod (γ[d k])) (F k)ᶜ) atTop (𝓝 0) := by
    have hw : Tendsto (fun k => ENNReal.ofReal (2 * 1 ^ 2 / (d k * 1 ^ 2))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.comp hdtop).atTop_mul_const (by norm_num)))
    have hsum := (hG.add heF).add hw
    simp only [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (.of_forall fun _ => zero_le) (hepos.mono fun k hk => ?_)
    have h4 : ((γ[d k, r k]).prod (γ[d k])) {y | e k ≤ |t4 k y|} ≤
        ENNReal.ofReal (2 * s1 ^ 2 / (d k * e k ^ 2)) := by
      have hRc : Continuous fun G => R k G := by
        have h := continuous_inv_add_smul_one (M := K k) (by simp only [hK, hΦ]; fun_prop)
          (hKps k) one_pos
        simpa only [hR, one_smul] using h
      have hmeas : MeasurableSet {y : (Fin (d k) → Fin (r k) → ℝ) × (Fin (d k) → ℝ) |
          e k ≤ |t4 k y|} := by
        have hc : Continuous (t4 k) := by
          simp only [ht4, hBm]
          fun_prop
        exact (isClosed_le continuous_const hc.abs).measurableSet
      refine (Measure.prod_apply hmeas).le.trans ?_
      refine (lintegral_mono fun G => ?_).trans_eq
        (by rw [lintegral_const, measure_univ, mul_one])
      have hRn : ‖R k G‖ ≤ 1 := by
        have h := (hKps k G).l2_opNorm_inv_add_smul_one_le one_pos
        rwa [one_smul, inv_one] at h
      have hBn : ‖Bm k G‖ ≤ s1 := by
        have h1 : ‖M k * R k G‖ ≤ ‖M k‖ := (l2_opNorm_mul _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) hRn)
        have h2 : ‖M k * R k G * R k G‖ ≤ ‖M k‖ := (l2_opNorm_mul _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) hRn).trans h1)
        refine (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans ?_)
        rw [← sq]
        exact hhi k
      exact measure_le_abs_quadForm_sub_trace_le (Nat.cast_pos.1 (hd0 k)) (Bm k G) hBn hk
    have hw' := measure_le_abs_quadForm_sub_trace_le (Nat.cast_pos.1 (hd0 k))
      (1 : Matrix (Fin (d k)) (Fin (d k)) ℝ) (b := 1) (δ := 1) norm_one.le one_pos
    simp only [one_mulVec, trace_one, Fintype.card_fin] at hw'
    have hfst (A : Set (Fin (d k) → Fin (r k) → ℝ)) :
        ((γ[d k, r k]).prod (γ[d k])) (Prod.fst ⁻¹' A) = γ[d k, r k] A := by
      rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
    have hsnd (A : Set (Fin (d k) → ℝ)) :
        ((γ[d k, r k]).prod (γ[d k])) (Prod.snd ⁻¹' A) = γ[d k] A := by
      rw [← Set.univ_prod, Measure.prod_prod, measure_univ, one_mul]
    have hsub : (F k)ᶜ ⊆ Prod.fst ⁻¹' bad k ∪ (Prod.fst ⁻¹' {G | e k ≤ |t1 k G|} ∪
        Prod.fst ⁻¹' {G | e k ≤ |t2 k G|} ∪ Prod.fst ⁻¹' {G | e k ≤ |t3 k G|} ∪
          {y | e k ≤ |t4 k y|}) ∪
        Prod.snd ⁻¹' {w | 1 ≤ |(w ⬝ᵥ w - d k) / d k|} := by
      intro y hy
      by_contra h
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_le] at h
      exact hy ⟨h.1.1, h.1.2.1.1.1, h.1.2.1.1.2, h.1.2.1.2, h.1.2.2, h.2⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add (hfst _).le ?_)) ((hsnd _).le.trans hw')))
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
      (add_le_add ((measure_union_le _ _).trans (add_le_add (hfst _).le (hfst _).le))
        (hfst _).le)) h4)
  refine ⟨F, hFc, fun ε hε => ?_⟩
  refine ENNReal.tendsto_biSup_of_forall_tendsto F _ (fun _ _ => prob_le_one) fun y hy => ?_
  -- along a sequence of good points
  have hnonempty : ∀ᶠ k in atTop, (F k).Nonempty := by
    filter_upwards [hFc.eventually_lt_const one_pos] with k hk
    refine Set.nonempty_iff_ne_empty.2 fun h => ?_
    rw [h, Set.compl_empty, measure_univ] at hk
    exact lt_irrefl _ hk
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hy.and hnonempty)
  have hsh := tendsto_add_atTop_nat N
  refine (tendsto_add_atTop_iff_nat N).1 ?_
  have hmem (k : ℕ) : y (k + N) ∈ F (k + N) :=
    (hN _ (Nat.le_add_left N k)).1 (hN _ (Nat.le_add_left N k)).2
  set CP := √D * √s1 * CG with hCP
  have hframe (k : ℕ) : ∃ (U : Matrix (Fin (d k)) (Fin (r k)) ℝ) (s : Fin (r k) → ℝ), y k ∈ F k →
      Uᵀ * U = 1 ∧ (∀ i, s i ∈ Set.Icc (s0 * cG) (CP ^ 2)) ∧
        ((√(r k))⁻¹ • (M k * Matrix.of (y k).1)) * ((√(r k))⁻¹ • (M k * Matrix.of (y k).1))ᵀ =
          U * diagonal s * Uᵀ := by
    by_cases hk : y k ∈ F k
    swap; · exact ⟨0, 0, fun h => absurd h hk⟩
    have hb := not_not.1 hk.1
    set A := (√(r k))⁻¹ • (M k * Matrix.of (y k).1) with hA
    set H := (√(d k))⁻¹ • Matrix.of (y k).1 with hH
    have hAH : A = (√(d k) / √(r k)) • (M k * H) := by
      have h1 : √(d k : ℝ) ≠ 0 := (Real.sqrt_pos.2 (hd0 k)).ne'
      rw [hA, hH, Matrix.mul_smul, smul_smul]
      congr 1
      field_simp
    have hdr : (1 : ℝ) ≤ d k / r k := by
      rw [one_le_div (hr0 k)]
      exact_mod_cast hrd' k
    have hdr' : (d k : ℝ) / r k ≤ D := by
      rw [div_le_iff₀ (hr0 k)]
      exact (hD k).trans (mul_le_mul_of_nonneg_left (hpr' k) hD0.le)
    have hlow (x : Fin (r k) → ℝ) : s0 * cG * (x ⬝ᵥ x) ≤ (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      have e1 : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) =
          d k / r k * ((M k *ᵥ (H *ᵥ x)) ⬝ᵥ (M k *ᵥ (H *ᵥ x))) := by
        rw [hAH, smul_mulVec, ← mulVec_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, ← mul_assoc, div_mul_div_comm, Real.mul_self_sqrt (hd0 k).le,
          Real.mul_self_sqrt (hr0 k).le]
      rw [e1, mul_assoc]
      refine le_trans ?_ (le_mul_of_one_le_left (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        hdr)
      exact (mul_le_mul_of_nonneg_left (hb.1 x) hs0.le).trans (hlo k _)
    have hup : ‖A‖ ≤ CP := by
      have hMn : ‖M k‖ ≤ √s1 := Real.le_sqrt_of_sq_le (hhi k)
      rw [hAH, norm_smul, Real.norm_of_nonneg (by positivity), ← Real.sqrt_div (hd0 k).le, hCP,
        mul_assoc]
      exact mul_le_mul (Real.sqrt_le_sqrt hdr') ((l2_opNorm_mul _ _).trans
        (mul_le_mul hMn hb.2 (norm_nonneg _) (Real.sqrt_nonneg _))) (norm_nonneg _)
        (Real.sqrt_nonneg _)
    have hAt : ‖Aᵀ‖ ≤ CP := by
      rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
    obtain ⟨U, s, hU, hs, hUs⟩ := exists_frame_of_layer_bounds (Aᵀ)
      (1 : Matrix (Fin (r k)) (Fin (r k)) ℝ) (mul_pos hs0 hcG) one_pos
      (fun x => by rw [transpose_transpose]; exact hlow x) (fun x => by rw [one_mulVec, one_mul])
      hAt norm_one.le
    refine ⟨U, s, fun _ => ⟨hU, fun i => ?_, ?_⟩⟩
    · simpa only [mul_one, one_pow] using hs i
    · simpa only [transpose_transpose, transpose_one, Matrix.mul_one] using hUs
  choose U s hUs using hframe
  have hfr (k : ℕ) := hUs (k + N) (hmem k)
  -- the spectrum of the rescaled feature covariance
  set x : ∀ k, Fin (r (k + N)) → ℝ := fun k i => s (k + N) i / lam (k + N) with hx
  have hxmem (k : ℕ) (i : Fin (r (k + N))) : x k i ∈ Set.Icc (s0 * cG / ν1) (CP ^ 2 / l0) := by
    have h := (hfr k).2.1 i
    have hν10 : 0 < ν1 := mul_pos hs1 hD0
    exact ⟨div_le_div₀ ((mul_pos hs0 hcG).le.trans h.1) h.1 (hlam0 _) (hlamhi _),
      div_le_div₀ (sq_nonneg _) h.2 hl00 (hlamlo _)⟩
  have hKA (k : ℕ) (G : Fin (d k) → Fin (r k) → ℝ) : K k G = (lam k)⁻¹ •
      (((√(r k))⁻¹ • (M k * Matrix.of G)) * ((√(r k))⁻¹ • (M k * Matrix.of G))ᵀ) := by
    have h := sum_vecMulVec_mulVec_col (M' k) G
    simp only [hK, hΦ]
    rw [h]
    simp only [hM', Matrix.smul_mul, transpose_smul, Matrix.mul_smul, smul_smul]
    congr 1
    have h1 : √(lam k) * √(lam k) = lam k := Real.mul_self_sqrt (hlam0 k).le
    have h2 : √(r k : ℝ) * √(r k) = r k := Real.mul_self_sqrt (hr0 k).le
    rw [← mul_inv, ← mul_inv, ← mul_inv, h1, h2, mul_inv]
    exact mul_comm _ _
  have hKfr (k : ℕ) : K (k + N) (y (k + N)).1 = U (k + N) * diagonal (x k) * (U (k + N))ᵀ := by
    rw [hKA, (hfr k).2.2]
    have e1 : diagonal (x k) = (lam (k + N))⁻¹ • diagonal (s (k + N)) := by
      rw [← diagonal_smul]
      congr 1
      funext i
      rw [hx, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
    rw [e1, Matrix.mul_smul, Matrix.smul_mul]
  set θ : ∀ k, Fin (d k) → ℝ := fun k => (√(d k))⁻¹ • (M k *ᵥ (y k).2) with hθ
  have hθb (k : ℕ) : θ (k + N) ⬝ᵥ θ (k + N) ≤ 2 * s1 := by
    have hw := (hmem k).2.2.2.2.2
    rw [abs_lt, lt_div_iff₀ (hd0 _), div_lt_iff₀ (hd0 _)] at hw
    have h1 := ((M (k + N)).mulVec_dotProduct_mulVec_self_le (y (k + N)).2).trans
      (mul_le_mul (hhi _) (show (y (k + N)).2 ⬝ᵥ (y (k + N)).2 ≤ 2 * d (k + N) by
        linarith [hw.2]) (Finset.sum_nonneg fun i _ => mul_self_nonneg _) hs1.le)
    simp only [hθ]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (hd0 _).le, inv_mul_le_iff₀ (hd0 _)]
    exact h1.trans_eq (by ring)
  set τ : ℕ → ℝ := fun k => (M k * M k * (M k * M k + ν k • 1)⁻¹ *
    (M k * M k * (M k * M k + ν k • 1)⁻¹)).trace with hτ
  have hstat (k : ℕ) := statistics_bounds (hM (k + N)) (Nat.cast_pos.1 (hd0 (k + N))) (hν (k + N))
    (q := (p (k + N) : ℝ) / r (k + N)) (e := e (k + N)) (by positivity) (hq1' _) (htr _)
    (x := x k) (fun i => lt_of_lt_of_le (div_pos (mul_pos hs0 hcG) (mul_pos hs1 hD0))
      (hxmem k i).1) (hfr k).1 (y (k + N)).2 (S' := S' (k + N)) (T' := T' (k + N))
    (K := K (k + N) (y (k + N)).1) (R := R (k + N) (y (k + N)).1) rfl rfl (hKfr k) rfl
    (hmem k).2.1.le (hmem k).2.2.1.le (hmem k).2.2.2.1.le (hmem k).2.2.2.2.1.le
  set c := ν0 / (s1 + ν0) with hc
  have hc0 : 0 < c := div_pos hν00 (add_pos hs1 hν00)
  have hτc (k : ℕ) : τ k ≤ (1 - c) * p k := by
    refine (hbnd k).2.2.trans (mul_le_mul_of_nonneg_right ?_ (hp0' k).le)
    have e1 : 1 - c = s1 / (s1 + ν0) := by
      have := (add_pos hs1 hν00).ne'
      rw [hc]
      field_simp
      ring
    rw [e1]
    exact div_le_div_of_nonneg_left hs1.le (add_pos hs1 hν00) (by linarith [(hbnd k).1])
  have hτ0 (k : ℕ) : 0 ≤ τ k := by
    have h : τ k = ∑ i, ((hS k).isHermitian.eigenvalues i /
        ((hS k).isHermitian.eigenvalues i + ν k)) ^ 2 := by
      simp only [hτ]
      rw [← sq]
      exact (hS k).isHermitian.trace_mul_inv_add_smul_one_pow
        (fun i => (add_pos_of_nonneg_of_pos ((hS k).eigenvalues_nonneg i) (hν k)).ne') 2
    rw [h]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨κ, hκ, hlim⟩ := tendsto_equivalent_of_statistics (d := fun k => d (k + N))
    (r := fun k => r (k + N)) (p := fun k => p (k + N)) σ_sq
    (a0 := s0 * cG / ν1) (a1 := CP ^ 2 / l0) (h := 2 * s1) (D := D) (ν1 := ν1)
    (div_pos (mul_pos hs0 hcG) (mul_pos hs1 hD0)) hρ hc0 (ν := fun k => ν (k + N))
    (e := fun k => e (k + N)) (τ := fun k => τ (k + N)) x hxmem
    (fun k => K (k + N) (y (k + N)).1) (fun k => hKps _ _) (fun k => θ (k + N)) hθb
    (fun k => hp0 _) (fun k => hpr _) (fun k => hrd' _) (fun k => hD _) (he0.comp hsh)
    (fun k => hν _) (fun k => hνle _) (fun k => hτ0 _) (fun k => hτc _)
    (fun k => (hstat k).1) (fun k => (hstat k).2.1) (fun k => (hstat k).2.2)
  -- the low rank risk theorem
  obtain ⟨N', hN'⟩ := eventually_atTop.1 hκ
  have hsh' := tendsto_add_atTop_nat N'
  refine (tendsto_add_atTop_iff_nat N').1 ?_
  have hκ' (k : ℕ) := hN' (k + N') (Nat.le_add_left N' k)
  set A : ∀ k, Matrix (Fin (d k)) (Fin (r k)) ℝ := fun k =>
    (√(r k))⁻¹ • (M k * Matrix.of (y k).1) with hA
  set κo : ℕ → ℝ := fun k => lam (k + N' + N) * κ (k + N') with hκo
  have hκo0 (k : ℕ) : 0 < κo k := mul_pos (hlam0 _) (hκ' k).1
  have hres (k : ℕ) := lowRank_resolvent_statistics (hfr (k + N')).1
    (fun i => (mul_pos hs0 hcG).trans_le ((hfr (k + N')).2.1 i).1) (hκo0 k) (hfr (k + N')).2.2
    (θ (k + N' + N))
  have hsdiv (k : ℕ) (i : Fin (r (k + N' + N))) :
      s (k + N' + N) i / (s (k + N' + N) i + κo k) =
        x (k + N') i / (x (k + N') i + κ (k + N')) := by
    have hl := (hlam0 (k + N' + N)).ne'
    simp only [hx, hκo]
    rw [div_add' _ _ _ hl, div_div_div_cancel_right₀ hl, mul_comm]
  have hsum1 (k : ℕ) : (A (k + N' + N) * (A (k + N' + N))ᵀ *
      (A (k + N' + N) * (A (k + N' + N))ᵀ + κo k • 1)⁻¹).trace = (p (k + N' + N) : ℝ) := by
    rw [(hres k).1]
    simp only [hsdiv]
    exact (hκ' k).2
  have hsum2 (k : ℕ) : (A (k + N' + N) * (A (k + N' + N))ᵀ *
      (A (k + N' + N) * (A (k + N' + N))ᵀ + κo k • 1)⁻¹ *
        (A (k + N' + N) * (A (k + N' + N))ᵀ *
          (A (k + N' + N) * (A (k + N' + N))ᵀ + κo k • 1)⁻¹)).trace =
      ∑ i, (x (k + N') i / (x (k + N') i + κ (k + N'))) ^ 2 := by
    rw [(hres k).2.1]
    exact Finset.sum_congr rfl fun i _ => by rw [← hsdiv, div_pow]
  have hvec (k : ℕ) : κo k • ((A (k + N' + N) * (A (k + N' + N))ᵀ + κo k • 1)⁻¹ *ᵥ
        θ (k + N' + N)) = κ (k + N') •
      ((K (k + N' + N) (y (k + N' + N)).1 + κ (k + N') • 1)⁻¹ *ᵥ θ (k + N' + N)) := by
    set W := A (k + N' + N) * (A (k + N' + N))ᵀ with hW
    set K0 := K (k + N' + N) (y (k + N' + N)).1 with hK0
    have hl := (hlam0 (k + N' + N)).ne'
    have hWK : W = lam (k + N' + N) • K0 := by
      rw [hK0, hKA, smul_smul, mul_inv_cancel₀ hl, one_smul]
    have hu := (Matrix.isUnit_iff_isUnit_det _).1
      ((hKps (k + N' + N) (y (k + N' + N)).1).isUnit_add_smul_one (hκ' k).1)
    have hinv : (W + κo k • 1)⁻¹ = (lam (k + N' + N))⁻¹ • (K0 + κ (k + N') • 1)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      have e1 : W + κo k • 1 = lam (k + N' + N) • (K0 + κ (k + N') • 1) := by
        rw [hWK, smul_add, smul_smul (lam (k + N' + N)) (κ (k + N'))]
      rw [e1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hl, one_smul,
        Matrix.mul_nonsing_inv _ hu]
    rw [hinv, smul_mulVec, smul_smul]
    congr 1
    simp only [hκo]
    field_simp
  have hlow := tendsto_measure_lowRankRisk_sub_resolvent σ_sq (ρ := q)
    (p := fun k => p (k + N' + N)) (n := fun k => d (k + N' + N)) (m := fun k => r (k + N' + N))
    (r := fun k => r (k + N' + N)) (s0 := s0 * cG) (s1 := CP ^ 2) (h := 2 * s1)
    (le_of_tendsto' hq hq1 |>.trans_lt hρ) (fun k => hp0 _) ((hr.comp hsh).comp hsh')
    ((hq.comp hsh).comp hsh') (mul_pos hs0 hcG) (fun k => A (k + N' + N))
    (fun k => ⟨U (k + N' + N), s (k + N' + N), hfr (k + N')⟩) (fun k => θ (k + N' + N))
    (fun k => hθb (k + N')) κo hκo0 hsum1 (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlow
    (.of_forall fun _ => zero_le) ?_
  have hclose := (hlim.comp hsh').norm
  rw [norm_zero] at hclose
  filter_upwards [hclose.eventually_lt_const (half_pos hε)] with k hk
  refine measure_mono fun Z hZ => ?_
  simp only [Set.mem_ofPred_eq, Function.comp_apply, Real.norm_eq_abs] at hZ hk ⊢
  rw [hsum2, hvec]
  have h := hZ.trans (abs_sub_le _ ((p (k + N' + N) : ℝ) / (p (k + N' + N) -
      ∑ i, (x (k + N') i / (x (k + N') i + κ (k + N'))) ^ 2) *
        ((κ (k + N') • ((K (k + N' + N) (y (k + N' + N)).1 + κ (k + N') • 1)⁻¹ *ᵥ
            θ (k + N' + N))) ⬝ᵥ (κ (k + N') • ((K (k + N' + N) (y (k + N' + N)).1 +
              κ (k + N') • 1)⁻¹ *ᵥ θ (k + N' + N)))) +
      σ_sq * ((∑ i, (x (k + N') i / (x (k + N') i + κ (k + N'))) ^ 2) /
        (p (k + N' + N) - ∑ i, (x (k + N') i / (x (k + N') i + κ (k + N'))) ^ 2))) _)
  simp only [hθ, hτ, hA] at h hk ⊢
  linarith

end LinearRegression.DoubleDescent
