/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anh Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Moments.KernelLeftDerivative
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.MeanInequalities
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments

/-!
# Gaussian kernels are Lipschitz in the covariance, up to degenerate correlation

`E f (Z) g (Z')`, for standard Gaussians `Z, Z'` with correlation `ρ`, is Lipschitz in `ρ` on all
of `[-1, 1]` when `f'` and `g'` are square integrable: by Mehler's expansion its derivative is
`E f' (Z) g' (Z')`. Hence `E φ (h a) ψ (h b)`, for a centered Gaussian vector `h` with covariance
`S` and Lipschitz `φ, ψ`, is Lipschitz in `S` near every `T` whose two variances are positive,
even when `h a` and `h b` are perfectly correlated.

## Main results

* `ProbabilityTheory.abs_integral_mul_gaussianReal_correlated_sub_le_of_primitive`: for every
  activation in `H¹ (γ)`.
* `ProbabilityTheory.abs_integral_mul_gaussianReal_correlated_sub_le`: the locally Lipschitz case.
* `ProbabilityTheory.exists_abs_integral_comp_mul_comp_multivariateGaussian_sub_le`.

## References

* The first statement is Price's theorem (R. Price, *A useful theorem for nonlinear devices having
  Gaussian inputs*, IRE Transactions on Information Theory 4, 1958), proved here through Mehler's
  formula. No source found for the second.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial Matrix
open scoped RealInnerProductSpace Nat NNReal MatrixOrder

namespace ProbabilityTheory

/-- **Gaussian kernels are Lipschitz in the correlation**, with constant `‖u‖₂ ‖w‖₂`, for
primitives `f = c + ∫₀ u` and `g = d + ∫₀ w` of `u, w ∈ L²`. -/
theorem abs_integral_mul_gaussianReal_correlated_sub_le_of_primitive {u w f g : ℝ → ℝ} {c d : ℝ}
    (hu : MemLp u 2 (gaussianReal 0 1)) (hw : MemLp w 2 (gaussianReal 0 1))
    (hf : f = fun x => c + ∫ t in 0..x, u t) (hg : g = fun x => d + ∫ t in 0..x, w t)
    {ρ σ ρ' σ' : ℝ} (h : ρ ^ 2 + σ ^ 2 = 1) (h' : ρ' ^ 2 + σ' ^ 2 = 1) :
    |(∫ p, f p.1 * g (ρ * p.1 + σ * p.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1))
        - ∫ p, f p.1 * g (ρ' * p.1 + σ' * p.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1)|
      ≤ |ρ - ρ'| * (√(∫ z, u z ^ 2 ∂gaussianReal 0 1)
        * √(∫ z, w z ^ 2 ∂gaussianReal 0 1)) := by
  have hf2 : MemLp f 2 (gaussianReal 0 1) :=
    hf ▸ memLp_two_add_intervalIntegral_gaussianReal one_ne_zero hu c
  have hg2 : MemLp g 2 (gaussianReal 0 1) :=
    hg ▸ memLp_two_add_intervalIntegral_gaussianReal one_ne_zero hw d
  set α : ℕ → ℝ := fun n => ∫ z, aeval z (hermite n) * u z ∂gaussianReal 0 1 with hα
  set β : ℕ → ℝ := fun n => ∫ z, aeval z (hermite n) * w z ∂gaussianReal 0 1 with hβ
  have hfc (n : ℕ) : ∫ z, aeval z (hermite (n + 1)) * f z ∂gaussianReal 0 1 = α n :=
    hf ▸ integral_hermite_succ_mul_gaussianReal_of_primitive hu c n
  have hgc (n : ℕ) : ∫ z, aeval z (hermite (n + 1)) * g z ∂gaussianReal 0 1 = β n :=
    hg ▸ integral_hermite_succ_mul_gaussianReal_of_primitive hw d n
  have hD := (hasSum_integral_mul_gaussianReal_correlated hf2 hg2 h).sub
    (hasSum_integral_mul_gaussianReal_correlated hf2 hg2 h')
  rw [← hasSum_nat_add_iff' 1] at hD
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, sub_self, sub_zero, hfc,
    hgc] at hD
  -- Cauchy-Schwarz for the two coefficient sequences of the derivatives
  have hsq : ∀ {k : ℝ → ℝ}, MemLp k 2 (gaussianReal 0 1) → HasSum
      (fun n : ℕ => (|∫ z, aeval z (hermite n) * k z ∂gaussianReal 0 1| / √(n ! : ℝ)) ^ (2 : ℝ))
      (√(∫ z, k z ^ 2 ∂gaussianReal 0 1) ^ (2 : ℝ)) := fun {k} hk => by
    rw [Real.rpow_two, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    refine (hasSum_sq_integral_hermite_mul_gaussianReal hk).congr_fun fun n => ?_
    rw [Real.rpow_two, div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
  obtain ⟨C, -, hCle, hC⟩ := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg Real.HolderConjugate.two_two
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (fun _ => by positivity) (fun _ => by positivity)
    (hsq hu) (hsq hw)
  have hρ : |ρ| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg σ])
  have hρ' : |ρ'| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg σ'])
  rw [← hD.tsum_eq, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded (hC.mul_left |ρ - ρ'|) fun n => ?_).trans
    (mul_le_mul_of_nonneg_left hCle (abs_nonneg _))
  have hpow : |ρ ^ (n + 1) - ρ' ^ (n + 1)| ≤ |ρ - ρ'| * (n + 1) := by
    refine (abs_pow_sub_pow_le ρ ρ' (n + 1)).trans ?_
    push_cast
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (le_max_of_le_left (abs_nonneg _)) (max_le hρ hρ'))
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast n.factorial_pos
  have e : ρ ^ (n + 1) * α n * β n / (n + 1)! - ρ' ^ (n + 1) * α n * β n / (n + 1)!
      = (ρ ^ (n + 1) - ρ' ^ (n + 1)) * (α n * β n) / ((n + 1) * n !) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [e, Real.norm_eq_abs, abs_div, abs_mul]
  rw [abs_mul (α n), abs_of_pos (show (0 : ℝ) < (n + 1) * (n ! : ℝ) by positivity),
    div_mul_div_comm, Real.mul_self_sqrt hfac.le]
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hfac]
  have h1 := mul_le_mul_of_nonneg_right hpow (mul_nonneg (abs_nonneg (α n)) (abs_nonneg (β n)))
  exact (mul_le_mul_of_nonneg_right h1 hfac.le).trans_eq (by simp only [hα, hβ]; ring)

/-- **Gaussian kernels are Lipschitz in the correlation**, with constant `‖f'‖₂ ‖g'‖₂`, for
locally Lipschitz activations. -/
theorem abs_integral_mul_gaussianReal_correlated_sub_le {f g : ℝ → ℝ}
    (hf : LocallyLipschitz f) (hdf : MemLp (deriv f) 2 (gaussianReal 0 1))
    (hg : LocallyLipschitz g) (hdg : MemLp (deriv g) 2 (gaussianReal 0 1))
    {ρ σ ρ' σ' : ℝ} (h : ρ ^ 2 + σ ^ 2 = 1) (h' : ρ' ^ 2 + σ' ^ 2 = 1) :
    |(∫ p, f p.1 * g (ρ * p.1 + σ * p.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1))
        - ∫ p, f p.1 * g (ρ' * p.1 + σ' * p.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1)|
      ≤ |ρ - ρ'| * (√(∫ z, deriv f z ^ 2 ∂gaussianReal 0 1)
        * √(∫ z, deriv g z ^ 2 ∂gaussianReal 0 1)) :=
  abs_integral_mul_gaussianReal_correlated_sub_le_of_primitive (c := f 0) (d := g 0) hdf hdg
    (funext fun x => by rw [hf.intervalIntegral_deriv, add_sub_cancel])
    (funext fun x => by rw [hg.intervalIntegral_deriv, add_sub_cancel]) h h'

/-- The difference of two products of rescaled Lipschitz functions is at most a quadratic in the
two points. -/
private lemma abs_mul_comp_sub_mul_comp_le {F G : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hG : LipschitzWith L G) {M a b a' b' : ℝ} (hb : |b| ≤ M) (ha' : |a'| ≤ M) (x z : ℝ) :
    |F (a * x) * G (b * z) - F (a' * x) * G (b' * z)|
      ≤ L * (|F 0| + |G 0| + L * |M|) * (|a - a'| + |b - b'|) * (1 + x ^ 2 + z ^ 2) := by
  set c := |F 0| + |G 0| with hc
  have hc0 : 0 ≤ c := by positivity
  have hlip : ∀ {χ : ℝ → ℝ}, LipschitzWith L χ → ∀ u v : ℝ, |χ u - χ v| ≤ L * |u - v| :=
    fun hχ u v => by simpa [Real.dist_eq] using hχ.dist_le_mul u v
  have hgrow : ∀ {χ : ℝ → ℝ}, LipschitzWith L χ → |χ 0| ≤ c → ∀ t w : ℝ, |t| ≤ |M| →
      |χ (t * w)| ≤ c + L * |M| * |w| := fun {χ} hχ h0 t w ht => by
    have h1 := hlip hχ (t * w) 0
    rw [sub_zero, abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (abs_nonneg w))
      L.coe_nonneg
    have := abs_sub_abs_le_abs_sub (χ (t * w)) (χ 0)
    linarith
  have hsub : ∀ {χ : ℝ → ℝ}, LipschitzWith L χ → ∀ u v w : ℝ,
      |χ (u * w) - χ (v * w)| ≤ L * |u - v| * |w| := fun hχ u v w => by
    have := hlip hχ (u * w) (v * w)
    rwa [← sub_mul, abs_mul, ← mul_assoc] at this
  have hxz : |x| * |z| ≤ 1 + x ^ 2 + z ^ 2 := by
    nlinarith [sq_nonneg (|x| - |z|), sq_abs x, sq_abs z]
  have hx1 : |x| ≤ 1 + x ^ 2 + z ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x, sq_nonneg z]
  have hz1 : |z| ≤ 1 + x ^ 2 + z ^ 2 := by nlinarith [sq_nonneg (|z| - 1), sq_abs z, sq_nonneg x]
  have key : ∀ u v : ℝ, u ≤ 1 + x ^ 2 + z ^ 2 → u * v ≤ 1 + x ^ 2 + z ^ 2 →
      u * (c + L * |M| * v) ≤ (c + L * |M|) * (1 + x ^ 2 + z ^ 2) := fun u v h1 h2 => by
    have h3 := mul_le_mul_of_nonneg_left h1 hc0
    have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg L.coe_nonneg (abs_nonneg M))
    exact (le_of_eq (by ring)).trans ((add_le_add h3 h4).trans_eq (by ring))
  have hP := hgrow hG (by rw [hc]; linarith [abs_nonneg (F 0)]) b z (hb.trans (le_abs_self _))
  have hQ := hgrow hF (by rw [hc]; linarith [abs_nonneg (G 0)]) a' x (ha'.trans (le_abs_self _))
  have e : F (a * x) * G (b * z) - F (a' * x) * G (b' * z)
      = (F (a * x) - F (a' * x)) * G (b * z) + F (a' * x) * (G (b * z) - G (b' * z)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul (hsub hF a a' x) hP (abs_nonneg _) (by positivity))
    (mul_le_mul hQ (hsub hG b b' z) (abs_nonneg _) (by positivity))).trans ?_
  have h5 := mul_le_mul_of_nonneg_left (key |x| |z| hx1 hxz)
    (mul_nonneg L.coe_nonneg (abs_nonneg (a - a')))
  have h6 := mul_le_mul_of_nonneg_left (key |z| |x| hz1 (by rwa [mul_comm]))
    (mul_nonneg L.coe_nonneg (abs_nonneg (b - b')))
  exact (le_of_eq (by ring)).trans ((add_le_add h5 h6).trans_eq (by ring))

/-- A Lipschitz function of a square integrable variable is square integrable. -/
private lemma memLp_two_comp_lipschitz {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {F : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) {u : α → ℝ}
    (hu : MemLp u 2 μ) : MemLp (fun x => F (u x)) 2 μ := by
  have h0 : LipschitzWith L (fun x => F x - F 0) := by
    simpa using hF.sub (LipschitzWith.const (F 0))
  have := (h0.comp_memLp (sub_self _) hu).add (memLp_const (F 0))
  simpa [Function.comp_def, Pi.add_def] using this

/-- A combination `ρ Z + σ Z'` with `ρ² + σ² = 1` has second moment `1`. -/
private lemma integral_sq_linear_prod_gaussianReal {ρ σ : ℝ} (h : ρ ^ 2 + σ ^ 2 = 1) :
    ∫ p, (ρ * p.1 + σ * p.2) ^ 2 ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 1 := by
  set γ := (gaussianReal 0 1).prod (gaussianReal 0 1) with hγ
  have h1 : MemLp (fun p : ℝ × ℝ => p.1) 2 γ :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_fst _
  have h2 : MemLp (fun p : ℝ × ℝ => p.2) 2 γ :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_snd _
  have hsq1 : ∫ p, p.1 ^ 2 ∂γ = 1 := by
    simp only [hγ, integral_fun_fst (fun x => x ^ 2), probReal_univ, one_smul,
      integral_sq_gaussianReal_zero_one]
  have hsq2 : ∫ p, p.2 ^ 2 ∂γ = 1 := by
    simp only [hγ, integral_fun_snd (fun x => x ^ 2), probReal_univ, one_smul,
      integral_sq_gaussianReal_zero_one]
  have hcross : ∫ p, p.1 * p.2 ∂γ = 0 := by
    rw [hγ, integral_prod_mul (fun x => x) (fun x => x), integral_id_gaussianReal, zero_mul]
  have e : ∀ p : ℝ × ℝ, (ρ * p.1 + σ * p.2) ^ 2
      = ρ ^ 2 * p.1 ^ 2 + (2 * ρ * σ) * (p.1 * p.2) + σ ^ 2 * p.2 ^ 2 := fun p => by ring
  have i1 : Integrable (fun p : ℝ × ℝ => ρ ^ 2 * p.1 ^ 2) γ := h1.integrable_sq.const_mul _
  have i2 : Integrable (fun p : ℝ × ℝ => (2 * ρ * σ) * (p.1 * p.2)) γ :=
    (h1.integrable_mul h2).const_mul _
  have i3 : Integrable (fun p : ℝ × ℝ => σ ^ 2 * p.2 ^ 2) γ := h2.integrable_sq.const_mul _
  have i12 : Integrable (fun p : ℝ × ℝ => ρ ^ 2 * p.1 ^ 2 + (2 * ρ * σ) * (p.1 * p.2)) γ :=
    i1.add i2
  simp only [e]
  simp only [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, hsq1, hsq2, hcross]
  linarith

/-- `E F (a Z) G (b Z')` for standard Gaussians with correlation `ρ` is Lipschitz in the two
standard deviations, locally uniformly. -/
private lemma exists_abs_integral_scaled_sub_le {F G : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hG : LipschitzWith L G) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b a' b' ρ : ℝ, |b| ≤ M → |a'| ≤ M → ρ ^ 2 ≤ 1 →
      |(∫ p, F (a * p.1) * G (b * (ρ * p.1 + √(1 - ρ ^ 2) * p.2))
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1))
        - ∫ p, F (a' * p.1) * G (b' * (ρ * p.1 + √(1 - ρ ^ 2) * p.2))
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1)| ≤ C * (|a - a'| + |b - b'|) := by
  set γ := (gaussianReal 0 1).prod (gaussianReal 0 1) with hγ
  refine ⟨L * (|F 0| + |G 0| + L * |M|) * 3, by positivity, fun a b a' b' ρ hb ha' hρ => ?_⟩
  set σ := √(1 - ρ ^ 2) with hσ
  have hσρ : ρ ^ 2 + σ ^ 2 = 1 := by rw [hσ, Real.sq_sqrt (by linarith)]; ring
  have h1 : MemLp (fun p : ℝ × ℝ => p.1) 2 γ :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_fst _
  have h2 : MemLp (fun p : ℝ × ℝ => p.2) 2 γ :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_snd _
  have hz : MemLp (fun p : ℝ × ℝ => ρ * p.1 + σ * p.2) 2 γ :=
    (h1.const_mul ρ).add (h2.const_mul σ)
  have hint : ∀ a b : ℝ,
      Integrable (fun p : ℝ × ℝ => F (a * p.1) * G (b * (ρ * p.1 + σ * p.2))) γ := fun a b =>
    (memLp_two_comp_lipschitz hF (h1.const_mul a)).integrable_mul
      (memLp_two_comp_lipschitz hG (hz.const_mul b))
  have i1 : Integrable (fun p : ℝ × ℝ => 1 + p.1 ^ 2) γ :=
    (integrable_const 1).add h1.integrable_sq
  have hbound : Integrable (fun p : ℝ × ℝ => L * (|F 0| + |G 0| + L * |M|) * (|a - a'| + |b - b'|)
      * (1 + p.1 ^ 2 + (ρ * p.1 + σ * p.2) ^ 2)) γ := (i1.add hz.integrable_sq).const_mul _
  rw [← integral_sub (hint a b) (hint a' b'), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hbound (.of_forall fun p =>
    abs_mul_comp_sub_mul_comp_le hF hG hb ha' _ _)).trans_eq ?_
  have hsq1 : ∫ p, p.1 ^ 2 ∂γ = 1 := by
    simp only [hγ, integral_fun_fst (fun x => x ^ 2), probReal_univ, one_smul,
      integral_sq_gaussianReal_zero_one]
  rw [integral_const_mul, integral_add i1 hz.integrable_sq,
    integral_add (integrable_const _) h1.integrable_sq, integral_const]
  rw [probReal_univ, hsq1, integral_sq_linear_prod_gaussianReal hσρ]
  simp only [one_smul]
  ring

/-- `E F (a Z) G (b Z')` is `L² |a b|`-Lipschitz in the correlation. -/
private lemma abs_integral_scaled_correlation_sub_le {F G : ℝ → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F) (hG : LipschitzWith L G) (a b : ℝ) {ρ ρ' : ℝ} (hρ : ρ ^ 2 ≤ 1)
    (hρ' : ρ' ^ 2 ≤ 1) :
    |(∫ p, F (a * p.1) * G (b * (ρ * p.1 + √(1 - ρ ^ 2) * p.2))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1))
      - ∫ p, F (a * p.1) * G (b * (ρ' * p.1 + √(1 - ρ' ^ 2) * p.2))
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)| ≤ |ρ - ρ'| * ((L * |a|) * (L * |b|)) := by
  have hreg : ∀ {χ : ℝ → ℝ}, LipschitzWith L χ → ∀ c : ℝ,
      LocallyLipschitz (fun z => χ (c * z)) ∧ MemLp (fun z => χ (c * z)) 2 (gaussianReal 0 1)
        ∧ MemLp (deriv fun z => χ (c * z)) 2 (gaussianReal 0 1)
        ∧ √(∫ z, deriv (fun z => χ (c * z)) z ^ 2 ∂gaussianReal 0 1) ≤ L * |c| := fun {χ} hχ c => by
    have hlip : LipschitzWith (L * ‖c‖₊) (fun z => χ (c * z)) :=
      hχ.comp (lipschitzWith_smul c)
    have hd : ∀ z, ‖deriv (fun z => χ (c * z)) z‖ ≤ L * |c| := fun z => by
      simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (x₀ := z) hlip
    have hd2 : MemLp (deriv fun z => χ (c * z)) 2 (gaussianReal 0 1) :=
      .of_bound (measurable_deriv _).aestronglyMeasurable _ (.of_forall hd)
    refine ⟨hlip.locallyLipschitz, memLp_two_comp_lipschitz hχ
      ((IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).const_mul c), hd2, ?_⟩
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    refine (integral_mono hd2.integrable_sq (integrable_const ((L * |c|) ^ 2)) fun z => ?_).trans_eq
      (by simp)
    exact sq_le_sq' (neg_le_of_abs_le (hd z)) (le_of_abs_le (hd z))
  obtain ⟨h1, h2, h3, h4⟩ := hreg hF a
  obtain ⟨k1, k2, k3, k4⟩ := hreg hG b
  have hs : ∀ r : ℝ, r ^ 2 ≤ 1 → r ^ 2 + √(1 - r ^ 2) ^ 2 = 1 := fun r hr => by
    rw [Real.sq_sqrt (by linarith)]; ring
  refine (abs_integral_mul_gaussianReal_correlated_sub_le h1 h3 k1 k3 (hs ρ hρ)
    (hs ρ' hρ')).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  exact mul_le_mul h4 k4 (Real.sqrt_nonneg _) (by positivity)

/-- A Gaussian pair written through its two standard deviations and its correlation. -/
private lemma integral_comp_mul_comp_multivariateGaussian_eq {κ : Type*} [Fintype κ]
    [DecidableEq κ] {F G : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hG : LipschitzWith L G)
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) {a b : κ} (ha : 0 < S a a) (hb : 0 < S b b) :
    let ρ := S a b / (√(S a a) * √(S b b))
    ρ ^ 2 ≤ 1 ∧ ∫ h, F (h a) * G (h b) ∂multivariateGaussian 0 S
      = ∫ p, F (√(S a a) * p.1) * G (√(S b b) * (ρ * p.1 + √(1 - ρ ^ 2) * p.2))
          ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  intro ρ
  set R := CFC.sqrt S with hR
  set u : κ → EuclideanSpace ℝ κ := fun i => WithLp.toLp 2 (R i) with hu
  have hRt : Rᵀ = R := by
    have h := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at h
  have hinner : ∀ i j, ⟪u i, u j⟫ = S i j := fun i j => by
    have h : R * Rᵀ = S := by
      rw [hRt, hR, CFC.sqrt_mul_sqrt_self S hS.nonneg]
    rw [← h]
    simp [hu, PiLp.inner_apply, Matrix.mul_apply, mul_comm]
  have hnorm : ∀ i, 0 < S i i → ‖u i‖ = √(S i i) := fun i _ => by
    rw [← hinner i i, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  set w : κ → EuclideanSpace ℝ κ := fun i => (√(S i i))⁻¹ • u i with hw
  have hw1 : ∀ i, 0 < S i i → ‖w i‖ = 1 := fun i hi => by
    simp only [hw, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), hnorm i hi,
      inv_mul_cancel₀ (Real.sqrt_pos.2 hi).ne']
  have hwρ : ⟪w a, w b⟫ = ρ := by
    rw [hw, real_inner_smul_left, real_inner_smul_right, hinner]
    simp only [ρ]
    rw [div_eq_inv_mul, mul_inv, mul_assoc]
  have hρ : ρ ^ 2 ≤ 1 := by
    have h := abs_real_inner_le_norm (w a) (w b)
    rw [hw1 a ha, hw1 b hb, mul_one, hwρ] at h
    exact (sq_le_one_iff_abs_le_one ρ).2 h
  refine ⟨hρ, ?_⟩
  have hcoord : ∀ (g : EuclideanSpace ℝ κ) (i : κ), 0 < S i i →
      toEuclideanCLM (𝕜 := ℝ) R g i = √(S i i) * ⟪w i, g⟫ := fun g i hi => by
    simp only [hw, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hi).ne',
      one_mul]
    simp [hu, PiLp.inner_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hlaw : ∫ h, F (h a) * G (h b) ∂multivariateGaussian 0 S
      = ∫ g, F (√(S a a) * ⟪w a, g⟫) * G (√(S b b) * ⟪w b, g⟫)
          ∂stdGaussian (EuclideanSpace ℝ κ) := by
    have hm : Measurable fun h : EuclideanSpace ℝ κ => F (h a) * G (h b) :=
      (hF.continuous.measurable.comp (by fun_prop)).mul
        (hG.continuous.measurable.comp (by fun_prop))
    rw [multivariateGaussian, integral_map (by fun_prop) hm.aestronglyMeasurable]
    simp only [zero_add, ← hR, hcoord _ a ha, hcoord _ b hb]
  have hL : ∀ {χ : ℝ → ℝ}, LipschitzWith L χ → ∀ c : ℝ,
      MemLp (fun z => χ (c * z)) 2 (gaussianReal 0 1) := fun hχ c =>
    memLp_two_comp_lipschitz hχ ((IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).const_mul c)
  have h1 := hasSum_integral_mul_inner_stdGaussian (hL hF (√(S a a))) (hL hG (√(S b b)))
    (hw1 a ha) (hw1 b hb)
  rw [hwρ] at h1
  rw [hlaw]
  exact h1.unique (hasSum_integral_mul_gaussianReal_correlated (hL hF (√(S a a)))
    (hL hG (√(S b b))) (by rw [Real.sq_sqrt (by linarith)]; ring))

private lemma abs_sqrt_sub_sqrt_le {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) :
    |√s - √t| ≤ (√t)⁻¹ * |s - t| := by
  have ht' := Real.sqrt_pos.2 ht
  have e : s - t = (√s - √t) * (√s + √t) := by
    linear_combination (-1 : ℝ) * Real.sq_sqrt hs + Real.sq_sqrt ht.le
  simp only [inv_mul_eq_div, le_div_iff₀ ht', e, abs_mul,
    abs_of_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg s) ht')]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg s]) (abs_nonneg _)

/-- A change of covariance controls the change of the correlation, weighted by the product of
the standard deviations. -/
private lemma abs_div_sub_div_mul_le {x y x' y' s s' M : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (hyM : |y| ≤ M) (hxM : |x'| ≤ M)
    (hρ : (s' / (x' * y')) ^ 2 ≤ 1) :
    |s / (x * y) - s' / (x' * y')| * (x * y) ≤ |s - s'| + M * (|x - x'| + |y - y'|) := by
  set ρ := s / (x * y) with hρd
  set ρ' := s' / (x' * y') with hρd'
  have e : (ρ - ρ') * (x * y) = (s - s') + ρ' * (x' * y' - x * y) := by
    have h3 : ρ * (x * y) = s := div_mul_cancel₀ _ (mul_pos hx hy).ne'
    have h4 : ρ' * (x' * y') = s' := div_mul_cancel₀ _ (mul_pos hx' hy').ne'
    linear_combination h3 - h4
  have h5 : |x' * y' - x * y| ≤ M * (|x - x'| + |y - y'|) := by
    have e' : x' * y' - x * y = x' * (y' - y) + y * (x' - x) := by ring
    rw [e', mul_add, add_comm (M * |x - x'|)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right hxM (abs_nonneg _)
    · rw [abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right hyM (abs_nonneg _)
  have h6 : |ρ'| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 hρ
  rw [← abs_of_pos (mul_pos hx hy), ← abs_mul, e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) h6).trans h5

/-- The covariance bound near `T`, where both variances of `S` stay away from `0`. -/
private lemma exists_abs_integral_comp_mul_comp_near {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F G : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hG : LipschitzWith L G)
    {T : Matrix κ κ ℝ} (hT : T.PosSemidef) {a b : κ} (ha : 0 < T a a) (hb : 0 < T b b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Matrix κ κ ℝ, S.PosSemidef →
      |S a a - T a a| + |S b b - T b b| ≤ min (T a a) (T b b) / 2 →
      |(∫ h, F (h a) * G (h b) ∂multivariateGaussian 0 S)
          - ∫ h, F (h a) * G (h b) ∂multivariateGaussian 0 T|
        ≤ C * (|S a a - T a a| + |S b b - T b b| + |S a b - T a b|) := by
  set M := √(2 * T a a + 2 * T b b) with hM
  obtain ⟨C, hC0, hC⟩ := exists_abs_integral_scaled_sub_le hF hG M
  set a' := √(T a a) with ha'
  set b' := √(T b b) with hb'
  have ha'0 : 0 < a' := Real.sqrt_pos.2 ha
  have hb'0 : 0 < b' := Real.sqrt_pos.2 hb
  set K := (L : ℝ) ^ 2 * M + C with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨(L : ℝ) ^ 2 + K * (a'⁻¹ + b'⁻¹), by positivity, fun S hS hnear => ?_⟩
  have h1 := abs_le.1 (show |S a a - T a a| ≤ min (T a a) (T b b) / 2 by
    linarith [abs_nonneg (S b b - T b b)])
  have h2 := abs_le.1 (show |S b b - T b b| ≤ min (T a a) (T b b) / 2 by
    linarith [abs_nonneg (S a a - T a a)])
  have hSa : 0 < S a a := by linarith [h1.1, min_le_left (T a a) (T b b)]
  have hSb : 0 < S b b := by linarith [h2.1, min_le_right (T a a) (T b b)]
  obtain ⟨hρ, eS⟩ := integral_comp_mul_comp_multivariateGaussian_eq hF hG hS hSa hSb
  obtain ⟨hρ', eT⟩ := integral_comp_mul_comp_multivariateGaussian_eq hF hG hT ha hb
  rw [eS, eT]
  set x := √(S a a) with hx
  set y := √(S b b) with hy
  set ρ := S a b / (x * y) with hρd
  set ρ' := T a b / (a' * b') with hρd'
  have hx0 : 0 < x := Real.sqrt_pos.2 hSa
  have hy0 : 0 < y := Real.sqrt_pos.2 hSb
  have hyM : |y| ≤ M := by
    rw [abs_of_pos hy0]
    exact Real.sqrt_le_sqrt (by linarith [h2.2, min_le_right (T a a) (T b b)])
  have haM : |a'| ≤ M := by
    rw [abs_of_pos ha'0]
    exact Real.sqrt_le_sqrt (by linarith)
  have hxa : |x - a'| ≤ a'⁻¹ * |S a a - T a a| := abs_sqrt_sub_sqrt_le hSa.le ha
  have hyb : |y - b'| ≤ b'⁻¹ * |S b b - T b b| := abs_sqrt_sub_sqrt_le hSb.le hb
  -- change the correlation first, then the standard deviations
  have hcorr := abs_integral_scaled_correlation_sub_le hF hG x y hρ hρ'
  have hscale := hC x y a' b' ρ' hyM haM hρ'
  have hprod : |ρ - ρ'| * (x * y) ≤ |S a b - T a b| + M * (|x - a'| + |y - b'|) :=
    abs_div_sub_div_mul_le hx0 hy0 ha'0 hb'0 hyM haM hρ'
  have htri := (abs_sub_le _ _ _).trans (add_le_add hcorr hscale)
  refine htri.trans ?_
  rw [abs_of_pos hx0, abs_of_pos hy0]
  have h7 := mul_le_mul_of_nonneg_left hprod (sq_nonneg (L : ℝ))
  have h8 : |x - a'| + |y - b'| ≤ (a'⁻¹ + b'⁻¹) * (|S a a - T a a| + |S b b - T b b|) := by
    have h9 : 0 ≤ a'⁻¹ * |S b b - T b b| := by positivity
    have h10 : 0 ≤ b'⁻¹ * |S a a - T a a| := by positivity
    linear_combination hxa + hyb + h9 + h10
  have h11 := mul_le_mul_of_nonneg_left h8 hK0
  have h12 : 0 ≤ (L : ℝ) ^ 2 * (|S a a - T a a| + |S b b - T b b|) := by positivity
  have h13 : 0 ≤ K * (a'⁻¹ + b'⁻¹) * |S a b - T a b| := by positivity
  rw [hK] at h11 h13 ⊢
  linear_combination h7 + h11 + h12 + h13

/-- Quadratic growth of the expectation of a product of two Lipschitz features in the
variances. -/
private lemma abs_integral_comp_mul_comp_multivariateGaussian_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] {F G : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hG : LipschitzWith L G)
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) (a b : κ) :
    |∫ h, F (h a) * G (h b) ∂multivariateGaussian 0 S|
      ≤ (2 * (|F 0| + |G 0|) ^ 2 + (L : ℝ) ^ 2) * (1 + S a a + S b b) := by
  set c := |F 0| + |G 0| with hc
  set K := 2 * c ^ 2 + (L : ℝ) ^ 2 with hK
  have hev : ∀ i, MemLp (fun h : EuclideanSpace ℝ κ => h i) 2 (multivariateGaussian 0 S)
      ∧ ∫ h, h i ^ 2 ∂multivariateGaussian 0 S = S i i := fun i => by
    have hm := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
    have h2 : MemLp (fun h : EuclideanSpace ℝ κ => h i) 2 (multivariateGaussian 0 S) :=
      (IsGaussian.memLp_two_id (μ := gaussianReal _ _)).comp_measurePreserving hm
    refine ⟨h2, ?_⟩
    have h3 := variance_eval_multivariateGaussian (μ := 0) hS i
    rw [variance_of_integral_eq_zero h2.aemeasurable] at h3
    · exact h3
    · rw [← integral_map (f := fun x : ℝ => x) hm.measurable.aemeasurable
        (by fun_prop), hm.map_eq, integral_id_gaussianReal]
      rfl
  have hgrow : ∀ {χ : ℝ → ℝ}, LipschitzWith L χ → |χ 0| ≤ c → ∀ t, |χ t| ≤ c + L * |t| :=
    fun {χ} hχ h0 t => by
      have h1 : |χ t - χ 0| ≤ L * |t| := by simpa [Real.dist_eq] using hχ.dist_le_mul t 0
      linarith [abs_sub_abs_le_abs_sub (χ t) (χ 0)]
  have hpt : ∀ h : EuclideanSpace ℝ κ, ‖F (h a) * G (h b)‖ ≤ K * (1 + h a ^ 2 + h b ^ 2) :=
    fun h => by
      have h1 := hgrow hF (by rw [hc]; linarith [abs_nonneg (G 0)]) (h a)
      have h2 := hgrow hG (by rw [hc]; linarith [abs_nonneg (F 0)]) (h b)
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans ?_
      have h3 : 0 ≤ c ^ 2 * (h a ^ 2 + h b ^ 2) := by positivity
      have h4 := two_mul_le_add_sq (c + L * |h a|) (c + L * |h b|)
      have h5 := two_mul_le_add_sq c (L * |h a|)
      have h6 := two_mul_le_add_sq c (L * |h b|)
      rw [mul_pow, sq_abs] at h5 h6
      have h7 : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
      have e1 : (c + L * |h a|) ^ 2 = c ^ 2 + 2 * c * (L * |h a|) + L ^ 2 * h a ^ 2 := by
        rw [← sq_abs (h a)]; ring
      have e2 : (c + L * |h b|) ^ 2 = c ^ 2 + 2 * c * (L * |h b|) + L ^ 2 * h b ^ 2 := by
        rw [← sq_abs (h b)]; ring
      have h8 : 0 ≤ c ^ 2 * h a ^ 2 := by positivity
      have h9 : 0 ≤ c ^ 2 * h b ^ 2 := by positivity
      rw [hK]
      nlinarith only [h4, h5, h6, h7, h8, h9, e1, e2]
  have i1 : Integrable (fun h : EuclideanSpace ℝ κ => 1 + h a ^ 2) (multivariateGaussian 0 S) :=
    (integrable_const 1).add (hev a).1.integrable_sq
  have i2 : Integrable (fun h : EuclideanSpace ℝ κ => 1 + h a ^ 2 + h b ^ 2)
      (multivariateGaussian 0 S) := i1.add (hev b).1.integrable_sq
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (i2.const_mul K) (.of_forall hpt)).trans_eq ?_
  simp only [integral_const_mul, integral_add i1 (hev b).1.integrable_sq,
    integral_add (integrable_const _) (hev a).1.integrable_sq, integral_const, probReal_univ,
    (hev a).2, (hev b).2, one_smul]

/-- A crude bound on the same difference, for `S` away from `T`. -/
private lemma exists_abs_integral_comp_mul_comp_far {κ : Type*} [Fintype κ] [DecidableEq κ]
    {F G : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hG : LipschitzWith L G)
    {T : Matrix κ κ ℝ} (hT : T.PosSemidef) (a b : κ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Matrix κ κ ℝ, S.PosSemidef →
      δ ≤ |S a a - T a a| + |S b b - T b b| →
      |(∫ h, F (h a) * G (h b) ∂multivariateGaussian 0 S)
          - ∫ h, F (h a) * G (h b) ∂multivariateGaussian 0 T|
        ≤ C * (|S a a - T a a| + |S b b - T b b|) := by
  set c := |F 0| + |G 0| with hc
  set K := 2 * c ^ 2 + (L : ℝ) ^ 2 with hK
  set t := T a a + T b b with ht
  have ht0 : 0 ≤ t := add_nonneg hT.diag_nonneg hT.diag_nonneg
  refine ⟨K * ((2 + 2 * t) / δ + 1), by positivity, fun S hS hfar => ?_⟩
  set Δ := |S a a - T a a| + |S b b - T b b| with hΔ
  have hSt : S a a + S b b ≤ t + Δ := by
    have := le_abs_self (S a a - T a a)
    have := le_abs_self (S b b - T b b)
    linarith
  refine (abs_sub _ _).trans ((add_le_add
    (abs_integral_comp_mul_comp_multivariateGaussian_le hF hG hS a b)
    (abs_integral_comp_mul_comp_multivariateGaussian_le hF hG hT a b)).trans ?_)
  have h1 : 2 + 2 * t ≤ (2 + 2 * t) / δ * Δ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left hfar (by positivity)
  have h2 : (1 + S a a + S b b) + (1 + T a a + T b b) ≤ ((2 + 2 * t) / δ + 1) * Δ := by
    rw [add_mul, one_mul]
    linarith
  rw [← mul_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Gaussian expectations of a product of two Lipschitz features are Lipschitz in the
covariance** near any `T` in which the two variances are positive. The correlation may equal
`±1`: no positive definiteness is needed. -/
theorem exists_abs_integral_comp_mul_comp_multivariateGaussian_sub_le {κ : Type*} [Fintype κ]
    [DecidableEq κ] {F G : ℝ → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F) (hG : LipschitzWith L G)
    {T : Matrix κ κ ℝ} (hT : T.PosSemidef) {a b : κ} (ha : 0 < T a a) (hb : 0 < T b b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Matrix κ κ ℝ, S.PosSemidef →
      |(∫ h, F (h a) * G (h b) ∂multivariateGaussian 0 S)
          - ∫ h, F (h a) * G (h b) ∂multivariateGaussian 0 T|
        ≤ C * (|S a a - T a a| + |S b b - T b b| + |S a b - T a b|) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_integral_comp_mul_comp_near hF hG hT ha hb
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_integral_comp_mul_comp_far hF hG hT a b
    (δ := min (T a a) (T b b) / 2) (half_pos (lt_min ha hb))
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁0, fun S hS => ?_⟩
  by_cases h : |S a a - T a a| + |S b b - T b b| ≤ min (T a a) (T b b) / 2
  · exact (hC₁ S hS h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (hC₂ S hS (not_le.1 h).le).trans (mul_le_mul (le_max_right _ _)
      (le_add_of_nonneg_right (abs_nonneg _)) (by positivity) (le_max_of_le_left hC₁0))

end ProbabilityTheory
