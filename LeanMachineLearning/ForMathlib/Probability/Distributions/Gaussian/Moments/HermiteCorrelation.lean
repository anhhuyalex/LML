/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianCholesky
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Basis
public import TauCeti.Probability.Distributions.Gaussian.Hermite.Rotation
public import TauCeti.Probability.Distributions.Gaussian.OrthogonalSplitting
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Hermite expansion of correlated Gaussian expectations

For `ρ`-correlated standard Gaussians `Z, Z'` and `f, g ∈ L² (γ)`,
`E f (Z) g (Z') = ∑ n, ρ ^ n / n ! * E [He_n (Z) f (Z)] * E [He_n (Z) g (Z)]`.

## Main results

* `ProbabilityTheory.hasSum_integral_mul_gaussianReal_correlated`: the expansion for
  `Z' = ρ Z + σ W`, with `ρ² + σ² = 1` and `Z, W` independent standard Gaussians.
* `ProbabilityTheory.integral_hermite_mul_hermite_correlated`: for Hermite polynomials,
  `E He_m (Z) He_n (Z') = δ_{m n} n ! ρ ^ n`.
* `ProbabilityTheory.abs_integral_mul_inner_stdGaussian_le_of_forall_lt`: the correlation is of
  order `|ρ| ^ k` if the coefficients of one function vanish below degree `k`.
* `ProbabilityTheory.map_inner_prod_stdGaussian`: the joint law of two unit linear forms.
* `ProbabilityTheory.hasSum_integral_mul_inner_stdGaussian`: the expansion for two unit linear
  forms of a standard Gaussian vector, with `ρ` their inner product.

## References

* B. Loureiro, lecture notes on the statistical physics of supervised learning, Section 8 and
  Appendix A.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Polynomial
open scoped RealInnerProductSpace Nat

namespace ProbabilityTheory

/-- **The Hermite expansion of a correlated Gaussian expectation** (Mehler). -/
theorem hasSum_integral_mul_gaussianReal_correlated {f g : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1)) {ρ σ : ℝ}
    (h : ρ ^ 2 + σ ^ 2 = 1) :
    HasSum (fun n => ρ ^ n * (∫ z, aeval z (hermite n) * f z ∂gaussianReal 0 1) *
        (∫ z, aeval z (hermite n) * g z ∂gaussianReal 0 1) / n !)
      (∫ p, f p.1 * g (ρ * p.1 + σ * p.2)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  set γ := gaussianReal 0 1
  have hR : MeasurePreserving (fun p : ℝ × ℝ => ρ * p.1 + σ * p.2) (γ.prod γ) γ :=
    IsGaussian.measurePreserving_smul_add_smul integral_id_gaussianReal h
  have hf1 : MemLp (fun p : ℝ × ℝ => f p.1) 2 (γ.prod γ) :=
    hf.comp_measurePreserving measurePreserving_fst
  let b := TauCeti.gaussianHermiteHilbertBasis ℝ
  let L : Lp ℝ 2 γ →L[ℝ] ℝ := (innerSL ℝ (hf1.toLp _)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ _ hR).toContinuousLinearMap
  have hL (u : Lp ℝ 2 γ) : L u = ∫ p, f p.1 * u (ρ * p.1 + σ * p.2) ∂γ.prod γ := by
    refine integral_congr_ae ?_
    filter_upwards [hf1.coeFn_toLp, Lp.coeFn_compMeasurePreserving u hR] with p h1 h2
    change ⟪_, (Lp.compMeasurePreserving _ hR u) p⟫ = _
    rw [h1, h2, real_inner_comm]
    rfl
  have hb (n : ℕ) : ⇑(b n) =ᵐ[γ] fun z => aeval z (hermite n) / √(n ! : ℝ) :=
    TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ n
  have hLb (n : ℕ) : L (b n) =
      ρ ^ n * (∫ z, aeval z (hermite n) * f z ∂γ) / √(n ! : ℝ) := by
    have hae : (fun p : ℝ × ℝ => f p.1 * b n (ρ * p.1 + σ * p.2)) =ᵐ[γ.prod γ]
        fun p => f p.1 * (aeval (ρ * p.1 + σ * p.2) (hermite n) / √(n ! : ℝ)) :=
      (hR.quasiMeasurePreserving.ae_eq_comp (hb n)).mono fun p hp =>
        congrArg (f p.1 * ·) hp
    have hint : Integrable (fun p : ℝ × ℝ => f p.1 * b n (ρ * p.1 + σ * p.2)) (γ.prod γ) :=
      hf1.integrable_mul ((Lp.memLp (b n)).comp_measurePreserving hR)
    rw [hL, integral_congr_ae hae, integral_prod _ (hint.congr hae), mul_div_assoc,
      ← integral_div, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [integral_const_mul, integral_div,
      TauCeti.integral_aeval_hermite_mul_add_mul_gaussianReal h]
    ring
  have hco (n : ℕ) : b.repr (hg.toLp g) n =
      (∫ z, aeval z (hermite n) * g z ∂γ) / √(n ! : ℝ) := by
    rw [b.repr_apply_apply, L2.inner_def, ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [hb n, hg.coeFn_toLp] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial]
    ring
  have hsum := (b.hasSum_repr (hg.toLp g)).mapL L
  have hval : L (hg.toLp g) = ∫ p, f p.1 * g (ρ * p.1 + σ * p.2) ∂γ.prod γ := by
    rw [hL]
    refine integral_congr_ae ?_
    exact (hR.quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp).mono fun p hp =>
      congrArg (f p.1 * ·) hp
  rw [hval] at hsum
  refine hsum.congr_fun fun n => ?_
  have hn : √(n ! : ℝ) * √(n ! : ℝ) = n ! := Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [map_smul, smul_eq_mul, hco, hLb, div_mul_div_comm, hn]
  ring

/-- **Correlated Hermite polynomials**: `E He_m (Z) He_n (Z') = δ_{m n} n ! ρ ^ n`. -/
theorem integral_hermite_mul_hermite_correlated (m n : ℕ) {ρ σ : ℝ} (h : ρ ^ 2 + σ ^ 2 = 1) :
    ∫ p, aeval p.1 (hermite m) * aeval (ρ * p.1 + σ * p.2) (hermite n)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      if m = n then (n ! : ℝ) * ρ ^ n else 0 := by
  have hmem (k : ℕ) : MemLp (fun z : ℝ => aeval z (hermite k)) 2 (gaussianReal 0 1) := by
    simpa only [TauCeti.eval_hermiteℝ] using
      TauCeti.memLp_eval_gaussianReal 0 1 (TauCeti.hermiteℝ k) (p := 2) (by simp)
  have horth (k l : ℕ) := TauCeti.integral_hermite_mul_hermite_gaussianReal k l
  refine (hasSum_integral_mul_gaussianReal_correlated (hmem m) (hmem n) h).unique ?_
  convert hasSum_single m _ using 1
  swap
  · intro k hk
    rw [horth, ite_eq_right hk, mul_zero, zero_mul, zero_div]
  rw [horth, horth, ite_eq_left rfl]
  split_ifs with hmn
  · subst hmn
    rw [mul_div_assoc, div_self (Nat.cast_ne_zero.2 m.factorial_ne_zero), mul_one, mul_comm]
  · rw [mul_zero, zero_div]

/-- The inner product of two unit vectors and its complement form a rotation. -/
private theorem sq_inner_add_sq_sqrt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ⟪a, b⟫ ^ 2 + √(1 - ⟪a, b⟫ ^ 2) ^ 2 = 1 := by
  have hρ : ⟪a, b⟫ ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    simpa [ha, hb] using abs_real_inner_le_norm a b
  rw [Real.sq_sqrt (sub_nonneg.2 hρ)]
  ring

/-- **Two unit linear forms of a standard Gaussian vector** have the joint law of `Z` and
`ρ Z + √(1 - ρ²) W`, where `ρ` is their inner product and `Z, W` are independent. -/
theorem map_inner_prod_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {a b : E} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) :
    (stdGaussian E).map (fun x => (⟪a, x⟫, ⟪b, x⟫)) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p => (p.1, ⟪a, b⟫ * p.1 + √(1 - ⟪a, b⟫ ^ 2) * p.2)) := by
  set ρ := ⟪a, b⟫
  set σ := √(1 - ρ ^ 2)
  have h : ρ ^ 2 + σ ^ 2 = 1 := sq_inner_add_sq_sqrt ha hb
  let e (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
  let u : Fin 2 → E := ![a, b]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e 0, ρ • e 0 + σ • e 1]
  have he : ‖e 0‖ = 1 := by simp [e]
  have h01 : ⟪e 0, ρ • e 0 + σ • e 1⟫ = ρ := by
    simp [e, inner_add_right, EuclideanSpace.inner_single_left]
  have hn : ‖ρ • e 0 + σ • e 1‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [e, Fin.sum_univ_two, h]
  have hgram (p q : Fin 2) : ⟪u p, u q⟫ = ⟪v p, v q⟫ := by
    have h10 := (real_inner_comm (e 0) _).trans h01
    fin_cases p <;> fin_cases q <;>
      simp [u, v, ha, hb, he, hn, h01, h10, ρ, real_inner_comm a b]
  have hpi : MeasurePreserving (fun p : ℝ × ℝ => WithLp.toLp 2 ![p.1, p.2])
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    MeasurePreserving.comp TauCeti.Probability.measurePreserving_toLp_pi_gaussianReal
      ((measurePreserving_finTwoArrow (gaussianReal 0 1)).symm _)
  have hlaw := congrArg (Measure.map fun q : Fin 2 → ℝ => (q 0, q 1))
    (map_inner_eq_of_gram_eq u v hgram)
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    ← hpi.map_eq, Measure.map_map (by fun_prop) hpi.measurable] at hlaw
  refine hlaw.trans (congrArg (Measure.map · _) (funext fun p => ?_))
  simp [v, e, inner_add_left, real_inner_smul_left, EuclideanSpace.inner_single_left]

/-- **The Hermite expansion for two unit linear forms** of a standard Gaussian vector. -/
theorem hasSum_integral_mul_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f g : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))
    {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    HasSum (fun n => ⟪a, b⟫ ^ n * (∫ z, aeval z (hermite n) * f z ∂gaussianReal 0 1) *
        (∫ z, aeval z (hermite n) * g z ∂gaussianReal 0 1) / n !)
      (∫ x, f ⟪a, x⟫ * g ⟪b, x⟫ ∂stdGaussian E) := by
  have hm (c : E) (hc : ‖c‖ = 1) :
      MeasurePreserving (fun x => ⟪c, x⟫) (stdGaussian E) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [real_inner_comm] using
      TauCeti.Probability.map_inner_stdGaussian_of_norm_eq_one hc
  have hF : AEStronglyMeasurable (fun q : ℝ × ℝ => f q.1 * g q.2)
      ((stdGaussian E).map fun x => (⟪a, x⟫, ⟪b, x⟫)) := by
    refine (hf.aestronglyMeasurable.comp_measurePreserving ⟨measurable_fst, ?_⟩).mul
      (hg.aestronglyMeasurable.comp_measurePreserving ⟨measurable_snd, ?_⟩)
    · rw [Measure.map_map measurable_fst (by fun_prop)]
      exact (hm a ha).map_eq
    · rw [Measure.map_map measurable_snd (by fun_prop)]
      exact (hm b hb).map_eq
  have h1 := integral_map («φ» := fun x => (⟪a, x⟫, ⟪b, x⟫)) (by fun_prop) hF
  rw [map_inner_prod_stdGaussian ha hb] at hF h1
  rw [integral_map (by fun_prop) hF] at h1
  rw [← h1]
  exact hasSum_integral_mul_gaussianReal_correlated hf hg (sq_inner_add_sq_sqrt ha hb)

/-- If the Hermite coefficients of `f` of degree less than `k` vanish, then the correlation of
`f ⟪a, x⟫` and `g ⟪b, x⟫` is of order `|⟪a, b⟫| ^ k`. -/
theorem abs_integral_mul_inner_stdGaussian_le_of_forall_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f g : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1)) (hg : MemLp g 2 (gaussianReal 0 1))
    {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {k : ℕ}
    (hk : ∀ n < k, ∫ z, aeval z (hermite n) * f z ∂gaussianReal 0 1 = 0) :
    |∫ x, f ⟪a, x⟫ * g ⟪b, x⟫ ∂stdGaussian E| ≤
      |⟪a, b⟫| ^ k *
        ((∫ z, f z ^ 2 ∂gaussianReal 0 1) + ∫ z, g z ^ 2 ∂gaussianReal 0 1) / 2 := by
  set c := fun (u : ℝ → ℝ) (n : ℕ) => ∫ z, aeval z (hermite n) * u z ∂gaussianReal 0 1
  -- Parseval: the expansion at correlation one.
  have hP {u : ℝ → ℝ} (hu : MemLp u 2 (gaussianReal 0 1)) :
      HasSum (fun n => c u n ^ 2 / n !) (∫ z, u z ^ 2 ∂gaussianReal 0 1) := by
    have h := hasSum_integral_mul_gaussianReal_correlated hu hu (ρ := 1) (σ := 0) (by norm_num)
    simp only [one_pow, one_mul, zero_mul, add_zero, ← sq] at h
    rwa [integral_fun_fst (fun z => u z ^ 2), probReal_univ, one_smul] at h
  have hρ : |⟪a, b⟫| ≤ 1 := by simpa [ha, hb] using abs_real_inner_le_norm a b
  have h := hasSum_integral_mul_inner_stdGaussian hf hg ha hb
  have hS := (((hP hf).add (hP hg)).mul_left (|⟪a, b⟫| ^ k)).div_const 2
  refine h.norm_le_of_bounded hS fun n => ?_
  rcases lt_or_ge n k with hn | hn
  · rw [hk n hn, mul_zero, zero_mul, zero_div, norm_zero]
    positivity
  have hfac : (0 : ℝ) < n ! := by positivity
  have hmul : |c f n * c g n| ≤ (c f n ^ 2 + c g n ^ 2) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|c f n| - |c g n|), sq_abs (c f n), sq_abs (c g n)]
  calc ‖⟪a, b⟫ ^ n * c f n * c g n / (n ! : ℝ)‖
      = |⟪a, b⟫| ^ n * |c f n * c g n| / n ! := by
        rw [Real.norm_eq_abs, abs_div, mul_assoc, abs_mul, abs_pow, abs_of_pos hfac]
    _ ≤ |⟪a, b⟫| ^ k * ((c f n ^ 2 + c g n ^ 2) / 2) / n ! := by
        gcongr ?_ / _
        exact mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) hρ hn) hmul (abs_nonneg _)
          (by positivity)
    _ = |⟪a, b⟫| ^ k * (c f n ^ 2 / n ! + c g n ^ 2 / n !) / 2 := by ring

end ProbabilityTheory
