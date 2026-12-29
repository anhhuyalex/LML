/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.MixtureProd
import LeanMachineLearning.ForMathlib.MeasureTheory.Function.LipschitzIntegrable
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPLipschitzStability
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPRectangularChain
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPStateEvolution
import LeanMachineLearning.ForMathlib.Data.Fintype.BlockIndex
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPNoise
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# State evolution for approximate message passing with a spiked rectangular matrix

For the iteration `rectAmpField` with `n × m` data: when `m / n → α > 0`, the iterate `u^k` behaves
like `μu_k u* + τu_k Z` and `v^k` like `μv_k v* + τv_k Z`, where the coefficients follow
`rectAmpStateEvolution` and the covariances between two steps `rectAmpCovariance`. The statements
come from state evolution for one symmetric iteration with two blocks of coordinates, in which the
denoiser at time `τ` reads the iterate at time `τ - 1`.

## Main results

* `ProbabilityTheory.tendsto_measureReal_rectAmpField_fst_joint`,
  `ProbabilityTheory.tendsto_measureReal_rectAmpField_snd_joint`: joint state evolution for the
  iterates at finitely many steps.
* `ProbabilityTheory.tendsto_measureReal_rectAmpField_fst`,
  `ProbabilityTheory.tendsto_measureReal_rectAmpField_snd`: state evolution for `u^k` and `v^k`.

The denoisers may depend on the signal entry of their coordinate. They have bounded Lipschitz
derivatives in the iterate (`IsAmpSideDenoiser`) and need not be bounded, and the test functions
are pseudo-Lipschitz of order `2`. The signals are bounded.

## References

* L. Zdeborová and F. Krzakala, *Statistical physics of inference*, equations (12.87)-(12.100).
* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57 (2011), Theorem 1. There the matrix has no spike and the convergence is almost
  sure; here it has a rank one spike, the signals are bounded and the convergence is in
  probability.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### State evolution -/

section Limit

variable {μu μv : Measure ℝ} [IsProbabilityMeasure μu] [IsProbabilityMeasure μv]
  {lam α R : ℝ} {gu gv gu' gv' : ℕ → ℝ → ℝ → ℝ} {B L M : ℕ → ℝ≥0}

local notation "ν̄" => ∑ a : Bool,
  (bif a then Real.toNNReal (α / (1 + α)) else Real.toNNReal (1 / (1 + α))) •
    rectAmpBlockLaw μu μv a

local notation "𝐫[" n ", " m "]" =>
  (Fintype.card (n ⊕ m) : ℝ) / Fintype.card n

/-- A denoiser with side information, applied to an affine function of a bounded variable and a
square integrable one, is square integrable. -/
private theorem memLp_denoiser {g : ℝ → ℝ → ℝ} {C K : ℝ≥0}
    (hgm : Measurable fun p : ℝ × ℝ => g p.1 p.2) (h0 : ∀ s, |g s 0| ≤ C)
    (hg : ∀ s, LipschitzWith K (g s)) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ x ∂ρ, |x| ≤ R) {Z : Type*} [MeasurableSpace Z] {γ : Measure Z}
    [IsProbabilityMeasure γ] {w : Z → ℝ} (hw : MemLp w 2 γ) (m c : ℝ) :
    MemLp (fun q : ℝ × Z => g q.1 (m * q.1 + c * w q.2)) 2 (ρ.prod γ) := by
  have h1 : MemLp (fun q : ℝ × Z => q.1) 2 (ρ.prod γ) :=
    MemLp.of_bound measurable_fst.aestronglyMeasurable R
      (Measure.quasiMeasurePreserving_fst.ae hρ)
  have h2 : MemLp (fun q : ℝ × Z => m * q.1 + c * w q.2) 2 (ρ.prod γ) :=
    (h1.const_mul m).add ((hw.comp_snd ρ).const_mul c)
  refine ((memLp_const (C : ℝ)).add (h2.norm.const_mul (K : ℝ))).of_le
    (hgm.comp_aemeasurable (measurable_fst.aemeasurable.prodMk
      h2.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  have hd := (hg q.1).dist_le_mul (m * q.1 + c * w q.2) 0
  rw [Real.dist_eq, dist_zero_right] at hd
  refine le_trans ?_ (le_abs_self _)
  have := abs_sub_abs_le_abs_sub (g q.1 (m * q.1 + c * w q.2)) (g q.1 0)
  simp only [Pi.add_apply, Real.norm_eq_abs] at hd ⊢
  linarith [h0 q.1]

/-- A coordinate of a Gaussian vector is square integrable. -/
private theorem memLp_coord_multivariateGaussian {A : Type*} [Fintype A] [DecidableEq A]
    (S : Matrix A A ℝ) (i : A) :
    MemLp (fun z : EuclideanSpace ℝ A => z i) 2 (multivariateGaussian 0 S) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' IsGaussian.memLp_two_id

/-- Integrals against the mixture of the two blocks, times any probability measure. -/
private theorem integral_mixture_prod (hα : 0 ≤ α) {Z : Type*} [MeasurableSpace Z]
    {γ : Measure Z} [IsProbabilityMeasure γ] {F : (Bool × ℝ) × Z → ℝ} (hF : Measurable F)
    (hi : ∀ a, Integrable (fun q => F ((a, q.1), q.2)) ((bif a then μv else μu).prod γ)) :
    ∫ p, F p ∂(ν̄).prod γ =
      α / (1 + α) * (∫ q, F ((true, q.1), q.2) ∂μv.prod γ) +
      1 / (1 + α) * ∫ q, F ((false, q.1), q.2) ∂μu.prod γ := by
  have := isProbabilityMeasure_rectAmpBlockLaw μu μv
  have hmap (a : Bool) : (rectAmpBlockLaw μu μv a).prod γ =
      ((bif a then μv else μu).prod γ).map (Prod.map (Prod.mk a) id) := by
    have : IsProbabilityMeasure (bif a then μv else μu) := by cases a <;> assumption
    rw [← Measure.map_prod_map _ _ (by fun_prop) measurable_id, Measure.map_id]
  have hm (a : Bool) : Measurable (Prod.map (Prod.mk a : ℝ → Bool × ℝ) (id : Z → Z)) := by
    fun_prop
  have hint (a : Bool) : Integrable F ((rectAmpBlockLaw μu μv a).prod γ) := by
    rw [hmap, integrable_map_measure hF.aestronglyMeasurable (hm a).aemeasurable]
    exact hi a
  have hI (a : Bool) : ∫ p, F p ∂(rectAmpBlockLaw μu μv a).prod γ =
      ∫ q, F ((a, q.1), q.2) ∂(bif a then μv else μu).prod γ := by
    rw [hmap, integral_map (hm a).aemeasurable hF.aestronglyMeasurable]
    rfl
  have h0 : 0 ≤ α / (1 + α) := div_nonneg hα (by positivity)
  have h1 : 0 ≤ 1 / (1 + α) := by positivity
  rw [integral_sum_smul_prod _ _ _ hint, Fintype.sum_bool, hI, hI]
  simp only [Bool.cond_true, Bool.cond_false, NNReal.smul_def, Real.coe_toNNReal _ h0,
    Real.coe_toNNReal _ h1, smul_eq_mul]

omit [IsProbabilityMeasure μu] [IsProbabilityMeasure μv] in
/-- The two integrals of one step of the chain, evaluated on the active block. -/
private theorem chain_recursion (hα : 0 ≤ α) {c a : Bool} {k : ℕ} (ha : xor c k.bodd = a)
    {e : ℝ × ℝ} (he : e = bif a then (rectAmpStateEvolution μu μv lam α gu gv k).2
      else (rectAmpStateEvolution μu μv lam α gu gv k).1) :
    letI F := fun p : (Bool × ℝ) × ℝ =>
      √(1 + α) * rectAmpChainDenoiser gu gv c k p.1 (e.1 * p.1.2 + e.2 * p.2)
    (√(lam * (1 + α)) *
        (α / (1 + α) * (∫ q, q.1 * F ((true, q.1), q.2) ∂μv.prod (gaussianReal 0 1)) +
          1 / (1 + α) * ∫ q, q.1 * F ((false, q.1), q.2) ∂μu.prod (gaussianReal 0 1)),
      √(α / (1 + α) * (∫ q, F ((true, q.1), q.2) ^ 2 ∂μv.prod (gaussianReal 0 1)) +
        1 / (1 + α) * ∫ q, F ((false, q.1), q.2) ^ 2 ∂μu.prod (gaussianReal 0 1))) =
      bif !a then
        (√lam * ∫ q, q.1 * gu k q.1 ((rectAmpStateEvolution μu μv lam α gu gv k).1.1 * q.1 +
            (rectAmpStateEvolution μu μv lam α gu gv k).1.2 * q.2) ∂μu.prod (gaussianReal 0 1),
          √(∫ q, gu k q.1 ((rectAmpStateEvolution μu μv lam α gu gv k).1.1 * q.1 +
            (rectAmpStateEvolution μu μv lam α gu gv k).1.2 * q.2) ^ 2
              ∂μu.prod (gaussianReal 0 1)))
      else
        (√lam * α * ∫ q, q.1 * gv k q.1 ((rectAmpStateEvolution μu μv lam α gu gv k).2.1 * q.1 +
            (rectAmpStateEvolution μu μv lam α gu gv k).2.2 * q.2) ∂μv.prod (gaussianReal 0 1),
          √(α * ∫ q, gv k q.1 ((rectAmpStateEvolution μu μv lam α gu gv k).2.1 * q.1 +
            (rectAmpStateEvolution μu μv lam α gu gv k).2.2 * q.2) ^ 2
              ∂μv.prod (gaussianReal 0 1))) := by
  have h1 : (0 : ℝ) < 1 + α := by positivity
  have hs := Real.mul_self_sqrt h1.le
  have hlam : √(lam * (1 + α)) = √lam * √(1 + α) := Real.sqrt_mul' lam h1.le
  have hpull (ρ : Measure (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) :
      ∫ q, q.1 * (√(1 + α) * g q) ∂ρ = √(1 + α) * ∫ q, q.1 * g q ∂ρ := by
    simp_rw [mul_left_comm _ (√(1 + α))]
    exact integral_const_mul _ _
  have hmean (w I : ℝ) :
      √(lam * (1 + α)) * (w / (1 + α) * (√(1 + α) * I)) = √lam * w * I := by
    rw [hlam]
    field_simp
    rw [Real.sq_sqrt h1.le]
  have hsq (w J : ℝ) : w / (1 + α) * ((1 + α) * J) = w * J := by field_simp
  cases a <;>
  · simp only [ha, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, he, Bool.cond_false,
      Bool.cond_true, Bool.not_false, Bool.not_true,
      mul_zero, integral_zero, zero_pow two_ne_zero, add_zero, zero_add, mul_pow,
      Real.sq_sqrt h1.le, hpull, integral_const_mul, hmean, hsq, mul_one, one_mul]

/-- An integral against the mixture of a function that vanishes outside one block. -/
private theorem integral_mixture_block (hα : 0 ≤ α) (a : Bool) {Z : Type*} [MeasurableSpace Z]
    {γ : Measure Z} [IsProbabilityMeasure γ] {Φ : ℝ × Z → ℝ} (hΦm : Measurable Φ)
    (hΦ : Integrable Φ ((bif a then μv else μu).prod γ)) :
    ∫ q, (if q.1.1 = a then Φ (q.1.2, q.2) else 0) ∂(ν̄).prod γ =
      (bif a then α else 1) / (1 + α) * ∫ q, Φ q ∂(bif a then μv else μu).prod γ := by
  have hm : Measurable fun q : (Bool × ℝ) × Z => if q.1.1 = a then Φ (q.1.2, q.2) else 0 :=
    Measurable.ite (measurable_fst.fst (measurableSet_singleton a))
      (hΦm.comp (by fun_prop)) measurable_const
  rw [integral_mixture_prod hα hm]
  · cases a <;> simp
  · intro a'
    by_cases h : a' = a
    · subst h
      simpa using hΦ
    · simp [h]

omit [IsProbabilityMeasure μu] [IsProbabilityMeasure μv] in
/-- A product of two chain denoisers active on the block `b` is supported on that block. -/
private theorem chainDenoiser_mul {c c' b : Bool} {k l : ℕ} (hk : xor c k.bodd = b)
    (hl : xor c' l.bodd = b) (s : Bool × ℝ) (x y : ℝ) :
    √(1 + α) * rectAmpChainDenoiser gu gv c k s x *
        (√(1 + α) * rectAmpChainDenoiser gu gv c' l s y) =
      if s.1 = b then √(1 + α) * √(1 + α) *
        ((bif b then gv k s.2 x else gu k s.2 x) *
          (bif b then gv l s.2 y else gu l s.2 y)) else 0 := by
  rw [hk, hl]
  split_ifs with h
  · rw [h]
    ring
  · simp

/-- The integral of one step of the covariance recursion, evaluated on the active block. -/
private theorem covariance_recursion (hα : 0 ≤ α) (hμu : ∀ᵐ x ∂μu, |x| ≤ R)
    (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpSideDenoiser gu gu' B L M)
    (hv : IsAmpSideDenoiser gv gv' B L M) {c c' a : Bool} {k l : ℕ} (hk : xor c k.bodd = !a)
    (hl : xor c' l.bodd = !a) (m m' : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    ∫ q, √(1 + α) * rectAmpChainDenoiser gu gv c k q.1 (m * q.1.2 + q.2 0) *
        (√(1 + α) * rectAmpChainDenoiser gu gv c' l q.1 (m' * q.1.2 + q.2 1))
        ∂(ν̄).prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S) =
      bif a then ∫ q, gu k q.1 (m * q.1 + q.2 0) * gu l q.1 (m' * q.1 + q.2 1)
        ∂μu.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S)
      else α * ∫ q, gv k q.1 (m * q.1 + q.2 0) * gv l q.1 (m' * q.1 + q.2 1)
        ∂μv.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S) := by
  have h1 : (0 : ℝ) < 1 + α := by positivity
  have hs := Real.mul_self_sqrt h1.le
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S
  set Φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q =>
    (bif !a then gv k q.1 (m * q.1 + q.2 0) else gu k q.1 (m * q.1 + q.2 0)) *
      (bif !a then gv l q.1 (m' * q.1 + q.2 1) else gu l q.1 (m' * q.1 + q.2 1)) with hΦ
  have hg (b : Bool) (j : ℕ) :
      Measurable fun p : ℝ × ℝ => bif b then gv j p.1 p.2 else gu j p.1 p.2 := by
    cases b
    exacts [hu.measurable j, hv.measurable j]
  have hΦm : Measurable Φ :=
    ((hg _ k).comp (by fun_prop : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (q.1, m * q.1 + q.2 0))).mul
    ((hg _ l).comp (by fun_prop : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (q.1, m' * q.1 + q.2 1)))
  have hΦi : Integrable (fun q => (1 + α) * Φ q) ((bif !a then μv else μu).prod γ) := by
    have : IsProbabilityMeasure (bif !a then μv else μu) := by cases a <;> assumption
    have hR' : ∀ᵐ x ∂(bif !a then μv else μu), |x| ≤ R := by cases a <;> assumption
    have hgL (b : Bool) (j : ℕ) (s : ℝ) :
        LipschitzWith (L j) fun x => bif b then gv j s x else gu j s x := by
      cases b
      exacts [(hu.isAmpDenoiser s).lipschitzWith j, (hv.isAmpDenoiser s).lipschitzWith j]
    have hg0 (b : Bool) (j : ℕ) (s : ℝ) : |bif b then gv j s 0 else gu j s 0| ≤ B j := by
      cases b
      exacts [hu.abs_zero_le j s, hv.abs_zero_le j s]
    have h (j : ℕ) (m : ℝ) (i : Fin 2) : MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        bif !a then gv j q.1 (m * q.1 + q.2 i) else gu j q.1 (m * q.1 + q.2 i)) 2
          ((bif !a then μv else μu).prod γ) := by
      refine (memLp_denoiser (hg (!a) j) (hg0 (!a) j) (hgL (!a) j) hR'
        (memLp_coord_multivariateGaussian S i) m 1).ae_eq (ae_of_all _ fun q => ?_)
      simp only [one_mul]
    exact ((h k m 0).integrable_mul (h l m' 1)).const_mul _
  simp only [chainDenoiser_mul hk hl, hs]
  refine (integral_mixture_block (μu := μu) (μv := μv) (γ := γ) hα (!a)
    (Φ := fun q => (1 + α) * Φ q) (hΦm.const_mul _) hΦi).trans ?_
  rw [integral_const_mul]
  cases a <;>
    simp only [hΦ, Bool.not_false, Bool.not_true, Bool.cond_true, Bool.cond_false] <;>
    field_simp
  all_goals simp only [mul_comm]

/-- The denoisers of the joint iteration with the normalisation of `n + m` coordinates in the limit
`m / n → α`. -/
local notation "𝐅[" gu ", " gv "]" =>
  fun (τ : ℕ) (s : Bool × ℝ) (x : ℝ) => √(1 + α) * rectAmpDenoiser gu gv τ s x

/-- The state evolution of the joint iteration. -/
local notation "𝐒[" k "]" =>
  ampStateEvolutionAt rectAmpDelay (ν̄) Prod.snd (lam * (1 + α)) 𝐅[gu, gv] k

/-- The state evolution covariances of the joint iteration. -/
local notation "𝐂[" s ", " t "]" =>
  ampCovarianceAt rectAmpDelay (ν̄) Prod.snd (lam * (1 + α)) 𝐅[gu, gv] s t

/-- State evolution of the joint iteration at the time of step `k` of the chain `c` is the state
evolution of the rectangular iteration on the block that is active. -/
private theorem ampStateEvolution_joint (hα : 0 ≤ α) (hμu : ∀ᵐ x ∂μu, |x| ≤ R)
    (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpSideDenoiser gu gu' B L M)
    (hv : IsAmpSideDenoiser gv gv' B L M) (c : Bool) (k : ℕ) :
    𝐒[2 * k + c.toNat - 1] =
      bif xor c k.bodd then (rectAmpStateEvolution μu μv lam α gu gv k).2
      else (rectAmpStateEvolution μu μv lam α gu gv k).1 := by
  induction k with
  | zero =>
    have h : 2 * 0 + c.toNat - 1 = 0 := by cases c <;> rfl
    rw [h, ampStateEvolutionAt_zero, rectAmpStateEvolution_zero]
    cases c <;> rfl
  | succ k ih =>
    set a := xor c k.bodd with ha
    set e := bif a then (rectAmpStateEvolution μu μv lam α gu gv k).2
      else (rectAmpStateEvolution μu μv lam α gu gv k).1 with he
    set F := fun p : (Bool × ℝ) × ℝ =>
      √(1 + α) * rectAmpChainDenoiser gu gv c k p.1 (e.1 * p.1.2 + e.2 * p.2) with hF
    have hFm : Measurable F :=
      ((measurable_rectAmpChainDenoiser hu.measurable hv.measurable c k).comp
        ((by fun_prop : Measurable
          fun p : (Bool × ℝ) × ℝ => (e.1 * p.1.2 + e.2 * p.2, p.1)))).const_mul _
    have hmem (a' : Bool) : MemLp (fun q : ℝ × ℝ => F ((a', q.1), q.2)) 2
        ((bif a' then μv else μu).prod (gaussianReal 0 1)) := by
      have : IsProbabilityMeasure (bif a' then μv else μu) := by cases a' <;> assumption
      have hR' : ∀ᵐ x ∂(bif a' then μv else μu), |x| ≤ R := by cases a' <;> assumption
      have hch (s : ℝ) := isAmpDenoiser_rectAmpChain c (a', s) (hu.isAmpDenoiser s)
        (hv.isAmpDenoiser s)
      refine (memLp_denoiser (g := fun s x => rectAmpChainDenoiser gu gv c k (a', s) x)
        (C := B k) (K := L k) ?_ (fun s => ?_) (fun s => (hch s).lipschitzWith k) hR'
        (memLp_id_gaussianReal 2) e.1 e.2).const_mul _
      · exact (measurable_rectAmpChainDenoiser hu.measurable hv.measurable c k).comp
          (by fun_prop : Measurable fun p : ℝ × ℝ => (p.2, (a', p.1)))
      · split_ifs
        · cases a'
          exacts [hu.abs_zero_le k s, hv.abs_zero_le k s]
        · simp
    have hmean := integral_mixture_prod (μu := μu) (μv := μv) hα (γ := gaussianReal 0 1)
      (F := fun p => p.1.2 * F p) ((by fun_prop : Measurable fun p : (Bool × ℝ) × ℝ =>
        p.1.2).mul hFm) fun a' => by
        have : IsProbabilityMeasure (bif a' then μv else μu) := by cases a' <;> assumption
        have hR' : ∀ᵐ x ∂(bif a' then μv else μu), |x| ≤ R := by cases a' <;> assumption
        exact (MemLp.of_bound (p := 2) measurable_fst.aestronglyMeasurable R
          (Measure.quasiMeasurePreserving_fst.ae hR')).integrable_mul (hmem a')
    have hsq := integral_mixture_prod (μu := μu) (μv := μv) hα (γ := gaussianReal 0 1)
      (F := fun p => F p ^ 2) (hFm.pow_const 2) fun a' => (hmem a').integrable_sq
    have hbit : xor c (k + 1).bodd = !a := by rw [Nat.bodd_succ, Bool.xor_not]
    have ht : 2 * (k + 1) + c.toNat - 1 = 2 * k + c.toNat + 1 := by omega
    have hd : ((rectAmpDelay (2 * k + c.toNat) : Fin (2 * k + c.toNat + 1)) : ℕ) =
        2 * k + c.toNat - 1 := rfl
    rw [ht, ampStateEvolutionAt_succ, hd, ih, hbit, rectAmpStateEvolution_succ]
    simp only [rectAmpDenoiser_two_mul_add]
    rw [hmean, hsq]
    exact chain_recursion hα ha.symm he

/-- The covariances of the joint iteration between two times of the same block are those of the
rectangular iteration. -/
private theorem ampCovariance_joint (hα : 0 ≤ α) (hμu : ∀ᵐ x ∂μu, |x| ≤ R)
    (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpSideDenoiser gu gu' B L M)
    (hv : IsAmpSideDenoiser gv gv' B L M) (k l : ℕ) (a : Bool) :
    𝐂[2 * k + (xor a k.bodd).toNat - 1, 2 * l + (xor a l.bodd).toNat - 1] =
      bif a then (rectAmpCovariance μu μv lam α gu gv k l).2
      else (rectAmpCovariance μu μv lam α gu gv k l).1 := by
  have h0 (a : Bool) : 2 * 0 + (xor a (Nat.bodd 0)).toNat - 1 = 0 := by cases a <;> rfl
  induction k generalizing l a with
  | zero =>
    rw [h0, ampCovarianceAt_zero_left, rectAmpCovariance_zero_left]
    cases a <;> rfl
  | succ k ih =>
    cases l with
    | zero =>
      rw [h0, ampCovarianceAt_zero_right, rectAmpCovariance_zero_right]
      cases a <;> rfl
    | succ l =>
      have ht (j : ℕ) : 2 * (j + 1) + (xor a (j + 1).bodd).toNat - 1 =
          2 * j + (xor (!a) j.bodd).toNat + 1 := by
        rw [Nat.bodd_succ, Bool.xor_not, Bool.not_xor]
        omega
      have hd (τ : ℕ) : ((rectAmpDelay τ : Fin (τ + 1)) : ℕ) = τ - 1 := rfl
      have hb (j : ℕ) : xor (xor (!a) j.bodd) j.bodd = !a := by
        rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [ht, ht, ampCovarianceAt_succ_succ, hd, hd,
        ampStateEvolution_joint hα hμu hμv hu hv,
        ampStateEvolution_joint hα hμu hμv hu hv, hb, hb, ih, rectAmpCovariance_succ_succ]
      simp only [rectAmpDenoiser_two_mul_add]
      refine (covariance_recursion hα hμu hμv hu hv (hb k) (hb l) _ _ _).trans ?_
      cases a <;> rfl

/-- The proportion of the coordinates that lie in one block. -/
private theorem tendsto_block_ratio (hα : 0 < α) {n m : ℕ → ℕ} (hn : ∀ᶠ N in atTop, 0 < n N)
    (hmn : Tendsto (fun N => (m N : ℝ) / n N) atTop (𝓝 α)) (a : Bool) :
    Tendsto (fun N => ((bif a then m N else n N : ℕ) : ℝ) / (n N + m N : ℕ)) atTop
      (𝓝 ((bif a then α else 1) / (1 + α))) := by
  have h : Tendsto (fun N => (bif a then (m N : ℝ) / n N else 1) / (1 + (m N : ℝ) / n N)) atTop
      (𝓝 ((bif a then α else 1) / (1 + α))) := by
    refine Tendsto.div ?_ (hmn.const_add 1) (by positivity)
    cases a
    exacts [tendsto_const_nhds, hmn]
  refine h.congr' ?_
  filter_upwards [hn] with N hN
  have : (n N : ℝ) ≠ 0 := by positivity
  cases a <;> simp only [Bool.cond_false, Bool.cond_true, Nat.cast_add] <;> field_simp

/-- The proportion of the coordinates that lie in one block, as a count of coordinates. -/
private theorem tendsto_card_block_ratio (hα : 0 < α) {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)]
    [∀ N, Fintype (κ N)] (hn : ∀ᶠ N in atTop, 0 < Fintype.card (ι N))
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (a : Bool) :
    Tendsto (fun N => (Fintype.card {i : ι N ⊕ κ N // i.isRight = a} : ℝ) /
        Fintype.card (ι N ⊕ κ N)) atTop
      (𝓝 (bif a then Real.toNNReal (α / (1 + α)) else Real.toNNReal (1 / (1 + α)) : ℝ≥0)) := by
  simp only [Fintype.card_subtype_isRight, Fintype.card_sum]
  convert tendsto_block_ratio hα hn hmn a using 2
  cases a
  exacts [Real.coe_toNNReal (1 / (1 + α)) (by positivity),
    Real.coe_toNNReal (α / (1 + α)) (by positivity)]

omit [IsProbabilityMeasure μu] [IsProbabilityMeasure μv] in
/-- The joint denoisers at zero. -/
private theorem abs_joint_zero_le (α : ℝ) (hu : IsAmpSideDenoiser gu gu' B L M)
    (hv : IsAmpSideDenoiser gv gv' B L M) (τ : ℕ) (s : Bool × ℝ) :
    |√(1 + α) * rectAmpDenoiser gu gv τ s 0| ≤ (‖√(1 + α)‖₊ * B (τ / 2) : ℝ≥0) := by
  rw [abs_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  split_ifs
  · cases s.1
    exacts [hu.abs_zero_le _ _, hv.abs_zero_le _ _]
  · simp

/-- The joint denoisers, multiplied by factors `√r / √(1 + α) → 1`, satisfy state evolution on
the symmetric iteration, for any bounded version `σ` of the signal. -/
private theorem tendsto_measureReal_rectAmpSymmetric (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hu : IsAmpSideDenoiser gu gu' B L M) (hv : IsAmpSideDenoiser gv gv' B L M)
    {σ : Bool × ℝ → ℝ} (hσ : Measurable σ) (hσR : ∀ s, |σ s| ≤ |R|)
    {A : Type*} [Fintype A] [DecidableEq A] (τ : A → ℕ) {ψ : (A → ℝ) × (Bool × ℝ) → ℝ}
    (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) {ε : ℝ}
    (hε : 0 < ε) :
    letI r := fun N => (Fintype.card (ι N ⊕ κ N) : ℝ) / Fintype.card (ι N)
    Tendsto (fun N => ((Measure.pi fun i : ι N ⊕ κ N =>
        rectAmpBlockLaw μu μv (Sum.isRight i)).prod (stdGaussian (EuclideanSpace ℝ
          ((ι N ⊕ κ N) × (ι N ⊕ κ N))))).real
      {p | ε ≤ |(Fintype.card (ι N ⊕ κ N) : ℝ)⁻¹ * ∑ i, ψ (fun a =>
          ampDelayField rectAmpDelay (lam * r N)
            (fun τ i x => √(r N) / √(1 + α) * (√(1 + α) * rectAmpDenoiser gu gv τ (p.1 i) x))
            (fun τ i x => √(r N) / √(1 + α) * (√(1 + α) * rectAmpDenoiser gu' gv' τ (p.1 i) x))
            (goeAction p.2) (WithLp.toLp 2 fun i => σ (p.1 i)) (τ a) i, p.1 i) -
        ∫ q, ψ (fun a => (ampStateEvolutionAt rectAmpDelay (ν̄) σ (lam * (1 + α)) 𝐅[gu, gv]
            (τ a)).1 * σ q.1 + q.2 a, q.1) ∂(ν̄).prod (multivariateGaussian 0
          (Matrix.of fun a a' => ampCovarianceAt rectAmpDelay (ν̄) σ (lam * (1 + α)) 𝐅[gu, gv]
            (τ a) (τ a')))|}) atTop (𝓝 0) := by
  have hnpos : ∀ᶠ N in atTop, 0 < Fintype.card (ι N) := hn.eventually_gt_atTop 0
  have hm : Tendsto (fun N => Fintype.card (κ N)) atTop atTop := tendsto_natCast_atTop_iff.1
    ((tendsto_natCast_atTop_atTop.comp hn).num hα hmn)
  have hr : Tendsto (fun N => (Fintype.card (ι N ⊕ κ N) : ℝ) /
      Fintype.card (ι N)) atTop (𝓝 (1 + α)) := by
    refine (hmn.const_add 1).congr' ?_
    filter_upwards [hnpos] with N hN
    have : (Fintype.card (ι N) : ℝ) ≠ 0 := by positivity
    simp only [Fintype.card_sum, Nat.cast_add]
    field_simp
  have hs : Tendsto (fun N => √((Fintype.card (ι N ⊕ κ N) : ℝ) / Fintype.card (ι N)) /
      √(1 + α)) atTop (𝓝 1) := by
    have h := hr.sqrt.div_const √(1 + α)
    rwa [div_self (Real.sqrt_ne_zero'.2 (by positivity))] at h
  have := isProbabilityMeasure_rectAmpBlockLaw μu μv
  have h (τ : ℕ) (s : Bool × ℝ) := isAmpDenoiser_rectAmpChain τ.bodd s (hu.isAmpDenoiser s.2)
    (hv.isAmpDenoiser s.2)
  exact tendsto_measureReal_ampDelayField_goeAction_joint_of_lipschitz
    (ν := fun a => rectAmpBlockLaw μu μv a) (σ := σ)
    (R := |R|) (J := Bool) (ι := fun N => ι N ⊕ κ N) (b := fun _ => Sum.isRight)
    (c := fun j => bif j then Real.toNNReal (α / (1 + α)) else Real.toNNReal (1 / (1 + α)))
    rectAmpDelay hσ hσR
    (fun j => by
      simp only [Fintype.card_subtype_isRight]
      cases j
      exacts [hn, hm])
    (tendsto_card_block_ratio hα hnpos hmn) (f := 𝐅[gu, gv]) (f' := 𝐅[gu', gv'])
    (C := fun τ => ‖√(1 + α)‖₊ * B (τ / 2))
    (L := fun τ => ‖√(1 + α)‖₊ * L (τ / 2)) (M := fun τ => ‖√(1 + α)‖₊ * M (τ / 2))
    (fun τ => (measurable_rectAmpChainDenoiser hu.measurable hv.measurable τ.bodd
      (τ / 2)).const_mul _)
    (abs_joint_zero_le α hu hv)
    (fun τ s x => ((h τ s).hasDerivAt (τ / 2) x).const_mul _)
    (fun τ s x => by
      rw [abs_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((h τ s).abs_deriv_le (τ / 2) x) (abs_nonneg _))
    (fun τ s => by
      simpa only [smul_eq_mul, Function.comp_def] using
        (lipschitzWith_smul √(1 + α)).comp ((h τ s).lipschitzWith_deriv (τ / 2)))
    (hr.const_mul lam) hs τ hψm hC hψC hψL hε

/-- A deviation of the average over one block is a deviation of the average over all
coordinates. -/
private theorem le_abs_mul_sub_mul {ρ c ε T I : ℝ} (hρ : 0 ≤ ρ) (h : ε ≤ |T - I|)
    (hc : c * ε / 2 ≤ ρ * ε - |ρ - c| * |I|) : c * ε / 2 ≤ |ρ * T - c * I| := by
  refine hc.trans ?_
  have h1 : ρ * ε ≤ |ρ * (T - I)| := by
    rw [abs_mul, abs_of_nonneg hρ]
    exact mul_le_mul_of_nonneg_left h hρ
  have h2 := abs_sub_abs_le_abs_add (ρ * (T - I)) ((ρ - c) * I)
  rw [abs_mul (ρ - c)] at h2
  rw [show ρ * T - c * I = ρ * (T - I) + (ρ - c) * I by ring]
  linarith

/-- The signals of the symmetric iteration carry the label of their block. -/
private theorem ae_block_label {ι κ : Type*} [Fintype ι] [Fintype κ] :
    ∀ᵐ p ∂(Measure.pi fun i : ι ⊕ κ => rectAmpBlockLaw μu μv (Sum.isRight i)).prod
      (stdGaussian (EuclideanSpace ℝ ((ι ⊕ κ) × (ι ⊕ κ)))), ∀ i, (p.1 i).1 = Sum.isRight i := by
  have := isProbabilityMeasure_rectAmpBlockLaw μu μv
  have hpi : ∀ᵐ y ∂Measure.pi fun i : ι ⊕ κ => rectAmpBlockLaw μu μv (Sum.isRight i),
      ∀ i, (y i).1 = Sum.isRight i :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval
      (μ := fun i : ι ⊕ κ => rectAmpBlockLaw μu μv (Sum.isRight i)) i).ae
        (ae_fst_rectAmpBlockLaw μu μv _)
  exact Measure.quasiMeasurePreserving_fst.ae hpi

/-- When the proportion `ρ` tends to `c > 0`, the margin `ρ ε - |ρ - c| |I|` is eventually at
least `c ε / 2`. -/
private theorem eventually_le_sub_abs_mul {ρ : ℕ → ℝ} {c ε : ℝ} (hρ : Tendsto ρ atTop (𝓝 c))
    (hc : 0 < c) (hε : 0 < ε) (I : ℝ) :
    ∀ᶠ N in atTop, c * ε / 2 ≤ ρ N * ε - |ρ N - c| * I := by
  refine ((hρ.mul_const ε).sub ((hρ.sub_const c).abs.mul_const I)).eventually_const_le ?_
  rw [sub_self, abs_zero, zero_mul, sub_zero]
  exact half_lt_self (by positivity)

/-- A deviation of an empirical average of a test function from a number is a measurable
event. -/
private theorem measurableSet_le_abs_average {Ω A δ : Type*} [MeasurableSpace Ω] [Fintype δ]
    {w : Ω → A → δ → ℝ} {s : Ω → δ → ℝ} (hw : Measurable w) (hs : Measurable s)
    {ψ : (A → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) (I ε : ℝ) :
    MeasurableSet
      {p | ε ≤ |(Fintype.card δ : ℝ)⁻¹ * ∑ i, ψ (fun j => w p j i, s p i) - I|} := by
  have hF : Measurable fun p => (Fintype.card δ : ℝ)⁻¹ * ∑ i, ψ (fun j => w p j i, s p i) - I :=
    ((Finset.measurable_sum _ fun i _ => hψm.comp ((Measurable.of_eval fun j =>
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hw)).prodMk
        ((measurable_pi_apply i).comp hs))).const_mul _).sub_const _
  exact measurableSet_le measurable_const (continuous_abs.measurable.comp hF)

omit [IsProbabilityMeasure μu] [IsProbabilityMeasure μv] in
/-- Removing and restoring the normalisation of `n + m` coordinates. -/
private theorem rectAmp_denoiser_rescale (hα : 0 ≤ α) (g g' : ℕ → ℝ → ℝ → ℝ) (r : ℝ) (τ : ℕ)
    (s : Bool × ℝ) (x : ℝ) :
    √r / √(1 + α) * (√(1 + α) * rectAmpDenoiser g g' τ s x) =
      √r * rectAmpDenoiser g g' τ s x := by
  have : √(1 + α) ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
  field_simp

/-- The state evolution value of a test function supported on the block `a`, against the mixture
of the two blocks. -/
private theorem integral_rectAmp_test (hα : 0 ≤ α) (hμu : ∀ᵐ x ∂μu, |x| ≤ R)
    (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (a : Bool) {σ : Bool × ℝ → ℝ} (hσ : σ =ᵐ[ν̄] Prod.snd)
    {A : Type*} [Fintype A] [DecidableEq A] (m : A → ℝ) (S : Matrix A A ℝ) {ψ : (A → ℝ) × ℝ → ℝ}
    (hψm : Measurable ψ) {Cψ : ℝ}
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ j, x j ^ 2)) :
    ∫ q, (if q.1.1 = a then ψ (fun j => m j * σ q.1 + q.2 j, q.1.2) else 0)
        ∂(ν̄).prod (multivariateGaussian 0 S) =
      (bif a then α else 1) / (1 + α) * ∫ q, ψ (fun j => m j * q.1 + q.2 j, q.1)
        ∂(bif a then μv else μu).prod (multivariateGaussian 0 S) := by
  have : IsProbabilityMeasure (bif a then μv else μu) := by cases a <;> assumption
  have hR : ∀ᵐ x ∂(bif a then μv else μu), |x| ≤ R := by cases a <;> assumption
  have hΦm : Measurable fun p : ℝ × EuclideanSpace ℝ A =>
      ψ (fun j => m j * p.1 + p.2 j, p.1) := hψm.comp (by fun_prop)
  have h (j : A) : MemLp (fun p : ℝ × EuclideanSpace ℝ A => m j * p.1 + p.2 j) 2
      ((bif a then μv else μu).prod (multivariateGaussian 0 S)) := by
    simpa using memLp_denoiser (g := fun _ x => x) (C := 0) (K := 1) measurable_snd (by simp)
      (fun _ => LipschitzWith.id) hR (memLp_coord_multivariateGaussian S j) (m j) 1
  have hΦi : Integrable (fun p : ℝ × EuclideanSpace ℝ A => ψ (fun j => m j * p.1 + p.2 j, p.1))
      ((bif a then μv else μu).prod (multivariateGaussian 0 S)) := by
    refine Integrable.mono' (((integrable_const 1).add (integrable_finsetSum univ fun j _ =>
      (h j).integrable_sq)).const_mul Cψ) hΦm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    exact hψC _ _
  refine (integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae hσ).mono fun q hq => ?_)).trans
    (integral_mixture_block (μu := μu) (μv := μv) hα a
      (Φ := fun p : ℝ × EuclideanSpace ℝ A => ψ (fun j => m j * p.1 + p.2 j, p.1)) hΦm hΦi)
  simp only [hq]

/-- State evolution for the symmetric iteration of the chains that are active on the block `a` at
the steps `k j`, for test functions supported on that block. -/
private theorem tendsto_measureReal_rectAmpChainField (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)]
    [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpSideDenoiser gu gu' B L M)
    (hv : IsAmpSideDenoiser gv gv' B L M) {A : Type*} [Fintype A] [DecidableEq A] (k : A → ℕ)
    (a : Bool) {ψ : (A → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ j, x j ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) {ε : ℝ}
    (hε : 0 < ε) :
    letI e := fun j => bif a then (rectAmpStateEvolution μu μv lam α gu gv (k j)).2
      else (rectAmpStateEvolution μu μv lam α gu gv (k j)).1
    letI Cv := Matrix.of fun j j' => bif a then
      (rectAmpCovariance μu μv lam α gu gv (k j) (k j')).2
      else (rectAmpCovariance μu μv lam α gu gv (k j) (k j')).1
    Tendsto (fun N => ((Measure.pi fun i : ι N ⊕ κ N =>
        rectAmpBlockLaw μu μv (Sum.isRight i)).prod (stdGaussian (EuclideanSpace ℝ
          ((ι N ⊕ κ N) × (ι N ⊕ κ N))))).real
      {p | ε ≤ |(Fintype.card (ι N ⊕ κ N) : ℝ)⁻¹ * ∑ i, (if (p.1 i).1 = a then
          ψ (fun j => rectAmpChainField 𝐫[ι N, κ N] lam gu gv gu' gv' (xor a (k j).bodd) p.1 p.2
            (k j) i, (p.1 i).2) else 0) -
        (bif a then α else 1) / (1 + α) * ∫ q, ψ (fun j => (e j).1 * q.1 + q.2 j, q.1)
          ∂(bif a then μv else μu).prod (multivariateGaussian 0 Cv)|}) atTop (𝓝 0) := by
  obtain ⟨σc, hσc⟩ : ∃ σc : Bool × ℝ → ℝ, σc = fun s => max (-|R|) (min |R| s.2) := ⟨_, rfl⟩
  have hσm : Measurable σc := by
    rw [hσc]
    fun_prop
  have hσR (s : Bool × ℝ) : |σc s| ≤ |R| := by
    rw [hσc]
    exact abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self (abs_nonneg R)) (min_le_left _ _)⟩
  have hsym := tendsto_measureReal_rectAmpSymmetric (μu := μu) (μv := μv) (R := R) (lam := lam)
    (gu' := gu') (gv' := gv') hα hn hmn hu hv hσm hσR (A := A)
    (fun j => 2 * k j + (xor a (k j).bodd).toNat - 1)
    (ψ := fun q => if q.2.1 = a then ψ (q.1, q.2.2) else 0)
    (Measurable.ite (measurable_snd.fst (measurableSet_singleton a))
      (hψm.comp (by fun_prop)) measurable_const) hC
    (fun x v => by
      split_ifs
      exacts [hψC _ _, by rw [abs_zero]; positivity])
    (Lψ := Lψ) (fun x x' v => by
      split_ifs
      exacts [hψL _ _ _, by rw [sub_self, abs_zero]; positivity]) hε
  have := isProbabilityMeasure_rectAmpBlockLaw μu μv
  have hblock (j : Bool) : ∀ᵐ s ∂rectAmpBlockLaw μu μv j, |s.2| ≤ R :=
    (ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)).2
      (by cases j <;> assumption)
  have hclamp (s : Bool × ℝ) (hs : |s.2| ≤ R) : σc s = s.2 := by
    have h := abs_le.1 (hs.trans (le_abs_self R))
    rw [hσc]
    dsimp only
    rw [min_eq_right h.2, max_eq_right h.1]
  have hae : σc =ᵐ[ν̄] Prod.snd := (ae_finsetSum_measure_iff.2 fun j _ =>
    Measure.ae_smul_measure (hblock j) _).mono hclamp
  have hSE (j : A) := ampStateEvolution_joint (lam := lam) hα.le hμu hμv hu hv
    (xor a (k j).bodd) (k j)
  simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at hSE
  simp only [ampStateEvolutionAt_congr_ae _ _ _ _ _ hae,
    ampCovarianceAt_congr_ae _ _ _ _ _ hae, hSE, ampCovariance_joint hα.le hμu hμv hu hv] at hsym
  rw [integral_rectAmp_test (μu := μu) (μv := μv) hα.le hμu hμv a hae (fun j =>
    (bif a then (rectAmpStateEvolution μu μv lam α gu gv (k j)).2
      else (rectAmpStateEvolution μu μv lam α gu gv (k j)).1).1) _ hψm hψC] at hsym
  refine hsym.congr fun N => measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [ae_forall_abs_signal_le (ν := fun j => rectAmpBlockLaw μu μv j)
    (σ := Prod.snd) (b := Sum.isRight (α := ι N) (β := κ N)) hblock] with p hp
  have hσp (i : ι N ⊕ κ N) : σc (p.1 i) = (p.1 i).2 := hclamp _ (hp i)
  simp only [hσp, rectAmp_denoiser_rescale hα.le]

/-- State evolution for the averages over one block `a` of the rectangular model. -/
private theorem tendsto_measureReal_rectAmp_block (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)]
    [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpSideDenoiser gu gu' B L M)
    (hv : IsAmpSideDenoiser gv gv' B L M) {A : Type*} [Fintype A] [DecidableEq A] (k : A → ℕ)
    (a : Bool) {δ : ℕ → Type*} [∀ N, Fintype (δ N)]
    (hd : ∀ N, Fintype.card (δ N) = bif a then Fintype.card (κ N) else Fintype.card (ι N))
    (e : ∀ N, δ N → ι N ⊕ κ N)
    (hsum : ∀ N (F : ι N ⊕ κ N → ℝ),
      (∑ i, if Sum.isRight i = a then F i else 0) = ∑ j, F (e N j))
    {w : ∀ N, ((ι N → ℝ) × (κ N → ℝ)) ×
      EuclideanSpace ℝ (ι N × κ N) → A → δ N → ℝ}
    {s : ∀ N, ((ι N → ℝ) × (κ N → ℝ)) ×
      EuclideanSpace ℝ (ι N × κ N) → δ N → ℝ}
    (hw : ∀ N, Measurable (w N)) (hs : ∀ N, Measurable (s N))
    (hws : ∀ᶠ N in atTop, ∀ (y : ι N ⊕ κ N → Bool × ℝ)
      (G : EuclideanSpace ℝ ((ι N ⊕ κ N) × (ι N ⊕ κ N))),
      (∀ i, (y i).1 = Sum.isRight i) → ∀ i,
      (∀ j, rectAmpChainField 𝐫[ι N, κ N] lam gu gv gu' gv' (xor a (k j).bodd) y G (k j) (e N i) =
          w N (rectAmpData (y, G)) j i) ∧ (y (e N i)).2 = s N (rectAmpData (y, G)) i)
    {ψ : (A → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ j, x j ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) {ε : ℝ}
    (hε : 0 < ε) :
    letI e' := fun j => bif a then (rectAmpStateEvolution μu μv lam α gu gv (k j)).2
      else (rectAmpStateEvolution μu μv lam α gu gv (k j)).1
    letI Cv := Matrix.of fun j j' => bif a then
      (rectAmpCovariance μu μv lam α gu gv (k j) (k j')).2
      else (rectAmpCovariance μu μv lam α gu gv (k j) (k j')).1
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μu).prod
        (Measure.pi fun _ : κ N => μv)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (δ N) : ℝ)⁻¹ * ∑ i, ψ (fun j => w N p j i, s N p i) -
        ∫ q, ψ (fun j => (e' j).1 * q.1 + q.2 j, q.1)
          ∂(bif a then μv else μu).prod (multivariateGaussian 0 Cv)|}) atTop (𝓝 0) := by
  set e' := fun j => bif a then (rectAmpStateEvolution μu μv lam α gu gv (k j)).2
    else (rectAmpStateEvolution μu μv lam α gu gv (k j)).1
  set Cv := Matrix.of fun j j' => bif a then
    (rectAmpCovariance μu μv lam α gu gv (k j) (k j')).2
    else (rectAmpCovariance μu μv lam α gu gv (k j) (k j')).1
  set I := ∫ q, ψ (fun j => (e' j).1 * q.1 + q.2 j, q.1)
    ∂(bif a then μv else μu).prod (multivariateGaussian 0 Cv) with hI
  set ca : ℝ := (bif a then α else 1) / (1 + α) with hca
  have hca0 : 0 < ca := by
    rw [hca]
    cases a <;> simp only [Bool.cond_false, Bool.cond_true] <;> positivity
  have hsym := tendsto_measureReal_rectAmpChainField (lam := lam) (gu' := gu') (gv' := gv') hα hn
    hmn hμu hμv hu hv k a hψm hC hψC hψL (ε := ca * ε / 2) (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hsym
  have hρ := tendsto_block_ratio hα (hn.eventually_gt_atTop 0) hmn a
  have hgap := eventually_le_sub_abs_mul (by simpa only [← hd, ← hca] using hρ) hca0 hε |I|
  filter_upwards [hgap, hws] with N hN hwsN
  have hmeas := measurableSet_le_abs_average (hw N) (hs N) hψm I ε
  rw [← (measurePreserving_rectAmpData μu μv).measureReal_preimage hmeas.nullMeasurableSet]
  have := isProbabilityMeasure_rectAmpBlockLaw μu μv
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_block_label (μu := μu) (μv := μv)] with p hp' hmem
  have hsame := hwsN p.1 p.2 hp'
  have hsumψ : (∑ i, if (p.1 i).1 = a then
        ψ (fun j => rectAmpChainField 𝐫[ι N, κ N] lam gu gv gu' gv' (xor a (k j).bodd) p.1 p.2
          (k j) i, (p.1 i).2) else 0) =
      ∑ i, ψ (fun j => w N (rectAmpData p) j i, s N (rectAmpData p) i) := by
    refine (Finset.sum_congr rfl fun i _ => by rw [hp']).trans ((hsum N fun i => ψ
      (fun j => rectAmpChainField 𝐫[ι N, κ N] lam gu gv gu' gv' (xor a (k j).bodd) p.1 p.2
        (k j) i, (p.1 i).2)).trans ?_)
    exact Finset.sum_congr rfl fun i _ =>
      congrArg ψ (Prod.ext (funext fun j => (hsame i).1 j) (hsame i).2)
  have hd0 : (Fintype.card (δ N) : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_div, zero_mul, zero_sub] at hN
    exact (hN.trans (neg_nonpos.2 (by positivity))).not_gt (by positivity)
  have hmain := le_abs_mul_sub_mul (c := ca) (I := I) (by positivity) hmem hN
  have havg : (Fintype.card (ι N ⊕ κ N) : ℝ)⁻¹ *
        ∑ i, ψ (fun j => w N (rectAmpData p) j i, s N (rectAmpData p) i) =
      (Fintype.card (δ N) : ℝ) / (Fintype.card (ι N) + Fintype.card (κ N) : ℕ) *
        ((Fintype.card (δ N) : ℝ)⁻¹ *
          ∑ i, ψ (fun j => w N (rectAmpData p) j i, s N (rectAmpData p) i)) := by
    rw [Fintype.card_sum]
    field_simp
  rw [← havg, ← hsumψ] at hmain
  exact hmain

/-- **Joint state evolution** for the iterates `u^{k j}` of approximate message passing with a
spiked rectangular Gaussian matrix: when `m / n → α > 0`, the empirical average of a test function
of the iterates at finitely many steps and of the signal `u*` converges in probability to its
expectation under `μu_{k j} u* + Z_j`, where `Z` is a centered Gaussian vector with the state
evolution covariances. -/
theorem tendsto_measureReal_rectAmpField_fst_joint (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)]
    [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpSideDenoiser gu gu' B L M)
    (hv : IsAmpSideDenoiser gv gv' B L M) {A : Type*} [Fintype A] [DecidableEq A] (k : A → ℕ)
    {ψ : (A → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ j, x j ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μu).prod
        (Measure.pi fun _ : κ N => μv)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (ι N) : ℝ)⁻¹ *
          ∑ i, ψ (fun j => (rectAmpField lam gu gv gu' gv' p.1.1 p.1.2
          (fun i j => p.2 (i, j)) (k j)).1 i, p.1.1 i) -
        ∫ q, ψ (fun j => (rectAmpStateEvolution μu μv lam α gu gv (k j)).1.1 * q.1 + q.2 j, q.1)
          ∂μu.prod (multivariateGaussian 0 (Matrix.of fun j j' =>
            (rectAmpCovariance μu μv lam α gu gv (k j) (k j')).1))|}) atTop (𝓝 0) := by
  have hu' := hu.measurable_deriv
  have hv' := hv.measurable_deriv
  refine tendsto_measureReal_rectAmp_block (a := false) (δ := ι) (gu' := gu') (gv' := gv') hα hn hmn
    hμu hμv hu hv k (fun _ => rfl) (fun _ => Sum.inl)
    (fun N F => by simp [Fintype.sum_sum_type])
    (w := fun N p j => (rectAmpField lam gu gv gu' gv' p.1.1 p.1.2 (fun i j => p.2 (i, j)) (k j)).1)
    (s := fun _ p => p.1.1) (fun N => ?_) (fun _ => by fun_prop) ?_ hψm hC hψC hψL hε
  · exact Measurable.of_eval fun j => (measurable_rectAmpField hu.measurable hv.measurable hu' hv'
      (by fun_prop) (by fun_prop)
      (Measurable.of_eval fun i => Measurable.of_eval fun j => by fun_prop) (k j)).fst
  · filter_upwards [hn.eventually_gt_atTop 0] with N hN y G hy i
    refine ⟨fun j => ?_, rfl⟩
    exact (rectAmpChainField_eq (c := xor false (k j).bodd) (lam := lam) (gu := gu) (gv := gv)
      (gu' := gu') (gv' := gv') (G := G) (by simpa using hN) hy (k j)).1 (by simp) i

/-- **Joint state evolution** for the iterates `v^{k j}` of approximate message passing with a
spiked rectangular Gaussian matrix: when `m / n → α > 0`, the empirical average of a test function
of the iterates at finitely many steps and of the signal `v*` converges in probability to its
expectation under `μv_{k j} v* + Z_j`, where `Z` is a centered Gaussian vector with the state
evolution covariances. -/
theorem tendsto_measureReal_rectAmpField_snd_joint (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)]
    [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpSideDenoiser gu gu' B L M)
    (hv : IsAmpSideDenoiser gv gv' B L M) {A : Type*} [Fintype A] [DecidableEq A] (k : A → ℕ)
    {ψ : (A → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ j, x j ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μu).prod
        (Measure.pi fun _ : κ N => μv)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ i, ψ (fun j => (rectAmpField lam gu gv gu' gv' p.1.1 p.1.2
          (fun i j => p.2 (i, j)) (k j)).2 i, p.1.2 i) -
        ∫ q, ψ (fun j => (rectAmpStateEvolution μu μv lam α gu gv (k j)).2.1 * q.1 + q.2 j, q.1)
          ∂μv.prod (multivariateGaussian 0 (Matrix.of fun j j' =>
            (rectAmpCovariance μu μv lam α gu gv (k j) (k j')).2))|}) atTop (𝓝 0) := by
  have hu' := hu.measurable_deriv
  have hv' := hv.measurable_deriv
  refine tendsto_measureReal_rectAmp_block (a := true) (δ := κ) (gu' := gu') (gv' := gv') hα hn hmn
    hμu hμv hu hv k (fun _ => rfl) (fun _ => Sum.inr)
    (fun N F => by simp [Fintype.sum_sum_type])
    (w := fun N p j => (rectAmpField lam gu gv gu' gv' p.1.1 p.1.2 (fun i j => p.2 (i, j)) (k j)).2)
    (s := fun _ p => p.1.2) (fun N => ?_) (fun _ => by fun_prop) ?_ hψm hC hψC hψL hε
  · exact Measurable.of_eval fun j => (measurable_rectAmpField hu.measurable hv.measurable hu' hv'
      (by fun_prop) (by fun_prop)
      (Measurable.of_eval fun i => Measurable.of_eval fun j => by fun_prop) (k j)).snd
  · filter_upwards [hn.eventually_gt_atTop 0] with N hN y G hy i
    refine ⟨fun j => ?_, rfl⟩
    exact (rectAmpChainField_eq (c := xor true (k j).bodd) (lam := lam) (gu := gu) (gv := gv)
      (gu' := gu') (gv' := gv') (G := G) (by simpa using hN) hy (k j)).2 (by simp) i

/-- A pseudo-Lipschitz function of one variable, read as a function of a one point family. -/
theorem pseudoLipschitz_unit {ψ : ℝ × ℝ → ℝ} {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + |x| + |x'|) * |x - x'|)
    (x x' : Unit → ℝ) (v : ℝ) :
    |ψ (x (), v) - ψ (x' (), v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖ := by
  have h (y : Unit → ℝ) : |y ()| ≤ ‖y‖ := norm_le_pi_norm y ()
  refine (hψL _ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ Lψ.coe_nonneg)
    (h (x - x')) (abs_nonneg _) (by positivity))
  exact add_le_add (add_le_add le_rfl (h x)) (h x')

/-- **State evolution** for the iterate `u^k` of approximate message passing with a spiked
rectangular Gaussian matrix: when `m / n → α > 0`, the empirical average of a test function of
`u^k` and the signal `u*` converges in probability to its expectation under
`μu_k u* + τu_k Z`. -/
theorem tendsto_measureReal_rectAmpField_fst (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)]
    [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpSideDenoiser gu gu' B L M)
    (hv : IsAmpSideDenoiser gv gv' B L M) (k : ℕ) {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ}
    (hC : 0 ≤ Cψ) (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + x ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + |x| + |x'|) * |x - x'|)
    {ε : ℝ} (hε : 0 < ε) :
    letI e := (rectAmpStateEvolution μu μv lam α gu gv k).1
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μu).prod
        (Measure.pi fun _ : κ N => μv)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (ι N) : ℝ)⁻¹ *
          ∑ i, ψ ((rectAmpField lam gu gv gu' gv' p.1.1 p.1.2
          (fun i j => p.2 (i, j)) k).1 i, p.1.1 i) -
        ∫ q, ψ (e.1 * q.1 + e.2 * q.2, q.1) ∂μu.prod (gaussianReal 0 1)|}) atTop (𝓝 0) := by
  set e := (rectAmpStateEvolution μu μv lam α gu gv k).1
  have h := tendsto_measureReal_rectAmpField_fst_joint (μu := μu) (μv := μv) (lam := lam)
    (gu' := gu') (gv' := gv') hα hn hmn hμu hμv hu hv (A := Unit) (fun _ => k)
    (ψ := fun p => ψ (p.1 (), p.2)) (hψm.comp (by fun_prop)) hC
    (fun x v => by simpa using hψC (x ()) v) (pseudoLipschitz_unit hψL) hε
  have hS : (Matrix.of fun _ _ : Unit => (rectAmpCovariance μu μv lam α gu gv k k).1) =
      Matrix.of fun _ _ : Unit => e.2 ^ 2 := by
    rw [rectAmpCovariance_self μu μv lam α gu gv hα.le hu.measurable hv.measurable]
  rw [hS, integral_prod_multivariateGaussian_const_sq μu e.2
    (F := fun q => ψ (e.1 * q.1 + q.2 (), q.1)) (hψm.comp (by fun_prop))] at h
  exact h

/-- **State evolution** for the iterate `v^k` of approximate message passing with a spiked
rectangular Gaussian matrix: when `m / n → α > 0`, the empirical average of a test function of
`v^k` and the signal `v*` converges in probability to its expectation under
`μv_k v* + τv_k Z`. -/
theorem tendsto_measureReal_rectAmpField_snd (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)]
    [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpSideDenoiser gu gu' B L M)
    (hv : IsAmpSideDenoiser gv gv' B L M) (k : ℕ) {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ}
    (hC : 0 ≤ Cψ) (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + x ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + |x| + |x'|) * |x - x'|)
    {ε : ℝ} (hε : 0 < ε) :
    letI e := (rectAmpStateEvolution μu μv lam α gu gv k).2
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μu).prod
        (Measure.pi fun _ : κ N => μv)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ i, ψ ((rectAmpField lam gu gv gu' gv' p.1.1 p.1.2
          (fun i j => p.2 (i, j)) k).2 i, p.1.2 i) -
        ∫ q, ψ (e.1 * q.1 + e.2 * q.2, q.1) ∂μv.prod (gaussianReal 0 1)|}) atTop (𝓝 0) := by
  set e := (rectAmpStateEvolution μu μv lam α gu gv k).2
  have h := tendsto_measureReal_rectAmpField_snd_joint (μu := μu) (μv := μv) (lam := lam)
    (gu' := gu') (gv' := gv') hα hn hmn hμu hμv hu hv (A := Unit) (fun _ => k)
    (ψ := fun p => ψ (p.1 (), p.2)) (hψm.comp (by fun_prop)) hC
    (fun x v => by simpa using hψC (x ()) v) (pseudoLipschitz_unit hψL) hε
  have hS : (Matrix.of fun _ _ : Unit => (rectAmpCovariance μu μv lam α gu gv k k).2) =
      Matrix.of fun _ _ : Unit => e.2 ^ 2 := by
    rw [rectAmpCovariance_self μu μv lam α gu gv hα.le hu.measurable hv.measurable]
  rw [hS, integral_prod_multivariateGaussian_const_sq μv e.2
    (F := fun q => ψ (e.1 * q.1 + q.2 (), q.1)) (hψm.comp (by fun_prop))] at h
  exact h

end Limit

end ProbabilityTheory
