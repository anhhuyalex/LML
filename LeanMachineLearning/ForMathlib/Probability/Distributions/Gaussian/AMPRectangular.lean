/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MixtureProd
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPRectangularChain
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.AMPStateEvolution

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

## References

* L. Zdeborová and F. Krzakala, *Statistical physics of inference*, equations (12.87)-(12.100).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped RealInnerProductSpace NNReal

namespace ProbabilityTheory

/-! ### State evolution -/

section Limit

variable {μu μv : Measure ℝ} [IsProbabilityMeasure μu] [IsProbabilityMeasure μv]
  {lam α R : ℝ} {gu gv gu' gv' : ℕ → ℝ → ℝ} {B L M : ℕ → ℝ≥0}

local notation "ν̄" => ∑ a : Bool,
  (bif a then Real.toNNReal (α / (1 + α)) else Real.toNNReal (1 / (1 + α))) •
    rectAmpBlockLaw μu μv a

local notation "𝐫[" n ", " m "]" =>
  (Fintype.card (n ⊕ m) : ℝ) / Fintype.card n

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
        (√lam * ∫ q, q.1 * gu k ((rectAmpStateEvolution μu μv lam α gu gv k).1.1 * q.1 +
            (rectAmpStateEvolution μu μv lam α gu gv k).1.2 * q.2) ∂μu.prod (gaussianReal 0 1),
          √(∫ q, gu k ((rectAmpStateEvolution μu μv lam α gu gv k).1.1 * q.1 +
            (rectAmpStateEvolution μu μv lam α gu gv k).1.2 * q.2) ^ 2
              ∂μu.prod (gaussianReal 0 1)))
      else
        (√lam * α * ∫ q, q.1 * gv k ((rectAmpStateEvolution μu μv lam α gu gv k).2.1 * q.1 +
            (rectAmpStateEvolution μu μv lam α gu gv k).2.2 * q.2) ∂μv.prod (gaussianReal 0 1),
          √(α * ∫ q, gv k ((rectAmpStateEvolution μu μv lam α gu gv k).2.1 * q.1 +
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
    {γ : Measure Z} [IsProbabilityMeasure γ] {Φ : ℝ × Z → ℝ} (hΦm : Measurable Φ) {C : ℝ}
    (hΦC : ∀ p, |Φ p| ≤ C) :
    ∫ q, (if q.1.1 = a then Φ (q.1.2, q.2) else 0) ∂(ν̄).prod γ =
      (bif a then α else 1) / (1 + α) * ∫ q, Φ q ∂(bif a then μv else μu).prod γ := by
  have hm : Measurable fun q : (Bool × ℝ) × Z => if q.1.1 = a then Φ (q.1.2, q.2) else 0 :=
    Measurable.ite (measurable_fst.fst (measurableSet_singleton a))
      (hΦm.comp (by fun_prop)) measurable_const
  rw [integral_mixture_prod hα hm]
  · cases a <;> simp
  · intro a'
    have : IsProbabilityMeasure (bif a' then μv else μu) := by cases a' <;> assumption
    refine Integrable.of_bound (hm.comp (by fun_prop)).aestronglyMeasurable C
      (ae_of_all _ fun q => ?_)
    split_ifs
    exacts [hΦC _, by simpa using (abs_nonneg _).trans (hΦC (q.1, q.2))]

omit [IsProbabilityMeasure μu] [IsProbabilityMeasure μv] in
/-- A product of two chain denoisers active on the block `b` is supported on that block. -/
private theorem chainDenoiser_mul {c c' b : Bool} {k l : ℕ} (hk : xor c k.bodd = b)
    (hl : xor c' l.bodd = b) (s : Bool × ℝ) (x y : ℝ) :
    √(1 + α) * rectAmpChainDenoiser gu gv c k s x *
        (√(1 + α) * rectAmpChainDenoiser gu gv c' l s y) =
      if s.1 = b then √(1 + α) * √(1 + α) *
        ((bif b then gv k x else gu k x) * (bif b then gv l y else gu l y)) else 0 := by
  rw [hk, hl]
  split_ifs with h
  · rw [h]
    ring
  · simp

/-- The integral of one step of the covariance recursion, evaluated on the active block. -/
private theorem covariance_recursion (hα : 0 ≤ α) (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) {c c' a : Bool} {k l : ℕ} (hk : xor c k.bodd = !a)
    (hl : xor c' l.bodd = !a) (m m' : ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    ∫ q, √(1 + α) * rectAmpChainDenoiser gu gv c k q.1 (m * q.1.2 + q.2 0) *
        (√(1 + α) * rectAmpChainDenoiser gu gv c' l q.1 (m' * q.1.2 + q.2 1))
        ∂(ν̄).prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S) =
      bif a then ∫ q, gu k (m * q.1 + q.2 0) * gu l (m' * q.1 + q.2 1)
        ∂μu.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S)
      else α * ∫ q, gv k (m * q.1 + q.2 0) * gv l (m' * q.1 + q.2 1)
        ∂μv.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S) := by
  have h1 : (0 : ℝ) < 1 + α := by positivity
  have hs := Real.mul_self_sqrt h1.le
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S
  set Φ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q =>
    (bif !a then gv k (m * q.1 + q.2 0) else gu k (m * q.1 + q.2 0)) *
      (bif !a then gv l (m' * q.1 + q.2 1) else gu l (m' * q.1 + q.2 1)) with hΦ
  have hg (b : Bool) (j : ℕ) : Measurable fun x => bif b then gv j x else gu j x := by
    cases b
    exacts [hu.measurable j, hv.measurable j]
  have hgb (b : Bool) (j : ℕ) (x : ℝ) : |bif b then gv j x else gu j x| ≤ B j := by
    cases b
    exacts [hu.abs_le j x, hv.abs_le j x]
  have hΦm : Measurable Φ := ((hg _ k).comp (by fun_prop)).mul ((hg _ l).comp (by fun_prop))
  have hΦb (q) : |(1 + α) * Φ q| ≤ (1 + α) * (B k * B l) := by
    rw [abs_mul, abs_of_pos h1, hΦ, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hgb _ _ _) (hgb _ _ _) (abs_nonneg _) (B k).coe_nonneg) h1.le
  simp only [chainDenoiser_mul hk hl, hs]
  refine (integral_mixture_block (μu := μu) (μv := μv) (γ := γ) hα (!a)
    (Φ := fun q => (1 + α) * Φ q) (hΦm.const_mul _) hΦb).trans ?_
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
    (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) (c : Bool) (k : ℕ) :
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
    have hFb (p) : |F p| ≤ √(1 + α) * B k := by
      rw [hF, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((isAmpDenoiser_rectAmpChain hu hv c p.1).abs_le k _)
        (Real.sqrt_nonneg _)
    have hmean := integral_mixture_prod (μu := μu) (μv := μv) hα (γ := gaussianReal 0 1)
      (F := fun p => p.1.2 * F p) ((by fun_prop : Measurable fun p : (Bool × ℝ) × ℝ =>
        p.1.2).mul hFm) fun a' => by
        have : IsProbabilityMeasure (bif a' then μv else μu) := by cases a' <;> assumption
        have hR' : ∀ᵐ x ∂(bif a' then μv else μu), |x| ≤ R := by cases a' <;> assumption
        refine Integrable.of_bound ((measurable_fst.mul (hFm.comp
          (by fun_prop))).aestronglyMeasurable) (R * (√(1 + α) * B k)) ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hR'] with q hq
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hq (hFb _) (abs_nonneg _) ((abs_nonneg _).trans hq)
    have hsq := integral_mixture_prod (μu := μu) (μv := μv) hα (γ := gaussianReal 0 1)
      (F := fun p => F p ^ 2) (hFm.pow_const 2) fun a' => by
        have : IsProbabilityMeasure (bif a' then μv else μu) := by cases a' <;> assumption
        refine Integrable.of_bound (((hFm.comp (by fun_prop)).pow_const 2).aestronglyMeasurable)
          ((√(1 + α) * B k) ^ 2) (ae_of_all _ fun q => ?_)
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hFb _) 2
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
    (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) (k l : ℕ) (a : Bool) :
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
      refine (covariance_recursion hα hu hv (hb k) (hb l) _ _ _).trans ?_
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

/-- The scaled joint denoisers satisfy the hypotheses of state evolution. -/
private theorem isAmpParameters_joint (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 (1 + α))) :
    ∃ B' L' M' : ℕ → ℝ≥0, IsAmpParameters (lam * (1 + α)) (fun N => lam * r N)
      𝐅[gu, gv] 𝐅[gu', gv']
      (fun N τ s x => √(r N) * rectAmpDenoiser gu gv τ s x)
      (fun N τ s x => √(r N) * rectAmpDenoiser gu' gv' τ s x) B' L' M' :=
  have h (τ : ℕ) (s : Bool × ℝ) := isAmpDenoiser_rectAmpChain hu hv τ.bodd s
  IsAmpParameters.of_mul (hr.const_mul lam) hr.sqrt
    (B := fun τ => B (τ / 2)) (L := fun τ => L (τ / 2)) (M := fun τ => M (τ / 2))
    (fun τ => measurable_rectAmpChainDenoiser hu.measurable hv.measurable τ.bodd (τ / 2))
    (fun τ s => (h τ s).abs_le (τ / 2)) (fun τ s => (h τ s).hasDerivAt (τ / 2))
    (fun τ s => (h τ s).abs_deriv_le (τ / 2)) fun τ s => (h τ s).lipschitzWith_deriv (τ / 2)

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

/-- State evolution for the symmetric iteration of the chains that are active on the block `a` at
the steps `k j`, for test functions supported on that block. -/
private theorem tendsto_measureReal_rectAmpChainField (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)]
    [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) {A : Type*} [Fintype A] [DecidableEq A] (k : A → ℕ)
    (a : Bool) {ψ : (A → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C)
    {Lψ : ℝ≥0} (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ} (hε : 0 < ε) :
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
  obtain ⟨B', L', M', hp⟩ := isAmpParameters_joint (lam := lam) hu hv hr
  have := isProbabilityMeasure_rectAmpBlockLaw μu μv
  have hsym := tendsto_measureReal_ampDelayField_goeAction_joint
    (ν := fun a => rectAmpBlockLaw μu μv a) (σ := Prod.snd)
    (R := R) (J := Bool) (ι := fun N => ι N ⊕ κ N) (b := fun _ => Sum.isRight)
    (c := fun j => bif j then Real.toNNReal (α / (1 + α)) else Real.toNNReal (1 / (1 + α)))
    rectAmpDelay measurable_snd (fun j => (ae_map_iff (by fun_prop)
      (measurableSet_le (by fun_prop) measurable_const)).2 (by cases j <;> assumption))
    (fun j => by
      simp only [Fintype.card_subtype_isRight]
      cases j
      exacts [hn, hm])
    (tendsto_card_block_ratio hα hnpos hmn) hp (A := A)
    (fun j => 2 * k j + (xor a (k j).bodd).toNat - 1)
    (ψ := fun q => if q.2.1 = a then ψ (q.1, q.2.2) else 0)
    (Measurable.ite (measurable_snd.fst (measurableSet_singleton a))
      (hψm.comp (by fun_prop)) measurable_const) (C := C)
    (fun q => by
      split_ifs
      exacts [hψC _, by simpa using (abs_nonneg _).trans (hψC (q.1, 0))])
    (Lψ := Lψ) (fun v => by
      dsimp only
      split_ifs
      exacts [hψL _, LipschitzWith.const' _]) hε
  have hSE (j : A) := ampStateEvolution_joint (lam := lam) hα.le hμu hμv hu hv
    (xor a (k j).bodd) (k j)
  simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at hSE
  simp only [hSE, ampCovariance_joint hα.le hμu hμv hu hv] at hsym
  rw [integral_mixture_block (μu := μu) (μv := μv) hα.le a
    (Φ := fun p : ℝ × EuclideanSpace ℝ A => ψ (fun j =>
      (bif a then (rectAmpStateEvolution μu μv lam α gu gv (k j)).2
        else (rectAmpStateEvolution μu μv lam α gu gv (k j)).1).1 * p.1 + p.2 j, p.1))
    (hψm.comp (by fun_prop)) (fun p => hψC _)] at hsym
  exact hsym

/-- State evolution for the averages over one block `a` of the rectangular model. -/
private theorem tendsto_measureReal_rectAmp_block (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)]
    [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) {A : Type*} [Fintype A] [DecidableEq A] (k : A → ℕ)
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
    {ψ : (A → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ} (hε : 0 < ε) :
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
    hmn hμu hμv hu hv k a hψm hψC hψL (ε := ca * ε / 2) (by positivity)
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
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) {A : Type*} [Fintype A] [DecidableEq A] (k : A → ℕ)
    {ψ : (A → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μu).prod
        (Measure.pi fun _ : κ N => μv)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (ι N) : ℝ)⁻¹ *
          ∑ i, ψ (fun j => (rectAmpField lam gu gv gu' gv' p.1.1 p.1.2
          (fun i j => p.2 (i, j)) (k j)).1 i, p.1.1 i) -
        ∫ q, ψ (fun j => (rectAmpStateEvolution μu μv lam α gu gv (k j)).1.1 * q.1 + q.2 j, q.1)
          ∂μu.prod (multivariateGaussian 0 (Matrix.of fun j j' =>
            (rectAmpCovariance μu μv lam α gu gv (k j) (k j')).1))|}) atTop (𝓝 0) := by
  have hu' (k) : Measurable (gu' k) := (hu.lipschitzWith_deriv k).continuous.measurable
  have hv' (k) : Measurable (gv' k) := (hv.lipschitzWith_deriv k).continuous.measurable
  refine tendsto_measureReal_rectAmp_block (a := false) (δ := ι) (gu' := gu') (gv' := gv') hα hn hmn
    hμu hμv hu hv k (fun _ => rfl) (fun _ => Sum.inl)
    (fun N F => by simp [Fintype.sum_sum_type])
    (w := fun N p j => (rectAmpField lam gu gv gu' gv' p.1.1 p.1.2 (fun i j => p.2 (i, j)) (k j)).1)
    (s := fun _ p => p.1.1) (fun N => ?_) (fun _ => by fun_prop) ?_ hψm hψC hψL hε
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
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) {A : Type*} [Fintype A] [DecidableEq A] (k : A → ℕ)
    {ψ : (A → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ} (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0}
    (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μu).prod
        (Measure.pi fun _ : κ N => μv)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ i, ψ (fun j => (rectAmpField lam gu gv gu' gv' p.1.1 p.1.2
          (fun i j => p.2 (i, j)) (k j)).2 i, p.1.2 i) -
        ∫ q, ψ (fun j => (rectAmpStateEvolution μu μv lam α gu gv (k j)).2.1 * q.1 + q.2 j, q.1)
          ∂μv.prod (multivariateGaussian 0 (Matrix.of fun j j' =>
            (rectAmpCovariance μu μv lam α gu gv (k j) (k j')).2))|}) atTop (𝓝 0) := by
  have hu' (k) : Measurable (gu' k) := (hu.lipschitzWith_deriv k).continuous.measurable
  have hv' (k) : Measurable (gv' k) := (hv.lipschitzWith_deriv k).continuous.measurable
  refine tendsto_measureReal_rectAmp_block (a := true) (δ := κ) (gu' := gu') (gv' := gv') hα hn hmn
    hμu hμv hu hv k (fun _ => rfl) (fun _ => Sum.inr)
    (fun N F => by simp [Fintype.sum_sum_type])
    (w := fun N p j => (rectAmpField lam gu gv gu' gv' p.1.1 p.1.2 (fun i j => p.2 (i, j)) (k j)).2)
    (s := fun _ p => p.1.2) (fun N => ?_) (fun _ => by fun_prop) ?_ hψm hψC hψL hε
  · exact Measurable.of_eval fun j => (measurable_rectAmpField hu.measurable hv.measurable hu' hv'
      (by fun_prop) (by fun_prop)
      (Measurable.of_eval fun i => Measurable.of_eval fun j => by fun_prop) (k j)).snd
  · filter_upwards [hn.eventually_gt_atTop 0] with N hN y G hy i
    refine ⟨fun j => ?_, rfl⟩
    exact (rectAmpChainField_eq (c := xor true (k j).bodd) (lam := lam) (gu := gu) (gv := gv)
      (gu' := gu') (gv' := gv') (G := G) (by simpa using hN) hy (k j)).2 (by simp) i

/-- **State evolution** for the iterate `u^k` of approximate message passing with a spiked
rectangular Gaussian matrix: when `m / n → α > 0`, the empirical average of a test function of
`u^k` and the signal `u*` converges in probability to its expectation under
`μu_k u* + τu_k Z`. -/
theorem tendsto_measureReal_rectAmpField_fst (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)]
    [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) (k : ℕ) {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ}
    (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0} (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v))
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
    (ψ := fun p => ψ (p.1 (), p.2)) (hψm.comp (by fun_prop)) (fun p => hψC _)
    (fun v => ((hψL v).comp (LipschitzWith.eval ())).weaken (mul_one _).le) hε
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
    (hμu : ∀ᵐ x ∂μu, |x| ≤ R) (hμv : ∀ᵐ x ∂μv, |x| ≤ R) (hu : IsAmpDenoiser gu gu' B L M)
    (hv : IsAmpDenoiser gv gv' B L M) (k : ℕ) {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {C : ℝ}
    (hψC : ∀ p, |ψ p| ≤ C) {Lψ : ℝ≥0} (hψL : ∀ v, LipschitzWith Lψ fun t => ψ (t, v))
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
    (ψ := fun p => ψ (p.1 (), p.2)) (hψm.comp (by fun_prop)) (fun p => hψC _)
    (fun v => ((hψL v).comp (LipschitzWith.eval ())).weaken (mul_one _).le) hε
  have hS : (Matrix.of fun _ _ : Unit => (rectAmpCovariance μu μv lam α gu gv k k).2) =
      Matrix.of fun _ _ : Unit => e.2 ^ 2 := by
    rw [rectAmpCovariance_self μu μv lam α gu gv hα.le hu.measurable hv.measurable]
  rw [hS, integral_prod_multivariateGaussian_const_sq μv e.2
    (F := fun q => ψ (e.1 * q.1 + q.2 (), q.1)) (hψm.comp (by fun_prop))] at h
  exact h

end Limit

end ProbabilityTheory
