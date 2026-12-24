/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPIteration
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.GaussianGram
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# The state evolution recursions of approximate message passing

Each coordinate carries side information `s : S` with law `ν` and signal entry `σ s`. With
denoisers `f k s` of the whole history, the iterate at time `k + 1` behaves like
`μ_k σ(s) + Z_k`, where `(Z_0, Z_1, …)` is a centered Gaussian family: `μ_k` and the covariances
`E Z_a Z_b` are `ampMemMean` and `ampMemCov`. When the denoiser at time `k` reads only the iterate
at the time `p k`, the recursion reduces to the scalar one `ampStateEvolutionAt` with covariances
`ampCovarianceAt`; `ampStateEvolution` and `ampCovariance` are the case `p = Fin.last` of no
memory.

## Main results

* `ProbabilityTheory.ampMemMean_eq`, `ProbabilityTheory.ampMemCov_eq`: the recursion with memory.
* `ProbabilityTheory.posSemidef_ampMemCov`: the covariances form positive semidefinite matrices.
* `ProbabilityTheory.ampMemMean_ampAt`, `ProbabilityTheory.ampMemCov_ampAt`: with denoisers of
  one earlier iterate it is the scalar recursion.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace NNReal Matrix

namespace ProbabilityTheory

/-! ### Denoisers of one earlier iterate -/

section StateEvolution

variable (p : ∀ k : ℕ, Fin (k + 1)) {S : Type*} [MeasurableSpace S] (ν : Measure S) (σ : S → ℝ)
  (lam : ℝ) (f : ℕ → S → ℝ → ℝ)

/-- The state evolution recursion when the denoiser at time `k` reads the iterate at time `p k`:
the pair `(μ_k, τ_k)` such that the `k`-th iterate behaves like `μ_k σ(s) + τ_k Z`, where `s ~ ν`
is the side information of a coordinate, `σ s` its signal entry and `Z` a standard Gaussian. -/
def ampStateEvolutionAt : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 =>
    let c := ampStateEvolutionAt (p k)
    (√lam * ∫ q, σ q.1 * f k q.1 (c.1 * σ q.1 + c.2 * q.2) ∂(ν.prod (gaussianReal 0 1)),
      √(∫ q, f k q.1 (c.1 * σ q.1 + c.2 * q.2) ^ 2 ∂(ν.prod (gaussianReal 0 1))))
  termination_by k => k
  decreasing_by exact (p k).isLt

/-- `ampStateEvolution ν σ lam f` is the state evolution of the iteration without memory. -/
scoped macro:max "ampStateEvolution " ν:term:max ppSpace σ:term:max ppSpace lam:term:max ppSpace
    f:term:max : term =>
  `(ampStateEvolutionAt Fin.last $ν $σ $lam $f)

@[simp]
theorem ampStateEvolutionAt_zero : ampStateEvolutionAt p ν σ lam f 0 = (1, 0) := by
  rw [ampStateEvolutionAt]

/-- The recursion for the state evolution. -/
theorem ampStateEvolutionAt_succ (k : ℕ) :
    ampStateEvolutionAt p ν σ lam f (k + 1) =
      (√lam * ∫ q, σ q.1 * f k q.1 ((ampStateEvolutionAt p ν σ lam f (p k)).1 * σ q.1 +
          (ampStateEvolutionAt p ν σ lam f (p k)).2 * q.2) ∂(ν.prod (gaussianReal 0 1)),
        √(∫ q, f k q.1 ((ampStateEvolutionAt p ν σ lam f (p k)).1 * σ q.1 +
          (ampStateEvolutionAt p ν σ lam f (p k)).2 * q.2) ^ 2
            ∂(ν.prod (gaussianReal 0 1)))) := by
  rw [ampStateEvolutionAt]

/-- The covariance of the Gaussian parts of the iterates at two times when the denoiser at time
`k` reads the iterate at time `p k`: the iterates at the times `s` and `t` behave jointly like
`μ_s σ + Z_s` and `μ_t σ + Z_t` with `E Z_s Z_t` equal to this number. -/
def ampCovarianceAt : ℕ → ℕ → ℝ
  | s + 1, t + 1 =>
    ∫ q, f s q.1 ((ampStateEvolutionAt p ν σ lam f (p s)).1 * σ q.1 + q.2 0) *
        f t q.1 ((ampStateEvolutionAt p ν σ lam f (p t)).1 * σ q.1 + q.2 1)
      ∂ν.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        !![(ampStateEvolutionAt p ν σ lam f (p s)).2 ^ 2, ampCovarianceAt (p s) (p t);
          ampCovarianceAt (p s) (p t), (ampStateEvolutionAt p ν σ lam f (p t)).2 ^ 2])
  | _, _ => 0
  termination_by s t => s + t
  decreasing_by have := (p s).isLt; have := (p t).isLt; omega

/-- `ampCovariance ν σ lam f` are the state evolution covariances of the iteration without
memory. -/
scoped macro:max "ampCovariance " ν:term:max ppSpace σ:term:max ppSpace lam:term:max ppSpace
    f:term:max : term =>
  `(ampCovarianceAt Fin.last $ν $σ $lam $f)

@[simp]
theorem ampCovarianceAt_zero_left (t : ℕ) : ampCovarianceAt p ν σ lam f 0 t = 0 := by
  cases t <;> simp [ampCovarianceAt]

@[simp]
theorem ampCovarianceAt_zero_right (s : ℕ) : ampCovarianceAt p ν σ lam f s 0 = 0 := by
  cases s <;> simp [ampCovarianceAt]

/-- The recursion for the state evolution covariances. -/
theorem ampCovarianceAt_succ_succ (s t : ℕ) :
    ampCovarianceAt p ν σ lam f (s + 1) (t + 1) =
      ∫ q, f s q.1 ((ampStateEvolutionAt p ν σ lam f (p s)).1 * σ q.1 + q.2 0) *
          f t q.1 ((ampStateEvolutionAt p ν σ lam f (p t)).1 * σ q.1 + q.2 1)
        ∂ν.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          !![(ampStateEvolutionAt p ν σ lam f (p s)).2 ^ 2,
              ampCovarianceAt p ν σ lam f (p s) (p t);
            ampCovarianceAt p ν σ lam f (p s) (p t),
              (ampStateEvolutionAt p ν σ lam f (p t)).2 ^ 2]) := by
  rw [ampCovarianceAt]

/-- The state evolution depends on the signal only up to almost everywhere equality. -/
theorem ampStateEvolutionAt_congr_ae {σ' : S → ℝ} (h : σ =ᵐ[ν] σ') (k : ℕ) :
    ampStateEvolutionAt p ν σ lam f k = ampStateEvolutionAt p ν σ' lam f k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp only [ampStateEvolutionAt_zero]
    | succ k =>
      have hq : ∀ᵐ q ∂ν.prod (gaussianReal 0 1), σ q.1 = σ' q.1 :=
        Measure.quasiMeasurePreserving_fst.ae h
      rw [ampStateEvolutionAt_succ, ampStateEvolutionAt_succ, ih _ (p k).isLt]
      refine Prod.ext (congrArg (√lam * ·) (integral_congr_ae (hq.mono fun q hq => ?_)))
        (congrArg Real.sqrt (integral_congr_ae (hq.mono fun q hq => ?_)))
      all_goals simp only [hq]

/-- The state evolution covariances depend on the signal only up to almost everywhere
equality. -/
theorem ampCovarianceAt_congr_ae {σ' : S → ℝ} (h : σ =ᵐ[ν] σ') (s t : ℕ) :
    ampCovarianceAt p ν σ lam f s t = ampCovarianceAt p ν σ' lam f s t := by
  induction hn : s + t using Nat.strong_induction_on generalizing s t with
  | _ n ih =>
    cases s with
    | zero => simp only [ampCovarianceAt_zero_left]
    | succ s =>
      cases t with
      | zero => simp only [ampCovarianceAt_zero_right]
      | succ t =>
        have hs := (p s).isLt
        have ht := (p t).isLt
        rw [ampCovarianceAt_succ_succ, ampCovarianceAt_succ_succ,
          ampStateEvolutionAt_congr_ae p ν σ lam f h, ampStateEvolutionAt_congr_ae p ν σ lam f h,
          ih (p s + p t) (by omega) _ _ rfl]
        refine integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae h).mono fun q hq => ?_)
        simp only [hq]

/-- The variance of state evolution is the covariance of a time with itself. -/
theorem ampCovarianceAt_self {σ : S → ℝ} (hσ : Measurable σ) {f : ℕ → S → ℝ → ℝ}
    (hf : ∀ k, Measurable (Function.uncurry (f k))) (k : ℕ) :
    ampCovarianceAt p ν σ lam f k k = (ampStateEvolutionAt p ν σ lam f k).2 ^ 2 := by
  induction k using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      set τ := (ampStateEvolutionAt p ν σ lam f (p k)).2 with hτ
      have hS : !![τ ^ 2, τ ^ 2; τ ^ 2, τ ^ 2] = Matrix.of fun _ _ : Fin 2 => τ ^ 2 := by
        ext a b
        fin_cases a <;> fin_cases b <;> rfl
      set c := (ampStateEvolutionAt p ν σ lam f (p k)).1 with hc
      have hF : Measurable fun q : S × EuclideanSpace ℝ (Fin 2) =>
          f k q.1 (c * σ q.1 + q.2 0) * f k q.1 (c * σ q.1 + q.2 1) := by
        have h (a : Fin 2) : Measurable fun q : S × EuclideanSpace ℝ (Fin 2) =>
            f k q.1 (c * σ q.1 + q.2 a) :=
          (hf k).comp (measurable_fst.prodMk (by fun_prop :
            Measurable fun q : S × EuclideanSpace ℝ (Fin 2) => c * σ q.1 + q.2 a))
        exact (h 0).mul (h 1)
      rw [ampCovarianceAt_succ_succ, ih _ (p k).isLt, ← hτ, ← hc, hS,
        integral_prod_multivariateGaussian_const_sq ν τ hF, ampStateEvolutionAt_succ, ← hτ, ← hc,
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
      simp [sq]

end StateEvolution

/-! ### With memory -/

section Memory

variable {S : Type*} [MeasurableSpace S] (ν : Measure S) (σ : S → ℝ) (lam : ℝ)
  (f : ∀ k, S → (Fin k → ℝ) → ℝ)

/-- The law of the Gaussian parts of the first `k` iterates, for the covariances `C`. -/
local notation "γ[" C ", " k "]" =>
  multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (Matrix.of fun a b : Fin k => C a b)

/-- The means of state evolution for given covariances `C` of the Gaussian parts. -/
def ampMemMeanOf (C : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  √lam * ∫ p, σ p.1 * f k p.1 (fun j => ampMemMeanOf C j * σ p.1 + p.2 j) ∂ν.prod γ[C, k]
  termination_by k
  decreasing_by exact j.isLt

/-- The covariances `E Z_a Z_b` of state evolution with memory: the second moments of the denoised
iterates at the times `a` and `b`. -/
def ampMemCov (a b : ℕ) : ℝ :=
  let C : ℕ → ℕ → ℝ := fun x y => if _h : max x y < max a b then ampMemCov x y else 0
  ∫ p, f a p.1 (fun j => ampMemMeanOf ν σ lam f C j * σ p.1 +
        p.2 (Fin.castLE (le_max_left a b) j)) *
      f b p.1 (fun j => ampMemMeanOf ν σ lam f C j * σ p.1 +
        p.2 (Fin.castLE (le_max_right a b) j))
    ∂ν.prod γ[C, max a b]
  termination_by max a b

/-- `ampMemMean ν σ lam f k` is the mean `μ_k` of state evolution with memory. -/
scoped macro:max "ampMemMean " ν:term:max ppSpace σ:term:max ppSpace lam:term:max ppSpace
    f:term:max ppSpace k:term:max : term =>
  `(ampMemMeanOf $ν $σ $lam $f (ampMemCov $ν $σ $lam $f) $k)

variable {ν σ lam f}

theorem ampMemMeanOf_congr {C C' : ℕ → ℕ → ℝ} {k : ℕ} (h : ∀ x < k, ∀ y < k, C x y = C' x y) :
    ampMemMeanOf ν σ lam f C k = ampMemMeanOf ν σ lam f C' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hm (j : Fin k) : ampMemMeanOf ν σ lam f C j = ampMemMeanOf ν σ lam f C' j :=
      ih j j.isLt fun x hx y hy => h x (hx.trans j.isLt) y (hy.trans j.isLt)
    have hS : (Matrix.of fun a b : Fin k => C a b) = Matrix.of fun a b : Fin k => C' a b := by
      ext a b
      exact h a a.isLt b b.isLt
    rw [ampMemMeanOf.eq_def ν σ lam f C, ampMemMeanOf.eq_def ν σ lam f C']
    simp only [hm, hS]

/-- The second moment of two denoised iterates only depends on the covariances of the earlier
times. -/
theorem integral_ampMemMeanOf_mul_congr {C C' : ℕ → ℕ → ℝ} {a b : ℕ}
    (h : ∀ x < max a b, ∀ y < max a b, C x y = C' x y) :
    ∫ p, f a p.1 (fun j => ampMemMeanOf ν σ lam f C j * σ p.1 +
          p.2 (Fin.castLE (le_max_left a b) j)) *
        f b p.1 (fun j => ampMemMeanOf ν σ lam f C j * σ p.1 +
          p.2 (Fin.castLE (le_max_right a b) j)) ∂ν.prod γ[C, max a b] =
      ∫ p, f a p.1 (fun j => ampMemMeanOf ν σ lam f C' j * σ p.1 +
          p.2 (Fin.castLE (le_max_left a b) j)) *
        f b p.1 (fun j => ampMemMeanOf ν σ lam f C' j * σ p.1 +
          p.2 (Fin.castLE (le_max_right a b) j)) ∂ν.prod γ[C', max a b] := by
  have hm (j : ℕ) (hj : j < max a b) :
      ampMemMeanOf ν σ lam f C j = ampMemMeanOf ν σ lam f C' j :=
    ampMemMeanOf_congr fun x hx y hy => h x (hx.trans hj) y (hy.trans hj)
  have ha (j : Fin a) := hm j (j.isLt.trans_le (le_max_left a b))
  have hb (j : Fin b) := hm j (j.isLt.trans_le (le_max_right a b))
  have hS : (Matrix.of fun x y : Fin (max a b) => C x y) =
      Matrix.of fun x y : Fin (max a b) => C' x y := by
    ext x y
    exact h x x.isLt y y.isLt
  simp only [ha, hb, hS]

/-- **The recursion for the means** of state evolution with memory. -/
theorem ampMemMean_eq (k : ℕ) : ampMemMean ν σ lam f k = √lam *
    ∫ p, σ p.1 * f k p.1 (fun j => ampMemMean ν σ lam f j * σ p.1 + p.2 j)
      ∂ν.prod γ[ampMemCov ν σ lam f, k] := by
  rw [ampMemMeanOf.eq_def]

/-- **The recursion for the covariances** of state evolution with memory. -/
theorem ampMemCov_eq (a b : ℕ) : ampMemCov ν σ lam f a b =
    ∫ p, f a p.1 (fun j => ampMemMean ν σ lam f j * σ p.1 +
          p.2 (Fin.castLE (le_max_left a b) j)) *
        f b p.1 (fun j => ampMemMean ν σ lam f j * σ p.1 +
          p.2 (Fin.castLE (le_max_right a b) j))
      ∂ν.prod γ[ampMemCov ν σ lam f, max a b] := by
  rw [ampMemCov.eq_def]
  exact integral_ampMemMeanOf_mul_congr
    (C := fun x y => if _h : max x y < max a b then ampMemCov ν σ lam f x y else 0)
    (C' := ampMemCov ν σ lam f) fun x hx y hy => dite_eq_left (max_lt hx hy)

/-- Integrals against the law of the first `m` Gaussian parts may be computed with the first
`n ≥ m` of them. -/
theorem integral_prod_multivariateGaussian_castLE {C : ℕ → ℕ → ℝ} {m n : ℕ}
    (hmn : m ≤ n) (hC : (Matrix.of fun a b : Fin n => C a b).PosSemidef)
    {F : S × (Fin m → ℝ) → ℝ} (hF : Measurable F) :
    ∫ p, F (p.1, fun j => p.2 (Fin.castLE hmn j)) ∂ν.prod γ[C, n] =
      ∫ p, F (p.1, fun j => p.2 j) ∂ν.prod γ[C, m] := by
  set T := fun z : EuclideanSpace ℝ (Fin n) =>
    (WithLp.toLp 2 fun i => z (Fin.castLE hmn i) : EuclideanSpace ℝ (Fin m)) with hT
  have hTm : Measurable T :=
    (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i =>
      (PiLp.continuous_apply 2 _ _).measurable)
  have h1 : (γ[C, n]).map T = γ[C, m] := by
    rw [hT, TauCeti.Probability.map_comp_multivariateGaussian 0 hC]
    rfl
  have h2 := Measure.map_prod_map ν (γ[C, n]) measurable_id hTm
  rw [Measure.map_id, h1] at h2
  rw [h2, integral_map (measurable_id.prodMap hTm).aemeasurable]
  · rfl
  · exact (hF.comp (by fun_prop : Measurable fun p : S × EuclideanSpace ℝ (Fin m) =>
      (p.1, fun j => p.2 j))).aestronglyMeasurable

/-- The product of the denoisers at two times, read from the Gaussian parts with means `μ`, is
measurable. -/
theorem measurable_ampMemDenoiser_mul (hσ : Measurable σ)
    (hfm : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1) (μ : ℕ → ℝ) {a b n : ℕ}
    (ha : a ≤ n) (hb : b ≤ n) :
    Measurable fun p : S × (Fin n → ℝ) =>
      f a p.1 (fun j => μ j * σ p.1 + p.2 (Fin.castLE ha j)) *
        f b p.1 (fun j => μ j * σ p.1 + p.2 (Fin.castLE hb j)) := by
  refine Measurable.mul ?_ ?_
  · exact (hfm a).comp (by fun_prop : Measurable fun p : S × (Fin n → ℝ) =>
      (fun j : Fin a => μ j * σ p.1 + p.2 (Fin.castLE ha j), p.1))
  · exact (hfm b).comp (by fun_prop : Measurable fun p : S × (Fin n → ℝ) =>
      (fun j : Fin b => μ j * σ p.1 + p.2 (Fin.castLE hb j), p.1))

/-- **The state evolution covariances form positive semidefinite matrices.** -/
theorem posSemidef_ampMemCov [IsProbabilityMeasure ν] (hσ : Measurable σ)
    (hfm : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1) {B : ℕ → ℝ≥0}
    (hB : ∀ k s x, |f k s x| ≤ B k) (n : ℕ) :
    (Matrix.of fun a b : Fin n => ampMemCov ν σ lam f a b).PosSemidef := by
  induction n with
  | zero =>
    rw [Subsingleton.elim (Matrix.of fun a b : Fin 0 => ampMemCov ν σ lam f a b) 0]
    exact Matrix.PosSemidef.zero
  | succ n ih =>
    set C := ampMemCov ν σ lam f with hC
    set μ := fun j => ampMemMean ν σ lam f j with hμ
    set ρ := ν.prod γ[C, n]
    set F := fun (a : Fin (n + 1)) (p : S × EuclideanSpace ℝ (Fin n)) =>
      f a p.1 (fun j => μ j * σ p.1 + p.2 (Fin.castLE (Nat.lt_succ_iff.1 a.isLt) j))
    have hF (a) : MemLp (F a) 2 ρ := by
      refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) (B a)
        (ae_of_all _ fun p => hB _ _ _)
      exact (hfm a).comp (by fun_prop : Measurable fun p : S × EuclideanSpace ℝ (Fin n) =>
        (fun j : Fin a => μ j * σ p.1 + p.2 (Fin.castLE (Nat.lt_succ_iff.1 a.isLt) j), p.1))
    have hint (a b : Fin (n + 1)) : C a b = ∫ p, F a p * F b p ∂ρ := by
      have hab : max (a : ℕ) b ≤ n := max_le (Nat.lt_succ_iff.1 a.isLt) (Nat.lt_succ_iff.1 b.isLt)
      rw [hC, ampMemCov_eq]
      exact (integral_prod_multivariateGaussian_castLE hab ih (measurable_ampMemDenoiser_mul
        hσ hfm μ (le_max_left (a : ℕ) b) (le_max_right _ _))).symm
    have hgram : (Matrix.of fun a b : Fin (n + 1) => C a b) =
        Matrix.gram ℝ fun a => (hF a).toLp (F a) := by
      ext a b
      rw [Matrix.gram_apply, MeasureTheory.L2.inner_def, Matrix.of_apply, hint]
      refine integral_congr_ae ?_
      filter_upwards [(hF a).coeFn_toLp, (hF b).coeFn_toLp] with p h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hgram]
    exact Matrix.posSemidef_gram ℝ _

/-- The covariance at the times `a` and `b` as an integral against the law of the first `n` Gaussian
parts, for any `n ≥ a, b`. -/
theorem ampMemCov_eq_integral_castLE (hσ : Measurable σ)
    (hfm : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1) {a b n : ℕ}
    (hPSD : (Matrix.of fun a b : Fin n => ampMemCov ν σ lam f a b).PosSemidef)
    (ha : a ≤ n) (hb : b ≤ n) :
    ampMemCov ν σ lam f a b =
      ∫ p, f a p.1 (fun j => ampMemMean ν σ lam f j * σ p.1 + p.2 (Fin.castLE ha j)) *
          f b p.1 (fun j => ampMemMean ν σ lam f j * σ p.1 + p.2 (Fin.castLE hb j))
        ∂ν.prod γ[ampMemCov ν σ lam f, n] := by
  rw [ampMemCov_eq]
  exact (integral_prod_multivariateGaussian_castLE (max_le ha hb)
    hPSD (measurable_ampMemDenoiser_mul hσ hfm
      (fun j => ampMemMean ν σ lam f j) (le_max_left a b) (le_max_right _ _))).symm

/-- The state evolution covariances are symmetric. -/
theorem ampMemCov_comm [IsProbabilityMeasure ν] (hσ : Measurable σ)
    (hfm : ∀ k, Measurable fun p : (Fin k → ℝ) × S => f k p.2 p.1) {B : ℕ → ℝ≥0}
    (hB : ∀ k s x, |f k s x| ≤ B k) (a b : ℕ) :
    ampMemCov ν σ lam f a b = ampMemCov ν σ lam f b a := by
  have h := (posSemidef_ampMemCov (lam := lam) (ν := ν) hσ hfm hB (max a b + 1)).isHermitian.apply
    ⟨b, Nat.lt_succ_of_le (le_max_right a b)⟩ ⟨a, Nat.lt_succ_of_le (le_max_left a b)⟩
  simpa using h

end Memory

/-! ### Denoisers of one earlier iterate as a special case of the memory -/

section Last

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν] {σ : S → ℝ}
  {lam : ℝ} {g : ℕ → S → ℝ → ℝ} {n : ℕ} {p : ∀ k : ℕ, Fin (k + 1)}

local notation "γ[" C ", " k "]" =>
  multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (Matrix.of fun a b : Fin k => C a b)

local notation "C[" g "]" => ampMemCov ν σ lam (ampAt p g σ)

omit [IsProbabilityMeasure ν] in
private theorem measurable_ampAt (hgm : ∀ k, Measurable fun q : ℝ × S => g k q.2 q.1)
    (hσ : Measurable σ) (k : ℕ) :
    Measurable fun q : (Fin k → ℝ) × S => ampAt p g σ k q.2 q.1 := by
  have h : Measurable fun q : (Fin k → ℝ) × S =>
      Fin.cons (α := fun _ => ℝ) (σ q.2) q.1 (p k) := by
    induction p k using Fin.cases with
    | zero => exact hσ.comp measurable_snd
    | succ j =>
      simp only [Fin.cons_succ]
      exact (measurable_pi_apply j).comp measurable_fst
  exact (hgm k).comp (h.prodMk measurable_snd)

omit [IsProbabilityMeasure ν] in
/-- Selected coordinates of the Gaussian parts, the part of the initial iterate being zero, have
the scalar state evolution covariances. -/
private theorem map_cons_multivariateGaussian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (idx : κ → Fin (n + 1))
    (hC : (Matrix.of fun a b : Fin n => C[g] a b).PosSemidef)
    (h : ∀ a < n, ∀ b < n, C[g] a b = ampCovarianceAt p ν σ lam g (a + 1) (b + 1)) :
    (γ[C[g], n]).map (fun z => (WithLp.toLp 2 fun r =>
        (Fin.cons (α := fun _ => ℝ) 0 z.ofLp : Fin (n + 1) → ℝ) (idx r) :
          EuclideanSpace ℝ κ)) =
      multivariateGaussian 0
        (Matrix.of fun r r' => ampCovarianceAt p ν σ lam g (idx r) (idx r')) := by
  set A : Matrix κ (Fin n) ℝ := Matrix.of fun r j => if j.succ = idx r then 1 else 0 with hA
  have hrow (r : κ) (z : Fin n → ℝ) :
      ∑ j, A r j * z j = (Fin.cons (α := fun _ => ℝ) 0 z : Fin (n + 1) → ℝ) (idx r) := by
    simp only [hA, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    induction idx r using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ i => simp [Fin.succ_inj]
  have hAm : (fun z : EuclideanSpace ℝ (Fin n) => (WithLp.toLp 2 fun r =>
      (Fin.cons (α := fun _ => ℝ) 0 z.ofLp : Fin (n + 1) → ℝ) (idx r) :
        EuclideanSpace ℝ κ)) = fun z => WithLp.toLp 2 (A *ᵥ z.ofLp) := by
    funext z
    exact congrArg _ (funext fun r => (hrow r _).symm)
  rw [hAm, map_mulVec_multivariateGaussian _ _ hC]
  have h0 : WithLp.toLp 2 (A *ᵥ (0 : EuclideanSpace ℝ (Fin n)).ofLp) =
      (0 : EuclideanSpace ℝ κ) := by
    rw [WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero]
  rw [h0]
  congr 1
  ext r r'
  have h1 : (A * (Matrix.of fun a b : Fin n => C[g] a b) * Aᵀ) r r' =
      ∑ j, A r' j * ∑ i, A r i * C[g] i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    exact sum_congr rfl fun j _ => mul_comm _ _
  rw [h1, hrow r' fun j => ∑ i, A r i * C[g] i j, Matrix.of_apply]
  induction idx r' using Fin.cases with
  | zero => simp
  | succ j =>
    rw [Fin.cons_succ, hrow r fun i => C[g] i j]
    induction idx r using Fin.cases with
    | zero => simp
    | succ i => rw [Fin.cons_succ, h i i.isLt j j.isLt, Fin.val_succ, Fin.val_succ]

omit [IsProbabilityMeasure ν] in
/-- The argument of a denoiser of one earlier iterate, read from the Gaussian parts. -/
private theorem ampAt_history (h : ∀ k < n, ampMemMean ν σ lam (ampAt p g σ) k =
      (ampStateEvolutionAt p ν σ lam g (k + 1)).1) (s : S) (z : Fin n → ℝ) (a : Fin (n + 1)) :
    ampAt p g σ a s (fun j => ampMemMean ν σ lam (ampAt p g σ) j * σ s +
        z (Fin.castLE (Nat.lt_succ_iff.1 a.isLt) j)) =
      g a s ((ampStateEvolutionAt p ν σ lam g (p a)).1 * σ s +
        (Fin.cons (α := fun _ => ℝ) 0 z : Fin (n + 1) → ℝ) (Fin.castLE a.isLt (p a))) := by
  beta_reduce
  refine congrArg (g _ s) ?_
  have ha : (a : ℕ) ≤ n := Nat.lt_succ_iff.1 a.isLt
  generalize p a = t
  induction t using Fin.cases with
  | zero => simp
  | succ i =>
    have h0 : Fin.castLE a.isLt i.succ = (Fin.castLE ha i).succ := rfl
    rw [h0, Fin.cons_succ, Fin.cons_succ, Fin.val_succ,
      h i (i.isLt.trans_le ha)]

private theorem ampMemMean_ampAt_step (hσ : Measurable σ)
    (hgm : ∀ k, Measurable fun p : ℝ × S => g k p.2 p.1)
    (hPSD : (Matrix.of fun a b : Fin n => C[g] a b).PosSemidef)
    (hm : ∀ k < n, ampMemMean ν σ lam (ampAt p g σ) k =
      (ampStateEvolutionAt p ν σ lam g (k + 1)).1)
    (hc : ∀ a < n, ∀ b < n, C[g] a b = ampCovarianceAt p ν σ lam g (a + 1) (b + 1)) :
    ampMemMean ν σ lam (ampAt p g σ) n = (ampStateEvolutionAt p ν σ lam g (n + 1)).1 := by
  set c := (ampStateEvolutionAt p ν σ lam g (p n)).1 with hc1
  set τ := (ampStateEvolutionAt p ν σ lam g (p n)).2 with hτ
  set T := fun z : EuclideanSpace ℝ (Fin n) => (WithLp.toLp 2 fun _ : Fin 1 =>
    (Fin.cons (α := fun _ => ℝ) 0 z.ofLp : Fin (n + 1) → ℝ)
      (Fin.castLE (Nat.lt_succ_self n) (p n)) :
      EuclideanSpace ℝ (Fin 1)) with hT
  set U := fun z : ℝ => (WithLp.toLp 2 fun _ : Fin 1 => τ * z : EuclideanSpace ℝ (Fin 1)) with hU
  have hTm : Measurable T := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun _ => by
      induction Fin.castLE (Nat.lt_succ_self n) (p n) using Fin.cases with
      | zero => exact measurable_const
      | succ i => exact (PiLp.continuous_apply 2 _ i).measurable)
  have hUm : Measurable U := (PiLp.continuous_toLp 2 _).measurable.comp (by fun_prop)
  have hlaw : (γ[C[g], n]).map T = (gaussianReal 0 1).map U := by
    rw [hT, map_cons_multivariateGaussian (fun _ => Fin.castLE (Nat.lt_succ_self n) (p n)) hPSD hc,
      hU,
      ← multivariateGaussian_const_sq (A := Fin 1) τ]
    congr 1
    ext r r'
    rw [Matrix.of_apply, Matrix.of_apply, Fin.val_castLE, ampCovarianceAt_self p ν lam hσ
      fun k => (hgm k).comp measurable_swap]
  set F := fun q : S × EuclideanSpace ℝ (Fin 1) => σ q.1 * g n q.1 (c * σ q.1 + q.2 0) with hF
  have hFm : Measurable F := (hσ.comp measurable_fst).mul ((hgm n).comp
    ((by fun_prop : Measurable fun q : S × EuclideanSpace ℝ (Fin 1) =>
      c * σ q.1 + q.2 0).prodMk measurable_fst))
  have h1 := (MeasurePreserving.id ν).prod (⟨hTm, hlaw⟩ : MeasurePreserving T _ _)
  have h2 := (MeasurePreserving.id ν).prod
    (⟨hUm, rfl⟩ : MeasurePreserving U (gaussianReal 0 1) _)
  rw [ampMemMean_eq, ampStateEvolutionAt_succ, ← hc1, ← hτ]
  refine congrArg (√lam * ·) ?_
  have h3 : ∫ q, F q ∂ν.prod ((gaussianReal 0 1).map U) =
      ∫ p, F (p.1, T p.2) ∂ν.prod (γ[C[g], n]) := by
    rw [← hlaw, hlaw, ← h1.map_eq, integral_map h1.measurable.aemeasurable
      hFm.aestronglyMeasurable]
    rfl
  have h4 : ∫ q, F q ∂ν.prod ((gaussianReal 0 1).map U) =
      ∫ p, F (p.1, U p.2) ∂ν.prod (gaussianReal 0 1) := by
    rw [← h2.map_eq, integral_map h2.measurable.aemeasurable hFm.aestronglyMeasurable]
    rfl
  refine Eq.trans ?_ (h3.symm.trans h4)
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  exact congrArg (σ p.1 * ·) (ampAt_history hm p.1 p.2 (Fin.last n))

private theorem ampMemCov_ampAt_step (hσ : Measurable σ)
    (hgm : ∀ k, Measurable fun p : ℝ × S => g k p.2 p.1)
    (hPSD : ∀ n, (Matrix.of fun a b : Fin n => C[g] a b).PosSemidef)
    (hm : ∀ k < n, ampMemMean ν σ lam (ampAt p g σ) k =
      (ampStateEvolutionAt p ν σ lam g (k + 1)).1)
    (hc : ∀ a < n, ∀ b < n, C[g] a b = ampCovarianceAt p ν σ lam g (a + 1) (b + 1))
    (a b : Fin (n + 1)) : C[g] a b = ampCovarianceAt p ν σ lam g (a + 1) (b + 1) := by
  have ha : (a : ℕ) ≤ n := Nat.lt_succ_iff.1 a.isLt
  have hb : (b : ℕ) ≤ n := Nat.lt_succ_iff.1 b.isLt
  have hsymm : ∀ x ≤ n, ∀ y ≤ n,
      ampCovarianceAt p ν σ lam g y x = ampCovarianceAt p ν σ lam g x y := by
    intro x hx y hy
    cases x with
    | zero => simp
    | succ i =>
      obtain _ | j := y
      · simp
      rw [← hc j hy i hx, ← hc i hx j hy]
      simpa using ((hPSD n).isHermitian.apply ⟨i, hx⟩ ⟨j, hy⟩)
  have hpa : ((p a : Fin (a + 1)) : ℕ) ≤ n := (Nat.lt_succ_iff.1 (p a).isLt).trans ha
  have hpb : ((p b : Fin (b + 1)) : ℕ) ≤ n := (Nat.lt_succ_iff.1 (p b).isLt).trans hb
  set T := fun z : EuclideanSpace ℝ (Fin n) => (WithLp.toLp 2 fun r : Fin 2 =>
    (Fin.cons (α := fun _ => ℝ) 0 z.ofLp : Fin (n + 1) → ℝ)
      (![Fin.castLE a.isLt (p a), Fin.castLE b.isLt (p b)] r) :
      EuclideanSpace ℝ (Fin 2)) with hT
  have hTm : Measurable T := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun r => by
      induction ![Fin.castLE a.isLt (p a), Fin.castLE b.isLt (p b)] r using Fin.cases with
      | zero => exact measurable_const
      | succ i => exact (PiLp.continuous_apply 2 _ i).measurable)
  have hlaw : (γ[C[g], n]).map T = multivariateGaussian 0
      !![(ampStateEvolutionAt p ν σ lam g (p a)).2 ^ 2, ampCovarianceAt p ν σ lam g (p a) (p b);
        ampCovarianceAt p ν σ lam g (p a) (p b),
          (ampStateEvolutionAt p ν σ lam g (p b)).2 ^ 2] := by
    rw [hT, map_cons_multivariateGaussian ![Fin.castLE a.isLt (p a), Fin.castLE b.isLt (p b)]
      (hPSD n) hc]
    have hself := ampCovarianceAt_self p ν lam hσ (f := g) fun k => (hgm k).comp measurable_swap
    congr 1
    ext r r'
    fin_cases r <;> fin_cases r' <;> simp [hself, hsymm _ hpa _ hpb]
  set F := fun q : S × EuclideanSpace ℝ (Fin 2) =>
    g a q.1 ((ampStateEvolutionAt p ν σ lam g (p a)).1 * σ q.1 + q.2 0) *
      g b q.1 ((ampStateEvolutionAt p ν σ lam g (p b)).1 * σ q.1 + q.2 1) with hF
  have hFm : Measurable F := by
    have h (k : ℕ) (c : ℝ) (r : Fin 2) : Measurable fun q : S × EuclideanSpace ℝ (Fin 2) =>
        g k q.1 (c * σ q.1 + q.2 r) :=
      (hgm k).comp ((by fun_prop : Measurable fun q : S × EuclideanSpace ℝ (Fin 2) =>
        c * σ q.1 + q.2 r).prodMk measurable_fst)
    exact (h _ _ 0).mul (h _ _ 1)
  have h1 := (MeasurePreserving.id ν).prod (⟨hTm, hlaw⟩ : MeasurePreserving T _ _)
  rw [ampMemCov_eq_integral_castLE (f := ampAt p g σ) hσ (measurable_ampAt hgm hσ) (hPSD n) ha hb,
    ampCovarianceAt_succ_succ, ← hlaw, hlaw, ← h1.map_eq,
    integral_map h1.measurable.aemeasurable hFm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  exact congrArg₂ (· * ·) (ampAt_history hm p.1 p.2 a) (ampAt_history hm p.1 p.2 b)

private theorem ampMem_ampAt (hσ : Measurable σ)
    (hgm : ∀ k, Measurable fun p : ℝ × S => g k p.2 p.1)
    (hPSD : ∀ n, (Matrix.of fun a b : Fin n => C[g] a b).PosSemidef)
    (n : ℕ) :
    (∀ k < n, ampMemMean ν σ lam (ampAt p g σ) k = (ampStateEvolutionAt p ν σ lam g (k + 1)).1) ∧
      ∀ a < n, ∀ b < n, C[g] a b = ampCovarianceAt p ν σ lam g (a + 1) (b + 1) := by
  induction n with
  | zero => exact ⟨fun k hk => absurd hk (Nat.not_lt_zero k),
      fun a ha => absurd ha (Nat.not_lt_zero a)⟩
  | succ n ih =>
    obtain ⟨hm, hc⟩ := ih
    refine ⟨fun k hk => ?_, fun a ha b hb =>
      ampMemCov_ampAt_step hσ hgm hPSD hm hc ⟨a, ha⟩ ⟨b, hb⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    exacts [hm k h, ampMemMean_ampAt_step hσ hgm (hPSD _) hm hc]

/-- With denoisers of one earlier iterate, the means are those of the scalar state evolution. -/
theorem ampMemMean_ampAt (hσ : Measurable σ)
    (hgm : ∀ k, Measurable fun p : ℝ × S => g k p.2 p.1)
    (hPSD : ∀ n, (Matrix.of fun a b : Fin n => C[g] a b).PosSemidef)
    (k : ℕ) : ampMemMean ν σ lam (ampAt p g σ) k = (ampStateEvolutionAt p ν σ lam g (k + 1)).1 :=
  (ampMem_ampAt hσ hgm hPSD (k + 1)).1 k k.lt_succ_self

/-- With denoisers of one earlier iterate, the covariances are those of the scalar state
evolution. -/
theorem ampMemCov_ampAt (hσ : Measurable σ)
    (hgm : ∀ k, Measurable fun p : ℝ × S => g k p.2 p.1)
    (hPSD : ∀ n, (Matrix.of fun a b : Fin n => C[g] a b).PosSemidef)
    (a b : ℕ) : C[g] a b = ampCovarianceAt p ν σ lam g (a + 1) (b + 1) :=
  (ampMem_ampAt hσ hgm hPSD (max a b + 1)).2 a (Nat.lt_succ_of_le (le_max_left a b)) b
    (Nat.lt_succ_of_le (le_max_right a b))

/-- **Gaussian limits of functions of the iterates with denoisers of one earlier iterate**: the
history consisting of the signal and the Gaussian parts with memory, read at the times `idx a`, has
the law of the scalar state evolution. -/
theorem integral_prod_ampMemCov_ampAt (hσ : Measurable σ)
    (hgm : ∀ k, Measurable fun p : ℝ × S => g k p.2 p.1)
    (hPSD : ∀ n, (Matrix.of fun a b : Fin n => C[g] a b).PosSemidef)
    {A : Type*} [Fintype A] [DecidableEq A] (idx : A → Fin (n + 1)) {ψ : (A → ℝ) × S → ℝ}
    (hψm : Measurable ψ) :
    ∫ q, ψ (fun a => Fin.cons (α := fun _ => ℝ) (σ q.1)
          (fun j : Fin n => ampMemMean ν σ lam (ampAt p g σ) j * σ q.1 + q.2 j) (idx a), q.1)
        ∂ν.prod (multivariateGaussian 0
          (Matrix.of fun a b : Fin n => ampMemCov ν σ lam (ampAt p g σ) a b)) =
      ∫ q, ψ (fun a => (ampStateEvolutionAt p ν σ lam g (idx a)).1 * σ q.1 + q.2 a, q.1)
        ∂ν.prod (multivariateGaussian 0
          (Matrix.of fun a a' => ampCovarianceAt p ν σ lam g (idx a) (idx a'))) := by
  set T := fun z : EuclideanSpace ℝ (Fin n) => (WithLp.toLp 2 fun a =>
    (Fin.cons (α := fun _ => ℝ) 0 z.ofLp : Fin (n + 1) → ℝ) (idx a) : EuclideanSpace ℝ A) with hT
  have hTm : Measurable T := (PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun a => by
      induction idx a using Fin.cases with
      | zero => exact measurable_const
      | succ i => exact (PiLp.continuous_apply 2 _ i).measurable)
  have h1 := (MeasurePreserving.id ν).prod (⟨hTm, map_cons_multivariateGaussian idx (hPSD n)
    fun a _ b _ => ampMemCov_ampAt hσ hgm hPSD a b⟩ : MeasurePreserving T _ _)
  have hF : Measurable fun q : S × EuclideanSpace ℝ A =>
      ψ (fun a => (ampStateEvolutionAt p ν σ lam g (idx a)).1 * σ q.1 + q.2 a, q.1) :=
    hψm.comp (by fun_prop)
  rw [← h1.map_eq, integral_map h1.measurable.aemeasurable hF.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun q => congrArg ψ (Prod.ext (funext fun a => ?_) rfl))
  change Fin.cons (α := fun _ => ℝ) (σ q.1) (fun j : Fin n => _ * σ q.1 + q.2 j) (idx a) =
    (ampStateEvolutionAt p ν σ lam g (idx a)).1 * σ q.1 +
      Fin.cons (α := fun _ => ℝ) 0 q.2.ofLp (idx a)
  induction idx a using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Fin.cons_succ, Fin.cons_succ, Fin.val_succ, ampMemMean_ampAt hσ hgm hPSD]

end Last

end ProbabilityTheory
