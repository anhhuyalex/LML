/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ApproximateMessagePassing.AMPCompressedSensingChain
public import TauCeti.MeasureTheory.Integral.PosSemidef
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# State evolution for approximate message passing in compressed sensing

One observes `y = A x₀ + w`, where `A` is `n × d` with i.i.d. centred Gaussian entries of variance
`1 / n`.  When `d / n → α`, the *effective observations* `Aᵀ z^t + x^t` of approximate message
passing (`ProbabilityTheory.csAmp`) behave jointly, coordinate by coordinate, like `x₀ + Z t`,
where `Z` is a centred Gaussian process whose covariances solve a recursion.

## Main definitions

* `ProbabilityTheory.csAmpError`: the error `x^t - x₀` as a function of the signal and the noise.
* `ProbabilityTheory.csStateCovariance`: `csStateCovariance s t` is the covariance of the noises in
  the estimates `x^s` and `x^t`; it vanishes if `s` or `t` is zero, and
  `csStateCovariance (s + 1) (t + 1) = v + α E[(x^s - x₀) (x^t - x₀)]` in the limit.

## Main results

* `ProbabilityTheory.tendsto_measureReal_csAmp_joint`: state evolution at several times.
* `ProbabilityTheory.tendsto_measureReal_csAmp`: state evolution at one time.
* `ProbabilityTheory.tendsto_measureReal_csAmp_increment`: the limit of `‖x^(s+1) - x^(t+1)‖²`.

The denoisers have bounded Lipschitz derivatives, so soft thresholding is not covered here (see
`AMPCompressedSensingSoftThreshold`), and the signal and the noise are bounded.

## References

* D. Donoho, A. Maleki and A. Montanari, *Message-passing algorithms for compressed sensing*,
  PNAS 106, 2009.
* M. Bayati and A. Montanari, *The dynamics of message passing on dense graphs*, IEEE Trans.
  Inform. Theory 57, 2011, Theorems 1 and 2 and Section 3.
* M. Bayati and A. Montanari, *The LASSO risk for Gaussian matrices*, IEEE Trans. Inform.
  Theory 58, 2012, Theorem 4.2.
* S. Mei, *Mean field asymptotics in high-dimensional statistics*, STAT 260 lecture notes,
  UC Berkeley, 2021, Lecture 22.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology Matrix
open scoped NNReal

namespace ProbabilityTheory

/-! ### The covariances of two times -/

/-- The error `x^t - x₀` of the estimate at time `t`, for a signal `x` and a noise `z` in the
estimate. -/
def csAmpError (η : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, x, _ => -x
  | t + 1, x, z => η t (x + z) - x

/-- The errors of the estimates are measurable in the signal and the noise. -/
theorem measurable_csAmpError {η : ℕ → ℝ → ℝ} (hη : ∀ t, Measurable (η t)) (t : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] {x z : Ω → ℝ} (hx : Measurable x) (hz : Measurable z) :
    Measurable fun ω => csAmpError η t (x ω) (z ω) := by
  cases t with
  | zero => exact hx.neg
  | succ t => exact ((hη t).comp (hx.add hz)).sub hx

/-- The covariances of the noises in the estimates at two times (Bayati and Montanari, lasso risk,
equations (4.13) and (4.14): their `R s t` is `csStateCovariance` at `(s + 1, t + 1)`). The pair of
noises at the previous times is centered Gaussian with the variances of `csStateEvolution` and the
previous covariance. -/
def csStateCovariance (μx : Measure ℝ) (v α : ℝ) (η : ℕ → ℝ → ℝ) : ℕ → ℕ → ℝ
  | s + 1, t + 1 =>
    v + α * ∫ q, csAmpError η s q.1 (q.2 0) * csAmpError η t q.1 (q.2 1) ∂μx.prod
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        !![Nat.casesOn s 0 (csStateEvolution μx v α η), csStateCovariance μx v α η s t;
          csStateCovariance μx v α η s t, Nat.casesOn t 0 (csStateEvolution μx v α η)])
  | _, _ => 0

@[simp]
theorem csStateCovariance_zero_left (μx : Measure ℝ) (v α : ℝ) (η : ℕ → ℝ → ℝ) (t : ℕ) :
    csStateCovariance μx v α η 0 t = 0 := by
  cases t <;> simp only [csStateCovariance]

@[simp]
theorem csStateCovariance_zero_right (μx : Measure ℝ) (v α : ℝ) (η : ℕ → ℝ → ℝ) (s : ℕ) :
    csStateCovariance μx v α η s 0 = 0 := by
  cases s <;> simp only [csStateCovariance]

/-- The recursion for the covariances of two times. -/
theorem csStateCovariance_succ_succ (μx : Measure ℝ) (v α : ℝ) (η : ℕ → ℝ → ℝ) (s t : ℕ) :
    csStateCovariance μx v α η (s + 1) (t + 1) =
      v + α * ∫ q, csAmpError η s q.1 (q.2 0) * csAmpError η t q.1 (q.2 1) ∂μx.prod
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          !![Nat.casesOn s 0 (csStateEvolution μx v α η), csStateCovariance μx v α η s t;
            csStateCovariance μx v α η s t, Nat.casesOn t 0 (csStateEvolution μx v α η)]) := by
  rw [csStateCovariance]

/-- Reading a centered Gaussian vector along a map of index types preserves the Gaussian laws. -/
private theorem measurePreserving_reindex_multivariateGaussian {A B : Type*} [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] {S : Matrix A A ℝ} (hS : S.PosSemidef)
    (f : B → A) :
    MeasurePreserving (fun z : EuclideanSpace ℝ A => WithLp.toLp 2 fun i => z (f i))
      (multivariateGaussian 0 S) (multivariateGaussian 0 (S.submatrix f f)) :=
  ⟨(PiLp.continuous_toLp 2 _).measurable.comp
    (Measurable.of_eval fun _ => (PiLp.continuous_apply 2 _ _).measurable),
    TauCeti.Probability.map_comp_multivariateGaussian 0 hS f⟩

/-- The covariances of state evolution are symmetric. -/
theorem csStateCovariance_comm (μx : Measure ℝ) [SFinite μx] (v α : ℝ) (η : ℕ → ℝ → ℝ) (s t : ℕ) :
    csStateCovariance μx v α η s t = csStateCovariance μx v α η t s := by
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
    cases t with
    | zero => simp
    | succ t =>
      rw [csStateCovariance_succ_succ, csStateCovariance_succ_succ, ← ih t]
      set c := csStateCovariance μx v α η s t
      set a := Nat.casesOn (motive := fun _ => ℝ) s 0 (csStateEvolution μx v α η)
      set b := Nat.casesOn (motive := fun _ => ℝ) t 0 (csStateEvolution μx v α η)
      have hsw : (!![a, c; c, b]).submatrix ![1, 0] ![1, 0] = !![b, c; c, a] := by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      have hmap : MeasurePreserving
          (fun z : EuclideanSpace ℝ (Fin 2) => WithLp.toLp 2 fun i => z (![1, 0] i))
          (multivariateGaussian 0 !![a, c; c, b]) (multivariateGaussian 0 !![b, c; c, a]) := by
        by_cases hS : (!![a, c; c, b]).PosSemidef
        · exact hsw ▸ measurePreserving_reindex_multivariateGaussian hS ![1, 0]
        have hS' : ¬ (!![b, c; c, a]).PosSemidef := fun h => hS <| by
          have h' := h.submatrix ![1, 0]
          have e : (!![b, c; c, a]).submatrix ![1, 0] ![1, 0] = !![a, c; c, b] := by
            ext i j
            fin_cases i <;> fin_cases j <;> rfl
          rwa [e] at h'
        refine ⟨(PiLp.continuous_toLp 2 _).measurable.comp
          (Measurable.of_eval fun i => (PiLp.continuous_apply 2 _ _).measurable), ?_⟩
        rw [multivariateGaussian_of_not_posSemidef _ hS,
          multivariateGaussian_of_not_posSemidef _ hS', Measure.map_dirac']
        · exact congrArg _ (PiLp.ext fun i => rfl)
        exact (PiLp.continuous_toLp 2 _).measurable.comp
          (Measurable.of_eval fun i => (PiLp.continuous_apply 2 _ _).measurable)
      have h := (MeasurePreserving.id μx).prod hmap
      have he : MeasurableEmbedding
          (fun z : EuclideanSpace ℝ (Fin 2) => WithLp.toLp 2 fun i => z (![1, 0] i)) := by
        refine Measurable.measurableEmbedding ((PiLp.continuous_toLp 2 _).measurable.comp
          (Measurable.of_eval fun i => (PiLp.continuous_apply 2 _ _).measurable)) fun x y hxy => ?_
        ext i
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hxy
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hxy
        fin_cases i
        exacts [h1, h0]
      refine congrArg (fun I => v + α * I) (Eq.trans ?_
        (h.integral_comp (MeasurableEmbedding.id.prodMap he) _))
      exact integral_congr_ae (ae_of_all _ fun q => mul_comm _ _)

section Limit

variable {μx μw : Measure ℝ} [IsProbabilityMeasure μx] [IsProbabilityMeasure μw] {α R : ℝ}
  {η η' : ℕ → ℝ → ℝ} {L M : ℕ → ℝ≥0}

/-! ### State evolution at several times -/

/-- A function of the signal and one coordinate of a centered Gaussian pair integrates as a
function of the signal and a single Gaussian of the corresponding variance. -/
theorem integral_prod_multivariateGaussian_eval {A : Type*} [Fintype A] [DecidableEq A]
    {S : Matrix A A ℝ} (hS : S.PosSemidef) (i : A) {F : ℝ × ℝ → ℝ} (hF : Measurable F) :
    ∫ q, F (q.1, q.2 i) ∂μx.prod (multivariateGaussian (0 : EuclideanSpace ℝ A) S) =
      ∫ q, F (q.1, √(S i i) * q.2) ∂μx.prod (gaussianReal 0 1) := by
  have h1 := (MeasurePreserving.id μx).prod
    (measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i))
  have h2 : MeasurePreserving (fun z : ℝ => √(S i i) * z) (gaussianReal 0 1)
      (gaussianReal 0 (S i i).toNNReal) := by
    refine ⟨measurable_const_mul _, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    simp [Real.sq_sqrt (hS.diag_nonneg), hS.diag_nonneg]
  have h3 := (MeasurePreserving.id μx).prod h2
  have e1 := integral_map (μ := μx.prod (multivariateGaussian (0 : EuclideanSpace ℝ A) S))
    h1.measurable.aemeasurable (f := F) hF.aestronglyMeasurable
  have e2 := integral_map (μ := μx.prod (gaussianReal 0 1)) h3.measurable.aemeasurable (f := F)
    hF.aestronglyMeasurable
  rw [h1.map_eq] at e1
  rw [h3.map_eq] at e2
  have e := e1.symm.trans e2
  simpa only [Prod.map, id_eq] using e

/-- The matrix of the second moments of two square integrable functions is positive semidefinite,
and remains so after scaling by `α ≥ 0` and adding a constant `v ≥ 0` to every entry. -/
private theorem posSemidef_add_mul_integral_mul {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 m) (hg : MemLp g 2 m) {v α : ℝ} (hv : 0 ≤ v) (hα : 0 ≤ α) :
    (!![v + α * ∫ q, f q * f q ∂m, v + α * ∫ q, f q * g q ∂m;
      v + α * ∫ q, f q * g q ∂m, v + α * ∫ q, g q * g q ∂m]).PosSemidef := by
  have hff : Integrable (fun q => f q * f q) m := hf.integrable_mul hf
  have hfg : Integrable (fun q => f q * g q) m := hf.integrable_mul hg
  have hgg : Integrable (fun q => g q * g q) m := hg.integrable_mul hg
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h : 0 ≤ ∫ q, (x 0 * f q + x 1 * g q) ^ 2 ∂m := integral_nonneg fun q => sq_nonneg _
  have i1 := hff.const_mul (x 0 ^ 2)
  have i2 := hfg.const_mul (2 * x 0 * x 1)
  have i3 := hgg.const_mul (x 1 ^ 2)
  have e : ∫ q, (x 0 * f q + x 1 * g q) ^ 2 ∂m = x 0 ^ 2 * ∫ q, f q * f q ∂m +
      2 * x 0 * x 1 * ∫ q, f q * g q ∂m + x 1 ^ 2 * ∫ q, g q * g q ∂m := by
    have h1 : ∫ q, (x 0 * f q + x 1 * g q) ^ 2 ∂m = ∫ q, (x 0 ^ 2 * (f q * f q) +
        2 * x 0 * x 1 * (f q * g q)) + x 1 ^ 2 * (g q * g q) ∂m :=
      integral_congr_ae (ae_of_all _ fun q => by ring)
    have h2 := integral_add (i1.add i2) i3
    have h3 := integral_add i1 i2
    simp only [Pi.add_apply] at h2
    rw [h1, h2, h3, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [e] at h
  simp only [star_trivial, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  nlinarith [mul_nonneg hv (sq_nonneg (x 0 + x 1)), mul_nonneg hα h]

/-- The errors of the estimates are square integrable under a signal and a Gaussian noise. -/
private theorem memLp_csAmpError {A : Type*} [Fintype A] [DecidableEq A]
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R)
        (hη : ∀ t, LipschitzWith (L t) (η t)) (s : ℕ) (S : Matrix A A ℝ) (i : A) :
    MemLp (fun q : ℝ × EuclideanSpace ℝ A => csAmpError η s q.1 (q.2 i)) 2
      (μx.prod (multivariateGaussian (0 : EuclideanSpace ℝ A) S)) := by
  have hx : MemLp (fun q : ℝ × EuclideanSpace ℝ A => q.1) 2
      (μx.prod (multivariateGaussian (0 : EuclideanSpace ℝ A) S)) :=
    (MemLp.of_bound measurable_id.aestronglyMeasurable R hμx).comp_fst _
  have hz : MemLp (fun q : ℝ × EuclideanSpace ℝ A => q.2 i) 2
      (μx.prod (multivariateGaussian (0 : EuclideanSpace ℝ A) S)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
      (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S))).comp_snd μx)
  cases s with
  | zero => exact hx.neg
  | succ s =>
    refine MemLp.sub ?_ hx
    have hL := hη s
    have h0 : LipschitzWith (L s) fun p => η s p - η s 0 := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [dist_sub_right]
      exact hL.dist_le_mul a b
    have h := h0.comp_memLp (by simp) (hx.add hz)
    refine (h.add (memLp_const (η s 0))).ae_eq (ae_of_all _ fun q => ?_)
    simp

/-- The variance of state evolution is the second moment of the error at the same time. -/
private theorem csStateEvolution_eq_integral_csAmpError
    (hη : ∀ t, LipschitzWith (L t) (η t)) (v α : ℝ) (s : ℕ) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (i : Fin 2)
    (hSi : S i i = Nat.casesOn s 0 (csStateEvolution μx v α η)) :
    v + α * ∫ q, csAmpError η s q.1 (q.2 i) * csAmpError η s q.1 (q.2 i)
        ∂μx.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S) =
      csStateEvolution μx v α η s := by
  have h := measurable_csAmpError (fun t => (hη t).continuous.measurable) s
    (measurable_fst (α := ℝ) (β := ℝ)) measurable_snd
  have hm : Measurable fun p : ℝ × ℝ => csAmpError η s p.1 p.2 * csAmpError η s p.1 p.2 := h.mul h
  rw [integral_prod_multivariateGaussian_eval hS i hm, hSi]
  cases s with
  | zero =>
    simp only [csAmpError, ← sq, neg_sq]
    have h := integral_fun_fst (μ := μx) (ν := gaussianReal 0 1) (fun x : ℝ => x ^ 2)
    rw [csStateEvolution_zero, h]
    simp
  | succ s =>
    simp only [csAmpError, ← sq]
    rw [csStateEvolution_succ]

/-- The covariance matrices of the noises are positive semidefinite, and so are the matrices formed
by the covariances of two times. -/
private theorem posSemidef_csStateCovariance (hμx : ∀ᵐ x ∂μx, |x| ≤ R)
    (hη : ∀ t, LipschitzWith (L t) (η t)) {v α : ℝ} (hv : 0 ≤ v) (hα : 0 ≤ α) (s t : ℕ) :
    (!![Nat.casesOn s 0 (csStateEvolution μx v α η), csStateCovariance μx v α η s t;
      csStateCovariance μx v α η s t,
      Nat.casesOn t 0 (csStateEvolution μx v α η)]).PosSemidef := by
  have hT := csStateEvolution_nonneg μx hv hα η
  have hV (s : ℕ) : 0 ≤ Nat.casesOn (motive := fun _ => ℝ) s 0 (csStateEvolution μx v α η) := by
    cases s <;> simp [hT]
  have hdiag (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : (!![a, 0; 0, b]).PosSemidef := by
    have h : !![a, 0; 0, b] = diagonal ![a, b] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [h]
    exact PosSemidef.diagonal fun i => by fin_cases i <;> simpa
  induction s generalizing t with
  | zero =>
    rw [csStateCovariance_zero_left]
    exact hdiag _ _ le_rfl (hV t)
  | succ s ih =>
    cases t with
    | zero =>
      rw [csStateCovariance_zero_right]
      exact hdiag _ _ (hV (s + 1)) le_rfl
    | succ t =>
      have hS := ih t
      have h := posSemidef_add_mul_integral_mul (memLp_csAmpError hμx hη s
        _ 0) (memLp_csAmpError hμx hη t
        (!![Nat.casesOn s 0 (csStateEvolution μx v α η), csStateCovariance μx v α η s t;
          csStateCovariance μx v α η s t,
          Nat.casesOn t 0 (csStateEvolution μx v α η)]) 1) hv hα
      rw [csStateEvolution_eq_integral_csAmpError hη v α s hS 0
          (by cases s <;> rfl),
        csStateEvolution_eq_integral_csAmpError hη v α t hS 1
          (by cases s <;> cases t <;> rfl), ← csStateCovariance_succ_succ] at h
      exact h

/-- A Gaussian pair whose covariance matrix is constant has equal coordinates. -/
private theorem ae_eq_of_multivariateGaussian_const {a : ℝ}
    (hS : (!![a, a; a, a]).PosSemidef) :
    ∀ᵐ z ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) !![a, a; a, a], z 0 = z 1 := by
  set d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1] with hd
  have h := measurePreserving_inner_multivariateGaussian (μ := 0) hS d
  have h0 : d.ofLp ⬝ᵥ !![a, a; a, a] *ᵥ d.ofLp = 0 := by
    simp [hd, mulVec, dotProduct, Fin.sum_univ_two]
  rw [h0, inner_zero_right, Real.toNNReal_zero, gaussianReal_zero_var] at h
  have h1 : ∀ᵐ y ∂Measure.dirac (0 : ℝ), y = 0 :=
    (ae_dirac_iff (measurableSet_singleton 0)).2 rfl
  rw [← h.map_eq] at h1
  filter_upwards [ae_of_ae_map h.measurable.aemeasurable h1] with z hz
  simp only [hd, PiLp.inner_apply, Fin.sum_univ_two, cons_val_zero, cons_val_one,
    cons_val_fin_one, RCLike.inner_apply, conj_trivial] at hz
  linarith

/-- The covariance of a time with itself is the variance of state evolution. -/
theorem csStateCovariance_self (hμx : ∀ᵐ x ∂μx, |x| ≤ R)
    (hη : ∀ t, LipschitzWith (L t) (η t)) {v α : ℝ} (hv : 0 ≤ v) (hα : 0 ≤ α) (t : ℕ) :
    csStateCovariance μx v α η (t + 1) (t + 1) = csStateEvolution μx v α η t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have hc : csStateCovariance μx v α η t t =
        Nat.casesOn t 0 (csStateEvolution μx v α η) := by
      cases t with
      | zero => exact csStateCovariance_zero_left ..
      | succ t => exact ih t t.lt_succ_self
    have hS := posSemidef_csStateCovariance hμx hη hv hα t t
    rw [csStateCovariance_succ_succ]
    rw [hc] at hS ⊢
    have h := csStateEvolution_eq_integral_csAmpError hη v α t hS 0 (by cases t <;> rfl)
    rw [← h]
    congr 2
    refine integral_congr_ae ((Measure.quasiMeasurePreserving_snd.ae
      (ae_eq_of_multivariateGaussian_const hS)).mono fun q hq => ?_)
    simp only [hq]

/-- The recursion for `csStateCovariance`, read on a Gaussian vector carrying the noises at all
the times before `T`. -/
private theorem csStateCovariance_succ_succ_eq_integral_fin (hη : ∀ t, LipschitzWith (L t) (η t))
    {v α : ℝ} {T : ℕ}
    (hT : (Matrix.of fun i j : Fin T => csStateCovariance μx v α η i j).PosSemidef)
    (hdiag : ∀ s : Fin T, csStateCovariance μx v α η s s =
      Nat.casesOn (s : ℕ) 0 (csStateEvolution μx v α η)) (s t : Fin T) :
    csStateCovariance μx v α η (s + 1) (t + 1) =
      v + α * ∫ q, csAmpError η s q.1 (q.2 s) * csAmpError η t q.1 (q.2 t) ∂μx.prod
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin T))
          (Matrix.of fun i j : Fin T => csStateCovariance μx v α η i j)) := by
  set Γ := Matrix.of fun i j : Fin T => csStateCovariance μx v α η i j with hΓ
  have h := (MeasurePreserving.id μx).prod
    (measurePreserving_reindex_multivariateGaussian hT ![s, t])
  have hmat : Γ.submatrix ![s, t] ![s, t] =
      !![Nat.casesOn (s : ℕ) 0 (csStateEvolution μx v α η), csStateCovariance μx v α η s t;
        csStateCovariance μx v α η s t,
        Nat.casesOn (t : ℕ) 0 (csStateEvolution μx v α η)] := by
    ext i j
    fin_cases i <;> fin_cases j
    exacts [hdiag s, rfl, csStateCovariance_comm .., hdiag t]
  have h0 (n : ℕ) (i : Fin 2) := measurable_csAmpError (fun t => (hη t).continuous.measurable) n
    (measurable_fst (α := ℝ) (β := EuclideanSpace ℝ (Fin 2)))
    (z := fun q => q.2 i) (by fun_prop)
  have hF : Measurable fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      csAmpError η s q.1 (q.2 0) * csAmpError η t q.1 (q.2 1) := (h0 s 0).mul (h0 t 1)
  rw [csStateCovariance_succ_succ, ← hmat, ← h.map_eq,
    integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]
  rfl

/-- One step of the induction for the positive semidefiniteness of `csStateCovariance`: the
covariances up to time `T + 1` form a Gram matrix if those up to time `T` form a covariance
matrix. -/
private theorem posSemidef_csStateCovariance_fin_succ (hμx : ∀ᵐ x ∂μx, |x| ≤ R)
    (hη : ∀ t, LipschitzWith (L t) (η t)) {v α : ℝ} (hv : 0 ≤ v) (hα : 0 ≤ α) (T : ℕ)
    (hT : (Matrix.of fun i j : Fin T => csStateCovariance μx v α η i j).PosSemidef) :
    (Matrix.of fun i j : Fin (T + 1) => csStateCovariance μx v α η i j).PosSemidef := by
  set Γ := Matrix.of fun i j : Fin T => csStateCovariance μx v α η i j with hΓ
  set m := μx.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin T)) Γ) with hm
  set f : Fin (T + 1) → ℝ × EuclideanSpace ℝ (Fin T) → ℝ :=
    Fin.cases (fun _ => 0) fun s q => csAmpError η s q.1 (q.2 s) with hf
  set u : Fin (T + 1) → ℝ := Fin.cases 0 fun _ => 1 with hu
  have hfL (i : Fin (T + 1)) : MemLp (f i) 2 m := by
    induction i using Fin.cases with
    | zero => exact MemLp.zero
    | succ s =>
      exact (memLp_csAmpError hμx hη (s : ℕ) Γ s).ae_eq (ae_of_all _ fun q => rfl)
  have hdiag (s : Fin T) : csStateCovariance μx v α η s s =
      Nat.casesOn (s : ℕ) 0 (csStateEvolution μx v α η) := by
    cases (s : ℕ) with
    | zero => exact csStateCovariance_zero_left ..
    | succ n => exact csStateCovariance_self hμx hη hv hα n
  have hpair (s t : Fin T) : csStateCovariance μx v α η (s + 1) (t + 1) =
      v + α * ∫ q, f s.succ q * f t.succ q ∂m :=
    csStateCovariance_succ_succ_eq_integral_fin hη hT hdiag s t
  have hsum : (Matrix.of fun i j : Fin (T + 1) => csStateCovariance μx v α η i j) =
      v • vecMulVec u (star u) + α • Matrix.of fun i j => ∫ q, f i q * f j q ∂m := by
    ext i j
    induction i using Fin.cases with
    | zero => simp [hu, hf, vecMulVec_apply]
    | succ s =>
      induction j using Fin.cases with
      | zero => simp [hu, hf, vecMulVec_apply]
      | succ t => simp [hpair s t, hu, vecMulVec_apply]
  have hG : (Matrix.of fun i j => ∫ q, f i q * f j q ∂m).PosSemidef := by
    refine TauCeti.posSemidef_integral (μ := m)
      (M := fun q => Matrix.of fun i j => f i q * f j q)
      (ae_of_all _ fun q => ?_) fun i j => (hfL i).integrable_mul (hfL j)
    exact posSemidef_vecMulVec_self_star fun i => f i q
  rw [hsum]
  exact ((posSemidef_vecMulVec_self_star u).smul hv).add (hG.smul hα)

/-- **The covariances of state evolution over any family of times are positive semidefinite**, so
that they are the covariances of a Gaussian vector. -/
theorem posSemidef_of_csStateCovariance {A : Type*} [Finite A] (hμx : ∀ᵐ x ∂μx, |x| ≤ R)
    (hη : ∀ t, LipschitzWith (L t) (η t)) {v α : ℝ} (hv : 0 ≤ v) (hα : 0 ≤ α) (k : A → ℕ) :
    (Matrix.of fun a a' => csStateCovariance μx v α η (k a) (k a')).PosSemidef := by
  have h (T : ℕ) : (Matrix.of fun i j : Fin T => csStateCovariance μx v α η i j).PosSemidef := by
    induction T with
    | zero =>
      rw [Subsingleton.elim (Matrix.of fun i j : Fin 0 => csStateCovariance μx v α η i j) 0]
      exact PosSemidef.zero
    | succ T ih => exact posSemidef_csStateCovariance_fin_succ hμx hη hv hα T ih
  have _ := Fintype.ofFinite A
  have hk (a : A) : k a < univ.sup k + 1 := Nat.lt_succ_of_le (le_sup (mem_univ a))
  exact (h (univ.sup k + 1)).submatrix fun a => ⟨k a, hk a⟩

/-- The second moment of a centered Gaussian pair recentred by an independent variable. -/
private theorem integral_sub_mul_sub_prod_multivariateGaussian {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : MemLp (fun x : ℝ => x) 2 μ) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) :
    ∫ q, (q.2 0 - q.1) * (q.2 1 - q.1)
        ∂μ.prod (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S) =
      S 0 1 + ∫ x, x ^ 2 ∂μ := by
  set γ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) S with hγ
  have hz (i : Fin 2) : MemLp (fun z : EuclideanSpace ℝ (Fin 2) => z i) 2 γ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' IsGaussian.memLp_two_id
  have h0 (i : Fin 2) : ∫ z, z i ∂γ = 0 := by
    rw [hγ, TauCeti.Probability.integral_eval_multivariateGaussian, PiLp.zero_apply]
  have i1 := ((hz 0).integrable_mul (hz 1)).comp_snd μ
  have i2 := (hμ.integrable one_le_two).mul_prod ((hz 0).integrable one_le_two)
  have i3 := (hμ.integrable one_le_two).mul_prod ((hz 1).integrable one_le_two)
  have i4 := hμ.integrable_sq.comp_fst γ
  have e : ∫ q, (q.2 0 - q.1) * (q.2 1 - q.1) ∂μ.prod γ =
      ∫ q, q.2 0 * q.2 1 - q.1 * q.2 0 - q.1 * q.2 1 + q.1 ^ 2 ∂μ.prod γ :=
    integral_congr_ae (ae_of_all _ fun q => by ring)
  have h1 := integral_add ((i1.sub i2).sub i3) i4
  have h2 := integral_sub (i1.sub i2) i3
  have h3 := integral_sub i1 i2
  simp only [Pi.sub_apply, Pi.mul_apply] at h1 h2 h3
  have h4 (i : Fin 2) : ∫ q, q.1 * q.2 i ∂μ.prod γ = 0 := by
    have h := integral_prod_mul (μ := μ) (ν := γ) (fun x : ℝ => x)
      fun z : EuclideanSpace ℝ (Fin 2) => z i
    rw [h, h0, mul_zero]
  rw [e, h1, h2, h3, integral_fun_snd (fun z : EuclideanSpace ℝ (Fin 2) => z 0 * z 1),
    integral_fun_fst (fun x : ℝ => x ^ 2), h4, h4, hγ, integral_mul_eval_multivariateGaussian hS]
  simp

/-- One step of the chain on the side of the signal: if the covariance of the chain at the times
`2 a` and `2 b` is right, then so is the one at the times `2 a + 1` and `2 b + 1`. -/
private theorem rectAmpCovariance_cs_odd (hα : 0 ≤ α) (hμx : ∀ᵐ x ∂μx, |x| ≤ R)
    (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (a b : ℕ)
    (hab : (rectAmpCovariance μw μx 0 α (fun _ s q => q - max (-|R|) (min |R| s))
        (fun k s p => ite (k = 0) (-max (-|R|) (min |R| s))
          (η (k / 2 - 1) (max (-|R|) (min |R| s) - p) - max (-|R|) (min |R| s)))
        (2 * a) (2 * b)).2 = csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η a b) :
    (rectAmpCovariance μw μx 0 α (fun _ s q => q - max (-|R|) (min |R| s))
        (fun k s p => ite (k = 0) (-max (-|R|) (min |R| s))
          (η (k / 2 - 1) (max (-|R|) (min |R| s) - p) - max (-|R|) (min |R| s)))
        (2 * a + 1) (2 * b + 1)).1 =
      α * ∫ q, csAmpError η a q.1 (q.2 0) * csAmpError η b q.1 (q.2 1) ∂μx.prod
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
          !![Nat.casesOn a 0 (csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η),
              csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η a b;
            csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η a b,
              Nat.casesOn b 0 (csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η)]) := by
  set v := ∫ x, x ^ 2 ∂μw with hvdef
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  set gu : ℕ → ℝ → ℝ → ℝ := fun _ s q => q - max (-|R|) (min |R| s) with hgu
  set gv : ℕ → ℝ → ℝ → ℝ := fun k s p => ite (k = 0) (-max (-|R|) (min |R| s))
    (η (k / 2 - 1) (max (-|R|) (min |R| s) - p) - max (-|R|) (min |R| s)) with hgv
  set S := rectAmpStateEvolution μw μx 0 α gu gv with hS
  have hSv (a : ℕ) : (S (2 * a)).2.2 ^ 2 =
      Nat.casesOn (motive := fun _ => ℝ) a 0 (csStateEvolution μx v α η) := by
    cases a with
    | zero => simp [hS, rectAmpStateEvolution_zero]
    | succ a =>
      rw [show 2 * (a + 1) = 2 * a + 2 by ring, hS, hgu, hgv,
        rectAmpStateEvolution_cs hα hμx hμw a]
      exact Real.sq_sqrt (csStateEvolution_nonneg μx hv hα η a)
  have hg' (a : ℕ) (x p : ℝ) (hx : |x| ≤ R) :
      gv (2 * a) x ((S (2 * a)).2.1 * x + p) = csAmpError η a x (-p) := by
    cases a with
    | zero => simp [hgv, csAmpError, max_neg_abs_min_abs_eq_self hx]
    | succ a =>
      have h0 : (S (2 * a + 2)).2.1 = 0 := by
        rw [hS, rectAmpStateEvolution_succ]
        simp
      have hk : (2 * a + 2) / 2 - 1 = a := by omega
      rw [show 2 * (a + 1) = 2 * a + 2 by ring, h0]
      simp only [hgv, ite_eq_right (Nat.succ_ne_zero (2 * a + 1)), hk,
        max_neg_abs_min_abs_eq_self hx, zero_mul,
        zero_add, csAmpError, sub_eq_add_neg]
  rw [rectAmpCovariance_succ_succ, ← hS]
  dsimp only
  rw [hab, hSv, hSv]
  congr 1
  have hneg := (MeasurePreserving.id μx).prod (show MeasurePreserving (-·)
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
    !![Nat.casesOn a 0 (csStateEvolution μx v α η), csStateCovariance μx v α η a b;
      csStateCovariance μx v α η a b, Nat.casesOn b 0 (csStateEvolution μx v α η)])
      (multivariateGaussian 0
    !![Nat.casesOn a 0 (csStateEvolution μx v α η), csStateCovariance μx v α η a b;
      csStateCovariance μx v α η a b, Nat.casesOn b 0 (csStateEvolution μx v α η)]) from
      ⟨measurable_neg, IsGaussian.map_neg_eq_self _ integral_id_multivariateGaussian⟩)
  refine Eq.trans ?_ (hneg.integral_comp ((MeasurableEquiv.refl ℝ).prodCongr
    (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 2)))).measurableEmbedding
      fun q => csAmpError η a q.1 (q.2 0) * csAmpError η b q.1 (q.2 1))
  refine integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae hμx).mono fun q hq => ?_)
  simp only [Prod.map_fst, Prod.map_snd, id_eq, PiLp.neg_apply, hg' a _ _ hq, hg' b _ _ hq]

/-- One step of the chain on the side of the measurements. -/
private theorem rectAmpCovariance_cs_even (hα : 0 ≤ α) (hμx : ∀ᵐ x ∂μx, |x| ≤ R)
    (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hη : IsAmpDenoiser η η' L M) (s t : ℕ)
    (hst : (rectAmpCovariance μw μx 0 α (fun _ s q => q - max (-|R|) (min |R| s))
        (fun k s p => ite (k = 0) (-max (-|R|) (min |R| s))
          (η (k / 2 - 1) (max (-|R|) (min |R| s) - p) - max (-|R|) (min |R| s)))
        (2 * s) (2 * t)).2 = csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η s t) :
    (rectAmpCovariance μw μx 0 α (fun _ s q => q - max (-|R|) (min |R| s))
        (fun k s p => ite (k = 0) (-max (-|R|) (min |R| s))
          (η (k / 2 - 1) (max (-|R|) (min |R| s) - p) - max (-|R|) (min |R| s)))
        (2 * s + 1 + 1) (2 * t + 1 + 1)).2 =
      csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η (s + 1) (t + 1) := by
  have h1 := rectAmpCovariance_cs_odd hα hμx hμw s t hst
  set v := ∫ x, x ^ 2 ∂μw with hvdef
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  set τ := csStateEvolution μx v α η with hτ
  set gu : ℕ → ℝ → ℝ → ℝ := fun _ s q => q - max (-|R|) (min |R| s) with hgu
  set gv : ℕ → ℝ → ℝ → ℝ := fun k s p => ite (k = 0) (-max (-|R|) (min |R| s))
    (η (k / 2 - 1) (max (-|R|) (min |R| s) - p) - max (-|R|) (min |R| s)) with hgv
  set S := rectAmpStateEvolution μw μx 0 α gu gv with hS
  set C := rectAmpCovariance μw μx 0 α gu gv with hC
  obtain ⟨hg, hf⟩ := isAmpSideDenoiser_cs R hη
  have hsq (a : ℕ) : (S (2 * a + 1)).1.2 ^ 2 = τ a - v := by
    have hself : C (2 * a + 1) (2 * a + 1) = ((S (2 * a + 1)).1.2 ^ 2, (S (2 * a + 1)).2.2 ^ 2) :=
      rectAmpCovariance_self (μu := μw) (μv := μx) (lam := 0) (α := α) (gu := gu) (gv := gv) hα
        hg.measurable hf.measurable _
    have h : (C (2 * a) (2 * a)).2 = csStateCovariance μx v α η a a := by
      cases a with
      | zero => simp [hC]
      | succ a =>
        rw [csStateCovariance_self hμx hη.lipschitzWith hv hα, show 2 * (a + 1) = 2 * a + 2 by
            ring, hC,
          rectAmpCovariance_self (μu := μw) (μv := μx) (lam := 0) (α := α) (gu := gu) (gv := gv)
            hα hg.measurable hf.measurable, hgu, hgv]
        rw [rectAmpStateEvolution_cs hα hμx hμw a]
        exact Real.sq_sqrt (csStateEvolution_nonneg μx hv hα η a)
    rw [show (S (2 * a + 1)).1.2 ^ 2 = (C (2 * a + 1) (2 * a + 1)).1 by rw [hself],
      rectAmpCovariance_cs_odd hα hμx hμw a a h, eq_sub_iff_add_eq, add_comm, ← hvdef,
      ← csStateCovariance_succ_succ, csStateCovariance_self hμx hη.lipschitzWith hv hα]
  have hSm (a : ℕ) : (S (2 * a + 1)).1.1 = 0 := by
    rw [hS, rectAmpStateEvolution_succ]
    simp
  have hN := posSemidef_csStateCovariance hμx hη.lipschitzWith hv hα s t
  have h00 := csStateEvolution_eq_integral_csAmpError (μx := μx) hη.lipschitzWith v α s hN 0
    (by cases s <;> rfl)
  have h11 := csStateEvolution_eq_integral_csAmpError (μx := μx) hη.lipschitzWith v α t hN 1
    (by cases s <;> cases t <;> rfl)
  have hPSD : (!![τ s - v, (C (2 * s + 1) (2 * t + 1)).1;
      (C (2 * s + 1) (2 * t + 1)).1, τ t - v]).PosSemidef := by
    have h := posSemidef_add_mul_integral_mul (memLp_csAmpError hμx hη.lipschitzWith s
      _ 0) (memLp_csAmpError hμx hη.lipschitzWith t
      (!![Nat.casesOn s 0 τ, csStateCovariance μx v α η s t;
        csStateCovariance μx v α η s t, Nat.casesOn t 0 τ]) 1) le_rfl hα
    simp only [zero_add] at h
    rw [← h1, eq_sub_of_add_eq' h00, eq_sub_of_add_eq' h11] at h
    exact h
  have hw : MemLp (fun x : ℝ => x) 2 μw := .of_bound measurable_id.aestronglyMeasurable R hμw
  rw [hC, rectAmpCovariance_succ_succ, ← hC, ← hS]
  dsimp only
  rw [hsq, hsq, csStateCovariance_succ_succ, ← hτ, ← h1, add_comm v, hvdef]
  refine Eq.trans ?_ (integral_sub_mul_sub_prod_multivariateGaussian hw hPSD)
  refine integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae hμw).mono fun q hq => ?_)
  simp only [hgu, hSm, zero_mul, zero_add, max_neg_abs_min_abs_eq_self hq]

/-- The covariances of the chain at the even times are those of compressed sensing. -/
private theorem rectAmpCovariance_cs (hα : 0 ≤ α) (hμx : ∀ᵐ x ∂μx, |x| ≤ R)
    (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hη : IsAmpDenoiser η η' L M) (s t : ℕ) :
    (rectAmpCovariance μw μx 0 α (fun _ s q => q - max (-|R|) (min |R| s))
        (fun k s p => ite (k = 0) (-max (-|R|) (min |R| s))
          (η (k / 2 - 1) (max (-|R|) (min |R| s) - p) - max (-|R|) (min |R| s)))
        (2 * s) (2 * t)).2 =
      csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η s t := by
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
    cases t with
    | zero => simp
    | succ t => exact rectAmpCovariance_cs_even hα hμx hμw hη s t (ih t)

/-- A pseudo-Lipschitz test function of the effective observations, read on the chain. -/
private theorem pseudoLipschitz_cs {A : Type*} [Fintype A] (R : ℝ) {ψ : (A → ℝ) × ℝ → ℝ}
    {Cψ : ℝ} (hC : 0 ≤ Cψ) (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖)
    {c : ℝ} (hc : |c| ≤ |R|) (p p' : A → ℝ) :
    |ψ (fun a => c - p a, c)| ≤
        Cψ * (2 + 2 * Fintype.card A * R ^ 2) * (1 + ∑ a, p a ^ 2) ∧
      |ψ (fun a => c - p a, c) - ψ (fun a => c - p' a, c)| ≤
        Lψ * (1 + 2 * |R|) * (1 + ‖p‖ + ‖p'‖) * ‖p - p'‖ := by
  have hc2 : c ^ 2 ≤ R ^ 2 := sq_le_sq.2 hc
  constructor
  · refine (hψC _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have h : ∑ a, (c - p a) ^ 2 ≤ 2 * Fintype.card A * R ^ 2 + 2 * ∑ a, p a ^ 2 := by
      refine (sum_le_sum fun a _ => show (c - p a) ^ 2 ≤ 2 * R ^ 2 + 2 * p a ^ 2 by
        nlinarith [sq_nonneg (c + p a)]).trans_eq ?_
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
        ← mul_sum]
      ring
    have h0 : 0 ≤ ∑ a, p a ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card A)) (sq_nonneg R))
      h0]
  · refine (hψL _ _ _).trans ?_
    have h1 : ‖(fun a => c - p a) - fun a => c - p' a‖ = ‖p - p'‖ := by
      rw [norm_sub_rev p]
      exact congrArg _ (funext fun a => sub_sub_sub_cancel_left _ _ _)
    have h2 (q : A → ℝ) : ‖fun a => c - q a‖ ≤ |R| + ‖q‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
      exact (norm_sub_le _ _).trans (add_le_add hc (norm_le_pi_norm q a))
    rw [h1, mul_assoc (Lψ : ℝ) (1 + 2 * |R|)]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ Lψ.coe_nonneg) (norm_nonneg _)
    nlinarith [h2 p, h2 p', norm_nonneg p, norm_nonneg p', abs_nonneg R,
      mul_nonneg (abs_nonneg R) (norm_nonneg p), mul_nonneg (abs_nonneg R) (norm_nonneg p')]

/-- The integral in the limit of the chain is the one of compressed sensing. -/
private theorem integral_chain_cs {A : Type*} [Fintype A] [DecidableEq A]
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (S : Matrix A A ℝ) (ψ : (A → ℝ) × ℝ → ℝ) (m : A → ℝ)
    (hm : ∀ a, m a = 0) :
    ∫ q, ψ (fun a => max (-|R|) (min |R| q.1) - (m a * q.1 + q.2 a), max (-|R|) (min |R| q.1))
        ∂μx.prod (multivariateGaussian (0 : EuclideanSpace ℝ A) S) =
      ∫ q, ψ (fun a => q.1 + q.2 a, q.1) ∂μx.prod (multivariateGaussian (0 : EuclideanSpace ℝ A) S)
    := by
  have hneg := (MeasurePreserving.id μx).prod (show MeasurePreserving (-·)
    (multivariateGaussian 0 S) (multivariateGaussian 0 S) from
      ⟨measurable_neg, IsGaussian.map_neg_eq_self _ integral_id_multivariateGaussian⟩)
  refine Eq.trans ?_ (hneg.integral_comp ((MeasurableEquiv.refl ℝ).prodCongr
    (MeasurableEquiv.neg (EuclideanSpace ℝ A))).measurableEmbedding
      fun q => ψ (fun a => q.1 + q.2 a, q.1))
  refine integral_congr_ae ((Measure.quasiMeasurePreserving_fst.ae hμx).mono fun q hq => ?_)
  simp only [Prod.map_fst, Prod.map_snd, id_eq, PiLp.neg_apply, hm,
    max_neg_abs_min_abs_eq_self hq, zero_mul,
    zero_add, sub_eq_add_neg]

/-- **State evolution for compressed sensing at several times** (Bayati and Montanari, lasso risk,
Theorem 4.2, which treats two times): when `d / n → α > 0`, the
empirical average of a pseudo-Lipschitz function of finitely many effective observations
`Aᵀ z^(k a) + x^(k a)` and the signal `x₀` converges in probability to its expectation under
`((X + Z a)ₐ, X)`, where `Z` is a centered Gaussian vector with the covariances
`csStateCovariance`. -/
theorem tendsto_measureReal_csAmp_joint (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hη : IsAmpDenoiser η η' L M)
    {A : Type*} [Fintype A] [DecidableEq A] (k : A → ℕ)
    {ψ : (A → ℝ) × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + ∑ a, x a ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + ‖x‖ + ‖x'‖) * ‖x - x'‖)
    {ε : ℝ} (hε : 0 < ε) :
    letI W := fun (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) =>
      Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
    letI Γ := Matrix.of fun a a' =>
      csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η (k a + 1) (k a' + 1)
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ j, ψ (fun a => csAmpObservation (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' (k a) j,
            p.1.2 j) -
        ∫ q, ψ (fun a => q.1 + q.2 a, q.1)
          ∂μx.prod (multivariateGaussian 0 Γ)|}) atTop (𝓝 0) := by
  set c : ℝ → ℝ := fun s => max (-|R|) (min |R| s) with hcdef
  obtain ⟨hg, hf⟩ := isAmpSideDenoiser_cs R hη
  have hcm : Measurable c := by fun_prop
  have h := tendsto_measureReal_rectAmpField_snd_joint (μu := μw) (μv := μx) (lam := 0) hα hn hmn
    hμw hμx hg hf (fun a => 2 * k a + 2) (ψ := fun q => ψ (fun a => c q.2 - q.1 a, c q.2))
    (hψm.comp (by fun_prop)) (Cψ := Cψ * (2 + 2 * Fintype.card A * R ^ 2)) (by positivity)
    (fun p s => (pseudoLipschitz_cs R hC hψC hψL (abs_max_neg_abs_min_abs_le R s) p p).1)
    (Lψ := Lψ * (1 + 2 * ‖R‖₊))
    (fun p p' s => by
      push_cast [Real.norm_eq_abs R]
      exact (pseudoLipschitz_cs R hC hψC hψL (abs_max_neg_abs_min_abs_le R s) p p').2) hε
  have hΓ : (Matrix.of fun a a' => (rectAmpCovariance μw μx 0 α (fun _ s q => q - c s)
      (fun k s p => ite (k = 0) (-c s) (η (k / 2 - 1) (c s - p) - c s))
      (2 * k a + 2) (2 * k a' + 2)).2) =
      Matrix.of fun a a' =>
        csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η (k a + 1) (k a' + 1) := by
    ext a a'
    exact rectAmpCovariance_cs hα.le hμx hμw hη (k a + 1) (k a' + 1)
  rw [hΓ, integral_chain_cs hμx _ ψ _ fun a => by
    rw [rectAmpStateEvolution_cs hα.le hμx hμw (k a)]] at h
  refine h.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with N hN
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  have hwR : ∀ᵐ f ∂Measure.pi fun _ : ι N => μw, ∀ i, |f i| ≤ R :=
    ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (μ := fun _ : ι N => μw) i).ae hμw
  have hxR : ∀ᵐ f ∂Measure.pi fun _ : κ N => μx, ∀ j, |f j| ≤ R :=
    ae_all_iff.2 fun j => (Measure.quasiMeasurePreserving_eval (μ := fun _ : κ N => μx) j).ae hμx
  have hdata : ∀ᵐ p ∂(Measure.pi fun _ : ι N => μw).prod (Measure.pi fun _ : κ N => μx),
      (∀ i, |p.1 i| ≤ R) ∧ ∀ j, |p.2 j| ≤ R :=
    (Measure.quasiMeasurePreserving_fst.ae hwR).and (Measure.quasiMeasurePreserving_snd.ae hxR)
  filter_upwards [(Measure.quasiMeasurePreserving_fst
    (ν := stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).ae hdata] with p hp
  have key (t : ℕ) := (rectAmpField_cs hN (fun i j => p.2 (i, j)) hp.1 hp.2 η η' t).2.1
  have e : (Fintype.card (κ N) : ℝ)⁻¹ * ∑ j, ψ (fun a => c (p.1.2 j) -
        (rectAmpField 0 (fun _ s q => q - c s)
          (fun k s p => ite (k = 0) (-c s) (η (k / 2 - 1) (c s - p) - c s)) (fun _ _ _ => 1)
          (fun k s p => ite (k = 0) 0 (-η' (k / 2 - 1) (c s - p))) p.1.1 p.1.2
          (fun i j => p.2 (i, j)) (2 * k a + 2)).2 j, c (p.1.2 j)) =
      (Fintype.card (κ N) : ℝ)⁻¹ * ∑ j, ψ (fun a => csAmpObservation
        (Matrix.of fun i j => p.2 (i, j) / √(Fintype.card (ι N)))
        ((Matrix.of fun i j => p.2 (i, j) / √(Fintype.card (ι N))) *ᵥ p.1.2 + p.1.1) η η' (k a) j,
          p.1.2 j) := by
    refine congrArg _ (sum_congr rfl fun j _ => ?_)
    rw [show c (p.1.2 j) = p.1.2 j from max_neg_abs_min_abs_eq_self (hp.2 j)]
    refine congrArg (fun y : A → ℝ => ψ (y, p.1.2 j)) (funext fun a => ?_)
    rw [key (k a), Pi.sub_apply, sub_sub_cancel]
  exact iff_of_eq (congrArg (fun z => ε ≤ |z - ∫ q, ψ (fun a => q.1 + q.2 a, q.1)
    ∂μx.prod (multivariateGaussian 0
      (Matrix.of fun a a' =>
        csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η (k a + 1) (k a' + 1)))|) e)

/-- **State evolution for compressed sensing** (Donoho, Maleki and Montanari; Bayati and
Montanari, Theorem 2): when `d / n → α > 0`, the empirical average of a pseudo-Lipschitz function
of the effective observation `Aᵀ z^t + x^t` and the signal `x₀` converges in probability to its
expectation under `(X + τ t Z, X)`. Here `n = card (ι N)`, `d = card (κ N)`, `A = ξ / √n` and
`y = A x₀ + w`. -/
theorem tendsto_measureReal_csAmp (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hη : IsAmpDenoiser η η' L M) (t : ℕ)
    {ψ : ℝ × ℝ → ℝ} (hψm : Measurable ψ) {Cψ : ℝ} (hC : 0 ≤ Cψ)
    (hψC : ∀ x v, |ψ (x, v)| ≤ Cψ * (1 + x ^ 2)) {Lψ : ℝ≥0}
    (hψL : ∀ x x' v, |ψ (x, v) - ψ (x', v)| ≤ Lψ * (1 + |x| + |x'|) * |x - x'|)
    {ε : ℝ} (hε : 0 < ε) :
    letI τ := √(csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t)
    letI W := fun (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) =>
      Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ j, ψ (csAmpObservation (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' t j, p.1.2 j) -
        ∫ q, ψ (q.1 + τ * q.2, q.1) ∂μx.prod (gaussianReal 0 1)|}) atTop (𝓝 0) := by
  have hv : 0 ≤ ∫ x, x ^ 2 ∂μw := integral_nonneg fun _ => sq_nonneg _
  have h := tendsto_measureReal_csAmp_joint hα hn hmn hμx hμw hη (fun _ : Unit => t)
    (ψ := fun q => ψ (q.1 (), q.2)) (hψm.comp (by fun_prop)) hC
    (fun x v => by simpa using hψC (x ()) v) (fun x x' v => pseudoLipschitz_unit hψL x x' v) hε
  have hS : (Matrix.of fun _ _ : Unit =>
      csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η (t + 1) (t + 1)) =
      diagonal fun _ => csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t := by
    ext a b
    simp [csStateCovariance_self hμx hη.lipschitzWith hv hα.le]
  have hPSD : (diagonal fun _ : Unit =>
      csStateEvolution μx (∫ x, x ^ 2 ∂μw) α η t).PosSemidef :=
    PosSemidef.diagonal fun _ => csStateEvolution_nonneg μx hv hα.le η t
  have hI := integral_prod_multivariateGaussian_eval (μx := μx) hPSD ()
    (F := fun q => ψ (q.1 + q.2, q.1)) (hψm.comp (by fun_prop))
  rw [diagonal_apply_eq] at hI
  simp only [hS, hI] at h
  exact h

/-- **The increments of the iteration**: `d⁻¹ ‖x^(s+1) - x^(t+1)‖²` converges in probability to
`E (η s (X + Z s) - η t (X + Z t))²`, where the covariances of `(Z s, Z t)` are
`csStateCovariance`. -/
theorem tendsto_measureReal_csAmp_increment (hα : 0 < α)
    {ι κ : ℕ → Type*} [∀ N, Fintype (ι N)] [∀ N, Fintype (κ N)]
    (hn : Tendsto (fun N => Fintype.card (ι N)) atTop atTop)
    (hmn : Tendsto (fun N => (Fintype.card (κ N) : ℝ) / Fintype.card (ι N)) atTop (𝓝 α))
    (hμx : ∀ᵐ x ∂μx, |x| ≤ R) (hμw : ∀ᵐ x ∂μw, |x| ≤ R) (hη : IsAmpDenoiser η η' L M) (s t : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    letI W := fun (N : ℕ) (ξ : EuclideanSpace ℝ (ι N × κ N)) =>
      Matrix.of fun i j => ξ (i, j) / √(Fintype.card (ι N))
    letI Γ := Matrix.of fun a a' : Fin 2 =>
      csStateCovariance μx (∫ x, x ^ 2 ∂μw) α η (![s, t] a + 1) (![s, t] a' + 1)
    Tendsto (fun N => (((Measure.pi fun _ : ι N => μw).prod
        (Measure.pi fun _ : κ N => μx)).prod
          (stdGaussian (EuclideanSpace ℝ (ι N × κ N)))).real
      {p | ε ≤ |(Fintype.card (κ N) : ℝ)⁻¹ *
          ∑ j, ((csAmp (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' (s + 1)).1 j -
            (csAmp (W N p.2) (W N p.2 *ᵥ p.1.2 + p.1.1) η η' (t + 1)).1 j) ^ 2 -
        ∫ q, (η s (q.1 + q.2 0) - η t (q.1 + q.2 1)) ^ 2
          ∂μx.prod (multivariateGaussian 0 Γ)|}) atTop (𝓝 0) := by
  obtain ⟨C, hC, K, hg, hl⟩ := exists_pseudoLipschitz_sq_sub_apply (S := ℝ)
    (hη.lipschitzWith s) (hη.lipschitzWith t) (0 : Fin 2) 1
  have hm := hη.measurable
  have h := tendsto_measureReal_csAmp_joint hα hn hmn hμx hμw hη ![s, t]
    (ψ := fun q => (η s (q.1 0) - η t (q.1 1)) ^ 2)
    ((((hm s).comp (by fun_prop)).sub ((hm t).comp (by fun_prop))).pow_const 2) hC hg hl hε
  simpa only [csAmp_succ_fst, cons_val_zero, cons_val_one, cons_val_fin_one] using h

end Limit

end ProbabilityTheory
