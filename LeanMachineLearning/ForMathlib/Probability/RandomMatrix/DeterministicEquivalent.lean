/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RidgeResolvent
public import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.CauchySchwarz
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.QuadraticFormVariance

/-!
# The deterministic equivalent of a sample covariance resolvent

Independent samples `xᵢ`, `i : ι`, in `ℝ^d` with a common second moment matrix `S`, whose quadratic
forms `xᵢᵀ C xᵢ` have mean `tr (C S)` and variance at most `v ‖C‖²`. With `n = |ι|` and `λ > 0`, the
resolvent `G = (n⁻¹ ∑ᵢ xᵢ xᵢᵀ + λ)⁻¹` of the sample covariance is close, in normalised trace
against any bounded matrix `A`, to the deterministic matrix `(ν / λ) (S + ν)⁻¹`, where `ν > 0`
solves `ν - λ = ν tr (S (S + ν)⁻¹) / n`.

The samples need not be identically distributed. The bound is explicit at every size, and it
vanishes when `d` and `n` are comparable and `v = o(d²)`. For `xᵢ = B zᵢ` with independent entries
of mean `0`, variance `1` and fourth moment at most `3 + κ` one has `S = B Bᵀ` and
`v = (2 + κ) d ‖S‖²`.

## Main results

* `ProbabilityTheory.integral_sq_trace_resolvent_sub_le`: the mean square error.
* `ProbabilityTheory.tendsto_integral_sq_trace_resolvent_sub`: it vanishes as `n → ∞` with
  `d / n` convergent and `v / d² → 0`.
* `ProbabilityTheory.integral_sq_trace_resolvent_sub_le_of_independent_entries` and
  `ProbabilityTheory.tendsto_integral_sq_trace_resolvent_sub_of_independent_entries`: the case
  `xᵢ = B zᵢ`.

## References

* J. W. Silverstein and Z. D. Bai, *On the empirical distribution of eigenvalues of a class of
  large dimensional random matrices*, Journal of Multivariate Analysis 54 (1995): the
  deterministic equivalent, quoted as Theorem 2 of B. Loureiro's lecture notes (equations
  (C.14) and (C.16)). The statement here differs: the spectral argument is a negative real number
  `-λ`, the test matrices are arbitrary bounded ones in normalised trace, the samples are any
  independent vectors with concentrating quadratic forms, and the bound holds at every finite
  size.
-/

@[expose] public section

open Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι] {lam s v : ℝ}

/-- The sample covariance matrix. -/
local notation "𝐒[" z "]" => ((Fintype.card ι : ℝ)⁻¹ • ∑ i, vecMulVec (z i) (z i))

/-- The resolvent of the sample covariance matrix. -/
local notation "𝐆[" z "]" => (𝐒[z] + lam • (1 : Matrix d d ℝ))⁻¹

omit [DecidableEq d] in
private theorem dotProduct_self_nonneg (v : d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

omit [DecidableEq d] [Fintype d] in
private theorem sampleCovariance_eq_update_add (z : ι → d → ℝ) (i : ι) :
    𝐒[z] = 𝐒[Function.update z i 0] +
      (Fintype.card ι : ℝ)⁻¹ • vecMulVec (z i) (z i) := by
  have h (j : ι) : vecMulVec (z j) (z j) =
      vecMulVec (Function.update z i 0 j) (Function.update z i 0 j) +
        if j = i then vecMulVec (z i) (z i) else 0 := by
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ,
    ite_eq_left (Finset.mem_univ i), smul_add]

/-- Removing one sample moves `tr (C G)` by at most `‖C‖ / λ`. -/
private theorem abs_trace_resolvent_sub_update_le (hlam : 0 < lam) (C : Matrix d d ℝ)
    (z : ι → d → ℝ) (i : ι) :
    |(C * 𝐆[z]).trace - (C * 𝐆[Function.update z i 0]).trace| ≤ ‖C‖ / lam := by
  rw [sampleCovariance_eq_update_add z i]
  exact
    (posSemidef_smul_sum_vecMulVec (by positivity) _).abs_trace_mul_inv_sub_le hlam
      (by positivity) C _

omit [DecidableEq ι] in
private theorem continuous_resolvent (hlam : 0 < lam) :
    Continuous fun z : ι → d → ℝ => 𝐆[z] :=
  continuous_inv_add_smul_one (by fun_prop)
    (fun z => posSemidef_smul_sum_vecMulVec (by positivity) z) hlam

private theorem continuous_resolvent_update (hlam : 0 < lam) (i : ι) :
    Continuous fun z : ι → d → ℝ => 𝐆[Function.update z i 0] :=
  (continuous_resolvent hlam).comp (f := fun z : ι → d → ℝ => Function.update z i 0)
    (continuous_id.update i continuous_const)

omit [DecidableEq ι] in
private theorem continuous_trace_resolvent (hlam : 0 < lam) (C : Matrix d d ℝ) :
    Continuous fun z : ι → d → ℝ => (C * 𝐆[z]).trace :=
  (continuous_const.matrix_mul (continuous_resolvent hlam)).matrix_trace

omit [DecidableEq ι] in
private theorem abs_trace_resolvent_le (hlam : 0 < lam) (C : Matrix d d ℝ) (z : ι → d → ℝ) :
    |(C * 𝐆[z]).trace| ≤ Fintype.card d * (‖C‖ * lam⁻¹) :=
  (abs_trace_mul_le _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (
      (posSemidef_smul_sum_vecMulVec (by positivity) z).l2_opNorm_inv_add_smul_one_le hlam)
        (norm_nonneg _))
    (Nat.cast_nonneg _))

/-- The mean square of `qᵢ - δ` which the two moment bounds give. -/
local notation "𝐕[" v ", " s ", " lam ", " n "]" =>
  3 / lam ^ 2 * ((v + s ^ 2) / n ^ 2 + s ^ 2 / n)

/-- The relative size of the error of one term of the trace identity, in dimension `p`. -/
local notation "𝛈[" v ", " s ", " lam ", " p ", " n "]" =>
  √((s ^ 2 + v / p ^ 2) * 𝐕[v, s, lam, n]) + s / p

/-- The second moment of the squared norm of one sample. -/
private theorem integral_sq_dotProduct_self_le [Nonempty d] {P : Measure (d → ℝ)}
    [IsProbabilityMeasure P] {S : Matrix d d ℝ}
    (hmean : ∀ C : Matrix d d ℝ, ∫ w, w ⬝ᵥ (C *ᵥ w) ∂P = (C * S).trace)
    (h4 : MemLp (fun w => w ⬝ᵥ w) 2 P)
    (hvar : ∀ C : Matrix d d ℝ, ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S).trace) ^ 2 ∂P ≤ v * ‖C‖ ^ 2)
    (hs : ‖S‖ ≤ s) :
    ∫ w, (w ⬝ᵥ w) ^ 2 ∂P ≤ v + (Fintype.card d * s) ^ 2 := by
  have hm : ∫ w, w ⬝ᵥ w ∂P = S.trace := by simpa using hmean 1
  have hv := hvar 1
  simp only [one_mulVec, Matrix.one_mul, norm_one, one_pow, mul_one] at hv
  have hsplit : ∫ w, (w ⬝ᵥ w) ^ 2 ∂P = ∫ w, (w ⬝ᵥ w - S.trace) ^ 2 ∂P + S.trace ^ 2 := by
    have h := variance_eq_sub h4
    rw [variance_eq_integral h4.aestronglyMeasurable.aemeasurable, hm] at h
    simp only [Pi.pow_apply] at h
    linarith
  rw [hsplit, ← sq_abs S.trace]
  exact add_le_add hv (pow_le_pow_left₀ (abs_nonneg _) ((abs_trace_le _).trans
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))) 2)

section Samples

variable {ρ : ι → Measure (d → ℝ)} [∀ i, IsProbabilityMeasure (ρ i)] {S : Matrix d d ℝ}

/-- The joint law of the independent samples. -/
local notation "π" => Measure.pi ρ

omit [Fintype d] [DecidableEq d] in
/-- Independence of a sample from the others: integrate the sample first. -/
private theorem integral_eval_update {F : (d → ℝ) → (ι → d → ℝ) → ℝ} (i : ι)
    (hF : Integrable (fun z => F (z i) (Function.update z i 0)) π) :
    ∫ z, F (z i) (Function.update z i 0) ∂π =
      ∫ z, ∫ w, F w (Function.update z i 0) ∂ρ i ∂π := by
  have h := integral_pi_update_eq_integral_update ρ i
    (ρ i) (f := fun z => F (z i) (Function.update z i 0))
    (by simpa only [Function.update_eq_self] using hF)
  simpa only [Function.update_eq_self, Function.update_self, Function.update_idem] using h

omit [DecidableEq ι] in
private theorem integrable_trace_resolvent (hlam : 0 < lam) (C : Matrix d d ℝ) :
    Integrable (fun z => (C * 𝐆[z]).trace) π :=
  .of_bound (continuous_trace_resolvent hlam C).aestronglyMeasurable _
    (.of_forall (abs_trace_resolvent_le hlam C))

omit [DecidableEq ι] in
/-- **Concentration of the resolvent trace** (Efron–Stein with one sample left out). -/
private theorem variance_trace_resolvent_le (hlam : 0 < lam) (C : Matrix d d ℝ) :
    variance (fun z => (C * 𝐆[z]).trace) π ≤ Fintype.card ι * (‖C‖ / lam) ^ 2 := by
  classical
  refine (variance_pi_le_sum_sq_of_abs_sub_le ρ
    (continuous_trace_resolvent hlam C).measurable
    (ψ := fun i z => (C * 𝐆[Function.update z i 0]).trace) (c := fun _ => ‖C‖ / lam)
    (fun i => ?_) (fun i z w => ?_) (fun i z => ?_)).trans_eq (by simp)
  · exact (continuous_const.matrix_mul
      (continuous_resolvent_update hlam i)).matrix_trace.measurable
  · simp only [Function.update_idem]
  · exact abs_trace_resolvent_sub_update_le hlam C z i

omit [DecidableEq d] [DecidableEq ι] in
private theorem memLp_sample (h4 : ∀ i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ i)) (i : ι) :
    MemLp (fun z : ι → d → ℝ => z i ⬝ᵥ z i) 2 π :=
  (h4 i).comp_measurePreserving (measurePreserving_eval ρ i)

omit [DecidableEq d] in
/-- A common second moment matrix is positive semidefinite. -/
theorem posSemidef_of_integral_quadForm {P : Measure (d → ℝ)}
    (hmean : ∀ C : Matrix d d ℝ, ∫ w, w ⬝ᵥ (C *ᵥ w) ∂P = (C * S).trace) : S.PosSemidef := by
  classical
  have htr (x y : d → ℝ) : (vecMulVec x y * S).trace = y ⬝ᵥ (S *ᵥ x) := by
    rw [vecMulVec_mul, trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec]
  have hform (x y w : d → ℝ) : w ⬝ᵥ (vecMulVec x y *ᵥ w) = (x ⬝ᵥ w) * (y ⬝ᵥ w) := by
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm w,
      mul_comm]
  refine .of_dotProduct_mulVec_nonneg (IsHermitian.ext fun a b => ?_) fun x => ?_
  · have h := hmean (vecMulVec (Pi.single a 1) (Pi.single b 1))
    have h' := hmean (vecMulVec (Pi.single b 1) (Pi.single a 1))
    simp only [hform, htr] at h h'
    simp only [mul_comm] at h'
    simpa using h.symm.trans h'
  · rw [star_trivial, ← htr, ← hmean]
    exact integral_nonneg fun w => by
      rw [hform]
      exact mul_self_nonneg _

private theorem continuous_quadForm_update (hlam : 0 < lam) (i : ι) :
    Continuous fun z : ι → d → ℝ =>
      (z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i)) := by
  have hx : Continuous fun z : ι → d → ℝ => z i :=
    continuous_apply i
  exact hx.dotProduct ((continuous_resolvent_update hlam i).matrix_mulVec hx)

private theorem abs_leaveOneOut_le (hlam : 0 < lam) (z : ι → d → ℝ) (i : ι) :
    |(z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i))| ≤
      lam⁻¹ * ((z i) ⬝ᵥ (z i)) := by
  refine (abs_dotProduct_mulVec_le _ _ _).trans ?_
  rw [Real.mul_self_sqrt (dotProduct_self_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    ((posSemidef_smul_sum_vecMulVec (by positivity) _).l2_opNorm_inv_add_smul_one_le hlam)
    (dotProduct_self_nonneg _)

/-- A quadratic form of a sample in a matrix of the other samples is at most
`‖M‖ / λ` times the squared norm of the sample. -/
private theorem abs_quadForm_update_le (hlam : 0 < lam) (M : Matrix d d ℝ) (z : ι → d → ℝ)
    (i : ι) :
    |(z i) ⬝ᵥ ((M * 𝐆[Function.update z i 0]) *ᵥ (z i))| ≤
      ‖M‖ * lam⁻¹ * ((z i) ⬝ᵥ (z i)) := by
  refine (abs_dotProduct_mulVec_le _ _ _).trans ?_
  rw [Real.mul_self_sqrt (dotProduct_self_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (dotProduct_self_nonneg _)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    (
      (posSemidef_smul_sum_vecMulVec (by positivity) _).l2_opNorm_inv_add_smul_one_le hlam)
        (norm_nonneg _))

private theorem memLp_quadForm_sub (h4 : ∀ i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ i))
    (hlam : 0 < lam) (i : ι) :
    MemLp (fun z => (z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i)) -
      (S * 𝐆[Function.update z i 0]).trace) 2 π := by
  refine MemLp.sub ((memLp_sample h4 i).of_le_mul (c := lam⁻¹)
    (continuous_quadForm_update hlam i).aestronglyMeasurable (.of_forall fun z => ?_)) ?_
  · exact (abs_leaveOneOut_le hlam z i).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.2 hlam.le))
  · exact .of_bound (continuous_const.matrix_mul
      (continuous_resolvent_update hlam i)).matrix_trace.aestronglyMeasurable _
      (.of_forall fun z => abs_trace_resolvent_le hlam _ _)

/-- The normalised quadratic form of a sample in its leave-one-out resolvent concentrates at the
expected normalised trace. -/
private theorem integral_sq_quadForm_sub_le
    (h4 : ∀ i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ i))
    (hvar : ∀ i (C : Matrix d d ℝ), ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S).trace) ^ 2 ∂ρ i ≤ v * ‖C‖ ^ 2)
    (hv : 0 ≤ v) (hlam : 0 < lam) (i : ι) :
    ∫ z, (z i ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ z i) -
        (S * 𝐆[Function.update z i 0]).trace) ^ 2 ∂π ≤ v * lam⁻¹ ^ 2 := by
  have hL := memLp_quadForm_sub (ρ := ρ) (S := S) h4 hlam i
  rw [integral_eval_update (F := fun w (z : ι → d → ℝ) =>
    (w ⬝ᵥ (𝐆[z] *ᵥ w) - (S * 𝐆[z]).trace) ^ 2) i hL.integrable_sq]
  refine (integral_mono_of_nonneg (.of_forall fun z => integral_nonneg fun w => sq_nonneg _)
    (integrable_const (v * lam⁻¹ ^ 2)) (.of_forall fun z => ?_)).trans_eq
    (by rw [integral_const]; simp)
  dsimp only
  refine le_trans (le_of_eq ?_) ((hvar i 𝐆[Function.update z i 0]).trans ?_)
  · rw [trace_mul_comm S]
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((posSemidef_smul_sum_vecMulVec (by positivity) _).l2_opNorm_inv_add_smul_one_le hlam) 2) hv

/-- The mean square of `qᵢ - δ`, where `qᵢ = xᵢᵀ G₋ᵢ xᵢ / n` and `δ = E tr (Σ G) / n`. -/
private theorem integral_sq_leaveOneOut_sub_le [Nonempty ι]
    (h4 : ∀ i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ i))
    (hvar : ∀ i (C : Matrix d d ℝ), ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S).trace) ^ 2 ∂ρ i ≤ v * ‖C‖ ^ 2)
    (hv : 0 ≤ v) (hs : ‖S‖ ≤ s) (hlam : 0 < lam) (i : ι) :
    ∫ z, ((z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i)) / Fintype.card ι -
        (∫ z', (S * 𝐆[z']).trace ∂π) / Fintype.card ι) ^ 2 ∂π ≤
      3 / lam ^ 2 * ((v + s ^ 2) / Fintype.card ι ^ 2 + s ^ 2 / Fintype.card ι) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  set m := ∫ z', (S * 𝐆[z']).trace ∂π with hm
  set Q := fun z : ι → d → ℝ => (z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i)) -
    (S * 𝐆[Function.update z i 0]).trace with hQ
  set F := fun z : ι → d → ℝ => (S * 𝐆[z]).trace - m with hF
  have hQ2 : ∫ z, Q z ^ 2 ∂π ≤ v * lam⁻¹ ^ 2 :=
    integral_sq_quadForm_sub_le h4 hvar hv hlam i
  have hF2 : ∫ z, F z ^ 2 ∂π ≤ n * (s / lam) ^ 2 := by
    have h := variance_trace_resolvent_le (ρ := ρ) hlam S
    rw [variance_eq_integral (continuous_trace_resolvent hlam _).aemeasurable] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (norm_nonneg _) hlam.le) (div_le_div_of_nonneg_right hs hlam.le) 2) hn0.le)
  have hFint : Integrable (fun z => F z ^ 2) π :=
    .of_bound (((continuous_trace_resolvent hlam _).sub continuous_const).pow 2
      ).aestronglyMeasurable ((Fintype.card d * (‖S‖ * lam⁻¹) + ‖m‖) ^ 2)
      (.of_forall fun z => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add (abs_trace_resolvent_le hlam _ z) le_rfl)) 2)
  have hQint : Integrable (fun z => Q z ^ 2) π := (memLp_quadForm_sub h4 hlam i).integrable_sq
  have hpt (z : ι → d → ℝ) : ((z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i)) / n -
      m / n) ^ 2 ≤ 3 / n ^ 2 * (Q z ^ 2 + (s / lam) ^ 2 + F z ^ 2) := by
    set D := (S * 𝐆[Function.update z i 0]).trace - (S * 𝐆[z]).trace with hD
    have hDle : |D| ≤ s / lam := by
      rw [hD, abs_sub_comm]
      exact (abs_trace_resolvent_sub_update_le hlam _ z i).trans
        (div_le_div_of_nonneg_right hs hlam.le)
    have hD2 : D ^ 2 ≤ (s / lam) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hDle 2
    have e : (z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i)) / n - m / n =
        (Q z + D + F z) / n := by
      simp only [hQ, hD, hF]
      ring
    rw [e, div_pow, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (Q z - D), sq_nonneg (Q z - F z), sq_nonneg (D - F z)]
  have hsum : Integrable (fun z => Q z ^ 2 + (s / lam) ^ 2) π := hQint.add (integrable_const _)
  refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
    ((hsum.add hFint).const_mul (3 / n ^ 2)) (.of_forall hpt)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add hsum hFint, integral_add hQint (integrable_const _),
    integral_const]
  simp only [probReal_univ, one_smul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hQ2 le_rfl) hF2)
    (by positivity)).trans_eq ?_
  field_simp

/-- The term of the trace identity which carries the fluctuation of `q` around `δ`. -/
private theorem integrable_and_abs_integral_mul_sub_div_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {y q N : Ω → ℝ} {δ K α γ : ℝ} (hδ : 0 ≤ δ) (hq0 : ∀ z, 0 ≤ q z) (hK : 0 ≤ K)
    (hyle : ∀ z, |y z| ≤ K * N z) (hy : AEStronglyMeasurable y μ)
    (hq : AEStronglyMeasurable q μ) (hN : MemLp N 2 μ) (hqL : MemLp (fun z => |q z - δ|) 2 μ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hN2 : ∫ z, N z ^ 2 ∂μ ≤ α ^ 2)
    (hq2 : ∫ z, |q z - δ| ^ 2 ∂μ ≤ γ ^ 2) :
    Integrable (fun z => y z * (δ - q z) / ((1 + q z) * (1 + δ))) μ ∧
      |∫ z, y z * (δ - q z) / ((1 + q z) * (1 + δ)) ∂μ| ≤ K * (α * γ) := by
  have hfle (z : Ω) : ‖y z * (δ - q z) / ((1 + q z) * (1 + δ))‖ ≤ K * (N z * |q z - δ|) := by
    have h1q : 1 ≤ (1 + q z) * (1 + δ) :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (hq0 z)) (le_add_of_nonneg_right hδ)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (one_pos.trans_le h1q), abs_sub_comm δ,
      ← mul_assoc]
    exact (div_le_self (by positivity) h1q).trans
      (mul_le_mul_of_nonneg_right (hyle z) (abs_nonneg _))
  have hNq : Integrable (fun z => N z * |q z - δ|) μ := hN.integrable_mul hqL
  have hmeas : AEStronglyMeasurable (fun z => y z * (δ - q z) / ((1 + q z) * (1 + δ))) μ :=
    ((hy.aemeasurable.mul (aemeasurable_const.sub hq.aemeasurable)).div
      ((aemeasurable_const.add hq.aemeasurable).mul aemeasurable_const)).aestronglyMeasurable
  refine ⟨(hNq.const_mul K).mono' hmeas (.of_forall hfle), ?_⟩
  refine (norm_integral_le_of_norm_le (hNq.const_mul _) (.of_forall hfle)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (abs_integral_mul_le_of_integral_sq_le hN hqL hα hγ hN2 hq2)) hK

/-- Independence of the sample left out: `xᵢᵀ M G₋ᵢ xᵢ` has the mean of `tr (Σ M G₋ᵢ)`. -/
private theorem integral_quadForm_update_sub_eq_zero (h4 : ∀ i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ i))
    (hmean : ∀ i (C : Matrix d d ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ i = (C * S).trace) (i : ι)
    (M : Matrix d d ℝ)
    (hint : Integrable (fun z => (z i) ⬝ᵥ ((M * 𝐆[Function.update z i 0]) *ᵥ (z i)) -
      (S * M * 𝐆[Function.update z i 0]).trace) π) :
    ∫ z, ((z i) ⬝ᵥ ((M * 𝐆[Function.update z i 0]) *ᵥ (z i)) -
      (S * M * 𝐆[Function.update z i 0]).trace) ∂π = 0 := by
  rw [integral_eval_update (F := fun w (z : ι → d → ℝ) => w ⬝ᵥ ((M * 𝐆[z]) *ᵥ w) -
    (S * M * 𝐆[z]).trace) i hint]
  refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
  have hL : Integrable (fun w => w ⬝ᵥ ((M * 𝐆[Function.update z i 0]) *ᵥ w))
      (ρ i) := by
    refine (((h4 i).integrable one_le_two).const_mul
      ‖M * 𝐆[Function.update z i 0]‖).mono' ?_ (.of_forall fun w => ?_)
    · exact (continuous_id.dotProduct
        (continuous_const.matrix_mulVec continuous_id)).aestronglyMeasurable
    · have h := abs_dotProduct_mulVec_le (M * 𝐆[Function.update z i 0]) w w
      rw [Real.mul_self_sqrt (dotProduct_self_nonneg _)] at h
      rwa [Real.norm_eq_abs]
  change ∫ w, (w ⬝ᵥ ((M * 𝐆[Function.update z i 0]) *ᵥ w) -
    (S * M * 𝐆[Function.update z i 0]).trace) ∂ρ i = 0
  rw [integral_sub hL (integrable_const _), integral_const,
    hmean i]
  simp only [probReal_univ, one_smul]
  rw [trace_mul_comm (M * 𝐆[Function.update z i 0]), ← Matrix.mul_assoc, sub_self]

/-- The mean of one term of the trace identity, from the bounds on its parts. -/
private theorem abs_integral_sub_le_of_parts [Nonempty d]
    (h4 : ∀ i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ i))
    (hmean : ∀ i (C : Matrix d d ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ i = (C * S).trace)
    (hvar : ∀ i (C : Matrix d d ℝ), ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S).trace) ^ 2 ∂ρ i ≤ v * ‖C‖ ^ 2)
    (hv : 0 ≤ v) (hs : ‖S‖ ≤ s) (hlam : 0 < lam) {M : Matrix d d ℝ} {m : ℝ} (hM : ‖M‖ ≤ m)
    {δ V : ℝ} (hδ : 0 ≤ δ) (hV : 0 ≤ V)
    (i : ι) {q y : (ι → d → ℝ) → ℝ}
    (hq : ∫ z, (q z - δ) ^ 2 ∂π ≤ V) (hq0 : ∀ z, 0 ≤ q z)
    (hyle : ∀ z, |y z| ≤ m * lam⁻¹ * ((z i) ⬝ᵥ (z i)))
    (hyc : y = fun z => (z i) ⬝ᵥ ((M * 𝐆[Function.update z i 0]) *ᵥ (z i)))
    (hyL : MemLp y 2 π) (hqc : Continuous q) (hqL : MemLp (fun z => |q z - δ|) 2 π) :
    |∫ z, (y z / (1 + q z) - (S * M * 𝐆[z]).trace / (1 + δ)) ∂π| ≤
      m * lam⁻¹ * (√(v + (Fintype.card d * s) ^ 2) * √V) + s * m / lam := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hM
  set N := fun z : ι → d → ℝ => (z i) ⬝ᵥ (z i) with hNdef
  set C := S * M with hC
  set t := fun z => (C * 𝐆[Function.update z i 0]).trace with ht
  have hN0 (z : ι → d → ℝ) : 0 ≤ N z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hN : MemLp N 2 π := memLp_sample h4 i
  have hN2 : ∫ z, N z ^ 2 ∂π ≤ √(v + (Fintype.card d * s) ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    refine le_of_eq_of_le ?_ (integral_sq_dotProduct_self_le (hmean i) (h4 i) (hvar i) hs)
    exact integral_comp_eval (μ := ρ) (i := i) (h4 i).integrable_sq.aestronglyMeasurable
  have hCle : ‖C‖ ≤ s * m := (norm_mul_le _ _).trans (mul_le_mul hs hM (norm_nonneg _) hs0)
  have htint : Integrable t π := .of_bound (continuous_const.matrix_mul
    (continuous_resolvent_update hlam i)).matrix_trace.aestronglyMeasurable _
    (.of_forall fun z => abs_trace_resolvent_le hlam _ _)
  have hyt : Integrable (fun z => y z - t z) π := (hyL.integrable one_le_two).sub htint
  have htT : Integrable (fun z => t z - (C * 𝐆[z]).trace) π :=
    htint.sub (integrable_trace_resolvent hlam C)
  have hb : ∫ z, |q z - δ| ^ 2 ∂π ≤ √V ^ 2 := by
    simpa only [sq_abs, Real.sq_sqrt hV] using hq
  obtain ⟨hfint, h1st⟩ := integrable_and_abs_integral_mul_sub_div_le (μ := π) hδ hq0
    (mul_nonneg hm0 (inv_nonneg.2 hlam.le)) hyle hyL.aestronglyMeasurable
    hqc.aestronglyMeasurable hN hqL (by positivity) (Real.sqrt_nonneg V) hN2 hb
  set f := fun z => y z * (δ - q z) / ((1 + q z) * (1 + δ)) with hf
  have hsplit (z : ι → d → ℝ) : y z / (1 + q z) - (C * 𝐆[z]).trace / (1 + δ) =
      f z + (y z - t z) / (1 + δ) + (t z - (C * 𝐆[z]).trace) / (1 + δ) := by
    have : 0 < 1 + q z := by linarith [hq0 z]
    have : 0 < 1 + δ := by linarith
    simp only [hf]
    field_simp
    ring
  have hzero : ∫ z, (y z - t z) ∂π = 0 := by
    subst hyc
    exact integral_quadForm_update_sub_eq_zero h4 hmean i M hyt
  have h3rd : |∫ z, (t z - (C * 𝐆[z]).trace) / (1 + δ) ∂π| ≤ s * m / lam := by
    have hb (z : ι → d → ℝ) : ‖(t z - (C * 𝐆[z]).trace) / (1 + δ)‖ ≤ s * m / lam := by
      rw [norm_div, Real.norm_of_nonneg (by linarith : 0 ≤ 1 + δ), Real.norm_eq_abs, abs_sub_comm]
      exact (div_le_self (abs_nonneg _) (le_add_of_nonneg_right hδ)).trans
        ((abs_trace_resolvent_sub_update_le hlam _ z i).trans
        (div_le_div_of_nonneg_right hCle hlam.le))
    have h := norm_integral_le_of_norm_le_const (μ := π) (.of_forall hb)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h
  have h2nd : Integrable (fun z => (y z - t z) / (1 + δ)) π := hyt.div_const _
  have hfy : Integrable (fun z => f z + (y z - t z) / (1 + δ)) π := hfint.add h2nd
  simp_rw [hsplit]
  rw [integral_add hfy (htT.div_const _), integral_add hfint h2nd, integral_div, hzero, zero_div,
    add_zero]
  exact (abs_add_le _ _).trans (add_le_add h1st h3rd)

/-- The mean of one term of the trace identity is small. -/
private theorem abs_integral_leaveOneOut_term_le [Nonempty ι] [Nonempty d]
    (h4 : ∀ i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ i))
    (hmean : ∀ i (C : Matrix d d ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ i = (C * S).trace)
    (hvar : ∀ i (C : Matrix d d ℝ), ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S).trace) ^ 2 ∂ρ i ≤ v * ‖C‖ ^ 2)
    (hv : 0 ≤ v) (hs : ‖S‖ ≤ s) (hlam : 0 < lam)
    {M : Matrix d d ℝ} {m : ℝ} (hM : ‖M‖ ≤ m) {δ V : ℝ} (hδ : 0 ≤ δ) (hV : 0 ≤ V) (i : ι)
    (hq : ∫ z, ((z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i)) / Fintype.card ι - δ) ^ 2
      ∂π ≤ V) :
    |∫ z, ((z i) ⬝ᵥ ((M * 𝐆[Function.update z i 0]) *ᵥ (z i)) /
          (1 + (z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i)) / Fintype.card ι) -
        (S * M * 𝐆[z]).trace / (1 + δ)) ∂π| ≤
      m * lam⁻¹ * (√(v + (Fintype.card d * s) ^ 2) * √V) + s * m / lam := by
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hM
  set q := fun z : ι → d → ℝ => (z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i)) / Fintype.card ι
    with hqdef
  set y := fun z : ι → d → ℝ => (z i) ⬝ᵥ ((M * 𝐆[Function.update z i 0]) *ᵥ (z i)) with hydef
  set N := fun z : ι → d → ℝ => (z i) ⬝ᵥ (z i) with hNdef
  have hN0 (z : ι → d → ℝ) : 0 ≤ N z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hN : MemLp N 2 π := memLp_sample h4 i
  have hq0 (z : ι → d → ℝ) : 0 ≤ q z := div_nonneg
    (
      (posSemidef_smul_sum_vecMulVec (by positivity) _).dotProduct_inv_mulVec_nonneg hlam _)
        (Nat.cast_nonneg _)
  have hyle (z : ι → d → ℝ) : |y z| ≤ m * lam⁻¹ * N z :=
    (abs_quadForm_update_le hlam M z i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (inv_nonneg.2 hlam.le)) (hN0 z))
  have hyc : Continuous y := by
    have hx : Continuous fun z : ι → d → ℝ => z i :=
      continuous_apply i
    exact hx.dotProduct ((continuous_const.matrix_mul
      (continuous_resolvent_update hlam i)).matrix_mulVec hx)
  have hyL : MemLp y 2 π := hN.of_le_mul (c := m * lam⁻¹) hyc.aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_of_nonneg (hN0 z)]; exact hyle z)
  have hqc : Continuous q := (continuous_quadForm_update hlam i).div_const _
  have hqL : MemLp (fun z => |q z - δ|) 2 π := by
    refine (MemLp.sub ?_ (memLp_const δ)).abs
    refine hN.of_le_mul (c := lam⁻¹) hqc.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hq0 z), Real.norm_of_nonneg (hN0 z)]
    refine le_trans ?_ ((le_abs_self _).trans (abs_leaveOneOut_le hlam z i))
    exact div_le_self (
      (posSemidef_smul_sum_vecMulVec (by positivity) _).dotProduct_inv_mulVec_nonneg hlam _)
      (Nat.one_le_cast.2 Fintype.card_pos)
  exact abs_integral_sub_le_of_parts h4 hmean hvar hv hs hlam hM hδ hV i hq hq0 hyle
    rfl hyL hqc hqL

private theorem integrable_leaveOneOut_term (h4 : ∀ i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ i))
    (hlam : 0 < lam) (M : Matrix d d ℝ) (δ : ℝ) (i : ι) :
    Integrable (fun z => (z i) ⬝ᵥ ((M * 𝐆[Function.update z i 0]) *ᵥ (z i)) /
      (1 + (z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i)) / Fintype.card ι) -
      (S * M * 𝐆[z]).trace / (1 + δ)) π := by
  refine Integrable.sub ?_ ((integrable_trace_resolvent hlam _).div_const _)
  have hx : Continuous fun z : ι → d → ℝ => z i :=
    continuous_apply i
  have hy : Continuous fun z : ι → d → ℝ =>
      (z i) ⬝ᵥ ((M * 𝐆[Function.update z i 0]) *ᵥ (z i)) :=
    hx.dotProduct ((continuous_const.matrix_mul (continuous_resolvent_update hlam i)).matrix_mulVec
      hx)
  have hq (z : ι → d → ℝ) : 1 ≤ 1 + (z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i)) /
      Fintype.card ι := le_add_of_nonneg_right (div_nonneg
    (
      (posSemidef_smul_sum_vecMulVec (by positivity) _).dotProduct_inv_mulVec_nonneg hlam _)
        (Nat.cast_nonneg _))
  refine (((memLp_sample h4 i).integrable one_le_two).const_mul (‖M‖ * lam⁻¹)).mono'
    (hy.div (continuous_const.add ((continuous_quadForm_update hlam i).div_const _))
      fun z => (one_pos.trans_le (hq z)).ne').aestronglyMeasurable (.of_forall fun z => ?_)
  rw [norm_div, Real.norm_of_nonneg (zero_le_one.trans (hq z))]
  exact (div_le_self (norm_nonneg _) (hq z)).trans (abs_quadForm_update_le hlam M z i)

/-- The trace identity, with each sample left out of its own resolvent. -/
private theorem trace_sub_eq_average_leaveOneOut [Nonempty ι] (hS : S.PosSemidef) (hlam : 0 < lam)
    {δ : ℝ} (hδ : 0 ≤ δ) (A : Matrix d d ℝ) (z : ι → d → ℝ) :
    (A * ((1 + δ)⁻¹ • S + lam • 1)⁻¹).trace - (A * 𝐆[z]).trace =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ((z i) ⬝ᵥ
          ((((1 + δ)⁻¹ • S + lam • 1)⁻¹ * A * 𝐆[Function.update z i 0]) *ᵥ (z i)) /
          (1 + (z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i)) / Fintype.card ι) -
        (S * (((1 + δ)⁻¹ • S + lam • 1)⁻¹ * A) * 𝐆[z]).trace / (1 + δ)) := by
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [hS.trace_mul_inv_sub_trace_mul_inv hlam (c := (Fintype.card ι : ℝ)⁻¹) (b := (1 + δ)⁻¹)
    (by positivity) (inv_nonneg.2 (by linarith)) z A, Finset.sum_sub_distrib,
    mul_sub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn0,
    div_eq_inv_mul]
  congr 1
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have hG : 𝐆[z] *ᵥ (z i) =
      (1 + (z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i)) / Fintype.card ι)⁻¹ •
        (𝐆[Function.update z i 0] *ᵥ (z i)) := by
    rw [sampleCovariance_eq_update_add z i, div_eq_inv_mul]
    exact
      (posSemidef_smul_sum_vecMulVec (by positivity) _).inv_add_smul_vecMulVec_mulVec hlam
        (by positivity) _
  rw [hG, mulVec_smul, dotProduct_smul, mulVec_mulVec (z i) _ 𝐆[Function.update z i 0],
    smul_eq_mul, inv_mul_eq_div]

omit [DecidableEq ι] in
/-- **The bias of the resolvent trace** around the deterministic matrix with
`δ = E tr (Σ G) / n`. -/
private theorem abs_integral_trace_sub_le [Nonempty ι] [Nonempty d]
    (h4 : ∀ i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ i))
    (hmean : ∀ i (C : Matrix d d ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ i = (C * S).trace)
    (hvar : ∀ i (C : Matrix d d ℝ), ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S).trace) ^ 2 ∂ρ i ≤ v * ‖C‖ ^ 2)
    (hv : 0 ≤ v) (hs : ‖S‖ ≤ s) (hlam : 0 < lam)
    (A : Matrix d d ℝ) {a δ : ℝ} (ha : ‖A‖ ≤ a)
    (hδ : δ = (∫ z, (S * 𝐆[z]).trace ∂π) / Fintype.card ι) (hδ0 : 0 ≤ δ) :
    |(∫ z, (A * 𝐆[z]).trace ∂π) - (A * ((1 + δ)⁻¹ • S + lam • 1)⁻¹).trace| ≤
      Fintype.card d * (a / lam ^ 2 *
        𝛈[v, s, lam, Fintype.card d, Fintype.card ι]) := by
  classical
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hn0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  set V := 𝐕[v, s, lam, Fintype.card ι] with hVdef
  have hV : 0 ≤ V := by positivity
  have hSig : S.PosSemidef :=
    posSemidef_of_integral_quadForm (hmean (Classical.arbitrary ι))
  set T := ((1 + δ)⁻¹ • S + lam • 1)⁻¹ with hT
  set M := T * A with hM
  have hMle : ‖M‖ ≤ a / lam := by
    rw [div_eq_inv_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((hSig.smul (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ 1 + δ))).l2_opNorm_inv_add_smul_one_le
        hlam) ha (norm_nonneg _) (inv_nonneg.2 hlam.le))
  set term := fun (i : ι) (z : ι → d → ℝ) =>
      (z i) ⬝ᵥ ((M * 𝐆[Function.update z i 0]) *ᵥ (z i)) /
      (1 + (z i) ⬝ᵥ (𝐆[Function.update z i 0] *ᵥ (z i)) / Fintype.card ι) -
    (S * M * 𝐆[z]).trace / (1 + δ) with hterm
  have hbound (i : ι) := abs_integral_leaveOneOut_term_le h4 hmean hvar hv hs hlam hMle hδ0 hV i
    (hδ ▸ integral_sq_leaveOneOut_sub_le h4 hvar hv hs hlam i)
  have hint (i : ι) : Integrable (term i) π := integrable_leaveOneOut_term h4 hlam M δ i
  have hmean : (A * T).trace - ∫ z, (A * 𝐆[z]).trace ∂π =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, ∫ z, term i z ∂π := by
    rw [← integral_finsetSum _ fun i _ => hint i, ← integral_const_mul]
    have hid (z : ι → d → ℝ) : (Fintype.card ι : ℝ)⁻¹ * ∑ i, term i z =
        (A * T).trace - (A * 𝐆[z]).trace :=
      (trace_sub_eq_average_leaveOneOut hSig hlam hδ0 A z).symm
    simp_rw [hid]
    rw [integral_sub (integrable_const _) (integrable_trace_resolvent (ρ := ρ) hlam A),
      integral_const, probReal_univ, one_smul]
  rw [abs_sub_comm, hmean, abs_mul, abs_of_pos (inv_pos.2 hn0), inv_mul_le_iff₀ hn0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hbound i).trans_eq ?_)
  have hd0 : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  have hR : √(v + (Fintype.card d * s) ^ 2) * √V =
      Fintype.card d * √((s ^ 2 + v / Fintype.card d ^ 2) * V) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (Nat.cast_nonneg (Fintype.card d)),
      ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg (Fintype.card d))]
    congr 1
    field_simp
    ring
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hR]
  field_simp

omit [DecidableEq ι] in
/-- The bias of the resolvent trace around the deterministic equivalent. -/
private theorem abs_integral_trace_sub_deterministic_le [Nonempty ι] [Nonempty d]
    (h4 : ∀ i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ i))
    (hmean : ∀ i (C : Matrix d d ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ i = (C * S).trace)
    (hvar : ∀ i (C : Matrix d d ℝ), ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S).trace) ^ 2 ∂ρ i ≤ v * ‖C‖ ^ 2)
    (hv : 0 ≤ v) (hs : ‖S‖ ≤ s) (hlam : 0 < lam) {ν : ℝ}
    (hν : 0 < ν)
    (hνeq : ν - lam = ν * (S * (S + ν • 1)⁻¹).trace / Fintype.card ι)
    (A : Matrix d d ℝ) {a : ℝ} (ha : ‖A‖ ≤ a) :
    |(∫ z, (A * 𝐆[z]).trace ∂π) - ν / lam * (A * (S + ν • 1)⁻¹).trace| ≤
      Fintype.card d * (a / lam ^ 2 * (1 + Fintype.card d / Fintype.card ι *
        (s ^ 2 / lam ^ 2)) * 𝛈[v, s, lam, Fintype.card d, Fintype.card ι]) := by
  classical
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hn0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hSig : S.PosSemidef :=
    posSemidef_of_integral_quadForm (hmean (Classical.arbitrary ι))
  set δ := (∫ z, (S * 𝐆[z]).trace ∂π) / Fintype.card ι with hδ
  have hδ0 : 0 ≤ δ := by
    refine div_nonneg (integral_nonneg fun z => ?_) hn0.le
    rw [trace_mul_comm, ← hmean (Classical.arbitrary ι)]
    exact integral_nonneg fun w =>
      (posSemidef_smul_sum_vecMulVec (by positivity) z).dotProduct_inv_mulVec_nonneg hlam w
  set ε := 𝛈[v, s, lam, Fintype.card d, Fintype.card ι] with hε
  have hε0 : 0 ≤ ε := by positivity
  have hA := abs_integral_trace_sub_le h4 hmean hvar hv hs hlam A ha hδ hδ0
  have hS := abs_integral_trace_sub_le h4 hmean hvar hv hs hlam S hs hδ hδ0
  rw [← hε] at hA hS
  have he : |δ - (S * ((1 + δ)⁻¹ • S + lam • 1)⁻¹).trace / Fintype.card ι| ≤
      Fintype.card d / Fintype.card ι * (s / lam ^ 2 * ε) := by
    nth_rewrite 1 [hδ]
    rw [← sub_div, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    refine hS.trans_eq ?_
    field_simp
  have hT := hSig.abs_trace_mul_inv_sub_div_mul_trace_le hlam hn0 hν hνeq hδ0 he A
  refine (abs_sub_le _ (A * ((1 + δ)⁻¹ • S + lam • 1)⁻¹).trace _).trans
    ((add_le_add hA (hT.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul ha hs (norm_nonneg _) ha0) (sq_nonneg _))
      (Nat.cast_nonneg _)) (by positivity)))).trans_eq ?_)
  ring

omit [DecidableEq ι] in
/-- **The deterministic equivalent of a sample covariance resolvent** (Silverstein and Bai 1995;
Theorem 2 of the Loureiro notes at a negative real argument), with a finite-size bound, for
independent samples with concentrating quadratic forms. -/
theorem integral_sq_trace_resolvent_sub_le [Nonempty ι] [Nonempty d]
    (h4 : ∀ i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ i))
    (hmean : ∀ i (C : Matrix d d ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ i = (C * S).trace)
    (hvar : ∀ i (C : Matrix d d ℝ), ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S).trace) ^ 2 ∂ρ i ≤ v * ‖C‖ ^ 2)
    (hs : ‖S‖ ≤ s) (hlam : 0 < lam) {ν : ℝ}
    (hν : 0 < ν)
    (hνeq : ν - lam = ν * (S * (S + ν • 1)⁻¹).trace / Fintype.card ι)
    (A : Matrix d d ℝ) {a : ℝ} (ha : ‖A‖ ≤ a) :
    ∫ z, ((A * 𝐆[z]).trace / Fintype.card d -
        ν / lam * (A * (S + ν • 1)⁻¹).trace / Fintype.card d) ^ 2 ∂π ≤
      Fintype.card ι * a ^ 2 / (lam ^ 2 * Fintype.card d ^ 2) +
        (a / lam ^ 2 * (1 + Fintype.card d / Fintype.card ι * (s ^ 2 / lam ^ 2)) *
          𝛈[v, s, lam, Fintype.card d, Fintype.card ι]) ^ 2 := by
  classical
  have hv : 0 ≤ v := by
    simpa only [norm_one, one_pow, mul_one] using
      (integral_nonneg fun w => sq_nonneg _).trans (hvar (Classical.arbitrary ι) 1)
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have ha0 : 0 ≤ a := (norm_nonneg _).trans ha
  have hn0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hd0 : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  set c := ν / lam * (A * (S + ν • 1)⁻¹).trace with hc
  set ε := 𝛈[v, s, lam, Fintype.card d, Fintype.card ι] with hε
  have hε0 : 0 ≤ ε := by positivity
  have hbias : |(∫ z, (A * 𝐆[z]).trace ∂π) - c| ≤ Fintype.card d *
      (a / lam ^ 2 * (1 + Fintype.card d / Fintype.card ι * (s ^ 2 / lam ^ 2)) * ε) :=
    abs_integral_trace_sub_deterministic_le h4 hmean hvar hv hs hlam hν hνeq A ha
  have hF : MemLp (fun z => (A * 𝐆[z]).trace) 2 π :=
    .of_bound (continuous_trace_resolvent hlam A).aestronglyMeasurable _
      (.of_forall (abs_trace_resolvent_le hlam A))
  have hvar : variance (fun z => (A * 𝐆[z]).trace) π ≤ Fintype.card ι * (a / lam) ^ 2 :=
    (variance_trace_resolvent_le hlam A).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (div_nonneg (norm_nonneg _) hlam.le) (div_le_div_of_nonneg_right ha hlam.le) 2) hn0.le)
  have hsplit : ∫ z, ((A * 𝐆[z]).trace - c) ^ 2 ∂π =
      variance (fun z => (A * 𝐆[z]).trace) π + ((∫ z, (A * 𝐆[z]).trace ∂π) - c) ^ 2 := by
    have h1 := variance_sub_const hF.aestronglyMeasurable c
    have hFc : MemLp (fun z => (A * 𝐆[z]).trace - c) 2 π := hF.sub (memLp_const c)
    have h2 := variance_eq_sub hFc
    rw [h1, integral_sub (hF.integrable one_le_two) (integrable_const _), integral_const] at h2
    simp only [Pi.pow_apply, probReal_univ, one_smul] at h2
    linarith
  have hb2 := pow_le_pow_left₀ (abs_nonneg _) hbias 2
  rw [sq_abs] at hb2
  simp_rw [← sub_div, div_pow]
  rw [integral_div, hsplit, div_le_iff₀ (pow_pos hd0 2)]
  refine (add_le_add hvar hb2).trans_eq ?_
  field_simp

end Samples

/-- The finite-size bound of `integral_sq_trace_resolvent_sub_le` vanishes as `n → ∞` with
`d / n` convergent and `v / d² → 0`. -/
theorem tendsto_resolvent_trace_bound {d ι : ℕ → Type*} [∀ k, Fintype (d k)] [∀ k, Fintype (ι k)]
    {s lam a α : ℝ} {v : ℕ → ℝ} (hα : 0 < α)
    (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (hvd : Tendsto (fun k => v k / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => (Fintype.card (ι k) : ℝ) * a ^ 2 / (lam ^ 2 * Fintype.card (d k) ^ 2) +
      (a / lam ^ 2 * (1 + Fintype.card (d k) / Fintype.card (ι k) * (s ^ 2 / lam ^ 2)) *
        𝛈[v k, s, lam, Fintype.card (d k), Fintype.card (ι k)]) ^ 2) atTop (𝓝 0) := by
  set g := fun q : ℝ × ℝ × ℝ × ℝ => a ^ 2 / lam ^ 2 * (q.2.1⁻¹ * q.2.2.1) +
    (a / lam ^ 2 * (1 + q.2.1 * (s ^ 2 / lam ^ 2)) * (√((s ^ 2 + q.2.2.2) *
      (3 / lam ^ 2 * (q.2.2.2 * q.2.1 ^ 2 + s ^ 2 * q.1 ^ 2 + s ^ 2 * q.1))) +
        s * q.2.2.1)) ^ 2 with hg
  have hg0 : g (0, α, 0, 0) = 0 := by simp [hg]
  have hgc : ContinuousAt g (0, α, 0, 0) := by
    have : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => q.2.1⁻¹) (0, α, 0, 0) :=
      (continuousAt_fst.comp continuousAt_snd).inv₀ hα.ne'
    fun_prop
  have hninv : Tendsto (fun k => (Fintype.card (ι k) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop
  have hdinv : Tendsto (fun k => (Fintype.card (d k) : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := (hratio.inv₀ hα.ne').mul hninv
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with k hk
    have : (Fintype.card (ι k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    field_simp
  have hlim := hg0 ▸ hgc.tendsto.comp
    (hninv.prodMk_nhds (hratio.prodMk_nhds (hdinv.prodMk_nhds hvd)))
  refine hlim.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0, hratio.eventually (lt_mem_nhds hα)] with k hk hr
  have hd : Nonempty (d k) := by
    refine Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h => ?_)
    simp [h] at hr
  have hn0 : (Fintype.card (ι k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hd0 : (Fintype.card (d k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : (v k + s ^ 2) / (Fintype.card (ι k) : ℝ) ^ 2 + s ^ 2 / Fintype.card (ι k) =
      v k / (Fintype.card (d k) : ℝ) ^ 2 * (Fintype.card (d k) / Fintype.card (ι k)) ^ 2 +
        s ^ 2 * ((Fintype.card (ι k) : ℝ)⁻¹) ^ 2 + s ^ 2 * (Fintype.card (ι k) : ℝ)⁻¹ := by
    field_simp
  have e' : s / (Fintype.card (d k) : ℝ) = s * (Fintype.card (d k) : ℝ)⁻¹ := div_eq_mul_inv _ _
  simp only [hg, Function.comp_apply, e, e']
  field_simp

/-- **The deterministic equivalent in the proportional limit.** If `n → ∞`, `d / n → α > 0` and
`v / d² → 0`, with bounded second moment matrices and test matrices, then the normalised trace of
the resolvent against the test matrix converges in mean square to that of the deterministic
equivalent. -/
theorem tendsto_integral_sq_trace_resolvent_sub {d ι : ℕ → Type*} [∀ k, Fintype (d k)]
    [∀ k, DecidableEq (d k)] [∀ k, Fintype (ι k)] {ρ : ∀ k, ι k → Measure (d k → ℝ)}
    [∀ k i, IsProbabilityMeasure (ρ k i)] {S A : ∀ k, Matrix (d k) (d k) ℝ} {s lam a α : ℝ}
    {v ν : ℕ → ℝ} (h4 : ∀ k i, MemLp (fun w => w ⬝ᵥ w) 2 (ρ k i))
    (hmean : ∀ k i (C : Matrix (d k) (d k) ℝ), ∫ w, w ⬝ᵥ (C *ᵥ w) ∂ρ k i = (C * S k).trace)
    (hvar : ∀ k i (C : Matrix (d k) (d k) ℝ),
      ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * S k).trace) ^ 2 ∂ρ k i ≤ v k * ‖C‖ ^ 2)
    (hs : ∀ k, ‖S k‖ ≤ s) (hlam : 0 < lam) (hν : ∀ k, 0 < ν k)
    (hνeq : ∀ k, ν k - lam =
      ν k * (S k * (S k + ν k • 1)⁻¹).trace / Fintype.card (ι k))
    (ha : ∀ k, ‖A k‖ ≤ a) (hα : 0 < α)
    (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α))
    (hvd : Tendsto (fun k => v k / (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ z, ((A k * (((Fintype.card (ι k) : ℝ)⁻¹ •
            ∑ i, vecMulVec (z i) (z i)) + lam • 1)⁻¹).trace / Fintype.card (d k) -
        ν k / lam * (A k * (S k + ν k • 1)⁻¹).trace / Fintype.card (d k)) ^ 2
          ∂Measure.pi (ρ k)) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun k => integral_nonneg fun z => sq_nonneg _) ?_
    (tendsto_resolvent_trace_bound (s := s) (lam := lam) (a := a) hα hn hratio hvd)
  filter_upwards [hn.eventually_gt_atTop 0, hratio.eventually (lt_mem_nhds hα)] with k hk hr
  have hι : Nonempty (ι k) := Fintype.card_pos_iff.1 hk
  have hd : Nonempty (d k) := by
    refine Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h => ?_)
    simp [h] at hr
  refine (integral_sq_trace_resolvent_sub_le (ρ := ρ k) (h4 k) (hmean k) (hvar k)
    (hs k) hlam (hν k) (hνeq k) (A k) (ha k)).trans_eq ?_
  have hn0 : (Fintype.card (ι k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hd0 : (Fintype.card (d k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : (v k + s ^ 2) / (Fintype.card (ι k) : ℝ) ^ 2 + s ^ 2 / Fintype.card (ι k) =
      v k / (Fintype.card (d k) : ℝ) ^ 2 * (Fintype.card (d k) / Fintype.card (ι k)) ^ 2 +
        s ^ 2 * ((Fintype.card (ι k) : ℝ)⁻¹) ^ 2 + s ^ 2 * (Fintype.card (ι k) : ℝ)⁻¹ := by
    field_simp
  have e' : s / (Fintype.card (d k) : ℝ) = s * (Fintype.card (d k) : ℝ)⁻¹ := div_eq_mul_inv _ _
  simp only [hg, Function.comp_apply, e, e']
  field_simp

section Latent

variable {τ : Type*} [Fintype τ] {B : Matrix d τ ℝ} {μ : τ → Measure ℝ}
  [∀ t, IsProbabilityMeasure (μ t)] {κ : ℝ}

omit [DecidableEq d] in
private theorem dotProduct_mulVec_eq_sum (C : Matrix d d ℝ) (w : τ → ℝ) :
    (B *ᵥ w) ⬝ᵥ (C *ᵥ (B *ᵥ w)) = ∑ a, ∑ b, (Bᵀ * C * B) a b * (w a * w b) := by
  have h : (B *ᵥ w) ⬝ᵥ (C *ᵥ (B *ᵥ w)) = w ⬝ᵥ ((Bᵀ * C * B) *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w, vecMul_transpose]
  rw [h]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

omit [DecidableEq d] in
private theorem integral_dotProduct_mulVec (h1 : ∀ t, ∫ y, y ∂μ t = 0)
    (h2 : ∀ t, ∫ y, y ^ 2 ∂μ t = 1) (h4 : ∀ t, MemLp (fun y => y) 4 (μ t))
    (C : Matrix d d ℝ) :
    ∫ w, (B *ᵥ w) ⬝ᵥ (C *ᵥ (B *ᵥ w)) ∂Measure.pi μ = (C * (B * Bᵀ)).trace := by
  simp_rw [dotProduct_mulVec_eq_sum]
  rw [integral_quadForm_eq_trace_pi h1 h2 fun t => (h4 t).mono_exponent (by norm_num),
    trace_mul_cycle, trace_mul_comm]

/-- The variance of the quadratic form of one sample. -/
private theorem integral_sq_dotProduct_mulVec_sub_le (h1 : ∀ t, ∫ y, y ∂μ t = 0)
    (h2 : ∀ t, ∫ y, y ^ 2 ∂μ t = 1) (h4 : ∀ t, MemLp (fun y => y) 4 (μ t)) (hκ : 0 ≤ κ)
    (hmom : ∀ t, ∫ y, y ^ 4 ∂μ t ≤ 3 + κ) (hs : ‖B * Bᵀ‖ ≤ s) (C : Matrix d d ℝ) :
    ∫ w, ((B *ᵥ w) ⬝ᵥ (C *ᵥ (B *ᵥ w)) - (C * (B * Bᵀ)).trace) ^ 2 ∂Measure.pi μ ≤
      (2 + κ) * (Fintype.card d * (‖C‖ * s) ^ 2) := by
  classical
  set K := Bᵀ * C * B with hK
  have htr : (C * (B * Bᵀ)).trace = K.trace := by rw [hK, trace_mul_cycle, trace_mul_comm]
  have hsum (w : τ → ℝ) : (B *ᵥ w) ⬝ᵥ (C *ᵥ (B *ᵥ w)) - K.trace =
      ∑ p : τ × τ, K p.1 p.2 * (w p.1 * w p.2 - if p.1 = p.2 then 1 else 0) := by
    rw [dotProduct_mulVec_eq_sum, ← hK, Fintype.sum_prod_type]
    simp [mul_sub, Finset.sum_sub_distrib, trace, diag]
  have hfrob : ∑ a, ∑ b, K a b ^ 2 = ((Cᵀ * (B * Bᵀ) * C) * (B * Bᵀ)).trace := by
    have h : ∑ a, ∑ b, K a b ^ 2 = (Kᵀ * K).trace := by
      rw [Finset.sum_comm]
      simp only [trace, diag, Matrix.mul_apply, transpose_apply, sq]
    have e : Kᵀ * K = Bᵀ * (Cᵀ * (B * Bᵀ) * C * B) := by
      simp only [hK, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [h, e, trace_mul_comm, Matrix.mul_assoc (Cᵀ * (B * Bᵀ) * C)]
  simp_rw [htr, hsum]
  refine (integral_sq_quadForm_sub_trace_le_pi h1 h2 h4 hκ hmom K).trans
    (mul_le_mul_of_nonneg_left ?_ (by linarith))
  rw [hfrob]
  refine (le_abs_self _).trans ((abs_trace_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hT : ‖Cᵀ‖ = ‖C‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have h : ‖Cᵀ * (B * Bᵀ) * C‖ ≤ ‖C‖ * s * ‖C‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (hT ▸ mul_le_mul_of_nonneg_left hs (norm_nonneg _)))
      (norm_nonneg _))
  refine (mul_le_mul h hs (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

omit [DecidableEq d] in
private theorem memLp_dotProduct_self (h4 : ∀ t, MemLp (fun y => y) 4 (μ t)) :
    MemLp (fun w : τ → ℝ => (B *ᵥ w) ⬝ᵥ (B *ᵥ w)) 2 (Measure.pi μ) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]⟩
  have h (j : d) : MemLp (fun w : τ → ℝ => (B *ᵥ w) j) 4 (Measure.pi μ) :=
    memLp_finsetSum _ fun a _ => (memLp_eval_pi a (h4 a)).const_mul _
  exact memLp_finsetSum _ fun j _ => (h j).fun_mul (h j)

/-- The three hypotheses of the general theorem for the law of `B z`. -/
private theorem samples_of_independent_entries (h1 : ∀ t, ∫ y, y ∂μ t = 0)
    (h2 : ∀ t, ∫ y, y ^ 2 ∂μ t = 1) (h4 : ∀ t, MemLp (fun y => y) 4 (μ t)) (hκ : 0 ≤ κ)
    (hmom : ∀ t, ∫ y, y ^ 4 ∂μ t ≤ 3 + κ) (hs : ‖B * Bᵀ‖ ≤ s) :
    MemLp (fun w => w ⬝ᵥ w) 2 ((Measure.pi μ).map (B *ᵥ ·)) ∧
      (∀ C : Matrix d d ℝ, ∫ w, w ⬝ᵥ (C *ᵥ w) ∂(Measure.pi μ).map (B *ᵥ ·) =
        (C * (B * Bᵀ)).trace) ∧
      ∀ C : Matrix d d ℝ, ∫ w, (w ⬝ᵥ (C *ᵥ w) - (C * (B * Bᵀ)).trace) ^ 2
        ∂(Measure.pi μ).map (B *ᵥ ·) ≤ (2 + κ) * Fintype.card d * s ^ 2 * ‖C‖ ^ 2 := by
  have hB : Continuous fun w : τ → ℝ => B *ᵥ w := continuous_const.matrix_mulVec continuous_id
  have hq (C : Matrix d d ℝ) : Continuous fun w : d → ℝ => w ⬝ᵥ (C *ᵥ w) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  refine ⟨?_, fun C => ?_, fun C => ?_⟩
  · exact (memLp_map_measure_iff
      (continuous_id.dotProduct continuous_id).aestronglyMeasurable hB.aemeasurable).2
      (memLp_dotProduct_self h4)
  · rw [integral_map hB.aemeasurable (hq C).aestronglyMeasurable]
    exact integral_dotProduct_mulVec h1 h2 h4 C
  · have hm : Measurable fun w : d → ℝ => (w ⬝ᵥ (C *ᵥ w) - (C * (B * Bᵀ)).trace) ^ 2 :=
      ((hq C).measurable.sub_const _).pow_const 2
    rw [integral_map hB.aemeasurable hm.aestronglyMeasurable]
    exact (integral_sq_dotProduct_mulVec_sub_le h1 h2 h4 hκ hmom hs C).trans_eq (by ring)

end Latent

section IndependentEntries

variable {τ : Type*} [Fintype τ] {B : Matrix d τ ℝ} {ρ : ι → τ → Measure ℝ}
  [∀ i t, IsProbabilityMeasure (ρ i t)] {κ : ℝ}

omit [Fintype d] [DecidableEq d] [DecidableEq ι] in
/-- Integrating over the samples `B zᵢ` is integrating over the latent vectors `zᵢ`. -/
private theorem integral_pi_map_mulVec [Finite d] {F : (ι → d → ℝ) → ℝ} (hF : Measurable F) :
    ∫ x, F x ∂Measure.pi (fun i => (Measure.pi (ρ i)).map (B *ᵥ ·)) =
      ∫ z, F (fun i => B *ᵥ z i) ∂Measure.pi fun i => Measure.pi (ρ i) := by
  have hB : Continuous fun w : τ → ℝ => B *ᵥ w := continuous_const.matrix_mulVec continuous_id
  have : ∀ i, IsProbabilityMeasure ((Measure.pi (ρ i)).map (B *ᵥ ·)) :=
    fun i => (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).2 inferInstance
  rw [← Measure.pi_map_pi fun _ => hB.aemeasurable]
  have hm : Measurable fun (z : ι → τ → ℝ) i => B *ᵥ z i :=
    .of_eval fun i => hB.measurable.comp (measurable_pi_apply i)
  exact integral_map hm.aemeasurable hF.aestronglyMeasurable

omit [DecidableEq ι] in
private theorem measurable_trace_sub_sq (hlam : 0 < lam) (C : Matrix d d ℝ) (b c : ℝ) :
    Measurable fun x : ι → d → ℝ => ((C * 𝐆[x]).trace / b - c) ^ 2 :=
  ((((continuous_trace_resolvent hlam C).div_const b).sub continuous_const).pow 2).measurable

omit [DecidableEq ι] in
/-- **The deterministic equivalent for samples `B zᵢ`** with independent entries of mean `0`,
variance `1` and bounded fourth moment (Silverstein and Bai 1995). -/
theorem integral_sq_trace_resolvent_sub_le_of_independent_entries [Nonempty ι] [Nonempty d]
    (h1 : ∀ i t, ∫ y, y ∂ρ i t = 0) (h2 : ∀ i t, ∫ y, y ^ 2 ∂ρ i t = 1)
    (h4 : ∀ i t, MemLp (fun y => y) 4 (ρ i t)) (hκ : 0 ≤ κ)
    (hmom : ∀ i t, ∫ y, y ^ 4 ∂ρ i t ≤ 3 + κ) (hs : ‖B * Bᵀ‖ ≤ s) (hlam : 0 < lam) {ν : ℝ}
    (hν : 0 < ν)
    (hνeq : ν - lam = ν * (B * Bᵀ * (B * Bᵀ + ν • 1)⁻¹).trace / Fintype.card ι)
    (A : Matrix d d ℝ) {a : ℝ} (ha : ‖A‖ ≤ a) :
    ∫ z, ((A * 𝐆[fun i => B *ᵥ z i]).trace / Fintype.card d -
        ν / lam * (A * (B * Bᵀ + ν • 1)⁻¹).trace / Fintype.card d) ^ 2
          ∂Measure.pi (fun i => Measure.pi (ρ i)) ≤
      Fintype.card ι * a ^ 2 / (lam ^ 2 * Fintype.card d ^ 2) +
        (a / lam ^ 2 * (1 + Fintype.card d / Fintype.card ι * (s ^ 2 / lam ^ 2)) *
          𝛈[(2 + κ) * Fintype.card d * s ^ 2, s, lam, Fintype.card d, Fintype.card ι]) ^ 2 := by
  have H (i : ι) := samples_of_independent_entries (B := B) (h1 i) (h2 i) (h4 i) hκ (hmom i) hs
  have : ∀ i, IsProbabilityMeasure ((Measure.pi (ρ i)).map (B *ᵥ ·)) := fun i =>
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const.matrix_mulVec continuous_id).aemeasurable).2 inferInstance
  rw [← integral_pi_map_mulVec (measurable_trace_sub_sq hlam A _ _)]
  exact integral_sq_trace_resolvent_sub_le (fun i => (H i).1) (fun i => (H i).2.1)
    (fun i => (H i).2.2) hs hlam hν hνeq A ha

end IndependentEntries

/-- **The deterministic equivalent for samples `B zᵢ` in the proportional limit.** -/
theorem tendsto_integral_sq_trace_resolvent_sub_of_independent_entries {d τ ι : ℕ → Type*}
    [∀ k, Fintype (d k)] [∀ k, DecidableEq (d k)] [∀ k, Fintype (τ k)] [∀ k, Fintype (ι k)]
    {B : ∀ k, Matrix (d k) (τ k) ℝ} {ρ : ∀ k, ι k → τ k → Measure ℝ}
    [∀ k i t, IsProbabilityMeasure (ρ k i t)] {κ s lam a α : ℝ} {ν : ℕ → ℝ}
    {A : ∀ k, Matrix (d k) (d k) ℝ} (h1 : ∀ k i t, ∫ y, y ∂ρ k i t = 0)
    (h2 : ∀ k i t, ∫ y, y ^ 2 ∂ρ k i t = 1) (h4 : ∀ k i t, MemLp (fun y => y) 4 (ρ k i t))
    (hκ : 0 ≤ κ) (hmom : ∀ k i t, ∫ y, y ^ 4 ∂ρ k i t ≤ 3 + κ)
    (hs : ∀ k, ‖B k * (B k)ᵀ‖ ≤ s) (hlam : 0 < lam) (hν : ∀ k, 0 < ν k)
    (hνeq : ∀ k, ν k - lam =
      ν k * (B k * (B k)ᵀ * (B k * (B k)ᵀ + ν k • 1)⁻¹).trace / Fintype.card (ι k))
    (ha : ∀ k, ‖A k‖ ≤ a) (hα : 0 < α)
    (hn : Tendsto (fun k => Fintype.card (ι k)) atTop atTop)
    (hratio : Tendsto (fun k => (Fintype.card (d k) : ℝ) / Fintype.card (ι k)) atTop (𝓝 α)) :
    Tendsto (fun k => ∫ z, ((A k * (((Fintype.card (ι k) : ℝ)⁻¹ •
            ∑ i, vecMulVec (B k *ᵥ z i) (B k *ᵥ z i)) + lam • 1)⁻¹).trace / Fintype.card (d k) -
        ν k / lam * (A k * (B k * (B k)ᵀ + ν k • 1)⁻¹).trace / Fintype.card (d k)) ^ 2
          ∂Measure.pi fun i => Measure.pi (ρ k i)) atTop (𝓝 0) := by
  have hB (k : ℕ) : Continuous fun w : τ k → ℝ => B k *ᵥ w :=
    continuous_const.matrix_mulVec continuous_id
  have : ∀ k i, IsProbabilityMeasure ((Measure.pi (ρ k i)).map (B k *ᵥ ·)) :=
    fun k i => (Measure.isProbabilityMeasure_map_iff (hB k).aemeasurable).2 inferInstance
  have H (k : ℕ) (i : ι k) := samples_of_independent_entries (B := B k) (h1 k i) (h2 k i)
    (h4 k i) hκ (hmom k i) (hs k)
  have hdinv : Tendsto (fun k => (Fintype.card (d k) : ℝ)⁻¹) atTop (𝓝 0) := by
    have h := (hratio.inv₀ hα.ne').mul
      (tendsto_natCast_atTop_atTop.comp hn).inv_tendsto_atTop
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with k hk
    have : (Fintype.card (ι k) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    simp only [Pi.inv_apply, Function.comp_apply]
    field_simp
  have hvd : Tendsto (fun k => (2 + κ) * Fintype.card (d k) * s ^ 2 /
      (Fintype.card (d k) : ℝ) ^ 2) atTop (𝓝 0) := by
    have h := hdinv.const_mul ((2 + κ) * s ^ 2)
    rw [mul_zero] at h
    refine h.congr fun k => ?_
    rcases eq_or_ne (Fintype.card (d k) : ℝ) 0 with h0 | h0
    · simp [h0]
    · field_simp
  refine (tendsto_integral_sq_trace_resolvent_sub (ρ := fun k i => (Measure.pi (ρ k i)).map
    (B k *ᵥ ·)) (fun k i => (H k i).1) (fun k i => (H k i).2.1) (fun k i => (H k i).2.2)
    hs hlam hν hνeq ha hα hn hratio hvd).congr fun k => ?_
  exact integral_pi_map_mulVec (measurable_trace_sub_sq hlam (A k) _ _)

end ProbabilityTheory
