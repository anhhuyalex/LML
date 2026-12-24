/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiStdGaussian
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import TauCeti.Probability.Distributions.Gaussian.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Price's theorem

The derivative of `E F(A(s) ξ)`, for a standard Gaussian vector `ξ` and a differentiable family of
matrices `A(s)`, involves only `A' Aᵀ` paired with the Hessian of `F`. Since the Hessian is
symmetric this is half the derivative of the covariance `A Aᵀ`.

## Main results

* `ProbabilityTheory.hasDerivAt_integral_comp_mulVec_pi_gaussianReal`: Price's theorem.
-/

public section

open MeasureTheory Filter Matrix Real
open scoped Topology

namespace ProbabilityTheory

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "γⁿ" => Measure.pi fun _ : ι => gaussianReal 0 1

omit [Fintype κ] in
/-- The coordinates of a standard Gaussian vector together with a linear image of it are jointly
Gaussian. -/
private theorem hasGaussianLaw_elim_mulVec [Finite κ] (A : Matrix κ ι ℝ) :
    HasGaussianLaw (fun ξ : ι → ℝ => fun s => Sum.elim (fun i ξ => ξ i)
      (fun l ξ => (A *ᵥ ξ) l) s ξ) γⁿ := by
  have := Fintype.ofFinite κ
  have h : HasGaussianLaw (fun ξ : ι → ℝ => ξ) γⁿ := IsGaussian.hasGaussianLaw_id
  let L : (ι → ℝ) →ₗ[ℝ] (ι ⊕ κ → ℝ) :=
    { toFun := fun ξ => Sum.elim ξ (A *ᵥ ξ)
      map_add' := fun x y => by funext s; cases s <;> simp [mulVec_add]
      map_smul' := fun c x => by funext s; cases s <;> simp [mulVec_smul] }
  refine (h.map_fun L.toContinuousLinearMap).congr (Eventually.of_forall fun ξ => ?_)
  funext s
  cases s <;> rfl

/-- Exponential growth is preserved by a matrix with bounded entries. -/
private theorem exp_growth_mulVec {C c K : ℝ} (hC : 0 ≤ C) {B : Matrix κ ι ℝ}
    (hB : ∀ l i, |B l i| ≤ K) (y : ι → ℝ) :
    C * exp (c * ∑ l, |(B *ᵥ y) l|) ≤
      C * exp (max c 0 * (Fintype.card κ * K) * ∑ i, |y i|) := by
  have h (l : κ) : |(B *ᵥ y) l| ≤ K * ∑ i, |y i| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB l i) (abs_nonneg _)
  have hsum : ∑ l, |(B *ᵥ y) l| ≤ Fintype.card κ * K * ∑ i, |y i| := by
    refine (Finset.sum_le_sum fun l _ => h l).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC
  rw [mul_assoc (max c 0)]
  exact (mul_le_mul_of_nonneg_right (le_max_left c 0)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsum (le_max_right _ _))

/-- A coordinate times a function of exponential growth of a linear image is integrable. -/
private theorem integrable_eval_mul_comp_mulVec (A : Matrix κ ι ℝ) (i : ι) {G : (κ → ℝ) → ℝ}
    (hG : Measurable G) {C c K : ℝ} (hC : 0 ≤ C)
    (hG0 : ∀ x, |G x| ≤ C * exp (c * ∑ l, |x l|)) (hA : ∀ l i, |A l i| ≤ K) :
    Integrable (fun ξ => ξ i * G (A *ᵥ ξ)) γⁿ := by
  have hXg : HasGaussianLaw (fun ξ : ι → ℝ => fun i => ξ i) γⁿ := IsGaussian.hasGaussianLaw_id
  refine integrable_comp_of_exp_growth hXg (F := fun y => y i * G (A *ᵥ y))
    ((measurable_pi_apply i).mul (hG.comp (by fun_prop : Continuous fun y => A *ᵥ y).measurable))
    (C := C) (c := max c 0 * (Fintype.card κ * K) + 1) fun y => ?_
  have hi : |y i| ≤ exp (∑ i, |y i|) :=
    (Finset.single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  rw [abs_mul]
  refine (mul_le_mul hi ((hG0 _).trans (exp_growth_mulVec hC hA y)) (abs_nonneg _)
    (exp_pos _).le).trans_eq ?_
  rw [add_mul, one_mul, exp_add]
  ring

/-- Gaussian integration by parts for a function of a linear image of a standard Gaussian
vector. -/
private theorem integral_eval_mul_comp_mulVec [DecidableEq κ] (A : Matrix κ ι ℝ) (i : ι)
    {G : (κ → ℝ) → ℝ} (hG : Differentiable ℝ G) {C c : ℝ}
    (hG0 : ∀ x, |G x| ≤ C * exp (c * ∑ l, |x l|))
    (hG1 : ∀ k x, |fderiv ℝ G x (Pi.single k 1)| ≤ C * exp (c * ∑ l, |x l|)) :
    ∫ ξ, ξ i * G (A *ᵥ ξ) ∂γⁿ =
      ∑ k, A k i * ∫ ξ, fderiv ℝ G (A *ᵥ ξ) (Pi.single k 1) ∂γⁿ := by
  classical
  have hcov (k : κ) : ∫ ξ, ξ i * (A *ᵥ ξ) k ∂γⁿ = A k i := by
    have hi (j : ι) : Integrable (fun ξ : ι → ℝ => A k j * (ξ i * ξ j)) γⁿ :=
      (((hasGaussianLaw_elim_mulVec A).eval (Sum.inl i)).memLp_two.integrable_mul
        ((hasGaussianLaw_elim_mulVec A).eval (Sum.inl j)).memLp_two).const_mul _
    simp only [mulVec, dotProduct, Finset.mul_sum, mul_left_comm (_ : ℝ) (A k _)]
    rw [integral_finsetSum _ fun j _ => hi j]
    simp [integral_const_mul, integral_pi_gaussianReal_coord_mul]
  have h := integral_mul_comp_eq_sum_integral_mul_of_sum (hasGaussianLaw_elim_mulVec A) (i := i)
    ((integral_comp_eval (μ := fun _ : ι => gaussianReal 0 1) (i := i) (f := id)
      aestronglyMeasurable_id).trans integral_id_gaussianReal) hG hG0
    (D := fun _ => C) (d := fun _ => c) hG1
  simpa only [hcov] using h

/-- The derivative of the average along the family, before integration by parts. -/
private theorem hasDerivAt_integral_comp_mulVec_fderiv {F : (κ → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    {C c K : ℝ} (hC : 0 ≤ C) (hF0 : ∀ x, |F x| ≤ C * exp (c * ∑ l, |x l|))
    [DecidableEq κ] (hF1 : ∀ l x, |fderiv ℝ F x (Pi.single l 1)| ≤ C * exp (c * ∑ l, |x l|))
    {A A' : ℝ → Matrix κ ι ℝ} {t : ℝ}
    (hA : ∀ᶠ s in 𝓝 t, ∀ l i, HasDerivAt (fun s => A s l i) (A' s l i) s ∧ |A s l i| ≤ K ∧
      |A' s l i| ≤ K) (hK : 0 ≤ K) :
    HasDerivAt (fun s => ∫ ξ, F (A s *ᵥ ξ) ∂γⁿ)
      (∫ ξ, fderiv ℝ F (A t *ᵥ ξ) (A' t *ᵥ ξ) ∂γⁿ) t := by
  have hXg : HasGaussianLaw (fun ξ : ι → ℝ => fun i => ξ i) γⁿ := IsGaussian.hasGaussianLaw_id
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hdc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have ht := hA.self_of_nhds
  refine hasDerivAt_integral_comp_of_exp_growth_of_mem_nhds hXg
    (G := fun s y => F (A s *ᵥ y)) (G' := fun s y => fderiv ℝ F (A s *ᵥ y) (A' s *ᵥ y)) hA
    (fun s _ => (hF.continuous.comp (by fun_prop : Continuous fun y => A s *ᵥ y)).measurable)
    ((hdc.comp (by fun_prop : Continuous fun y => A t *ᵥ y)).clm_apply
      (by fun_prop : Continuous fun y => A' t *ᵥ y)).measurable
    (fun s hs y => ?_) (C := Fintype.card κ * (C * K))
    (c := max c 0 * (Fintype.card κ * K) + 1) (fun s hs y => ?_)
    (C₀ := C) (c₀ := max c 0 * (Fintype.card κ * K))
    (fun y => (hF0 _).trans (exp_growth_mulVec hC (fun l i => (ht l i).2.1) y))
  · have hd : HasDerivAt (fun s => A s *ᵥ y) (A' s *ᵥ y) s :=
      hasDerivAt_pi.2 fun l => HasDerivAt.fun_sum fun i _ => ((hs l i).1).mul_const (y i)
    exact (hFd _).hasFDerivAt.comp_hasDerivAt s hd
  set S := ∑ i, |y i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hv (l : κ) : |(A' s *ᵥ y) l| ≤ K * exp S := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hs l i).2.2 (abs_nonneg _))).trans ?_
    rw [← Finset.mul_sum, ← hS]
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp S)) hK
  have hterm (l : κ) : |(A' s *ᵥ y) l * fderiv ℝ F (A s *ᵥ y) (Pi.single l 1)| ≤
      C * K * exp ((max c 0 * (Fintype.card κ * K) + 1) * S) := by
    rw [abs_mul]
    refine (mul_le_mul (hv l) ((hF1 l _).trans (exp_growth_mulVec hC (fun l i => (hs l i).2.1) y))
      (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [add_mul, one_mul, exp_add]
    ring
  have hexp : fderiv ℝ F (A s *ᵥ y) (A' s *ᵥ y) =
      ∑ l, (A' s *ᵥ y) l * fderiv ℝ F (A s *ᵥ y) (Pi.single l 1) := by
    conv_lhs => rw [← Finset.univ_sum_single (A' s *ᵥ y)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hexp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => hterm l).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **Price's theorem**: the derivative of a Gaussian average along a differentiable family of
linear images of a standard Gaussian vector. -/
theorem hasDerivAt_integral_comp_mulVec_pi_gaussianReal [DecidableEq κ] {F : (κ → ℝ) → ℝ}
    (hF : ContDiff ℝ 2 F) {C c : ℝ} (hF0 : ∀ x, |F x| ≤ C * exp (c * ∑ l, |x l|))
    (hF1 : ∀ l x, |fderiv ℝ F x (Pi.single l 1)| ≤ C * exp (c * ∑ l, |x l|))
    (hF2 : ∀ k l x, |fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1)) x (Pi.single k 1)| ≤
      C * exp (c * ∑ l, |x l|))
    {A A' : ℝ → Matrix κ ι ℝ} {t : ℝ}
    (hA : ∀ᶠ s in 𝓝 t, ∀ l i, HasDerivAt (fun s => A s l i) (A' s l i) s)
    (hA' : ∀ l i, ContinuousAt (fun s => A' s l i) t) :
    HasDerivAt (fun s => ∫ ξ, F (A s *ᵥ ξ) ∂γⁿ)
      (∑ l, ∑ k, (∑ i, A' t l i * A t k i) *
        ∫ ξ, fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1)) (A t *ᵥ ξ) (Pi.single k 1) ∂γⁿ)
      t := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hdF (l : κ) : ContDiff ℝ 1 fun y => fderiv ℝ F y (Pi.single l 1) :=
    (hF.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hC : 0 ≤ C := by simpa using (abs_nonneg (F 0)).trans (hF0 0)
  set K := ∑ l, ∑ i, (|A t l i| + |A' t l i|) + 1 with hKdef
  have hK : 0 ≤ K := by positivity
  have hlt (l : κ) (i : ι) : |A t l i| < K ∧ |A' t l i| < K := by
    have h : |A t l i| + |A' t l i| ≤ ∑ l, ∑ i, (|A t l i| + |A' t l i|) :=
      (Finset.single_le_sum (f := fun i => |A t l i| + |A' t l i|) (fun _ _ => by positivity)
        (Finset.mem_univ i)).trans (Finset.single_le_sum
          (f := fun l => ∑ i, (|A t l i| + |A' t l i|)) (fun _ _ => by positivity)
          (Finset.mem_univ l))
    constructor <;> linarith [abs_nonneg (A t l i), abs_nonneg (A' t l i)]
  have hnear : ∀ᶠ s in 𝓝 t, ∀ l i, HasDerivAt (fun s => A s l i) (A' s l i) s ∧
      |A s l i| ≤ K ∧ |A' s l i| ≤ K := by
    refine eventually_all.2 fun l => eventually_all.2 fun i => ?_
    filter_upwards [hA, (hA.self_of_nhds l i).continuousAt.abs.eventually (gt_mem_nhds (hlt l i).1),
      (hA' l i).abs.eventually (gt_mem_nhds (hlt l i).2)] with s h1 h2 h3
    exact ⟨h1 l i, h2.le, h3.le⟩
  refine (hasDerivAt_integral_comp_mulVec_fderiv (hF.of_le one_le_two) hC hF0 hF1 hnear
    hK).congr_deriv ?_
  have hint (l : κ) (i : ι) : Integrable
      (fun ξ => A' t l i * (ξ i * fderiv ℝ F (A t *ᵥ ξ) (Pi.single l 1))) γⁿ :=
    (integrable_eval_mul_comp_mulVec (A t) i ((hdF l).continuous.measurable) hC (hF1 l)
      (fun l i => (hlt l i).1.le)).const_mul _
  have hexp (ξ : ι → ℝ) : fderiv ℝ F (A t *ᵥ ξ) (A' t *ᵥ ξ) =
      ∑ l, ∑ i, A' t l i * (ξ i * fderiv ℝ F (A t *ᵥ ξ) (Pi.single l 1)) := by
    conv_lhs => rw [← Finset.univ_sum_single (A' t *ᵥ ξ)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show Pi.single l ((A' t *ᵥ ξ) l) = (A' t *ᵥ ξ) l • Pi.single l (1 : ℝ) by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mulVec, dotProduct,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ => hint l i]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun i _ => hint l i]
  simp_rw [integral_const_mul, integral_eval_mul_comp_mulVec (A t) _
    ((hdF l).differentiable one_ne_zero) (hF1 l) (fun k x => hF2 k l x), Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

end ProbabilityTheory
