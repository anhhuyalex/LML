/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.DiagonalMatrixPath
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.PiStdGaussian
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.IntegrationByParts.GaussianVector
public import TauCeti.Probability.Distributions.Gaussian.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Price's theorem

The derivative of `E F(A(s) ξ)`, for a standard Gaussian vector `ξ` and a differentiable family of
matrices `A(s)`, involves only `A' Aᵀ` paired with the Hessian of `F`. Since the Hessian is
symmetric this is half the derivative of the covariance `A Aᵀ`.  The functional may also depend on
a parameter `τ(s)`, which adds the term `E ∂_τ F τ'`.

## Main results

* `ProbabilityTheory.hasDerivAt_integral_comp_prodMk_mulVec_pi_gaussianReal`: Price's theorem for a
  functional with a parameter.
* `ProbabilityTheory.hasDerivAt_integral_comp_mulVec_pi_gaussianReal`: Price's theorem.
* `ProbabilityTheory.hasDerivAt_integral_comp_mul_pi_gaussianReal`: the case of independent
  coordinates whose standard deviations change.

## References

G. R. Price, *A useful theorem for nonlinear devices having Gaussian inputs*, 1958; M. Talagrand,
*Mean Field Models for Spin Glasses*, Volume I, Lemma 1.3.1.
-/

public section

open MeasureTheory Filter Matrix Real
open scoped Topology

namespace ProbabilityTheory

/-- Partial derivatives of a function of `(τ, y)` in the `y`-direction are those of the section
`y ↦ F (c, y)`. -/
theorem fderiv_section_apply {T E G : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : T × E → G} (hF : Differentiable ℝ F) (c : T) (y w : E) :
    fderiv ℝ (fun y => F (c, y)) y w = fderiv ℝ F (c, y) (0, w) := by
  have h : HasFDerivAt (fun y => F (c, y)) (fderiv ℝ F (c, y) ∘L
      (ContinuousLinearMap.inr ℝ T E)) y :=
    (hF (c, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right c y)
  rw [h.fderiv]
  rfl

variable {ι κ T : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup T] [NormedSpace ℝ T]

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

omit [Fintype κ] in
/-- A coordinate of a linear image grows at most exponentially. -/
private theorem abs_mulVec_apply_le_exp {K : ℝ} (hK : 0 ≤ K) {B : Matrix κ ι ℝ}
    (hB : ∀ l i, |B l i| ≤ K) (y : ι → ℝ) (l : κ) : |(B *ᵥ y) l| ≤ K * exp (∑ i, |y i|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (hB l i) (abs_nonneg _))).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
    (add_one_le_exp _)) hK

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
private theorem hasDerivAt_integral_comp_prodMk_mulVec_fderiv [DecidableEq κ]
    {F : T × (κ → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) {τ τ' : ℝ → T} {A A' : ℝ → Matrix κ ι ℝ}
    {t C c K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (h : ∀ᶠ s in 𝓝 t, HasDerivAt τ (τ' s) s ∧
      (∀ l i, HasDerivAt (fun s => A s l i) (A' s l i) s ∧ |A s l i| ≤ K ∧ |A' s l i| ≤ K) ∧
      (∀ y, |F (τ s, y)| ≤ C * exp (c * ∑ l, |y l|)) ∧
      (∀ l y, |fderiv ℝ F (τ s, y) (0, Pi.single l 1)| ≤ C * exp (c * ∑ l, |y l|)) ∧
      ∀ y, |fderiv ℝ F (τ s, y) (τ' s, 0)| ≤ C * exp (c * ∑ l, |y l|)) :
    HasDerivAt (fun s => ∫ ξ, F (τ s, A s *ᵥ ξ) ∂γⁿ)
      (∫ ξ, fderiv ℝ F (τ t, A t *ᵥ ξ) (τ' t, A' t *ᵥ ξ) ∂γⁿ) t := by
  have hXg : HasGaussianLaw (fun ξ : ι → ℝ => fun i => ξ i) γⁿ := IsGaussian.hasGaussianLaw_id
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hpt (s : ℝ) : Continuous fun y : ι → ℝ => (τ s, A s *ᵥ y) :=
    continuous_const.prodMk (by fun_prop)
  have ht := h.self_of_nhds
  refine hasDerivAt_integral_comp_of_exp_growth_of_mem_nhds hXg
    (G := fun s y => F (τ s, A s *ᵥ y))
    (G' := fun s y => fderiv ℝ F (τ s, A s *ᵥ y) (τ' s, A' s *ᵥ y)) h
    (fun s _ => (hF.continuous.comp (hpt s)).measurable)
    (fun s hs y => ?_) (C := C + Fintype.card κ * (C * K))
    (c := max c 0 * (Fintype.card κ * K) + 1) (fun s hs y => ?_)
    (C₀ := C) (c₀ := max c 0 * (Fintype.card κ * K))
    (fun y => (ht.2.2.1 _).trans (exp_growth_mulVec hC (fun l i => (ht.2.1 l i).2.1) y))
  · have hd : HasDerivAt (fun s => A s *ᵥ y) (A' s *ᵥ y) s :=
      hasDerivAt_pi.2 fun l => HasDerivAt.fun_sum fun i _ => ((hs.2.1 l i).1).mul_const (y i)
    exact (hFd _).hasFDerivAt.comp_hasDerivAt s (hs.1.prodMk hd)
  obtain ⟨-, hA, -, hF1, hFτ⟩ := hs
  set S := ∑ i, |y i| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hv (l : κ) : |(A' s *ᵥ y) l| ≤ K * exp S :=
    abs_mulVec_apply_le_exp hK (fun l i => (hA l i).2.2) y l
  have hgrow := exp_growth_mulVec (c := c) hC (fun l i => (hA l i).2.1) y
  have hterm (l : κ) : |(A' s *ᵥ y) l * fderiv ℝ F (τ s, A s *ᵥ y) (0, Pi.single l 1)| ≤
      C * K * exp ((max c 0 * (Fintype.card κ * K) + 1) * S) := by
    rw [abs_mul]
    refine (mul_le_mul (hv l) ((hF1 l _).trans hgrow) (abs_nonneg _)
      (by positivity)).trans_eq ?_
    rw [add_mul, one_mul, exp_add]
    ring
  have hτ : |fderiv ℝ F (τ s, A s *ᵥ y) (τ' s, 0)| ≤
      C * exp ((max c 0 * (Fintype.card κ * K) + 1) * S) := by
    refine ((hFτ _).trans hgrow).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC)
    rw [add_mul, one_mul]
    exact le_add_of_nonneg_right hS0
  have hsplit : ((τ' s, A' s *ᵥ y) : T × (κ → ℝ)) = (τ' s, 0) + (0, A' s *ᵥ y) := by
    ext <;> simp
  have hexp : fderiv ℝ F (τ s, A s *ᵥ y) (0, A' s *ᵥ y) =
      ∑ l, (A' s *ᵥ y) l * fderiv ℝ F (τ s, A s *ᵥ y) (0, Pi.single l 1) := by
    simp only [← fderiv_section_apply hFd]
    exact ContinuousLinearMap.apply_eq_sum_smul_single _ _
  rw [hsplit, map_add, hexp]
  refine (abs_add_le _ _).trans ((add_le_add hτ ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun l _ => hterm l))).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Integration by parts for the derivative of a functional in the direction `B ξ` of a second
linear image. -/
private theorem integral_fderiv_comp_mulVec_mulVec [DecidableEq κ] {F : (κ → ℝ) → ℝ}
    (hF : ContDiff ℝ 2 F) {C c : ℝ} (hC : 0 ≤ C)
    (hF1 : ∀ l x, |fderiv ℝ F x (Pi.single l 1)| ≤ C * exp (c * ∑ l, |x l|))
    (hF2 : ∀ k l x, |fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1)) x (Pi.single k 1)| ≤
      C * exp (c * ∑ l, |x l|))
    (A B : Matrix κ ι ℝ) :
    ∫ ξ, fderiv ℝ F (A *ᵥ ξ) (B *ᵥ ξ) ∂γⁿ =
      ∑ l, ∑ k, (∑ i, B l i * A k i) *
        ∫ ξ, fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1)) (A *ᵥ ξ) (Pi.single k 1) ∂γⁿ := by
  have hdF (l : κ) : ContDiff ℝ 1 fun y => fderiv ℝ F y (Pi.single l 1) :=
    (hF.fderiv_right (by norm_num)).clm_apply contDiff_const
  set K := ∑ l, ∑ i, |A l i|
  have hAK (l : κ) (i : ι) : |A l i| ≤ K :=
    (Finset.single_le_sum (f := fun i => |A l i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun l => ∑ i, |A l i|)
        (fun _ _ => by positivity) (Finset.mem_univ l))
  have hint (l : κ) (i : ι) : Integrable
      (fun ξ => B l i * (ξ i * fderiv ℝ F (A *ᵥ ξ) (Pi.single l 1))) γⁿ :=
    (integrable_eval_mul_comp_mulVec A i ((hdF l).continuous.measurable) hC (hF1 l)
      hAK).const_mul _
  have hexp (ξ : ι → ℝ) : fderiv ℝ F (A *ᵥ ξ) (B *ᵥ ξ) =
      ∑ l, ∑ i, B l i * (ξ i * fderiv ℝ F (A *ᵥ ξ) (Pi.single l 1)) := by
    rw [ContinuousLinearMap.apply_eq_sum_smul_single (fderiv ℝ F (A *ᵥ ξ))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_eq_mul, mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  simp_rw [hexp]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun i _ => hint l i]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun i _ => hint l i]
  simp_rw [integral_const_mul, integral_eval_mul_comp_mulVec A _
    ((hdF l).differentiable one_ne_zero) (hF1 l) (fun k x => hF2 k l x), Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

omit [Fintype ι] [Fintype κ] in
/-- Near `t`, a differentiable family of matrices with continuous derivative is bounded together
with its derivative. -/
private theorem exists_eventually_abs_le [Finite ι] [Finite κ] {A A' : ℝ → Matrix κ ι ℝ} {t : ℝ}
    (hA : ∀ᶠ s in 𝓝 t, ∀ l i, HasDerivAt (fun s => A s l i) (A' s l i) s)
    (hA' : ∀ l i, ContinuousAt (fun s => A' s l i) t) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ s in 𝓝 t, ∀ l i, HasDerivAt (fun s => A s l i) (A' s l i) s ∧
      |A s l i| ≤ K ∧ |A' s l i| ≤ K := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  set K := ∑ l, ∑ i, (|A t l i| + |A' t l i|) + 1 with hKdef
  refine ⟨K, by positivity, eventually_all.2 fun l => eventually_all.2 fun i => ?_⟩
  have h : |A t l i| + |A' t l i| ≤ ∑ l, ∑ i, (|A t l i| + |A' t l i|) :=
    (Finset.single_le_sum (f := fun i => |A t l i| + |A' t l i|) (fun _ _ => by positivity)
      (Finset.mem_univ i)).trans (Finset.single_le_sum
        (f := fun l => ∑ i, (|A t l i| + |A' t l i|)) (fun _ _ => by positivity)
        (Finset.mem_univ l))
  have h1 : |A t l i| < K := by linarith [abs_nonneg (A' t l i)]
  have h2 : |A' t l i| < K := by linarith [abs_nonneg (A t l i)]
  filter_upwards [hA, (hA.self_of_nhds l i).continuousAt.abs.eventually (gt_mem_nhds h1),
    (hA' l i).abs.eventually (gt_mem_nhds h2)] with s hs hs1 hs2
  exact ⟨hs l i, hs1.le, hs2.le⟩

/-- **Price's theorem with a parameter**: the derivative of `s ↦ E F(τ s, A s ξ)` for a standard
Gaussian vector `ξ` is the covariance term of Price's theorem plus `E ∂_τ F τ'`. -/
theorem hasDerivAt_integral_comp_prodMk_mulVec_pi_gaussianReal [DecidableEq κ]
    {F : T × (κ → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) {τ τ' : ℝ → T} {t C c : ℝ}
    (h : ∀ᶠ s in 𝓝 t, HasDerivAt τ (τ' s) s ∧
      (∀ y, |F (τ s, y)| ≤ C * exp (c * ∑ l, |y l|)) ∧
      (∀ l y, |fderiv ℝ F (τ s, y) (0, Pi.single l 1)| ≤ C * exp (c * ∑ l, |y l|)) ∧
      ∀ y, |fderiv ℝ F (τ s, y) (τ' s, 0)| ≤ C * exp (c * ∑ l, |y l|))
    (hFt : ContDiff ℝ 2 fun y => F (τ t, y))
    (hF2 : ∀ k l y, |fderiv ℝ (fun y => fderiv ℝ (fun y => F (τ t, y)) y (Pi.single l 1)) y
      (Pi.single k 1)| ≤ C * exp (c * ∑ l, |y l|))
    {A A' : ℝ → Matrix κ ι ℝ}
    (hA : ∀ᶠ s in 𝓝 t, ∀ l i, HasDerivAt (fun s => A s l i) (A' s l i) s)
    (hA' : ∀ l i, ContinuousAt (fun s => A' s l i) t) :
    HasDerivAt (fun s => ∫ ξ, F (τ s, A s *ᵥ ξ) ∂γⁿ)
      ((∑ l, ∑ k, (∑ i, A' t l i * A t k i) *
        ∫ ξ, fderiv ℝ (fun y => fderiv ℝ (fun y => F (τ t, y)) y (Pi.single l 1))
          (A t *ᵥ ξ) (Pi.single k 1) ∂γⁿ) +
        ∫ ξ, fderiv ℝ F (τ t, A t *ᵥ ξ) (τ' t, 0) ∂γⁿ) t := by
  have hXg : HasGaussianLaw (fun ξ : ι → ℝ => fun i => ξ i) γⁿ := IsGaussian.hasGaussianLaw_id
  have hFd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hdc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have ht := h.self_of_nhds
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (ht.2.1 0)
  obtain ⟨K, hK, hnear⟩ := exists_eventually_abs_le hA hA'
  have hAK (l : κ) (i : ι) : |A t l i| ≤ K := (hnear.self_of_nhds l i).2.1
  refine (hasDerivAt_integral_comp_prodMk_mulVec_fderiv hF hC hK (by
    filter_upwards [h, hnear] with s h1 h2
    exact ⟨h1.1, h2, h1.2⟩)).congr_deriv ?_
  have hpt : Continuous fun y : ι → ℝ => (τ t, A t *ᵥ y) :=
    continuous_const.prodMk (by fun_prop)
  have hintτ : Integrable (fun ξ => fderiv ℝ F (τ t, A t *ᵥ ξ) (τ' t, 0)) γⁿ :=
    integrable_comp_of_exp_growth hXg (F := fun y => fderiv ℝ F (τ t, A t *ᵥ y) (τ' t, 0))
      ((hdc.comp hpt).clm_apply continuous_const).measurable
      (fun y => (ht.2.2.2 _).trans (exp_growth_mulVec hC hAK y))
  have hG1 (l : κ) (x : κ → ℝ) : |fderiv ℝ (fun y => F (τ t, y)) x (Pi.single l 1)| ≤
      C * exp (c * ∑ l, |x l|) := by
    rw [fderiv_section_apply hFd]
    exact ht.2.2.1 l x
  have hint : Integrable
      (fun ξ => fderiv ℝ (fun y => F (τ t, y)) (A t *ᵥ ξ) (A' t *ᵥ ξ)) γⁿ := by
    have hsum := integrable_finsetSum (μ := γⁿ) Finset.univ fun l (_ : l ∈ Finset.univ) =>
      integrable_finsetSum (μ := γⁿ) Finset.univ fun i (_ : i ∈ Finset.univ) =>
        (integrable_eval_mul_comp_mulVec (A t) i (G := fun x =>
          fderiv ℝ (fun y => F (τ t, y)) x (Pi.single l 1))
          (((hFt.continuous_fderiv two_ne_zero).clm_apply continuous_const).measurable) hC
          (hG1 l) hAK).const_mul (A' t l i)
    refine hsum.congr (.of_forall fun ξ => ?_)
    change _ = fderiv ℝ (fun y => F (τ t, y)) (A t *ᵥ ξ) (A' t *ᵥ ξ)
    rw [ContinuousLinearMap.apply_eq_sum_smul_single (fderiv ℝ (fun y => F (τ t, y)) (A t *ᵥ ξ))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_eq_mul, mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  rw [← integral_fderiv_comp_mulVec_mulVec hFt hC hG1 hF2, ← integral_add hint hintτ]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  beta_reduce
  have hsplit : ((τ' t, A' t *ᵥ ξ) : T × (κ → ℝ)) = (0, A' t *ᵥ ξ) + (τ' t, 0) := by
    ext <;> simp
  rw [hsplit, map_add, fderiv_section_apply hFd]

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
  have hG : ContDiff ℝ 2 fun p : ℝ × (κ → ℝ) => F p.2 := hF.comp contDiff_snd
  have hd (a : ℝ) (y w : κ → ℝ) :
      fderiv ℝ (fun p : ℝ × (κ → ℝ) => F p.2) (a, y) (0, w) = fderiv ℝ F y w :=
    (fderiv_section_apply (hG.differentiable two_ne_zero) a y w).symm
  have hC : 0 ≤ C := by simpa using (abs_nonneg (F 0)).trans (hF0 0)
  have h := hasDerivAt_integral_comp_prodMk_mulVec_pi_gaussianReal (hG.of_le one_le_two)
    (τ := fun _ => (0 : ℝ)) (τ' := fun _ => 0) (t := t) (C := C) (c := c)
    (.of_forall fun s => ⟨hasDerivAt_const s 0, hF0, fun l y => by rw [hd]; exact hF1 l y,
      fun y => by
        rw [show (((0 : ℝ), (0 : κ → ℝ)) : ℝ × (κ → ℝ)) = 0 from rfl, map_zero, abs_zero]
        positivity⟩) hF hF2 hA hA'
  simpa [← Prod.zero_eq_mk] using h

/-- **Price's theorem for independent coordinates**: the derivative of `s ↦ E F(a s * ξ)`, where
the coordinates of `a s * ξ` are independent Gaussian variables with standard deviations
`a i s`. -/
theorem hasDerivAt_integral_comp_mul_pi_gaussianReal [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ 2 F) {t C c : ℝ} (hF0 : ∀ y, |F y| ≤ C * exp (c * ∑ l, |y l|))
    (hF1 : ∀ l y, |fderiv ℝ F y (Pi.single l 1)| ≤ C * exp (c * ∑ l, |y l|))
    (hF2 : ∀ k l y, |fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1)) y (Pi.single k 1)| ≤
      C * exp (c * ∑ l, |y l|)) {a a' : ι → ℝ → ℝ}
    (ha : ∀ i, ∀ᶠ s in 𝓝 t, HasDerivAt (a i) (a' i s) s) (ha' : ∀ i, ContinuousAt (a' i) t) :
    HasDerivAt (fun s => ∫ ξ, F (fun i => a i s * ξ i) ∂γⁿ)
      (∑ l, a' l t * a l t * ∫ ξ, fderiv ℝ (fun y => fderiv ℝ F y (Pi.single l 1))
        (fun i => a i t * ξ i) (Pi.single l 1) ∂γⁿ) t := by
  have hd (s : ℝ) (ξ : ι → ℝ) : (fun i => a i s * ξ i) = diagonal (fun i => a i s) *ᵥ ξ :=
    funext fun i => (mulVec_diagonal (fun i => a i s) ξ i).symm
  simp only [hd]
  exact (hasDerivAt_integral_comp_mulVec_pi_gaussianReal hF hF0 hF1 hF2
    (eventually_hasDerivAt_diagonal_apply ha) (continuousAt_diagonal_apply ha')).congr_deriv
      (sum_sum_diagonal_mul_diagonal_mul _ _ _)

end ProbabilityTheory
