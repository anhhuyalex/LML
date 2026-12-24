/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.ForMathlib.Probability.HasLaw
public import LeanMachineLearning.ForMathlib.Probability.Moments.Variance
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.InnerPowMoments

/-!
# Gaussian processes from independent coordinates

Independent Gaussian variables indexed by an arbitrary type form a Gaussian process
(`isGaussianProcess_of_iIndepFun`, for any Gaussian laws and values in any finite-dimensional
real Banach space). The file also gives the first two moments and the covariances of independent
standard Gaussian coordinates and of their scaled copies.  These are the Gaussian inputs of the
countable Gaussian integration by parts used for the Poisson--Dirichlet process and the Ruelle
cascades (Panchenko, *The Sherrington--Kirkpatrick Model*, §2.2–2.5); nothing here depends on
those models.

## Main declarations

* `ProbabilityTheory.isGaussianProcess_of_iIndepFun`,
  `ProbabilityTheory.isGaussianProcess_of_iIndepFun_gaussianReal`,
  `ProbabilityTheory.isGaussianProcess_pi_gaussianReal`;
* `ProbabilityTheory.IsGaussianProcess.sum_clm_comp`: finite sums of linear images of the values of
  a Gaussian process form a Gaussian process;
* `ProbabilityTheory.IsGaussianProcess.sum_comp_of_centered`: the mean, the covariance and a bound
  for the variances of sums of the values of a centered Gaussian process;
* `ProbabilityTheory.integral_sum_comp_mul_sum_comp_of_iIndepFun`: the covariance of two sums of
  functions of independent variables with any laws;
* `ProbabilityTheory.IsGaussianProcess.sum_elim_scaled`: a Gaussian process stays jointly Gaussian
  with a scaled copy of itself;
* `ProbabilityTheory.integral_gaussianReal_coordinate_scaled_mul_scaled`: the diagonal covariance
  of scaled independent standard Gaussians.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

/-- **Independent Gaussian variables form a Gaussian process**, for any index type, any
Gaussian laws (not necessarily centered or of equal variance) and values in any finite-dimensional
real Banach space: every finite subfamily is jointly Gaussian by `iIndepFun.hasGaussianLaw`. -/
theorem isGaussianProcess_of_iIndepFun {α Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [CompleteSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : α → Ω → E} (hi : iIndepFun X P)
    (hlaw : ∀ a, HasGaussianLaw (X a) P) :
    IsGaussianProcess X P :=
  ⟨fun _ => (hi.precomp Subtype.val_injective).hasGaussianLaw fun a => hlaw a⟩

/-- **Finite sums of linear images of the values of a Gaussian process form a Gaussian process.**
The `s`-th variable is `∑ i, L s i (X (c s i))`, where the values `X (c s i)` may repeat. -/
theorem IsGaussianProcess.sum_clm_comp {α Ω S I E F : Type*} [Fintype I] [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] {X : α → Ω → E} (hX : IsGaussianProcess X P)
    (L : S → I → E →L[ℝ] F) (c : S → I → α) :
    IsGaussianProcess (fun s ω => ∑ i, L s i (X (c s i) ω)) P := by
  classical
  refine hX.of_isGaussianProcess fun s => ⟨Finset.univ.image (c s), ∑ i, (L s i).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E)
      ⟨c s i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩), fun ω => ?_⟩
  simp [Finset.restrict_def]

/-- **Sums of a centered Gaussian process over finite families of indices** form a centered Gaussian
process. Its covariance is the double sum of the covariances, and its variances are at most
`n² v` for families of `n` indices and variances at most `v`. -/
theorem IsGaussianProcess.sum_comp_of_centered {T I R Ω : Type*} [Fintype R] [MeasurableSpace Ω]
    {P : Measure Ω} {g : T → Ω → ℝ} (hg : IsGaussianProcess g P) (h0 : ∀ x, ∫ ω, g x ω ∂P = 0)
    (c : I → R → T) :
    IsGaussianProcess (fun x ω => ∑ r, g (c x r) ω) P ∧ (∀ x, ∫ ω, ∑ r, g (c x r) ω ∂P = 0) ∧
      (∀ x y, ∫ ω, (∑ r, g (c x r) ω) * ∑ r, g (c y r) ω ∂P =
        ∑ r, ∑ r', ∫ ω, g (c x r) ω * g (c y r') ω ∂P) ∧
      ∀ {v : ℝ}, (∀ x, ∫ ω, g x ω ^ 2 ∂P ≤ v) →
        ∀ x, ∫ ω, (∑ r, g (c x r) ω) ^ 2 ∂P ≤ (Fintype.card R : ℝ) ^ 2 * v := by
  have hP := hg.isProbabilityMeasure
  have hL2 : ∀ x, MemLp (g x) 2 P := fun x => (hg.hasGaussianLaw_eval x).memLp_two
  refine ⟨by simpa using hg.sum_clm_comp (fun _ _ => ContinuousLinearMap.id ℝ ℝ) c, fun x => ?_,
    fun x y => ?_, fun {v} hv x => ?_⟩
  · rw [integral_finsetSum _ fun r _ => (hL2 _).integrable one_le_two]
    simp [h0]
  · have hi : ∀ a b, Integrable (fun ω => g a ω * g b ω) P := fun a b =>
      (hL2 a).integrable_mul (hL2 b)
    simp only [Finset.sum_mul_sum]
    rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun r' _ => hi _ _]
    exact Finset.sum_congr rfl fun r _ => integral_finsetSum _ fun r' _ => hi _ _
  · refine (integral_mono_of_nonneg (ae_of_all _ fun ω => sq_nonneg _)
      ((integrable_finsetSum _ fun r _ => (hL2 _).integrable_sq).const_mul _)
      (ae_of_all _ fun ω => sq_sum_le_card_mul_sum_sq)).trans ?_
    rw [integral_const_mul, integral_finsetSum _ fun r _ => (hL2 _).integrable_sq]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ v fun r _ => hv _)
      (Nat.cast_nonneg _)).trans_eq ?_
    simp only [Finset.card_univ, nsmul_eq_mul]
    ring

/-- **The covariance of two sums of functions of independent variables.**  If the variables `X c`
are independent and the functions `f i`, `g j` are centered and square integrable, then only the
terms with the same variable contribute to `𝔼 (∑ i, f i (X (c i))) (∑ j, g j (X (d j)))`. -/
theorem integral_sum_comp_mul_sum_comp_of_iIndepFun {α Ω I J T : Type*} [Fintype I] [Fintype J]
    [DecidableEq α] [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {X : α → Ω → T}
    (hi : iIndepFun X P) {τ : α → Measure T} (hlaw : ∀ a, HasLaw (X a) (τ a) P) (c : I → α)
    (d : J → α) {f : I → T → ℝ} {g : J → T → ℝ} (hf : ∀ i, MemLp (f i) 2 (τ (c i)))
    (hg : ∀ j, MemLp (g j) 2 (τ (d j))) (hf0 : ∀ i, ∫ x, f i x ∂τ (c i) = 0) :
    ∫ ω, (∑ i, f i (X (c i) ω)) * ∑ j, g j (X (d j) ω) ∂P =
      ∑ i, ∑ j, if c i = d j then ∫ x, f i x * g j x ∂τ (c i) else 0 := by
  have hf' (i : I) : MemLp (fun ω => f i (X (c i) ω)) 2 P :=
    (hlaw (c i)).memLp_comp (hf i)
  have hg' (j : J) : MemLp (fun ω => g j (X (d j) ω)) 2 P :=
    (hlaw (d j)).memLp_comp (hg j)
  have hint (i : I) (j : J) : Integrable (fun ω => f i (X (c i) ω) * g j (X (d j) ω)) P :=
    (hf' i).integrable_mul (hg' j)
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [← hij]
    exact (hlaw (c i)).integral_comp (f := fun x => f i x * g j x)
      ((hf i).aestronglyMeasurable.mul (hij ▸ (hg j).aestronglyMeasurable))
  · have hind : IndepFun (fun ω => f i (X (c i) ω)) (fun ω => g j (X (d j) ω)) P :=
      (hi.indepFun hij).comp₀ (hlaw _).aemeasurable (hlaw _).aemeasurable
        ((hlaw (c i)).map_eq ▸ (hf i).aemeasurable) ((hlaw (d j)).map_eq ▸ (hg j).aemeasurable)
    rw [hind.integral_fun_mul_eq_mul_integral (hf' i).aestronglyMeasurable
      (hg' j).aestronglyMeasurable]
    exact mul_eq_zero_of_left (((hlaw (c i)).integral_comp (hf i).aestronglyMeasurable).trans
      (hf0 i)) _

/-- Independent standard Gaussian coordinates form a Gaussian process even when the
sample space is not itself a single-coordinate product (the case of standard Gaussian laws of
`isGaussianProcess_of_iIndepFun`). This is the conditioning-friendly
version of `isGaussianProcess_pi_gaussianReal`. -/
theorem isGaussianProcess_of_iIndepFun_gaussianReal
    {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : α → Ω → ℝ} (hi : iIndepFun X P)
    (hlaw : ∀ a, HasLaw (X a) (gaussianReal 0 1) P) :
    IsGaussianProcess X P :=
  isGaussianProcess_of_iIndepFun hi fun a => (hlaw a).hasGaussianLaw

/-- A standard Gaussian process remains jointly Gaussian with any fixed scaled copy. -/
theorem IsGaussianProcess.sum_elim_scaled {α Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : α → Ω → ℝ} (h : IsGaussianProcess X P) (t : ℝ) :
    IsGaussianProcess (Sum.elim X (fun a ω => t * X a ω)) P := by
  have hsum := h.comp_right (fun s : α ⊕ α => Sum.elim id id s)
  have hscaled := hsum.smul (fun s : α ⊕ α => Sum.elim (fun _ => (1 : ℝ))
    (fun _ => t) s)
  convert hscaled using 1
  ext s ω
  cases s <;> simp [smul_eq_mul]

/-- Standard Gaussian coordinates have mean zero under any probability space with
the specified coordinate laws. -/
theorem integral_gaussianReal_coordinate
    {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : α → Ω → ℝ} (hlaw : ∀ a, HasLaw (X a) (gaussianReal 0 1) P)
    (a : α) : ∫ ω, X a ω ∂P = 0 := by
  simpa [integral_id_gaussianReal] using (hlaw a).integral_eq

/-- Standard Gaussian coordinates have unit second moment independently of their
ambient probability space. -/
theorem integral_gaussianReal_coordinate_sq
    {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : α → Ω → ℝ} (hlaw : ∀ a, HasLaw (X a) (gaussianReal 0 1) P)
    (a : α) : ∫ ω, X a ω ^ 2 ∂P = 1 :=
  ((hlaw a).integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)).trans
    integral_sq_gaussianReal_zero_one

/-- The second moment of a standard Gaussian variable about a constant `c` is `1 + c ^ 2`.  The
law makes `P` a probability measure, so this is not assumed. -/
theorem integral_gaussianReal_sub_const_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gaussianReal 0 1) P) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 2 ∂P = 1 + c ^ 2 := by
  have := hX.hasGaussianLaw.isProbabilityMeasure
  have hm := integral_gaussianReal_coordinate (X := fun _ : Unit => X) (fun _ => hX) ()
  have hsq := integral_gaussianReal_coordinate_sq (X := fun _ : Unit => X) (fun _ => hX) ()
  simpa only [sub_eq_add_neg, neg_sq, hsq] using
    integral_add_const_sq hX.hasGaussianLaw.memLp_two hm (-c)

/-- The covariance of scaled independent standard Gaussians is diagonal. -/
theorem integral_gaussianReal_coordinate_scaled_mul_scaled
    {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [DecidableEq α]
    {X : α → Ω → ℝ} (hi : iIndepFun X P)
    (hlaw : ∀ a, HasLaw (X a) (gaussianReal 0 1) P)
    (a b : α) (s t : ℝ) :
    ∫ ω, (s * X a ω) * (t * X b ω) ∂P = (s * t) * (if a = b then 1 else 0) := by
  by_cases hab : a = b
  · subst b
    have heq : (fun ω => (s * X a ω) * (t * X a ω)) = fun ω => (s * t) * X a ω ^ 2 := by
      funext ω; ring
    rw [heq, integral_const_mul, integral_gaussianReal_coordinate_sq hlaw]
    simp
  · have hprod : (fun ω => (s * X a ω) * (t * X b ω)) = fun ω => (s * t) * (X a ω * X b ω) := by
      funext ω; ring
    rw [hprod, integral_const_mul,
      (hi.indepFun hab).integral_fun_mul_eq_mul_integral
        (hlaw a).aemeasurable.aestronglyMeasurable
        (hlaw b).aemeasurable.aestronglyMeasurable,
      integral_gaussianReal_coordinate hlaw, zero_mul]
    simp [hab]


/-- The covariance of independent standard Gaussian coordinates and their scaled
copies is diagonal. -/
theorem integral_gaussianReal_coordinate_mul_scaled
    {α Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [DecidableEq α]
    {X : α → Ω → ℝ} (hi : iIndepFun X P)
    (hlaw : ∀ a, HasLaw (X a) (gaussianReal 0 1) P)
    (a b : α) (t : ℝ) :
    ∫ ω, X a ω * (t * X b ω) ∂P = t * (if a = b then 1 else 0) := by
  simpa using integral_gaussianReal_coordinate_scaled_mul_scaled hi hlaw a b 1 t

/-- An i.i.d. standard Gaussian field indexed by any type is a Gaussian process.
This provides the fixed-index Gaussian hypothesis needed after conditioning on
Poisson block counts and masses; no finite-dimensional truncation is needed. -/
theorem isGaussianProcess_pi_gaussianReal {α : Type*} :
    IsGaussianProcess (fun a (g : α → ℝ) => g a)
      (Measure.infinitePi fun _ : α => gaussianReal 0 1) :=
  isGaussianProcess_of_iIndepFun_gaussianReal
    (iIndepFun_infinitePi (P := fun _ : α => gaussianReal 0 1) (X := fun _ : α => id)
      (fun _ => measurable_id))
    (fun a => hasLaw_eval_infinitePi (fun _ : α => gaussianReal 0 1) a)

end ProbabilityTheory
