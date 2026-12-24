/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.IntervalDerivative
public import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronSteinThirdMoment
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogConcaveCoordinateMoment
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.LogPartitionExpansion
public import LeanMachineLearning.ForMathlib.Probability.Moments.LogMeanExp.CGFConvex
public import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.LindebergReplacement

/-!
# Universality of the free energy for unbounded spins and concave energies

Let `σ` have independent Gaussian coordinates and let the energy be
`∑ p, u p (l * ∑ i, x (p, i) * σ i)`, where the entries `x (p, i)` are independent with mean `0` and
the functions `u p` are concave and bounded above, with three bounded derivatives. Then the mean of
`log ∫ exp` depends on the laws of the entries only through the second moments, up to an error of
the order `l ^ 3` for each entry. For `l = n ^ (-1/2)`, `n` coordinates and a number of rows
proportional to `n`, the error is of the order `n ^ (1/2)`, while the free energy is of the order
`n`.

The proof is the Lindeberg replacement method. The coefficient `σ i` of an entry is unbounded. So
the third-order remainder is controlled by the third moment of `σ i` under the Gibbs measure, which
is a function of the other entries. The energy is concave, so this moment is bounded by the
average force `W` of the column `i`. The force is a linear form in the entries of the column `i`,
with coefficients that do not depend on this column, and hence it has a bounded third moment.

The case of bounded configurations and of functions `u` that need not be concave is in
`SmoothEnergyUniversality.lean`.

## Main results

* `ProbabilityTheory.integral_abs_dotProduct_pow_three_le_of_forall_eq`: the third moment of a
  linear form whose coefficients depend on other independent variables.
* `ProbabilityTheory.exists_abs_integral_log_integral_exp_concave_sub_le`: the universality theorem.

## References

* [M. Talagrand, *Mean Field Models for Spin Glasses II*, Springer, 2011], Section 8.5. There the
  entries are random signs and the derivatives of order four are used.
* [S. Chatterjee, *A generalization of the Lindeberg principle*, Ann. Probab. 34, 2006].
-/

public section

open MeasureTheory Set Function
open scoped NNReal Matrix

namespace ProbabilityTheory

/-- **The third moment of a linear form with random coefficients:** the variables `z q` are
independent with mean `0`, second moment at most `1` and third absolute moment at most `M`, and the
coefficients are functions of an independent variable `r`, with `∑ q, c r q ^ 2 ≤ d`. -/
theorem integral_abs_dotProduct_pow_three_prod_le {Q R : Type*} [Fintype Q] [MeasurableSpace R]
    {κ : Q → Measure ℝ} [∀ q, IsProbabilityMeasure (κ q)] {ρ : Measure R} [IsProbabilityMeasure ρ]
    {c : R → Q → ℝ} {d M : ℝ} (hd : ∀ r, c r ⬝ᵥ c r ≤ d) (hM : 0 ≤ M)
    (h : ∀ q, MemLp (fun z => z) 3 (κ q)) (h1 : ∀ q, ∫ z, z ∂κ q = 0)
    (h2 : ∀ q, ∫ z, z ^ 2 ∂κ q ≤ 1) (h3 : ∀ q, ∫ z, |z| ^ 3 ∂κ q ≤ M) :
    ∫ p, |c p.2 ⬝ᵥ p.1| ^ 3 ∂(Measure.pi κ).prod ρ ≤ (9 + 2 * M) * √d ^ 3 := by
  by_cases hi : Integrable (fun p : (Q → ℝ) × R => |c p.2 ⬝ᵥ p.1| ^ 3) ((Measure.pi κ).prod ρ)
  · rw [integral_prod_symm _ hi]
    have hle (r : R) := integral_abs_dotProduct_pow_three_le (hd r) hM h h1 h2 h3
    exact (integral_mono hi.integral_prod_right (integrable_const _) hle).trans_eq (by simp)
  · rw [integral_undef hi]
    positivity

/-- **The third moment of a linear form with coefficients that depend on other variables.** The
variables `x b` are independent. The linear form acts on the variables `x (φ q)`, which have mean
`0`, second moment at most `1` and third absolute moment at most `M`. Its coefficients `c x q` are
functions of the other variables, with `∑ q, c x q ^ 2 ≤ d`. -/
theorem integral_abs_dotProduct_pow_three_le_of_forall_eq {Q B : Type*} [Fintype Q] [Fintype B]
    {κ : B → Measure ℝ} [∀ b, IsProbabilityMeasure (κ b)] {φ : Q → B} (hφ : Injective φ)
    {c : (B → ℝ) → Q → ℝ} (hcm : Measurable c)
    (hc : ∀ x y, (∀ b, b ∉ range φ → x b = y b) → c x = c y) {d M : ℝ}
    (hd : ∀ x, c x ⬝ᵥ c x ≤ d) (hM : 0 ≤ M) (h : ∀ q, MemLp (fun z => z) 3 (κ (φ q)))
    (h1 : ∀ q, ∫ z, z ∂κ (φ q) = 0) (h2 : ∀ q, ∫ z, z ^ 2 ∂κ (φ q) ≤ 1)
    (h3 : ∀ q, ∫ z, |z| ^ 3 ∂κ (φ q) ≤ M) :
    ∫ x, |c x ⬝ᵥ fun q => x (φ q)| ^ 3 ∂Measure.pi κ ≤ (9 + 2 * M) * √d ^ 3 := by
  classical
  have hT := measurePreserving_pi_comp_prod_compl κ hφ
  -- extend the other variables by zero
  let e : ({b // b ∉ range φ} → ℝ) → B → ℝ := fun r b => if hb : b ∈ range φ then 0 else r ⟨b, hb⟩
  have he : Measurable e := measurable_pi_iff.2 fun b => by
    by_cases hb : b ∈ range φ
    · simp only [e, hb, dite_true]; exact measurable_const
    · simp only [e, hb, dite_false]; exact measurable_pi_apply _
  let F : (Q → ℝ) × ({b // b ∉ range φ} → ℝ) → ℝ := fun p => |c (e p.2) ⬝ᵥ p.1| ^ 3
  have hF : Measurable F := by
    have : Measurable fun p : (Q → ℝ) × ({b // b ∉ range φ} → ℝ) => c (e p.2) := by fun_prop
    simp only [F, dotProduct]
    fun_prop
  have hx (x : B → ℝ) : |c x ⬝ᵥ fun q => x (φ q)| ^ 3 = F (fun q => x (φ q), fun b => x b.val) :=
    congrArg (fun v : Q → ℝ => |v ⬝ᵥ fun q => x (φ q)| ^ 3)
      (hc x (e fun b => x b.val) fun b hb => by simp only [e, hb, dite_false])
  have h0 := integral_map (μ := Measure.pi κ) (f := F) hT.measurable.aemeasurable
    hF.aestronglyMeasurable
  rw [hT.map_eq] at h0
  rw [integral_congr_ae (ae_of_all _ hx)]
  refine h0.symm.trans_le ?_
  exact integral_abs_dotProduct_pow_three_prod_le (c := fun r => c (e r)) (fun r => hd (e r)) hM
    h h1 h2 h3

/-- The logarithm of a partition function is at most `|A| + ∫ B` in absolute value, if the energy is
at most `A` and has the integrable bound `B` in absolute value. -/
theorem abs_log_integral_exp_le_abs_add_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {E B : α → ℝ} (hE : AEStronglyMeasurable E μ) {A : ℝ}
    (hA : ∀ a, E a ≤ A) (hB : Integrable B μ) (h : ∀ a, |E a| ≤ B a) :
    |Real.log (∫ a, Real.exp (E a) ∂μ)| ≤ |A| + ∫ a, B a ∂μ := by
  have hEi : Integrable E μ := hB.mono' hE (ae_of_all _ h)
  have hexp : Integrable (fun a => Real.exp (E a)) μ :=
    integrable_exp_of_ae_le hE.aemeasurable (ae_of_all _ hA)
  have hlow := integral_le_log_integral_exp hEi hexp
  have hint := norm_integral_le_of_norm_le hB (ae_of_all _ fun a =>
    (Real.norm_eq_abs _).trans_le (h a))
  have hup : Real.log (∫ a, Real.exp (E a) ∂μ) ≤ A := by
    rw [Real.log_le_iff_le_exp (integral_exp_pos hexp)]
    exact (integral_mono hexp (integrable_const (Real.exp A)) fun a =>
      Real.exp_le_exp.2 (hA a)).trans_eq (by simp)
  have hB0 : 0 ≤ ∫ a, B a ∂μ := (norm_nonneg _).trans hint
  rw [Real.norm_eq_abs, abs_le] at hint
  rw [abs_le]
  constructor
  · linarith [abs_nonneg A]
  · linarith [le_abs_self A]

section Expansion

variable {P I : Type*} [Fintype P] [Fintype I] [DecidableEq I]

/-- The average of `u₁ p` under the Gibbs measure in which the coordinate `i` is set to `0`. It does
not depend on the column `i` of the matrix `a`. -/
private noncomputable def removedColumnAverage (γ : Measure (I → ℝ)) (u u₁ : P → ℝ → ℝ)
    (a : P → I → ℝ) (i : I) (p : P) : ℝ :=
  ∫ σ, u₁ p (a p ⬝ᵥ update σ i 0) ∂γ.tilted fun σ => ∑ q, u q (a q ⬝ᵥ update σ i 0)

private theorem removedColumnAverage_congr {γ : Measure (I → ℝ)} {u u₁ : P → ℝ → ℝ}
    {a b : P → I → ℝ} {i : I} (h : ∀ p, ∀ j ≠ i, a p j = b p j) :
    removedColumnAverage γ u u₁ a i = removedColumnAverage γ u u₁ b i := by
  have e (p : P) (σ : I → ℝ) : a p ⬝ᵥ update σ i 0 = b p ⬝ᵥ update σ i 0 :=
    Finset.sum_congr rfl fun j _ => by
      rcases eq_or_ne j i with rfl | hj
      · simp
      · rw [h p j hj]
  funext p
  simp only [removedColumnAverage, e]

private theorem abs_removedColumnAverage_le {γ : Measure (I → ℝ)} {u u₁ : P → ℝ → ℝ} {D : ℝ}
    (hD : ∀ p t, |u₁ p t| ≤ D) (hD0 : 0 ≤ D) (a : P → I → ℝ) (i : I)
    (p : P) : |removedColumnAverage γ u u₁ a i p| ≤ D := by
  refine (norm_integral_le_of_norm_le_const (C := D)
    (ae_of_all _ fun σ => (Real.norm_eq_abs _).trans_le (hD p _))).trans ?_
  exact mul_le_of_le_one_right hD0 measureReal_le_one

/-- The third moment of `σ i` if the entry `(p₀, i)` of the matrix `a` is increased by `w`. -/
private theorem integral_abs_pow_three_tilted_entry_le [DecidableEq P] {K : ℝ} (hK : 0 ≤ K)
    {γ : Measure (I → ℝ)} {i : I} {m : ℝ} {u u₁ : P → ℝ → ℝ} {D : ℝ}
    (hD : 1 ≤ D) (hD₁ : ∀ p t, |u₁ p t| ≤ D)
    (hmom : ∀ a : P → I → ℝ, ∫ σ, |σ i| ^ 3 ∂γ.tilted (fun σ => ∑ p, u p (a p ⬝ᵥ σ)) ≤
      (K * (1 + |m| + |∑ p, a p i * removedColumnAverage γ u u₁ a i p|)) ^ 3)
    (a : P → I → ℝ) (p₀ : P) (w : ℝ) :
    ∫ σ, |σ i| ^ 3 ∂γ.tilted (fun σ => ∑ p, u p (a p ⬝ᵥ σ + if p = p₀ then w * σ i else 0)) ≤
      (K * D * (1 + |m| + |∑ p, a p i * removedColumnAverage γ u u₁ a i p|) * (1 + |w|)) ^ 3 := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hdot (p : P) (σ : I → ℝ) : (a p + if p = p₀ then (Pi.single i w : I → ℝ) else 0) ⬝ᵥ σ =
      a p ⬝ᵥ σ + if p = p₀ then w * σ i else 0 := by
    rw [add_dotProduct]
    split_ifs <;> simp
  have h := hmom fun p => a p + if p = p₀ then (Pi.single i w : I → ℝ) else 0
  simp only [hdot] at h
  refine h.trans (pow_le_pow_left₀ (by positivity) ?_ 3)
  rw [mul_assoc K, mul_assoc K]
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [removedColumnAverage_congr (b := a) fun p j hj => by
    split_ifs <;> simp [Pi.single_eq_of_ne hj]]
  have h (p : P) : (a p + if p = p₀ then (Pi.single i w : I → ℝ) else 0) i *
      removedColumnAverage γ u u₁ a i p = a p i * removedColumnAverage γ u u₁ a i p +
        if p = p₀ then w * removedColumnAverage γ u u₁ a i p else 0 := by
    split_ifs <;> simp [add_mul]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  set W := ∑ p, a p i * removedColumnAverage γ u u₁ a i p
  have h1 := abs_add_le W (w * removedColumnAverage γ u u₁ a i p₀)
  rw [abs_mul w] at h1
  have h2 := mul_le_mul_of_nonneg_left
    (abs_removedColumnAverage_le (γ := γ) (u := u) hD₁ hD0 a i p₀) (abs_nonneg w)
  nlinarith [mul_nonneg (sub_nonneg.2 hD) (by positivity : 0 ≤ 1 + |m| + |W|),
    (by positivity : 0 ≤ D * |w| * (|m| + |W|))]

omit [DecidableEq I] in
/-- The derivative of the energy in one entry of the matrix. -/
private theorem hasDerivAt_sum_comp_add_ite [DecidableEq P] {u u₁ : P → ℝ → ℝ}
    (hu : ∀ p t, HasDerivAt (u p) (u₁ p t) t) (a : P → I → ℝ) (σ : I → ℝ) (p₀ : P) (i : I)
    (t : ℝ) : HasDerivAt (fun w => ∑ p, u p (a p ⬝ᵥ σ + if p = p₀ then w * σ i else 0))
      (σ i * u₁ p₀ (a p₀ ⬝ᵥ σ + t * σ i)) t := by
  refine (HasDerivAt.fun_sum fun p _ => (hu p _).comp t (h := fun w => a p ⬝ᵥ σ +
    if p = p₀ then w * σ i else 0) (h' := if p = p₀ then σ i else 0) ?_).congr_deriv ?_
  · split_ifs
    · simpa using ((hasDerivAt_id t).mul_const (σ i)).const_add (a p ⬝ᵥ σ)
    · simpa using hasDerivAt_const t (a p ⬝ᵥ σ)
  · simp [mul_comm]

/-- The expansion of the free energy in one entry of the matrix. -/
private theorem exists_forall_abs_log_integral_exp_entry_sub_quadratic_le [DecidableEq P] {K : ℝ}
    (hK : 1 ≤ K) {γ : Measure (I → ℝ)} [IsProbabilityMeasure γ] {i : I} {m : ℝ}
    (hγ : Integrable (fun σ => |σ i| ^ 3) γ) {u u₁ u₂ u₃ : P → ℝ → ℝ}
    (hu : ∀ p t, HasDerivAt (u p) (u₁ p t) t) (hu₁ : ∀ p t, HasDerivAt (u₁ p) (u₂ p t) t)
    (hu₂ : ∀ p t, HasDerivAt (u₂ p) (u₃ p t) t) {A D : ℝ} (hD : 1 ≤ D) (hA : ∀ p t, u p t ≤ A)
    (hD₁ : ∀ p t, |u₁ p t| ≤ D) (hD₂ : ∀ p t, |u₂ p t| ≤ D) (hD₃ : ∀ p t, |u₃ p t| ≤ D)
    (hmom : ∀ a : P → I → ℝ, ∫ σ, |σ i| ^ 3 ∂γ.tilted (fun σ => ∑ p, u p (a p ⬝ᵥ σ)) ≤
      (K * (1 + |m| + |∑ p, a p i * removedColumnAverage γ u u₁ a i p|)) ^ 3)
    (a : P → I → ℝ) (p₀ : P) :
    ∃ b c, ∀ w,
      |Real.log (∫ σ, Real.exp (∑ p, u p (a p ⬝ᵥ σ + if p = p₀ then w * σ i else 0))
      ∂γ) - (Real.log (∫ σ, Real.exp (∑ p, u p (a p ⬝ᵥ σ)) ∂γ) + w * b + w ^ 2 * c)| ≤
        52 * (D ^ 2 * K * (1 + |m| + |∑ p, a p i * removedColumnAverage γ u u₁ a i p|)) ^ 3 *
          |w| ^ 3 := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hm {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) : Measurable f :=
    (continuous_iff_continuousAt.2 fun t => (hf t).continuousAt).measurable
  have hum (p : P) := hm (hu p)
  have hum₁ := hm (hu₁ p₀)
  have hum₂ := hm (hu₂ p₀)
  have hum₃ : Measurable (u₃ p₀) := by
    rw [← funext fun t => (hu₂ p₀ t).deriv]
    exact measurable_deriv _
  have hlin (p : P) : Measurable fun σ : I → ℝ => a p ⬝ᵥ σ := by simp only [dotProduct]; fun_prop
  set W := ∑ p, a p i * removedColumnAverage γ u u₁ a i p with hW
  have hder {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (n : ℕ) (σ : I → ℝ) (t : ℝ) :
      HasDerivAt (fun w => σ i ^ n * f (a p₀ ⬝ᵥ σ + w * σ i))
        (σ i ^ (n + 1) * f' (a p₀ ⬝ᵥ σ + t * σ i)) t :=
    (((hf _).comp t (((hasDerivAt_id' t).mul_const (σ i)).const_add _)).const_mul _).congr_deriv
      (by simp only [one_mul]; ring)
  have hG (n : ℕ) (hn : n ≠ 0) {z : ℝ} (hz : |z| ≤ D) (σ : I → ℝ) :
      |σ i ^ n * z| ≤ (D * |σ i|) ^ n := by
    rw [abs_mul, abs_pow, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hz.trans (le_self_pow₀ hD hn)) (by positivity)
  have hmeasE (w : ℝ) : Measurable fun σ : I → ℝ =>
      ∑ p, u p (a p ⬝ᵥ σ + if p = p₀ then w * σ i else 0) :=
    Finset.measurable_fun_sum _ fun p _ => (hum p).comp ((hlin p).add (by split_ifs <;> fun_prop))
  have hexpand := exists_forall_abs_log_integral_exp_sub_quadratic_le_of_moment (η := γ)
    (g := fun w σ => ∑ p, u p (a p ⬝ᵥ σ + if p = p₀ then w * σ i else 0))
    (g₁ := fun w σ => σ i ^ 1 * u₁ p₀ (a p₀ ⬝ᵥ σ + w * σ i))
    (g₂ := fun w σ => σ i ^ 2 * u₂ p₀ (a p₀ ⬝ᵥ σ + w * σ i))
    (g₃ := fun w σ => σ i ^ 3 * u₃ p₀ (a p₀ ⬝ᵥ σ + w * σ i)) hmeasE
    (fun w => by have := hlin p₀; fun_prop) (fun w => by have := hlin p₀; fun_prop)
    (fun w => by have := hlin p₀; fun_prop) (fun σ t => ?_) (hder (hu₁ p₀) 1) (hder (hu₂ p₀) 2)
    (G := fun σ => D * |σ i|) (by fun_prop)
    (fun t σ => by simpa only [pow_one] using hG 1 one_ne_zero (hD₁ p₀ _) σ)
    (fun t σ => hG 2 two_ne_zero (hD₂ p₀ _) σ) (fun t σ => hG 3 three_ne_zero (hD₃ p₀ _) σ)
    (fun t => ⟨fun σ => (1 + (D * |σ i|) ^ 3) * Real.exp (∑ _p : P, A), ?_, fun r _ σ => ?_⟩)
    (β := D ^ 2 * K * (1 + |m| + |W|)) ?_ fun t => ?_
  · simpa using hexpand
  · simpa using hasDerivAt_sum_comp_add_ite hu a σ p₀ i t
  · simp only [mul_pow]
    exact ((integrable_const _).add (hγ.const_mul _)).mul_const _
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (Finset.sum_le_sum fun p _ => hA p _))
      (by positivity)
  · have : 1 ≤ D ^ 2 := one_le_pow₀ hD
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hK)
      (by linarith [abs_nonneg m, abs_nonneg W])
  · simp only [mul_pow D]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_abs_pow_three_tilted_entry_le
      (zero_le_one.trans hK) hD hD₁ hmom a p₀ t) (by positivity)).trans_eq ?_
    ring

/-- The average without the column `i` is a measurable function of the entries of the matrix. -/
private theorem measurable_removedColumnAverage {γ : Measure (I → ℝ)} [IsProbabilityMeasure γ]
    {u u₁ : P → ℝ → ℝ} (hu : ∀ p, Measurable (u p)) (hu₁ : ∀ p, Measurable (u₁ p)) (l : ℝ) (i : I)
    (p : P) : Measurable fun x : P × I → ℝ =>
      removedColumnAverage γ u u₁ (fun q j => l * x (q, j)) i p := by
  have hlin (q : P) : Measurable fun z : (P × I → ℝ) × (I → ℝ) =>
      (fun j => l * z.1 (q, j)) ⬝ᵥ update z.2 i 0 := by simp only [dotProduct]; fun_prop
  have hE : Measurable fun z : (P × I → ℝ) × (I → ℝ) =>
      Real.exp (∑ q, u q ((fun j => l * z.1 (q, j)) ⬝ᵥ update z.2 i 0)) :=
    (Finset.measurable_fun_sum _ fun q _ => (hu q).comp (hlin q)).exp
  simp only [removedColumnAverage, integral_tilted_eq_div]
  exact (((hu₁ p).comp (hlin p)).mul hE).stronglyMeasurable.integral_prod_right'.measurable.div
    hE.stronglyMeasurable.integral_prod_right'.measurable

omit [DecidableEq I] in
/-- The free energy is integrable, because `u p` has linear growth and is bounded above. -/
private theorem integrable_log_integral_exp_linear {γ : Measure (I → ℝ)} [IsProbabilityMeasure γ]
    (hγ : ∀ i, Integrable (fun σ => σ i) γ) {κ : P × I → Measure ℝ}
    [∀ k, IsProbabilityMeasure (κ k)] (hκ : ∀ k, Integrable (fun x => x) (κ k))
    {u u₁ : P → ℝ → ℝ} (hu : ∀ p t, HasDerivAt (u p) (u₁ p t) t) {A D : ℝ} (hA : ∀ p t, u p t ≤ A)
    (hD : ∀ p t, |u₁ p t| ≤ D) (hD0 : 0 ≤ D) (l : ℝ) :
    Integrable (fun x : P × I → ℝ =>
      Real.log (∫ σ, Real.exp (∑ p, u p (l * ∑ i, x (p, i) * σ i)) ∂γ)) (Measure.pi κ) := by
  have hum (p : P) : Measurable (u p) :=
    (continuous_iff_continuousAt.2 fun t => (hu p t).continuousAt).measurable
  have hE : Measurable fun z : (P × I → ℝ) × (I → ℝ) =>
      ∑ p, u p (l * ∑ i, z.1 (p, i) * z.2 i) := by fun_prop
  have hgrow (p : P) (t : ℝ) : |u p t| ≤ |u p 0| + D * |t| :=
    norm_le_norm_zero_add_of_norm_deriv_le (fun t => (hu p t).differentiableAt)
      (fun t => by rw [(hu p t).deriv]; exact hD p t) t
  have hbd (x : P × I → ℝ) (σ : I → ℝ) : |∑ p, u p (l * ∑ i, x (p, i) * σ i)| ≤
      ∑ p, (|u p 0| + D * (|l| * ∑ i, |x (p, i)| * |σ i|)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
      (hgrow p _).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hD0)))
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (abs_nonneg _)
    simp only [abs_mul]
  have hlin (x : P × I → ℝ) (p : P) :
      Integrable (fun σ => D * (|l| * ∑ i, |x (p, i)| * |σ i|)) γ :=
    ((integrable_finsetSum _ fun i _ => (hγ i).abs.const_mul _).const_mul _).const_mul _
  have hdom' (x : P × I → ℝ) (p : P) :
      Integrable (fun σ => |u p 0| + D * (|l| * ∑ i, |x (p, i)| * |σ i|)) γ :=
    (integrable_const _).add (hlin x p)
  have hdom (x : P × I → ℝ) : Integrable
      (fun σ => ∑ p, (|u p 0| + D * (|l| * ∑ i, |x (p, i)| * |σ i|))) γ :=
    integrable_finsetSum _ fun p _ => hdom' x p
  have hx1 (k : P × I) : Integrable (fun x : P × I → ℝ => |x k|) (Measure.pi κ) :=
    (integrable_comp_eval (E := ℝ) (μ := κ) (f := fun x : ℝ => x) (hκ k)).abs
  refine Integrable.mono' (g := fun x => |∑ _p : P, A| +
    ∑ p, (|u p 0| + D * (|l| * ∑ i, |x (p, i)| * ∫ σ, |σ i| ∂γ)))
    ((integrable_const _).add (integrable_finsetSum _ fun p _ => (integrable_const _).add
      (((integrable_finsetSum _ fun i _ => (hx1 (p, i)).mul_const _).const_mul _).const_mul _)))
    hE.exp.stronglyMeasurable.integral_prod_right'.measurable.log.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  have e : ∫ σ, ∑ p, (|u p 0| + D * (|l| * ∑ i, |x (p, i)| * |σ i|)) ∂γ =
      ∑ p, (|u p 0| + D * (|l| * ∑ i, |x (p, i)| * ∫ σ, |σ i| ∂γ)) := by
    rw [integral_finsetSum _ fun p _ => hdom' x p]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_add (integrable_const _) (hlin x p), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun i _ => (hγ i).abs.const_mul _]
    simp [integral_const_mul]
  rw [Real.norm_eq_abs, ← e]
  exact abs_log_integral_exp_le_abs_add_integral
    (hE.comp measurable_prodMk_left).aestronglyMeasurable
    (fun σ => Finset.sum_le_sum fun p _ => hA p _) (hdom x) (hbd x)

/-- The coefficients of the linear form in the entries `x (p, k.2)` that gives the average force on
the coordinate `k.2`. -/
private noncomputable def columnForceCoeff [DecidableEq P] (γ : Measure (I → ℝ))
    (u u₁ : P → ℝ → ℝ) (l : ℝ) (k : P × I) (x : P × I → ℝ) (p : P) : ℝ :=
  if p = k.1 then 0 else l * removedColumnAverage γ u u₁ (fun q j => l * x (q, j)) k.2 p

/-- The error constant in the replacement of the entry `k`. It contains the average force on the
coordinate `k.2` from all entries of the column `k.2` except `k`. -/
private noncomputable def entryError [DecidableEq P] (γ : Measure (I → ℝ)) (u u₁ : P → ℝ → ℝ)
    (l D K m : ℝ) (k : P × I) (x : P × I → ℝ) : ℝ :=
  52 * (D ^ 2 * K * (1 + |m| +
    |columnForceCoeff γ u u₁ l k x ⬝ᵥ fun p => x (p, k.2)|)) ^ 3 * |l| ^ 3

/-- The third moment of the average force of a column. -/
private theorem integral_abs_columnForce_pow_three_le [DecidableEq P] {γ : Measure (I → ℝ)}
    [IsProbabilityMeasure γ] {κ : P × I → Measure ℝ} [∀ k, IsProbabilityMeasure (κ k)] {M : ℝ}
    (hM : 0 ≤ M) (hκ : ∀ k, MemLp (fun x => x) 3 (κ k)) (hκ1 : ∀ k, ∫ x, x ∂κ k = 0)
    (hκ2 : ∀ k, ∫ x, x ^ 2 ∂κ k ≤ 1) (hκ3 : ∀ k, ∫ x, |x| ^ 3 ∂κ k ≤ M) {u u₁ : P → ℝ → ℝ}
    (hu : ∀ p, Measurable (u p)) (hu₁ : ∀ p, Measurable (u₁ p)) {D : ℝ} (hD0 : 0 ≤ D)
    (hD₁ : ∀ p t, |u₁ p t| ≤ D) (l : ℝ) (k : P × I) :
    Measurable (fun x => columnForceCoeff γ u u₁ l k x ⬝ᵥ fun p => x (p, k.2)) ∧
      Integrable (fun x => |columnForceCoeff γ u u₁ l k x ⬝ᵥ fun p => x (p, k.2)| ^ 3)
        (Measure.pi κ) ∧
      ∫ x, |columnForceCoeff γ u u₁ l k x ⬝ᵥ fun p => x (p, k.2)| ^ 3 ∂Measure.pi κ ≤
        (9 + 2 * M) * (D * |l| * √(Fintype.card P)) ^ 3 := by
  have hRb (x : P × I → ℝ) (p : P) : |columnForceCoeff γ u u₁ l k x p| ≤ |l| * D := by
    simp only [columnForceCoeff]
    split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_removedColumnAverage_le hD₁ hD0 _ _ _) (abs_nonneg _)
  have hRm : Measurable (columnForceCoeff γ u u₁ l k) := measurable_pi_iff.2 fun p => by
    simp only [columnForceCoeff]
    split_ifs
    · exact measurable_const
    · exact (measurable_removedColumnAverage hu hu₁ l _ _).const_mul
        _
  have hWm : Measurable fun x => columnForceCoeff γ u u₁ l k x ⬝ᵥ fun p => x (p, k.2) := by
    simp only [dotProduct]; fun_prop
  refine ⟨hWm, ?_, ?_⟩
  · have hsum : MemLp (fun x : P × I → ℝ => ∑ p, |l| * D * |x (p, k.2)|) 3
        (Measure.pi κ) :=
      memLp_finsetSum _ fun p _ => (((hκ (p, k.2)).comp_measurePreserving
        (measurePreserving_eval _ (p, k.2))).abs).const_mul _
    refine (hsum.mono' hWm.aestronglyMeasurable (ae_of_all _ fun x => ?_)).integrable_norm_pow
      three_ne_zero
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hRb x p) (abs_nonneg _)
  · have h := integral_abs_dotProduct_pow_three_le_of_forall_eq (κ := κ)
      (φ := fun p : P => (p, k.2)) (fun p q h => (Prod.ext_iff.1 h).1) hRm (fun x y hxy => ?_)
      (d := Fintype.card P * (D * |l|) ^ 2) (fun x => ?_) hM (fun p => hκ _)
      (fun p => hκ1 _) (fun p => hκ2 _) fun p => hκ3 _
    · refine h.trans_eq ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity), mul_comm (√_)]
    · funext p
      simp only [columnForceCoeff]
      rw [removedColumnAverage_congr fun q j hj => by
        rw [hxy (q, j) (by rintro ⟨p', hp'⟩; exact hj (Prod.ext_iff.1 hp').2.symm)]]
    · refine (Finset.sum_le_sum fun p _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
      rw [← sq, ← sq_abs, mul_comm D]
      exact pow_le_pow_left₀ (abs_nonneg _) (hRb x p) 2

/-- The mean of the error constant. -/
private theorem integral_entryError_le [DecidableEq P] {γ : Measure (I → ℝ)}
    [IsProbabilityMeasure γ] {κ : P × I → Measure ℝ} [∀ k, IsProbabilityMeasure (κ k)] {M : ℝ}
    (hM : 0 ≤ M) (hκ : ∀ k, MemLp (fun x => x) 3 (κ k)) (hκ1 : ∀ k, ∫ x, x ∂κ k = 0)
    (hκ2 : ∀ k, ∫ x, x ^ 2 ∂κ k ≤ 1) (hκ3 : ∀ k, ∫ x, |x| ^ 3 ∂κ k ≤ M) {u u₁ : P → ℝ → ℝ}
    (hu : ∀ p, Measurable (u p)) (hu₁ : ∀ p, Measurable (u₁ p)) {D K : ℝ} (hD0 : 0 ≤ D)
    (hK : 0 ≤ K) (hD₁ : ∀ p t, |u₁ p t| ≤ D) (l m : ℝ) (k : P × I) :
    Integrable (entryError γ u u₁ l D K m k) (Measure.pi κ) ∧
      ∫ x, entryError γ u u₁ l D K m k x ∂Measure.pi κ ≤ 468 * K ^ 3 * D ^ 6 * |l| ^ 3 *
        (1 + |m| ^ 3 + (9 + 2 * M) * (D * |l| * √(Fintype.card P)) ^ 3) := by
  obtain ⟨hWm, hW3, hW3'⟩ := integral_abs_columnForce_pow_three_le (γ := γ) hM hκ hκ1 hκ2 hκ3 hu hu₁
    hD0 hD₁ l k
  have hpt (x : P × I → ℝ) : entryError γ u u₁ l D K m k x ≤ 468 * K ^ 3 * D ^ 6 * |l| ^ 3 *
      (1 + |m| ^ 3 + |columnForceCoeff γ u u₁ l k x ⬝ᵥ fun p => x (p, k.2)| ^ 3) := by
    rw [entryError]
    generalize (columnForceCoeff γ u u₁ l k x ⬝ᵥ fun p => x (p, k.2)) = w
    have h1 := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := ![1, |m|, |w|]) (n := 2)
      fun i _ => by fin_cases i <;> simp
    simp only [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin] at h1
    norm_num at h1
    have h : (1 + |m| + |w|) ^ 3 ≤ 9 * (1 + |m| ^ 3 + |w| ^ 3) := by linarith
    calc 52 * (D ^ 2 * K * (1 + |m| + |w|)) ^ 3 * |l| ^ 3 =
          52 * K ^ 3 * D ^ 6 * |l| ^ 3 * (1 + |m| + |w|) ^ 3 := by ring
      _ ≤ 52 * K ^ 3 * D ^ 6 * |l| ^ 3 * (9 * (1 + |m| ^ 3 + |w| ^ 3)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hdom : Integrable (fun x => 468 * K ^ 3 * D ^ 6 * |l| ^ 3 *
      (1 + |m| ^ 3 + |columnForceCoeff γ u u₁ l k x ⬝ᵥ fun p => x (p, k.2)| ^ 3)) (Measure.pi κ) :=
    ((integrable_const _).add hW3).const_mul _
  have hCi : Integrable (entryError γ u u₁ l D K m k) (Measure.pi κ) :=
    hdom.mono' (((((measurable_norm.comp hWm).const_add _).const_mul _).pow_const 3).const_mul 52
      |>.mul_const _).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (by simp only [entryError]; positivity)]; exact hpt x)
  refine ⟨hCi, (integral_mono hCi hdom hpt).trans ?_⟩
  rw [integral_const_mul, integral_add (integrable_const _) hW3, integral_const, probReal_univ,
    one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hW3') (by positivity)

/-- The expansion of the free energy in the entry `k`. -/
private theorem exists_clm_norm_log_integral_exp_update_sub_le [DecidableEq P] {K : ℝ}
    (hK : 1 ≤ K) {γ : Measure (I → ℝ)} [IsProbabilityMeasure γ] {k : P × I} {m : ℝ}
    (hγ : Integrable (fun σ => |σ k.2| ^ 3) γ) {u u₁ u₂ u₃ : P → ℝ → ℝ}
    (hu : ∀ p t, HasDerivAt (u p) (u₁ p t) t) (hu₁ : ∀ p t, HasDerivAt (u₁ p) (u₂ p t) t)
    (hu₂ : ∀ p t, HasDerivAt (u₂ p) (u₃ p t) t) {A D : ℝ} (hD : 1 ≤ D) (hA : ∀ p t, u p t ≤ A)
    (hD₁ : ∀ p t, |u₁ p t| ≤ D) (hD₂ : ∀ p t, |u₂ p t| ≤ D) (hD₃ : ∀ p t, |u₃ p t| ≤ D)
    (hmom : ∀ a : P → I → ℝ, ∫ σ, |σ k.2| ^ 3 ∂γ.tilted (fun σ => ∑ p, u p (a p ⬝ᵥ σ)) ≤
      (K * (1 + |m| + |∑ p, a p k.2 * removedColumnAverage γ u u₁ a k.2 p|)) ^ 3)
    (l : ℝ) (x : P × I → ℝ) :
    ∃ (c : ℝ) (ℓ : ℝ →L[ℝ] ℝ) (B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ), ∀ y,
      ‖Real.log (∫ σ, Real.exp (∑ p, u p (l * ∑ i, update x k y (p, i) * σ i)) ∂γ) -
        (c + ℓ y + B y y)‖ ≤ entryError γ u u₁ l D K m k x * ‖y‖ ^ 3 := by
  obtain ⟨b, c, h⟩ := exists_forall_abs_log_integral_exp_entry_sub_quadratic_le hK hγ hu hu₁ hu₂ hD
    hA hD₁ hD₂ hD₃ hmom (fun p j => l * update x k 0 (p, j)) k.1
  have hW (p : P) : l * update x k 0 (p, k.2) * removedColumnAverage γ u u₁
      (fun p j => l * update x k 0 (p, j)) k.2 p =
        columnForceCoeff γ u u₁ l k x p * x (p, k.2) := by
    rw [removedColumnAverage_congr (b := fun p j => l * x (p, j)) fun p j hj => by
      rw [update_of_ne fun h => hj (congrArg Prod.snd h)]]
    simp only [columnForceCoeff]
    split_ifs with hp
    · subst hp; simp
    · rw [update_of_ne fun h => hp (congrArg Prod.fst h)]; ring
  have hdot (y : ℝ) (p : P) (σ : I → ℝ) : l * ∑ i, update x k y (p, i) * σ i =
      (fun j => l * update x k 0 (p, j)) ⬝ᵥ σ + if p = k.1 then l * y * σ k.2 else 0 := by
    have e (i : I) : update x k y (p, i) * σ i = update x k 0 (p, i) * σ i +
        if i = k.2 then if p = k.1 then y * σ k.2 else 0 else 0 := by
      rcases eq_or_ne (p, i) k with rfl | hne
      · simp
      · rw [update_of_ne hne, update_of_ne hne]
        split_ifs with h1 h2
        · exact absurd (Prod.ext h2 h1) hne
        · simp
        · simp
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_add,
      dotProduct, Finset.mul_sum, mul_assoc]
    split_ifs <;> simp
  refine exists_clm_of_norm_sub_quadratic_le (R := fun y => entryError γ u u₁ l D K m k x * ‖y‖ ^ 3)
    (a := Real.log (∫ σ, Real.exp (∑ p, u p ((fun j => l * update x k 0 (p, j)) ⬝ᵥ σ)) ∂γ))
    (b := l * b) (c := l ^ 2 * c) fun y => ?_
  have h' := h (l * y)
  simp only [← hdot, hW] at h'
  refine (le_of_eq ?_).trans (h'.trans_eq ?_)
  · rw [Real.norm_eq_abs]
    congr 2
    simp only [smul_eq_mul]
    ring
  · simp only [entryError, dotProduct, abs_mul, Real.norm_eq_abs]
    ring

end Expansion

/-- **Universality of the free energy for Gaussian spins and concave energies.** The coordinates of
`σ` are independent with the laws `𝒩(m i, v)`, and the energy is
`∑ p, u p (l * ∑ i, x (p, i) * σ i)`. The functions `u p` are concave and bounded above, and their
first three derivatives are at most `D ≥ 1`. The entries `x (p, i)` are independent with mean `0`,
second moment at most `1` and third absolute moment at most `M`. If two families of laws of the
entries have the same second moments, then the mean free energies differ by at most
`K D ^ 6 M |l| ^ 3 |P| ∑ i, (1 + |m i| ^ 3 + (9 + 2 M) (D |l| √|P|) ^ 3)`, where `K` depends only on
the variance `v`. -/
theorem exists_abs_integral_log_integral_exp_concave_sub_le {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {P I : Type*} [Fintype P] [Fintype I] {m : I → ℝ}
      {μ ν : P × I → Measure ℝ} [∀ k, IsProbabilityMeasure (μ k)]
      [∀ k, IsProbabilityMeasure (ν k)] {M : ℝ} {u u₁ u₂ u₃ : P → ℝ → ℝ} {A D : ℝ} (l : ℝ),
      (∀ k, MemLp (fun x => x) 3 (μ k)) → (∀ k, MemLp (fun x => x) 3 (ν k)) →
      (∀ k, ∫ x, x ∂μ k = 0) → (∀ k, ∫ x, x ∂ν k = 0) →
      (∀ k, ∫ x, x ^ 2 ∂μ k = ∫ x, x ^ 2 ∂ν k) → (∀ k, ∫ x, x ^ 2 ∂ν k ≤ 1) →
      (∀ k, ∫ x, |x| ^ 3 ∂μ k ≤ M) → (∀ k, ∫ x, |x| ^ 3 ∂ν k ≤ M) →
      (∀ p, ConcaveOn ℝ univ (u p)) → (∀ p t, HasDerivAt (u p) (u₁ p t) t) →
      (∀ p t, HasDerivAt (u₁ p) (u₂ p t) t) → (∀ p t, HasDerivAt (u₂ p) (u₃ p t) t) →
      1 ≤ D → (∀ p t, u p t ≤ A) → (∀ p t, |u₁ p t| ≤ D) → (∀ p t, |u₂ p t| ≤ D) →
      (∀ p t, |u₃ p t| ≤ D) →
      |(∫ x, Real.log (∫ σ, Real.exp (∑ p, u p (l * ∑ i, x (p, i) * σ i))
          ∂Measure.pi fun i => gaussianReal (m i) v) ∂Measure.pi μ) -
        ∫ x, Real.log (∫ σ, Real.exp (∑ p, u p (l * ∑ i, x (p, i) * σ i))
          ∂Measure.pi fun i => gaussianReal (m i) v) ∂Measure.pi ν| ≤
        K * D ^ 6 * M * |l| ^ 3 * Fintype.card P *
          ∑ i, (1 + |m i| ^ 3 + (9 + 2 * M) * (D * |l| * √(Fintype.card P)) ^ 3) := by
  classical
  obtain ⟨K, hK, hKmom⟩ := exists_integral_abs_apply_pow_three_tilted_pi_le.{u_1, u_2} hv
  refine ⟨936 * K ^ 3, by positivity, fun {P I} _ _ {m μ ν} _ _ {M u u₁ u₂ u₃ A D} l hμ hν hμ1 hν1
    h2 hν2 hμ3 hν3 huc hu hu₁ hu₂ hD hA hD₁ hD₂ hD₃ => ?_⟩
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  set γ : Measure (I → ℝ) := Measure.pi fun i => gaussianReal (m i) v
  have hm {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) : Measurable f :=
    (continuous_iff_continuousAt.2 fun t => (hf t).continuousAt).measurable
  have hγ (i : I) (n : ℕ) : Integrable (fun σ : I → ℝ => |σ i| ^ n) γ :=
    integrable_comp_eval (E := ℝ) (μ := fun i => gaussianReal (m i) v)
      (f := fun x : ℝ => |x| ^ n) (by
        simpa only [Real.norm_eq_abs, id] using
          (memLp_id_gaussianReal (μ := m i) (v := v) (n : ℝ≥0)).integrable_norm_pow')
  have h1 (k : P × I) : ∫ x, x ∂μ k = ∫ x, x ∂ν k := (hμ1 k).trans (hν1 k).symm
  -- the laws of the entries in the intermediate steps
  have hmix (s : Finset (P × I)) (k : P × I) : MemLp (fun x => x) 3 (s.piecewise μ ν k) ∧
      ∫ x, x ∂s.piecewise μ ν k = 0 ∧ ∫ x, x ^ 2 ∂s.piecewise μ ν k ≤ 1 ∧
      ∫ x, |x| ^ 3 ∂s.piecewise μ ν k ≤ M :=
    s.piecewise_cases μ ν (fun ρ => MemLp (fun x => x) 3 ρ ∧ ∫ x, x ∂ρ = 0 ∧ ∫ x, x ^ 2 ∂ρ ≤ 1 ∧
      ∫ x, |x| ^ 3 ∂ρ ≤ M) ⟨hμ k, hμ1 k, (h2 k).trans_le (hν2 k), hμ3 k⟩
      ⟨hν k, hν1 k, hν2 k, hν3 k⟩
  have hprob := isProbabilityMeasure_piecewise (μ := μ) (ν := ν)
  have hM (k : P × I) : 0 ≤ M := (integral_nonneg fun x => by positivity).trans (hν3 k)
  have hC (k : P × I) (s : Finset (P × I)) := integral_entryError_le (γ := γ) (hM k)
    (fun k => (hmix s k).1) (fun k => (hmix s k).2.1) (fun k => (hmix s k).2.2.1)
    (fun k => (hmix s k).2.2.2) (fun p => hm (hu p)) (fun p => hm (hu₁ p)) hD0
    (zero_le_one.trans hK) hD₁ l (m k.2) k
  have hf (k : P × I) (x : P × I → ℝ) := exists_clm_norm_log_integral_exp_update_sub_le hK (γ := γ)
    (hγ k.2 3) hu hu₁ hu₂ hD hA hD₁ hD₂ hD₃ (fun a => (hKmom a
      (fun j => hasPrekopaLeindler_gaussianReal (m j) v) rfl huc hu hA hD₁).2) l x
  have hmain := norm_integral_pi_sub_integral_pi_le_of_norm_sub_quadratic_le_mul
    (fun k => (hμ k).integrable_norm_pow three_ne_zero)
    (fun k => (hν k).integrable_norm_pow three_ne_zero)
    (fun k => (integral_clm_eq_and_integral_clm_apply_self_eq (E := ℝ) (h1 k) (h2 k)).1)
    (fun k => (integral_clm_eq_and_integral_clm_apply_self_eq (E := ℝ) (h1 k) (h2 k)).2)
    (fun s => integrable_log_integral_exp_linear (γ := γ)
      (fun i => (integrable_norm_iff (measurable_pi_apply i).aestronglyMeasurable).1
        (by simpa using hγ i 1))
      (fun k => (hmix s k).1.integrable (by norm_num)) hu hA hD₁ hD0 l)
    (fun k s => (hC k s).1) (fun k s => (hC k s).2) hf
  simp only [Real.norm_eq_abs] at hmain
  refine hmain.trans ((Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (add_le_add (hμ3 k) (hν3 k)) ?_).trans_eq ?_)
  · have := hM k
    positivity
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end ProbabilityTheory
