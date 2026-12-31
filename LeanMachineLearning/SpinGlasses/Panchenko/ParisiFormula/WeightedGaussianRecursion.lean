/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExpGrowth
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Integral
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.LogMeanExp.GaussianLogMeanExp

/-!
# The Parisi recursion

Let `ζ 0, …, ζ (r - 1)` be real weights and `δ 0, …, δ (r - 1)` standard deviations. The Parisi
recursion starts from a function `f : ℝ → ℝ` and applies, for `l = r - 1, …, 0`, the step that
replaces a function `g` by

`x ↦ (1 / ζ l) log 𝔼 exp (ζ l g(x + δ l η))`, or by `x ↦ 𝔼 g(x + δ l η)` if `ζ l = 0`,

with a standard Gaussian `η`. The step is the log-mean-exponential of `LogMeanExp.lean`. No
condition on the weights is needed for the general properties in this file. The order parameters of
the Sherrington-Kirkpatrick model have positive weights; those of the Ising perceptron start with
the weight `0`.

The properties are stated for measurable functions `f` with `f =O[⊤] fun x => 1 + |x|`. This class
contains the bounded measurable functions and the Lipschitz functions.

## Main declarations

* `SpinGlasses.parisiRecursion`: the recursion.
* `SpinGlasses.measurable_uncurry_parisiRecursion`: it is measurable in a parameter of `f`.
* `SpinGlasses.parisiRecursion_le_parisiRecursion`: it is nondecreasing in `f` and in the weights.
* `SpinGlasses.le_parisiRecursion_of_convexOn`: a convex `f` is a lower bound of its recursion with
  nonnegative weights.
* `SpinGlasses.parisiRecursion_add_const`, `SpinGlasses.abs_parisiRecursion_sub_le`: constants, and
  the contraction in the supremum norm.
* `SpinGlasses.convexOn_parisiRecursion_left`: it is convex in `f` for nonnegative weights.
* `SpinGlasses.lipschitzWith_parisiRecursion`: it preserves Lipschitz constants.
* `SpinGlasses.parisiRecursion_add_levels`: the composition of two recursions.
* `SpinGlasses.parisiRecursion_of_forall_weight_eq`: equal weights give one step.
* `SpinGlasses.parisiRecursion_eq_of_sum_sq_eq`, `SpinGlasses.parisiRecursion_add_levels_congr`: a
  block of levels with one common weight depends on the total variance only.
* `SpinGlasses.parisiRecursion_eq_of_forall_sum_eq`: the recursion depends only on the measure
  `∑ p, δ p ^ 2 • dirac (ζ p)`.
* `SpinGlasses.parisiRecursion_add_affine`: an affine term in `f` shifts the starting point.
* `SpinGlasses.parisiRecursion_id`: its value for the identity function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics
open scoped NNReal

namespace SpinGlasses

/-- **The Parisi recursion** with the weights `ζ 0, …, ζ (r - 1)` and the standard deviations
`δ 0, …, δ (r - 1)`, for a function `f` at the last level. One step replaces a function `g` by
`x ↦ (1 / ζ l) log 𝔼 exp (ζ l g(x + δ l η))` with a standard Gaussian variable `η`, and by
`x ↦ 𝔼 g(x + δ l η)` if `ζ l = 0`; the steps are applied for `l = r - 1, …, 0`. -/
noncomputable def parisiRecursion (f : ℝ → ℝ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ
  | 0, _, _ => f
  | r + 1, ζ, δ => fun x => logMeanExp (fun y =>
      parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y))
        (gaussianReal 0 1) (ζ 0)

variable {f g : ℝ → ℝ} {r : ℕ} {ζ ζ' : ℕ → ℝ} {δ δ' : ℕ → ℝ}

/-- The recursion without levels. -/
theorem parisiRecursion_zero (f : ℝ → ℝ) (ζ δ : ℕ → ℝ) : parisiRecursion f 0 ζ δ = f := rfl

/-- The step at the first level, which is applied last. -/
theorem parisiRecursion_succ (f : ℝ → ℝ) (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    parisiRecursion f (r + 1) ζ δ x = logMeanExp (fun y =>
      parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) (x + δ 0 * y))
        (gaussianReal 0 1) (ζ 0) := rfl

/-- The recursion with `r` levels depends only on the first `r` weights and standard deviations. -/
theorem parisiRecursion_congr (f : ℝ → ℝ) : ∀ {r : ℕ} {ζ ζ' δ δ' : ℕ → ℝ},
    (∀ p < r, ζ p = ζ' p) → (∀ p < r, δ p = δ' p) →
      parisiRecursion f r ζ δ = parisiRecursion f r ζ' δ'
  | 0, _, _, _, _, _, _ => rfl
  | r + 1, ζ, ζ', δ, δ', hζ, hδ => funext fun x => by
    have ih := parisiRecursion_congr f (fun p hp => hζ _ (Nat.succ_lt_succ hp))
      fun p hp => hδ _ (Nat.succ_lt_succ hp)
    simp only [parisiRecursion_succ, hζ 0 r.succ_pos, hδ 0 r.succ_pos, ih]

/-- **The composition of two recursions:** the recursion with `m + n` levels is the recursion over
the first `m` levels, started from the recursion over the last `n` levels. -/
theorem parisiRecursion_add_levels (f : ℝ → ℝ) (n : ℕ) : ∀ (m : ℕ) (ζ δ : ℕ → ℝ),
    parisiRecursion f (m + n) ζ δ =
      parisiRecursion (parisiRecursion f n (fun p => ζ (m + p)) fun p => δ (m + p)) m ζ δ
  | 0, ζ, δ => by simp only [zero_add, parisiRecursion_zero]
  | m + 1, ζ, δ => funext fun x => by
    rw [show m + 1 + n = m + n + 1 by omega, parisiRecursion_succ, parisiRecursion_succ,
      parisiRecursion_add_levels f n m]
    simp only [show ∀ p, m + p + 1 = m + 1 + p by omega]

/-- **The recursion of a jointly measurable family of functions** is jointly measurable in the
parameter of the family and the starting point. -/
theorem measurable_uncurry_parisiRecursion {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) : ∀ (r : ℕ) (ζ δ : ℕ → ℝ),
    Measurable (Function.uncurry fun θ => parisiRecursion (f θ) r ζ δ)
  | 0, _, _ => hf
  | r + 1, ζ, δ => measurable_logMeanExp_prod_right (μ := gaussianReal 0 1)
      (F := fun (p : Θ × ℝ) y => parisiRecursion (f p.1) r (fun p => ζ (p + 1))
        (fun p => δ (p + 1)) (p.2 + δ 0 * y))
      ((measurable_uncurry_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)).comp
        (by fun_prop : Measurable fun p : (Θ × ℝ) × ℝ => (p.1.1, p.1.2 + δ 0 * p.2))) (ζ 0)

/-- The recursion of a measurable function is measurable. -/
theorem measurable_parisiRecursion (hf : Measurable f) (r : ℕ) (ζ δ : ℕ → ℝ) :
    Measurable (parisiRecursion f r ζ δ) :=
  (measurable_uncurry_parisiRecursion (f := fun _ : Unit => f) (hf.comp measurable_snd) r ζ δ).comp
    (measurable_prodMk_left (x := ()))

/-- The recursion preserves linear growth. -/
theorem isBigO_parisiRecursion (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ), parisiRecursion f r ζ δ =O[⊤] fun x => 1 + |x|
  | 0, _, _ => hO
  | r + 1, ζ, δ => isBigO_logMeanExp_comp_gaussianReal (measurable_parisiRecursion hf r _ _)
      (isBigO_parisiRecursion hf hO r (fun p => ζ (p + 1)) fun p => δ (p + 1)) (ζ 0) (δ 0)

/-- **The recursion is nondecreasing in the function and in the weights.** -/
theorem parisiRecursion_le_parisiRecursion (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|)
    (hg : Measurable g) (hgO : g =O[⊤] fun x => 1 + |x|) (hfg : ∀ x, f x ≤ g x) :
    ∀ {r : ℕ} {ζ ζ' : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, ζ p ≤ ζ' p) →
      ∀ x, parisiRecursion f r ζ δ x ≤ parisiRecursion g r ζ' δ x
  | 0, _, _, _, _, x => hfg x
  | r + 1, ζ, ζ', δ, hζ, x => by
    have hm := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hO := isBigO_parisiRecursion hf hfO r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hm' := measurable_parisiRecursion hg r (fun p => ζ' (p + 1)) fun p => δ (p + 1)
    have hO' := isBigO_parisiRecursion hg hgO r (fun p => ζ' (p + 1)) fun p => δ (p + 1)
    have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO hm hO
    have h0 := integrable_comp_gaussianReal_of_isBigO hm hO x (δ 0)
    refine (monotoneOn_logMeanExp h0 (hi _ x _) (hi _ x _) (hζ 0 r.succ_pos)).trans ?_
    exact logMeanExp_le_logMeanExp (fun _ => h0) (hi _ x _)
      (fun _ => integrable_comp_gaussianReal_of_isBigO hm' hO' x (δ 0))
      (integrable_exp_mul_comp_gaussianReal_of_isBigO hm' hO' _ x _) (ae_of_all _ fun y =>
        parisiRecursion_le_parisiRecursion hf hfO hg hgO hfg _
          (fun p hp => hζ _ (Nat.succ_lt_succ hp)) _)

/-- **A convex function is a lower bound of its recursion** with nonnegative weights. -/
theorem le_parisiRecursion_of_convexOn (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (hc : ConvexOn ℝ Set.univ f) : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, 0 ≤ ζ p) →
      ∀ x, f x ≤ parisiRecursion f r ζ δ x
  | 0, _, _, _, _ => le_rfl
  | r + 1, ζ, δ, hζ, x => by
    have hm := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hO' := isBigO_parisiRecursion hf hO r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO hm hO'
    have h0 := integrable_comp_gaussianReal_of_isBigO hm hO' x (δ 0)
    have hf0 := integrable_comp_gaussianReal_of_isBigO hf hO x (δ 0)
    have hid : Integrable (fun y => x + δ 0 * y) (gaussianReal 0 1) :=
      (integrable_const x).add (((memLp_id_gaussianReal 1).integrable le_rfl).const_mul (δ 0))
    have hmean : ∫ y, x + δ 0 * y ∂gaussianReal 0 1 = x := by
      rw [integral_add (integrable_const x), integral_const_mul, integral_id_gaussianReal]
      · simp
      · exact ((memLp_id_gaussianReal 1).integrable le_rfl).const_mul (δ 0)
    have hJ := hc.map_integral_le (hc.continuousOn isOpen_univ) isClosed_univ
      (ae_of_all (gaussianReal 0 1) fun y => Set.mem_univ (x + δ 0 * y)) hid hf0
    rw [hmean] at hJ
    refine hJ.trans ((integral_mono hf0 h0 fun y => le_parisiRecursion_of_convexOn hf hO hc
      _ (fun p hp => hζ _ (Nat.succ_lt_succ hp)) _).trans ?_)
    exact (logMeanExp_zero _ _).symm.trans_le
      (monotoneOn_logMeanExp h0 (hi _ x _) (hi _ x _) (hζ 0 r.succ_pos))

/-- A constant that is added to the function is added to the recursion. -/
theorem parisiRecursion_add_const (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|) (c : ℝ) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ),
      parisiRecursion (fun x => f x + c) r ζ δ x = parisiRecursion f r ζ δ x + c
  | 0, _, _, _ => rfl
  | r + 1, ζ, δ, x => by
    have hm := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hO' := isBigO_parisiRecursion hf hO r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    simp only [parisiRecursion_succ, parisiRecursion_add_const hf hO c r]
    exact logMeanExp_add_const (fun _ => integrable_comp_gaussianReal_of_isBigO hm hO' x (δ 0))
      (integrable_exp_mul_comp_gaussianReal_of_isBigO hm hO' _ x _) c

/-- **The recursion is a contraction in the supremum norm.** -/
theorem abs_parisiRecursion_sub_le (hf : Measurable f) (hfO : f =O[⊤] fun x => 1 + |x|)
    (hg : Measurable g) (hgO : g =O[⊤] fun x => 1 + |x|) {C : ℝ} (h : ∀ x, |f x - g x| ≤ C)
    (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    |parisiRecursion f r ζ δ x - parisiRecursion g r ζ δ x| ≤ C := by
  have hc : ∀ c : ℝ, (fun _ => c) =O[⊤] fun x : ℝ => 1 + |x| := fun c =>
    isBigO_one_add_abs_of_forall_abs_le (C := |c|) fun _ => le_rfl
  have h1 := parisiRecursion_le_parisiRecursion (r := r) (ζ := ζ) hf hfO (hg.add_const C)
    (hgO.add (hc C)) (fun x => by linarith [(abs_le.1 (h x)).2]) δ (fun _ _ => le_rfl) x
  have h2 := parisiRecursion_le_parisiRecursion (r := r) (ζ := ζ) hg hgO (hf.add_const C)
    (hfO.add (hc C)) (fun x => by linarith [(abs_le.1 (h x)).1]) δ (fun _ _ => le_rfl) x
  rw [parisiRecursion_add_const hg hgO] at h1
  rw [parisiRecursion_add_const hf hfO] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The recursion is convex in the function** if the weights are nonnegative. -/
theorem convexOn_parisiRecursion_left : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ) (x : ℝ),
    (∀ p < r, 0 ≤ ζ p) → ConvexOn ℝ (measurableLinearGrowth : Set (ℝ → ℝ)) fun f =>
      parisiRecursion f r ζ δ x
  | 0, _, _, x, _ => ⟨Submodule.convex _, fun _ _ _ _ _ _ _ _ _ => le_rfl⟩
  | r + 1, ζ, δ, x, hζ => by
    have hm := fun f (hf : f ∈ measurableLinearGrowth) =>
      measurable_parisiRecursion hf.1 r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hO := fun f (hf : f ∈ measurableLinearGrowth) =>
      isBigO_parisiRecursion hf.1 hf.2 r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    exact convexOn_logMeanExp (hζ 0 r.succ_pos) (Submodule.convex _)
      (fun y => convexOn_parisiRecursion_left _ (x + δ 0 * y) fun p hp =>
        hζ _ (Nat.succ_lt_succ hp))
      (fun _ f hf => integrable_comp_gaussianReal_of_isBigO (hm f hf) (hO f hf) x (δ 0))
      fun f hf => integrable_exp_mul_comp_gaussianReal_of_isBigO (hm f hf) (hO f hf) _ x _

/-- The recursion of a constant function. -/
theorem parisiRecursion_const (c : ℝ) : ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ),
    parisiRecursion (fun _ => c) r ζ δ x = c
  | 0, _, _, _ => rfl
  | r + 1, ζ, δ, x => by simp only [parisiRecursion_succ, parisiRecursion_const c r,
      logMeanExp_const]

/-- A bound of the function is a bound of the recursion. -/
theorem abs_parisiRecursion_le (hf : Measurable f) {C : ℝ} (h : ∀ x, |f x| ≤ C) (r : ℕ)
    (ζ δ : ℕ → ℝ) (x : ℝ) : |parisiRecursion f r ζ δ x| ≤ C := by
  simpa only [parisiRecursion_const, sub_zero] using abs_parisiRecursion_sub_le hf
    (isBigO_one_add_abs_of_forall_abs_le h) (measurable_const (a := (0 : ℝ)))
    (isBigO_one_add_abs_of_forall_abs_le (C := 0) (by simp)) (by simpa using h) r ζ δ x

/-- **The Parisi recursion preserves Lipschitz constants.** -/
theorem lipschitzWith_parisiRecursion {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∀ (r : ℕ) (ζ δ : ℕ → ℝ), LipschitzWith K (parisiRecursion f r ζ δ)
  | 0, _, _ => hf
  | r + 1, ζ, δ => (lipschitzWith_parisiRecursion hf r (fun p => ζ (p + 1))
      fun p => δ (p + 1)).logMeanExp_comp_add_mul_gaussianReal (ζ 0) (δ 0)

/-- **An affine term in the terminal function shifts the starting point** of the recursion by
`a ∑ p, ζ p * δ p ^ 2`, and adds an affine function. -/
theorem parisiRecursion_add_affine (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (a c : ℝ) : ∀ (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ),
      parisiRecursion (fun x => f x + (a * x + c)) r ζ δ x =
        parisiRecursion f r ζ δ (x + a * ∑ p ∈ Finset.range r, ζ p * δ p ^ 2) +
          (a * x + (a ^ 2 * (∑ p ∈ Finset.range r, ζ p * δ p ^ 2) / 2 + c))
  | 0, _, _, _ => by simp [parisiRecursion_zero]
  | r + 1, ζ, δ, x => by
    have hm := measurable_parisiRecursion hf r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hO' := isBigO_parisiRecursion hf hO r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    simp only [parisiRecursion_succ, parisiRecursion_add_affine hf hO a c r, Finset.sum_range_succ']
    set S := ∑ p ∈ Finset.range r, ζ (p + 1) * δ (p + 1) ^ 2
    have h := logMeanExp_comp_add_linear_gaussianReal hm hO' (ζ 0) (x + a * S) (δ 0) (a * δ 0)
      (a * x + (a ^ 2 * S / 2 + c))
    have h1 (y : ℝ) : a * (x + δ 0 * y) + (a ^ 2 * S / 2 + c) =
        a * δ 0 * y + (a * x + (a ^ 2 * S / 2 + c)) := by ring
    simp only [h1, add_right_comm x _ (a * S), h]
    ring_nf

/-- **The Parisi recursion for the identity function** adds the constant `½ ∑ p < r, ζ p δ p ^ 2`.
This gives the second term of the Parisi functional. -/
theorem parisiRecursion_id (r : ℕ) (ζ δ : ℕ → ℝ) (x : ℝ) :
    parisiRecursion id r ζ δ x = x + (∑ p ∈ Finset.range r, ζ p * δ p ^ 2) / 2 := by
  have h := parisiRecursion_add_affine (f := fun _ => 0) measurable_const (isBigO_zero _ _) 1 0 r
    ζ δ x
  simp only [zero_add, add_zero, one_mul, one_pow, parisiRecursion_const] at h
  exact h

/-- A level with the variance `0` has no effect. -/
theorem parisiRecursion_succ_of_eq_zero (f : ℝ → ℝ) (r : ℕ) (ζ : ℕ → ℝ) (h : δ 0 = 0) :
    parisiRecursion f (r + 1) ζ δ =
      parisiRecursion f r (fun p => ζ (p + 1)) fun p => δ (p + 1) := funext fun x => by
  simp only [parisiRecursion_succ, h, zero_mul, add_zero, logMeanExp_const]

/-- **Levels with equal weights are one level,** and the variances are added. -/
theorem parisiRecursion_of_forall_weight_eq (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    {t : ℝ} : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, ζ p = t) → ∀ x,
      parisiRecursion f r ζ δ x =
        logMeanExp (fun y => f (x + √(∑ p ∈ Finset.range r, δ p ^ 2) * y)) (gaussianReal 0 1) t
  | 0, _, _, _, x => by simp [parisiRecursion_zero]
  | r + 1, ζ, δ, hζ, x => by
    simp only [parisiRecursion_succ, hζ 0 r.succ_pos, parisiRecursion_of_forall_weight_eq hf hO
      (r := r) (fun p => δ (p + 1)) (fun p hp => hζ _ (Nat.succ_lt_succ hp))]
    refine logMeanExp_logMeanExp_comp_gaussianReal hf ?_
      (fun _ => integrable_comp_gaussianReal_of_isBigO hf hO x _)
      (integrable_exp_mul_comp_gaussianReal_of_isBigO hf hO t x _)
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_range_succ', add_comm]

/-- Two recursions with one common weight on all levels and with the same total variance are
equal. -/
theorem parisiRecursion_eq_of_sum_sq_eq (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    {r r' : ℕ} {ζ ζ' δ δ' : ℕ → ℝ} {t : ℝ} (hζ : ∀ p < r, ζ p = t) (hζ' : ∀ p < r', ζ' p = t)
    (h : ∑ p ∈ Finset.range r, δ p ^ 2 = ∑ p ∈ Finset.range r', δ' p ^ 2) :
    parisiRecursion f r ζ δ = parisiRecursion f r' ζ' δ' := funext fun x => by
  rw [parisiRecursion_of_forall_weight_eq hf hO _ hζ,
    parisiRecursion_of_forall_weight_eq hf hO _ hζ', h]

/-- **A first block of levels with one common weight** can be replaced by another block with the
same weight and the same total variance. The functions at the end of the two blocks have to be
equal. -/
theorem parisiRecursion_add_levels_congr (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    {m m' n n' : ℕ} {ζ ζ' δ δ' : ℕ → ℝ} {t : ℝ} (hζ : ∀ p < m, ζ p = t) (hζ' : ∀ p < m', ζ' p = t)
    (h : ∑ p ∈ Finset.range m, δ p ^ 2 = ∑ p ∈ Finset.range m', δ' p ^ 2)
    (hU : parisiRecursion f n (fun p => ζ (m + p)) (fun p => δ (m + p)) =
      parisiRecursion f n' (fun p => ζ' (m' + p)) fun p => δ' (m' + p)) :
    parisiRecursion f (m + n) ζ δ = parisiRecursion f (m' + n') ζ' δ' := by
  rw [parisiRecursion_add_levels, parisiRecursion_add_levels, hU]
  exact parisiRecursion_eq_of_sum_sq_eq (measurable_parisiRecursion hf _ _ _)
    (isBigO_parisiRecursion hf hO _ _ _) hζ hζ' h

/-- The sign of the standard deviations has no effect. -/
theorem parisiRecursion_succ_congr (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|) {r' : ℕ}
    (h0 : ζ 0 = ζ' 0) (hδ : δ 0 ^ 2 = δ' 0 ^ 2)
    (h : parisiRecursion f r (fun p => ζ (p + 1)) (fun p => δ (p + 1)) =
      parisiRecursion f r' (fun p => ζ' (p + 1)) fun p => δ' (p + 1)) :
    parisiRecursion f (r + 1) ζ δ = parisiRecursion f (r' + 1) ζ' δ' := by
  rw [add_comm r, add_comm r']
  exact parisiRecursion_add_levels_congr hf hO (t := ζ' 0)
    (fun p hp => by rw [Nat.lt_one_iff.1 hp, h0]) (fun p hp => by rw [Nat.lt_one_iff.1 hp])
    (by simpa using hδ) (by simpa only [add_comm 1] using h)

/-- For increasing weights, the levels after the first one do not have a weight `≤ ζ 0`. -/
private theorem sum_ite_weight_succ_eq_zero (hζ : StrictMonoOn ζ (Set.Iio (r + 1))) {u : ℝ}
    (hu : u ≤ ζ 0) (c : ℕ → ℝ) :
    ∑ p ∈ Finset.range r, (if ζ (p + 1) = u then c (p + 1) else 0) = 0 :=
  Finset.sum_eq_zero fun p hp => ite_eq_right fun h => by
    have hp' := Nat.succ_lt_succ (Finset.mem_range.1 hp)
    exact (hu.trans_lt (hζ (Set.mem_Iio.2 r.succ_pos) (Set.mem_Iio.2 hp') p.succ_pos)).ne' h

/-- If the levels of two recursions give the same measure and the first level of one of them has a
positive variance, then its weight is a weight of the other one. -/
private theorem exists_weight_eq {r' : ℕ} (h0 : δ 0 ≠ 0)
    (h : ∀ u, ∑ p ∈ Finset.range (r + 1), (if ζ p = u then δ p ^ 2 else 0) =
      ∑ p ∈ Finset.range r', (if ζ' p = u then δ' p ^ 2 else 0)) : ∃ p < r', ζ' p = ζ 0 := by
  by_contra! hne
  have h1 := h (ζ 0)
  rw [Finset.sum_range_succ', ite_eq_left rfl, Finset.sum_eq_zero (s := .range r') fun p hp =>
    ite_eq_right (hne p (Finset.mem_range.1 hp))] at h1
  have h2 : 0 ≤ ∑ p ∈ Finset.range r, (if ζ (p + 1) = ζ 0 then δ (p + 1) ^ 2 else 0) :=
    Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
  have h3 : 0 < δ 0 ^ 2 := by positivity
  linarith

/-- **The recursion depends only on the measure `∑ p < r, δ p ^ 2 • dirac (ζ p)`,** if the weights
are increasing. So levels with the variance `0` may be added or removed. -/
theorem parisiRecursion_eq_of_forall_sum_eq (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    {r r' : ℕ} {ζ ζ' δ δ' : ℕ → ℝ} (hζ : StrictMonoOn ζ (Set.Iio r))
    (hζ' : StrictMonoOn ζ' (Set.Iio r'))
    (h : ∀ u, ∑ p ∈ Finset.range r, (if ζ p = u then δ p ^ 2 else 0) =
      ∑ p ∈ Finset.range r', (if ζ' p = u then δ' p ^ 2 else 0)) :
    parisiRecursion f r ζ δ = parisiRecursion f r' ζ' δ' := by
  have hs : ∀ {r : ℕ} {ζ : ℕ → ℝ}, StrictMonoOn ζ (Set.Iio (r + 1)) →
      StrictMonoOn (fun p => ζ (p + 1)) (Set.Iio r) := fun h p hp q hq hpq =>
    h (Nat.succ_lt_succ hp) (Nat.succ_lt_succ hq) (Nat.succ_lt_succ hpq)
  induction hn : r + r' using Nat.strong_induction_on generalizing r r' ζ ζ' δ δ' with
  | _ n ih =>
  by_cases h0 : ∃ q, r = q + 1 ∧ δ 0 = 0
  · obtain ⟨r, rfl, h0⟩ := h0
    rw [parisiRecursion_succ_of_eq_zero f r ζ h0]
    refine ih (r + r') (by omega) (hs hζ) hζ' (fun u => ?_) rfl
    rw [← h, Finset.sum_range_succ', h0]
    simp
  by_cases h0' : ∃ q, r' = q + 1 ∧ δ' 0 = 0
  · obtain ⟨r', rfl, h0'⟩ := h0'
    rw [parisiRecursion_succ_of_eq_zero f r' ζ' h0']
    refine ih (r + r') (by omega) hζ (hs hζ') (fun u => ?_) rfl
    rw [h, Finset.sum_range_succ' _ r', h0']
    simp
  push Not at h0 h0'
  match r, r' with
  | 0, 0 => rfl
  | r + 1, 0 => exact absurd (exists_weight_eq (h0 r rfl) h) (by simp)
  | 0, r' + 1 => exact absurd (exists_weight_eq (h0' r' rfl) fun u => (h u).symm) (by simp)
  | r + 1, r' + 1 =>
    obtain ⟨p, hp, hp'⟩ := exists_weight_eq (h0 r rfl) h
    obtain ⟨q, hq, hq'⟩ := exists_weight_eq (h0' r' rfl) fun u => (h u).symm
    have e : ζ 0 = ζ' 0 := le_antisymm
      (hq' ▸ hζ.monotoneOn (Set.mem_Iio.2 r.succ_pos) (Set.mem_Iio.2 hq) q.zero_le)
      (hp' ▸ hζ'.monotoneOn (Set.mem_Iio.2 r'.succ_pos) (Set.mem_Iio.2 hp) p.zero_le)
    have e2 : δ 0 ^ 2 = δ' 0 ^ 2 := by
      simpa only [Finset.sum_range_succ' _ r, Finset.sum_range_succ' _ r', ← e, zero_add, ite_true,
        sum_ite_weight_succ_eq_zero hζ le_rfl (fun p => δ p ^ 2),
        sum_ite_weight_succ_eq_zero hζ' e.le (fun p => δ' p ^ 2)] using h (ζ 0)
    refine parisiRecursion_succ_congr hf hO e e2 (ih (r + r') (by omega) (hs hζ) (hs hζ')
      (fun u => ?_) rfl)
    simpa only [Finset.sum_range_succ' _ r, Finset.sum_range_succ' _ r', ← e, e2,
      add_left_inj] using h u

end SpinGlasses
