/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.EfronStein
import LeanMachineLearning.ForMathlib.Probability.Moments.IndependentSum.ExponentialLawLargeNumbers
import Mathlib.Logic.Function.DependsOn
import TauCeti.Probability.Moments.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.PiUpdate
public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential

/-!
# Functions of independent variables with exponential moments of the differences

Let `φ` be a function of finitely many independent variables. Suppose that for each variable `i`
there is a function `ψ i` that does not depend on it, such that the difference `φ - ψ i` has a
bounded exponential moment in the variable `i`, for all values of the other variables. Then `φ` is
sub-exponential after centering, with a variance proxy proportional to the number of variables. If
the differences are bounded, then this is the inequality of McDiarmid with other constants. Here the
differences can be large with a small probability.

The proof integrates out one variable at a time. It does not use conditional expectations, so there
are no conditions on the spaces.

## Main results

* `ProbabilityTheory.hasSubexponentialMGF_sub_integral_pi`: the moment generating function.
* `ProbabilityTheory.exists_forall_measureReal_abs_sub_integral_pi_le_exp`: the deviation from the
  mean is larger than `η n` with probability at most `2 exp (-c n)`, for at most `α n` variables.
-/

public section

open MeasureTheory Function Real

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]

omit [Fintype ι] in
/-- The hypothesis on the differences is stable under integration over another variable. -/
private theorem integral_exp_abs_integral_update_sub_le {φ ψ : (∀ i, Ω i) → ℝ}
    (hφ : Measurable φ) (hψ : Measurable ψ) {B θ C : ℝ} (hφB : ∀ ω, |φ ω| ≤ B)
    (hψB : ∀ ω, |ψ ω| ≤ B) (hθ : 0 < θ) {i a : ι} (hia : i ≠ a)
    (h : ∀ ω, ∫ z, exp (θ * |φ (update ω i z) - ψ ω|) ∂μ i ≤ C) (ω : ∀ i, Ω i) :
    ∫ z, exp (θ * |(∫ y, φ (update (update ω i z) a y) ∂μ a) - ∫ y, ψ (update ω a y) ∂μ a|) ∂μ i
      ≤ C := by
  have hm : Measurable fun p : Ω i × Ω a => φ (update (update ω a p.2) i p.1) := hφ.comp
    (measurable_update'.comp (((measurable_update ω).comp measurable_snd).prodMk measurable_fst))
  have hψm : Measurable fun y : Ω a => ψ (update ω a y) := hψ.comp (measurable_update ω)
  have hi (z : Ω i) : Integrable (fun y => φ (update (update ω a y) i z)) (μ a) :=
    .of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable B (.of_forall fun y => hφB _)
  have hψi : Integrable (fun y => ψ (update ω a y)) (μ a) :=
    .of_bound hψm.aestronglyMeasurable B (.of_forall fun y => hψB _)
  have hFm : Measurable fun p : Ω i × Ω a =>
      exp (θ * |φ (update (update ω a p.2) i p.1) - ψ (update ω a p.2)|) :=
    ((continuous_abs.measurable.comp (hm.sub (hψm.comp measurable_snd))).const_mul θ).exp
  have hFb (p : Ω i × Ω a) :
      ‖exp (θ * |φ (update (update ω a p.2) i p.1) - ψ (update ω a p.2)|)‖ ≤ exp (θ * (B + B)) := by
    rw [Real.norm_of_nonneg (exp_pos _).le]
    gcongr
    exact (abs_sub _ _).trans (add_le_add (hφB _) (hψB _))
  have hFi : Integrable (fun p : Ω i × Ω a =>
      exp (θ * |φ (update (update ω a p.2) i p.1) - ψ (update ω a p.2)|)) ((μ i).prod (μ a)) :=
    .of_bound hFm.aestronglyMeasurable _ (.of_forall hFb)
  calc _ ≤ ∫ z, ∫ y, exp (θ * |φ (update (update ω a y) i z) - ψ (update ω a y)|) ∂μ a ∂μ i := by
        refine integral_mono_of_nonneg (.of_forall fun z => (exp_pos _).le) hFi.integral_prod_left
          (.of_forall fun z => ?_)
        have h1 := TauCeti.exp_mul_integral_le_mgf (t := θ) ((hi z).sub hψi).abs
          (.of_bound (hFm.comp measurable_prodMk_left).aestronglyMeasurable _
            (.of_forall fun y => hFb (z, y)))
        refine le_trans ?_ h1
        simp only [update_comm hia]
        rw [← integral_sub (hi z) hψi]
        gcongr
        exact abs_integral_le_integral_abs
    _ = ∫ y, ∫ z, exp (θ * |φ (update (update ω a y) i z) - ψ (update ω a y)|) ∂μ i ∂μ a :=
        integral_integral_swap hFi
    _ ≤ ∫ _, C ∂μ a := integral_mono hFi.integral_prod_right (integrable_const C) fun y => h _
    _ = C := by simp

omit [DecidableEq ι] in
/-- A bounded function has bounded exponentials, so these are integrable. -/
private theorem integrable_exp_mul_sub_of_abs_le {f : (∀ i, Ω i) → ℝ} {B : ℝ} (hf : Measurable f)
    (hfB : ∀ ω, |f ω| ≤ B) (t m : ℝ) :
    Integrable (fun ω => exp (t * (f ω - m))) (Measure.pi μ) :=
  .of_bound ((hf.sub_const m).const_mul t).exp.aestronglyMeasurable (exp (|t| * (B + |m|)))
    (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      refine exp_le_exp.2 ((le_abs_self _).trans ?_)
      rw [abs_mul]
      gcongr
      exact (abs_sub _ _).trans (add_le_add_left (hfB ω) _))

/-- The integration over one variable in the moment generating function: a bound for the variable
`a`, given the others, gives a factor. -/
private theorem integral_exp_mul_sub_le_mul {φ : (∀ i, Ω i) → ℝ} {B t v : ℝ} (hφ : Measurable φ)
    (hφB : ∀ ω, |φ ω| ≤ B) (a : ι) (m : ℝ) (h : ∀ ω, ∫ y, exp (t * (φ (update ω a y) -
      ∫ z, φ (update ω a z) ∂μ a)) ∂μ a ≤ exp v) :
    ∫ ω, exp (t * (φ ω - m)) ∂Measure.pi μ ≤
      exp v * ∫ ω, exp (t * ((∫ y, φ (update ω a y) ∂μ a) - m)) ∂Measure.pi μ := by
  have hbar (ω : ∀ i, Ω i) : |∫ y, φ (update ω a y) ∂μ a| ≤ B := by
    simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := μ a) (C := B)
      (f := fun y => φ (update ω a y)) (.of_forall fun y => by simpa using hφB (update ω a y))
  rw [integral_pi_eq_integral_update μ a (integrable_exp_mul_sub_of_abs_le hφ hφB t m),
    ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun ω => integral_nonneg fun y => (exp_pos _).le)
    ((integrable_exp_mul_sub_of_abs_le (measurable_integral_update μ hφ a) hbar t m).const_mul _)
    (.of_forall fun ω => ?_)
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (h ω) (exp_pos _).le)
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [← exp_add]
  ring_nf

/-- The moment generating function of a function of the variables in the set `s`. -/
private theorem integral_exp_mul_sub_integral_pi_le {θ C B : ℝ} (hθ : 0 < θ) (s : Finset ι)
    {t : ℝ} (ht : 2 / θ * |t| ≤ 1) : ∀ {φ : (∀ i, Ω i) → ℝ} {ψ : ι → (∀ i, Ω i) → ℝ},
      Measurable φ → (∀ ω, |φ ω| ≤ B) → DependsOn φ (s : Set ι) → (∀ i, Measurable (ψ i)) →
      (∀ i ω, |ψ i ω| ≤ B) →
      (∀ i ∈ s, ∀ ω, ∫ y, exp (θ * |φ (update ω i y) - ψ i ω|) ∂μ i ≤ C) →
      ∫ ω, exp (t * (φ ω - ∫ x, φ x ∂Measure.pi μ)) ∂Measure.pi μ ≤
        exp (s.card * (8 * C ^ 2 / θ ^ 2) * t ^ 2 / 2) := by
  induction s using Finset.induction_on with
  | empty =>
    intro φ ψ _ _ hd _ _ _
    have h1 (ω : ∀ i, Ω i) : ∫ x, φ x ∂Measure.pi μ = φ ω := by
      rw [integral_congr_ae (.of_forall fun x => (by simpa using hd : DependsOn φ ∅).empty x ω)]
      simp
    simp [fun ω => sub_eq_zero.2 (h1 ω).symm]
  | insert a s ha ih =>
    intro φ ψ hφ hφB hd hψ hψB h
    set m := ∫ x, φ x ∂Measure.pi μ with hm
    set φ' : (∀ i, Ω i) → ℝ := fun ω => ∫ y, φ (update ω a y) ∂μ a with hφ'
    have hbar {f : (∀ i, Ω i) → ℝ} (hf : ∀ ω, |f ω| ≤ B) (ω : ∀ i, Ω i) :
        |∫ y, f (update ω a y) ∂μ a| ≤ B := by
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := μ a) (C := B)
        (f := fun y => f (update ω a y)) (.of_forall fun y => by simpa using hf (update ω a y))
    have hφi : Integrable φ (Measure.pi μ) := .of_bound hφ.aestronglyMeasurable B (.of_forall hφB)
    have hm' : ∫ x, φ' x ∂Measure.pi μ = m := (integral_pi_eq_integral_update μ a hφi).symm
    have hφ'm : Measurable φ' := measurable_integral_update μ hφ a
    have key := ih (φ := φ') (ψ := fun i ω => ∫ y, ψ i (update ω a y) ∂μ a) hφ'm (hbar hφB)
      (fun x y hxy => integral_congr_ae (.of_forall fun c => hd fun i hi => ?_))
      (fun i => measurable_integral_update μ (hψ i) a) (fun i => hbar (hψB i))
      (fun i hi ω => integral_exp_abs_integral_update_sub_le hφ (hψ i) hφB (hψB i) hθ
        (ne_of_mem_of_not_mem hi ha) (h i (Finset.mem_insert_of_mem hi)) ω)
    · rw [hm'] at key
      have hone (ω : ∀ i, Ω i) : ∫ y, exp (t * (φ (update ω a y) - φ' ω)) ∂μ a ≤
          exp (8 * C ^ 2 / θ ^ 2 * t ^ 2 / 2) := by
        have hX : Measurable fun y => φ (update ω a y) := hφ.comp (measurable_update ω)
        refine (hasSubexponentialMGF_sub_integral_of_integral_exp_le (c := ψ a ω) hX.aemeasurable hθ
          (.of_bound ((continuous_abs.measurable.comp (hX.sub_const _)).const_mul θ
            ).exp.aestronglyMeasurable (exp (θ * (B + B))) (.of_forall fun y => ?_))
          (h a (Finset.mem_insert_self a s) ω)).mgf_le t ht
        rw [Real.norm_of_nonneg (exp_pos _).le]
        gcongr
        exact (abs_sub _ _).trans (add_le_add (hφB _) (hψB _ _))
      refine (integral_exp_mul_sub_le_mul hφ hφB a m hone).trans
        ((mul_le_mul_of_nonneg_left key (exp_pos _).le).trans_eq ?_)
      rw [← exp_add, Finset.card_insert_of_notMem ha]
      push_cast
      ring_nf
    · rcases eq_or_ne i a with rfl | hia
      · simp
      · rw [update_of_ne hia, update_of_ne hia]
        exact hxy i (by simpa [hia] using hi)

/-- **A function of independent variables is sub-exponential, if its differences have exponential
moments.** Let `φ` be a bounded measurable function of independent variables. For every variable `i`
let `ψ i` be a function, usually one that does not depend on this variable, such that
`∫ exp (θ |φ (update ω i y) - ψ i ω|) ∂μ i y ≤ C` for all `ω`. Then `φ` minus its mean has a
sub-exponential moment generating function with the variance proxy `8 C ^ 2 / θ ^ 2` for each
variable. The bound `B` of the functions does not enter. -/
theorem hasSubexponentialMGF_sub_integral_pi {φ : (∀ i, Ω i) → ℝ} {ψ : ι → (∀ i, Ω i) → ℝ}
    {B θ C : ℝ} (hφ : Measurable φ) (hφB : ∀ ω, |φ ω| ≤ B) (hψ : ∀ i, Measurable (ψ i))
    (hψB : ∀ i ω, |ψ i ω| ≤ B) (hθ : 0 < θ)
    (h : ∀ i ω, ∫ y, exp (θ * |φ (update ω i y) - ψ i ω|) ∂μ i ≤ C) :
    HasSubexponentialMGF (fun ω => φ ω - ∫ x, φ x ∂Measure.pi μ)
      (Fintype.card ι * (8 * C ^ 2 / θ ^ 2)) (2 / θ) (Measure.pi μ) := by
  refine ⟨fun t _ => .of_bound ((hφ.sub_const _).const_mul t).exp.aestronglyMeasurable
    (exp (|t| * (B + |∫ x, φ x ∂Measure.pi μ|))) (.of_forall fun ω => ?_), fun t ht =>
    integral_exp_mul_sub_integral_pi_le hθ Finset.univ ht hφ hφB
      (by simpa using dependsOn_univ φ) hψ hψB fun i _ => h i⟩
  rw [Real.norm_of_nonneg (exp_pos _).le]
  refine exp_le_exp.2 ((le_abs_self _).trans ?_)
  rw [abs_mul]
  gcongr
  exact (abs_sub _ _).trans (add_le_add_left (hφB ω) _)

/-- **The deviation of a function of independent variables from its mean.** Let `θ`, `C`, `α` and
`η > 0` be given. In the situation of `hasSubexponentialMGF_sub_integral_pi`, with at most `α n`
variables, `φ` differs from its mean by at least `η n` with probability at most `2 exp (-c n)`. The
number `c > 0` depends only on `θ`, `C`, `α` and `η`. -/
theorem exists_forall_measureReal_abs_sub_integral_pi_le_exp {θ η : ℝ} (C α : ℝ) (hθ : 0 < θ)
    (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
      [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
      {φ : (∀ i, Ω i) → ℝ} {ψ : ι → (∀ i, Ω i) → ℝ} {B : ℝ} {n : ℕ},
      (Fintype.card ι : ℝ) ≤ α * n → Measurable φ → (∀ ω, |φ ω| ≤ B) → (∀ i, Measurable (ψ i)) →
      (∀ i ω, |ψ i ω| ≤ B) →
      (∀ i ω, ∫ y, exp (θ * |φ (update ω i y) - ψ i ω|) ∂μ i ≤ C) →
      (Measure.pi μ).real {ω | η * n ≤ |φ ω - ∫ x, φ x ∂Measure.pi μ|} ≤ 2 * exp (-(c * n)) := by
  set V : ℝ := 8 * C ^ 2 / θ ^ 2 with hV
  have hV0 : 0 ≤ V := by positivity
  have hV' : 0 < |α| * V + 1 := by positivity
  refine ⟨min (η ^ 2 / (2 * (|α| * V + 1))) (η / (2 * (2 / θ))), by positivity, ?_⟩
  intro ι _ _ Ω _ μ _ φ ψ B n hn hφ hφB hψ hψB h
  rcases n.eq_zero_or_pos with rfl | hn0
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hcV : Fintype.card ι * V ≤ (|α| * V + 1) * n := by
    have h := mul_le_mul_of_nonneg_right (hn.trans (mul_le_mul_of_nonneg_right (le_abs_self α)
      hn'.le)) hV0
    linarith only [h, hn']
  refine (((hasSubexponentialMGF_sub_integral_pi hφ hφB hψ hψB hθ h).mono hcV
    le_rfl).measure_abs_ge_le (mul_nonneg hη.le hn'.le)).trans_eq ?_
  rw [min_mul_of_nonneg _ _ hn'.le]
  congr 4 <;> field_simp

end ProbabilityTheory
