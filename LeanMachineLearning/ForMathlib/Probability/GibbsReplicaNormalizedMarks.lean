/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivDiv

public import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaConfinedStein

/-!
# Gaussian path derivatives with normalized replica marks

The confined Gaussian path derivative raises the total order of the normalized marks by two
in every term. A fresh replica has order one for a mixed term and order two for a diagonal term.
-/

@[expose] public section

open ProbabilityTheory Set

private theorem prod_add_ite_eq_mul_prod_erase {R M : Type*} [Fintype R] [DecidableEq R]
    [CommMonoid M] (Q : ℕ → R → M) (d : R → ℕ) (i : R) (k : ℕ) :
    (∏ r, Q (d r + if r = i then k else 0) r) =
      Q (d i + k) i * ∏ r ∈ Finset.univ.erase i, Q (d r) r := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ite_eq_left rfl]
  congr 1
  exact Finset.prod_congr rfl fun r hr => by
    rw [ite_eq_right ((Finset.mem_erase.1 hr).1), add_zero]

private theorem prod_add_ite_add_ite_eq_mul_prod_erase_erase
    {R M : Type*} [Fintype R] [DecidableEq R] [CommMonoid M]
    (Q : ℕ → R → M) (d : R → ℕ) {i j : R} (hji : j ≠ i) :
    (∏ r, Q (d r + (if r = i then 1 else 0) + if r = j then 1 else 0) r) =
      Q (d i + 1) i * Q (d j + 1) j *
        ∏ r ∈ (Finset.univ.erase i).erase j, Q (d r) r := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)]
  simp only [ite_eq_right hji, ite_eq_right hji.symm, add_zero, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun r hr => by
    rw [ite_eq_right ((Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1),
      ite_eq_right ((Finset.mem_erase.1 hr).1), add_zero, add_zero]

namespace MeasureTheory

universe u

variable {E K : Type*} {R : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Differentiate the confined Gaussian path with normalized derivative marks. Each group
raises the total mark order by two, including on newly introduced replicas. -/
theorem hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    [Fintype K] [Fintype R] [DecidableEq R]
    {κ : ℝ} (hκ : 0 < κ)
    {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
    (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
    {E₀ : Ω → E → ℝ} (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
    (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (horth : ∀ x, X x ⬝ᵥ Y = 0)
    (c : ℝ) {W : ℝ → ℝ} (hW : ∀ x, 0 < W x) (hW₁ : ∀ x, W x ≤ 1)
    {n : ℕ} (hWd : ∀ j < n + 2, Differentiable ℝ (iteratedDeriv j W))
    {B : ℝ} (hB : 1 ≤ B) (hQb : ∀ j ≤ n + 2, ∀ x, |iteratedDeriv j W x / W x| ≤ B)
    (d : R → ℕ) (hd : ∀ i, d i ≤ n)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1) :
    let S (v : ℝ) (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c * p.2)
    let ν (v : ℝ) (ω : Ω) (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ ω p.1 + Real.log (W (S v w p)))
    let Q (j : ℕ) (x : ℝ) := iteratedDeriv j W x / W x
    let J {L : Type u} [Fintype L] (g : (L → E) → ℝ) (b : L → ℕ) (v : ℝ) : ℝ :=
      ∫ ω, ∫ w, ∫ σ : L → E × ℝ, g (fun j => (σ j).1) * ∏ j, Q (b j) (S v w (σ j))
        ∂(Measure.pi fun _ : L => ν v ω w)
        ∂(Measure.pi fun _ : K => gaussianReal 0 1) ∂P₀
    let C_diag (x : E) := X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c ^ 2)
    let C_off (x y : E) := X x ⬝ᵥ X y - Y ⬝ᵥ Y
    HasDerivAt (J f d)
      ((1 / 2) * (
        (∑ i : R, J (fun σ => f σ * C_diag (σ i))
          (fun r => d r + if r = i then 2 else 0) v₀) +
        (∑ i : R, ∑ j ∈ Finset.univ.erase i, J (fun σ => f σ * C_off (σ i) (σ j))
          (fun r => d r + (if r = i then 1 else 0) + if r = j then 1 else 0) v₀) -
        (Fintype.card R : ℝ) * ∑ i : R,
          J (fun σ => f (σ ∘ some) * C_off (σ (some i)) (σ none))
            (Option.elim' 1 (fun r => d r + if r = i then 1 else 0)) v₀ -
        (Fintype.card R : ℝ) *
          J (fun σ => f (σ ∘ some) * C_diag (σ none)) (Option.elim' 2 d) v₀ -
        (Fintype.card R : ℝ) * ∑ j : R,
          J (fun σ => f (σ ∘ some) * C_off (σ none) (σ (some j)))
            (Option.elim' 1 (fun r => d r + if r = j then 1 else 0)) v₀ +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
          J (fun σ => f (σ ∘ some ∘ some) * C_off (σ none) (σ (some none)))
            (Option.elim' 1 (Option.elim' 1 d)) v₀)) v₀ := by
  intro S ν Q J C_diag C_off
  let U (x : ℝ) := Real.log (W x)
  have hW₀d : Differentiable ℝ W := by simpa only [iteratedDeriv_zero] using hWd 0 (by omega)
  have hW₁d : Differentiable ℝ (deriv W) := by
    simpa only [iteratedDeriv_one] using hWd 1 (by omega)
  have hUd (x : ℝ) : HasDerivAt U (Q 1 x) x := by
    simpa only [Q, iteratedDeriv_one] using ((hW₀d x).hasDerivAt.log (hW x).ne')
  have hU₁ : deriv U = Q 1 := funext fun x => (hUd x).deriv
  have hQ₁d (x : ℝ) : HasDerivAt (Q 1) (Q 2 x - Q 1 x ^ 2) x := by
    simpa only [Q, iteratedDeriv_one, pow_two] using
      hasDerivAt_iteratedDeriv_div_self (j := 1) (hW x).ne' (hW₀d x)
        (by simpa only [iteratedDeriv_one] using hW₁d x)
  have hU₂ (x : ℝ) : deriv (deriv U) x + deriv U x ^ 2 = Q 2 x := by
    rw [hU₁, (hQ₁d x).deriv, sub_add_cancel]
  have hU₂b (x : ℝ) : |deriv (deriv U) x| ≤ 2 * B ^ 2 := by
    rw [hU₁, (hQ₁d x).deriv]
    refine (abs_sub _ _).trans ?_
    rw [abs_pow]
    have hB₀ : 0 ≤ B := zero_le_one.trans hB
    have h₁ : |Q 1 x| ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hQb 1 (by omega) x) 2
    nlinarith [hQb 2 (by omega) x, mul_le_mul_of_nonneg_left hB hB₀]
  have hψ (r : R) :=
    differentiable_and_abs_deriv_le_iteratedDeriv_div_self (fun x => (hW x).ne') hW₀d hW₁d
      (hWd (d r) (by have := hd r; omega)) (hWd (d r + 1) (by have := hd r; omega)) hB
      (fun i hi => hQb i (by have := hd r; omega))
  obtain ⟨-, -, -, -, -, -, h⟩ :=
    hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt μ P₀ hκ hB₀ hmom hE₀m
      hE₀_conf hE₀_low X Y hXm hXb horth c (u := U)
      (fun x => (hUd x).differentiableAt)
      (hU₁.symm ▸ fun x => (hQ₁d x).differentiableAt)
      (fun x => Real.log_nonpos (hW x).le (hW₁ x))
      (fun x => by
        rw [hU₁]
        exact hQb 1 (by omega) x) hU₂b
      (fun r => Q (d r)) (fun r => (hψ r).1) (fun r => (hψ r).2.1)
      (fun r => (hψ r).2.2.1) (fun r => (hψ r).2.2.2.1) (fun r => (hψ r).2.2.2.2)
      hf hfb hv₀
  have hcorr (r : R) (x : ℝ) :
      deriv (Q (d r)) x + Q (d r) x * deriv U x = Q (d r + 1) x ∧
        deriv (deriv (Q (d r))) x + 2 * deriv (Q (d r)) x * deriv U x +
          Q (d r) x * deriv (deriv U) x + Q (d r) x * deriv U x ^ 2 = Q (d r + 2) x :=
    deriv_iteratedDeriv_div_self_add_mul_deriv_log (fun x => (hW x).ne') hW₀d hW₁d
      (hWd (d r) (by have := hd r; omega)) (hWd (d r + 1) (by have := hd r; omega)) x
  refine h.congr_deriv ?_
  dsimp only [J]
  simp_rw [fun r x => (hcorr r x).2, fun r x => (hcorr r x).1, hU₂, hU₁]
  apply congrArg ((1 / 2 : ℝ) * ·)
  let nR := (Fintype.card R : ℝ)
  refine congrArg₂ (· + ·) ?_ (congrArg ((nR * (nR + 1)) * ·) ?twoNew)
  refine congrArg₂ (· - ·) ?_ (congrArg (nR * ·) ?offNewLeft)
  refine congrArg₂ (· - ·) ?_ (congrArg (nR * ·) ?diagNew)
  refine congrArg₂ (· - ·) ?_ (congrArg (nR * ·) ?offNewRight)
  refine congrArg₂ (· + ·) ?diag ?off
  case' diag =>
    refine Finset.sum_congr rfl fun i _ => ?_
  case' off =>
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  case' offNewRight =>
    refine Finset.sum_congr rfl fun i _ => ?_
  case' offNewLeft =>
    refine Finset.sum_congr rfl fun i _ => ?_
  all_goals
    apply integral_congr_ae
    refine ae_of_all _ fun ω => ?_
    apply integral_congr_ae
    refine ae_of_all _ fun w => ?_
    apply integral_congr_ae
    refine ae_of_all _ fun σ => ?_
    dsimp only [Function.comp_apply]
  case diag =>
    rw [prod_add_ite_eq_mul_prod_erase (fun j r => Q j (S v₀ w (σ r))) d i 2]
  case off =>
    rw [prod_add_ite_add_ite_eq_mul_prod_erase_erase
      (fun k r => Q k (S v₀ w (σ r))) d (Finset.mem_erase.1 hj).1]
  case offNewRight =>
    rw [Fintype.prod_option]
    simp only [Option.elim'_none, Option.elim'_some]
    rw [prod_add_ite_eq_mul_prod_erase (fun j r => Q j (S v₀ w (σ (some r)))) d i 1]
    dsimp only [S, C_off, Function.comp_apply]
    ac_rfl
  case diagNew =>
    rw [Fintype.prod_option]
    simp only [Option.elim'_none, Option.elim'_some]
    dsimp only [S, C_diag, Function.comp_apply]
    ac_rfl
  case offNewLeft =>
    rw [Fintype.prod_option]
    simp only [Option.elim'_none, Option.elim'_some]
    rw [prod_add_ite_eq_mul_prod_erase (fun j r => Q j (S v₀ w (σ (some r)))) d i 1]
    dsimp only [S, C_off, Function.comp_apply]
    ac_rfl
  case twoNew =>
    rw [Fintype.prod_option, Fintype.prod_option]
    simp only [Option.elim'_none, Option.elim'_some]
    dsimp only [S, C_off, Function.comp_apply]
    ac_rfl

end MeasureTheory
