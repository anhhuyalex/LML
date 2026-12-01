/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaConfinedSteinBound
import Mathlib.Analysis.Calculus.FDeriv.Extend

public import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaNormalizedMarksSecondDerivative

/-!
# The right derivative of a Gaussian Gibbs path with normalized marks

At time zero the interior derivative formula extends continuously when its marks are
continuous through the highest order used in that formula.
-/

@[expose] public section

open ProbabilityTheory Set Filter
open scoped Topology

namespace MeasureTheory

universe u

variable {E K : Type*} {R : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


/-- The normalized marked replica average has a right derivative at zero. Its value
is the same finite sum as on the interior, evaluated at zero. -/
theorem hasDerivWithinAt_zero_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div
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
    (hWtop : Continuous (iteratedDeriv (n + 2) W)) :
    let S (v : ℝ) (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c * p.2)
    let ν (v : ℝ) (ω : Ω) (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ ω p.1 + Real.log (W (S v w p)))
    let Q (j : ℕ) (x : ℝ) := iteratedDeriv j W x / W x
    let J {L : Type u} [Fintype L] (g : (L → E) → ℝ) (b : L → ℕ) (v : ℝ) : ℝ :=
      ∫ ω, ∫ w, ∫ σ : L → E × ℝ, g (fun j => (σ j).1) * ∏ j, Q (b j) (S v w (σ j))
        ∂(Measure.pi fun _ : L => ν v ω w)
        ∂(Measure.pi fun _ : K => gaussianReal 0 1) ∂P₀
    let T := Option (Option R)
    let nR := (Fintype.card R : ℝ)
    let coeff (a b : T) : ℝ :=
      match a, b with
      | some (some _), some (some _) => 1
      | some (some _), some none | some none, some (some _) | some none, some none => -nR
      | none, some none => nR * (nR + 1)
      | _, _ => 0
    let C (a b : T) (σ : T → E) :=
      X (σ a) ⬝ᵥ X (σ b) - (Y ⬝ᵥ Y + if a = b then c ^ 2 else 0)
    let δ (a b i : T) := Option.elim' 0 (Option.elim' 0 d) i +
      (if i = a then 1 else 0) + (if i = b then 1 else 0)
    let D (v : ℝ) := (1 / 2) * ∑ a : T, ∑ b : T, coeff a b *
      J (fun σ => f (σ ∘ some ∘ some) * C a b σ) (δ a b) v
    HasDerivWithinAt (J f d) (D 0) (Ici 0) 0 ∧
      Tendsto (deriv (J f d)) (𝓝[>] 0) (𝓝 (D 0)) := by
  intro S ν Q J T nR coeff C δ D
  have hDerivative (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) : HasDerivAt (J f d) (D v) v :=
    hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div_sum μ P₀
      hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb horth c hW hW₁ hWd hB hQb d hd hf hfb hv
  have hW₀d : Differentiable ℝ W := by simpa only [iteratedDeriv_zero] using hWd 0 (by omega)
  let U (x : ℝ) := Real.log (W x)
  have hUd (x : ℝ) : HasDerivAt U (Q 1 x) x := by
    simpa only [Q, iteratedDeriv_one] using (hW₀d x).hasDerivAt.log (hW x).ne'
  have hUb (x : ℝ) : |deriv U x| ≤ B := by
    rw [(hUd x).deriv]
    exact hQb 1 (by omega) x
  have hQc (j : ℕ) (hj : j ≤ n + 2) : Continuous (Q j) := by
    have hnum : Continuous (iteratedDeriv j W) := by
      rcases hj.eq_or_lt with rfl | hlt
      · exact hWtop
      · exact (hWd j hlt).continuous
    exact hnum.div hW₀d.continuous (fun x => (hW x).ne')
  have hJ {L : Type u} [Fintype L] {F : (L → E) → ℝ}
      (hFm : Measurable F) {B_F : ℝ} {m_F : ℕ}
      (hFb : ∀ σ, |F σ| ≤ B_F * ∏ i, (1 + ‖σ i‖) ^ m_F) (e : L → ℕ)
      (he : ∀ j, e j ≤ n + 2) : ContinuousOn (J F e) (Icc 0 1) :=
    continuousOn_integral_integral_pi_tilted_prod_gaussianReal_sqrt μ P₀ hκ hB₀ hmom
      hE₀m hE₀_conf hE₀_low X Y hXm hXb c (fun x => (hUd x).differentiableAt)
      (fun x => Real.log_nonpos (hW x).le (hW₁ x)) hUb
      (fun j => Q (e j)) (fun j => hQc (e j) (he j)) (fun j => hQb (e j) (he j)) hFm hFb
  have hJcont : ContinuousOn (J f d) (Icc 0 1) :=
    hJ hf hfb d (fun j => (hd j).trans (by omega))
  let F (a b : T) (σ : T → E) := f (σ ∘ some ∘ some) * C a b σ
  have hFm (a b : T) : Measurable (F a b) :=
    (hf.comp (measurable_pi_iff.2 fun i => measurable_pi_apply (some (some i)))).mul
      ((Finset.measurable_sum _ fun k _ =>
        ((hXm k).comp (measurable_pi_apply a)).mul
          ((hXm k).comp (measurable_pi_apply b))).sub_const _)
  let B_C : ℝ := (∑ _ : K, |L_X| ^ 2) + (∑ k, Y k ^ 2) + c ^ 2
  have hC (a b : T) (σ : T → E) : |C a b σ| ≤ B_C * ∏ j, (1 + ‖σ j‖) ^ (2 * n_X) :=
    abs_dotProduct_sub_dotProduct_add_le_mul_prod_one_add_norm_pow (Y := Y) hXb
      (s := if a = b then c ^ 2 else 0) (by split <;> simp [sq_nonneg]) a b σ
  have he : Function.Injective (fun i : R => (some (some i) : T)) :=
    (Option.some_injective (Option R)).comp (Option.some_injective R)
  have hFb (a b : T) (σ : T → E) :
      |F a b σ| ≤ |C_f| * B_C * ∏ j, (1 + ‖σ j‖) ^ (m_f + 2 * n_X) :=
    abs_mul_le_mul_prod_one_add_norm_pow
      (abs_comp_le_prod_of_injective hfb (g := id) (fun _ => le_rfl) he σ) (hC a b σ)
  have hδ (a b i : T) : δ a b i ≤ n + 2 := by
    have hi : Option.elim' 0 (Option.elim' 0 d) i ≤ n := by
      rcases i with _ | (_ | i)
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact hd _
    dsimp only [δ]
    split <;> split <;> omega
  have hD : ContinuousOn D (Icc 0 1) := by
    refine ContinuousOn.const_mul ?_ _
    refine continuousOn_finsetSum _ fun a _ => continuousOn_finsetSum _ fun b _ => ?_
    exact (hJ (hFm a b) (hFb a b) (δ a b) (hδ a b)).const_mul (coeff a b)
  have hr : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have heq : deriv (J f d) =ᶠ[𝓝[>] (0 : ℝ)] D := by
    filter_upwards [hr] with v hv using (hDerivative v hv).deriv
  have hfilt : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 0 :=
    nhdsWithin_le_iff.2 (mem_of_superset hr Ioo_subset_Icc_self)
  have hlim : Tendsto (deriv (J f d)) (𝓝[>] 0) (𝓝 (D 0)) :=
    (((hD 0 (by simp)).tendsto).mono_left hfilt).congr' heq.symm
  refine ⟨hasDerivWithinAt_Ici_of_tendsto_deriv ?_ ?_ hr hlim, hlim⟩
  · exact fun v hv => (hDerivative v hv).differentiableAt.differentiableWithinAt
  · exact (hJcont 0 (by simp)).mono Ioo_subset_Icc_self

end MeasureTheory
