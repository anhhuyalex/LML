/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivDiv
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedSteinBound

import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaNormalizedMarksSecondDerivative
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaNormalizedMarks
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowth
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedSteinCoord

/-!
# Weighted bounds for second derivatives of marked Gaussian Gibbs paths

Remove the marks from each differentiated term using a bound on their weighted product.
The remaining integral contains the absolute value of the spin observable times two
covariance factors.
-/

@[expose] public section

open ProbabilityTheory Set
namespace MeasureTheory

universe u

variable {E K : Type*} {R : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
  {E₀ : Ω → E → ℝ} (X : E → K → ℝ) (Y : K → ℝ) (c : ℝ) {W : ℝ → ℝ}

/-- The argument of the mark at the path parameter `v`, for the shared field `w` and the pair `p`
of a spin and its private field. -/
local notation "S[" v ", " w ", " p "]" =>
  Real.sqrt v * (X (Prod.fst p) ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c * Prod.snd p)

/-- The law of the shared field. -/
local notation "γ₀" => Measure.pi fun _ : K => gaussianReal 0 1

/-- The Gibbs law of the replicas for the energy `E₀ ω + U S`. -/
local notation "τ[" U ", " v ", " ω ", " w "]" => Measure.pi fun _ =>
  Measure.tilted (μ.prod (gaussianReal 0 1)) fun p => E₀ ω (Prod.fst p) + U S[v, w, p]

/-- The normalized derivative of order `j` of the weight `W`. -/
local notation "Q[" j ", " x "]" => iteratedDeriv j W x / W x

/-- The average of the observable `g` with marks of the orders `b` at the path parameter `v`. -/
local notation "J[" g ", " b ", " v "]" => ∫ ω, ∫ w, ∫ σ : _ → E × ℝ,
  g (fun j => Prod.fst (σ j)) * ∏ j, Q[b j, S[v, w, σ j]]
    ∂(Measure.pi fun _ => Measure.tilted (μ.prod (gaussianReal 0 1)) fun p =>
      E₀ ω (Prod.fst p) + Real.log (W S[v, w, p])) ∂γ₀ ∂P₀

/-- The covariance factor of the replicas `a` and `b`. -/
local notation "C[" a ", " b ", " σ "]" =>
  X (σ a) ⬝ᵥ X (σ b) - (Y ⬝ᵥ Y + ite (a = b) (c ^ 2) 0)

/-- A weighted uniform mark bound passes through a confined Gaussian replica average.
The dominating spin observable only has to have polynomial growth. -/
theorem mul_abs_integral_integral_pi_tilted_prod_gaussianReal_sqrt_mul_le
    {L : Type*} [Fintype K] [Fintype L]
    {κ : ℝ} (hκ : 0 < κ)
    {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
    (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
    (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
    (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
    (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    {U : ℝ → ℝ} (hUd : Differentiable ℝ U) (hU₀ : ∀ x, U x ≤ 0)
    {D : ℝ} (hUb : ∀ x, |deriv U x| ≤ D) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    {g : (L → E × ℝ) → ℝ} (hgm : Measurable g) {C : ℝ} {m : ℕ}
    (hgb : ∀ σ, |g σ| ≤ C * ∏ k, (1 + ‖σ k‖) ^ m)
    {ψ : (K → ℝ) → (L → E × ℝ) → ℝ}
    (hψm : Measurable fun p : (K → ℝ) × (L → E × ℝ) => ψ p.1 p.2)
    {s B : ℝ} (hs : 0 ≤ s) (hψ : ∀ w σ, s * |ψ w σ| ≤ B) :
    s * |∫ ω, ∫ w, ∫ σ, g σ * ψ w σ ∂τ[U, v, ω, w] ∂γ₀ ∂P₀| ≤
      B * ∫ ω, ∫ w, ∫ σ, |g σ| ∂τ[U, v, ω, w] ∂γ₀ ∂P₀ := by
  let G (σ : L → E × ℝ) := |g σ|
  let H (w : K → ℝ) (σ : L → E × ℝ) := s * (g σ * ψ w σ)
  have hGm : Measurable G := continuous_abs.measurable.comp hgm
  have hGb (σ : L → E × ℝ) : |G σ| ≤ C * ∏ k, (1 + ‖σ k‖) ^ m := by
    simpa only [G, abs_abs] using hgb σ
  have hPower_integrable (F : (K → ℝ) → (L → E × ℝ) → ℝ)
      (hF : Measurable fun p : (K → ℝ) × (L → E × ℝ) => F p.1 p.2)
      {B : ℝ} (hFb : ∀ w σ, |F w σ| ≤ B * ∏ k, (1 + ‖σ k‖) ^ m) :
      Integrable (fun p : Ω × (K → ℝ) => ∫ σ, F p.2 σ ∂τ[U, v, p.1, p.2]) (P₀.prod γ₀) :=
    integrable_prod_pi_tilted_prod_gaussianReal_sqrt μ P₀ hκ hB₀ hmom hE₀m
      hE₀_conf hE₀_low X Y hXm hXb c hUd hU₀ hUb hv.1 hv.2 hF hFb
  have hGI : Integrable (fun p : Ω × (K → ℝ) => ∫ σ, G σ ∂τ[U, v, p.1, p.2]) (P₀.prod γ₀) :=
    hPower_integrable (fun _ => G) (hGm.comp measurable_snd) (fun _ => hGb)
  have hHm : Measurable (fun p : (K → ℝ) × (L → E × ℝ) => H p.1 p.2) :=
    ((hgm.comp measurable_snd).mul hψm).const_mul s
  have hBn : 0 ≤ B :=
    (mul_nonneg hs (abs_nonneg _)).trans (hψ (fun _ => 0) (fun _ => (0, 0)))
  have hdom (w : K → ℝ) (σ : L → E × ℝ) : |H w σ| ≤ B * G σ := by
    dsimp only [H, G]
    rw [abs_mul, abs_of_nonneg hs, abs_mul]
    linear_combination |g σ| * hψ w σ
  have hHb (w : K → ℝ) (σ : L → E × ℝ) : |H w σ| ≤
      (B * C) * ∏ k, (1 + ‖σ k‖) ^ m :=
    (hdom w σ).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hgb σ) hBn)
  have hHI : Integrable (fun p : Ω × (K → ℝ) => ∫ σ, H p.2 σ ∂τ[U, v, p.1, p.2]) (P₀.prod γ₀) :=
    hPower_integrable H hHm hHb
  have hGli (ω : Ω) (w : K → ℝ) : Integrable G τ[U, v, ω, w] := by
    let Xv (x : E) (k : K) := Real.sqrt v * X x k + Real.sqrt (1 - v) * Y k
    let cv := Real.sqrt (1 - v) * c
    have hAt : ∀ k, Measurable fun x => Xv x k := fun k =>
      ((hXm k).const_mul _).add measurable_const
    have hS (p : E × ℝ) : Xv p.1 ⬝ᵥ w + cv * p.2 = S[v, w, p] := by
      dsimp only [Xv, cv, dotProduct]
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    have hEm : Measurable (E₀ ω) := hE₀m.comp (measurable_const.prodMk measurable_id)
    simpa only [hS] using integrable_pi_tilted_prod_gaussianReal_of_poly μ hκ
      (hB₀ ω) hEm (hE₀_conf ω)
      Xv hAt cv hUd hU₀ w G hGm hGb
  have hBound (p : Ω × (K → ℝ)) :
      |∫ σ, H p.2 σ ∂τ[U, v, p.1, p.2]| ≤ B * ∫ σ, G σ ∂τ[U, v, p.1, p.2] :=
    abs_integral_le_const_mul_integral _ (hGli p.1 p.2) (ae_of_all _ (hdom p.2))
  have hFin : IsFiniteMeasure P₀ :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).1
      (by simpa only [pow_zero] using hmom 0 : Integrable (fun _ => (1 : ℝ)) P₀)
  have hdomAvg := abs_integral_le_const_mul_integral (P₀.prod γ₀) hGI (ae_of_all _ hBound)
  rw [integral_prod _ hHI, integral_prod _ hGI] at hdomAvg
  simpa only [H, G, integral_const_mul, abs_mul, abs_of_nonneg hs] using hdomAvg

/-- A double sum with coefficients `c` and a nonnegative factor `z` is at most the sum of the
absolute coefficients times a common bound of the terms. The weight `s` is carried along. -/
theorem mul_abs_mul_sum_sum_le_of_mul_abs_le
    {L L' : Type*} [Fintype L] [Fintype L'] (c f : L → L' → ℝ) {s B z : ℝ}
    (hs : 0 ≤ s) (hz : 0 ≤ z) (h : ∀ i j, s * |f i j| ≤ B) :
    s * |z * ∑ i, ∑ j, c i j * f i j| ≤
      (z * ∑ i, ∑ j, |c i j|) * B := by
  rw [abs_mul, abs_of_nonneg hz, mul_left_comm s, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hz
  simp_rw [Finset.sum_mul]
  calc
    _ ≤ s * ∑ i, ∑ j, |c i j| * |f i j| := by
      apply mul_le_mul_of_nonneg_left _ hs
      exact Finset.abs_sum_le_sum_of_abs_le _ (fun i _ =>
        Finset.abs_sum_le_sum_of_abs_le _ (fun j _ => (abs_mul _ _).le))
    _ ≤ _ := by
      simp_rw [Finset.mul_sum, mul_left_comm s]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)

/-- Half the sum of the absolute coefficients is `r (2 r + 1)` for `r` original replicas. -/
theorem half_mul_sum_sum_abs_replicaPairCoeff (L : Type*) [Fintype L] :
    (1 / 2 : ℝ) * (∑ a : Option (Option L), ∑ b, |replicaPairCoeff L a b|) =
      (Fintype.card L : ℝ) * (2 * (Fintype.card L : ℝ) + 1) := by
  rw [sum_sum_abs_replicaPairCoeff]
  ring

/-- The same value for two more replicas. -/
private theorem half_mul_sum_sum_abs_replicaPairCoeff_option (L : Type*) [Fintype L] :
    (1 / 2 : ℝ) * (∑ a : Option (Option (Option (Option L))), ∑ b,
        |replicaPairCoeff (Option (Option L)) a b|) =
      ((Fintype.card L : ℝ) + 2) * (2 * ((Fintype.card L : ℝ) + 2) + 1) := by
  rw [half_mul_sum_sum_abs_replicaPairCoeff]
  simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one]
  ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A product of marks is jointly measurable in the shared field and the replicas. -/
private theorem measurable_prod_iteratedDeriv_div_sqrt {L : Type*} [Fintype K] [Fintype L]
    (hXm : ∀ k, Measurable fun x => X x k) (hW : Continuous W) (e : L → ℕ) (v : ℝ) :
    Measurable fun p : (K → ℝ) × (L → E × ℝ) => ∏ k, Q[e k, S[v, p.1, p.2 k]] := by
  refine Finset.measurable_prod _ fun k _ => ?_
  have hσ : Measurable fun p : (K → ℝ) × (L → E × ℝ) => p.2 k :=
    (measurable_pi_apply k).comp measurable_snd
  have hS : Measurable fun p : (K → ℝ) × (L → E × ℝ) => S[v, p.1, p.2 k] :=
    ((Measurable.dotProduct (measurable_pi_iff.2 fun i => (hXm i).comp hσ.fst)
      measurable_fst).const_mul _).add (((Measurable.dotProduct measurable_const
        measurable_fst).add (hσ.snd.const_mul c)).const_mul _)
  exact ((hW.measurable.iteratedDeriv (e k)).div hW.measurable).comp hS

/-- A weighted bound on the product of marks bounds the second derivative by the unmarked
two-covariance averages. The weight can vanish, and the bound on the marks can depend on their
total order. -/
theorem mul_abs_iteratedDeriv_two_integral_integral_pi_tilted_prod_gaussianReal_sqrt_le
    [Fintype K] [Fintype R] [DecidableEq R]
    {κ : ℝ} (hκ : 0 < κ)
    {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
    (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
    (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
    (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
    (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (horth : ∀ x, X x ⬝ᵥ Y = 0)
    (hW : ∀ x, 0 < W x) (hW₁ : ∀ x, W x ≤ 1)
    {n : ℕ} (hWd : ∀ j < n + 2 + 2, Differentiable ℝ (iteratedDeriv j W))
    {B : ℝ} (hB : 1 ≤ B) (hQb : ∀ j ≤ n + 2 + 2, ∀ x, |iteratedDeriv j W x / W x| ≤ B)
    (d : R → ℕ) (hd : ∑ i, d i ≤ n)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1)
    {s B_mark B_cov : ℝ} (hs : 0 ≤ s)
    (hmark : ∀ e : Option (Option (Option (Option R))) → ℕ, ∑ i, e i ≤ n + 2 + 2 →
      ∀ x : Option (Option (Option (Option R))) → ℝ, s * ∏ i, |Q[e i, x i]| ≤ B_mark)
    (hcov : ∀ (a b : Option (Option R)) (i j : Option (Option (Option (Option R)))),
      J[fun σ => |f ((σ ∘ some ∘ some) ∘ some ∘ some) * C[a, b, σ ∘ some ∘ some] * C[i, j, σ]|,
        fun _ => 0, v₀] ≤ B_cov) :
    s * |iteratedDeriv 2 (fun v => J[f, d, v]) v₀| ≤
      ((Fintype.card R : ℝ) * (2 * (Fintype.card R : ℝ) + 1) *
        (((Fintype.card R : ℝ) + 2) * (2 * ((Fintype.card R : ℝ) + 2) + 1))) *
        (B_mark * B_cov) := by
  have hderiv :=
    hasDerivAt_deriv_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div
      μ P₀ hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb horth c hW hW₁ hWd hB hQb d
      (fun i => (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)).trans hd)
      hf hfb hv₀
  have hB_mark : 0 ≤ B_mark :=
    (mul_nonneg hs (Finset.prod_nonneg fun _ _ => abs_nonneg _)).trans
      (hmark (fun _ => 0) (by simp) (fun _ => 0))
  have hWd₀ : Differentiable ℝ W := by simpa only [iteratedDeriv_zero] using hWd 0 (by omega)
  have hlogW (y : ℝ) : HasDerivAt (fun y => Real.log (W y)) Q[1, y] y := by
    simpa only [iteratedDeriv_one] using (hWd₀ y).hasDerivAt.log (hW y).ne'
  have hinj (L : Type u) : Function.Injective fun i : L => (some (some i) : Option (Option L)) :=
    (Option.some_injective (Option L)).comp (Option.some_injective L)
  have hTerm (a b : Option (Option R)) (i j : Option (Option (Option (Option R))))
      (e : Option (Option (Option (Option R))) → ℕ) (he : ∑ k, e k ≤ n + 2 + 2) :
      s * |J[fun σ => f ((σ ∘ some ∘ some) ∘ some ∘ some) * C[a, b, σ ∘ some ∘ some] *
        C[i, j, σ], e, v₀]| ≤ B_mark * B_cov := by
    obtain ⟨hGm, _, _, hGb⟩ := measurable_and_exists_abs_comp_mul_dotProduct_sub_mul_le hXm hXb hf
      hfb (hinj R) (hinj (Option (Option R))) a b i j (Y ⬝ᵥ Y + if a = b then c ^ 2 else 0)
      (Y ⬝ᵥ Y + if i = j then c ^ 2 else 0)
    refine (mul_abs_integral_integral_pi_tilted_prod_gaussianReal_sqrt_mul_le μ P₀ X Y c hκ hB₀
      hmom hE₀m hE₀_conf hE₀_low hXm hXb (fun y => (hlogW y).differentiableAt)
      (fun y => Real.log_nonpos (hW y).le (hW₁ y))
      (fun y => (congrArg abs (hlogW y).deriv).trans_le (hQb 1 (by omega) y))
      (Ioo_subset_Icc_self hv₀) (hGm.comp (measurable_pi_iff.2 fun k =>
        measurable_fst.comp (measurable_pi_apply k)))
      (abs_comp_le_prod_of_injective hGb norm_fst_le Function.injective_id)
      (measurable_prod_iteratedDeriv_div_sqrt X Y c hXm hWd₀.continuous e v₀) hs
      fun w σ => ?_).trans
      (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (hcov a b i j)) hB_mark)
    · rw [Finset.abs_prod]
      exact hmark e he fun k => S[v₀, w, σ k]
    · simp only [iteratedDeriv_zero, div_self (hW _).ne', Finset.prod_const_one, mul_one]
      rfl
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv.deriv]
  refine (mul_abs_mul_sum_sum_le_of_mul_abs_le (replicaPairCoeff R) _ hs (by norm_num) fun a b =>
    mul_abs_mul_sum_sum_le_of_mul_abs_le (replicaPairCoeff (Option (Option R))) _ hs
      (by norm_num) fun i j => hTerm a b i j _ ?_).trans_eq (by
        rw [half_mul_sum_sum_abs_replicaPairCoeff, half_mul_sum_sum_abs_replicaPairCoeff_option]
        ring)
  rw [sum_elim'_add_ite_add_ite, sum_elim'_add_ite_add_ite]
  omega

end MeasureTheory
