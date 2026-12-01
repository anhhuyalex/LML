/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivDiv
import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaConfinedSteinBound

public import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaNormalizedMarksSecondDerivative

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
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- A weighted uniform mark bound passes through a confined Gaussian replica average.
The dominating spin observable only has to have polynomial growth. -/
theorem mul_abs_integral_integral_pi_tilted_prod_gaussianReal_sqrt_mul_le
    {Ω L : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω)
    [Fintype K] [Fintype L]
    {κ : ℝ} (hκ : 0 < κ)
    {B₀ c₀ : Ω → ℝ} (hB₀ : ∀ ω, 0 ≤ B₀ ω)
    (hmom : ∀ deg : ℕ, Integrable (fun ω => (1 + B₀ ω + c₀ ω) ^ deg) P₀)
    {E₀ : Ω → E → ℝ} (hE₀m : Measurable fun p : Ω × E => E₀ p.1 p.2)
    (hE₀_conf : ∀ ω x, E₀ ω x ≤ B₀ ω * ‖x‖ - κ * ‖x‖ ^ 2)
    (hE₀_low : ∀ ω x, ‖x‖ ≤ 1 → -c₀ ω ≤ E₀ ω x)
    (X : E → K → ℝ) (Y : K → ℝ) (hXm : ∀ k, Measurable fun x => X x k)
    {L_X : ℝ} {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X)
    (c : ℝ) {U : ℝ → ℝ} (hUd : Differentiable ℝ U) (hU₀ : ∀ x, U x ≤ 0)
    {D : ℝ} (hUb : ∀ x, |deriv U x| ≤ D) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    {g : (L → E × ℝ) → ℝ} (hgm : Measurable g) {C : ℝ} {m : ℕ}
    (hgb : ∀ σ, |g σ| ≤ C * ∏ k, (1 + ‖σ k‖) ^ m)
    {ψ : (K → ℝ) → (L → E × ℝ) → ℝ}
    (hψm : Measurable fun p : (K → ℝ) × (L → E × ℝ) => ψ p.1 p.2)
    {s B : ℝ} (hs : 0 ≤ s) (hψ : ∀ w σ, s * |ψ w σ| ≤ B) :
    let S (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c * p.2)
    let τ (ω : Ω) (w : K → ℝ) := Measure.pi fun _ : L =>
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ ω p.1 + U (S w p))
    let γ := Measure.pi fun _ : K => gaussianReal 0 1
    s * |∫ ω, ∫ w, ∫ σ, g σ * ψ w σ ∂τ ω w ∂γ ∂P₀| ≤
      B * ∫ ω, ∫ w, ∫ σ, |g σ| ∂τ ω w ∂γ ∂P₀ := by
  intro S τ γ
  let G (σ : L → E × ℝ) := |g σ|
  let H (w : K → ℝ) (σ : L → E × ℝ) := s * (g σ * ψ w σ)
  have hGm : Measurable G := continuous_abs.measurable.comp hgm
  have hGb (σ : L → E × ℝ) : |G σ| ≤ C * ∏ k, (1 + ‖σ k‖) ^ m := by
    simpa only [G, abs_abs] using hgb σ
  have hPower_integrable (F : (K → ℝ) → (L → E × ℝ) → ℝ)
      (hF : Measurable fun p : (K → ℝ) × (L → E × ℝ) => F p.1 p.2)
      {B : ℝ} (hFb : ∀ w σ, |F w σ| ≤ B * ∏ k, (1 + ‖σ k‖) ^ m) :
      Integrable (fun p : Ω × (K → ℝ) => ∫ σ, F p.2 σ ∂τ p.1 p.2) (P₀.prod γ) :=
    integrable_prod_pi_tilted_prod_gaussianReal_sqrt μ P₀ hκ hB₀ hmom hE₀m
      hE₀_conf hE₀_low X Y hXm hXb c hUd hU₀ hUb hv.1 hv.2 hF hFb
  have hGI : Integrable (fun p : Ω × (K → ℝ) => ∫ σ, G σ ∂τ p.1 p.2) (P₀.prod γ) :=
    hPower_integrable (fun _ => G) (hGm.comp measurable_snd) (fun _ => hGb)
  have hHm : Measurable (fun p : (K → ℝ) × (L → E × ℝ) => H p.1 p.2) :=
    ((hgm.comp measurable_snd).mul hψm).const_mul s
  have hBn : 0 ≤ B :=
    (mul_nonneg hs (abs_nonneg _)).trans (hψ (fun _ => 0) (fun _ => (0, 0)))
  have hdom (w : K → ℝ) (σ : L → E × ℝ) : |H w σ| ≤ B * G σ := by
    dsimp only [H, G]
    rw [abs_mul, abs_of_nonneg hs, abs_mul, mul_left_comm, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hψ w σ) (abs_nonneg _)
  have hHb (w : K → ℝ) (σ : L → E × ℝ) : |H w σ| ≤
      (B * C) * ∏ k, (1 + ‖σ k‖) ^ m :=
    (hdom w σ).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hgb σ) hBn)
  have hHI : Integrable (fun p : Ω × (K → ℝ) => ∫ σ, H p.2 σ ∂τ p.1 p.2) (P₀.prod γ) :=
    hPower_integrable H hHm hHb
  have hGli (ω : Ω) (w : K → ℝ) : Integrable G (τ ω w) := by
    let Xv (x : E) (k : K) := Real.sqrt v * X x k + Real.sqrt (1 - v) * Y k
    let cv := Real.sqrt (1 - v) * c
    have hAt : ∀ k, Measurable fun x => Xv x k := fun k =>
      ((hXm k).const_mul _).add measurable_const
    have hS (p : E × ℝ) : Xv p.1 ⬝ᵥ w + cv * p.2 = S w p := by
      dsimp only [Xv, cv, S, dotProduct]
      simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      ring
    have hEm : Measurable (E₀ ω) := hE₀m.comp (measurable_const.prodMk measurable_id)
    simpa only [τ, hS] using integrable_pi_tilted_prod_gaussianReal_of_poly μ hκ
      (hB₀ ω) hEm (hE₀_conf ω)
      Xv hAt cv hUd hU₀ w G hGm hGb
  have hBound (p : Ω × (K → ℝ)) :
      |∫ σ, H p.2 σ ∂τ p.1 p.2| ≤ B * ∫ σ, G σ ∂τ p.1 p.2 :=
    abs_integral_le_const_mul_integral _ (hGli p.1 p.2) (hdom p.2)
  have hFin : IsFiniteMeasure P₀ :=
    (integrable_const_iff.1
      (by simpa only [pow_zero] using hmom 0 : Integrable (fun _ => (1 : ℝ)) P₀)).resolve_left
      one_ne_zero
  have hdomAvg := abs_integral_le_const_mul_integral (P₀.prod γ) hGI hBound
  rw [integral_prod _ hHI, integral_prod _ hGI] at hdomAvg
  simpa only [H, G, integral_const_mul, abs_mul, abs_of_nonneg hs] using hdomAvg

private theorem mul_abs_mul_sum_sum_le_of_mul_abs_le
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

/-- A weighted bound on the product of marks bounds the second derivative by the unmarked
two-covariance averages. The weight can vanish, and the bound on the marks can depend on their
total order. -/
theorem mul_abs_iteratedDeriv_two_integral_integral_pi_tilted_prod_gaussianReal_sqrt_le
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
    {n : ℕ} (hWd : ∀ j < n + 2 + 2, Differentiable ℝ (iteratedDeriv j W))
    {B : ℝ} (hB : 1 ≤ B) (hQb : ∀ j ≤ n + 2 + 2, ∀ x, |iteratedDeriv j W x / W x| ≤ B)
    (d : R → ℕ) (hd : ∑ i, d i ≤ n)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0 : ℝ) 1)
    {s B_mark B_cov : ℝ} (hs : 0 ≤ s) :
    let S (v : ℝ) (w : K → ℝ) (p : E × ℝ) : ℝ :=
      Real.sqrt v * (X p.1 ⬝ᵥ w) + Real.sqrt (1 - v) * (Y ⬝ᵥ w + c * p.2)
    let ν (v : ℝ) (ω : Ω) (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ ω p.1 + Real.log (W (S v w p)))
    let Q (j : ℕ) (x : ℝ) := iteratedDeriv j W x / W x
    let J {L : Type u} [Fintype L] (g : (L → E) → ℝ) (b : L → ℕ) (v : ℝ) : ℝ :=
      ∫ ω, ∫ w, ∫ σ : L → E × ℝ, g (fun j => (σ j).1) * ∏ j, Q (b j) (S v w (σ j))
        ∂(Measure.pi fun _ : L => ν v ω w)
        ∂(Measure.pi fun _ : K => gaussianReal 0 1) ∂P₀
    let C {L : Type u} [DecidableEq L] (a b : L) (σ : L → E) :=
      X (σ a) ⬝ᵥ X (σ b) - (Y ⬝ᵥ Y + if a = b then c ^ 2 else 0)
    let T := Option (Option R)
    let T' := Option (Option T)
    let F (a b : T) (σ : T → E) := f (σ ∘ some ∘ some) * C a b σ
    let G (a b : T) (i j : T') (σ : T' → E) :=
      F a b (σ ∘ some ∘ some) * C i j σ
    let r := (Fintype.card R : ℝ)
    (∀ (e : T' → ℕ), (∑ i, e i) ≤ n + 2 + 2 → ∀ x : T' → ℝ,
      s * ∏ i, |Q (e i) (x i)| ≤ B_mark) →
    (∀ a b : T, ∀ i j : T', J (fun σ => |G a b i j σ|) (fun _ => 0) v₀ ≤ B_cov) →
    s * |iteratedDeriv 2 (J f d) v₀| ≤
      (r * (2 * r + 1) * ((r + 2) * (2 * (r + 2) + 1))) * (B_mark * B_cov) := by
  intro S ν Q J C T T' F G r hmark hcov
  let coeff {L : Type u} [Fintype L] (a b : Option (Option L)) : ℝ :=
    let nL := (Fintype.card L : ℝ)
    match a, b with
    | some (some _), some (some _) => 1
    | some (some _), some none | some none, some (some _) | some none, some none => -nL
    | none, some none => nL * (nL + 1)
    | _, _ => 0
  let inc {L : Type u} [DecidableEq L] (e : L → ℕ)
      (a b i : Option (Option L)) : ℕ :=
    Option.elim' 0 (Option.elim' 0 e) i + (if i = a then 1 else 0) + (if i = b then 1 else 0)
  have hB_mark : 0 ≤ B_mark :=
    (mul_nonneg hs (Finset.prod_nonneg fun _ _ => abs_nonneg _)).trans
      (hmark (fun _ => 0) (by simp) (fun _ => 0))
  have hd₀ (i : R) : d i ≤ n :=
    (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)).trans hd
  have hderiv :=
    hasDerivAt_deriv_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div
      μ P₀ hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb horth c hW hW₁ hWd hB hQb d hd₀
      hf hfb hv₀
  have hD : iteratedDeriv 2 (J f d) v₀ =
      (1 / 2) * ∑ a : T, ∑ b : T, coeff a b * ((1 / 2) * ∑ i : T', ∑ j : T',
        coeff i j * J (G a b i j) (inc (inc d a b) i j) v₀) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact hderiv.deriv
  let U (y : ℝ) := Real.log (W y)
  have hWd₀ : Differentiable ℝ W := by
    simpa only [iteratedDeriv_zero] using hWd 0 (by omega)
  have hU (y : ℝ) : HasDerivAt U (Q 1 y) y := by
    simpa only [Q, iteratedDeriv_one] using (hWd₀ y).hasDerivAt.log (hW y).ne'
  have hUd : Differentiable ℝ U := fun y => (hU y).differentiableAt
  have hU₀ (y : ℝ) : U y ≤ 0 := Real.log_nonpos (hW y).le (hW₁ y)
  have hUb (y : ℝ) : |deriv U y| ≤ B := by
    rw [(hU y).deriv]
    exact hQb 1 (by omega) y
  have hQ₀ (x : ℝ) : Q 0 x = 1 := by
    simp only [Q, iteratedDeriv_zero, div_self (hW x).ne']
  have hQm (k : ℕ) : Measurable (Q k) :=
    (hWd₀.continuous.measurable.iteratedDeriv k).div hWd₀.continuous.measurable
  have hSum {L : Type u} [Fintype L] [DecidableEq L] (b : L → ℕ)
      (i j : Option (Option L)) : (∑ k, inc b i j k) = (∑ k, b k) + 2 := by
    dsimp only [inc]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Fintype.sum_option]
    simp only [Option.elim'_none, Option.elim'_some, zero_add]
    rw [Fintype.sum_option]
    simp only [Option.elim'_none, Option.elim'_some, zero_add]
  have hOrd (a b : T) (i j : T') : (∑ k, inc (inc d a b) i j k) ≤ n + 2 + 2 := by
    rw [hSum, hSum]
    omega
  have hCovm {L : Type u} [DecidableEq L] (a b : L) : Measurable (C a b) :=
    (Finset.measurable_sum _ fun k _ =>
      ((hXm k).comp (measurable_pi_apply a)).mul
        ((hXm k).comp (measurable_pi_apply b))).sub_const _
  have hPull {L L' : Type u} (e : L → L') :
      Measurable (fun σ : L' → E => σ ∘ e) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (e i)
  have hGm (a b : T) (i j : T') : Measurable (G a b i j) :=
    (((hf.comp (hPull (some ∘ some))).mul (hCovm a b)).comp
      (hPull (some ∘ some))).mul (hCovm i j)
  let D₁ : ℝ := (∑ _ : K, |L_X| ^ 2) + (∑ k, Y k ^ 2) + c ^ 2
  have hD₁ : 0 ≤ D₁ := by
    dsimp only [D₁]
    positivity
  have hC {L : Type u} [Fintype L] [DecidableEq L] (a b : L) (σ : L → E) :
      |C a b σ| ≤ D₁ * ∏ j, (1 + ‖σ j‖) ^ (2 * n_X) :=
    abs_dotProduct_sub_dotProduct_add_le_mul_prod_one_add_norm_pow (Y := Y) hXb
      (s := if a = b then c ^ 2 else 0) (by split <;> simp [sq_nonneg]) a b σ
  have he {L : Type u} : Function.Injective (fun i : L => (some (some i) : Option (Option L))) :=
    (Option.some_injective (Option L)).comp (Option.some_injective L)
  have hFb (a b : T) (σ : T → E) :
      |F a b σ| ≤ |C_f| * D₁ * ∏ j, (1 + ‖σ j‖) ^ (m_f + 2 * n_X) :=
    abs_mul_le_mul_prod_one_add_norm_pow
      (abs_comp_le_prod_of_injective hfb (g := id) (fun _ => le_rfl) he σ) (hC a b σ)
  let γ := Measure.pi fun _ : K => gaussianReal 0 1
  let τ (ω : Ω) (w : K → ℝ) := Measure.pi fun _ : T' => ν v₀ ω w
  let G' (a b : T) (i j : T') (σ : T' → E × ℝ) := G a b i j (fun k => (σ k).1)
  have hGb (a b : T) (i j : T') (σ : T' → E × ℝ) :
      |G' a b i j σ| ≤ |(|C_f| * D₁)| * D₁ *
        ∏ j, (1 + ‖σ j‖) ^ (m_f + 2 * n_X + 2 * n_X) := by
    let x (k : T') := (σ k).1
    have hx : |G a b i j x| ≤ |(|C_f| * D₁)| * D₁ *
        ∏ j, (1 + ‖x j‖) ^ (m_f + 2 * n_X + 2 * n_X) :=
      abs_mul_le_mul_prod_one_add_norm_pow
        (abs_comp_le_prod_of_injective (hFb a b) (g := id) (fun _ => le_rfl) he x) (hC i j x)
    exact hx.trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => by positivity)
      fun k _ => pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le (σ k)) 1) _)
      (mul_nonneg (abs_nonneg _) hD₁))
  have hG'm (a b : T) (i j : T') : Measurable (G' a b i j) :=
    (hGm a b i j).comp (measurable_pi_iff.2 fun k =>
      measurable_fst.comp (measurable_pi_apply k))
  have hXdot : Measurable (fun p : (K → ℝ) × (E × ℝ) => X p.2.1 ⬝ᵥ p.1) :=
    Finset.measurable_sum _ fun k _ =>
      ((hXm k).comp measurable_snd.fst).mul ((measurable_pi_apply k).comp measurable_fst)
  have hwk (k : K) : Measurable (fun p : (K → ℝ) × (E × ℝ) => p.1 k) :=
    (measurable_pi_apply k).comp measurable_fst
  have hYdot : Measurable (fun p : (K → ℝ) × (E × ℝ) => Y ⬝ᵥ p.1) :=
    Finset.measurable_sum _ fun k _ =>
      (hwk k).const_mul (Y k)
  have hSm : Measurable (fun p : (K → ℝ) × (E × ℝ) => S v₀ p.1 p.2) :=
    (hXdot.const_mul _).add ((hYdot.add (measurable_snd.snd.const_mul c)).const_mul _)
  clear_value Q inc G
  have hTerm (a b : T) (i j : T') :
      s * |J (G a b i j) (inc (inc d a b) i j) v₀| ≤ B_mark * B_cov := by
    let e := inc (inc d a b) i j
    let ψ (w : K → ℝ) (σ : T' → E × ℝ) := ∏ k, Q (e k) (S v₀ w (σ k))
    have hEval (k : T') :
        Measurable (fun p : (K → ℝ) × (T' → E × ℝ) => (p.1, p.2 k)) :=
      measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
    have hMark (k : T') :
        Measurable (fun p : (K → ℝ) × (T' → E × ℝ) => Q (e k) (S v₀ p.1 (p.2 k))) := by
      change Measurable (Q (e k) ∘ (fun p : (K → ℝ) × (E × ℝ) => S v₀ p.1 p.2) ∘
        (fun p : (K → ℝ) × (T' → E × ℝ) => (p.1, p.2 k)))
      exact (hQm (e k)).comp (hSm.comp (hEval k))
    have hψm : Measurable (fun p : (K → ℝ) × (T' → E × ℝ) => ψ p.1 p.2) :=
      Finset.measurable_prod _ fun k _ => hMark k
    have hψ (w : K → ℝ) (σ : T' → E × ℝ) : s * |ψ w σ| ≤ B_mark := by
      dsimp only [ψ]
      rw [Finset.abs_prod]
      exact hmark e (hOrd a b i j) (fun k => S v₀ w (σ k))
    have hBound := mul_abs_integral_integral_pi_tilted_prod_gaussianReal_sqrt_mul_le μ P₀
      hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb c hUd hU₀ hUb
      (Ioo_subset_Icc_self hv₀) (hG'm a b i j) (hGb a b i j) hψm hs hψ
    have hLeq : (∫ ω, ∫ w, ∫ σ : T' → E × ℝ, |G' a b i j σ| ∂τ ω w ∂γ ∂P₀) =
        J (fun σ => |G a b i j σ|) (fun _ => 0) v₀ := by
      dsimp only [J]
      simp only [hQ₀, Finset.prod_const_one, mul_one]
      rfl
    change s * |J (G a b i j) e v₀| ≤
      B_mark * (∫ ω, ∫ w, ∫ σ, |G' a b i j σ| ∂τ ω w ∂γ ∂P₀) at hBound
    rw [hLeq] at hBound
    exact hBound.trans (mul_le_mul_of_nonneg_left (hcov a b i j) hB_mark)
  have hCoeff {L : Type u} [Fintype L] :
      (1 / 2 : ℝ) * (∑ a : Option (Option L), ∑ b, |coeff a b|) =
        (Fintype.card L : ℝ) * (2 * (Fintype.card L : ℝ) + 1) := by
    have hr : 0 ≤ (Fintype.card L : ℝ) := Nat.cast_nonneg _
    simp only [Fintype.sum_option, coeff, abs_zero, abs_one, abs_neg, abs_of_nonneg hr,
      abs_of_nonneg (mul_nonneg hr (by linarith : 0 ≤ (Fintype.card L : ℝ) + 1)),
      Finset.sum_const_zero, zero_add, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [hD]
  clear_value J
  let Yterm (a b : T) (i j : T') := J (G a b i j) (inc (inc d a b) i j) v₀
  let C₁ := (1 / 2 : ℝ) * (∑ a : T, ∑ b : T, |coeff a b|)
  let C₂ := (1 / 2 : ℝ) * (∑ i : T', ∑ j : T', |coeff i j|)
  change s * |(1 / 2) * ∑ a : T, ∑ b : T, coeff a b * ((1 / 2) * ∑ i : T', ∑ j : T',
    coeff i j * Yterm a b i j)| ≤ _
  let D (a b : T) := (1 / 2) * ∑ i : T', ∑ j : T', coeff i j * Yterm a b i j
  have hval₁ (a b : T) : s * |D a b| ≤ C₂ * (B_mark * B_cov) :=
    mul_abs_mul_sum_sum_le_of_mul_abs_le coeff (Yterm a b) hs (by norm_num) (hTerm a b)
  have hval₂ : s * |(1 / 2) * ∑ a : T, ∑ b : T, coeff a b * D a b| ≤
      C₁ * (C₂ * (B_mark * B_cov)) :=
    mul_abs_mul_sum_sum_le_of_mul_abs_le coeff D hs (by norm_num) hval₁
  have hC₁ : C₁ = r * (2 * r + 1) := hCoeff (L := R)
  have hC₂ : C₂ = (r + 2) * (2 * (r + 2) + 1) := by
    have heq : (Fintype.card T : ℝ) = r + 2 := by
      simp only [T, Fintype.card_option, Nat.cast_add, Nat.cast_one, r]
      ring
    dsimp only [C₂]
    rw [hCoeff (L := T), heq]
  rw [hC₁, hC₂, ← mul_assoc] at hval₂
  exact hval₂

end MeasureTheory
