/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivDiv

import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedStein
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Real
import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowth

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

section PairData

variable {E K R T : Type*} [Fintype K]

/-- The coefficient of the pair `(a, b)` in the derivative of a normalized marked average,
on the replicas `R` padded with two fresh ones. -/
def replicaPairCoeff (R : Type*) [Fintype R] : Option (Option R) → Option (Option R) → ℝ
  | some (some _), some (some _) => 1
  | some (some _), some none | some none, some (some _) | some none, some none =>
      -(Fintype.card R : ℝ)
  | none, some none => (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1)
  | _, _ => 0

/-- The absolute coefficients add up to `2 r (2 r + 1)` for `r` original replicas. -/
theorem sum_sum_abs_replicaPairCoeff (R : Type*) [Fintype R] :
    ∑ a, ∑ b, |replicaPairCoeff R a b| =
      2 * ((Fintype.card R : ℝ) * (2 * (Fintype.card R : ℝ) + 1)) := by
  have hr : 0 ≤ (Fintype.card R : ℝ) := Nat.cast_nonneg _
  simp only [Fintype.sum_option, replicaPairCoeff, abs_zero, abs_one, abs_neg, abs_of_nonneg hr,
    abs_of_nonneg (mul_nonneg hr (by linarith : 0 ≤ (Fintype.card R : ℝ) + 1)),
    Finset.sum_const_zero, zero_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- **The pair sum in six groups.** The sum over all pairs with the coefficients
`replicaPairCoeff`: equal and distinct original replicas, one fresh replica on the right, twice, or
on the left, and two fresh replicas. -/
theorem sum_sum_replicaPairCoeff_mul {R : Type*} [Fintype R] [DecidableEq R]
    (G : Option (Option R) → Option (Option R) → ℝ) :
    ∑ a, ∑ b, replicaPairCoeff R a b * G a b =
      (∑ i : R, G (some (some i)) (some (some i))) +
        (∑ i : R, ∑ j ∈ Finset.univ.erase i, G (some (some i)) (some (some j))) -
        (Fintype.card R : ℝ) * (∑ i : R, G (some (some i)) (some none)) -
        (Fintype.card R : ℝ) * G (some none) (some none) -
        (Fintype.card R : ℝ) * (∑ j : R, G (some none) (some (some j))) +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) * G none (some none) := by
  simp only [Fintype.sum_option, replicaPairCoeff, zero_mul, one_mul, Finset.sum_const_zero,
    Finset.sum_add_distrib, ← Finset.mul_sum, neg_mul, Finset.sum_neg_distrib,
    fun i : R => (Finset.add_sum_erase _ (fun j => G (some (some i)) (some (some j)))
      (Finset.mem_univ i)).symm]
  ring

/-- Padding with two fresh replicas of order zero and raising two orders by one keeps every
order at most `n + 2`. -/
theorem elim'_add_ite_add_ite_le [DecidableEq R] {n : ℕ} {d : R → ℕ} (hd : ∀ i, d i ≤ n)
    (a b i : Option (Option R)) :
    Option.elim' 0 (Option.elim' 0 d) i + (if i = a then 1 else 0) +
      (if i = b then 1 else 0) ≤ n + 2 := by
  have hi : Option.elim' 0 (Option.elim' 0 d) i ≤ n := by
    rcases i with _ | (_ | i)
    exacts [Nat.zero_le _, Nat.zero_le _, hd _]
  split <;> split <;> omega

/-- Padding with two fresh replicas of order zero and raising two orders by one raises the total
order by two. -/
theorem sum_elim'_add_ite_add_ite [Fintype R] [DecidableEq R] (d : R → ℕ)
    (a b : Option (Option R)) :
    ∑ i, (Option.elim' 0 (Option.elim' 0 d) i + (if i = a then 1 else 0) +
      (if i = b then 1 else 0)) = (∑ i, d i) + 2 := by
  simp [Finset.sum_add_distrib, Fintype.sum_option, add_assoc]

/-- Reading an observable on some replicas and multiplying by a centered covariance of two
replicas preserves measurability. -/
theorem measurable_comp_mul_dotProduct_sub [MeasurableSpace E] {𝕜 : Type*} [Ring 𝕜]
    [MeasurableSpace 𝕜] [MeasurableAdd₂ 𝕜] [MeasurableMul₂ 𝕜] [MeasurableSub 𝕜] {X : E → K → 𝕜}
    (hXm : ∀ k, Measurable fun x => X x k) {f : (R → E) → 𝕜} (hf : Measurable f)
    (e : R → T) (a b : T) (s : 𝕜) :
    Measurable fun σ : T → E => f (σ ∘ e) * (X (σ a) ⬝ᵥ X (σ b) - s) :=
  (hf.comp (measurable_pi_iff.2 fun i => measurable_pi_apply (e i))).mul
    ((Finset.measurable_sum _ fun k _ => ((hXm k).comp (measurable_pi_apply a)).mul
      ((hXm k).comp (measurable_pi_apply b))).sub_const _)

/-- A shifted difference of two dot products has polynomial growth in the replica spins.
The shift can be chosen separately for each pair of replicas. -/
theorem abs_dotProduct_sub_dotProduct_add_le_mul_prod_one_add_norm_pow
    {L : Type*} [Fintype L] [NormedAddCommGroup E] {X : E → K → ℝ} {Y : K → ℝ} {A : ℝ} {m : ℕ}
    (hX : ∀ k x, |X x k| ≤ A * (1 + ‖x‖) ^ m)
    {s B : ℝ} (hs : |s| ≤ B) (a b : L) (σ : L → E) :
    |X (σ a) ⬝ᵥ X (σ b) - (Y ⬝ᵥ Y + s)| ≤
      ((∑ _ : K, |A| ^ 2) + (∑ k, Y k ^ 2) + B) * ∏ j, (1 + ‖σ j‖) ^ (2 * m) := by
  let P := ∏ j, (1 + ‖σ j‖) ^ (2 * m)
  let D := (∑ _ : K, |A| ^ 2) + ∑ k, Y k ^ 2
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hp : (1 + ‖σ a‖) ^ m * (1 + ‖σ b‖) ^ m ≤ P := by
    dsimp only [P]
    rw [two_mul]
    simp only [pow_add, Finset.prod_mul_distrib]
    exact mul_le_mul (one_add_norm_pow_le_prod σ m a) (one_add_norm_pow_le_prod σ m b)
      (by positivity) (by positivity)
  have hP : 1 ≤ P :=
    Finset.one_le_prod₀ fun j _ => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hv : |X (σ a) ⬝ᵥ X (σ b) - Y ⬝ᵥ Y| ≤
      D * ((1 + ‖σ a‖) ^ m * (1 + ‖σ b‖) ^ m) := by
    simpa only [D, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, mul_assoc] using
      abs_dotProduct_sub_dotProduct_le_of_abs_le_pow (Y := Y) hX 0 (σ a) (σ b)
  rw [← sub_sub]
  exact (abs_sub _ _).trans ((add_le_add (hv.trans (mul_le_mul_of_nonneg_left hp hD))
    (hs.trans (le_mul_of_one_le_right ((abs_nonneg s).trans hs) hP))).trans_eq
    (add_mul D B P).symm)

/-- The observable of the differentiated average keeps polynomial growth when it is multiplied
by a shifted covariance of two replicas. -/
theorem abs_comp_mul_dotProduct_sub_le [NormedAddCommGroup E] [Fintype R] [Fintype T]
    {X : E → K → ℝ} {Y : K → ℝ} {A : ℝ} {n : ℕ} (hX : ∀ k x, |X x k| ≤ A * (1 + ‖x‖) ^ n)
    {f : (R → E) → ℝ} {C : ℝ} {m : ℕ} (hf : ∀ σ, |f σ| ≤ C * ∏ r, (1 + ‖σ r‖) ^ m)
    {e : R → T} (he : Function.Injective e) {s B : ℝ} (hs : |s| ≤ B) (a b : T) (σ : T → E) :
    |f (σ ∘ e) * (X (σ a) ⬝ᵥ X (σ b) - (Y ⬝ᵥ Y + s))| ≤
      |C| * ((∑ _ : K, |A| ^ 2) + (∑ k, Y k ^ 2) + B) * ∏ j, (1 + ‖σ j‖) ^ (m + 2 * n) :=
  abs_mul_le_mul_prod_one_add_norm_pow
    (abs_comp_le_prod_of_injective hf (g := id) (fun _ => le_rfl) he σ)
    (abs_dotProduct_sub_dotProduct_add_le_mul_prod_one_add_norm_pow (Y := Y) hX hs a b σ)

/-- An observable of the replicas `R`, multiplied by a centered covariance of two replicas of
`L ⊇ R` and by one of two replicas of `T ⊇ L`, is measurable and has polynomial growth. These are
the observables of the second derivative of a replica average. -/
theorem measurable_and_exists_abs_comp_mul_dotProduct_sub_mul_le [NormedAddCommGroup E]
    [MeasurableSpace E] {L : Type*} [Fintype R] [Finite L] [Fintype T] {X : E → K → ℝ}
    (hXm : ∀ k, Measurable fun x => X x k) {A : ℝ} {n : ℕ}
    (hX : ∀ k x, |X x k| ≤ A * (1 + ‖x‖) ^ n) {f : (R → E) → ℝ} (hf : Measurable f) {C : ℝ}
    {m : ℕ} (hfb : ∀ σ, |f σ| ≤ C * ∏ r, (1 + ‖σ r‖) ^ m) {e₁ : R → L}
    (he₁ : Function.Injective e₁) {e₂ : L → T} (he₂ : Function.Injective e₂) (a b : L) (i j : T)
    (s₁ s₂ : ℝ) :
    Measurable (fun σ : T → E => f ((σ ∘ e₂) ∘ e₁) * (X (σ (e₂ a)) ⬝ᵥ X (σ (e₂ b)) - s₁) *
        (X (σ i) ⬝ᵥ X (σ j) - s₂)) ∧
      ∃ (C' : ℝ) (m' : ℕ), ∀ σ : T → E, |f ((σ ∘ e₂) ∘ e₁) *
        (X (σ (e₂ a)) ⬝ᵥ X (σ (e₂ b)) - s₁) * (X (σ i) ⬝ᵥ X (σ j) - s₂)| ≤
          C' * ∏ l, (1 + ‖σ l‖) ^ m' := by
  have := Fintype.ofFinite L
  have h := abs_comp_mul_dotProduct_sub_le (Y := 0) hX (abs_comp_mul_dotProduct_sub_le (Y := 0)
    hX hfb he₁ (le_refl |s₁|) a b) he₂ (le_refl |s₂|) i j
  simp only [zero_dotProduct, zero_add] at h
  exact ⟨measurable_comp_mul_dotProduct_sub hXm (measurable_comp_mul_dotProduct_sub hXm hf e₁ a b
    s₁) e₂ i j s₂, _, _, h⟩

end PairData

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
  have hW₁d : Differentiable ℝ (deriv W) := iteratedDeriv_one (f := W) ▸ hWd 1 (by omega)
  obtain ⟨hU, hU', hU₁, hU₂, hU₂b⟩ := deriv_log_eq_iteratedDeriv_div_self (v := U)
    (fun _ => rfl) (fun x => (hW x).ne') hW₀d hW₁d hB (hQb 1 (by omega)) (hQb 2 (by omega))
  replace hU₁ : deriv U = Q 1 := hU₁
  replace hU₂ (x : ℝ) : deriv (deriv U) x + deriv U x ^ 2 = Q 2 x := hU₂ x
  have hψ (r : R) :=
    differentiable_and_abs_deriv_le_iteratedDeriv_div_self (fun x => (hW x).ne') hW₀d hW₁d
      (hWd (d r) (by have := hd r; omega)) (hWd (d r + 1) (by have := hd r; omega)) hB
      (fun i hi => hQb i (by have := hd r; omega))
  obtain ⟨-, -, -, -, -, -, h⟩ :=
    hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt μ P₀ hκ hB₀ hmom hE₀m
      hE₀_conf hE₀_low X Y hXm hXb horth c (u := U) hU hU'
      (fun x => Real.log_nonpos (hW x).le (hW₁ x)) (fun x =>
        (congrArg abs (congrFun hU₁ x)).trans_le (hQb 1 (by omega) x)) hU₂b
      (fun r => Q (d r)) (fun r => (hψ r).1) (fun r => (hψ r).2.1)
      (fun r => (hψ r).2.2.1) (fun r => (hψ r).2.2.2.1) (fun r => (hψ r).2.2.2.2)
      hf hfb hv₀
  have hcorr (r : R) (x : ℝ) :
      deriv (Q (d r)) x + Q (d r) x * deriv U x = Q (d r + 1) x ∧
        deriv (deriv (Q (d r))) x + 2 * deriv (Q (d r)) x * deriv U x +
          Q (d r) x * deriv (deriv U) x + Q (d r) x * deriv U x ^ 2 = Q (d r + 2) x :=
    deriv_iteratedDeriv_div_self_add_mul_deriv_log (fun x => (hW x).ne') hW₀d hW₁d
      (hWd (d r) (by have := hd r; omega)) (hWd (d r + 1) (by have := hd r; omega)) x
  have hcongr {L : Type u} [Fintype L] {F F' : (K → ℝ) → (L → E × ℝ) → ℝ}
      (hF : ∀ w σ, F w σ = F' w σ) :
      (∫ ω, ∫ w, ∫ σ, F w σ ∂(Measure.pi fun _ : L => ν v₀ ω w)
        ∂(Measure.pi fun _ : K => gaussianReal 0 1) ∂P₀) =
      ∫ ω, ∫ w, ∫ σ, F' w σ ∂(Measure.pi fun _ : L => ν v₀ ω w)
        ∂(Measure.pi fun _ : K => gaussianReal 0 1) ∂P₀ := by simp only [hF]
  have hone (g : R → E × ℝ) (w : K → ℝ) (i : R) (k : ℕ) := prod_add_ite_eq_mul_prod_erase
    (fun j r => Q j (S v₀ w (g r))) d i k
  refine h.congr_deriv (congrArg ((1 / 2 : ℝ) * ·) ?_)
  simp_rw [fun r x => (hcorr r x).2, fun r x => (hcorr r x).1, hU₂, hU₁]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => hcongr fun w σ => ?_)
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hcongr fun w σ => ?_))
    (congrArg _ (Finset.sum_congr rfl fun i _ => hcongr fun w σ => ?_)))
    (congrArg _ (hcongr fun w σ => ?_)))
    (congrArg _ (Finset.sum_congr rfl fun j _ => hcongr fun w σ => ?_)))
    (congrArg _ (hcongr fun w σ => ?_))
  · rw [hone]
  · rw [prod_add_ite_add_ite_eq_mul_prod_erase_erase (fun k r => Q k (S v₀ w (σ r))) d
      (Finset.ne_of_mem_erase hj)]
  all_goals
    simp only [Fintype.prod_option, Option.elim'_none, Option.elim'_some, hone]
    dsimp only [S, C_diag, C_off, Function.comp_apply]
    ac_rfl

end MeasureTheory
