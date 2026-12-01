/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivDiv

public import LeanMachineLearning.ForMathlib.Probability.GibbsReplicaNormalizedMarks

/-!
# Second derivatives of marked Gaussian Gibbs paths

Reindex the six groups of the normalized-mark derivative as one sum over the original replicas
and two fresh replicas. Applying the same formula to that sum gives a second covariance factor
and two more field derivatives in every summand.
-/

@[expose] public section

open ProbabilityTheory Set

namespace MeasureTheory

universe u

variable {E K : Type*} {R : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]


/-- A fresh probability replica with a unit mark leaves a product-mark average unchanged. -/
private theorem integral_pi_prod_option {L A : Type*} [Fintype L] [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] {G : ℕ → A → ℝ}
    (hG₀ : ∀ x, G 0 x = 1) (b : L → ℕ) {F : (L → A) → ℝ}
    (hF : AEStronglyMeasurable (fun σ : L → A => F σ * ∏ i, G (b i) (σ i))
      (Measure.pi fun _ => ν)) :
    (∫ σ : Option L → A, F (σ ∘ some) *
        ∏ i, G (Option.elim' 0 b i) (σ i) ∂Measure.pi (fun _ => ν)) =
      ∫ σ : L → A, F σ * ∏ i, G (b i) (σ i) ∂Measure.pi (fun _ => ν) := by
  let g (σ : L → A) := F σ * ∏ i, G (b i) (σ i)
  rw [← integral_pi_comp_injective ν (Option.some_injective L) g hF]
  simp only [g, Fintype.prod_option, Option.elim'_none, Option.elim'_some, hG₀, one_mul]
  rfl

/-- Pad the exact normalized-mark derivative to a single replica space. The same formula can be
applied again to each term of the sum, with two more fresh replicas. -/
theorem hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div_sum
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
    HasDerivAt (J f d)
      ((1 / 2) * ∑ a : T, ∑ b : T, coeff a b *
        J (fun σ => f (σ ∘ some ∘ some) * C a b σ) (δ a b) v₀) v₀ := by
  intro S ν Q J T nR coeff C δ
  have h := hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div
    μ P₀ hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb horth c hW hW₁ hWd hB hQb d hd hf hfb hv₀
  have hWm : Measurable W :=
    (by simpa only [iteratedDeriv_zero] using hWd 0 (by omega) :
      Differentiable ℝ W).continuous.measurable
  have hSm (w : K → ℝ) : Measurable (S v₀ w) :=
    ((Finset.measurable_sum _ fun k _ => ((hXm k).comp measurable_fst).mul_const (w k))
      |>.const_mul _).add
      ((measurable_const.add (measurable_snd.const_mul c)).const_mul _)
  have hpad {L : Type u} [Fintype L] {F : (L → E) → ℝ} (hFm : Measurable F) (b : L → ℕ) :
      J (fun σ => F (σ ∘ some)) (Option.elim' 0 b) v₀ = J F b v₀ := by
    refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun w => ?_))
    have hprob : IsProbabilityMeasure (ν v₀ ω w) :=
      isProbabilityMeasure_tilted_prod_gaussianReal_of_confining μ hκ
        (hE₀m.comp (measurable_const.prodMk measurable_id)) (hE₀_conf ω)
        (Real.measurable_log.comp hWm) (fun x => Real.log_nonpos (hW x).le (hW₁ x)) (hSm w)
    let M (j : ℕ) (p : E × ℝ) := Q j (S v₀ w p)
    let FM (σ : L → E × ℝ) := F (fun i => (σ i).1)
    have hM (j : ℕ) : Measurable (M j) := ((hWm.iteratedDeriv j).div hWm).comp (hSm w)
    have hM₀ (p : E × ℝ) : M 0 p = 1 := by
      dsimp only [M, Q]
      rw [iteratedDeriv_zero, div_self (hW _).ne']
    have hFM : Measurable FM :=
      hFm.comp (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i))
    have hG : Measurable (fun σ : L → E × ℝ => FM σ * ∏ i, M (b i) (σ i)) :=
      hFM.mul (Finset.measurable_prod _ fun i _ => (hM (b i)).comp (measurable_pi_apply i))
    have hp := @integral_pi_prod_option L (E × ℝ) _ _ (ν v₀ ω w) hprob M hM₀ b FM
      hG.aestronglyMeasurable
    dsimp only [M, FM] at hp
    exact hp
  let C_diag (x : E) := X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c ^ 2)
  let C_off (x y : E) := X x ⬝ᵥ X y - Y ⬝ᵥ Y
  change HasDerivAt (J f d)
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
            (Option.elim' 1 (Option.elim' 1 d)) v₀)) v₀ at h
  clear_value J
  let C' {L : Type u} [DecidableEq L] (a b : L) (σ : L → E) :=
    X (σ a) ⬝ᵥ X (σ b) - (Y ⬝ᵥ Y + if a = b then c ^ 2 else 0)
  have hFm {L : Type u} [DecidableEq L] (e : R → L) (a b : L) :
      Measurable (fun σ : L → E => f (σ ∘ e) * C' a b σ) :=
    (hf.comp (measurable_pi_iff.2 fun i => measurable_pi_apply (e i))).mul
      ((Finset.measurable_sum _ fun k _ =>
        ((hXm k).comp (measurable_pi_apply a)).mul
          ((hXm k).comp (measurable_pi_apply b))).sub_const _)
  let G (a b : T) := J (fun σ => f (σ ∘ some ∘ some) * C a b σ) (δ a b) v₀
  let ss (i : R) : T := some (some i)
  let a : T := some none
  let b : T := none
  have hss (i j : R) : ss i = ss j ↔ i = j :=
    ((Option.some_injective (Option R)).comp (Option.some_injective R)).eq_iff
  have hsa (i : R) : ss i ≠ a := fun h =>
    Option.some_ne_none i (Option.some.inj h)
  have hsb (i : R) : ss i ≠ b := Option.some_ne_none (some i)
  have hOld (i j : R) :
      G (ss i) (ss j) = J (fun σ => f σ * C' i j σ)
        (fun k => d k + (if k = i then 1 else 0) + (if k = j then 1 else 0)) v₀ := by
    let m (k : R) := d k + (if k = i then 1 else 0) + (if k = j then 1 else 0)
    let F (σ : T → E) := f (σ ∘ some ∘ some) * C (ss i) (ss j) σ
    let F' (σ : Option R → E) := f (σ ∘ some) * C' (some i) (some j) σ
    let F'' (σ : R → E) := f σ * C' i j σ
    have hFm' : Measurable F' := hFm (L := Option R) some (some i) (some j)
    have hFm'' : Measurable F'' := hFm id i j
    have h₁ := hpad hFm' (Option.elim' 0 m)
    have h₂ := hpad hFm'' m
    have hfEq : F = fun σ => F' (σ ∘ some) := by
      funext σ
      simp only [F, F', C, C', hss, Option.some.injEq, ss, Function.comp_apply, Function.comp_assoc]
    have hmEq : δ (ss i) (ss j) = Option.elim' 0 (Option.elim' 0 m) := by
      funext k
      rcases k with _ | (_ | k)
      · rfl
      · rfl
      · change d k + (if ss k = ss i then 1 else 0) + (if ss k = ss j then 1 else 0) = m k
        simp only [hss, m]
    calc
      G (ss i) (ss j) = J (fun σ => F' (σ ∘ some)) (Option.elim' 0 (Option.elim' 0 m)) v₀ :=
        congrArg₂ (fun (g : (T → E) → ℝ) (k : T → ℕ) => J g k v₀) hfEq hmEq
      _ = J F' (Option.elim' 0 m) v₀ := h₁
      _ = J F'' m v₀ := by
        have hF : F' = fun σ => F'' (σ ∘ some) := by
          funext σ
          simp only [F', F'', C', Option.some.injEq, Function.comp_apply]
        rw [hF]
        exact h₂
  have hOne (i : R) :
      G (ss i) a = J (fun σ => f (σ ∘ some) * C' (some i) none σ)
        (Option.elim' 1 (fun k => d k + if k = i then 1 else 0)) v₀ ∧
      G a (ss i) = J (fun σ => f (σ ∘ some) * C' none (some i) σ)
        (Option.elim' 1 (fun k => d k + if k = i then 1 else 0)) v₀ := by
    let m := Option.elim' 1 (fun k => d k + if k = i then 1 else 0)
    have hm (x y : T) (hm' : δ x y = Option.elim' 0 m) : J (L := T)
        (fun σ => f (σ ∘ some ∘ some) * C x y σ) (δ x y) v₀ =
        J (fun σ => f (σ ∘ some ∘ some) * C x y σ) (Option.elim' 0 m) v₀ :=
      congrArg (fun k : T → ℕ => J (fun σ => f (σ ∘ some ∘ some) * C x y σ) k v₀) hm'
    constructor
    · have hb : δ (ss i) a = Option.elim' 0 m := by
        funext k
        rcases k with _ | (_ | k)
        · rfl
        · rfl
        · change d k + (if ss k = ss i then 1 else 0) + (if ss k = a then 1 else 0) =
            d k + (if k = i then 1 else 0)
          simp only [hss, ite_eq_right (hsa k), add_zero]
      exact (hm (ss i) a hb).trans (hpad (hFm some (some i) none) m)
    · have hb : δ a (ss i) = Option.elim' 0 m := by
        funext k
        rcases k with _ | (_ | k)
        · rfl
        · rfl
        · change d k + (if ss k = a then 1 else 0) + (if ss k = ss i then 1 else 0) =
            d k + (if k = i then 1 else 0)
          simp only [hss, ite_eq_right (hsa k), add_zero]
      exact (hm a (ss i) hb).trans (hpad (hFm some none (some i)) m)
  have hDiag : G a a = J (fun σ => f (σ ∘ some) * C' none none σ) (Option.elim' 2 d) v₀ := by
    have hb : δ a a = Option.elim' 0 (Option.elim' 2 d) := by
      funext k
      rcases k with _ | (_ | k)
      · rfl
      · rfl
      · change d k + (if ss k = a then 1 else 0) + (if ss k = a then 1 else 0) = d k
        simp only [ite_eq_right (hsa k), add_zero]
    have hp := hpad (hFm some none none) (Option.elim' 2 d)
    exact (congrArg (fun k : T → ℕ => J (fun σ => f (σ ∘ some ∘ some) * C a a σ) k v₀) hb).trans hp
  have hTwo : G b a = J (fun σ => f (σ ∘ some ∘ some) * C' b a σ)
      (Option.elim' 1 (Option.elim' 1 d)) v₀ := by
    apply congrArg (fun k : T → ℕ => J (fun σ => f (σ ∘ some ∘ some) * C b a σ) k v₀)
    funext k
    rcases k with _ | (_ | k)
    · rfl
    · rfl
    · change d k + (if ss k = b then 1 else 0) + (if ss k = a then 1 else 0) = d k
      simp only [ite_eq_right (hsa k), ite_eq_right (hsb k), add_zero]
  have hsum : (∑ i : T, ∑ j : T, coeff i j * G i j) =
      (∑ i : R, ∑ j : R, G (ss i) (ss j)) -
        nR * (∑ i : R, G (ss i) a) - nR * G a a -
        nR * (∑ j : R, G a (ss j)) + nR * (nR + 1) * G b a := by
    simp only [T, Fintype.sum_option, coeff, ss, a, b, zero_mul, one_mul, Finset.sum_const_zero,
      Finset.sum_add_distrib, ← Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
    ring
  have hOldSum : (∑ i : R, ∑ j : R, G (ss i) (ss j)) =
      (∑ i : R, J (fun σ => f σ * (X (σ i) ⬝ᵥ X (σ i) - (Y ⬝ᵥ Y + c ^ 2)))
        (fun k => d k + if k = i then 2 else 0) v₀) +
      (∑ i : R, ∑ j ∈ Finset.univ.erase i,
        J (fun σ => f σ * (X (σ i) ⬝ᵥ X (σ j) - Y ⬝ᵥ Y))
          (fun k => d k + (if k = i then 1 else 0) + if k = j then 1 else 0) v₀) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ (fun j => G (ss i) (ss j)) (Finset.mem_univ i)]
    apply congrArg₂ (· + ·)
    · rw [hOld]
      refine congrArg₂ (fun (F : (R → E) → ℝ) (b : R → ℕ) => J F b v₀) ?_ ?_
      · funext σ
        simp only [C', ite_true]
      · funext k
        by_cases hki : k = i <;> simp [hki, add_assoc]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [hOld]
      simp only [C', ite_eq_right (Finset.mem_erase.1 hj).1.symm, add_zero]
  refine h.congr_deriv (congrArg ((1 / 2 : ℝ) * ·) ?_)
  change _ = ∑ i : T, ∑ j : T, coeff i j * G i j
  rw [hsum, hOldSum, hDiag, hTwo]
  simp_rw [fun i => (hOne i).1, fun i => (hOne i).2]
  have hn (i : R) : (none : Option R) ≠ some i := (Option.some_ne_none i).symm
  have hba : b ≠ a := (Option.some_ne_none (none : Option R)).symm
  simp only [C', C_diag, C_off, nR, ite_eq_right hba,
    Option.some_ne_none, hn, ite_true, ite_false, add_zero]
  rfl

/-- A shifted difference of two dot products has polynomial growth in the replica spins.
The shift can be chosen separately for each pair of replicas. -/
theorem abs_dotProduct_sub_dotProduct_add_le_mul_prod_one_add_norm_pow
    {K L E : Type*} [Fintype K] [Fintype L] [NormedAddCommGroup E]
    {X : E → K → ℝ} {Y : K → ℝ} {A : ℝ} {m : ℕ}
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

/-- Differentiate the normalized replica average twice, using four fresh replica slots. -/
theorem hasDerivAt_deriv_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div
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
    let coeff {L : Type u} [Fintype L] (a b : Option (Option L)) : ℝ :=
      let nL := (Fintype.card L : ℝ)
      match a, b with
      | some (some _), some (some _) => 1
      | some (some _), some none | some none, some (some _) | some none, some none => -nL
      | none, some none => nL * (nL + 1)
      | _, _ => 0
    let C {L : Type u} [DecidableEq L] (a b : L) (σ : L → E) :=
      X (σ a) ⬝ᵥ X (σ b) - (Y ⬝ᵥ Y + if a = b then c ^ 2 else 0)
    let inc {L : Type u} [DecidableEq L] (e : L → ℕ)
        (a b i : Option (Option L)) : ℕ :=
      Option.elim' 0 (Option.elim' 0 e) i + (if i = a then 1 else 0) + (if i = b then 1 else 0)
    let T := Option (Option R)
    let T' := Option (Option T)
    let F (a b : T) (σ : T → E) := f (σ ∘ some ∘ some) * C a b σ
    HasDerivAt (deriv (J f d))
      ((1 / 2) * ∑ a : T, ∑ b : T, coeff a b * ((1 / 2) * ∑ i : T', ∑ j : T',
        coeff i j * J (fun σ => F a b (σ ∘ some ∘ some) * C i j σ) (inc (inc d a b) i j) v₀))
      v₀ := by
  intro S ν Q J coeff C inc T T' F
  have hFm (a b : T) : Measurable (F a b) :=
    (hf.comp (measurable_pi_iff.2 fun i => measurable_pi_apply (some (some i)))).mul
      ((Finset.measurable_sum _ fun k _ =>
        ((hXm k).comp (measurable_pi_apply a)).mul
          ((hXm k).comp (measurable_pi_apply b))).sub_const _)
  let D₁ : ℝ := (∑ _ : K, |L_X| ^ 2) + (∑ k, Y k ^ 2) + c ^ 2
  have hC (a b : T) (σ : T → E) : |C a b σ| ≤ D₁ * ∏ j, (1 + ‖σ j‖) ^ (2 * n_X) :=
    abs_dotProduct_sub_dotProduct_add_le_mul_prod_one_add_norm_pow (Y := Y) hXb
      (s := if a = b then c ^ 2 else 0) (by split <;> simp [sq_nonneg]) a b σ
  have he : Function.Injective (fun i : R => (some (some i) : T)) :=
    (Option.some_injective (Option R)).comp (Option.some_injective R)
  have hFb (a b : T) (σ : T → E) :
      |F a b σ| ≤ |C_f| * D₁ * ∏ j, (1 + ‖σ j‖) ^ (m_f + 2 * n_X) :=
    abs_mul_le_mul_prod_one_add_norm_pow
      (abs_comp_le_prod_of_injective hfb (g := id) (fun _ => le_rfl) he σ) (hC a b σ)
  have hInc (a b i : T) : inc d a b i ≤ n + 2 := by
    have hi : Option.elim' 0 (Option.elim' 0 d) i ≤ n := by
      rcases i with _ | (_ | i)
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact hd _
    dsimp only [inc]
    split <;> split <;> omega
  let D (v : ℝ) :=
    (1 / 2) * ∑ a : T, ∑ b : T, coeff a b * J (F a b) (inc d a b) v
  let D₂ (a b : T) :=
    (1 / 2) * ∑ i : T', ∑ j : T', coeff i j *
      J (fun σ => F a b (σ ∘ some ∘ some) * C i j σ) (inc (inc d a b) i j) v₀
  have hD₂ (a b : T) : HasDerivAt (J (F a b) (inc d a b)) (D₂ a b) v₀ :=
    hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div_sum μ P₀
      hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb horth c hW hW₁ hWd hB hQb
      (inc d a b) (hInc a b) (hFm a b) (hFb a b) hv₀
  have hD₂' : HasDerivAt D ((1 / 2) * ∑ a : T, ∑ b : T, coeff a b * D₂ a b) v₀ := by
    have hSum :
        HasDerivAt (fun v => ∑ a : T, ∑ b : T, coeff a b * J (F a b) (inc d a b) v)
          (∑ a : T, ∑ b : T, coeff a b * D₂ a b) v₀ := by
      refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
      exact (hD₂ a b).const_mul (coeff a b)
    exact hSum.const_mul (1 / 2)
  refine hD₂'.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hv₀.1 hv₀.2] with v hv
  have h₁ : ∀ j < n + 2, Differentiable ℝ (iteratedDeriv j W) :=
    fun j hj => hWd j (by omega)
  have h₂ : ∀ j ≤ n + 2, ∀ x, |iteratedDeriv j W x / W x| ≤ B :=
    fun j hj => hQb j (by omega)
  have h : HasDerivAt (J f d) (D v) v :=
    hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div_sum μ P₀
      hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb horth c hW hW₁ h₁ hB h₂ d hd hf hfb hv
  exact h.deriv

end MeasureTheory
