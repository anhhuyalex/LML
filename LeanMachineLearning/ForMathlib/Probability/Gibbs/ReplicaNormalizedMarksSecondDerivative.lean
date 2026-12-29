/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.Calculus.IteratedDerivDiv
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaNormalizedMarks
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.FreshReplicas
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedGaussianProduct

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

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **The six groups of a marked pair sum.** Let `A F b` be a quantity that depends on an
observable `F` of finitely many replicas and on the orders `b` of their marks, and that does not
change when replicas with mark `0` are added. Then the sum over the pairs of the original and of
two fresh replicas, where a pair raises the orders of its two replicas by one, is the sum of six
groups. Pairs of equal replicas have the kernel `D`, the others the kernel `O`. -/
private theorem sum_sum_replicaPairCoeff_mul_marked [Fintype R] [DecidableEq R]
    (A : ∀ {L : Type u} [Fintype L], ((L → E) → ℝ) → (L → ℕ) → ℝ)
    (hA : ∀ {L : Type u} [Fintype L] {e : L → Option (Option R)}, Function.Injective e →
      ∀ {b : Option (Option R) → ℕ}, (∀ k ∉ range e, b k = 0) → ∀ {F : (L → E) → ℝ},
        Measurable F → A (fun σ => F (σ ∘ e)) b = A F (b ∘ e))
    {f : (R → E) → ℝ} (hf : Measurable f) {D : E → ℝ} (hD : Measurable D) {O : E → E → ℝ}
    (hO : Measurable (Function.uncurry O)) (d : R → ℕ) :
    ∑ a : Option (Option R), ∑ b : Option (Option R), replicaPairCoeff R a b *
        A (fun σ => f (σ ∘ some ∘ some) * if a = b then D (σ a) else O (σ a) (σ b))
          (fun i => Option.elim' 0 (Option.elim' 0 d) i +
            (if i = a then 1 else 0) + (if i = b then 1 else 0)) =
      (∑ i : R, A (fun σ => f σ * D (σ i)) (fun r => d r + if r = i then 2 else 0)) +
        (∑ i : R, ∑ j ∈ Finset.univ.erase i, A (fun σ => f σ * O (σ i) (σ j))
          (fun r => d r + (if r = i then 1 else 0) + if r = j then 1 else 0)) -
        (Fintype.card R : ℝ) * (∑ i : R, A (fun σ => f (σ ∘ some) * O (σ (some i)) (σ none))
          (Option.elim' 1 (fun r => d r + if r = i then 1 else 0))) -
        (Fintype.card R : ℝ) * A (fun σ => f (σ ∘ some) * D (σ none)) (Option.elim' 2 d) -
        (Fintype.card R : ℝ) * (∑ j : R, A (fun σ => f (σ ∘ some) * O (σ none) (σ (some j)))
          (Option.elim' 1 (fun r => d r + if r = j then 1 else 0))) +
        (Fintype.card R : ℝ) * ((Fintype.card R : ℝ) + 1) *
          A (fun σ => f (σ ∘ some ∘ some) * O (σ none) (σ (some none)))
            (Option.elim' 1 (Option.elim' 1 d)) := by
  have hsome : Function.Injective (some : Option R → Option (Option R)) := Option.some_injective _
  have hss := hsome.comp (Option.some_injective R)
  have hfm {L : Type u} (e : R → L) : Measurable fun σ : L → E => f (σ ∘ e) :=
    hf.comp (measurable_pi_iff.2 fun i => measurable_pi_apply (e i))
  have hDm {L : Type u} (e : R → L) (a : L) : Measurable fun σ : L → E => f (σ ∘ e) * D (σ a) :=
    (hfm e).mul (hD.comp (measurable_pi_apply a))
  have hOm {L : Type u} (e : R → L) (a b : L) :
      Measurable fun σ : L → E => f (σ ∘ e) * O (σ a) (σ b) :=
    (hfm e).mul (hO.comp (f := fun σ : L → E => (σ a, σ b))
      ((measurable_pi_apply a).prodMk (measurable_pi_apply b)))
  have hA₁ {b : Option (Option R) → ℕ} (hb : b none = 0) {F : (Option R → E) → ℝ}
      (hF : Measurable F) {b' : Option R → ℕ} (hb' : ∀ k, b (some k) = b' k) :
      A (fun σ => F (σ ∘ some)) b = A F b' :=
    (hA hsome (fun k hk => by
      rcases k with _ | k
      · exact hb
      · exact absurd (mem_range_self k) hk) hF).trans (congrArg (A F) (funext hb'))
  have hA₂ {b : Option (Option R) → ℕ} (hb : b none = 0) (hb₁ : b (some none) = 0)
      {F : (R → E) → ℝ} (hF : Measurable F) {b' : R → ℕ} (hb' : ∀ k, b (some (some k)) = b' k) :
      A (fun σ => F (σ ∘ some ∘ some)) b = A F b' :=
    (hA hss (fun k hk => by
      rcases k with _ | (_ | k)
      · exact hb
      · exact hb₁
      · exact absurd (mem_range_self k) hk) hF).trans (congrArg (A F) (funext hb'))
  rw [sum_sum_replicaPairCoeff_mul]
  simp only [Option.some.injEq, ite_true, reduceCtorEq, ite_false]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j hj => ?_))
    (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))) (congrArg _ ?_))
    (congrArg _ (Finset.sum_congr rfl fun j _ => ?_))) (congrArg _ (congrArg _ (funext ?_)))
  · exact hA₂ (by simp) (by simp) (hDm id i) fun k => by by_cases h : k = i <;> simp [h, add_assoc]
  · simp only [ite_eq_right (Finset.ne_of_mem_erase hj).symm]
    exact hA₂ (by simp) (by simp) (hOm id i j) fun k => by simp
  · exact hA₁ (by simp) (hOm some (some i) none) fun k => by cases k <;> simp
  · exact hA₁ (by simp) (hDm some none) fun k => by cases k <;> simp
  · exact hA₁ (by simp) (hOm some none (some j)) fun k => by cases k <;> simp
  · rintro (_ | (_ | k)) <;> simp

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
    let C (a b : T) (σ : T → E) :=
      X (σ a) ⬝ᵥ X (σ b) - (Y ⬝ᵥ Y + if a = b then c ^ 2 else 0)
    let δ (a b i : T) := Option.elim' 0 (Option.elim' 0 d) i +
      (if i = a then 1 else 0) + (if i = b then 1 else 0)
    HasDerivAt (J f d)
      ((1 / 2) * ∑ a : T, ∑ b : T, replicaPairCoeff R a b *
        J (fun σ => f (σ ∘ some ∘ some) * C a b σ) (δ a b) v₀) v₀ := by
  intro S ν Q J T C δ
  have h := hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div
    μ P₀ hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb horth c hW hW₁ hWd hB hQb d hd hf hfb hv₀
  have hWm : Measurable W :=
    (by simpa only [iteratedDeriv_zero] using hWd 0 (by omega) :
      Differentiable ℝ W).continuous.measurable
  have hSm (w : K → ℝ) : Measurable (S v₀ w) :=
    ((Finset.measurable_sum _ fun k _ => ((hXm k).comp measurable_fst).mul_const (w k))
      |>.const_mul _).add
      ((measurable_const.add (measurable_snd.const_mul c)).const_mul _)
  refine h.congr_deriv (congrArg ((1 / 2 : ℝ) * ·) ?_)
  refine (sum_sum_replicaPairCoeff_mul_marked (fun F b => J F b v₀) (fun {L} _ {e} he {b} hb {F}
    hF => ?_) hf (D := fun x => X x ⬝ᵥ X x - (Y ⬝ᵥ Y + c ^ 2)) ?_
    (O := fun x y => X x ⬝ᵥ X y - Y ⬝ᵥ Y) ?_ d).symm.trans ?_
  · refine integral_congr_ae (ae_of_all _ fun ω => integral_congr_ae (ae_of_all _ fun w => ?_))
    have hprob : IsProbabilityMeasure (ν v₀ ω w) :=
      isProbabilityMeasure_tilted_prod_gaussianReal_of_confining μ hκ
        (hE₀m.comp (measurable_const.prodMk measurable_id)) (hE₀_conf ω)
        (Real.measurable_log.comp hWm) (fun x => Real.log_nonpos (hW x).le (hW₁ x)) (hSm w)
    exact integral_pi_comp_injective_prod (ν v₀ ω w) he (g := fun k p => Q (b k) (S v₀ w p))
      (fun k hk p => by simp only [hb k hk, Q, iteratedDeriv_zero, div_self (hW _).ne'])
      (fun σ m => F (fun r => (σ r).1) * m)
      ((hF.comp (measurable_pi_iff.2 fun k => measurable_fst.comp (measurable_pi_apply k))).mul
        (Finset.measurable_prod _ fun k _ => (((hWm.iteratedDeriv _).div hWm).comp (hSm w)).comp
          (measurable_pi_apply k))).aestronglyMeasurable
  · exact (Measurable.dotProduct (measurable_pi_iff.2 hXm) (measurable_pi_iff.2 hXm)).sub_const _
  · exact (Measurable.dotProduct ((measurable_pi_iff.2 hXm).comp measurable_fst)
      ((measurable_pi_iff.2 hXm).comp measurable_snd)).sub_const _
  · have hC (a b : T) (σ : T → E) : (if a = b then X (σ a) ⬝ᵥ X (σ a) - (Y ⬝ᵥ Y + c ^ 2)
        else X (σ a) ⬝ᵥ X (σ b) - Y ⬝ᵥ Y) = C a b σ := by
      by_cases h : a = b <;> simp [C, h]
    simp only [T] at hC
    simp only [hC]
    rfl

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
    let C {L : Type u} [DecidableEq L] (a b : L) (σ : L → E) :=
      X (σ a) ⬝ᵥ X (σ b) - (Y ⬝ᵥ Y + if a = b then c ^ 2 else 0)
    let inc {L : Type u} [DecidableEq L] (e : L → ℕ)
        (a b i : Option (Option L)) : ℕ :=
      Option.elim' 0 (Option.elim' 0 e) i + (if i = a then 1 else 0) + (if i = b then 1 else 0)
    let T := Option (Option R)
    let T' := Option (Option T)
    let F (a b : T) (σ : T → E) := f (σ ∘ some ∘ some) * C a b σ
    HasDerivAt (deriv (J f d))
      ((1 / 2) * ∑ a : T, ∑ b : T, replicaPairCoeff R a b * ((1 / 2) * ∑ i : T', ∑ j : T',
        replicaPairCoeff T i j *
          J (fun σ => F a b (σ ∘ some ∘ some) * C i j σ) (inc (inc d a b) i j) v₀))
      v₀ := by
  intro S ν Q J C inc T T' F
  have hFm (a b : T) : Measurable (F a b) :=
    measurable_comp_mul_dotProduct_sub hXm hf (fun i => some (some i)) a b _
  have he : Function.Injective (fun i : R => (some (some i) : T)) :=
    (Option.some_injective (Option R)).comp (Option.some_injective R)
  have hFb (a b : T) (σ : T → E) :=
    abs_comp_mul_dotProduct_sub_le (Y := Y) hXb hfb he
      (s := if a = b then c ^ 2 else 0) (B := c ^ 2) (by split <;> simp [sq_nonneg]) a b σ
  have hInc (a b i : T) : inc d a b i ≤ n + 2 := elim'_add_ite_add_ite_le hd a b i
  let D (v : ℝ) :=
    (1 / 2) * ∑ a : T, ∑ b : T, replicaPairCoeff R a b * J (F a b) (inc d a b) v
  let D₂ (a b : T) :=
    (1 / 2) * ∑ i : T', ∑ j : T', replicaPairCoeff T i j *
      J (fun σ => F a b (σ ∘ some ∘ some) * C i j σ) (inc (inc d a b) i j) v₀
  have hD₂ (a b : T) : HasDerivAt (J (F a b) (inc d a b)) (D₂ a b) v₀ :=
    hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div_sum μ P₀
      hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb horth c hW hW₁ hWd hB hQb
      (inc d a b) (hInc a b) (hFm a b) (hFb a b) hv₀
  have hD₂' :
      HasDerivAt D ((1 / 2) * ∑ a : T, ∑ b : T, replicaPairCoeff R a b * D₂ a b) v₀ :=
    (HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ =>
      (hD₂ a b).const_mul (replicaPairCoeff R a b)).const_mul (1 / 2)
  refine hD₂'.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hv₀.1 hv₀.2] with v hv
  exact (hasDerivAt_integral_integral_pi_tilted_prod_gaussianReal_sqrt_iteratedDeriv_div_sum μ P₀
    hκ hB₀ hmom hE₀m hE₀_conf hE₀_low X Y hXm hXb horth c hW hW₁ (fun j hj => hWd j (by omega)) hB
    (fun j hj => hQb j (by omega)) d hd hf hfb hv).deriv

end MeasureTheory
