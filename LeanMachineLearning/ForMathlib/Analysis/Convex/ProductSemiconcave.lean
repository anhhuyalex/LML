/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Basic.Real.Basic
public import LeanMachineLearning.ForMathlib.Analysis.Convex.LineDeriv
public import LeanMachineLearning.ForMathlib.Analysis.Convex.ConcaveSum
public import LeanMachineLearning.ForMathlib.Data.Finset.SumBound

/-!
# Semiconcavity of a product of bounded `C²` functions

Talagrand's proof of Lemma 6.7.7 uses that, for `|f_l|, |f_l'|, |f_l''| ≤ D`, the overlap
`N R = ∑_i ∏_l f_l (σ i l)` has a second differential at most `D ^ n (n + 1) ‖v‖²`, so that
`lam N R - (lam M / 2) ‖σ‖²` is concave for `M ≥ D ^ n (n + 1)`.

* `concaveOn_sub_sq_norm_of_fderiv_fderiv_le`: the model-free criterion. For `g` of class `C²` on a
  real inner product space, `D²g(x)[v, v] ≤ M ‖v‖²` implies that `g - (M / 2) ‖·‖²` is concave.
* `concaveOn_prod_sub_sum_norm_sq`: `x ↦ ∏_l f_l (x l) - (M / 2) ∑ ‖x l‖²` is concave on
  `∀ l, E l` for `C²` functions `f_l` on real inner product spaces `E l` with `|f_l| ≤ D`,
  `‖f_l'‖ ≤ D` and `|D²f_l(x)[v, v]| ≤ D ‖v‖²`, `D ^ n (n + 1) ≤ M`. The proof is along lines
  (`Convex/LineDeriv.lean`), with the explicit derivative of a product of `n` functions
  (`hasDerivAt_sum_prod_erase_mul`) and its bound (`sum_prod_erase_second_le`: the `n` terms
  `f_l''` and the `n (n - 1)` terms `f_l' f_m'` give `D ^ n (1 + n)`).
* `concaveOn_prod_sub_sq`: the real case `E l = ℝ`; `concaveOn_sum_prod_sub_sq`: the sum over
  sites `∑_i ∏_l f_l (σ i l)`.
-/

@[expose] public section

open Finset
open scoped ContDiff RealInnerProductSpace

section LineSecondDerivative

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Second derivative of a product of `n` functions along a line.** -/
theorem hasDerivAt_sum_prod_erase_mul {g g1 g2 : κ → ℝ → ℝ} {t : ℝ}
    (hg : ∀ l, HasDerivAt (g l) (g1 l t) t) (hg1 : ∀ l, HasDerivAt (g1 l) (g2 l t) t) :
    HasDerivAt (fun s => ∑ l, (∏ m ∈ univ.erase l, g m s) * g1 l s)
      (∑ l, ((∑ m ∈ univ.erase l, (∏ p ∈ (univ.erase l).erase m, g p t) * g1 m t) * g1 l t +
        (∏ m ∈ univ.erase l, g m t) * g2 l t)) t := by
  refine HasDerivAt.fun_sum fun l _ => ?_
  have h1 := HasDerivAt.fun_finsetProd (u := univ.erase l) (f := g) (f' := fun m => g1 m t)
    (x := t) fun m _ => hg m
  simp only [smul_eq_mul] at h1
  exact h1.mul (hg1 l)

/-- **Bound on the second derivative of a product along a line.** -/
theorem sum_prod_erase_second_le {g g1 g2 v : κ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hg : ∀ l, |g l| ≤ D)
    (hg1 : ∀ l, |g1 l| ≤ D * |v l|) (hg2 : ∀ l, |g2 l| ≤ D * v l ^ 2) :
    ∑ l, ((∑ m ∈ univ.erase l, (∏ p ∈ (univ.erase l).erase m, g p) * g1 m) * g1 l +
        (∏ m ∈ univ.erase l, g m) * g2 l) ≤
      D ^ Fintype.card κ * (Fintype.card κ + 1) * ∑ l, v l ^ 2 := by
  set n := Fintype.card κ with hn
  have hpair : ∀ l, ∀ m ∈ univ.erase l,
      |(∏ p ∈ (univ.erase l).erase m, g p) * g1 m * g1 l| ≤ D ^ n * (|v m| * |v l|) := by
    intro l m hm
    have hc : ((univ.erase l).erase m).card + 2 = n := by
      have h1 := card_erase_add_one hm
      have h2 := card_erase_add_one (mem_univ l)
      rw [card_univ] at h2
      omega
    rw [abs_mul, abs_mul]
    calc |∏ p ∈ (univ.erase l).erase m, g p| * |g1 m| * |g1 l|
        ≤ D ^ ((univ.erase l).erase m).card * (D * |v m|) * (D * |v l|) := by
          gcongr
          · exact Finset.abs_prod_le_pow_card _ fun p _ => hg p
          · exact hg1 m
          · exact hg1 l
      _ = D ^ n * (|v m| * |v l|) := by rw [← hc]; ring
  have hsingle : ∀ l, |(∏ m ∈ univ.erase l, g m) * g2 l| ≤ D ^ n * v l ^ 2 := by
    intro l
    have hc : (univ.erase l).card + 1 = n := card_erase_add_one (mem_univ l)
    rw [abs_mul]
    calc |∏ m ∈ univ.erase l, g m| * |g2 l| ≤ D ^ (univ.erase l).card * (D * v l ^ 2) := by
          gcongr
          · exact Finset.abs_prod_le_pow_card _ fun p _ => hg p
          · exact hg2 l
      _ = D ^ n * v l ^ 2 := by rw [← hc]; ring
  have hA : ∀ l, (∑ m ∈ univ.erase l, (∏ p ∈ (univ.erase l).erase m, g p) * g1 m) * g1 l ≤
      D ^ n * (|v l| * ∑ m, |v m|) := by
    intro l
    rw [sum_mul]
    calc ∑ m ∈ univ.erase l, (∏ p ∈ (univ.erase l).erase m, g p) * g1 m * g1 l
        ≤ ∑ m ∈ univ.erase l, D ^ n * (|v m| * |v l|) :=
          sum_le_sum fun m hm => (le_abs_self _).trans (hpair l m hm)
      _ ≤ ∑ m, D ^ n * (|v m| * |v l|) :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun m _ _ => by positivity
      _ = D ^ n * (|v l| * ∑ m, |v m|) := by
          rw [← mul_sum, ← sum_mul]
          ring
  calc ∑ l, ((∑ m ∈ univ.erase l, (∏ p ∈ (univ.erase l).erase m, g p) * g1 m) * g1 l +
        (∏ m ∈ univ.erase l, g m) * g2 l)
      ≤ ∑ l, (D ^ n * (|v l| * ∑ m, |v m|) + D ^ n * v l ^ 2) :=
        sum_le_sum fun l _ => add_le_add (hA l) ((le_abs_self _).trans (hsingle l))
    _ = D ^ n * ((∑ l, |v l|) ^ 2 + ∑ l, v l ^ 2) := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sq]
        ring
    _ ≤ D ^ n * (n * ∑ l, v l ^ 2 + ∑ l, v l ^ 2) := by
        gcongr
        have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset κ)) (f := fun l => |v l|)
        simpa [sq_abs, card_univ] using this
    _ = D ^ n * (n + 1) * ∑ l, v l ^ 2 := by ring

end LineSecondDerivative

/-- **The first two derivatives of a `C²` function along a line.** -/
theorem ContDiff.hasDerivAt_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (z v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (z + s • v)) (fderiv ℝ g (z + t • v) v) t ∧
      HasDerivAt (fun s : ℝ => fderiv ℝ g (z + s • v) v)
        (fderiv ℝ (fun y => fderiv ℝ g y v) (z + t • v) v) t := by
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
  have hψ : Differentiable ℝ fun y => fderiv ℝ g y v :=
    (h1.differentiable (by norm_num)).clm_apply (differentiable_const v)
  exact ⟨(hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hline,
    (hψ _).hasFDerivAt.comp_hasDerivAt t hline⟩

/-- The first two derivatives of `M / 2 * ‖·‖²` along a line. -/
theorem hasDerivAt_half_mul_norm_sq_add_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : ℝ) (z v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => M / 2 * ‖z + s • v‖ ^ 2) (M * ⟪z + t • v, v⟫) t ∧
      HasDerivAt (fun s : ℝ => M * ⟪z + s • v, v⟫) (M * ‖v‖ ^ 2) t := by
  have hline : HasDerivAt (fun s : ℝ => z + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  refine ⟨(hline.norm_sq.const_mul _).congr_deriv (by ring), HasDerivAt.const_mul _ ?_⟩
  simpa [real_inner_self_eq_norm_sq] using hline.inner ℝ (hasDerivAt_const t v)

/-- **Semiconcavity from a bound on the second derivative.** If `g` is `C²` on a real inner product
space and `D²g(x)[v, v] ≤ M ‖v‖²` (the second derivative of `x ↦ g x` in the direction `v`, in the
direction `v`), then `g - (M / 2) ‖·‖²` is concave. -/
theorem concaveOn_sub_sq_norm_of_fderiv_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → ℝ} (hg : ContDiff ℝ 2 g) {M : ℝ}
    (h : ∀ x v, fderiv ℝ (fun y => fderiv ℝ g y v) x v ≤ M * ‖v‖ ^ 2) :
    ConcaveOn ℝ Set.univ fun x => g x - M / 2 * ‖x‖ ^ 2 := by
  refine concaveOn_of_hasDerivAt_line_nonpos convex_univ
    (d₁ := fun y v => fderiv ℝ g y v - M * ⟪y, v⟫)
    (d₂ := fun y v => fderiv ℝ (fun x => fderiv ℝ g x v) y v - M * ‖v‖ ^ 2)
    (fun z v t => (hg.hasDerivAt_comp_add_smul z v t).1.sub
      (hasDerivAt_half_mul_norm_sq_add_smul M z v t).1)
    (fun z v t => (hg.hasDerivAt_comp_add_smul z v t).2.sub
      (hasDerivAt_half_mul_norm_sq_add_smul M z v t).2)
    fun y _ v => sub_nonpos.2 (h y v)

section Product

variable {κ : Type*} [Fintype κ] {E : κ → Type*} [∀ l, NormedAddCommGroup (E l)]
  [∀ l, InnerProductSpace ℝ (E l)]

/-- **A product of bounded `C²` functions on inner product spaces is semiconcave.** -/
theorem concaveOn_prod_sub_sum_norm_sq (f : ∀ l, E l → ℝ) {D M : ℝ} (hf : ∀ l, ContDiff ℝ 2 (f l))
    (hb : ∀ l x, |f l x| ≤ D) (hd : ∀ l x, ‖fderiv ℝ (f l) x‖ ≤ D)
    (hdd : ∀ l x v, |fderiv ℝ (fun y => fderiv ℝ (f l) y v) x v| ≤ D * ‖v‖ ^ 2)
    (hM : D ^ Fintype.card κ * (Fintype.card κ + 1) ≤ M) :
    ConcaveOn ℝ Set.univ fun x : ∀ l, E l => ∏ l, f l (x l) - M / 2 * ∑ l, ‖x l‖ ^ 2 := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨l₀⟩⟩
  · have : (fun x : ∀ l, E l => ∏ l, f l (x l) - M / 2 * ∑ l, ‖x l‖ ^ 2) = fun _ => 1 := by
      funext x; simp
    rw [this]
    exact concaveOn_const _ convex_univ
  have hD : 0 ≤ D := (abs_nonneg _).trans (hb l₀ (0 : E l₀))
  have hg (z v : ∀ l, E l) (t : ℝ) (l : κ) := (hf l).hasDerivAt_comp_add_smul (z l) (v l) t
  have hn (z v : ∀ l, E l) (t : ℝ) (l : κ) :=
    hasDerivAt_half_mul_norm_sq_add_smul M (z l) (v l) t
  simp_rw [mul_sum]
  refine concaveOn_of_hasDerivAt_line_nonpos convex_univ
    (d₁ := fun y v => ∑ l, (∏ m ∈ univ.erase l, f m (y m)) * fderiv ℝ (f l) (y l) (v l) -
      ∑ l, M * ⟪y l, v l⟫)
    (d₂ := fun y v => ∑ l, ((∑ m ∈ univ.erase l, (∏ p ∈ (univ.erase l).erase m, f p (y p)) *
        fderiv ℝ (f m) (y m) (v m)) * fderiv ℝ (f l) (y l) (v l) +
        (∏ m ∈ univ.erase l, f m (y m)) *
          fderiv ℝ (fun x => fderiv ℝ (f l) x (v l)) (y l) (v l)) - ∑ l, M * ‖v l‖ ^ 2) ?_ ?_ ?_
  · intro z v t
    have hP := HasDerivAt.fun_finsetProd (u := univ) fun l _ => (hg z v t l).1
    exact hP.sub (HasDerivAt.fun_sum fun l _ => (hn z v t l).1)
  · intro z v t
    exact (hasDerivAt_sum_prod_erase_mul (g := fun l s => f l (z l + s • v l))
      (g1 := fun l s => fderiv ℝ (f l) (z l + s • v l) (v l))
      (g2 := fun l s => fderiv ℝ (fun x => fderiv ℝ (f l) x (v l)) (z l + s • v l) (v l))
      (fun l => (hg z v t l).1) fun l => (hg z v t l).2).sub
        (HasDerivAt.fun_sum fun l _ => (hn z v t l).2)
  · intro y _ v
    have key := sum_prod_erase_second_le (g := fun l => f l (y l))
      (g1 := fun l => fderiv ℝ (f l) (y l) (v l))
      (g2 := fun l => fderiv ℝ (fun x => fderiv ℝ (f l) x (v l)) (y l) (v l))
      (v := fun l => ‖v l‖) hD (fun l => hb l _)
      (fun l => by
        rw [abs_norm]
        exact ((fderiv ℝ (f l) (y l)).le_opNorm (v l)).trans
          (mul_le_mul_of_nonneg_right (hd l _) (norm_nonneg _)))
      (fun l => by simpa using hdd l (y l) (v l))
    have hv : 0 ≤ ∑ l, ‖v l‖ ^ 2 := sum_nonneg fun l _ => sq_nonneg _
    refine sub_nonpos.2 (key.trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_right hM hv

end Product

section Real

variable {κ : Type*} [Fintype κ]

/-- **The real case**: for `f_l : ℝ → ℝ` with `|f_l|, |f_l'|, |f_l''| ≤ D` and
`D ^ n (n + 1) ≤ M`, `x ↦ ∏_l f_l (x l) - M / 2 ∑ x_l²` is concave on `κ → ℝ`. -/
theorem concaveOn_prod_sub_sq (f : κ → ℝ → ℝ) {D M : ℝ} (hf : ∀ l, ContDiff ℝ 2 (f l))
    (hb : ∀ l x, |f l x| ≤ D) (hd : ∀ l x, |deriv (f l) x| ≤ D)
    (hdd : ∀ l x, |deriv (deriv (f l)) x| ≤ D)
    (hM : D ^ Fintype.card κ * (Fintype.card κ + 1) ≤ M) :
    ConcaveOn ℝ Set.univ fun x : κ → ℝ => ∏ l, f l (x l) - M / 2 * ∑ l, x l ^ 2 := by
  have h2 : ∀ l x, HasDerivAt (deriv (f l)) (deriv (deriv (f l)) x) x := fun l x => by
    have h2 := (contDiff_succ_iff_deriv (n := 1)).1
      (show ContDiff ℝ ((1 : ℕ∞ω) + 1) (f l) from hf l)
    have h1 := (contDiff_succ_iff_deriv (n := 0)).1
      (show ContDiff ℝ ((0 : ℕ∞ω) + 1) (deriv (f l)) from h2.2.2)
    exact (h1.1 x).hasDerivAt
  have e1 : ∀ l y (v : ℝ), fderiv ℝ (f l) y v = deriv (f l) y * v := fun l y v => by
    have := (fderiv ℝ (f l) y).map_smul v 1
    simp [smul_eq_mul, mul_comm] at this ⊢
  have := concaveOn_prod_sub_sum_norm_sq (E := fun _ : κ => ℝ) f hf hb
    (fun l x => by rw [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]; exact hd l x)
    (fun l x v => by
      have : (fun y => fderiv ℝ (f l) y v) = fun y => deriv (f l) y * v := funext fun y => e1 l y v
      rw [this, ((h2 l x).mul_const v).hasFDerivAt.fderiv]
      rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      calc |v * (deriv (deriv (f l)) x * v)| = |deriv (deriv (f l)) x| * v ^ 2 := by
            rw [show v * (deriv (deriv (f l)) x * v) = deriv (deriv (f l)) x * v ^ 2 by ring,
              abs_mul, abs_of_nonneg (sq_nonneg v)]
        _ ≤ D * v ^ 2 := mul_le_mul_of_nonneg_right (hdd l x) (sq_nonneg _)) hM
  simpa only [Real.norm_eq_abs, sq_abs] using this

end Real

section Sites


variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- **The overlap energy `lam N R` is semiconcave.** For `lam ≥ 0` the function
`σ ↦ lam ∑_i ∏_l f_l (σ i l) - (lam M / 2) ∑_i ∑_l σ i l ^ 2` is concave on `ι → κ → ℝ`, under the
hypotheses of `concaveOn_prod_sub_sq`. -/
theorem concaveOn_sum_prod_sub_sq (f : κ → ℝ → ℝ) {D M lam : ℝ} (hlam : 0 ≤ lam)
    (hf : ∀ l, ContDiff ℝ 2 (f l))
    (hb : ∀ l x, |f l x| ≤ D) (hd : ∀ l x, |deriv (f l) x| ≤ D)
    (hdd : ∀ l x, |deriv (deriv (f l)) x| ≤ D)
    (hM : D ^ Fintype.card κ * (Fintype.card κ + 1) ≤ M) :
    ConcaveOn ℝ Set.univ fun σ : ι → κ → ℝ =>
      lam * ∑ i, ∏ l, f l (σ i l) - lam * M / 2 * ∑ i, ∑ l, σ i l ^ 2 := by
  classical
  have hsite := (concaveOn_prod_sub_sq f hf hb hd hdd hM).smul hlam
  have hsum := ConcaveOn.sum (𝕜 := ℝ) (convex_univ : Convex ℝ (Set.univ : Set (ι → κ → ℝ))) 
    (f := fun (i : ι) (σ : ι → κ → ℝ) => lam • (∏ l, f l (σ i l) - M / 2 * ∑ l, σ i l ^ 2))
    Finset.univ fun i _ => by
      let L : (ι → κ → ℝ) →ₗ[ℝ] (κ → ℝ) :=
        { toFun := fun σ => σ i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have := hsite.comp_linearMap L
      rw [Set.preimage_univ] at this
      exact this
  convert hsum using 1
  funext σ
  simp only [smul_eq_mul, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  refine congrArg₂ _ rfl ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring_nf

end Sites
