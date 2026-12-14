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

omit [Fintype κ] [DecidableEq κ] in
private theorem abs_prod_le_pow_card {g : κ → ℝ} {D : ℝ} (hg : ∀ l, |g l| ≤ D) (s : Finset κ) :
    |∏ p ∈ s, g p| ≤ D ^ s.card := by
  rw [abs_prod, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p _ => hg p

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
    have hml : m ≠ l := ne_of_mem_erase hm
    have hc : ((univ.erase l).erase m).card + 2 = n := by
      rw [card_erase_of_mem hm, card_erase_of_mem (mem_univ l), card_univ]
      have : 2 ≤ n := by
        have h1 : (univ.erase l).card = n - 1 := by rw [card_erase_of_mem (mem_univ l), card_univ]
        have h2 : 0 < (univ.erase l).card := card_pos.2 ⟨m, hm⟩
        omega
      omega
    rw [abs_mul, abs_mul]
    calc |∏ p ∈ (univ.erase l).erase m, g p| * |g1 m| * |g1 l|
        ≤ D ^ ((univ.erase l).erase m).card * (D * |v m|) * (D * |v l|) := by
          gcongr
          · exact abs_prod_le_pow_card hg _
          · exact hg1 m
          · exact hg1 l
      _ = D ^ n * (|v m| * |v l|) := by rw [← hc]; ring
  have hsingle : ∀ l, |(∏ m ∈ univ.erase l, g m) * g2 l| ≤ D ^ n * v l ^ 2 := by
    intro l
    have hc : (univ.erase l).card + 1 = n := by
      rw [card_erase_of_mem (mem_univ l), card_univ]
      have : 0 < n := Fintype.card_pos_iff.2 ⟨l⟩
      omega
    rw [abs_mul]
    calc |∏ m ∈ univ.erase l, g m| * |g2 l| ≤ D ^ (univ.erase l).card * (D * v l ^ 2) := by
          gcongr
          · exact abs_prod_le_pow_card hg _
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
  have hB : ∀ l, (∏ m ∈ univ.erase l, g m) * g2 l ≤ D ^ n * v l ^ 2 := fun l =>
    (le_abs_self _).trans (hsingle l)
  calc ∑ l, ((∑ m ∈ univ.erase l, (∏ p ∈ (univ.erase l).erase m, g p) * g1 m) * g1 l +
        (∏ m ∈ univ.erase l, g m) * g2 l)
      ≤ ∑ l, (D ^ n * (|v l| * ∑ m, |v m|) + D ^ n * v l ^ 2) :=
        sum_le_sum fun l _ => add_le_add (hA l) (hB l)
    _ = D ^ n * ((∑ l, |v l|) ^ 2 + ∑ l, v l ^ 2) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, sq]
        ring
    _ ≤ D ^ n * (n * ∑ l, v l ^ 2 + ∑ l, v l ^ 2) := by
        gcongr
        have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset κ)) (f := fun l => |v l|)
        simpa [sq_abs, card_univ] using this
    _ = D ^ n * (n + 1) * ∑ l, v l ^ 2 := by ring

end LineSecondDerivative

/-- **Semiconcavity from a bound on the second derivative.** If `g` is `C²` on a real inner product
space and `D²g(x)[v, v] ≤ M ‖v‖²` (the second derivative of `x ↦ g x` in the direction `v`, in the
direction `v`), then `g - (M / 2) ‖·‖²` is concave. -/
theorem concaveOn_sub_sq_norm_of_fderiv_fderiv_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → ℝ} (hg : ContDiff ℝ 2 g) {M : ℝ}
    (h : ∀ x v, fderiv ℝ (fun y => fderiv ℝ g y v) x v ≤ M * ‖v‖ ^ 2) :
    ConcaveOn ℝ Set.univ fun x => g x - M / 2 * ‖x‖ ^ 2 := by
  have hfd : ∀ x, DifferentiableAt ℝ g x := fun x => hg.differentiable (by norm_num) x
  have hψ : ∀ v : E, Differentiable ℝ fun y => fderiv ℝ g y v := fun v => by
    have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (m := 1) (by norm_num)
    exact (h1.differentiable (by norm_num)).clm_apply (differentiable_const v)
  have hline : ∀ (z v : E) (t : ℝ), HasDerivAt (fun s : ℝ => z + s • v) v t := fun z v t => by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  refine concaveOn_of_hasDerivAt_line_nonpos convex_univ
    (d₁ := fun y v => fderiv ℝ g y v - M * ⟪y, v⟫)
    (d₂ := fun y v => fderiv ℝ (fun x => fderiv ℝ g x v) y v - M * ‖v‖ ^ 2) ?_ ?_ ?_
  · intro z v t
    have h1 := (hfd (z + t • v)).hasFDerivAt.comp_hasDerivAt t (hline z v t)
    have h2 : HasDerivAt (fun s : ℝ => M / 2 * ‖z + s • v‖ ^ 2) (M / 2 * (2 * ⟪z + t • v, v⟫)) t :=
      ((hline z v t).norm_sq).const_mul _
    refine HasDerivAt.congr_deriv (h1.sub h2) ?_
    ring
  · intro z v t
    have h1 := ((hψ v) (z + t • v)).hasFDerivAt.comp_hasDerivAt t (hline z v t)
    have h2 : HasDerivAt (fun s : ℝ => M * ⟪z + s • v, v⟫) (M * ‖v‖ ^ 2) t := by
      have := (hline z v t).inner ℝ (hasDerivAt_const t v)
      refine HasDerivAt.const_mul _ ?_
      simpa [real_inner_self_eq_norm_sq] using this
    exact h1.sub h2
  · intro y _ v
    have := h y v
    nlinarith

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
  have hfd : ∀ l x, DifferentiableAt ℝ (f l) x := fun l x =>
    (hf l).differentiable (by norm_num) x
  have hψ : ∀ l (v : E l), Differentiable ℝ fun y => fderiv ℝ (f l) y v := fun l v => by
    have h1 : ContDiff ℝ 1 (fderiv ℝ (f l)) := (hf l).fderiv_right (m := 1) (by norm_num)
    exact (h1.differentiable (by norm_num)).clm_apply (differentiable_const v)
  have hline : ∀ (z v : ∀ l, E l) (l : κ) (t : ℝ),
      HasDerivAt (fun s : ℝ => z l + s • v l) (v l) t := fun z v l t => by
    simpa using ((hasDerivAt_id t).smul_const (v l)).const_add (z l)
  refine concaveOn_of_hasDerivAt_line_nonpos (convex_univ)
    (d₁ := fun y v => ∑ l, (∏ m ∈ univ.erase l, f m (y m)) * fderiv ℝ (f l) (y l) (v l) -
      M * ∑ l, ⟪y l, v l⟫)
    (d₂ := fun y v => ∑ l, ((∑ m ∈ univ.erase l, (∏ p ∈ (univ.erase l).erase m, f p (y p)) *
        fderiv ℝ (f m) (y m) (v m)) * fderiv ℝ (f l) (y l) (v l) +
        (∏ m ∈ univ.erase l, f m (y m)) *
          fderiv ℝ (fun x => fderiv ℝ (f l) x (v l)) (y l) (v l)) - M * ∑ l, ‖v l‖ ^ 2) ?_ ?_ ?_
  · intro z v t
    have hg : ∀ l, HasDerivAt (fun s : ℝ => f l (z l + s • v l))
        (fderiv ℝ (f l) (z l + t • v l) (v l)) t := fun l =>
      (hfd l _).hasFDerivAt.comp_hasDerivAt t (hline z v l t)
    have hP := HasDerivAt.fun_finsetProd (u := univ) (f := fun l (s : ℝ) => f l (z l + s • v l))
      (f' := fun l => fderiv ℝ (f l) (z l + t • v l) (v l)) (x := t) fun l _ => hg l
    have hQ : HasDerivAt (fun s : ℝ => M / 2 * ∑ l, ‖z l + s • v l‖ ^ 2)
        (M / 2 * ∑ l, 2 * ⟪z l + t • v l, v l⟫) t :=
      HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun l _ => (hline z v l t).norm_sq)
    convert hP.sub hQ using 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun l _ => by ring
  · intro z v t
    have hg : ∀ l, HasDerivAt (fun s : ℝ => f l (z l + s • v l))
        (fderiv ℝ (f l) (z l + t • v l) (v l)) t := fun l =>
      (hfd l _).hasFDerivAt.comp_hasDerivAt t (hline z v l t)
    have hg1 : ∀ l, HasDerivAt (fun s : ℝ => fderiv ℝ (f l) (z l + s • v l) (v l))
        (fderiv ℝ (fun x => fderiv ℝ (f l) x (v l)) (z l + t • v l) (v l)) t := fun l =>
      ((hψ l (v l)) _).hasFDerivAt.comp_hasDerivAt t (hline z v l t)
    have hS := hasDerivAt_sum_prod_erase_mul
      (g := fun l (s : ℝ) => f l (z l + s • v l))
      (g1 := fun l (s : ℝ) => fderiv ℝ (f l) (z l + s • v l) (v l))
      (g2 := fun l (_ : ℝ) => fderiv ℝ (fun x => fderiv ℝ (f l) x (v l)) (z l + t • v l) (v l))
      hg hg1
    have hQ : HasDerivAt (fun s : ℝ => M * ∑ l, ⟪z l + s • v l, v l⟫)
        (M * ∑ l, ‖v l‖ ^ 2) t := by
      refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun l _ => ?_)
      have := (hline z v l t).inner ℝ (hasDerivAt_const t (v l))
      simpa [real_inner_self_eq_norm_sq] using this
    convert hS.sub hQ using 1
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
    have := mul_le_mul_of_nonneg_right hM hv
    change _ - _ ≤ 0
    nlinarith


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
