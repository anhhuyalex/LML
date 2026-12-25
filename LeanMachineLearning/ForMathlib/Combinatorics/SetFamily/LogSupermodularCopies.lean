/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Order.SupermodularSandwich
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sums of log-supermodular functions over several copies

Given finite sets `x c`, `c ∈ κ`, the sets `{v | j < #{c | v ∈ x c}}` of points lying in more than
`j` of them, `j = 0, 1, ...`, are the order statistics of the family.  For a log-supermodular `f`,
`∏ c, f (x c) ≤ ∏ j, f {v | j < #{c | v ∈ x c}}`, and a log-supermodular function `g` of the whole
family which is dominated by the right side has total mass at most `(∑ s, f s) ^ |κ|`
(N. Ruozzi, *The Bethe partition function of log-supermodular graphical models*, 2012).

## Main results

* `mul_prod_le_prod_sup_mul`: inserting a point into a chain;
* `Finset.prod_le_prod_filter_lt_card`: sorting a family increases the product;
* `Real.sum_mul_le_of_antitone`: Abel's inequality;
* `Real.sum_exp_modular_le`: a modular exponent below a concave function of the cardinality;
* `Real.sum_le_mul_prod_one_add`: a log-supermodular function below a sorted product;
* `Finset.sum_piFinset_powerset_insert`: splitting a family of subsets at one point;
* `Finset.sum_le_pow_sum_of_le_prod_filter_lt_card`: Ruozzi's inequality.
-/

@[expose] public section

open Finset Real

/-- **Inserting a point into a decreasing chain** does not decrease the product of a
log-supermodular function: `f z * ∏_{j<n} f (L j) ≤ ∏_{j<n} f (L j ⊔ w j) * f (w n)` where
`w 0 = z` and `w (j + 1) = z ⊓ L j`. -/
theorem mul_prod_le_prod_sup_mul {α R : Type*} [Lattice α] [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {f : α → R} (hf0 : ∀ a, 0 ≤ f a)
    (hf : ∀ a b, f a * f b ≤ f (a ⊔ b) * f (a ⊓ b)) {L : ℕ → α} (hL : Antitone L) (z : α)
    {w : ℕ → α} (hw0 : w 0 = z) (hw : ∀ j, w (j + 1) = z ⊓ L j) (n : ℕ) :
    f z * ∏ j ∈ range n, f (L j) ≤ (∏ j ∈ range n, f (L j ⊔ w j)) * f (w n) := by
  induction n with
  | zero => simp [hw0]
  | succ n ih =>
    have hmeet : L n ⊓ w n = w (n + 1) := by
      cases n with
      | zero => rw [hw0, hw, inf_comm]
      | succ m =>
        rw [hw, hw, inf_left_comm, inf_eq_left.2 (hL m.le_succ)]
    rw [prod_range_succ, prod_range_succ, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ih (hf0 _)).trans ?_
    rw [mul_assoc, mul_assoc, mul_comm (f (w n))]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => hf0 _)
    exact hmeet ▸ hf _ _

namespace Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

private theorem antitone_filter_lt_card (t : Finset κ) (x : κ → Finset ι) :
    Antitone fun j => ({v | j < #{c ∈ t | v ∈ x c}} : Finset ι) :=
  fun _ _ h => monotone_filter_right _ fun _ _ => h.trans_lt

/-- **Sorting increases the product** of a log-supermodular function: `∏ c, f (x c)` is at most the
product of `f` over the sets of points lying in more than `j` of the `x c`, `j < |t|`. -/
theorem prod_le_prod_filter_lt_card {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {f : Finset ι → R} (hf0 : ∀ s, 0 ≤ f s) (hf : ∀ s t, f s * f t ≤ f (s ∪ t) * f (s ∩ t))
    (t : Finset κ) (x : κ → Finset ι) :
    ∏ c ∈ t, f (x c) ≤ ∏ j ∈ range #t, f {v | j < #{c ∈ t | v ∈ x c}} := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert c t hc ih =>
    set L : ℕ → Finset ι := fun j => {v | j < #{c ∈ t | v ∈ x c}} with hL
    set w : ℕ → Finset ι := fun j => Nat.casesOn j (x c) fun i => x c ∩ L i with hw
    have h := mul_prod_le_prod_sup_mul hf0 hf (antitone_filter_lt_card t x) (x c) (w := w) rfl
      (fun _ => rfl) #t
    rw [prod_insert hc, card_insert_of_notMem hc, prod_range_succ]
    refine (mul_le_mul_of_nonneg_left ih (hf0 _)).trans (h.trans_eq ?_)
    -- inserting `c` adds to the `j`-th set the points of `x c` lying in the `(j - 1)`-st one
    have hsucc (j : ℕ) : ({v | j < #{c' ∈ insert c t | v ∈ x c'}} : Finset ι) = L j ⊔ w j := by
      ext v
      have hv : #{c' ∈ insert c t | v ∈ x c'} =
          #{c' ∈ t | v ∈ x c'} + if v ∈ x c then 1 else 0 := by
        rw [filter_insert]
        split_ifs
        · exact card_insert_of_notMem fun h => hc (mem_filter.1 h).1
        · rfl
      cases j <;> simp only [hL, hw, hv, mem_union, mem_inter, mem_filter,
        mem_univ, true_and] <;> split_ifs with h <;> simp [h]; omega
    have hlast : L #t = ∅ :=
      filter_eq_empty_iff.2 fun v _ => (card_filter_le t fun c => v ∈ x c).not_gt
    simp only [hsucc]
    rw [hlast, ← bot_eq_empty, bot_sup_eq]

end Finset

namespace Real

/-- **Abel's inequality**: if `σ` is nonnegative and antitone and the partial sums of `d` are at
most `δ`, then `∑ j < n, σ j * d j ≤ σ 0 * δ`. -/
theorem sum_mul_le_of_antitone {σ d : ℕ → ℝ} (hσ : Antitone σ) (hσ0 : ∀ j, 0 ≤ σ j) {δ : ℝ}
    {n : ℕ} (h : ∀ j ≤ n, ∑ i ∈ range j, d i ≤ δ) : ∑ j ∈ range n, σ j * d j ≤ σ 0 * δ := by
  have key : ∀ m ≤ n, ∑ j ∈ range m, σ j * d j + σ m * (δ - ∑ i ∈ range m, d i) ≤ σ 0 * δ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have h1 := ih (Nat.le_of_succ_le hm)
      have h2 := mul_le_mul_of_nonneg_right (hσ m.le_succ) (sub_nonneg.2 (h (m + 1) hm))
      rw [sum_range_succ (fun j => σ j * d j)]
      rw [sum_range_succ d] at h2 ⊢
      linarith [h2]
  have := mul_nonneg (hσ0 n) (sub_nonneg.2 (h n le_rfl))
  linarith [key n le_rfl]

/-- The tangent line inequality for the convex function `log (1 + exp x)`. -/
private theorem log_one_add_exp_le (x y : ℝ) :
    log (1 + exp x) ≤ log (1 + exp y) + exp x / (1 + exp x) * (x - y) := by
  set σ := exp x / (1 + exp x) with hσ
  have hx : (0 : ℝ) < 1 + exp x := by positivity
  have hσ0 : 0 ≤ σ := by positivity
  have hσ1 : σ ≤ 1 := (div_le_one hx).2 (by linarith)
  have hconv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (y - x))
    (sub_nonneg.2 hσ1) hσ0 (sub_add_cancel 1 σ)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at hconv
  have hid : 1 - σ + σ * exp (y - x) = (1 + exp y) / (1 + exp x) := by
    rw [hσ, exp_sub]
    have := (exp_pos x).ne'
    field_simp
    ring
  rw [hid] at hconv
  have h := log_le_log (exp_pos _) hconv
  rw [log_exp, log_div (by positivity) hx.ne'] at h
  linarith

/-- If the partial sums of the decreasing sequence `ω 0, …, ω (n - 1)` exceed those of `lam` by at
most `δ`, then `∑ j < n, log (1 + exp (ω j)) ≤ ∑ j < n, log (1 + exp (lam j)) + δ`: this is the
tangent line inequality followed by Abel's inequality. -/
private theorem sum_log_one_add_exp_le {ω lam : ℕ → ℝ} {n : ℕ}
    (hω : ∀ i j, i ≤ j → j < n → ω j ≤ ω i) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ j ≤ n, ∑ i ∈ range j, (ω i - lam i) ≤ δ) :
    ∑ j ∈ range n, log (1 + exp (ω j)) ≤ ∑ j ∈ range n, log (1 + exp (lam j)) + δ := by
  set σ : ℕ → ℝ := fun j => if j < n then exp (ω j) / (1 + exp (ω j)) else 0 with hσ
  have hσ0 (j : ℕ) : 0 ≤ σ j := by
    simp only [hσ]
    split_ifs <;> positivity
  have hsig : Antitone σ := fun i j hij => by
    by_cases hj : j < n
    · simp only [hσ, ite_eq_left (hij.trans_lt hj), ite_eq_left hj]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [exp_le_exp.2 (hω i j hij hj), mul_comm (exp (ω i)) (exp (ω j))]
    · simp only [hσ, ite_eq_right hj]
      exact hσ0 i
  have hσ1 : σ 0 ≤ 1 := by
    simp only [hσ]
    split_ifs
    · exact (div_le_one (by positivity)).2 (by linarith)
    · exact zero_le_one
  have hle : ∑ j ∈ range n, log (1 + exp (ω j)) ≤
      ∑ j ∈ range n, (log (1 + exp (lam j)) + σ j * (ω j - lam j)) := by
    refine sum_le_sum fun j hj => ?_
    simp only [hσ, ite_eq_left (mem_range.1 hj)]
    exact log_one_add_exp_le _ _
  rw [sum_add_distrib] at hle
  linarith [(sum_mul_le_of_antitone hsig hσ0 h).trans (mul_le_of_le_one_left hδ hσ1)]

/-- The decreasing enumeration `ω` of a finite family of real numbers. Its partial sums are sums
of the family over sets of the given cardinality. -/
private theorem exists_antitone_enumeration {κ : Type*} [Fintype κ] (w : κ → ℝ) :
    ∃ ω : ℕ → ℝ, (∀ i j, i ≤ j → j < Fintype.card κ → ω j ≤ ω i) ∧
      (∀ f : ℝ → ℝ, ∑ i, f (w i) = ∑ j ∈ range (Fintype.card κ), f (ω j)) ∧
      ∀ j ≤ Fintype.card κ, ∃ s : Finset κ, #s = j ∧ ∑ i ∈ s, w i = ∑ i ∈ range j, ω i := by
  classical
  set n := Fintype.card κ with hn
  set e₀ : Fin n ≃ κ := (Fintype.equivFin κ).symm
  set e : Fin n ≃ κ := (Tuple.sort fun i => -w (e₀ i)).trans e₀
  have hmono : Antitone fun i : Fin n => w (e i) := fun i j hij =>
    neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -w (e₀ i)) hij)
  refine ⟨fun j => if hj : j < n then w (e ⟨j, hj⟩) else 0, fun i j hij hj => ?_, fun f => ?_,
    fun j hj => ?_⟩
  · simp only [dite_eq_left (hij.trans_lt hj), dite_eq_left hj]
    exact hmono (show (⟨i, hij.trans_lt hj⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
  · rw [← e.sum_comp, ← Fin.sum_univ_eq_sum_range (fun j => f (if hj : j < n then _ else 0))]
    refine sum_congr rfl fun i _ => ?_
    simp only [dite_eq_left i.isLt, Fin.eta]
  · have hinj : Function.Injective fun i : Fin j => e (Fin.castLE hj i) :=
      e.injective.comp (Fin.castLE_injective hj)
    refine ⟨univ.image fun i : Fin j => e (Fin.castLE hj i), ?_, ?_⟩
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    · rw [sum_image hinj.injOn, ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      simp only [dite_eq_left (i.isLt.trans_le hj)]
      rfl

/-- **A modular exponent below a concave function of the cardinality**: if
`c + ∑ i ∈ s, w i ≤ A + ∑ j < |s|, lam j` for every `s`, then
`∑ s, exp (c + ∑ i ∈ s, w i) ≤ exp A * ∏ j < |κ|, (1 + exp (lam j))`.

Informal proof: sort the weights decreasingly and use the tangent line inequality for
`log (1 + exp x)`, followed by Abel's inequality. -/
theorem sum_exp_modular_le {κ : Type*} [Fintype κ] (c A : ℝ) (w : κ → ℝ)
    (lam : ℕ → ℝ) (h : ∀ s : Finset κ, c + ∑ i ∈ s, w i ≤ A + ∑ j ∈ range #s, lam j) :
    ∑ s : Finset κ, exp (c + ∑ i ∈ s, w i) ≤
      exp A * ∏ j ∈ range (Fintype.card κ), (1 + exp (lam j)) := by
  classical
  obtain ⟨ω, hω, hre, hset⟩ := exists_antitone_enumeration w
  have hA : 0 ≤ A - c := by simpa using h ∅
  have hpart : ∀ j ≤ Fintype.card κ, ∑ i ∈ range j, (ω i - lam i) ≤ A - c := fun j hj => by
    obtain ⟨s, hs, hsum⟩ := hset j hj
    have := h s
    rw [hsum, hs] at this
    rw [sum_sub_distrib]
    linarith
  have hprod {β : Type _} (t : Finset β) (v : β → ℝ) :
      ∏ i ∈ t, (1 + exp (v i)) = exp (∑ i ∈ t, log (1 + exp (v i))) := by
    rw [exp_sum]
    exact prod_congr rfl fun i _ => (exp_log (by positivity)).symm
  have hsumexp : ∑ s : Finset κ, exp (c + ∑ i ∈ s, w i) =
      exp (c + ∑ i, log (1 + exp (w i))) := by
    rw [exp_add, exp_sum, prod_congr rfl fun i _ => exp_log (by positivity)]
    rw [prod_one_add, mul_sum, powerset_univ]
    exact sum_congr rfl fun s _ => by rw [exp_add, exp_sum]
  rw [hsumexp, hprod, ← exp_add]
  rw [exp_le_exp, hre fun x => log (1 + exp x)]
  linarith [sum_log_one_add_exp_le hω hA hpart]

/-- **A log-supermodular function below a sorted product**: if `g > 0` is log-supermodular on the
subsets of `κ` and `g s ≤ A * ∏ j < |s|, r j` with `r > 0` antitone, then
`∑ s, g s ≤ A * ∏ j < |κ|, (1 + r j)`.

Informal proof: the sandwich theorem puts a modular function between `log g` and the logarithm of
the bound, which is submodular because it is a concave function of `|s|`; then use
`sum_exp_modular_le`. -/
theorem sum_le_mul_prod_one_add {κ : Type*} [Fintype κ] [DecidableEq κ] {g : Finset κ → ℝ}
    (hg0 : ∀ s, 0 < g s) (hg : ∀ s t, g s * g t ≤ g (s ∪ t) * g (s ∩ t)) {A : ℝ} {r : ℕ → ℝ}
    (hr : Antitone r) (hr0 : ∀ j, 0 < r j) (h : ∀ s, g s ≤ A * ∏ j ∈ range #s, r j) :
    ∑ s, g s ≤ A * ∏ j ∈ range (Fintype.card κ), (1 + r j) := by
  have hA : 0 < A := (hg0 ∅).trans_le (by simpa using h ∅)
  set lam : ℕ → ℝ := fun j => log (r j) with hlamdef
  have hlam : Antitone lam := fun i j hij => log_le_log (hr0 j) (hr hij)
  set F : ℕ → ℝ := fun n => ∑ j ∈ range n, lam j with hF
  -- `F` is concave
  have hconc {m a b : ℕ} (ha : m ≤ a) (hb : m ≤ b) : F (a + b - m) + F m ≤ F a + F b := by
    have h1 : F (a + b - m) = F a + ∑ k ∈ range (b - m), lam (a + k) := by
      rw [hF, show a + b - m = a + (b - m) by omega]
      exact sum_range_add _ _ _
    have h2 : F b = F m + ∑ k ∈ range (b - m), lam (m + k) := by
      conv_lhs => rw [hF, show b = m + (b - m) by omega]
      exact sum_range_add _ _ _
    have h3 : ∑ k ∈ range (b - m), lam (a + k) ≤ ∑ k ∈ range (b - m), lam (m + k) :=
      sum_le_sum fun k _ => hlam (by omega)
    linarith
  have hq (s t : Finset κ) : F #(s ∪ t) + F #(s ∩ t) ≤ F #s + F #t := by
    have hcard := card_union_add_card_inter s t
    rw [show #(s ∪ t) = #s + #t - #(s ∩ t) by omega]
    exact hconc (card_le_card inter_subset_left) (card_le_card inter_subset_right)
  have hbound (s : Finset κ) : log (g s) ≤ log A + F #s := by
    refine (log_le_log (hg0 s) (h s)).trans_eq ?_
    rw [log_mul hA.ne' (prod_pos fun j _ => hr0 j).ne', log_prod fun j _ => (hr0 j).ne']
  obtain ⟨c, w, hcw⟩ := exists_modular_between univ (fun s => log (g s))
    (fun s => log A + F #s)
    (fun s _ t _ => by
      have := log_le_log (mul_pos (hg0 s) (hg0 t)) (hg s t)
      rwa [log_mul (hg0 _).ne' (hg0 _).ne', log_mul (hg0 _).ne' (hg0 _).ne'] at this)
    (fun s _ t _ => by linarith [hq s t])
    (fun s _ => hbound s)
  refine (sum_le_sum fun s _ => (log_le_iff_le_exp (hg0 s)).1 (hcw s (subset_univ _)).1).trans ?_
  refine (sum_exp_modular_le c (log A) w lam fun s => (hcw s (subset_univ _)).2).trans_eq ?_
  rw [exp_log hA]
  congr 1
  exact prod_congr rfl fun j _ => by rw [hlamdef]; exact congrArg _ (exp_log (hr0 j))

end Real

namespace Finset

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/- Below, `S.piecewise (fun c => insert v (y c)) y` adds the point `v` to the sets `y c`,
`c ∈ S`. -/

private theorem piecewise_insert_inf {v : ι} {y y' : κ → Finset ι} (h : ∀ c, v ∉ y c)
    (h' : ∀ c, v ∉ y' c) (S T : Finset κ) :
    S.piecewise (fun c => insert v (y c)) y ⊓ T.piecewise (fun c => insert v (y' c)) y' =
      (S ∩ T).piecewise (fun c => insert v ((y ⊓ y') c)) (y ⊓ y') := by
  funext c
  by_cases hS : c ∈ S <;> by_cases hT : c ∈ T <;>
    simp only [Pi.inf_apply, piecewise, mem_inter, hS, hT, and_self, and_true,
      and_false, ite_true, ite_false]
  exacts [(insert_inter_distrib _ _ _).symm, insert_inter_of_notMem (h' c),
    inter_insert_of_notMem (h c)]

private theorem piecewise_insert_sup (v : ι) (y y' : κ → Finset ι) (S T : Finset κ) :
    S.piecewise (fun c => insert v (y c)) y ⊔ T.piecewise (fun c => insert v (y' c)) y' =
      (S ∪ T).piecewise (fun c => insert v ((y ⊔ y') c)) (y ⊔ y') := by
  funext c
  by_cases hS : c ∈ S <;> by_cases hT : c ∈ T <;>
    simp only [Pi.sup_apply, piecewise, mem_union, hS, hT, or_self, or_true,
      or_false, ite_true, ite_false]
  exacts [(insert_union_distrib _ _ _).symm, insert_union _ _ _, union_insert _ _ _]

/-- Adding a new point to the sets of the copies in `S` adds it to the first `|S|` order
statistics. -/
private theorem filter_lt_card_piecewise_insert [Fintype ι] [Fintype κ] {v : ι}
    {y : κ → Finset ι} (h : ∀ c, v ∉ y c) (S : Finset κ) (j : ℕ) :
    (univ.filter fun i => j < #{c | i ∈ S.piecewise (fun c => insert v (y c)) y c}) =
      if j < #S then insert v (univ.filter fun i => j < #{c | i ∈ y c})
      else univ.filter fun i => j < #{c | i ∈ y c} := by
  have hv : v ∉ univ.filter fun i => j < #{c | i ∈ y c} := by simp [h]
  refine Finset.ext fun i => ?_
  obtain rfl | hi := eq_or_ne i v
  · have hS : ({c | i ∈ S.piecewise (fun c => insert i (y c)) y c} : Finset κ) = S := by
      ext c
      by_cases hc : c ∈ S <;> simp [piecewise, hc, h c]
    rw [mem_filter, hS]
    split_ifs with hj
    exacts [iff_of_true ⟨mem_univ _, hj⟩ (mem_insert_self _ _),
      iff_of_false (fun hj' => hj hj'.2) hv]
  · have hc (c : κ) : i ∈ S.piecewise (fun c => insert v (y c)) y c ↔ i ∈ y c := by
      by_cases hc : c ∈ S <;> simp [piecewise, hc, hi]
    rw [mem_filter]
    simp only [hc]
    split_ifs <;> simp [hi]

/-- **Summing over families of subsets of `insert v u`** is summing over families of subsets of `u`
and over the set of copies which contain `v`. -/
theorem sum_piFinset_powerset_insert {M : Type*} [AddCommMonoid M] [Fintype κ] {u : Finset ι}
    {v : ι} (hv : v ∉ u) (g : (κ → Finset ι) → M) :
    ∑ x ∈ Fintype.piFinset (fun _ : κ => (insert v u).powerset), g x =
      ∑ y ∈ Fintype.piFinset (fun _ : κ => u.powerset),
        ∑ S : Finset κ, g (S.piecewise (fun c => insert v (y c)) y) := by
  rw [← sum_product']
  symm
  refine sum_nbij' (fun p => p.2.piecewise (fun c => insert v (p.1 c)) p.1)
    (fun x => (fun c => (x c).erase v, univ.filter fun c => v ∈ x c))
    (fun p hp => ?_) (fun x hx => ?_) (fun p hp => ?_) (fun x _ => ?_) fun _ _ => rfl
  · simp only [mem_product, Fintype.mem_piFinset, mem_powerset, mem_univ, and_true] at hp ⊢
    intro c
    by_cases h : c ∈ p.2
    · rw [piecewise_eq_of_mem _ _ _ h]
      exact insert_subset_insert _ (hp c)
    · rw [piecewise_eq_of_notMem _ _ _ h]
      exact (hp c).trans (subset_insert _ _)
  · simp only [mem_product, Fintype.mem_piFinset, mem_powerset, mem_univ, and_true] at hx ⊢
    exact fun c => subset_insert_iff.1 (hx c)
  · simp only [mem_product, Fintype.mem_piFinset, mem_powerset, mem_univ, and_true] at hp
    have h (c : κ) : v ∉ p.1 c := fun h => hv (hp c h)
    refine Prod.ext (funext fun c => ?_) (Finset.ext fun c => ?_)
    · by_cases hc : c ∈ p.2 <;> simp [piecewise, hc, h c]
    · by_cases hc : c ∈ p.2 <;> simp [piecewise, hc, h c]
  · funext c
    by_cases h : v ∈ x c <;> simp [piecewise, h]

/-- The marginal over a point of a log-supermodular function is log-supermodular. -/
private theorem marginal_mul_le {u : Finset ι} {v : ι} (hv : v ∉ u) {f : Finset ι → ℝ}
    (hf0 : ∀ s ⊆ insert v u, 0 < f s)
    (hf : ∀ s ⊆ insert v u, ∀ t ⊆ insert v u, f s * f t ≤ f (s ∪ t) * f (s ∩ t))
    {s t : Finset ι} (hs : s ⊆ u) (ht : t ⊆ u) :
    (f s + f (insert v s)) * (f t + f (insert v t)) ≤
      (f (s ∪ t) + f (insert v (s ∪ t))) * (f (s ∩ t) + f (insert v (s ∩ t))) := by
  have hsub {s : Finset ι} (hs : s ⊆ u) : s ⊆ insert v u := hs.trans (subset_insert _ _)
  have hins {s : Finset ι} (hs : s ⊆ u) : insert v s ⊆ insert v u := insert_subset_insert _ hs
  have hnv {s : Finset ι} (hs : s ⊆ u) : v ∉ s := fun h => hv (hs h)
  have hI : s ∩ t ⊆ u := inter_subset_left.trans hs
  have hU : s ∪ t ⊆ u := union_subset hs ht
  have hpos (b : Bool) {s : Finset ι} (hs : s ⊆ u) : 0 ≤ f (cond b (insert v s) s) := by
    cases b
    exacts [(hf0 _ (hsub hs)).le, (hf0 _ (hins hs)).le]
  have key := four_functions_theorem (fun b => f (cond b (insert v s) s))
    (fun b => f (cond b (insert v t) t)) (fun b => f (cond b (insert v (s ∩ t)) (s ∩ t)))
    (fun b => f (cond b (insert v (s ∪ t)) (s ∪ t))) (fun b => hpos b hs) (fun b => hpos b ht)
    (fun b => hpos b hI) (fun b => hpos b hU) (fun a b => ?_) univ univ
  · rw [univ_infs_univ, univ_sups_univ] at key
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at key
    rw [add_comm (f s), add_comm (f t), mul_comm (f (s ∪ t) + _), add_comm (f (s ∩ t)),
      add_comm (f (s ∪ t))]
    exact key
  cases a <;> cases b
  · change f s * f t ≤ f (s ∩ t) * f (s ∪ t)
    exact (hf _ (hsub hs) _ (hsub ht)).trans_eq (mul_comm _ _)
  · change f s * f (insert v t) ≤ f (s ∩ t) * f (insert v (s ∪ t))
    have h := hf _ (hsub hs) _ (hins ht)
    rw [union_insert, inter_insert_of_notMem (hnv hs)] at h
    exact h.trans_eq (mul_comm _ _)
  · change f (insert v s) * f t ≤ f (s ∩ t) * f (insert v (s ∪ t))
    have h := hf _ (hins hs) _ (hsub ht)
    rw [insert_union, insert_inter_of_notMem (hnv ht)] at h
    exact h.trans_eq (mul_comm _ _)
  · change f (insert v s) * f (insert v t) ≤ f (insert v (s ∩ t)) * f (insert v (s ∪ t))
    have h := hf _ (hins hs) _ (hins ht)
    rw [← insert_union_distrib, ← insert_inter_distrib] at h
    exact h.trans_eq (mul_comm _ _)

variable [Fintype κ] {u : Finset ι} {v : ι} {f : Finset ι → ℝ} {g : (κ → Finset ι) → ℝ}

omit [Fintype κ] in
private theorem piecewise_insert_subset {y : κ → Finset ι} (hy : ∀ c, y c ⊆ u) (S : Finset κ)
    (c : κ) : S.piecewise (fun c => insert v (y c)) y c ⊆ insert v u := by
  by_cases h : c ∈ S
  · rw [piecewise_eq_of_mem _ _ _ h]
    exact insert_subset_insert _ (hy c)
  · rw [piecewise_eq_of_notMem _ _ _ h]
    exact (hy c).trans (subset_insert _ _)

/-- Summing over which copies contain `v` preserves log-supermodularity (four functions theorem). -/
private theorem sum_piecewise_insert_mul_le (hv : v ∉ u)
    (hg0 : ∀ x, (∀ c, x c ⊆ insert v u) → 0 < g x)
    (hg : ∀ x y, (∀ c, x c ⊆ insert v u) → (∀ c, y c ⊆ insert v u) →
      g x * g y ≤ g (x ⊔ y) * g (x ⊓ y))
    {y y' : κ → Finset ι} (hy : ∀ c, y c ⊆ u) (hy' : ∀ c, y' c ⊆ u) :
    (∑ S : Finset κ, g (S.piecewise (fun c => insert v (y c)) y)) *
        ∑ S : Finset κ, g (S.piecewise (fun c => insert v (y' c)) y') ≤
      (∑ S : Finset κ, g (S.piecewise (fun c => insert v ((y ⊔ y') c)) (y ⊔ y'))) *
        ∑ S : Finset κ, g (S.piecewise (fun c => insert v ((y ⊓ y') c)) (y ⊓ y')) := by
  have hyv (c : κ) : v ∉ y c := fun h => hv (hy c h)
  have hyv' (c : κ) : v ∉ y' c := fun h => hv (hy' c h)
  have hmeet (c : κ) : (y ⊓ y') c ⊆ u := inter_subset_left.trans (hy c)
  have hjoin (c : κ) : (y ⊔ y') c ⊆ u := union_subset (hy c) (hy' c)
  have hpos {y : κ → Finset ι} (hy : ∀ c, y c ⊆ u) (S : Finset κ) :
      0 ≤ g (S.piecewise (fun c => insert v (y c)) y) :=
    (hg0 _ (piecewise_insert_subset hy S)).le
  have key := four_functions_theorem
    (fun S : Finset κ => g (S.piecewise (fun c => insert v (y c)) y))
    (fun S : Finset κ => g (S.piecewise (fun c => insert v (y' c)) y'))
    (fun S : Finset κ => g (S.piecewise (fun c => insert v ((y ⊓ y') c)) (y ⊓ y')))
    (fun S : Finset κ => g (S.piecewise (fun c => insert v ((y ⊔ y') c)) (y ⊔ y')))
    (hpos hy) (hpos hy') (hpos hmeet) (hpos hjoin) (fun S T => by
      refine (hg _ _ (piecewise_insert_subset hy S) (piecewise_insert_subset hy' T)).trans_eq ?_
      rw [piecewise_insert_inf hyv hyv', piecewise_insert_sup, mul_comm]) univ univ
  rw [univ_infs_univ, univ_sups_univ] at key
  exact key.trans_eq (mul_comm _ _)

variable [Fintype ι]

/-- The marginal over which copies contain `v` stays below the product of `s ↦ f s + f (s ∪ v)`
over the order statistics. -/
private theorem sum_piecewise_insert_le_prod (hv : v ∉ u)
    (hf0 : ∀ s ⊆ insert v u, 0 < f s)
    (hf : ∀ s ⊆ insert v u, ∀ t ⊆ insert v u, f s * f t ≤ f (s ∪ t) * f (s ∩ t))
    (hg0 : ∀ x, (∀ c, x c ⊆ insert v u) → 0 < g x)
    (hg : ∀ x y, (∀ c, x c ⊆ insert v u) → (∀ c, y c ⊆ insert v u) →
      g x * g y ≤ g (x ⊔ y) * g (x ⊓ y))
    (hgf : ∀ x, (∀ c, x c ⊆ insert v u) →
      g x ≤ ∏ j ∈ range (Fintype.card κ), f {v | j < #{c | v ∈ x c}})
    {y : κ → Finset ι} (hy : ∀ c, y c ⊆ u) :
    ∑ S : Finset κ, g (S.piecewise (fun c => insert v (y c)) y) ≤
      ∏ j ∈ range (Fintype.card κ),
        (f (univ.filter fun i => j < #{c | i ∈ y c}) +
          f (insert v (univ.filter fun i => j < #{c | i ∈ y c}))) := by
  have hyv (c : κ) : v ∉ y c := fun h => hv (hy c h)
  set L : ℕ → Finset ι := fun j => {i | j < #{c | i ∈ y c}} with hL
  have hLu (j : ℕ) : L j ⊆ u := fun i hi => by
    obtain ⟨c, hc⟩ := card_pos.1 (Nat.zero_lt_of_lt (mem_filter.1 hi).2)
    exact hy c (mem_filter.1 hc).2
  have hsub (j : ℕ) : L j ⊆ insert v u := (hLu j).trans (subset_insert _ _)
  have hins (j : ℕ) : insert v (L j) ⊆ insert v u := insert_subset_insert _ (hLu j)
  have hnv (j : ℕ) : v ∉ L j := fun h => hv (hLu j h)
  set r : ℕ → ℝ := fun j => f (insert v (L j)) / f (L j) with hr
  have hr0 (j : ℕ) : 0 < r j := div_pos (hf0 _ (hins j)) (hf0 _ (hsub j))
  have hranti : Antitone r := fun i j hij => by
    have hLij : L j ⊆ L i := antitone_filter_lt_card univ y hij
    have h := hf _ (hins j) _ (hsub i)
    rw [insert_union, union_eq_right.2 hLij, insert_inter_of_notMem (hnv i),
      inter_eq_left.2 hLij] at h
    simp only [hr]
    rwa [div_le_div_iff₀ (hf0 _ (hsub j)) (hf0 _ (hsub i))]
  have hbound (S : Finset κ) : g (S.piecewise (fun c => insert v (y c)) y) ≤
      (∏ j ∈ range (Fintype.card κ), f (L j)) * ∏ j ∈ range #S, r j := by
    refine (hgf _ (piecewise_insert_subset hy S)).trans_eq ?_
    have h (j : ℕ) : f {i | j < #{c | i ∈ S.piecewise (fun c => insert v (y c)) y c}} =
        f (L j) * if j ∈ range #S then r j else 1 := by
      rw [filter_lt_card_piecewise_insert hyv]
      simp only [mem_range]
      split_ifs
      exacts [(mul_div_cancel₀ _ (hf0 _ (hsub j)).ne').symm, (mul_one _).symm]
    simp only [h]
    rw [prod_mul_distrib, prod_ite_mem, inter_eq_right.2 (range_subset_range.2 (card_le_univ S))]
  refine (Real.sum_le_mul_prod_one_add (fun S => hg0 _ (piecewise_insert_subset hy S))
    (fun S T => ?_) hranti hr0 hbound).trans_eq ?_
  · refine (hg _ _ (piecewise_insert_subset hy S) (piecewise_insert_subset hy T)).trans_eq ?_
    rw [piecewise_insert_inf hyv hyv, piecewise_insert_sup, sup_idem, inf_idem]
  · rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    simp only [hr]
    rw [mul_add, mul_one, mul_div_cancel₀ _ (hf0 _ (hsub j)).ne']

/-- **Ruozzi's inequality**: let `f > 0` be log-supermodular on the subsets of `u`, and let `g > 0`
be log-supermodular on families `x : κ → Finset ι` of subsets of `u`, with
`g x ≤ ∏ j < |κ|, f {v | j < #{c | v ∈ x c}}`.  Then `∑ x, g x ≤ (∑ s ⊆ u, f s) ^ |κ|`.

Informal proof: induct on `u`.  Summing `g` over which copies contain the point `v` keeps it
log-supermodular (four functions theorem) and keeps it below the product of
`s ↦ f s + f (s ∪ v)` over the order statistics, by `Real.sum_le_mul_prod_one_add`. -/
theorem sum_le_pow_sum_of_le_prod_filter_lt_card (u : Finset ι) (f : Finset ι → ℝ)
    (g : (κ → Finset ι) → ℝ)
    (hf0 : ∀ s ⊆ u, 0 < f s) (hf : ∀ s ⊆ u, ∀ t ⊆ u, f s * f t ≤ f (s ∪ t) * f (s ∩ t))
    (hg0 : ∀ x, (∀ c, x c ⊆ u) → 0 < g x)
    (hg : ∀ x y, (∀ c, x c ⊆ u) → (∀ c, y c ⊆ u) → g x * g y ≤ g (x ⊔ y) * g (x ⊓ y))
    (hgf : ∀ x, (∀ c, x c ⊆ u) →
      g x ≤ ∏ j ∈ range (Fintype.card κ), f {v | j < #{c | v ∈ x c}}) :
    ∑ x ∈ Fintype.piFinset (fun _ : κ => u.powerset), g x ≤
      (∑ s ∈ u.powerset, f s) ^ Fintype.card κ := by
  induction u using Finset.induction_on generalizing f g with
  | empty =>
    have h1 : Fintype.piFinset (fun _ : κ => (∅ : Finset ι).powerset) = {fun _ => ∅} := by
      rw [powerset_empty, Fintype.piFinset_singleton]
    rw [h1, sum_singleton, powerset_empty, sum_singleton]
    refine (hgf _ fun _ => subset_rfl).trans_eq ?_
    simp
  | @insert v u hv ih =>
    have hsub {s : Finset ι} (hs : s ⊆ u) : s ⊆ insert v u := hs.trans (subset_insert _ _)
    have hins {s : Finset ι} (hs : s ⊆ u) : insert v s ⊆ insert v u := insert_subset_insert _ hs
    have hfsum : ∑ s ∈ (insert v u).powerset, f s =
        ∑ s ∈ u.powerset, (f s + f (insert v s)) := by
      rw [sum_powerset_insert hv, sum_add_distrib]
    rw [sum_piFinset_powerset_insert hv, hfsum]
    exact ih (fun s => f s + f (insert v s)) _
      (fun s hs => add_pos (hf0 _ (hsub hs)) (hf0 _ (hins hs)))
      (fun s hs t ht => marginal_mul_le hv hf0 hf hs ht)
      (fun y hy => sum_pos (fun S _ => hg0 _ (piecewise_insert_subset hy S)) univ_nonempty)
      (fun y y' hy hy' => sum_piecewise_insert_mul_le hv hg0 hg hy hy')
      fun y hy => sum_piecewise_insert_le_prod hv hf0 hf hg0 hg hgf hy

end Finset
