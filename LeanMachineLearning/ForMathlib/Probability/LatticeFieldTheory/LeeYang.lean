/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Complex.AsanoContraction
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Probability.Moments.Variance

/-!
# The Lee–Yang circle theorem

For an Ising model on a finite set of sites, with ferromagnetic couplings on any set of bonds,
the partition function does not vanish when all the fields have positive real part. In the
fugacity of a uniform field, all the zeros lie on the unit circle.

The proof is by Asano contraction: the polynomial `∑_S (∏_{x ∈ S} z x) ∏_{e cut by S} a e`, with
`|a e| ≤ 1`, has no zero on the open polydisc, because this holds for each single bond and is
preserved by coefficientwise products (`TauCeti.sum_powerset_prod_mul_prod_ne_zero`).

Tau Ceti's `TauCeti.LatticeFieldTheory.leeYang` is the nonvanishing in fields of positive real part
for nonnegative pair couplings. Here the weights of the bonds may also be negative, and the zeros in
the fugacity of a uniform field are described.

## Main results

* `Ising.sum_prod_mul_prod_cut_ne_zero`: the multivariate theorem, for weights in `[-1, 1]`.
* `Ising.norm_eq_one_of_sum_pow_card_mul_prod_cut_eq_zero`: the zeros in the fugacity lie on the
  unit circle.
* `Ising.exists_sum_pow_card_mul_prod_cut_eq_prod`: the factorisation over zeros on the circle.
* `Ising.log_sum_pow_card_mul_prod_cut_eq`: for weights in `[0, 1]`, the logarithm of
  the generating polynomial as a sum of `log (1 - 4 t / (1 + t)² λₓ)` with `λₓ ∈ [0, 1]`.
* `Ising.sum_exp_ne_zero_of_re_field_pos`: the partition function of a ferromagnet in fields of
  positive real part does not vanish.

## References

* T. D. Lee and C. N. Yang, *Statistical theory of equations of state and phase transitions. II*,
  Phys. Rev. 87 (1952), 410–419.
* T. Asano, *Theorems on the partition functions of the Heisenberg ferromagnets*, J. Phys. Soc.
  Japan 29 (1970), 350–359.

The statement of the multivariate theorem is adapted from
<https://github.com/DavetheSlayer/3d-ising-formalization-evidence> at commit
`3c6e9293e33e4cb5f704ebbdc4cbae9515d0adb4`, file
`Ising/Shared/Pressure/LeeYang/LeeYangCircle.lean` (`gasMv_ne_zero`), generalised from one bond
weight on the cubic lattice to arbitrary bonds and weights.
-/

public section

open Finset Polynomial

namespace Ising

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A bond `s(u, v)` is not cut by `S` exactly when `u` and `v` are on the same side. -/
private lemma forall_mem_iff_mem_iff (S : Finset V) (u v : V) :
    (∀ x ∈ s(u, v), ∀ y ∈ s(u, v), (x ∈ S ↔ y ∈ S)) ↔ (u ∈ S ↔ v ∈ S) := by
  simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  tauto

omit [Fintype V] [DecidableEq V] in
/-- The generating polynomial without bonds has no zero on the open polydisc. -/
private lemma prod_one_add_ne_zero (t : Finset V) {z : V → ℂ} (hz : ∀ x, ‖z x‖ < 1) :
    ∏ x ∈ t, (1 + z x) ≠ 0 := by
  refine prod_ne_zero_iff.2 fun x _ h0 ↦ ?_
  have h1 : z x = -1 := by linear_combination h0
  simpa [h1] using hz x

/-- The generating polynomial of one bond has no zero on the open polydisc. -/
private lemma sum_cut_mul_prod_ne_zero (e : Sym2 V) {a : ℝ} (ha : |a| ≤ 1) {z : V → ℂ}
    (hz : ∀ x, ‖z x‖ < 1) :
    ∑ S ∈ (univ : Finset V).powerset,
      (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1 else (a : ℂ)) * ∏ x ∈ S, z x ≠ 0 := by
  induction e using Sym2.ind with
  | _ u v =>
  simp only [forall_mem_iff_mem_iff _ u v]
  rcases eq_or_ne u v with rfl | huv
  · simpa only [iff_self, ite_true, one_mul, prod_one_add] using prod_one_add_ne_zero univ hz
  set t : Finset V := (univ.erase v).erase u with ht
  have hvt : v ∉ t := by simp [ht]
  have hut : u ∉ insert v t := by simp [ht, huv]
  have huniv : (univ : Finset V) = insert u (insert v t) := by
    ext w
    simp only [ht, mem_univ, mem_insert, mem_erase, and_true, true_iff]
    tauto
  have hfactor : ∑ S ∈ (univ : Finset V).powerset,
      (if (u ∈ S ↔ v ∈ S) then 1 else (a : ℂ)) * ∏ x ∈ S, z x =
      (1 + a * z u + a * z v + z u * z v) * ∏ x ∈ t, (1 + z x) := by
    rw [huniv, sum_powerset_insert hut, sum_powerset_insert hvt, sum_powerset_insert hvt,
      prod_one_add, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun S hS ↦ ?_
    have hvS : v ∉ S := fun h ↦ hvt (mem_powerset.1 hS h)
    have huS : u ∉ S := fun h ↦ hut (mem_insert_of_mem (mem_powerset.1 hS h))
    have huS' : u ∉ insert v S := by simp [huv, huS]
    rw [prod_insert hvS, prod_insert huS, prod_insert huS', prod_insert hvS]
    simp only [huS, hvS, huv, huv.symm, mem_insert, or_false, or_true, iff_true, iff_false,
      not_true, ite_true, ite_false]
    ring
  rw [hfactor]
  exact mul_ne_zero (TauCeti.one_add_mul_add_mul_add_mul_ne_zero ha (hz u) (hz v))
    (prod_one_add_ne_zero t hz)

/-- **The Lee–Yang theorem, multivariate form.** With weights `a e ∈ [-1, 1]` on the bonds cut by
`S`, the generating polynomial of the sets of sites has no zero on the open polydisc. -/
theorem sum_prod_mul_prod_cut_ne_zero (E : Finset (Sym2 V)) (a : Sym2 V → ℝ)
    (ha : ∀ e ∈ E, |a e| ≤ 1) (z : V → ℂ) (hz : ∀ x, ‖z x‖ < 1) :
    ∑ S : Finset V, (∏ x ∈ S, z x) *
      ∏ e ∈ E, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1 else (a e : ℂ)) ≠ 0 := by
  have h := TauCeti.sum_powerset_prod_mul_prod_ne_zero (s := univ) E
    (c := fun e S ↦ if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1 else (a e : ℂ))
    (fun e he _ hw ↦ sum_cut_mul_prod_ne_zero e (ha e he) fun x ↦ hw x (mem_univ x))
    fun x _ ↦ hz x
  simpa only [powerset_univ, mul_comm] using h

/-- **The Lee–Yang circle theorem.** With a common fugacity `t` on all the sites, every zero lies
on the unit circle. -/
theorem norm_eq_one_of_sum_pow_card_mul_prod_cut_eq_zero (E : Finset (Sym2 V)) (a : Sym2 V → ℝ)
    (ha : ∀ e ∈ E, |a e| ≤ 1) {t : ℂ}
    (ht : ∑ S : Finset V, t ^ #S *
      ∏ e ∈ E, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1 else (a e : ℂ)) = 0) :
    ‖t‖ = 1 := by
  have key (t : ℂ) (ht1 : ‖t‖ < 1) : ∑ S : Finset V, t ^ #S *
      ∏ e ∈ E, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1 else (a e : ℂ)) ≠ 0 := by
    simpa using sum_prod_mul_prod_cut_ne_zero E a ha (fun _ ↦ t) fun _ ↦ ht1
  refine le_antisymm (le_of_not_gt fun h1 ↦ ?_) (le_of_not_gt fun h1 ↦ key t h1 ht)
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h1
    exact absurd h1 (by norm_num)
  refine key t⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1) ?_
  -- Complementing the set of sites does not change the set of cut bonds.
  have h : ∑ S : Finset V, t⁻¹ ^ #S *
        ∏ e ∈ E, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1 else (a e : ℂ)) =
      t⁻¹ ^ Fintype.card V * ∑ S : Finset V, t ^ #S *
        ∏ e ∈ E, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1 else (a e : ℂ)) := by
    rw [mul_sum]
    refine Fintype.sum_equiv ⟨compl, compl, compl_compl, compl_compl⟩ _ _ fun S ↦ ?_
    have hcard : t⁻¹ ^ #S = t⁻¹ ^ Fintype.card V * t ^ #Sᶜ := by
      rw [← card_add_card_compl S, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ ht0, one_pow,
        mul_one]
    simp only [Equiv.coe_fn_mk, mem_compl, not_iff_not, hcard, mul_assoc]
  rw [h, ht, mul_zero]

omit [DecidableEq V] in
/-- A multiset with as many elements as `V` is the image of `V` under some function. -/
private lemma exists_univ_val_map_eq {α : Type*} (s : Multiset α) (hs : s.card = Fintype.card V) :
    ∃ f : V → α, (univ : Finset V).val.map f = s := by
  induction s using Quot.inductionOn with
  | _ l =>
    let e : V ≃ Fin l.length := Fintype.equivFinOfCardEq (by simpa using hs.symm)
    refine ⟨l.get ∘ e, ?_⟩
    rw [← Multiset.map_map, show (univ : Finset V).val.map e = (univ : Finset (Fin _)).val from
      congrArg Finset.val (map_univ_equiv e), Fin.univ_val_map, List.ofFn_get]
    rfl

/-- **The Lee–Yang factorisation** of the fugacity polynomial: for real weights of modulus at most
one it is `∏ x, (t - r x)` with all `r x` on the unit circle. -/
theorem exists_sum_pow_card_mul_prod_cut_eq_prod (E : Finset (Sym2 V)) (a : Sym2 V → ℝ)
    (ha : ∀ e ∈ E, |a e| ≤ 1) :
    ∃ r : V → ℂ, (∀ x, ‖r x‖ = 1) ∧ ∀ t : ℂ, ∑ S : Finset V, t ^ #S *
      ∏ e ∈ E, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1 else (a e : ℂ)) =
      ∏ x, (t - r x) := by
  set c : Finset V → ℝ := fun S ↦
    ∏ e ∈ E, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1 else a e) with hc
  have hcu : c univ = 1 := prod_eq_one fun e _ ↦ ite_eq_left (by simp)
  set P : ℂ[X] := ∑ S : Finset V, C (c S : ℂ) * X ^ #S with hP
  have heval (t : ℂ) : P.eval t = ∑ S : Finset V, t ^ #S *
      ∏ e ∈ E, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1 else (a e : ℂ)) := by
    simp only [hP, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, hc, Complex.ofReal_prod,
      apply_ite Complex.ofReal, Complex.ofReal_one, mul_comm]
  have hdeg : P.natDegree ≤ Fintype.card V :=
    natDegree_sum_le_of_forall_le _ _ fun S _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (card_le_univ S)
  have hcoeff : P.coeff (Fintype.card V) = 1 := by
    rw [hP, finsetSum_coeff, sum_eq_single univ]
    · simp [hcu]
    · intro S _ hS
      rw [coeff_C_mul_X_pow, ite_eq_right]
      exact fun h ↦ hS ((card_eq_iff_eq_univ S).1 h.symm)
    · simp
  have hmonic : P.Monic := monic_of_natDegree_le_of_coeff_eq_one _ hdeg hcoeff
  have hsplit : P.Splits := IsAlgClosed.splits P
  obtain ⟨r, hr⟩ := exists_univ_val_map_eq (V := V) P.roots (by
    rw [← hsplit.natDegree_eq_card_roots,
      natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hcoeff]; exact one_ne_zero)])
  refine ⟨r, fun x ↦ ?_, fun t ↦ ?_⟩
  · refine norm_eq_one_of_sum_pow_card_mul_prod_cut_eq_zero E a ha ?_
    rw [← heval]
    refine (mem_roots'.1 ?_).2
    rw [← hr]
    exact Multiset.mem_map_of_mem r (mem_univ x)
  · rw [← heval]
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic hmonic, ← hr, Multiset.map_map]
    rw [eval_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun x _ ↦ by simp)

/-- The squared distance from a real number to a point of the unit circle. -/
private lemma sq_norm_ofReal_sub_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) - z‖ ^ 2 = (1 + t) ^ 2 * (1 - 4 * t / (1 + t) ^ 2 * ((1 + z.re) / 2)) := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have h2 : (1 + t) ^ 2 * (1 - 4 * t / (1 + t) ^ 2 * ((1 + z.re) / 2)) =
      (1 + t) ^ 2 - 2 * t * (1 + z.re) := by
    have : (1 + t) ≠ 0 := by positivity
    field_simp
    ring
  rw [h2, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  linear_combination h1

/-- **The fugacity polynomial through its Lee–Yang zeros.** For nonnegative weights and zeros
`r x = exp (i θₓ)`, the numbers `lam x = (1 + Re (r x)) / 2 = cos² (θₓ / 2)` satisfy
`log P t = ∑ₓ (log (1 + t) + log (1 - 4 t / (1 + t)² * lam x) / 2)` for all `t ≥ 0`. -/
theorem log_sum_pow_card_mul_prod_cut_eq (E : Finset (Sym2 V)) (a : Sym2 V → ℝ)
    (ha0 : ∀ e ∈ E, 0 ≤ a e)
    {r : V → ℂ} (hr1 : ∀ x, ‖r x‖ = 1) (hr : ∀ t : ℂ, ∑ S : Finset V, t ^ #S *
      ∏ e ∈ E, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1 else (a e : ℂ)) =
      ∏ x, (t - r x)) {t : ℝ} (ht : 0 ≤ t) :
    (∀ x, 0 < 1 - 4 * t / (1 + t) ^ 2 * ((1 + (r x).re) / 2)) ∧
      Real.log (∑ S : Finset V, t ^ #S *
        ∏ e ∈ E, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1 else a e)) =
      ∑ x, (Real.log (1 + t) +
        Real.log (1 - 4 * t / (1 + t) ^ 2 * ((1 + (r x).re) / 2)) / 2) := by
  set Z := ∑ S : Finset V, t ^ #S *
    ∏ e ∈ E, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1 else a e) with hZ
  have hZpos : 0 < Z := by
    refine sum_pos' (fun S _ ↦ mul_nonneg (pow_nonneg ht _) (prod_nonneg fun e he ↦ ?_))
      ⟨∅, mem_univ _, ?_⟩
    · split_ifs
      exacts [zero_le_one, ha0 e he]
    · simp
  have hZP : ∏ x, ((t : ℂ) - r x) = Z := by
    rw [← hr, hZ, Complex.ofReal_sum]
    refine sum_congr rfl fun S _ ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod,
      apply_ite Complex.ofReal, Complex.ofReal_one]
  have hfac (x : V) := sq_norm_ofReal_sub_of_norm_eq_one (hr1 x) ht
  have hsq : Z ^ 2 = ∏ x, ‖(t : ℂ) - r x‖ ^ 2 := by
    rw [prod_pow, ← norm_prod, hZP, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hne (x : V) : ‖(t : ℂ) - r x‖ ^ 2 ≠ 0 := by
    intro h0
    exact (pow_pos hZpos 2).ne' (hsq.trans (prod_eq_zero (mem_univ x) h0))
  have hpos (x : V) : 0 < 1 - 4 * t / (1 + t) ^ 2 * ((1 + (r x).re) / 2) :=
    pos_of_mul_pos_right (hfac x ▸ (sq_nonneg _).lt_of_ne' (hne x)) (sq_nonneg _)
  refine ⟨hpos, ?_⟩
  have h := congrArg Real.log hsq
  rw [Real.log_pow, Real.log_prod fun x _ ↦ hne x] at h
  have h' (x : V) : Real.log (‖(t : ℂ) - r x‖ ^ 2) =
      2 * (Real.log (1 + t) + Real.log (1 - 4 * t / (1 + t) ^ 2 * ((1 + (r x).re) / 2)) / 2) := by
    rw [hfac, Real.log_mul (by positivity) (hpos x).ne', Real.log_pow, Nat.cast_ofNat]
    ring
  rw [sum_congr rfl fun x _ ↦ h' x, ← mul_sum, Nat.cast_ofNat] at h
  exact mul_left_cancel₀ two_ne_zero h

/-- The partition function in arbitrary fields as a polynomial in the fugacities: a configuration
is the set `S` of its minus spins, which pays on the bonds that `S` cuts. -/
theorem sum_exp_eq_mul_sum_prod_mul_prod_cut (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (h : V → ℂ) :
    ∑ s : V → ℤˣ, Complex.exp (∑ e ∈ E, (J e : ℂ) * (e.map fun x ↦ ((s x : ℤ) : ℂ)).mul +
        ∑ x, h x * (s x : ℤ)) =
      Complex.exp (∑ e ∈ E, (J e : ℂ) + ∑ x, h x) *
        ∑ S : Finset V, (∏ x ∈ S, Complex.exp (-2 * h x)) *
          ∏ e ∈ E, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1
            else (Real.exp (-2 * J e) : ℂ)) := by
  let σ : Finset V ≃ (V → ℤˣ) :=
    { toFun := fun S x ↦ if x ∈ S then -1 else 1
      invFun := fun s ↦ {x | s x = -1}
      left_inv := fun S ↦ by
        ext x
        by_cases hx : x ∈ S <;> simp [hx, show (1 : ℤˣ) ≠ -1 by decide]
      right_inv := fun s ↦ by
        funext x
        rcases Int.units_eq_one_or (s x) with hx | hx <;>
          simp [hx, show (1 : ℤˣ) ≠ -1 by decide] }
  have hbond (S : Finset V) (e : Sym2 V) :
      Complex.exp ((J e : ℂ) * (e.map fun x ↦ ((σ S x : ℤ) : ℂ)).mul) =
        Complex.exp (J e) * if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1
          else (Real.exp (-2 * J e) : ℂ) := by
    induction e using Sym2.ind with
    | _ u v =>
    simp only [forall_mem_iff_mem_iff S u v, Sym2.map_mk, Sym2.mul_mk]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp [σ, hu, hv, ← Complex.exp_add, show (J s(u, v) : ℂ) + -(2 * J s(u, v)) =
        -J s(u, v) by ring]
  have hfield (S : Finset V) : Complex.exp (∑ x, h x * (σ S x : ℤ)) =
      Complex.exp (∑ x, h x) * ∏ x ∈ S, Complex.exp (-2 * h x) := by
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    rw [← univ_inter S, ← sum_ite_mem, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ S <;> simp [σ, hx]
    ring
  rw [← σ.sum_comp, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_sum E, Complex.exp_sum E, hfield]
  simp only [hbond, prod_mul_distrib]
  ring

/-- **The partition function of a ferromagnet in fields of positive real part does not vanish.** -/
theorem sum_exp_ne_zero_of_re_field_pos (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (h : V → ℂ) (hh : ∀ x, 0 < (h x).re) :
    ∑ s : V → ℤˣ, Complex.exp (∑ e ∈ E, (J e : ℂ) * (e.map fun x ↦ ((s x : ℤ) : ℂ)).mul +
      ∑ x, h x * (s x : ℤ)) ≠ 0 := by
  rw [sum_exp_eq_mul_sum_prod_mul_prod_cut]
  refine mul_ne_zero (Complex.exp_ne_zero _) (sum_prod_mul_prod_cut_ne_zero E _ (fun e he ↦ ?_)
    (fun x ↦ Complex.exp (-2 * h x)) fun x ↦ ?_)
  · rw [Real.abs_exp]
    exact Real.exp_le_one_iff.2 (by linarith [hJ e he])
  · rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.2 (by simpa using hh x)

/-- **The ferromagnet in a uniform real field through its Lee–Yang zeros** `r x`, those of the
polynomial with the cut weights `exp (-2 J e)`: the numbers `(1 + Re (r x)) / 2 ∈ [0, 1]` depend
on the couplings only, and `h` enters through `cosh h`. -/
theorem log_sum_exp_field_eq (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    {r : V → ℂ} (hr1 : ∀ x, ‖r x‖ = 1) (hr : ∀ t : ℂ, ∑ S : Finset V, t ^ #S *
      ∏ e ∈ E, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1
        else (Real.exp (-2 * J e) : ℂ)) = ∏ x, (t - r x)) (h : ℝ) :
    (∀ x, 0 < 1 - (1 + (r x).re) / 2 / Real.cosh h ^ 2) ∧
      Real.log (∑ s : V → ℤˣ, Real.exp (∑ e ∈ E, J e * (e.map fun x ↦ ((s x : ℤ) : ℝ)).mul +
        h * ∑ x, ((s x : ℤ) : ℝ))) =
      ∑ e ∈ E, J e + ∑ x, (Real.log (2 * Real.cosh h) +
        Real.log (1 - (1 + (r x).re) / 2 / Real.cosh h ^ 2) / 2) := by
  set lam : V → ℝ := fun x ↦ (1 + (r x).re) / 2 with hlam
  change (∀ x, 0 < 1 - lam x / Real.cosh h ^ 2) ∧ _ = ∑ e ∈ E, J e +
    ∑ x, (Real.log (2 * Real.cosh h) + Real.log (1 - lam x / Real.cosh h ^ 2) / 2)
  set t := Real.exp (-2 * h) with ht
  have hcosh : 2 * Real.cosh h = Real.exp h * (1 + t) := by
    rw [Real.cosh_eq, mul_add, mul_one, ht, ← Real.exp_add,
      show h + -2 * h = -h by ring]
    ring
  have hw (x : V) : 4 * t / (1 + t) ^ 2 * lam x = lam x / Real.cosh h ^ 2 := by
    have h2 : Real.exp h ^ 2 * t = 1 := by
      rw [ht, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      ring_nf
    have h3 : 4 * t / (1 + t) ^ 2 = 1 / Real.cosh h ^ 2 := by
      have h4 : (1 + t) ≠ 0 := by positivity
      rw [div_eq_div_iff (pow_ne_zero 2 h4) (pow_ne_zero 2 (Real.cosh_pos h).ne')]
      have h5 : Real.cosh h = Real.exp h * (1 + t) / 2 := by rw [← hcosh]; ring
      rw [h5]
      linear_combination (1 + t) ^ 2 * h2
    rw [h3, one_div_mul_eq_div]
  have H := log_sum_pow_card_mul_prod_cut_eq E (fun e ↦ Real.exp (-2 * J e))
    (fun _ _ ↦ (Real.exp_pos _).le) hr1 hr (t := t) (Real.exp_pos _).le
  simp only [show ∀ x, (1 + (r x).re) / 2 = lam x from fun _ ↦ rfl] at H
  obtain ⟨hpos, hlog⟩ := H
  refine ⟨fun x ↦ hw x ▸ hpos x, ?_⟩
  set Z := ∑ S : Finset V, t ^ #S *
    ∏ e ∈ E, (if ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S) then 1 else Real.exp (-2 * J e)) with hZ
  have hZpos : 0 < Z := by
    refine sum_pos' (fun S _ ↦ mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
      (prod_nonneg fun e _ ↦ by split_ifs <;> positivity)) ⟨∅, mem_univ _, ?_⟩
    simp
  have hexp : ∑ s : V → ℤˣ, Real.exp (∑ e ∈ E, J e * (e.map fun x ↦ ((s x : ℤ) : ℝ)).mul +
        h * ∑ x, ((s x : ℤ) : ℝ)) =
      Real.exp (∑ e ∈ E, J e + Fintype.card V * h) * Z := by
    have hmul (s : V → ℤˣ) (e : Sym2 V) :
        (((e.map fun x ↦ ((s x : ℤ) : ℝ)).mul : ℝ) : ℂ) =
          (e.map fun x ↦ ((s x : ℤ) : ℂ)).mul := by
      induction e using Sym2.ind with
      | _ u v => simp
    have hc := sum_exp_eq_mul_sum_prod_mul_prod_cut E J fun _ ↦ (h : ℂ)
    apply Complex.ofReal_injective
    simp only [hZ, ht, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_prod, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_intCast, hmul, mul_sum (s := univ) (a := (h : ℂ))] at hc ⊢
    simpa only [sum_const, card_univ, nsmul_eq_mul, prod_const] using hc
  rw [hexp, Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp, hlog]
  simp only [hw, hcosh, Real.log_mul (Real.exp_pos h).ne'
    (show (1 + t) ≠ 0 by positivity), Real.log_exp, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul]
  ring

/-- **The ferromagnet in a uniform real field**: there are `lam x ∈ [0, 1]`, depending on the
couplings only, through which the partition function is expressed for every `h`. -/
theorem exists_log_sum_exp_field_eq (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) :
    ∃ lam : V → ℝ, (∀ x, lam x ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ h : ℝ,
      (∀ x, 0 < 1 - lam x / Real.cosh h ^ 2) ∧
      Real.log (∑ s : V → ℤˣ, Real.exp (∑ e ∈ E, J e * (e.map fun x ↦ ((s x : ℤ) : ℝ)).mul +
        h * ∑ x, ((s x : ℤ) : ℝ))) =
      ∑ e ∈ E, J e +
        ∑ x, (Real.log (2 * Real.cosh h) + Real.log (1 - lam x / Real.cosh h ^ 2) / 2) := by
  obtain ⟨r, hr1, hr⟩ := exists_sum_pow_card_mul_prod_cut_eq_prod E
    (fun e ↦ Real.exp (-2 * J e)) fun e he ↦ (Real.abs_exp _).le.trans
      (Real.exp_le_one_iff.2 (by linarith [hJ e he]))
  have hre (x : V) : (r x).re ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (hr1 x))
  exact ⟨fun x ↦ (1 + (r x).re) / 2,
    fun x ↦ ⟨by linarith [(hre x).1], by linarith [(hre x).2]⟩,
    log_sum_exp_field_eq E J hr1 hr⟩

/-- **The magnetization is at most one**, in terms of the Lee–Yang zeros: with `u = tanh h`,
`u ∑ₓ (1 - (1 - u²) λₓ)⁻¹ ≤ |V|`. -/
theorem exists_log_sum_exp_field_eq_and_sum_inv_le (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) :
    ∃ lam : V → ℝ, (∀ x, lam x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ h : ℝ, (∀ x, 0 < 1 - lam x / Real.cosh h ^ 2) ∧
        Real.log (∑ s : V → ℤˣ, Real.exp (∑ e ∈ E, J e * (e.map fun x ↦ ((s x : ℤ) : ℝ)).mul +
          h * ∑ x, ((s x : ℤ) : ℝ))) =
        ∑ e ∈ E, J e +
          ∑ x, (Real.log (2 * Real.cosh h) + Real.log (1 - lam x / Real.cosh h ^ 2) / 2)) ∧
      ∀ u ∈ Set.Ioo (0 : ℝ) 1, u * ∑ x, (1 - (1 - u ^ 2) * lam x)⁻¹ ≤ Fintype.card V := by
  obtain ⟨lam, hlam, H⟩ := exists_log_sum_exp_field_eq E J hJ
  refine ⟨lam, hlam, H, fun u hu ↦ ?_⟩
  set h₀ := Real.artanh u with hh₀
  have hu1 : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  have htanh : Real.tanh h₀ = u := Real.tanh_artanh hu1
  have hcosh : 1 / Real.cosh h₀ ^ 2 = 1 - u ^ 2 := by
    have h1 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    rw [hh₀, Real.cosh_artanh hu1, div_pow, one_pow, Real.sq_sqrt h1.le, one_div_one_div]
  have hderiv : HasDerivAt (fun h ↦ ∑ e ∈ E, J e +
      ∑ x, (Real.log (2 * Real.cosh h) + Real.log (1 - lam x / Real.cosh h ^ 2) / 2))
      (u * ∑ x, (1 - (1 - u ^ 2) * lam x)⁻¹) h₀ := by
    rw [mul_sum]
    refine (HasDerivAt.fun_sum fun x _ ↦ ?_).const_add _
    have hc := (Real.cosh_pos h₀).ne'
    have hpos := (H h₀).1 x
    have h1 := ((Real.hasDerivAt_cosh h₀).const_mul 2).log (by positivity)
    have h2 := (((hasDerivAt_const h₀ (lam x)).fun_div ((Real.hasDerivAt_cosh h₀).fun_pow 2)
      (pow_ne_zero 2 hc)).const_sub 1).log hpos.ne'
    refine (h1.fun_add (h2.div_const 2)).congr_deriv ?_
    have h3 : (1 - u ^ 2) * lam x = lam x / Real.cosh h₀ ^ 2 := by
      rw [← hcosh, one_div_mul_eq_div]
    rw [h3, ← htanh, Real.tanh_eq_sinh_div_cosh]
    have h4 : Real.cosh h₀ ^ 2 - lam x ≠ 0 := fun h0 ↦ hpos.ne' (by
      rw [show lam x = Real.cosh h₀ ^ 2 by linarith, div_self (pow_ne_zero 2 hc), sub_self])
    push_cast
    field_simp
    ring
  have hlip : LipschitzWith (Fintype.card V) fun h ↦ ∑ e ∈ E, J e +
      ∑ x, (Real.log (2 * Real.cosh h) + Real.log (1 - lam x / Real.cosh h ^ 2) / 2) := by
    refine LipschitzWith.of_dist_le_mul fun h h' ↦ ?_
    simp only [← (H _).2, Real.dist_eq, NNReal.coe_natCast]
    have key := abs_log_sum_exp_sub_le_of_forall
      (fun s : V → ℤˣ ↦ ∑ e ∈ E, J e * (e.map fun x ↦ ((s x : ℤ) : ℝ)).mul)
      (fun s ↦ h * ∑ x, ((s x : ℤ) : ℝ)) (fun s ↦ h' * ∑ x, ((s x : ℤ) : ℝ))
      (M := Fintype.card V * |h - h'|) fun s ↦ by
        rw [← sub_mul, abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine (abs_sum_le_sum_abs _ _).trans_eq ?_
        have h1 (z : ℤˣ) : |((z : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or z with rfl | rfl <;> simp
        simp [h1]
    simpa only [add_comm] using key
  have h := hderiv.le_of_lipschitz hlip
  rw [NNReal.coe_natCast] at h
  exact (Real.le_norm_self _).trans h

end Ising
