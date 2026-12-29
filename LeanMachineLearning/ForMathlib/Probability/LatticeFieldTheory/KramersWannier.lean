/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.CutCycleDuality
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Group.AddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Kramers–Wannier duality

For two dual incidences `p : E → V × V` and `d : E → W × W` (see `CutCycleDuality.lean`), a
partition function on `p` with arbitrary bond weights is a partition function on `d` with the
Fourier transformed weights. For the Ising model, reversing the couplings on a set `P` of bonds of
`p` becomes the insertion of the dual spins at the ends of the bonds of `P`: the disorder variables
are dual to the order variables. Spins are elements `b` of `ZMod 2`, with value `(-1) ^ b`.

## Main results

* `two_mul_sum_prod_add_eq_of_dual`: Poisson summation for bond weights.
* `Ising.sum_exp_disorder_mul_sum_exp_eq`: the disorder identity.

## References

* H. A. Kramers, G. H. Wannier, *Statistics of the two-dimensional ferromagnet. Part I*,
  Phys. Rev. 60 (1941), 252–262.
* L. P. Kadanoff, H. Ceva, *Determination of an operator algebra for the two-dimensional Ising
  model*, Phys. Rev. B 3 (1971), 3918–3939, for the disorder variables.
-/

public section

open Finset Real

variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E] [DecidableEq V]

/-- The sign `(-1) ^ b` of `b : ZMod 2`. -/
local notation "χ" => AddChar.zmodChar 2 (neg_one_sq (R := _))

/-- A sum over the spins of a connected incidence counts every cut twice. -/
private lemma sum_comp_coboundary {E M : Type*} [Nonempty V] [AddCommMonoid M]
    (p : E → V × V)
    (hp : ∀ x : V → ZMod 2, (∀ e, x (p e).1 = x (p e).2) → ∀ a b, x a = x b)
    [DecidableEq (E → ZMod 2)] (F : (E → ZMod 2) → M) :
    ∑ x : V → ZMod 2, F (fun e ↦ x (p e).1 + x (p e).2) =
      2 • ∑ ε ∈ univ.image fun (x : V → ZMod 2) e ↦ x (p e).1 + x (p e).2, F ε := by
  rw [sum_comp, smul_sum]
  refine sum_congr rfl fun ε hε ↦ ?_
  obtain ⟨x₀, -, rfl⟩ := mem_image.1 hε
  congr 1
  obtain ⟨a⟩ := ‹Nonempty V›
  have hfib : ({x ∈ univ | (fun e ↦ x (p e).1 + x (p e).2) = fun e ↦ x₀ (p e).1 + x₀ (p e).2} :
      Finset (V → ZMod 2)) = {x₀, x₀ + 1} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      funext_iff (g := fun e ↦ x₀ (p e).1 + x₀ (p e).2)]
    constructor
    · intro h
      have h2 : ∀ b c : ZMod 2, ∀ b' c', b + c = b' + c' → b - b' = c - c' := by decide
      have hc := hp (x - x₀) fun e ↦ h2 _ _ _ _ (h e)
      have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      refine (h01 ((x - x₀) a)).imp (fun h0 ↦ funext fun b ↦ ?_) fun h1 ↦ funext fun b ↦ ?_
      · exact sub_eq_zero.1 ((hc b a).trans h0)
      · rw [Pi.add_apply, Pi.one_apply, ← sub_eq_iff_eq_add']
        exact (hc b a).trans h1
    · rintro (rfl | rfl) e
      · rfl
      · have h2 : ∀ b c : ZMod 2, b + 1 + (c + 1) = b + c := by decide
        exact h2 _ _
  rw [hfib, card_pair]
  exact fun h ↦ by simpa using congrFun h a

/-- **Poisson summation for dual incidences**: a partition function with bond weights `f` on one
incidence is a partition function with the Fourier transforms of `f` on the dual one. -/
theorem two_mul_sum_prod_add_eq_of_dual [Nonempty V] [Nonempty W] [DecidableEq W]
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (p : E → V × V) (d : E → W × W)
    (horth : ∀ (x : V → ZMod 2) (y : W → ZMod 2),
      ∑ e, (x (p e).1 + x (p e).2) * (y (d e).1 + y (d e).2) = 0)
    (hp : ∀ x : V → ZMod 2, (∀ e, x (p e).1 = x (p e).2) → ∀ a b, x a = x b)
    (hd : ∀ y : W → ZMod 2, (∀ e, y (d e).1 = y (d e).2) → ∀ a b, y a = y b)
    (hcard : Fintype.card V + Fintype.card W = Fintype.card E + 2) (f : E → ZMod 2 → R) :
    2 * ∑ y : W → ZMod 2, ∏ e, (f e 0 + (χ (y (d e).1 + y (d e).2) : R) * f e 1) =
      2 ^ Fintype.card W * ∑ x : V → ZMod 2, ∏ e, f e (x (p e).1 + x (p e).2) := by
  classical
  set L : (E → ZMod 2) → ((W → ZMod 2) →+ ZMod 2) := fun ε ↦
    { toFun := fun y ↦ ∑ e, ε e * (y (d e).1 + y (d e).2)
      map_zero' := by simp
      map_add' := fun y z ↦ by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun e _ ↦ by simp only [Pi.add_apply]; ring } with hL
  have hexp (y : W → ZMod 2) : ∏ e, (f e 0 + (χ (y (d e).1 + y (d e).2) : R) * f e 1) =
      ∑ ε : E → ZMod 2, (χ (L ε y) : R) * ∏ e, f e (ε e) := by
    have h (e : E) : f e 0 + (χ (y (d e).1 + y (d e).2) : R) * f e 1 =
        ∑ b : ZMod 2, (χ (b * (y (d e).1 + y (d e).2)) : R) * f e b := by
      rw [show (univ : Finset (ZMod 2)) = {0, 1} from rfl, sum_pair zero_ne_one, zero_mul, one_mul,
        AddChar.map_zero_eq_one, one_mul]
    have hmap (g : E → ZMod 2) : (χ (∑ e, g e) : R) = ∏ e, (χ (g e) : R) :=
      map_prod (χ : AddChar (ZMod 2) R).toMonoidHom (fun e ↦ Multiplicative.ofAdd (g e)) univ
    simp_rw [h, Fintype.prod_sum, prod_mul_distrib, ← hmap]
    rfl
  have hχ : (χ : AddChar (ZMod 2) R).IsPrimitive := by
    refine AddChar.zmodChar_primitive_of_primitive_root 2 (IsPrimitiveRoot.mk_of_lt _ two_pos
      (by ring) fun l hl0 hl ↦ ?_)
    obtain rfl : l = 1 := by omega
    rw [pow_one]
    exact fun h ↦ two_ne_zero (α := R) (by linear_combination -h)
  have hsum (ε : E → ZMod 2) : ∑ y : W → ZMod 2, (χ (L ε y) : R) =
      if ∀ y, L ε y = 0 then 2 ^ Fintype.card W else 0 := by
    have h := AddChar.sum_eq_ite (AddChar.compAddMonoidHom (χ : AddChar (ZMod 2) R) (L ε))
    have hiff : AddChar.compAddMonoidHom (χ : AddChar (ZMod 2) R) (L ε) = 0 ↔
        ∀ y, L ε y = 0 := by
      refine ⟨fun h y ↦ ?_, fun h ↦ DFunLike.ext _ _ fun y ↦ ?_⟩
      · by_contra hy
        have h1 := DFunLike.congr_fun h y
        refine hχ hy (DFunLike.ext _ _ fun c ↦ ?_)
        have h01 : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
        have h02 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
        rw [AddChar.mulShift_apply, h01 _ hy, one_mul]
        obtain rfl | rfl := h02 c
        · simp
        · simpa [h01 _ hy] using h1
      · simp [h y]
    simp only [hiff, AddChar.compAddMonoidHom_apply] at h
    rw [h]
    simp
  have hcut (ε : E → ZMod 2) : (∀ y, L ε y = 0) ↔
      ε ∈ univ.image fun (x : V → ZMod 2) e ↦ x (p e).1 + x (p e).2 := by
    refine (exists_add_eq_iff_forall_sum_mul_add_eq_zero p d horth hp hd hcard ε).symm.trans ?_
    simp [funext_iff]
  rw [sum_comp_coboundary p hp fun ε ↦ ∏ e, f e (ε e), sum_congr rfl fun y _ ↦ hexp y, sum_comm]
  simp_rw [← sum_mul, hsum, ite_mul, zero_mul, hcut]
  rw [sum_ite_mem, univ_inter, ← mul_sum, nsmul_eq_mul]
  ring

namespace Ising

/-- The Fourier transform of an Ising bond weight, at the dual coupling. -/
private lemma exp_add_mul_exp_neg {K K' : ℝ} (h : tanh K' = exp (-2 * K)) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    exp K + s * exp (-K) = exp K / cosh K' * exp (K' * s) ∧
      exp (-K) + s * exp K = exp K / cosh K' * (exp (K' * s) * s) := by
  have hc := (cosh_pos K').ne'
  have hsinh : sinh K' = exp (-2 * K) * cosh K' := by
    rw [← h, tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ hc]
  have hK : exp (-K) = exp K * exp (-2 * K) := by rw [← exp_add]; ring_nf
  have hexp : exp (K' * s) = cosh K' * (1 + s * exp (-2 * K)) := by
    obtain rfl | rfl := hs
    · rw [mul_one, ← cosh_add_sinh, hsinh]; ring
    · rw [mul_neg_one, ← cosh_sub_sinh, hsinh]; ring
  rw [hexp, hK]
  obtain rfl | rfl := hs <;> constructor <;> field_simp <;> ring

/-- **The disorder identity** (Kramers and Wannier, Kadanoff and Ceva). Let `p` and `d` be dual
incidences and `tanh (K' e) = exp (-2 K e)`. Reversing the couplings of the bonds in `P` multiplies
the partition function on `p` by the same factor as inserting the spins of those bonds on `d`. -/
theorem sum_exp_disorder_mul_sum_exp_eq [Nonempty V] [Nonempty W] [DecidableEq W] [DecidableEq E]
    (p : E → V × V) (d : E → W × W)
    (horth : ∀ (x : V → ZMod 2) (y : W → ZMod 2),
      ∑ e, (x (p e).1 + x (p e).2) * (y (d e).1 + y (d e).2) = 0)
    (hp : ∀ x : V → ZMod 2, (∀ e, x (p e).1 = x (p e).2) → ∀ a b, x a = x b)
    (hd : ∀ y : W → ZMod 2, (∀ e, y (d e).1 = y (d e).2) → ∀ a b, y a = y b)
    (hcard : Fintype.card V + Fintype.card W = Fintype.card E + 2) {K K' : E → ℝ}
    (hK : ∀ e, tanh (K' e) = exp (-2 * K e)) (P : Finset E) :
    (∑ x : V → ZMod 2, exp (∑ e, (if e ∈ P then -K e else K e) *
        (χ (x (p e).1 + x (p e).2) : ℝ))) *
      ∑ y : W → ZMod 2, exp (∑ e, K' e * (χ (y (d e).1 + y (d e).2) : ℝ)) =
    (∑ x : V → ZMod 2, exp (∑ e, K e * (χ (x (p e).1 + x (p e).2) : ℝ))) *
      ∑ y : W → ZMod 2, exp (∑ e, K' e * (χ (y (d e).1 + y (d e).2) : ℝ)) *
        ∏ e ∈ P, (χ (y (d e).1 + y (d e).2) : ℝ) := by
  have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have hχ (t : ZMod 2) : (χ t : ℝ) = 1 ∨ (χ t : ℝ) = -1 := by
    obtain rfl | rfl := h01 t
    · exact Or.inl (AddChar.map_zero_eq_one _)
    · exact Or.inr (by rw [AddChar.zmodChar_apply, ZMod.val_one, pow_one])
  have key (Q : Finset E) :
      2 * ((∏ e, exp (K e) / cosh (K' e)) *
        ∑ y : W → ZMod 2, exp (∑ e, K' e * (χ (y (d e).1 + y (d e).2) : ℝ)) *
          ∏ e ∈ Q, (χ (y (d e).1 + y (d e).2) : ℝ)) =
      2 ^ Fintype.card W * ∑ x : V → ZMod 2, exp (∑ e, (if e ∈ Q then -K e else K e) *
        (χ (x (p e).1 + x (p e).2) : ℝ)) := by
    have h := two_mul_sum_prod_add_eq_of_dual p d horth hp hd hcard
      fun e (b : ZMod 2) ↦ exp ((if e ∈ Q then -K e else K e) * (χ b : ℝ))
    simp only [← exp_sum] at h
    rw [← h, mul_sum]
    congr 1
    refine sum_congr rfl fun y _ ↦ ?_
    have hfac (e : E) : exp ((if e ∈ Q then -K e else K e) * (χ (0 : ZMod 2) : ℝ)) +
        (χ (y (d e).1 + y (d e).2) : ℝ) *
          exp ((if e ∈ Q then -K e else K e) * (χ (1 : ZMod 2) : ℝ)) =
        exp (K e) / cosh (K' e) * (exp (K' e * (χ (y (d e).1 + y (d e).2) : ℝ)) *
          if e ∈ Q then (χ (y (d e).1 + y (d e).2) : ℝ) else 1) := by
      have h1 : (χ (1 : ZMod 2) : ℝ) = -1 := by
        rw [AddChar.zmodChar_apply, ZMod.val_one, pow_one]
      have h2 := exp_add_mul_exp_neg (hK e) (hχ (y (d e).1 + y (d e).2))
      rw [AddChar.map_zero_eq_one, h1, mul_one, mul_neg_one]
      split_ifs
      · rw [neg_neg]; exact h2.2
      · rw [mul_one]; exact h2.1
    rw [prod_congr rfl fun e _ ↦ hfac e, prod_mul_distrib, prod_mul_distrib, ← exp_sum,
      prod_ite_mem, univ_inter]
  have h0 := key ∅
  have hP := key P
  simp only [notMem_empty, ite_false, prod_empty, mul_one] at h0
  have hC : (∏ e, exp (K e) / cosh (K' e)) ≠ 0 :=
    prod_ne_zero_iff.2 fun e _ ↦ (div_pos (exp_pos _) (cosh_pos _)).ne'
  refine mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℝ)
    (pow_ne_zero (Fintype.card W) (two_ne_zero' ℝ))) (mul_left_cancel₀ hC ?_)
  set C := ∏ e, exp (K e) / cosh (K' e)
  set Z := ∑ y : W → ZMod 2, exp (∑ e, K' e * (χ (y (d e).1 + y (d e).2) : ℝ))
  linear_combination (-2 * C * Z) * hP + (2 * C * ∑ y : W → ZMod 2,
    exp (∑ e, K' e * (χ (y (d e).1 + y (d e).2) : ℝ)) *
      ∏ e ∈ P, (χ (y (d e).1 + y (d e).2) : ℝ)) * h0

end Ising
