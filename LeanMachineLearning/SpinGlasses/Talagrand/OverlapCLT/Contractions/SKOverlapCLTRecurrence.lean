/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.Subtype
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTComparison
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTFreshContractions
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
public import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.ReplicaSymmetricParameters
import LeanMachineLearning.ForMathlib.Algebra.BigOperators.ProductExpansion
import LeanMachineLearning.SpinGlasses.Talagrand.OverlapCLT.Contractions.SKOverlapCLTStep

/-!
# The last-site recurrence for products of overlap statistics

Talagrand's recurrences (1.313), for a selected pair factor, and (1.320), for a selected single
factor, have the same proof. The last-site expansion writes the moment as a leading term plus the
term I. Once these two are evaluated up to the target order, the products over the first `N` sites
are replaced by products over all sites. This file proves that common step, for an arbitrary
selected factor and arbitrary coefficients in the two evaluations.

`sk_fresh_prod_step_expansion_uniform` is the last-site expansion for the fresh-factor products and
`sk_fresh_prod_full_trunc_uniform` compares the products over all sites and over the first `N`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators Real Matrix

namespace SpinGlasses

/-- Removing two distinct elements of a finite type lowers the exponent of `(N+1)` by one. -/
theorem rpow_card_erase_erase {J : Type*} [Fintype J] [DecidableEq J] (p u₀ : J) (hu₀p : u₀ ≠ p)
    (N : ℕ) : ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) =
      ((N : ℝ) + 1) * ((N : ℝ) + 1) ^
        ((((((Finset.univ : Finset J).erase p).erase u₀).card + 1 : ℕ) : ℝ) / 2) := by
  have hmem0 : u₀ ∈ (Finset.univ : Finset J).erase p :=
    Finset.mem_erase.mpr ⟨hu₀p, Finset.mem_univ u₀⟩
  have hcardd : (((Finset.univ : Finset J).erase p).erase u₀).card + 3 =
      Fintype.card J + 1 := by
    have h1 := Finset.card_erase_add_one (Finset.mem_univ p)
    have h2 := Finset.card_erase_add_one hmem0
    simp only [Finset.card_univ] at h1
    omega
  have hexp : ((Fintype.card J + 1 : ℕ) : ℝ) / 2 =
      1 + (((((Finset.univ : Finset J).erase p).erase u₀).card + 1 : ℕ) : ℝ) / 2 := by
    rw [← hcardd]; push_cast; ring
  rw [hexp, Real.rpow_add (by positivity), Real.rpow_one]

/-- **Full versus truncated product over a set of fresh factors.** The average of the full
product of fresh kernels differs from that of the truncated product by `O(k+1)`, uniformly in
the temperature range. -/
theorem sk_fresh_prod_full_trunc_uniform {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [Fintype J]
    (L S : J → Bool) (a b : J → R) (hab : ∀ j, L j = true → S j = true → a j ≠ b j)
    (s : Finset J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ),
      (β, h, q) ∈ Θ → ∀ N : ℕ,
    |(∫ g, ∫ σ : (R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ,
        ∏ j ∈ s, (skReplicaOverlapStat% (N + 1) N q L S a b) j σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) -
      ∫ g, ∫ σ : (R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ,
        ∏ j ∈ s, (skReplicaOverlapStat% N N q L S a b) j (fun r v => σ r v.castSucc)
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)| ≤
      C / ((N : ℝ) + 1) ^ (((s.card + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨C, hC0, hC⟩ := sk_overlap_prod_full_sub_truncated_uniform hΘ
    fun (j : s) (i : Bool × Bool) => (if L j then if i.1 then 1 else -1 else if i.1 then 1 else 0) *
    (if S j then if i.2 then 1 else -1 else if i.2 then 1 else 0)
  refine ⟨C, hC0, fun β h q hx N => ?_⟩
  let Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ := (skEnergy% N β h)
  let U : J → ((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ := skReplicaOverlapStat% (N + 1) N q L S a b
  let V : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ := skReplicaOverlapStat% N N q L S a b
  have h1 := hC β h q hx N (R ⊕ (J ⊕ J)) _ _
    (fun j i => flagged_pair_ne (a j) (b j) j.val (L j) (S j) (hab j) i) Esk rfl
    (fun j => U j) (fun j σ => V j fun r v => σ r v.castSucc)
    (fun j σ => (sum_centered_pairs_eq_fresh_overlap (fun (s : Fin (N + 1) → ℤˣ) v => (s v : ℝ))
      σ (a j) (b j) j.val (L j) (S j) (N + 1 : ℝ)⁻¹ q).symm)
    (fun j σ => (sum_centered_pairs_eq_fresh_overlap (fun (s : Fin N → ℤˣ) v => (s v : ℝ))
      (fun r v => σ r v.castSucc) (a j) (b j) j.val (L j) (S j) (N + 1 : ℝ)⁻¹ q).symm)
  simpa only [fun σ => prod_coe_sort s fun j => U j σ,
    fun σ : R ⊕ (J ⊕ J) → Fin (N + 1) → ℤˣ =>
      prod_coe_sort s fun j => V j fun r v => σ r v.castSucc,
    Fintype.card_coe] using h1

/-- **The last-site expansion for the fresh-factor products (Eqs. (1.309)-(1.311)).** Let `p` be a
selected pair or single factor. The average of `∏ U_j` is the leading term, in which `U_p` is
replaced by its last-site value and the other factors by their truncations, plus the term I, up to
`O(k+1)`, where `k` is the number of factors. -/
theorem sk_fresh_prod_step_expansion_uniform {Θ : Set (ℝ × ℝ × ℝ)}
    (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (p : J) (hp : (L p || S p) = true)
    (a b : J → R) (hab : ∀ j, L j = true → S j = true → a j ≠ b j) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ (N : ℕ)
      (U : J → ((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ)
      (V : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ) (ep : J → (R ⊕ (J ⊕ J) → ℤˣ) → ℝ)
      (ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ),
      U = skReplicaOverlapStat% (N + 1) N q L S a b → V = skReplicaOverlapStat% N N q L S a b →
      (∀ j ε, ep j ε = (if L j then (ε (.inl (a j)) : ℝ) - (ε (.inr (.inl j)) : ℝ)
          else (ε (.inr (.inl j)) : ℝ)) *
        (if S j then (ε (.inl (b j)) : ℝ) - (ε (.inr (.inr j)) : ℝ)
          else (ε (.inr (.inr j)) : ℝ))) →
      (∀ f, ν f = ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
      |ν (fun σ => ∏ j, U j σ) -
        (ν (fun σ => (∏ j ∈ univ.erase p, V j (fun r v => σ r v.castSucc)) *
          ep p (fun r => σ r (Fin.last N))) +
        (N + 1 : ℝ)⁻¹ * ∑ u ∈ univ.erase p,
          ν (fun σ => (∏ j ∈ (univ.erase p).erase u, V j (fun r v => σ r v.castSucc)) *
            (ep p (fun r => σ r (Fin.last N)) * ep u (fun r => σ r (Fin.last N)))))| ≤
      C / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  let Q := R ⊕ (J ⊕ J)
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  obtain ⟨C, hC0, hC⟩ := sk_overlap_step_expansion hΘ
    (fun (k : ↥(univ.erase p)) (i : Bool × Bool) =>
      (if L k then if i.1 then 1 else -1 else if i.1 then 1 else 0) *
      (if S k then if i.2 then 1 else -1 else if i.2 then 1 else 0)) 4
  refine ⟨C, hC0, fun β h q hx N U V ep ν hU hV hep hν => ?_⟩
  subst hU hV
  let νf : ((Fin (Fintype.card Q) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ := fun H =>
    ∫ g, ∫ σ, H σ ∂(Measure.pi fun _ => Measure.count.tilted ((skEnergy% N β h) g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
  have havg (H : (Q → Fin (N + 1) → ℤˣ) → ℝ) : ν H = νf fun σ => H fun r => σ (e r) :=
    (hν H).trans (integral_congr_ae (ae_of_all _ fun g => integral_pi_comp_equiv e H))
  have hξ (ε : Q → ℤˣ) : |ep p ε| ≤ 4 := (congrArg abs (hep p ε)).trans_le
    (abs_flagged_factor_le _ _ _ _ _ _)
  have h1 := hC β h q hx N _ _ _
    (fun k i => e.injective.ne (flagged_pair_ne (a k) (b k) k.val (L k) (S k) (hab k) i))
    νf (fun _ => rfl) _ _ (fun k σ => ep k fun r => σ (e r) (Fin.last N))
    (fun k σ => (sum_centered_pairs_eq_fresh_overlap (fun (s : Fin (N + 1) → ℤˣ) v => (s v : ℝ))
      (fun r => σ (e r)) (a k) (b k) k.val (L k) (S k) (N + 1 : ℝ)⁻¹ q).symm)
    (fun k σ => (sum_centered_pairs_eq_fresh_overlap (fun (s : Fin N → ℤˣ) v => (s v : ℝ))
      (fun r v => σ (e r) v.castSucc) (a k) (b k) k.val (L k) (S k) (N + 1 : ℝ)⁻¹ q).symm)
    (fun k σ => by
      rw [hep]
      cases L k <;> cases S k <;> simp [Fintype.sum_prod_type] <;> ring)
    (fun ε => ep p fun r => ε (e r)) (fun ε => hξ _)
  have hcard : Fintype.card ↥(univ.erase p) + 2 = Fintype.card J + 1 := by
    rw [Fintype.card_coe, ← card_univ, ← card_erase_add_one (mem_univ p)]
  rw [hcard] at h1
  refine (congrArg abs (congrArg₂ _ ((havg _).trans ?_) (congrArg₂ _ ((havg _).trans ?_)
    (congrArg _ ((sum_coe_sort (univ.erase p) _).symm.trans (sum_congr rfl fun u _ =>
      (havg _).trans ?_)))))).trans_le h1
  · refine congrArg νf (funext fun σ => ?_)
    rw [← mul_prod_erase _ _ (mem_univ p), prod_coe_sort (univ.erase p)
      fun j => (skReplicaOverlapStat% (N + 1) N q L S a b) j fun r => σ (e r)]
    simp only [hep, hp, ite_true, sub_zero]
  · refine congrArg νf (funext fun σ => ?_)
    rw [mul_comm, prod_coe_sort (univ.erase p)
      fun j => (skReplicaOverlapStat% N N q L S a b) j fun r v => σ (e r) v.castSucc]
  · refine congrArg νf (funext fun σ => ?_)
    rw [prod_univ_erase_coe (univ.erase p) u
      fun j => (skReplicaOverlapStat% N N q L S a b) j fun r v => σ (e r) v.castSucc]
    ring

/-- **The recurrence from its leading term and its term I.** Let `p` be a selected factor, `m` a
multiplicity and `u₀ ≠ p` a second factor (needed only when `m ≠ 0`). Suppose that, up to errors
`C₁ / d` and `C₂ / d` with `d = (N+1)^((card J + 1)/2)`, the leading last-site term is
`β² a₁ ν(∏ V) + X` and the term I is `a₂ m / (N+1) ν(∏_{j ≠ p, u₀} V_j)`, for statistics `V` of the
first `N` sites. Then the moments of the full statistics `U` satisfy
`(1 - β² a₁) ν(∏ U) = a₂ m / (N+1) ν(∏_{j ≠ p, u₀} U_j) + X` up to `(C + C₁ + C₂) / d`.
The constant `C` is chosen before the model parameters and the site count. -/
theorem sk_cavity_fresh_recurrence_of_leading_of_term_I
    {Θ : Set (ℝ × ℝ × ℝ)} (hΘ : IsUniformlyReplicaSymmetric Θ)
    {R J : Type*} [Fintype R] [Fintype J] [DecidableEq J]
    (L S : J → Bool) (p : J) (hp : (L p || S p) = true)
    (a b : J → R) (hab : ∀ j, L j = true → S j = true → a j ≠ b j)
    (u₀ : J) (m : ℕ) (hu₀ : m ≠ 0 → u₀ ≠ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β h q : ℝ), (β, h, q) ∈ Θ → ∀ N : ℕ,
      ∀ U : J → ((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ,
        U = skReplicaOverlapStat% (N + 1) N q L S a b →
      ∀ V : J → ((R ⊕ (J ⊕ J)) → Fin N → ℤˣ) → ℝ, V = skReplicaOverlapStat% N N q L S a b →
      ∀ e : J → (R ⊕ (J ⊕ J) → ℤˣ) → ℝ,
      (∀ j ε, e j ε = (if L j then (ε (.inl (a j)) : ℝ) - (ε (.inr (.inl j)) : ℝ)
          else (ε (.inr (.inl j)) : ℝ)) *
        (if S j then (ε (.inl (b j)) : ℝ) - (ε (.inr (.inr j)) : ℝ)
          else (ε (.inr (.inr j)) : ℝ))) →
      ∀ ν : (((R ⊕ (J ⊕ J)) → Fin (N + 1) → ℤˣ) → ℝ) → ℝ, (∀ f, ν f = ∫ g, ∫ σ, f σ
        ∂(Measure.pi fun _ : R ⊕ (J ⊕ J) => Measure.count.tilted ((skEnergy% N β h) g))
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)) →
    ∀ {a₁ a₂ X C₁ C₂ : ℝ}, |a₁| ≤ 3 → |a₂| ≤ 1 →
    |ν (fun σ => (∏ j ∈ Finset.univ.erase p, V j (fun r v => σ r v.castSucc)) *
        e p (fun r => σ r (Fin.last N))) -
      (β ^ 2 * a₁ * ν (fun σ => ∏ j, V j (fun r v => σ r v.castSucc)) + X)| ≤
      C₁ / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) →
    |(N + 1 : ℝ)⁻¹ * (∑ u ∈ Finset.univ.erase p,
        ν (fun σ => (∏ j ∈ (Finset.univ.erase p).erase u, V j (fun r v => σ r v.castSucc)) *
          (e p (fun r => σ r (Fin.last N)) * e u (fun r => σ r (Fin.last N))))) -
      (a₂ / (N + 1 : ℝ)) * (m : ℝ) *
        ν (fun σ => ∏ j ∈ (Finset.univ.erase p).erase u₀, V j (fun r v => σ r v.castSucc))| ≤
      C₂ / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) →
    |(1 - β ^ 2 * a₁) * ν (fun σ => ∏ j, U j σ) -
      (a₂ / (N + 1 : ℝ)) * (m : ℝ) *
        ν (fun σ => ∏ j ∈ (Finset.univ.erase p).erase u₀, U j σ) - X| ≤
      (C + C₁ + C₂) / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨A₀, hA₀, hbd⟩ := hΘ.exists_bound
  have hA₀0 : 0 < A₀ := one_pos.trans_le hA₀
  obtain ⟨C₀, hC₀, hstep⟩ := sk_fresh_prod_step_expansion_uniform hΘ L S p hp a b hab
  obtain ⟨C₃, hC₃, hfull⟩ := sk_fresh_prod_full_trunc_uniform hΘ L S a b hab univ
  obtain ⟨C₄, hC₄, hdel⟩ :=
    sk_fresh_prod_full_trunc_uniform hΘ L S a b hab ((univ.erase p).erase u₀)
  refine ⟨C₀ + 3 * A₀ * C₃ + (m : ℝ) * C₄, by positivity, ?_⟩
  intro β h q hx N U hU V hV e he ν hν a₁ a₂ X C₁ C₂ ha₁ ha₂ hLead hI
  have hs := hstep β h q hx N U V e ν hU hV he hν
  have hc := (abs_sub_comm _ _).trans_le (hfull β h q hx N)
  have hd := (abs_sub_comm _ _).trans_le (hdel β h q hx N)
  rw [← hU, ← hV] at hc hd
  simp only [← hν, card_univ] at hc hd
  have hcoef := mul_le_mul (a := |β ^ 2 * a₁|) (b := 3 * A₀) (by
    rw [abs_mul, abs_of_nonneg (sq_nonneg β), mul_comm 3]
    exact mul_le_mul (hbd hx).1 ha₁ (abs_nonneg _) hA₀0.le) hc (abs_nonneg _) (by positivity)
  have hw : |a₂ / (N + 1 : ℝ) * m| ≤ m / (N + 1 : ℝ) := by
    simp only [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N + 1), Nat.abs_cast,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) ha₂)
      (by positivity)
  have hwd : |a₂ / (N + 1 : ℝ) * m| *
      |ν (fun σ => ∏ j ∈ (univ.erase p).erase u₀, V j (fun r v => σ r v.castSucc)) -
        ν (fun σ => ∏ j ∈ (univ.erase p).erase u₀, U j σ)| ≤
      m * C₄ / ((N : ℝ) + 1) ^ (((Fintype.card J + 1 : ℕ) : ℝ) / 2) := by
    obtain rfl | hm := eq_or_ne m 0
    · simp
    · rw [rpow_card_erase_erase p u₀ (hu₀ hm) N, ← div_mul_div_comm]
      exact mul_le_mul hw hd (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hcoef hwd
  have key := abs_add_le_add_of_abs_le (abs_add_le_add_of_abs_le (abs_add_le_add_of_abs_le
    (abs_add_le_add_of_abs_le hs hLead) hI) hcoef) hwd
  refine (congrArg abs ?_).trans_le (key.trans_eq ?_) <;> ring

end SpinGlasses
