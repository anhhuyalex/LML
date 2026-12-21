/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Calculus.DerivUpdate
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Belief propagation is stationarity of the Bethe free entropy

Krzakala–Zdeborová, Exercise 5.2. For a factor graph with variables `ι`, factors `F`, scopes
`scope a ⊆ ι`, local weights `g i : Λ → ℝ` and `f a : (scope a → Λ) → ℝ` and messages
`χ i a s` (variable to factor) and `ψ a i s` (factor to variable), the Bethe free entropy is
`Φ = ∑ᵢ log Zⁱ + ∑ₐ log Zᵃ - ∑_{i ∈ a} log Zⁱᵃ`.

* `FactorGraph.hasDerivAt_betheFreeEntropy_psi`: the partial derivative with respect to the
  message `ψ a i s` is `g i s ∏_{b ∋ i, b ≠ a} ψ b i s / Zⁱ - χ i a s / Zⁱᵃ`;
* `FactorGraph.betheFreeEntropy_psi_tfae`: if `χ i a` and `ψ a i` are normalized, these partial
  derivatives are constant in `s` (stationarity under the normalization constraint, with a Lagrange
  multiplier) iff they are all zero (the multiplier vanishes, because `Φ` is homogeneous of
  degree zero in each message vector) iff `χ i a` is the belief propagation update of the
  incoming `ψ b i`, `b ≠ a`.
-/

@[expose] public section

open Finset Real
open scoped BigOperators

namespace FactorGraph

variable {ι F Λ : Type*} [Fintype ι] [Fintype F] [Fintype Λ] [DecidableEq ι] [DecidableEq F]
  [DecidableEq Λ] {scope : F → Finset ι}

/-- **The Bethe free entropy** `Φ = ∑ᵢ log Zⁱ + ∑ₐ log Zᵃ - ∑_{i ∈ a} log Zⁱᵃ`, with
`Zⁱ = ∑ₛ g i s ∏_{a ∋ i} ψ a i s`, `Zᵃ = ∑_y f a y ∏_{j ∈ a} χ j a (y j)` and
`Zⁱᵃ = ∑ₛ χ i a s ψ a i s`. -/
noncomputable def betheFreeEntropy (g : ι → Λ → ℝ) (f : ∀ a, (scope a → Λ) → ℝ)
    (χ : ι → F → Λ → ℝ) (ψ : F → ι → Λ → ℝ) : ℝ :=
  ∑ i, log (∑ s, g i s * ∏ a ∈ univ.filter (fun a => i ∈ scope a), ψ a i s) +
    ∑ a, log (∑ y : scope a → Λ, f a y * ∏ j : scope a, χ j a (y j)) -
    ∑ i, ∑ a ∈ univ.filter (fun a => i ∈ scope a), log (∑ s, χ i a s * ψ a i s)

omit [DecidableEq F] [DecidableEq Λ] in
theorem betheFreeEntropy_def (g : ι → Λ → ℝ) (f : ∀ a, (scope a → Λ) → ℝ)
    (χ : ι → F → Λ → ℝ) (ψ : F → ι → Λ → ℝ) :
    betheFreeEntropy g f χ ψ =
      ∑ i, log (∑ s, g i s * ∏ a ∈ univ.filter (fun a => i ∈ scope a), ψ a i s) +
        ∑ a, log (∑ y : scope a → Λ, f a y * ∏ j : scope a, χ j a (y j)) -
        ∑ i, ∑ a ∈ univ.filter (fun a => i ∈ scope a), log (∑ s, χ i a s * ψ a i s) := rfl

omit [Fintype ι] [Fintype F] [Fintype Λ] in
theorem update_update_update_apply (ψ : F → ι → Λ → ℝ) (a : F) (i : ι) (s : Λ) (x : ℝ)
    (a' : F) (i' : ι) (s' : Λ) :
    Function.update ψ a (Function.update (ψ a) i (Function.update (ψ a i) s x)) a' i' s' =
      if a' = a ∧ i' = i ∧ s' = s then x else ψ a' i' s' := by
  by_cases h1 : a' = a <;> by_cases h2 : i' = i <;> by_cases h3 : s' = s <;> simp [*]

section Derivative

variable (g : ι → Λ → ℝ) (f : ∀ a, (scope a → Λ) → ℝ) (χ : ι → F → Λ → ℝ) (ψ : F → ι → Λ → ℝ)

/-- **The partial derivative of the Bethe free entropy** with respect to the message `ψ a i s`. -/
theorem hasDerivAt_betheFreeEntropy_psi {i : ι} {a : F} (ha : i ∈ scope a) (s : Λ)
    (hZ : ∀ i, ∑ s, g i s * ∏ b ∈ univ.filter (fun b => i ∈ scope b), ψ b i s ≠ 0)
    (hZ' : ∀ i b, i ∈ scope b → ∑ s, χ i b s * ψ b i s ≠ 0) :
    HasDerivAt (fun x => betheFreeEntropy g f χ
        (Function.update ψ a (Function.update (ψ a) i (Function.update (ψ a i) s x))))
      ((g i s * ∏ b ∈ (univ.filter fun b => i ∈ scope b).erase a, ψ b i s) /
          (∑ s, g i s * ∏ b ∈ univ.filter (fun b => i ∈ scope b), ψ b i s) -
        χ i a s / ∑ s, χ i a s * ψ a i s) (ψ a i s) := by
  have hcoord := update_update_update_apply ψ a i s
  have haN : a ∈ univ.filter (fun b => i ∈ scope b) := mem_filter.2 ⟨mem_univ _, ha⟩
  -- the variable partition functions `Zⁱ'`
  have h1 : ∀ i', HasDerivAt (fun x => ∑ s', g i' s' * ∏ b ∈ univ.filter (fun b => i' ∈ scope b),
      Function.update ψ a (Function.update (ψ a) i (Function.update (ψ a i) s x)) b i' s')
      (if i' = i then g i s * ∏ b ∈ (univ.filter fun b => i ∈ scope b).erase a, ψ b i s else 0)
      (ψ a i s) := by
    intro i'
    by_cases hi : i' = i
    · subst hi
      simp only [ite_true]
      have e : ∀ x, ∑ s', g i' s' * ∏ b ∈ univ.filter (fun b => i' ∈ scope b),
          Function.update ψ a (Function.update (ψ a) i' (Function.update (ψ a i') s x)) b i' s' =
          ∑ s', g i' s' * ((if s' = s then x else ψ a i' s') *
            ∏ b ∈ (univ.filter fun b => i' ∈ scope b).erase a, ψ b i' s') := by
        intro x
        refine sum_congr rfl fun s' _ => ?_
        rw [← mul_prod_erase _ _ haN]
        simp only [hcoord, true_and]
        rw [prod_congr rfl (g := fun b => ψ b i' s') fun b hb => by simp [ne_of_mem_erase hb]]
      simp_rw [e]
      exact hasDerivAt_sum_mul_ite_mul (g i') (ψ a i')
        (fun s' => ∏ b ∈ (univ.filter fun b => i' ∈ scope b).erase a, ψ b i' s') s (ψ a i' s)
    · simp only [hi, ite_false]
      have e : ∀ x, ∑ s', g i' s' * ∏ b ∈ univ.filter (fun b => i' ∈ scope b),
          Function.update ψ a (Function.update (ψ a) i (Function.update (ψ a i) s x)) b i' s' =
          ∑ s', g i' s' * ∏ b ∈ univ.filter (fun b => i' ∈ scope b), ψ b i' s' := by
        intro x
        simp [hcoord, hi]
      simp_rw [e]
      exact hasDerivAt_const _ _
  -- the edge partition functions `Zⁱ'ᵃ'`
  have h2 : ∀ i' b, i' ∈ scope b → HasDerivAt (fun x => ∑ s', χ i' b s' *
      Function.update ψ a (Function.update (ψ a) i (Function.update (ψ a i) s x)) b i' s')
      (if i' = i ∧ b = a then χ i a s else 0) (ψ a i s) := by
    intro i' b _
    by_cases hib : i' = i ∧ b = a
    · obtain ⟨rfl, rfl⟩ := hib
      simp only [and_self, ite_true]
      have e : ∀ x, ∑ s', χ i' b s' * Function.update ψ b
          (Function.update (ψ b) i' (Function.update (ψ b i') s x)) b i' s' =
          ∑ s', χ i' b s' * (if s' = s then x else ψ b i' s') := fun x =>
        sum_congr rfl fun s' _ => by simp [hcoord]
      simp_rw [e]
      simpa using hasDerivAt_sum_mul_ite_mul (χ i' b) (ψ b i') (fun _ => 1) s (ψ b i' s)
    · simp only [hib, ite_false]
      have e : ∀ x, ∑ s', χ i' b s' * Function.update ψ a
          (Function.update (ψ a) i (Function.update (ψ a i) s x)) b i' s' =
          ∑ s', χ i' b s' * ψ b i' s' := fun x =>
        sum_congr rfl fun s' _ => by
          simp only [hcoord, show ¬(b = a ∧ i' = i ∧ s' = s) from fun h => hib ⟨h.2.1, h.1⟩,
            ite_false]
      simp_rw [e]
      exact hasDerivAt_const _ _
  have hx0 : Function.update ψ a (Function.update (ψ a) i (Function.update (ψ a i) s (ψ a i s))) =
      ψ := by simp
  have hA := HasDerivAt.fun_sum (u := univ) fun i' _ => (h1 i').log (by
    simpa only [hx0] using hZ i')
  have hB := HasDerivAt.fun_sum (u := univ) fun i' _ => HasDerivAt.fun_sum
    (u := univ.filter fun b => i' ∈ scope b) fun b hb =>
      (h2 i' b (mem_filter.1 hb).2).log (by simpa only [hx0] using hZ' i' b (mem_filter.1 hb).2)
  have hC := (hA.add (hasDerivAt_const (ψ a i s)
    (∑ a', log (∑ y : scope a' → Λ, f a' y * ∏ j : scope a', χ j a' (y j))))).sub hB
  refine (hC.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · simp only [hx0, ite_div, zero_div, sum_ite_eq', mem_univ, ite_true, add_zero]
    rw [sum_eq_single i (fun x _ hx => sum_eq_zero fun b _ => by simp [hx])
      (fun h => absurd (mem_univ i) h),
      sum_eq_single a (fun b _ hb => by simp [hb]) (fun h => absurd haN h)]
    simp only [and_self, ite_true]
  · rfl

omit [Fintype ι] [Fintype F] in
/-- The factor partition function `Zᵃ'` as a function of the message `χ j a t`: its derivative is
the sum over the configurations with `y j = t` for `a' = a`, and zero otherwise. -/
private theorem hasDerivAt_factorPartition_chi {j : ι} {a : F} (ha : j ∈ scope a) (t : Λ) (a' : F) :
    HasDerivAt (fun x => ∑ y : scope a' → Λ, f a' y * ∏ k : scope a',
      Function.update χ j (Function.update (χ j) a (Function.update (χ j a) t x)) k a' (y k))
      (if a' = a then ∑ y : scope a → Λ, if y ⟨j, ha⟩ = t then
          f a y * ∏ k ∈ (univ : Finset (scope a)).erase ⟨j, ha⟩, χ k a (y k) else 0 else 0)
      (χ j a t) := by
  have hcoord := update_update_update_apply χ j a t
  by_cases hi : a' = a
  · subst hi
    simp only [ite_true]
    have e : ∀ x, ∑ y : scope a' → Λ, f a' y * ∏ k : scope a',
        Function.update χ j (Function.update (χ j) a' (Function.update (χ j a') t x)) k a'
          (y k) = ∑ y : scope a' → Λ, f a' y *
            ((if y ⟨j, ha⟩ = t then x else χ j a' (y ⟨j, ha⟩)) *
            ∏ k ∈ (univ : Finset (scope a')).erase ⟨j, ha⟩, χ k a' (y k)) := by
      intro x
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_prod_erase _ _ (mem_univ (⟨j, ha⟩ : scope a'))]
      simp only [hcoord, true_and]
      rw [prod_congr rfl (g := fun k : scope a' => χ k a' (y k)) fun k hk => by
        have hk' : (k : ι) ≠ j := fun h => ne_of_mem_erase hk (Subtype.ext h)
        simp [hk']]
    simp_rw [e]
    exact hasDerivAt_sum_mul_ite_pred_mul (fun y : scope a' → Λ => y ⟨j, ha⟩ = t) (f a')
      (fun y => χ j a' (y ⟨j, ha⟩))
      (fun y => ∏ k ∈ (univ : Finset (scope a')).erase ⟨j, ha⟩, χ k a' (y k)) (χ j a' t)
  · simp only [hi, ite_false]
    have e : ∀ x, ∑ y : scope a' → Λ, f a' y * ∏ k : scope a',
        Function.update χ j (Function.update (χ j) a (Function.update (χ j a) t x)) k a'
          (y k) = ∑ y : scope a' → Λ, f a' y * ∏ k : scope a', χ k a' (y k) := fun x => by
      simp [hcoord, hi]
    simp_rw [e]
    exact hasDerivAt_const _ _

omit [Fintype ι] [Fintype F] in
/-- The edge partition function `Zⁱ'ᵇ` as a function of the message `χ j a t`: its derivative is
`ψ a j t` for `(i', b) = (j, a)` and zero otherwise. -/
private theorem hasDerivAt_edgePartition_chi {j : ι} {a : F} (t : Λ) (i' : ι) (b : F) :
    HasDerivAt (fun x => ∑ s',
      Function.update χ j (Function.update (χ j) a (Function.update (χ j a) t x)) i' b s' *
        ψ b i' s') (if i' = j ∧ b = a then ψ a j t else 0) (χ j a t) := by
  have hcoord := update_update_update_apply χ j a t
  by_cases hib : i' = j ∧ b = a
  · obtain ⟨rfl, rfl⟩ := hib
    simp only [and_self, ite_true]
    have e : ∀ x, ∑ s', Function.update χ i' (Function.update (χ i') b
        (Function.update (χ i' b) t x)) i' b s' * ψ b i' s' =
        ∑ s', (if s' = t then x else χ i' b s') * ψ b i' s' := fun x =>
      sum_congr rfl fun s' _ => by simp [hcoord]
    simp_rw [e]
    simpa using hasDerivAt_sum_mul_ite_mul (fun _ => 1) (χ i' b) (ψ b i') t (χ i' b t)
  · simp only [hib, ite_false]
    have e : ∀ x, ∑ s', Function.update χ j (Function.update (χ j) a
        (Function.update (χ j a) t x)) i' b s' * ψ b i' s' = ∑ s', χ i' b s' * ψ b i' s' :=
      fun x => sum_congr rfl fun s' _ => by
        simp only [hcoord, show ¬(i' = j ∧ b = a ∧ s' = t) from fun h => hib ⟨h.1, h.2.1⟩,
          ite_false]
    simp_rw [e]
    exact hasDerivAt_const _ _

/-- **The partial derivative of the Bethe free entropy** with respect to the message `χ j a t`. -/
theorem hasDerivAt_betheFreeEntropy_chi {j : ι} {a : F} (ha : j ∈ scope a) (t : Λ)
    (hZ : ∀ a, ∑ y : scope a → Λ, f a y * ∏ k : scope a, χ k a (y k) ≠ 0)
    (hZ' : ∀ i b, i ∈ scope b → ∑ s, χ i b s * ψ b i s ≠ 0) :
    HasDerivAt (fun x => betheFreeEntropy g f
        (Function.update χ j (Function.update (χ j) a (Function.update (χ j a) t x))) ψ)
      ((∑ y : scope a → Λ, if y ⟨j, ha⟩ = t then
          f a y * ∏ k ∈ (univ : Finset (scope a)).erase ⟨j, ha⟩, χ k a (y k) else 0) /
          (∑ y : scope a → Λ, f a y * ∏ k : scope a, χ k a (y k)) -
        ψ a j t / ∑ s, χ j a s * ψ a j s) (χ j a t) := by
  have hcoord := update_update_update_apply χ j a t
  have hx0 : Function.update χ j (Function.update (χ j) a (Function.update (χ j a) t (χ j a t))) =
      χ := by simp
  -- the factor partition functions `Zᵃ'`
  have h1 := hasDerivAt_factorPartition_chi f χ ha t
  have h2 := fun i' b (_ : i' ∈ scope b) =>
    hasDerivAt_edgePartition_chi χ ψ (j := j) (a := a) t i' b
  have hA := HasDerivAt.fun_sum (u := univ) fun a' _ => (h1 a').log (by
    simpa only [hx0] using hZ a')
  have hB := HasDerivAt.fun_sum (u := univ) fun i' _ => HasDerivAt.fun_sum
    (u := univ.filter fun b => i' ∈ scope b) fun b hb =>
      (h2 i' b (mem_filter.1 hb).2).log (by simpa only [hx0] using hZ' i' b (mem_filter.1 hb).2)
  have hC := ((hasDerivAt_const (χ j a t)
    (∑ i', log (∑ s, g i' s * ∏ a ∈ univ.filter (fun a => i' ∈ scope a), ψ a i' s))).add hA).sub hB
  refine (hC.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · simp only [hx0, ite_div, zero_div, sum_ite_eq', mem_univ, ite_true, zero_add]
    rw [sum_eq_single j (fun x _ hx => sum_eq_zero fun b _ => by simp [hx])
      (fun h => absurd (mem_univ j) h),
      sum_eq_single a (fun b _ hb => by simp [hb]) (fun h => absurd
        (mem_filter.2 ⟨mem_univ _, ha⟩ : a ∈ univ.filter fun b => j ∈ scope b) h)]
    simp only [and_self, ite_true]
  · rfl

end Derivative

/-- **Stationarity with a Lagrange multiplier forces belief propagation** (algebraic core of
Exercise 5.2). For normalized `χ`, `ψ` and the weights `u`, the gradient `u s / Z - χ s / Z'` of
`log Z - log Z'` with `Z = ∑ u ψ` and `Z' = ∑ χ ψ` is constant in `s` iff it vanishes iff
`χ = u / ∑ u`: the multiplier vanishes because `∑ ψ (u s / Z - χ s / Z') = 0`. -/
theorem tfae_stationary_iff_normalized {S : Type*} [Fintype S] (u χ ψ : S → ℝ)
    (hχ : ∑ s, χ s = 1) (hψ : ∑ s, ψ s = 1) (hZ : ∑ s, u s * ψ s ≠ 0)
    (hZ' : ∑ s, χ s * ψ s ≠ 0) :
    List.TFAE [∃ c, ∀ s, u s / ∑ s, u s * ψ s - χ s / ∑ s, χ s * ψ s = c,
      ∀ s, u s / ∑ s, u s * ψ s - χ s / ∑ s, χ s * ψ s = 0,
      ∀ s, χ s * ∑ s, u s = u s] := by
  set Z := ∑ s, u s * ψ s with hZdef
  set Z' := ∑ s, χ s * ψ s with hZ'def
  set W := ∑ s, u s with hWdef
  tfae_have 1 → 2 := by
    rintro ⟨c, hc⟩
    have h0 : ∑ s, ψ s * (u s / Z - χ s / Z') = 0 := by
      have e1 : ∑ s, ψ s * (u s / Z) = 1 :=
        calc ∑ s, ψ s * (u s / Z) = (∑ s, u s * ψ s) / Z := by
              rw [sum_div]; exact sum_congr rfl fun s _ => by ring
          _ = 1 := div_self hZ
      have e2 : ∑ s, ψ s * (χ s / Z') = 1 :=
        calc ∑ s, ψ s * (χ s / Z') = (∑ s, χ s * ψ s) / Z' := by
              rw [sum_div]; exact sum_congr rfl fun s _ => by ring
          _ = 1 := div_self hZ'
      simp only [mul_sub, sum_sub_distrib, e1, e2, sub_self]
    have hc0 : c = 0 := by
      rw [← one_mul c, ← hψ, sum_mul, ← h0]
      exact sum_congr rfl fun s _ => by rw [hc s]
    intro s
    rw [hc s, hc0]
  tfae_have 2 → 3 := by
    intro h s
    have hs : ∀ s, χ s = u s * Z' / Z := fun s => by
      have := h s
      rw [sub_eq_zero, div_eq_div_iff hZ hZ'] at this
      rw [eq_div_iff hZ]
      linarith
    have hsum : W * Z' = Z := by
      have := hχ
      rw [sum_congr rfl fun s _ => hs s, ← sum_div, ← sum_mul, div_eq_one_iff_eq hZ] at this
      linarith
    rw [hs s, div_mul_eq_mul_div, div_eq_iff hZ]
    linear_combination u s * hsum
  tfae_have 3 → 2 := by
    intro h s
    have hZW : Z' * W = Z :=
      calc Z' * W = ∑ s, (χ s * W) * ψ s := by
            rw [hZ'def, sum_mul]; exact sum_congr rfl fun s _ => by ring
        _ = Z := sum_congr rfl fun s _ => by rw [h s]
    rw [sub_eq_zero, div_eq_div_iff hZ hZ']
    linear_combination (χ s) * hZW - Z' * h s
  tfae_have 2 → 1 := fun h => ⟨0, h⟩
  tfae_finish


section Stationarity

variable (g : ι → Λ → ℝ) (f : ∀ a, (scope a → Λ) → ℝ) (χ : ι → F → Λ → ℝ) (ψ : F → ι → Λ → ℝ)

/-- **Exercise 5.2, for the messages `ψ a i`.** If `χ i a` and `ψ a i` are normalized, the partial
derivatives of the Bethe free entropy in the entries of `ψ a i` are constant (a Lagrange multiplier
for the normalization of `ψ a i`) iff they all vanish, iff `χ i a` is the belief propagation
update `χ i a s = g i s ∏_{b ∋ i, b ≠ a} ψ b i s / ∑ₜ g i t ∏_{b ∋ i, b ≠ a} ψ b i t`. -/
theorem betheFreeEntropy_psi_tfae {i : ι} {a : F} (ha : i ∈ scope a)
    (hχ : ∑ s, χ i a s = 1) (hψ : ∑ s, ψ a i s = 1)
    (hZ : ∀ i, ∑ s, g i s * ∏ b ∈ univ.filter (fun b => i ∈ scope b), ψ b i s ≠ 0)
    (hZ' : ∀ i b, i ∈ scope b → ∑ s, χ i b s * ψ b i s ≠ 0) :
    List.TFAE
      [∃ c, ∀ s, HasDerivAt (fun x => betheFreeEntropy g f χ
        (Function.update ψ a (Function.update (ψ a) i (Function.update (ψ a i) s x)))) c
          (ψ a i s),
       ∀ s, HasDerivAt (fun x => betheFreeEntropy g f χ
        (Function.update ψ a (Function.update (ψ a) i (Function.update (ψ a i) s x)))) 0
          (ψ a i s),
       ∀ s, χ i a s * (∑ t, g i t * ∏ b ∈ (univ.filter fun b => i ∈ scope b).erase a, ψ b i t) =
        g i s * ∏ b ∈ (univ.filter fun b => i ∈ scope b).erase a, ψ b i s] := by
  have haN : a ∈ univ.filter (fun b => i ∈ scope b) := mem_filter.2 ⟨mem_univ _, ha⟩
  have hZi : ∑ s, g i s * ∏ b ∈ univ.filter (fun b => i ∈ scope b), ψ b i s =
      ∑ s, (g i s * ∏ b ∈ (univ.filter fun b => i ∈ scope b).erase a, ψ b i s) * ψ a i s :=
    sum_congr rfl fun s _ => by rw [← mul_prod_erase _ _ haN]; ring
  have key := tfae_stationary_iff_normalized
    (fun s => g i s * ∏ b ∈ (univ.filter fun b => i ∈ scope b).erase a, ψ b i s)
    (χ i a) (ψ a i) hχ hψ (hZi ▸ hZ i) (hZ' i a ha)
  rw [← hZi] at key
  have hd := hasDerivAt_betheFreeEntropy_psi g f χ ψ ha
  have e1 : ∀ c, (∀ s, HasDerivAt (fun x => betheFreeEntropy g f χ
        (Function.update ψ a (Function.update (ψ a) i (Function.update (ψ a i) s x)))) c
          (ψ a i s)) ↔ ∀ s, (g i s * ∏ b ∈ (univ.filter fun b => i ∈ scope b).erase a, ψ b i s) /
            (∑ s, g i s * ∏ b ∈ univ.filter (fun b => i ∈ scope b), ψ b i s) -
              χ i a s / ∑ s, χ i a s * ψ a i s = c := fun c =>
    forall_congr' fun s => ⟨fun h => ((hd s hZ hZ').unique h), fun h => h ▸ hd s hZ hZ'⟩
  simp only [e1] at key ⊢
  exact key

/-- **Exercise 5.2, for the messages `χ j a`.** The partial derivatives of the Bethe free entropy
in the entries of a normalized `χ j a` are constant iff they vanish, iff `ψ a j` is the belief
propagation update of the incoming messages `χ k a`, `k ≠ j`. -/
theorem betheFreeEntropy_chi_tfae {j : ι} {a : F} (ha : j ∈ scope a)
    (hχ : ∑ t, χ j a t = 1) (hψ : ∑ t, ψ a j t = 1)
    (hZ : ∀ a, ∑ y : scope a → Λ, f a y * ∏ k : scope a, χ k a (y k) ≠ 0)
    (hZ' : ∀ i b, i ∈ scope b → ∑ s, χ i b s * ψ b i s ≠ 0) :
    List.TFAE
      [∃ c, ∀ t, HasDerivAt (fun x => betheFreeEntropy g f
        (Function.update χ j (Function.update (χ j) a (Function.update (χ j a) t x))) ψ) c
          (χ j a t),
       ∀ t, HasDerivAt (fun x => betheFreeEntropy g f
        (Function.update χ j (Function.update (χ j) a (Function.update (χ j a) t x))) ψ) 0
          (χ j a t),
       ∀ t, ψ a j t * (∑ t', ∑ y : scope a → Λ, if y ⟨j, ha⟩ = t' then
          f a y * ∏ k ∈ (univ : Finset (scope a)).erase ⟨j, ha⟩, χ k a (y k) else 0) =
        ∑ y : scope a → Λ, if y ⟨j, ha⟩ = t then
          f a y * ∏ k ∈ (univ : Finset (scope a)).erase ⟨j, ha⟩, χ k a (y k) else 0] := by
  set V : Λ → ℝ := fun t => ∑ y : scope a → Λ, if y ⟨j, ha⟩ = t then
    f a y * ∏ k ∈ (univ : Finset (scope a)).erase ⟨j, ha⟩, χ k a (y k) else 0 with hV
  have hZa : ∑ y : scope a → Λ, f a y * ∏ k : scope a, χ k a (y k) = ∑ t, V t * χ j a t := by
    simp only [hV, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [ite_mul, zero_mul]
    rw [sum_ite_eq]
    simp only [mem_univ, ite_true]
    rw [← mul_prod_erase _ _ (mem_univ (⟨j, ha⟩ : scope a))]
    ring
  have hZ'' : ∑ t, χ j a t * ψ a j t = ∑ t, ψ a j t * χ j a t :=
    sum_congr rfl fun t _ => mul_comm _ _
  have key := tfae_stationary_iff_normalized V (ψ a j) (χ j a) hψ hχ
    (hZa ▸ hZ a) (hZ'' ▸ hZ' j a ha)
  rw [← hZa, ← hZ''] at key
  have hd := hasDerivAt_betheFreeEntropy_chi g f χ ψ ha
  have e1 : ∀ c, (∀ t, HasDerivAt (fun x => betheFreeEntropy g f
        (Function.update χ j (Function.update (χ j) a (Function.update (χ j a) t x))) ψ) c
          (χ j a t)) ↔ ∀ t, V t / (∑ y : scope a → Λ, f a y * ∏ k : scope a, χ k a (y k)) -
            ψ a j t / ∑ s, χ j a s * ψ a j s = c := fun c =>
    forall_congr' fun t => ⟨fun h => ((hd t hZ hZ').unique h), fun h => h ▸ hd t hZ hZ'⟩
  simp only [e1]
  exact key

end Stationarity

end FactorGraph
