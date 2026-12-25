/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import LeanMachineLearning.ForMathlib.Analysis.Calculus.GronwallDecay

/-!
# Grönwall's inequality run backwards from the right endpoint

Interpolation arguments compare a quantity at time `t` with its value at the right endpoint of the
interval.
This is the time reversal of `gronwall_exponential_decay_Icc`.
-/

@[expose] public section

open Set

variable {a b K : ℝ}

/-- If `g` is continuous on `[a, b]`, differentiable on `(a, b)` and `g' ≥ -K g` there, then
`g t ≤ exp (K (b - t)) g b` for every `t ∈ [a, b]`. -/
theorem le_exp_mul_endpoint_of_neg_mul_le_deriv {g g' : ℝ → ℝ}
    (hc : ContinuousOn g (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hb : ∀ t ∈ Ioo a b, -(K * g t) ≤ g' t) {t : ℝ} (ht : t ∈ Icc a b) :
    g t ≤ Real.exp (K * (b - t)) * g b := by
  have hmem {u : ℝ} (hu : u ∈ Ioo 0 (b - a)) : b - u ∈ Ioo a b :=
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h := gronwall_exponential_decay_Icc (E := fun u => g (b - u)) (E' := fun u => -g' (b - u))
    (a := 0) (b := b - a) (c := -K)
    (hc.comp (by fun_prop) fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (fun u hu => (hd (b - u) (hmem hu)).comp_const_sub b u)
    (fun u hu => by linarith [hb (b - u) (hmem hu)]) (t := b - t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa [mul_comm] using h

/-- The same comparison with the derivative bound stated pointwise, so callers need not choose a
global derivative function. -/
theorem le_exp_mul_endpoint_of_exists_hasDerivAt {g : ℝ → ℝ} (hc : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, ∃ d, HasDerivAt g d t ∧ -(K * g t) ≤ d) {t : ℝ} (ht : t ∈ Icc a b) :
    g t ≤ Real.exp (K * (b - t)) * g b := by
  choose! g' hd' hb using hd
  exact le_exp_mul_endpoint_of_neg_mul_le_deriv hc hd' hb ht

/-- **Forward affine Grönwall comparison on `[0, 1]`:** if `ψ ≥ 0` is continuous on `[0, 1]` and
satisfies `ψ'(t) ≤ K * ψ(t) + ε` (`K, ε ≥ 0`) on the interior `(0, 1)`, then
`ψ(s) ≤ exp(K + 1) * (ψ(0) + ε)` for every `s ∈ [0, 1]`. -/
theorem le_exp_mul_add_of_exists_hasDerivAt_Ioo {ψ : ℝ → ℝ} {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hc : ContinuousOn ψ (Icc (0 : ℝ) 1)) (hψ0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ψ s)
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt ψ d s ∧ d ≤ K * ψ s + ε)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ψ s ≤ Real.exp (K + 1) * (ψ 0 + ε) := by
  choose! ψ' hψ' hle using hd
  -- `ψ + ε` grows at most at the rate `K + 1`
  have h := gronwall_exponential_decay_Icc (E := fun t => ψ t + ε) (c := -(K + 1))
    (hc.add continuousOn_const) (fun t ht => (hψ' t ht).add_const ε) (fun t ht => by
      have := mul_nonneg hK hε
      linarith [hle t ht, hψ0 t (Ioo_subset_Icc_self ht)]) hs
  have h0 := hψ0 0 ⟨le_rfl, zero_le_one⟩
  calc ψ s ≤ (ψ 0 + ε) * Real.exp (-(-(K + 1)) * (s - 0)) := (le_add_of_nonneg_right hε).trans h
    _ ≤ (ψ 0 + ε) * Real.exp (K + 1) := by
        gcongr
        rw [neg_neg, sub_zero]
        exact mul_le_of_le_one_right (by positivity) hs.2
    _ = Real.exp (K + 1) * (ψ 0 + ε) := mul_comm _ _

/-- **Backward affine Grönwall comparison on `[0, 1]` (Talagrand, Lemma A.13.1):** if `ψ ≥ 0` is
continuous on `[0, 1]` and satisfies `-(K * ψ t + ε) ≤ ψ' t` (`K, ε ≥ 0`) on `(0, 1)`, then
`ψ s ≤ exp (K + 1) * (ψ 1 + ε)` for every `s ∈ [0, 1]`. -/
theorem le_exp_mul_add_endpoint_of_exists_hasDerivAt_Ioo {ψ : ℝ → ℝ} {K ε : ℝ} (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (hc : ContinuousOn ψ (Icc (0 : ℝ) 1)) (hψ0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ψ s)
    (hd : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ d, HasDerivAt ψ d s ∧ -(K * ψ s + ε) ≤ d)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ψ s ≤ Real.exp (K + 1) * (ψ 1 + ε) := by
  have hmaps : MapsTo (fun u : ℝ => 1 - u) (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have h := le_exp_mul_add_of_exists_hasDerivAt_Ioo (ψ := fun u => ψ (1 - u)) hK hε
    (hc.comp (by fun_prop) hmaps) (fun u hu => hψ0 (1 - u) (hmaps hu))
    (fun u hu => by
      obtain ⟨d, hdu, hdb⟩ := hd (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      exact ⟨-d, hdu.comp_const_sub 1 u, by linarith⟩)
    (s := 1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa only [sub_sub_cancel, sub_zero] using h
