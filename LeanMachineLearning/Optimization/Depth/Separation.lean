/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Depth.AffinePieces
import LeanMachineLearning.Optimization.Depth.ReLUCalculus

/-!
# Depth separation theorem (Section 5.2, Theorem 5.1)

For `L ≥ 2` the function `f = Δ^(L² + 2)` is computed by a ReLU network with `O(L²)` layers and
nodes, but every ReLU network with at most `2^L` nodes and at most `L` layers has a distance
bounded below from `f` in `L¹([0, 1])` (Telgarsky 2015, 2016).

## Main results

* `deltaTentIter_network_size` : the network of `Δ^n` has `n` hidden layers of width 3.
* `le_integral_abs_deltaTentIter_sub` : the counting argument. A function with at most `N` affine
  pieces has `L¹` distance at least `(2^(n-1) - N + 1) / 2^(n+1)` from `Δ^n`.
* `one_eighth_le_integral_abs_deltaTentIter_sub_eval` : Theorem 5.1.
-/

@[expose] public section

open Finset NeuralNetwork

namespace Depth

/-! ### The deep network -/

/-- `Δ^n` is computed on the whole line by a ReLU network with `n` hidden layers of width 3. For
`n = L² + 2` these are `3 L² + 6` nodes, as in Theorem 5.1, and `L² + 2` hidden layers. -/
theorem deltaTentIter_network_size (n : ℕ) :
    ∃ N : MLP relu 1 1, N.hiddenWidths = List.replicate n 3 ∧
      ∀ x, N.eval (fun _ => x) 0 = deltaTentIter n x := by
  have h : ∃ F : (Fin 1 → ℝ) → Fin 1 → ℝ, IsReLUNetwork (List.replicate n 3) F ∧
      ∀ x, F x 0 = deltaTentIter n (x 0) := by
    induction n with
    | zero => exact ⟨fun x => x, fun j => .apply j, fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨F, hF, h⟩ := ih
      have hA (l : Fin 3) : IsAffineFunctional fun y : Fin 1 → ℝ =>
          ![y 0, y 0 - 1 / 2, y 0 - 1] l := by
        fin_cases l
        exacts [.apply 0, (IsAffineFunctional.apply 0).sub (.const _),
          (IsAffineFunctional.apply 0).sub (.const _)]
      have hB (_ : Fin 1) : IsAffineFunctional fun z : Fin 3 → ℝ => 2 * z 0 - 4 * z 1 + 2 * z 2 :=
        (((IsAffineFunctional.apply 0).const_mul 2).sub
          ((IsAffineFunctional.apply 1).const_mul 4)).add ((IsAffineFunctional.apply 2).const_mul 2)
      refine ⟨_, List.replicate_succ' (n := n) (a := 3) ▸ (IsReLUNetwork.of_layer hA hB).comp hF,
        fun x => ?_⟩
      simp [h, deltaTentIter_succ, deltaTent]
  obtain ⟨F, hF, h⟩ := h
  obtain ⟨N, hN, rfl⟩ := isReLUNetwork_iff.1 hF
  exact ⟨N, hN, fun x => h _⟩

/-! ### The counting argument -/

private lemma integral_abs_sub_affine_ge {f : ℝ → ℝ} {a b c d p q : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, f x = c * x + d) :
    |(c - p) * (b ^ 2 - a ^ 2) / 2 + (d - q) * (b - a)| ≤
      ∫ x in a..b, |f x - (p * x + q)| := by
  have h : ∫ x in a..b, (f x - (p * x + q)) =
      (c - p) * (b ^ 2 - a ^ 2) / 2 + (d - q) * (b - a) := by
    have h1 : ∫ x in a..b, (f x - (p * x + q)) = ∫ x in a..b, ((c - p) * x + (d - q)) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [Set.uIcc_of_le hab] at hx
        simp only [hf x hx]
        ring
    rw [h1, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      (by simp), intervalIntegral.integral_const_mul, integral_id]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [← h]
  exact intervalIntegral.abs_integral_le_integral_abs hab

/-- An affine function has `L¹` distance at least `1 / 4` from `Δ` on `[0, 1]`. The sign function
that is `1` on `[1/4, 3/4]` and `-1` elsewhere is orthogonal to the affine functions, and its
integral against `Δ` is `1 / 4`. -/
theorem le_integral_abs_deltaTent_sub_affine (p q : ℝ) :
    1 / 4 ≤ ∫ x in (0 : ℝ)..1, |deltaTent x - (p * x + q)| := by
  have hc : Continuous fun x => |deltaTent x - (p * x + q)| :=
    ((continuous_deltaTent).sub (by fun_prop)).abs
  have hl (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : deltaTent x = 2 * x + 0 := by
    rcases h1.lt_or_eq with h1 | rfl
    · rw [deltaTent_of_Ico_left x ⟨h0, h1⟩, add_zero]
    · rw [deltaTent_of_Icc _ (by norm_num)]
      norm_num
  have hr (x : ℝ) (h0 : 1 / 2 ≤ x) (h1 : x ≤ 1) : deltaTent x = -2 * x + 2 := by
    rw [deltaTent_of_Icc _ ⟨by linarith, h1⟩, ite_eq_right h0.not_gt]
    ring
  have h1 := integral_abs_sub_affine_ge (p := p) (q := q) (a := 0) (b := 1 / 4) (by norm_num)
    fun x hx => hl x hx.1 (by linarith [hx.2])
  have h2 := integral_abs_sub_affine_ge (p := p) (q := q) (a := 1 / 4) (b := 1 / 2) (by norm_num)
    fun x hx => hl x (by linarith [hx.1]) hx.2
  have h3 := integral_abs_sub_affine_ge (p := p) (q := q) (a := 1 / 2) (b := 3 / 4) (by norm_num)
    fun x hx => hr x hx.1 (by linarith [hx.2])
  have h4 := integral_abs_sub_affine_ge (p := p) (q := q) (a := 3 / 4) (b := 1) (by norm_num)
    fun x hx => hr x (by linarith [hx.1]) hx.2
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (3 / 4))
      (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2))
      (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 4))
      (hc.intervalIntegrable _ _)]
  linarith [(abs_le.1 h1).1, (abs_le.1 h2).2, (abs_le.1 h3).2, (abs_le.1 h4).1]

/-- **The counting argument of Theorem 5.1.** A continuous function with at most `N` affine pieces
is affine on all but `N - 1` of the `2^n` intervals of length `2^(-n)`, and on each of them the
function `Δ^(n+1)` is a copy of `Δ`. -/
theorem le_integral_abs_deltaTentIter_sub {g : ℝ → ℝ} (hg : Continuous g) {N : ℕ}
    (hN : N_A(g) ≤ N) (n : ℕ) :
    (2 ^ n - N + 1) * (1 / 4 / 2 ^ n) ≤ ∫ x in (0 : ℝ)..1, |deltaTentIter (n + 1) x - g x| := by
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have key := le_integral_of_isAffinePieceOn (h := fun x => |deltaTentIter (n + 1) x - g x|)
    (m := 2 ^ n) (δ := 1 / 4 / 2 ^ n) hN (by positivity) (by positivity)
    (fun a b => (((continuous_deltaTentIter _).sub hg).abs).intervalIntegrable a b)
    (fun x => abs_nonneg _) fun i hi ⟨p, q, hpq⟩ => ?_
  · simpa using key
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_succ] at hpq ⊢
  have hle : (i : ℝ) / 2 ^ n ≤ (i + 1) / 2 ^ n := by gcongr; linarith
  have h : ∫ x in (i / 2 ^ n : ℝ)..(i + 1) / 2 ^ n, |deltaTentIter (n + 1) x - g x| =
      ∫ x in (i / 2 ^ n : ℝ)..(i + 1) / 2 ^ n,
        |deltaTent (2 ^ n * x - i) - (p / 2 ^ n * (2 ^ n * x - i) + (p * i / 2 ^ n + q))| := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hle] at hx
    rw [hpq x hx, deltaTentIter_copies (n + 1) (by omega) ⟨i, hi⟩ x hx]
    congr 2
    field_simp
    ring
  have hleft : 2 ^ n * ((i : ℝ) / 2 ^ n) - i = 0 := by rw [mul_div_cancel₀ _ hp.ne', sub_self]
  have hright : 2 ^ n * (((i : ℝ) + 1) / 2 ^ n) - i = 1 := by
    rw [mul_div_cancel₀ _ hp.ne', add_sub_cancel_left]
  rw [h, intervalIntegral.integral_comp_mul_sub
    (fun u => |deltaTent u - (p / 2 ^ n * u + (p * i / 2 ^ n + q))|) hp.ne', hleft, hright]
  rw [smul_eq_mul, div_eq_inv_mul (1 / 4)]
  exact mul_le_mul_of_nonneg_left (le_integral_abs_deltaTent_sub_affine _ _) (by positivity)

/-! ### Depth separation theorem -/

/-- A ReLU network with at most `L ≥ 2` hidden layers and at most `2^L` nodes has at most `2^(L²)`
affine pieces. -/
theorem numAffinePieces_le_two_pow_sq {L : ℕ} (hL : 2 ≤ L) (N : MLP relu 1 1)
    (hlen : N.hiddenWidths.length ≤ L) (hsum : N.hiddenWidths.sum ≤ 2 ^ L) :
    N_A(fun x => N.eval (fun _ => x) 0) ≤ (2 ^ L ^ 2 : ℕ) := by
  by_cases h0 : 0 ∈ N.hiddenWidths
  · rw [numAffinePieces_eq_one_of_zero_mem N h0 fun x _ => x]
    exact_mod_cast Nat.one_le_two_pow
  refine (numAffinePieces_network_le_prod N h0 0).trans (Nat.cast_le.2 ?_)
  refine Nat.cast_le.1 ((two_pow_mul_prod_hiddenWidths_le N).trans ?_)
  generalize N.hiddenWidths.length = l at hlen
  generalize N.hiddenWidths.sum = m at hsum
  have hm : (m : ℝ) ≤ 2 ^ L := by exact_mod_cast hsum
  push_cast
  obtain rfl | rfl | hl : l = 0 ∨ l = 1 ∨ 2 ≤ l := by omega
  · simpa using one_le_pow₀ (M₀ := ℝ) one_le_two
  · calc (2 * m / (1 : ℕ) : ℝ) ^ 1 ≤ 2 ^ (L + 1) := by simp [pow_succ']; linarith
      _ ≤ 2 ^ L ^ 2 := pow_le_pow_right₀ one_le_two (by nlinarith)
  · have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
    calc (2 * m / l : ℝ) ^ l ≤ (2 ^ L) ^ l := by
          gcongr
          rw [div_le_iff₀ (by linarith)]
          nlinarith [show (0 : ℝ) ≤ m from m.cast_nonneg]
      _ ≤ (2 ^ L) ^ L := pow_le_pow_right₀ (one_le_pow₀ one_le_two) hlen
      _ = 2 ^ L ^ 2 := by rw [← pow_mul, sq]

/-- **Theorem 5.1** (Telgarsky 2015, 2016). Let `L ≥ 2`. Every ReLU network with at most `2^L` nodes
and at most `L` hidden layers has `L¹` distance at least `1 / 8` from `Δ^(L² + 2)` on `[0, 1]`. The
notes have the constant `1 / 32`. The network of `Δ^(L² + 2)` is `deltaTentIter_network_size`. -/
theorem one_eighth_le_integral_abs_deltaTentIter_sub_eval {L : ℕ} (hL : 2 ≤ L) (N : MLP relu 1 1)
    (hlen : N.hiddenWidths.length ≤ L) (hsum : N.hiddenWidths.sum ≤ 2 ^ L) :
    1 / 8 ≤ ∫ x in (0 : ℝ)..1, |deltaTentIter (L ^ 2 + 2) x - N.eval (fun _ => x) 0| := by
  have hc : Continuous fun x : ℝ => N.eval (fun _ => x) 0 :=
    (continuous_apply 0).comp ((N.continuous_eval continuous_relu).comp (by fun_prop))
  refine le_trans ?_ (le_integral_abs_deltaTentIter_sub hc
    (numAffinePieces_le_two_pow_sq hL N hlen hsum) (L ^ 2 + 1))
  have hp : (0 : ℝ) < 2 ^ L ^ 2 := by positivity
  push_cast
  rw [pow_succ, ← sub_nonneg]
  have e : ((2 : ℝ) ^ L ^ 2 * 2 - 2 ^ L ^ 2 + 1) * (1 / 4 / (2 ^ L ^ 2 * 2)) - 1 / 8 =
      1 / (8 * 2 ^ L ^ 2) := by
    field_simp
    ring
  rw [e]
  positivity

end Depth

end
