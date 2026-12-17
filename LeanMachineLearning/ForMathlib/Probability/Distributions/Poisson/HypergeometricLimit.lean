/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.OneAddPow
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The Poisson limit of the hypergeometric law

Draw `M` elements without replacement among `L`, of which `K` are marked. The number of marked
elements drawn equals `k` with probability `C(K, k) C(L - K, M - k) / C(L, M)`. When
`K, M → ∞` and `K M / L → r` this tends to `e^{-r} r^k / k!`. This is the counterpart for sampling
without replacement of the Poisson limit theorem
`ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop`.
-/

@[expose] public section

open Filter Finset Real
open scoped Topology Nat

namespace Nat

/-- `C(a, b) = C(a + s, b) ∏_{j < s} (1 - b / (a + j + 1))` for `b ≤ a`. -/
theorem cast_choose_eq_choose_add_mul_prod {a b : ℕ} (h : b ≤ a) (s : ℕ) :
    (a.choose b : ℝ) = (a + s).choose b * ∏ j ∈ range s, (1 - b / (a + j + 1) : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hstep : ((a + s).choose b : ℝ) =
        (a + (s + 1)).choose b * (1 - b / (a + s + 1) : ℝ) := by
      have h' := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq (a + s) b)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : b ≤ a + s + 1)] at h'
      push_cast at h'
      have h0 : (a + s + 1 : ℝ) ≠ 0 := by positivity
      rw [← add_assoc, one_sub_div h0, mul_div_assoc', eq_div_iff h0]
      linarith
    rw [ih, hstep, prod_range_succ]
    ring

end Nat

namespace ProbabilityTheory

/-- **The Poisson limit of the hypergeometric law**: if `K, M → ∞`, `K, M ≤ L` and
`K M / L → r`, then `C(K, k) C(L - K, M - k) / C(L, M) → e^{-r} r^k / k!`. -/
theorem tendsto_choose_mul_choose_div_choose {α : Type*} {l : Filter α} {K M L : α → ℕ} {r : ℝ}
    (hK : Tendsto K l atTop) (hM : Tendsto M l atTop) (hKL : ∀ᶠ x in l, K x ≤ L x)
    (hML : ∀ᶠ x in l, M x ≤ L x) (h : Tendsto (fun x => (K x : ℝ) * M x / L x) l (𝓝 r))
    (k : ℕ) :
    Tendsto (fun x => ((K x).choose k : ℝ) * (L x - K x).choose (M x - k) / (L x).choose (M x))
      l (𝓝 (exp (-r) * r ^ k / k !)) := by
  have hKR : Tendsto (fun x => (K x : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hK
  have hMR : Tendsto (fun x => (M x : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hM
  have hLR : Tendsto (fun x => (L x : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono' l hKL hK)
  -- the ratios `K / L` and `M / L` vanish
  have hsmall : ∀ {A B : α → ℕ}, Tendsto B l atTop → (∀ᶠ x in l, A x ≤ L x) →
      Tendsto (fun x => (A x : ℝ) * B x / L x) l (𝓝 r) →
      Tendsto (fun x => (A x : ℝ) / L x) l (𝓝 0) := by
    intro A B hB _ hAB
    have hBR : Tendsto (fun x => (B x : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hB
    refine (hAB.div_atTop hBR).congr' ?_
    filter_upwards [hBR.eventually_gt_atTop 0] with x hx
    field_simp
  have hKsmall := hsmall hM hKL h
  have hMsmall := hsmall hK hML (h.congr fun x => by rw [mul_comm])
  have hinv : ∀ {A : α → ℝ}, Tendsto A l atTop → ∀ c : ℝ,
      Tendsto (fun x => c / A x) l (𝓝 0) := fun hA c => hA.const_div_atTop c
  have hlarge : ∀ᶠ x in l, k ≤ K x ∧ k ≤ M x ∧ K x ≤ L x ∧ K x + M x ≤ L x := by
    filter_upwards [hK.eventually_ge_atTop k, hM.eventually_ge_atTop k, hKL,
      hLR.eventually_gt_atTop 0, hKsmall.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      hMsmall.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with x h1 h2 h3 h4 h5 h6
    refine ⟨h1, h2, h3, ?_⟩
    rw [div_lt_iff₀ h4] at h5 h6
    exact_mod_cast (by linarith : (K x : ℝ) + M x ≤ L x)
  -- the factor `(K)_k (M)_k / (L)_k`
  have hfirst : Tendsto (fun x => ∏ i ∈ range k,
      ((K x : ℝ) - i) * ((M x : ℝ) - i) / ((L x : ℝ) - i)) l (𝓝 (r ^ k)) := by
    have hfac : ∀ i ∈ range k, Tendsto (fun x =>
        ((K x : ℝ) - i) * ((M x : ℝ) - i) / ((L x : ℝ) - i)) l (𝓝 r) := fun i _ => by
      have hlim := (h.mul (((hinv hKR i).const_sub 1).mul ((hinv hMR i).const_sub 1))).div
        ((hinv hLR i).const_sub 1) (by norm_num)
      simp only [sub_zero, mul_one, div_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [hKR.eventually_gt_atTop (i : ℝ), hMR.eventually_gt_atTop (i : ℝ),
        hLR.eventually_gt_atTop (i : ℝ)] with x h1 h2 h3
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h1' : (K x : ℝ) ≠ 0 := (hi.trans_lt h1).ne'
      have h2' : (M x : ℝ) ≠ 0 := (hi.trans_lt h2).ne'
      have h3' : (L x : ℝ) ≠ 0 := (hi.trans_lt h3).ne'
      have h4 : (L x : ℝ) - i ≠ 0 := (sub_pos.2 h3).ne'
      simp only [Pi.div_apply]
      field_simp
    simpa using tendsto_finsetProd (range k) hfac
  -- the factor `(1 - M / L) ^ K`
  have hsecond : Tendsto (fun x => ∏ j ∈ range (K x - k),
      (1 - ((M x - k : ℕ) : ℝ) / (((L x - K x : ℕ) : ℝ) + j + 1))) l (𝓝 (exp (-r))) := by
    have hbound : ∀ (D : α → ℝ), Tendsto (fun x => D x / L x) l (𝓝 1) →
        Tendsto (fun x => (1 + -(((M x : ℝ) - k) / D x)) ^ (K x - k)) l (𝓝 (exp (-r))) := by
      intro D hD
      have hg : Tendsto (fun x => -(((M x : ℝ) - k) / D x)) l (𝓝 0) := by
        have hlim := ((hMsmall.sub (hinv hLR k)).div hD one_ne_zero).neg
        rw [sub_zero, zero_div, neg_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [hLR.eventually_gt_atTop 0] with x hx
        simp only [Pi.div_apply]
        rw [← sub_div, div_div_div_cancel_right₀ hx.ne']
      refine tendsto_one_add_pow_exp_of_tendsto_mul hg ?_
      have hlim := ((h.mul (((hinv hKR k).const_sub 1).mul ((hinv hMR k).const_sub 1))).div
        hD one_ne_zero).neg
      simp only [sub_zero, mul_one, div_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [hlarge, hKR.eventually_gt_atTop 0, hMR.eventually_gt_atTop 0,
        hLR.eventually_gt_atTop 0] with x hx h1 h2 h3
      rw [Nat.cast_sub hx.1]
      simp only [Pi.div_apply]
      field_simp
    have hlow := hbound (fun x => (L x : ℝ) - K x + 1) (by
      have hlim := (hKsmall.const_sub 1).add (hinv hLR 1)
      rw [sub_zero, add_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [hLR.eventually_gt_atTop 0] with x hx
      field_simp)
    have hupp := hbound (fun x => (L x : ℝ) - k) (by
      have hlim := (hinv hLR k).const_sub 1
      rw [sub_zero] at hlim
      refine hlim.congr' ?_
      filter_upwards [hLR.eventually_gt_atTop 0] with x hx
      field_simp)
    have hfacts : ∀ᶠ x in l, ∀ j ∈ range (K x - k),
        0 ≤ 1 + -(((M x : ℝ) - k) / ((L x : ℝ) - K x + 1)) ∧
        1 + -(((M x : ℝ) - k) / ((L x : ℝ) - K x + 1)) ≤
          1 - ((M x - k : ℕ) : ℝ) / (((L x - K x : ℕ) : ℝ) + j + 1) ∧
        1 - ((M x - k : ℕ) : ℝ) / (((L x - K x : ℕ) : ℝ) + j + 1) ≤
          1 + -(((M x : ℝ) - k) / ((L x : ℝ) - k)) := by
      filter_upwards [hlarge] with x hx j hj
      obtain ⟨h1, h2, h3, h4⟩ := hx
      have hj' : (j : ℝ) + 1 ≤ (K x : ℝ) - k := by
        rw [← Nat.cast_sub h1]
        exact_mod_cast mem_range.1 hj
      have h4' : (K x : ℝ) + M x ≤ L x := by exact_mod_cast h4
      have h2' : (k : ℝ) ≤ M x := by exact_mod_cast h2
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rw [Nat.cast_sub h2, Nat.cast_sub h3]
      have hD : (0 : ℝ) < (L x : ℝ) - K x + 1 := by linarith
      have hb : (0 : ℝ) ≤ (M x : ℝ) - k := by linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [← sub_eq_add_neg, sub_nonneg, div_le_one hD]
        linarith
      · rw [← sub_eq_add_neg]
        exact sub_le_sub_left (div_le_div_of_nonneg_left hb hD (by linarith)) 1
      · rw [← sub_eq_add_neg]
        exact sub_le_sub_left
          (div_le_div_of_nonneg_left hb (by linarith) (by linarith)) 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
    · filter_upwards [hfacts] with x hx
      have := prod_le_prod₀ (s := range (K x - k)) (fun j hj => (hx j hj).1)
        fun j hj => (hx j hj).2.1
      rwa [prod_const, card_range] at this
    · filter_upwards [hfacts] with x hx
      have := prod_le_prod₀ (s := range (K x - k))
        (fun j hj => (hx j hj).1.trans (hx j hj).2.1) fun j hj => (hx j hj).2.2
      rwa [prod_const, card_range] at this
  have hlim := (hfirst.mul hsecond).div_const (k ! : ℝ)
  rw [mul_comm (r ^ k)] at hlim
  refine hlim.congr' ?_
  filter_upwards [hlarge] with x hx
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hkL : k ≤ L x := h1.trans h3
  -- `(n)_k` as a real product
  have hdesc : ∀ n : ℕ, k ≤ n → ((n.descFactorial k : ℕ) : ℝ) = ∏ i ∈ range k, ((n : ℝ) - i) := by
    intro n hn
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact prod_congr rfl fun i hi => Nat.cast_sub ((mem_range.1 hi).le.trans hn)
  have hchoose : ((L x).choose (M x) : ℝ) * (M x).descFactorial k =
      (L x).descFactorial k * (L x - k).choose (M x - k) := by
    have h' := Nat.choose_mul (n := L x) h2
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast (by rw [mul_left_comm, h']; ring :
      (L x).choose (M x) * (k ! * (M x).choose k) =
        k ! * (L x).choose k * (L x - k).choose (M x - k))
  have hsplit := Nat.cast_choose_eq_choose_add_mul_prod (a := L x - K x) (b := M x - k)
    (by omega) (K x - k)
  rw [show L x - K x + (K x - k) = L x - k by omega] at hsplit
  have hK' : ((K x).choose k : ℝ) = (K x).descFactorial k / k ! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀]
    exact_mod_cast k.factorial_ne_zero
  have hML' : M x ≤ L x := by omega
  have hc0 : ((L x).choose (M x) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hML').ne'
  have hL0 : ((L x).descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.2 hkL).ne'
  have hprod : ∏ i ∈ range k, ((K x : ℝ) - i) * ((M x : ℝ) - i) / ((L x : ℝ) - i) =
      (K x).descFactorial k * (M x).descFactorial k / (L x).descFactorial k := by
    rw [hdesc _ h1, hdesc _ h2, hdesc _ hkL, prod_div_distrib, prod_mul_distrib]
  rw [hprod, hsplit, hK']
  generalize ∏ j ∈ range (K x - k),
    (1 - ((M x - k : ℕ) : ℝ) / (((L x - K x : ℕ) : ℝ) + j + 1)) = P
  field_simp
  linear_combination P * (K x).descFactorial k * hchoose

end ProbabilityTheory
