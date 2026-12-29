/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.OneAddPow
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Analysis.Complex.Exponential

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

/-- The probability of `k` marked elements as a product of `k` ratios and of `K - k` factors
`1 - (M - k) / (L - K + j + 1)`. -/
private theorem choose_mul_choose_div_choose_eq {K M L k : ℕ} (hK : k ≤ K) (hM : k ≤ M)
    (hKM : K + M ≤ L) :
    (K.choose k : ℝ) * (L - K).choose (M - k) / L.choose M =
      (∏ i ∈ range k, ((K : ℝ) - i) * ((M : ℝ) - i) / ((L : ℝ) - i)) *
        (∏ j ∈ range (K - k), (1 - ((M - k : ℕ) : ℝ) / (((L - K : ℕ) : ℝ) + j + 1))) / k ! := by
  have hkL : k ≤ L := by omega
  -- `(n)_k` as a real product
  have hdesc {n : ℕ} (hn : k ≤ n) :
      ((n.descFactorial k : ℕ) : ℝ) = ∏ i ∈ range k, ((n : ℝ) - i) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact prod_congr rfl fun i hi => Nat.cast_sub ((mem_range.1 hi).le.trans hn)
  have hchoose : (L.choose M : ℝ) * M.descFactorial k =
      L.descFactorial k * (L - k).choose (M - k) := by
    have h' := Nat.choose_mul (n := L) hM
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast (by rw [mul_left_comm, h']; ring :
      L.choose M * (k ! * M.choose k) = k ! * L.choose k * (L - k).choose (M - k))
  have hsplit := Nat.cast_choose_eq_choose_add_mul_prod (a := L - K) (b := M - k)
    (by omega) (K - k)
  rw [show L - K + (K - k) = L - k by omega] at hsplit
  have hK' : (K.choose k : ℝ) = K.descFactorial k / k ! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀]
    exact_mod_cast k.factorial_ne_zero
  have hc0 : (L.choose M : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : M ≤ L)).ne'
  have hL0 : (L.descFactorial k : ℝ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.2 hkL).ne'
  have hprod : ∏ i ∈ range k, ((K : ℝ) - i) * ((M : ℝ) - i) / ((L : ℝ) - i) =
      K.descFactorial k * M.descFactorial k / L.descFactorial k :=
    (prod_div_distrib _ _).trans (by rw [prod_mul_distrib, hdesc hK, hdesc hM, hdesc hkL])
  rw [hprod, hsplit, hK']
  generalize ∏ j ∈ range (K - k), (1 - ((M - k : ℕ) : ℝ) / (((L - K : ℕ) : ℝ) + j + 1)) = P
  field_simp
  linear_combination -P * K.descFactorial k * hchoose

variable {α : Type*} {l : Filter α} {r : ℝ}

/-- The first factor of the hypergeometric probability tends to `r ^ k`. -/
private theorem tendsto_prod_range_mul_div {K M L : α → ℝ} (hK : Tendsto K l atTop)
    (hM : Tendsto M l atTop) (hL : Tendsto L l atTop)
    (h : Tendsto (fun x => K x * M x / L x) l (𝓝 r)) (k : ℕ) :
    Tendsto (fun x => ∏ i ∈ range k, (K x - i) * (M x - i) / (L x - i)) l (𝓝 (r ^ k)) := by
  have hfac (i : ℕ) : Tendsto (fun x => (K x - i) * (M x - i) / (L x - i)) l (𝓝 r) := by
    have hlim := (h.mul (((hK.const_div_atTop i).const_sub 1).mul
      ((hM.const_div_atTop i).const_sub 1))).div ((hL.const_div_atTop i).const_sub 1) (by norm_num)
    simp only [sub_zero, mul_one, div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hK.eventually_gt_atTop (i : ℝ), hM.eventually_gt_atTop (i : ℝ),
      hL.eventually_gt_atTop (i : ℝ)] with x h1 h2 h3
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h1' : K x ≠ 0 := (hi.trans_lt h1).ne'
    have h2' : M x ≠ 0 := (hi.trans_lt h2).ne'
    have h3' : L x ≠ 0 := (hi.trans_lt h3).ne'
    have h4 : L x - i ≠ 0 := (sub_pos.2 h3).ne'
    simp only [Pi.div_apply]
    field_simp
  simpa using tendsto_finsetProd (range k) fun i _ => hfac i

/-- If `K M / L → r` and `D / L → 1`, then `(1 - (M - k) / D) ^ (K - k) → e^{-r}`. -/
private theorem tendsto_one_sub_div_pow {K : α → ℕ} {M L D : α → ℝ} (hK : Tendsto K l atTop)
    (hM : Tendsto M l atTop) (hL : Tendsto L l atTop) (hML : Tendsto (fun x => M x / L x) l (𝓝 0))
    (h : Tendsto (fun x => K x * M x / L x) l (𝓝 r)) (hD : Tendsto (fun x => D x / L x) l (𝓝 1))
    (k : ℕ) : Tendsto (fun x => (1 + -((M x - k) / D x)) ^ (K x - k)) l (𝓝 (exp (-r))) := by
  have hKR : Tendsto (fun x => (K x : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hK
  refine tendsto_one_add_pow_exp_of_tendsto_zero ?_ ?_
  · have hlim := ((hML.sub (hL.const_div_atTop (k : ℝ))).div hD one_ne_zero).neg
    rw [sub_zero, zero_div, neg_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with x hx
    simp only [Pi.div_apply]
    rw [← sub_div, div_div_div_cancel_right₀ hx.ne']
  · have hlim := ((h.mul (((hKR.const_div_atTop (k : ℝ)).const_sub 1).mul
      ((hM.const_div_atTop (k : ℝ)).const_sub 1))).div hD one_ne_zero).neg
    simp only [sub_zero, mul_one, div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hK.eventually_ge_atTop k, hKR.eventually_gt_atTop 0,
      hM.eventually_gt_atTop 0, hL.eventually_gt_atTop 0] with x hx h1 h2 h3
    rw [Nat.cast_sub hx]
    simp only [Pi.div_apply]
    field_simp

/-- The factors of the second product lie between `1 - (M - k) / (L - K + 1)` and
`1 - (M - k) / (L - k)`, so the product lies between the powers. -/
private theorem prod_one_sub_div_mem_Icc {K M L k : ℕ} (hK : k ≤ K) (hM : k ≤ M)
    (hKM : K + M ≤ L) :
    ∏ j ∈ range (K - k), (1 - ((M - k : ℕ) : ℝ) / (((L - K : ℕ) : ℝ) + j + 1)) ∈
      Set.Icc ((1 + -(((M : ℝ) - k) / ((L : ℝ) - K + 1))) ^ (K - k))
        ((1 + -(((M : ℝ) - k) / ((L : ℝ) - k))) ^ (K - k)) := by
  have hKM' : (K : ℝ) + M ≤ L := by exact_mod_cast hKM
  have hb : (0 : ℝ) ≤ (M : ℝ) - k := sub_nonneg.2 (Nat.cast_le.2 hM)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hD : (0 : ℝ) < (L : ℝ) - K + 1 := by linarith
  have hfacts (j) (hj : j ∈ range (K - k)) :
      0 ≤ 1 + -(((M : ℝ) - k) / ((L : ℝ) - K + 1)) ∧
      1 + -(((M : ℝ) - k) / ((L : ℝ) - K + 1)) ≤
        1 - ((M - k : ℕ) : ℝ) / (((L - K : ℕ) : ℝ) + j + 1) ∧
      1 - ((M - k : ℕ) : ℝ) / (((L - K : ℕ) : ℝ) + j + 1) ≤
        1 + -(((M : ℝ) - k) / ((L : ℝ) - k)) := by
    have hj' : (j : ℝ) + 1 ≤ (K : ℝ) - k := by
      rw [← Nat.cast_sub hK]
      exact_mod_cast mem_range.1 hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [Nat.cast_sub hM, Nat.cast_sub (by omega : K ≤ L)]
    simp only [← sub_eq_add_neg]
    refine ⟨?_, sub_le_sub_left (div_le_div_of_nonneg_left hb hD (by linarith)) 1,
      sub_le_sub_left (div_le_div_of_nonneg_left hb (by linarith) (by linarith)) 1⟩
    rw [sub_nonneg, div_le_one hD]
    linarith
  constructor
  · simpa only [prod_const, card_range] using prod_le_prod₀ (s := range (K - k))
      (fun j hj => (hfacts j hj).1) fun j hj => (hfacts j hj).2.1
  · simpa only [prod_const, card_range] using prod_le_prod₀ (s := range (K - k))
      (fun j hj => (hfacts j hj).1.trans (hfacts j hj).2.1) fun j hj => (hfacts j hj).2.2

/-- **The Poisson limit of the hypergeometric law**: if `K, M → ∞`, `K ≤ L` and
`K M / L → r`, then `C(K, k) C(L - K, M - k) / C(L, M) → e^{-r} r^k / k!`. -/
theorem tendsto_choose_mul_choose_div_choose {K M L : α → ℕ}
    (hK : Tendsto K l atTop) (hM : Tendsto M l atTop) (hKL : ∀ᶠ x in l, K x ≤ L x)
    (h : Tendsto (fun x => (K x : ℝ) * M x / L x) l (𝓝 r))
    (k : ℕ) :
    Tendsto (fun x => ((K x).choose k : ℝ) * (L x - K x).choose (M x - k) / (L x).choose (M x))
      l (𝓝 (exp (-r) * r ^ k / k !)) := by
  have hKR : Tendsto (fun x => (K x : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hK
  have hMR : Tendsto (fun x => (M x : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hM
  have hLR : Tendsto (fun x => (L x : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono' l hKL hK)
  -- the ratios `K / L` and `M / L` vanish
  have hKs : Tendsto (fun x => (K x : ℝ) / L x) l (𝓝 0) := by
    refine (h.div_atTop hMR).congr' ?_
    filter_upwards [hMR.eventually_gt_atTop 0] with x hx
    field_simp
  have hMs : Tendsto (fun x => (M x : ℝ) / L x) l (𝓝 0) := by
    refine (h.div_atTop hKR).congr' ?_
    filter_upwards [hKR.eventually_gt_atTop 0] with x hx
    field_simp
  have hlarge : ∀ᶠ x in l, k ≤ K x ∧ k ≤ M x ∧ K x + M x ≤ L x := by
    filter_upwards [hK.eventually_ge_atTop k, hM.eventually_ge_atTop k,
      hLR.eventually_gt_atTop 0, hKs.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      hMs.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with x h1 h2 h4 h5 h6
    refine ⟨h1, h2, ?_⟩
    rw [div_lt_iff₀ h4] at h5 h6
    exact_mod_cast (by linarith : (K x : ℝ) + M x ≤ L x)
  have hlow := tendsto_one_sub_div_pow (D := fun x => (L x : ℝ) - K x + 1) hK hMR hLR hMs h (by
    have hlim := (hKs.const_sub 1).add (hLR.const_div_atTop 1)
    rw [sub_zero, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hLR.eventually_gt_atTop 0] with x hx
    field_simp) k
  have hupp := tendsto_one_sub_div_pow (D := fun x => (L x : ℝ) - k) hK hMR hLR hMs h (by
    have hlim := (hLR.const_div_atTop (k : ℝ)).const_sub 1
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hLR.eventually_gt_atTop 0] with x hx
    field_simp) k
  have hIcc := hlarge.mono fun x hx => prod_one_sub_div_mem_Icc hx.1 hx.2.1 hx.2.2
  have hlim := ((tendsto_prod_range_mul_div hKR hMR hLR h k).mul
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp (hIcc.mono fun _ hx => hx.1)
      (hIcc.mono fun _ hx => hx.2))).div_const (k ! : ℝ)
  rw [mul_comm (r ^ k)] at hlim
  exact hlim.congr' (hlarge.mono fun x hx =>
    (choose_mul_choose_div_choose_eq hx.1 hx.2.1 hx.2.2).symm)

end ProbabilityTheory
