/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Depth.SquareApprox
import LeanMachineLearning.ForMathlib.Analysis.Convex.SecondDifference

/-!
# Approximate multiplication via squaring (Section 5.3, Lemma 5.3)

This file formalizes Lemma 5.3, which constructs a ReLU network that approximates
the product of l numbers via repeated application of the approximate squaring network hₖ.

## Construction

**Pairwise multiplication (l = 2):**
Using the polarization identity xy = ½((x+y)² − x² − y²), define:
```
prod_{k,2}(a, b) := ½(4·hₖ₊₁((a+b)/2) − hₖ(a) − hₖ(b))
```
The notes have hₖ in the first term. With that index prod_{k,2}(a, 0) = 0 is false.
This approximates ab with error ≤ 4^{−k}.

**General multiplication (l > 2):**
Use l−1 copies of prod_{k,2} one after the other:
```
prod_{k,l}(x₁,…,xₗ) := prod_{k,2}(prod_{k,l-1}(x₁,…,xₗ₋₁), xₗ)
```

## Main results

* `approxProd2` : the network implementing prod_{k,2}
* `approxProd2_eval` : |prod_{k,2}(a, b) − a · b| ≤ 4^{−k} for (a,b) ∈ [0,1]²
* `approxProd2_range` : prod_{k,2}(a, b) ∈ [0, 1] for (a, b) ∈ [0, 1]²
* `approxProdL` : the network implementing prod_{k,l}
* `approxProdL_eval` : |prod_{k,l}(x) − ∏ xⱼ| ≤ l · 4^{−k} for x ∈ [0,1]ˡ
* `approxProdL_zero_of_zero` : prod_{k,l}(x) = 0 if x ∈ [0,1]ˡ and some xⱼ = 0
* `approxProdL_network_size` : prod_{k,l} is a ReLU network with (k+1)(l−1) hidden layers and
  (k+1)(l−1)(l+16)/2 nodes
* `exists_mlp_prod` : another network with the same three properties, with (k+2)⌈log₂ l⌉ hidden
  layers and at most 18(k+2)(l−1) nodes

-/

@[expose] public section

open Finset NeuralNetwork

namespace Depth

/-! ### Pairwise approximate multiplication -/

/-- The approximate pairwise product network:
  prod_{k,2}(a, b) = ½(4·hₖ₊₁((a+b)/2) − hₖ(a) − hₖ(b)).
  This uses three copies of the squaring approximation hₖ. -/
noncomputable def approxProd2 (k : ℕ) (a b : ℝ) : ℝ :=
  (1/2) * (4 * squareInterp (k+1) ((a + b) / 2) - squareInterp k a - squareInterp k b)

/-- prod_{k,2}(a, b) approximates a · b with error ≤ 4^{−k}. -/
theorem approxProd2_eval (k : ℕ) (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |approxProd2 k a b - a * b| ≤ 4^(-(k : ℤ)) := by
  have hab : (a + b) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have h1 := squareInterp_sub_sq_mem_Icc (k + 1) hab
  have h2 := squareInterp_sub_sq_mem_Icc k ha
  have h3 := squareInterp_sub_sq_mem_Icc k hb
  have hp : (0 : ℝ) < 1 / 4 ^ k := by positivity
  rw [pow_succ, pow_succ, ← div_div, ← div_div] at h1
  rw [pow_succ, ← div_div] at h2 h3
  have e : (4 : ℝ) ^ (-(k : ℤ)) = 1 / 4 ^ k := by rw [zpow_neg, zpow_natCast, one_div]
  rw [approxProd2, e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- For any k, hₖ(0) = 0 (the squaring interpolation is zero at zero). -/
lemma squareInterp_at_zero (k : ℕ) : squareInterp k 0 = 0 := by
  have h : ∀ n : ℕ, deltaTentIter n 0 = 0 := by
    intro n
    induction n with
    | zero => simp [deltaTentIter]
    | succ n ih => simp [deltaTentIter, ih, deltaTent, NeuralNetwork.relu]
  simp [squareInterp, h]

/-- For x ∈ [0,1], we have Δ(x/2) = x.
  This holds because x/2 ∈ [0, 1/2] where Δ(z) = 2z. -/
lemma deltaTent_half_eq (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : deltaTent (x / 2) = x := by
  rcases Set.mem_Icc.mp hx with ⟨hx0, hx1⟩
  by_cases hx_one : x = 1
  · subst hx_one; simp [deltaTent, NeuralNetwork.relu]; norm_num
  · have hx_lt_one : x < 1 := by
      by_contra! H; exact hx_one (by linarith)
    have hx2_mem : x / 2 ∈ Set.Ico (0 : ℝ) (1/2) := by
      constructor <;> nlinarith
    rw [deltaTent_of_Ico_left (x / 2) hx2_mem]
    ring

/-- For x ∈ [0,1], we have Δ^{j+1}(x/2) = Δ^j(x) for any j.
  This is proven by induction on j. -/
lemma deltaTentIter_shift (j : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deltaTentIter (j+1) (x / 2) = deltaTentIter j x := by
  induction j with
  | zero =>
    simp [deltaTentIter, deltaTent_half_eq x hx]
  | succ j ih =>
    rw [deltaTentIter_succ (j+1) (x/2), deltaTentIter_succ j x]
    simp [ih]

/-- Key scaling property: 4·h_{i+1}(x/2) = h_i(x) for x ∈ [0,1].
  This holds because Δ^j(x/2) = Δ^{j-1}(x) for x ∈ [0,1]. -/
lemma squareInterp_scaling (i : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    4 * squareInterp (i + 1) (x / 2) = squareInterp i x := by
  induction i generalizing x with
  | zero =>
    -- i=0: 4*s₁(x/2) = 4*(x/2 - Δ(x/2)/4) = 2x - Δ(x/2) = 2x - x = x = s₀(x)
    simp [squareInterp, deltaTentIter, deltaTent_half_eq x hx]
    ring
  | succ i ih =>
    -- s_{i+2}(x/2) = s_{i+1}(x/2) - Δ^{i+2}(x/2) / 4^{i+2}
    rw [squareInterp_recursion (i+1) (x/2)]
    rw [mul_sub]
    rw [ih hx]
    have h_shift : deltaTentIter (i+2) (x/2) = deltaTentIter (i+1) x :=
      deltaTentIter_shift (i+1) x hx
    rw [h_shift]
    -- Target: s_i(x) - 4*(Δ^{i+1}(x)/4^{i+2}) = s_{i+1}(x)
    -- Using recursion: s_{i+1}(x) = s_i(x) - Δ^{i+1}(x)/4^{i+1}
    rw [squareInterp_recursion i x]
    ring

/-- prod_{k,2}(a, 0) = 0 for a ∈ [0,1].
  This follows from the scaling property: 4·h_{k+1}(a/2) = h_k(a). -/
theorem approxProd2_zero_right (k : ℕ) (a : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    approxProd2 k a 0 = 0 := by
  rw [approxProd2, show (a + 0)/2 = a/2 by ring]
  have h := squareInterp_scaling k ha
  simp [squareInterp_at_zero k, h]

/-- prod_{k,2}(0, b) = 0 for b ∈ [0,1].
  Symmetric to the right-zero case. -/
theorem approxProd2_zero_left (k : ℕ) (b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    approxProd2 k 0 b = 0 := by
  rw [approxProd2, show (0 + b)/2 = b/2 by ring]
  have h := squareInterp_scaling k hb
  simp [squareInterp_at_zero k, h]

/-- In terms of `h_{k+1}` alone, `prod_{k,2}(a, b) = 2 (h((a + b) / 2) - h(a / 2) - h(b / 2))` on
`[0, 1]²`. -/
lemma approxProd2_eq (k : ℕ) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    approxProd2 k a b = 2 * (squareInterp (k + 1) ((a + b) / 2) - squareInterp (k + 1) (a / 2) -
      squareInterp (k + 1) (b / 2)) := by
  rw [approxProd2, ← squareInterp_scaling k ha, ← squareInterp_scaling k hb]
  ring

/-- prod_{k,2}(a, b) ∈ [0, 1] when a, b ∈ [0, 1]. -/
theorem approxProd2_range (k : ℕ) (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    approxProd2 k a b ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  have hc := convexOn_squareInterp (k + 1)
  have hhalf : squareInterp (k + 1) (1 / 2) = 1 / 4 := by
    have h := squareInterp_on_grid (k + 1) (2 ^ k) (by rw [pow_succ]; omega)
    rw [show ((2 ^ k : ℕ) : ℝ) / 2 ^ (k + 1) = 1 / 2 by push_cast; rw [pow_succ]; field_simp] at h
    rw [h]
    norm_num
  have hone : squareInterp (k + 1) 1 = 1 := by
    have h := squareInterp_on_grid (k + 1) (2 ^ (k + 1)) le_rfl
    rw [Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)] at h
    rw [h, one_pow]
  have h0 := squareInterp_at_zero (k + 1)
  -- superadditivity, and monotonicity of the increments in both arguments
  have h1 := hc.add_le_add_of_add_eq (x := 0) (y := a / 2) (z := b / 2) (w := (a + b) / 2)
    (by simp) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by ring)
  have h2 := hc.add_le_add_of_add_eq (x := a / 2) (y := 1 / 2) (z := (a + b) / 2)
    (w := (1 + b) / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    (by linarith) (by ring)
  have h3 := hc.add_le_add_of_add_eq (x := b / 2) (y := 1 / 2) (z := (1 + b) / 2) (w := 1)
    ⟨by linarith, by linarith⟩ (by simp) (by linarith) (by norm_num) (by ring)
  rw [approxProd2_eq k ⟨ha0, ha1⟩ ⟨hb0, hb1⟩]
  constructor <;> linarith

/-! ### Multi-argument approximate multiplication -/

/-- The approximate l-way product, defined by induction on l via prod_{k,2}.
  prod_{k,1}(x₁) = x₁
  prod_{k,l}(x₁,…,xₗ) = prod_{k,2}(prod_{k,l-1}(x₁,…,xₗ₋₁), xₗ) -/
noncomputable def approxProdL (k : ℕ) : ∀ (l : ℕ), (Fin l → ℝ) → ℝ
  | 0     => fun _ => 1
  | 1     => fun x => x 0
  | (l+2) => fun x =>
      approxProd2 k (approxProdL k (l+1) (fun i => x (Fin.castSucc i))) (x (Fin.last (l+1)))

theorem approxProdL_add_two (k l : ℕ) (x : Fin (l + 2) → ℝ) :
    approxProdL k (l + 2) x =
      approxProd2 k (approxProdL k (l + 1) fun i => x i.castSucc) (x (Fin.last (l + 1))) := rfl

/-- prod_{k,l}(x) ∈ [0, 1] for x ∈ [0, 1]ˡ. -/
theorem approxProdL_range (k l : ℕ) (x : Fin l → ℝ) (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    approxProdL k l x ∈ Set.Icc (0 : ℝ) 1 := by
  induction l with
  | zero => simp [approxProdL]
  | succ l ih =>
    cases l with
    | zero => exact hx 0
    | succ l => exact approxProd2_range k _ _ (ih _ fun j => hx _) (hx _)

/-- Lemma 5.3: |prod_{k,l}(x) − ∏ⱼ xⱼ| ≤ l · 4^{−k} for x ∈ [0,1]ˡ. -/
theorem approxProdL_eval (k l : ℕ) (x : Fin l → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    |approxProdL k l x - ∏ j, x j| ≤ l * 4^(-(k : ℤ)) := by
  induction l with
  | zero => simp [approxProdL]
  | succ l ih =>
    cases l with
    | zero => simp [approxProdL]
    | succ l =>
      obtain ⟨p, hp⟩ : ∃ p, p = approxProdL k (l + 1) fun i => x i.castSucc := ⟨_, rfl⟩
      have h1 := ih (fun i => x i.castSucc) fun j => hx _
      have h2 := approxProd2_eval k p (x (Fin.last (l + 1)))
        (hp ▸ approxProdL_range k _ _ fun j => hx _) (hx _)
      have hy := hx (Fin.last (l + 1))
      rw [← hp] at h1
      rw [approxProdL_add_two, ← hp, Fin.prod_univ_castSucc]
      calc |approxProd2 k p (x (Fin.last (l + 1))) -
            (∏ i : Fin (l + 1), x i.castSucc) * x (Fin.last (l + 1))|
          ≤ |approxProd2 k p (x (Fin.last (l + 1))) - p * x (Fin.last (l + 1))| +
            |p - ∏ i : Fin (l + 1), x i.castSucc| * x (Fin.last (l + 1)) := by
            rw [← abs_of_nonneg hy.1, ← abs_mul, abs_of_nonneg hy.1, sub_mul]
            exact abs_sub_le _ _ _
        _ ≤ 4 ^ (-(k : ℤ)) + (l + 1 : ℕ) * 4 ^ (-(k : ℤ)) * 1 := by
            gcongr
            exacts [hy.1, hy.2]
        _ = (l + 1 + 1 : ℕ) * 4 ^ (-(k : ℤ)) := by push_cast; ring

/-- Lemma 5.3: prod_{k,l}(x) = 0 for x ∈ [0, 1]ˡ if a component is 0. -/
theorem approxProdL_zero_of_zero (k l : ℕ) (x : Fin l → ℝ) (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
    (j₀ : Fin l) (hj : x j₀ = 0) : approxProdL k l x = 0 := by
  induction l with
  | zero => exact j₀.elim0
  | succ l ih =>
    cases l with
    | zero => rwa [Fin.fin_one_eq_zero j₀] at hj
    | succ l =>
      rw [approxProdL_add_two]
      induction j₀ using Fin.lastCases with
      | last => rw [hj, approxProd2_zero_right _ _ (approxProdL_range k _ _ fun j => hx _)]
      | cast j => rw [ih _ (fun j => hx _) j hj, approxProd2_zero_left _ _ (hx _)]

/-! ### Networks for the products -/

/-- On `[0, 1]²` the function `prod_{k,2}` is computed by a ReLU network with `k + 1` hidden layers
of width 9: three copies of the network of `h_{k+1}`. -/
theorem exists_isReLUNetwork_approxProd2 (k : ℕ) : ∃ F : (Fin 2 → ℝ) → Fin 1 → ℝ,
    IsReLUNetwork (List.replicate (k + 1) 9) F ∧
      ∀ x, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → F x 0 = approxProd2 k (x 0) (x 1) := by
  obtain ⟨F, hF, h⟩ := exists_isReLUNetwork_squareInterp (k + 1)
  have hA (p : Fin 3 × Fin 1) : IsAffineFunctional fun x : Fin 2 → ℝ =>
      ![1 / 2 * (x 0 + x 1), 1 / 2 * x 0, 1 / 2 * x 1] p.1 := by
    obtain ⟨t, j⟩ := p
    fin_cases t
    exacts [((IsAffineFunctional.apply 0).add (.apply 1)).const_mul _,
      (IsAffineFunctional.apply 0).const_mul _, (IsAffineFunctional.apply 1).const_mul _]
  have hB (_ : Fin 1) : IsAffineFunctional fun y : Fin 3 × Fin 2 → ℝ =>
      2 * (y (0, 0) - y (1, 0) - y (2, 0)) :=
    (((IsAffineFunctional.apply _).sub (.apply _)).sub (.apply _)).const_mul 2
  have key := ((IsReLUNetwork.prodMap (τ := Fin 3) fun _ => hF).comp_affine hA).affine_comp hB
  rw [List.map_replicate, Fintype.card_fin] at key
  refine ⟨_, key, fun x hx => ?_⟩
  have h0 := hx 0
  have h1 := hx 1
  rw [Set.mem_Icc] at h0 h1
  have hF (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) : F (fun _ => c) 0 = squareInterp (k + 1) c := by
    rw [h (fun _ => c) hc, Matrix.cons_val_zero]
  rw [approxProd2_eq k (hx 0) (hx 1), ← hF _ ⟨by linarith, by linarith⟩,
    ← hF (x 0 / 2) ⟨by linarith, by linarith⟩, ← hF (x 1 / 2) ⟨by linarith, by linarith⟩]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_div, inv_mul_eq_div]

/-- The step from `prod_{k,l}` to `prod_{k,l+1}`: the last input is passed on along the network of
`prod_{k,l}`, and then multiplied. -/
private lemma exists_isReLUNetwork_approxProdL_succ (k : ℕ) {l : ℕ} {ws : List ℕ}
    {F : (Fin (l + 1) → ℝ) → Fin 1 → ℝ} (hF : IsReLUNetwork ws F)
    (h : ∀ x, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → F x 0 = approxProdL k (l + 1) x) :
    ∃ G : (Fin (l + 2) → ℝ) → Fin 1 → ℝ,
      IsReLUNetwork (ws.map (· + 1) ++ List.replicate (k + 1) 9) G ∧
        ∀ x, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → G x 0 = approxProdL k (l + 2) x := by
  obtain ⟨I, hI, hId⟩ := IsReLUNetwork.exists_eq_self_of_nonneg (ι := Fin 1) ws.length
  obtain ⟨P, hP, h2⟩ := exists_isReLUNetwork_approxProd2 k
  have hs := hF.sumMap hI (by simp)
  have hw : List.zipWith (· + ·) ws (List.replicate ws.length (Fintype.card (Fin 1))) =
      ws.map (· + 1) := List.ext_getElem (by simp) (by simp)
  rw [hw] at hs
  have hA (p : Fin (l + 1) ⊕ Fin 1) : IsAffineFunctional fun x : Fin (l + 1 + 1) → ℝ =>
      Sum.elim (fun i : Fin (l + 1) => x i.castSucc) (fun _ => x (Fin.last (l + 1))) p := by
    rcases p with p | p <;> exact .apply _
  have hB (j : Fin 2) : IsAffineFunctional fun y : Fin 1 ⊕ Fin 1 → ℝ =>
      ![y (.inl 0), y (.inr 0)] j := by
    fin_cases j <;> exact .apply _
  refine ⟨_, hP.comp ((hs.comp_affine hA).affine_comp hB), fun x hx => ?_⟩
  have e : F (fun i => x i.castSucc) 0 = approxProdL k (l + 1) fun i => x i.castSucc :=
    h _ fun j => hx _
  rw [h2]
  · simp [e, hId _ fun _ => (hx _).1, approxProdL]
  · intro j
    fin_cases j
    · simpa [e] using approxProdL_range k _ _ fun j => hx _
    · simpa [hId _ fun _ => (hx _).1] using hx _

/-- One choice of hidden widths for the networks of all products `prod_{k,l}` with `l ≤ r`. For
`l = r` the last input is passed on along the network of `prod_{k,r-1}`. For `l < r` the network is
filled up with layers that pass its value on. -/
theorem exists_isReLUNetwork_approxProdL (k r : ℕ) : ∃ ws : List ℕ,
    ws.length = (k + 1) * (r - 1) ∧ 2 * ws.sum = (k + 1) * (r - 1) * (r + 16) ∧
      ∀ l ≤ r, ∃ F : (Fin l → ℝ) → Fin 1 → ℝ, IsReLUNetwork ws F ∧
        ∀ x, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → F x 0 = approxProdL k l x := by
  induction r with
  | zero =>
    refine ⟨[], by simp, by simp, fun l hl => ?_⟩
    obtain rfl : l = 0 := by omega
    exact ⟨fun _ _ => 1, fun _ => .const 1, fun _ _ => rfl⟩
  | succ r ih =>
    obtain _ | r := r
    · refine ⟨[], by simp, by simp, fun l hl => ?_⟩
      obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
      exacts [⟨fun _ _ => 1, fun _ => .const 1, fun _ _ => rfl⟩,
        ⟨fun x _ => x 0, fun _ => .apply 0, fun _ _ => rfl⟩]
    obtain ⟨ws, hlen, hsum, h⟩ := ih
    refine ⟨ws.map (· + 1) ++ List.replicate (k + 1) 9, ?_, ?_, fun l hl => ?_⟩
    · simp [hlen]
      ring
    · have e : 2 * (ws.map (· + 1) ++ List.replicate (k + 1) 9).sum =
          2 * ws.sum + 2 * ws.length + 2 * ((k + 1) * 9) := by
        simp [List.sum_map_add, mul_add]
      rw [e, hsum, hlen]
      simp only [Nat.add_sub_cancel]
      ring
    obtain hl | rfl := hl.lt_or_eq
    · obtain ⟨F, hF, hFx⟩ := h l (by omega)
      obtain ⟨I, hI, hId⟩ := IsReLUNetwork.exists_eq_self_of_nonneg (ι := Fin 1) (k + 1)
      refine ⟨_, (hI.of_forall₂_le (vs := List.replicate (k + 1) 9) ?_).comp
        (hF.of_forall₂_le (vs := ws.map (· + 1)) ?_), fun x hx => ?_⟩
      · exact List.forall₂_iff_get.2 ⟨by simp, by simp⟩
      · exact List.forall₂_iff_get.2 ⟨by simp, by simp⟩
      · rw [hId _ fun j => ?_, hFx x hx]
        rw [Fin.fin_one_eq_zero j, hFx x hx]
        exact (approxProdL_range k l x hx).1
    · obtain ⟨F, hF, hFx⟩ := h (r + 1) le_rfl
      exact exists_isReLUNetwork_approxProdL_succ k hF hFx

/-- **Lemma 5.3**, the size. On `[0, 1]ˡ` the function `prod_{k,l}` is computed by a ReLU network
with `(k + 1) (l - 1)` hidden layers and `(k + 1) (l - 1) (l + 16) / 2` nodes. The notes have
`O(k l + l²)` nodes: they do not count the nodes that pass the later factors on, `k` times each. -/
theorem approxProdL_network_size (k l : ℕ) :
    ∃ N : MLP relu l 1, N.hiddenWidths.length = (k + 1) * (l - 1) ∧
      2 * N.hiddenWidths.sum = (k + 1) * (l - 1) * (l + 16) ∧
      ∀ x : Fin l → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → N.eval x 0 = approxProdL k l x := by
  obtain ⟨ws, hlen, hsum, h⟩ := exists_isReLUNetwork_approxProdL k l
  obtain ⟨F, hF, h⟩ := h l le_rfl
  obtain ⟨N, rfl, rfl⟩ := isReLUNetwork_iff.1 hF
  exact ⟨N, hlen, hsum, h⟩

/-- Several products of at most `r` of the inputs, side by side. The product with the index `t` has
the factors `y (w t i)`, `i < q t`. -/
theorem exists_isReLUNetwork_approxProdL_comp {α τ : Type} [Fintype α] [Fintype τ] (k r : ℕ)
    {q : τ → ℕ} (hq : ∀ t, q t ≤ r) (w : ∀ t, Fin (q t) → α) :
    ∃ (ws : List ℕ) (F : (α → ℝ) → τ → ℝ), IsReLUNetwork ws F ∧
      ws.length = (k + 1) * (r - 1) ∧
      2 * ws.sum = Fintype.card τ * ((k + 1) * (r - 1) * (r + 16)) ∧
      ∀ y, (∀ a, y a ∈ Set.Icc (0 : ℝ) 1) →
        ∀ t, F y t = approxProdL k (q t) fun i => y (w t i) := by
  obtain ⟨ws, hlen, hsum, h⟩ := exists_isReLUNetwork_approxProdL k r
  choose F hF hFx using fun t => h (q t) (hq t)
  have key := IsReLUNetwork.pi fun t =>
    (hF t).comp_affine (A := fun (y : α → ℝ) i => y (w t i)) fun i => .apply _
  refine ⟨_, _, key.affine_comp (A := fun z t => z (t, 0)) fun t => .apply _, by simp [hlen], ?_,
    fun y hy t => hFx t _ fun i => hy _⟩
  rw [List.sum_map_mul_left, List.map_id'' fun _ => rfl, ← hsum]
  ring

/-! ### A balanced tree of products -/

/-- The errors of two factors add up if the factors are in `[0, 1]`. -/
private lemma abs_mul_sub_mul_le_of_mem_Icc {u v p q : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : |u * v - p * q| ≤ |u - p| + |v - q| := by
  have h : u * v - p * q = (u - p) * q + u * (v - q) := by ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hq.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hq.2
  · rw [abs_mul, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2

/-- The products of `2 ^ m` consecutive terms of a sequence of affine functions, computed by a
balanced binary tree of the networks for `prod_{k,2}`. -/
private lemma exists_isReLUNetwork_tree {ι : Type} [Fintype ι] (k : ℕ) {y : ℕ → (ι → ℝ) → ℝ}
    (hy : ∀ n, IsAffineFunctional (y n)) (m : ℕ) : ∃ ws : List ℕ, ws.length = (k + 1) * m ∧
      ws.sum = 9 * (k + 1) * (2 ^ m - 1) ∧ ∀ a, ∃ F : (ι → ℝ) → Fin 1 → ℝ, IsReLUNetwork ws F ∧
        ∀ x, (∀ n, y n x ∈ Set.Icc (0 : ℝ) 1) → F x 0 ∈ Set.Icc (0 : ℝ) 1 ∧
          |F x 0 - ∏ i ∈ range (2 ^ m), y (a + i) x| ≤ (2 ^ m - 1) * 4 ^ (-(k : ℤ)) ∧
          ∀ i < 2 ^ m, y (a + i) x = 0 → F x 0 = 0 := by
  induction m with
  | zero =>
    refine ⟨[], by simp, by simp, fun a => ⟨fun x _ => y a x, fun _ => hy a, fun x hx => ?_⟩⟩
    refine ⟨hx a, by simp, fun i hi h => ?_⟩
    obtain rfl : i = 0 := by simpa using hi
    exact h
  | succ m ih =>
    obtain ⟨ws, hlen, hsum, h⟩ := ih
    obtain ⟨P, hP, hPx⟩ := exists_isReLUNetwork_approxProd2 k
    refine ⟨ws.map (Fintype.card (Fin 2) * ·) ++ List.replicate (k + 1) 9, ?_, ?_, fun a => ?_⟩
    · simp [hlen]
      ring
    · have hm : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by have := @Nat.one_le_two_pow m; omega
      have e : (ws.map (Fintype.card (Fin 2) * ·)).sum = 2 * ws.sum := by
        rw [List.sum_map_mul_left, List.map_id'' fun _ => rfl, Fintype.card_fin]
      simp only [List.sum_append, e, hsum, List.sum_replicate, smul_eq_mul, hm]
      ring
    choose F hF hFx using h
    refine ⟨_, hP.comp ((IsReLUNetwork.pi fun t : Fin 2 => hF (a + 2 ^ m * t)).affine_comp
      (A := fun z t => z (t, 0)) fun t => .apply _), fun x hx => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hFx a x hx
    obtain ⟨g1, g2, g3⟩ := hFx (a + 2 ^ m) x hx
    rw [hPx _ (by simpa [Fin.forall_fin_two] using ⟨h1, g1⟩)]
    simp only [Fin.val_zero, Fin.val_one, mul_zero, mul_one, add_zero]
    refine ⟨approxProd2_range k _ _ h1 g1, ?_, fun i hi hi0 => ?_⟩
    · have hQ : (∏ i ∈ range (2 ^ m), y (a + 2 ^ m + i) x) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨prod_nonneg fun i _ => (hx _).1, prod_le_one₀ (fun i _ => (hx _).1) fun i _ => (hx _).2⟩
      have h4 := abs_le.1 (approxProd2_eval k _ _ h1 g1)
      rw [pow_succ, mul_two, prod_range_add]
      simp only [← add_assoc]
      generalize ∏ i ∈ range (2 ^ m), y (a + i) x = p at h2 ⊢
      generalize ∏ i ∈ range (2 ^ m), y (a + 2 ^ m + i) x = q at g2 hQ ⊢
      have h5 : |F a x 0 * F (a + 2 ^ m) x 0 - p * q| ≤
          |F a x 0 - p| + |F (a + 2 ^ m) x 0 - q| := abs_mul_sub_mul_le_of_mem_Icc h1 hQ
      have h6 := abs_le.1 (h5.trans (add_le_add h2 g2))
      have h7 : (2 ^ (m + 1) - 1) * (4 : ℝ) ^ (-(k : ℤ)) =
        2 * ((2 ^ m - 1) * 4 ^ (-(k : ℤ))) + 4 ^ (-(k : ℤ)) := by ring
      rw [h7]
      exact abs_le.2 ⟨by linarith [h4.1, h6.1], by linarith [h4.2, h6.2]⟩
    · obtain hi' | hi' := lt_or_ge i (2 ^ m)
      · rw [h3 i hi' hi0, approxProd2_zero_left _ _ g1]
      · rw [g3 (i - 2 ^ m) (by rw [pow_succ] at hi; omega)
          (by rwa [add_assoc, Nat.add_sub_cancel' hi']), approxProd2_zero_right _ _ h1]

/-- **The size claimed in Lemma 5.3**, for another network than that of the notes. There is a ReLU
network with `(k + 2) ⌈log₂ l⌉` hidden layers and at most `18 (k + 2) (l - 1)` nodes that has the
three properties of `prod_{k,l}`: its error on `[0, 1]ˡ` is at most `l 4 ^ (-k)`, its values are in
`[0, 1]`, and it is zero if a factor is zero. The factors are filled up with ones to a power of two
and multiplied along a balanced binary tree. -/
theorem exists_mlp_prod (k l : ℕ) : ∃ N : MLP relu l 1,
    N.hiddenWidths.length = (k + 2) * Nat.clog 2 l ∧
    N.hiddenWidths.sum ≤ 18 * (k + 2) * (l - 1) ∧
    ∀ x : Fin l → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → N.eval x 0 ∈ Set.Icc (0 : ℝ) 1 ∧
      |N.eval x 0 - ∏ j, x j| ≤ l * 4 ^ (-(k : ℤ)) ∧ ∀ j, x j = 0 → N.eval x 0 = 0 := by
  have hy (n : ℕ) : IsAffineFunctional fun x : Fin l → ℝ => if h : n < l then x ⟨n, h⟩ else 1 := by
    by_cases h : n < l
    · simpa only [h, dite_true] using IsAffineFunctional.apply _
    · simpa only [h, dite_false] using IsAffineFunctional.const 1
  obtain ⟨ws, hlen, hsum, h⟩ := exists_isReLUNetwork_tree (k + 1) hy (Nat.clog 2 l)
  obtain ⟨F, hF, hFx⟩ := h 0
  obtain ⟨N, rfl, rfl⟩ := isReLUNetwork_iff.1 hF
  have hl : l ≤ 2 ^ Nat.clog 2 l := Nat.le_pow_clog one_lt_two l
  have h2 : 2 ^ Nat.clog 2 l - 1 ≤ 2 * (l - 1) := by
    obtain hl1 | hl1 := le_or_gt l 1
    · simp [Nat.clog_of_right_le_one hl1]
    · have h3 := Nat.pow_pred_clog_lt_self 2 hl1
      have h4 : 2 ^ Nat.clog 2 l = 2 * 2 ^ (Nat.clog 2 l).pred := by
        rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel (Nat.clog_pos one_lt_two hl1)]
      omega
  refine ⟨N, hlen, ?_, fun x hx => ?_⟩
  · rw [hsum]
    nlinarith [Nat.mul_le_mul_left (9 * (k + 2)) h2]
  obtain ⟨h3, h4, h5⟩ := hFx x fun n => by split_ifs <;> simp [hx _]
  refine ⟨h3, ?_, fun j hj => h5 j (j.isLt.trans_le hl) (by simp [hj])⟩
  have e : ∏ i ∈ range (2 ^ Nat.clog 2 l), (if h : 0 + i < l then x ⟨0 + i, h⟩ else 1) =
      ∏ j, x j := by
    simp only [zero_add]
    rw [← prod_subset (range_subset_range.2 hl) fun i _ hi => dite_eq_right (by simpa using hi),
      ← Fin.prod_univ_eq_prod_range (fun i => if h : i < l then x ⟨i, h⟩ else 1) l]
    simp
  rw [e] at h4
  refine h4.trans ?_
  have h6 : (2 ^ Nat.clog 2 l - 1 : ℝ) ≤ 2 * l := by
    have : 2 ^ Nat.clog 2 l ≤ 2 * l + 1 := by omega
    have : (2 ^ Nat.clog 2 l : ℝ) ≤ 2 * l + 1 := by exact_mod_cast this
    linarith
  rw [Nat.cast_succ, neg_add, zpow_add₀ four_ne_zero, zpow_neg_one]
  have h7 : (0 : ℝ) < 4 ^ (-(k : ℤ)) := by positivity
  have h8 : (0 : ℝ) ≤ l * 4 ^ (-(k : ℤ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h6 h7.le]

end Depth

end
