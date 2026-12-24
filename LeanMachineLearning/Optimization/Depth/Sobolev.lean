/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Approximation.Basic
public import LeanMachineLearning.Optimization.Depth.Basic
public import LeanMachineLearning.Optimization.Depth.Products
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Sym.Card
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Monomials, partition of unity, and Sobolev ball approximation (Section 5.4)

This file formalizes Lemmas 5.4 and 5.5 and Theorem 5.4 from the deep learning theory
notes (Telgarsky 2021), following Yarotsky (2016) and Schmidt-Hieber (2017).

## Structure

### Approximate monomials (Lemma 5.4)
Using prod_{k,l}, we build a network that simultaneously evaluates all monomials of
degree ≤ r in d variables. Given a multi-index α ∈ ℕᵈ with |α| ≤ r, let N be the
number of such multi-indices. The network mono_{k,r} : ℝᵈ → ℝᴺ satisfies:
```
|mono_{k,r}(x)_α − x^α| ≤ r · 4^{−k}   for all x ∈ [0,1]ᵈ
```
and has O(kr) layers and O(d^r(kr + r²)) nodes. The notes use N ≤ d^r for this, which is false:
N = C(d + r, r) by `numMultiIndices_eq_choose`, and N ≤ (d + 1)^r.

### Partition of unity (Lemma 5.5)
For the grid S = {0, 1/s, …, s/s}^d, we construct a network part_{k,s} : ℝᵈ → ℝ^{(s+1)^d}
where coordinate v is a bump function supported on [vⱼ − 1/s, vⱼ + 1/s]^d, satisfying:
1. **Local support:** part_{k,s}(x)_v = 0 for x ∉ ∏ⱼ [vⱼ − 1/s, vⱼ + 1/s]
2. **Approximate partition:** |∑_v part_{k,s}(x)_v − 1| ≤ d · 2^d · 4^{−k}
3. **Size:** O(kd) layers, O((kd + d²) · s^d) nodes.

### Sobolev ball approximation (Theorem 5.4)
For g : ℝᵈ → ℝ with all partial derivatives of order ≤ r bounded by M, there exists
a ReLU network f with O(k(r+d)) layers and O((kd + d² + r²d^r + krd^r) · s^d) nodes s.t.
```
|f(x) − g(x)| ≤ M r d^r (s^{−r} + 4d · 2^d · 4^{−k}) + 3d · 2^d · 4^{−k}
```
for all x ∈ [0,1]^d.

## Main definitions

* `MultiIndex d r` : multi-indices α ∈ ℕᵈ with |α| ≤ r
* `monoApprox k r d` : the approximate monomial network mono_{k,r}
* `univariateBump s` : the piecewise-linear bump h(a) = (1+sa)₊ − 2(sa)₊ + (sa−1)₊
* `partitionOfUnity k s d` : the approximate partition of unity part_{k,s}
* `SobolevBall d r` : the class of functions with all partial derivatives of order ≤ r
  bounded by M in sup-norm

-/

@[expose] public section

open Real Finset Approximation

namespace Depth






/-! ### Multi-indices -/

/-- A multi-index α ∈ ℕᵈ with total degree |α| = ∑ αᵢ ≤ r. -/
structure MultiIndex (d r : ℕ) where
  /-- The exponent vector. -/
  exponents : Fin d → ℕ
  /-- Total degree constraint. -/
  degree_le : ∑ i, exponents i ≤ r

/-- The total number of multi-indices of degree ≤ r in d variables.
  This equals `C(d + r, r)`, see `numMultiIndices_eq_choose`. -/
noncomputable def numMultiIndices (d r : ℕ) : ℕ :=
  (Finset.filter (fun α : Fin d → ℕ => ∑ i, α i ≤ r)
    (Fintype.piFinset (fun _ => range (r + 1)))).card

/-- The multi-indices of degree at most `r` in `d` variables correspond to those of degree exactly
`r` in `d + 1` variables: the remaining degree `r - ∑ α i` is the exponent of the additional
variable. -/
lemma numMultiIndices_eq_card_piAntidiag (d r : ℕ) :
    numMultiIndices d r = #(piAntidiag (univ : Finset (Fin (d + 1))) r) := by
  refine Finset.card_nbij' (fun α => Fin.cons (r - ∑ i, α i) α) Fin.tail (fun α hα => ?_)
    (fun β hβ => ?_) (fun α _ => Fin.tail_cons _ _) fun β hβ => ?_
  · have hα := (Finset.mem_filter.1 hα).2
    simp only [mem_coe, mem_piAntidiag, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    exact ⟨Nat.sub_add_cancel hα, by simp⟩
  · have hβ := (mem_piAntidiag.1 hβ).1
    rw [Fin.sum_univ_succ] at hβ
    have hle (i : Fin d) : β i.succ ≤ ∑ i : Fin d, β i.succ :=
      Finset.single_le_sum (f := fun i : Fin d => β i.succ) (fun _ _ => Nat.zero_le _)
        (mem_univ i)
    simp only [mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.tail]
    exact ⟨fun i => by have := hle i; omega, by omega⟩
  · have hβ := (mem_piAntidiag.1 hβ).1
    rw [Fin.sum_univ_succ] at hβ
    have h0 : r - ∑ i, Fin.tail β i = β 0 := by simp only [Fin.tail]; omega
    simp only [h0, Fin.cons_self_tail]

/-- There are `C(d + r, r)` monomials of degree at most `r` in `d` variables. -/
theorem numMultiIndices_eq_choose (d r : ℕ) : numMultiIndices d r = (d + r).choose r := by
  rw [numMultiIndices_eq_card_piAntidiag, ← map_sym_eq_piAntidiag, card_map, sym_univ, card_univ,
    Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

/-- The bound for the number of monomials that replaces the `d ^ r` in the proof of Lemma 5.4. -/
theorem numMultiIndices_le (d r : ℕ) : numMultiIndices d r ≤ (d + 1) ^ r := by
  rw [numMultiIndices_eq_choose]
  induction r with
  | zero => simp
  | succ r ih =>
    refine Nat.le_of_mul_le_mul_right ?_ r.succ_pos
    calc (d + (r + 1)).choose (r + 1) * (r + 1) = (d + r + 1) * (d + r).choose r :=
        (Nat.add_one_mul_choose_eq (d + r) r).symm
      _ ≤ ((d + 1) * (r + 1)) * (d + 1) ^ r := Nat.mul_le_mul (by nlinarith) ih
      _ = (d + 1) ^ (r + 1) * (r + 1) := by ring

/-- The number of monomials of degree at most `r` in `d` variables is not at most `d ^ r`, which is
the bound in the proof of Lemma 5.4 in the notes: for `d = r = 2` the six monomials are
`1, x, y, x², x y, y²`. -/
theorem two_pow_two_lt_numMultiIndices : 2 ^ 2 < numMultiIndices 2 2 := by
  rw [numMultiIndices_eq_choose]
  decide

/-- Evaluate the monomial x^α = ∏ᵢ xᵢ^{αᵢ}. -/
noncomputable def evalMonomial {d r : ℕ} (α : MultiIndex d r) (x : Fin d → ℝ) : ℝ :=
  ∏ i, x i ^ α.exponents i

/-! ### Approximate monomials (Lemma 5.4) -/

/-- The approximate monomial network mono_{k,r}(x)_α ≈ x^α.
  For each multi-index α of degree q = |α|, mono_{k,r}(x)_α := prod_{k,q}(x_{v₁},…,x_{vq})
  where v is the repetition vector corresponding to α. -/
noncomputable def monoApprox (k d r : ℕ) (x : Fin d → ℝ) (α : MultiIndex d r) : ℝ :=
  let deg := ∑ i, α.exponents i
  let repVec : Fin deg → ℝ := sorry
  approxProdL k deg repVec

/-- Lemma 5.4: |mono_{k,r}(x)_α − x^α| ≤ r · 4^{−k} for x ∈ [0,1]ᵈ. -/
theorem monoApprox_eval (k d r : ℕ) (α : MultiIndex d r) (x : Fin d → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    |monoApprox k d r x α - evalMonomial α x| ≤ r * 4^(-(k : ℤ)) := by
  sorry

/-- Network size for monoApprox: O(kr) layers and O(d^r (kr + r²)) nodes. -/
theorem monoApprox_network_size (k d r : ℕ) (hk : 0 < k) (hd : 0 < d) (hr : 0 < r) :
    ∃ L : ℕ, ∃ net : ReLUNetwork L,
      L ≤ 6 * k * r ∧
      net.totalNodes ≤ d^r * (2 * (k * r + r^2)) := by
  sorry

/-! ### Partition of unity (Lemma 5.5) -/

/-- The univariate bump function: h(a) = (1 + sa) for a ∈ [−1/s, 0), (1 − sa) for a ∈ [0, 1/s].
  Implemented via ReLU: h(a) = σ(sa+1) − 2σ(sa) + σ(sa−1). -/
noncomputable def univariateBump (s : ℕ) (a : ℝ) : ℝ :=
  NeuralNetwork.relu (s * a + 1) - 2 * NeuralNetwork.relu (s * a) + NeuralNetwork.relu (s * a - 1)

/-- The bump is `h(a) = max (1 - |s a|) 0`. -/
lemma univariateBump_eq (s : ℕ) (a : ℝ) : univariateBump s a = max (1 - |s * a|) 0 := by
  simp only [univariateBump, NeuralNetwork.relu]
  rcases le_total 0 (s * a : ℝ) with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_left (by linarith : (0 : ℝ) ≤ s * a + 1)]
    rcases le_total 1 (s * a : ℝ) with h1 | h1
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_right (by linarith : (s * a : ℝ) - 1 ≤ 0)]
    ring_nf

/-- The bump has values in `[0, 1]`. -/
lemma univariateBump_mem_Icc (s : ℕ) (a : ℝ) : univariateBump s a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [univariateBump_eq]
  exact ⟨le_max_right _ _, max_le (by linarith [abs_nonneg (s * a : ℝ)]) zero_le_one⟩

/-- The bump h(a) is supported on [−1/s, 1/s]. -/
lemma univariateBump_support (s : ℕ) (hs : 0 < s) (a : ℝ) (ha : |a| > 1 / s) :
    univariateBump s a = 0 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [gt_iff_lt, div_lt_iff₀' hs'] at ha
  rw [univariateBump_eq, abs_mul, abs_of_pos hs']
  exact max_eq_right (by linarith)

/-- The key partition identity: h(z) + h(z − 1/s) = 1 for z ∈ [0, 1/s]. The notes have `z + 1/s` in
the second term. -/
lemma univariateBump_partition (s : ℕ) (hs : 0 < s) (z : ℝ)
    (hz : z ∈ Set.Icc (0 : ℝ) (1 / s)) :
    univariateBump s z + univariateBump s (z - 1/s) = 1 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h0 : 0 ≤ s * z := mul_nonneg hs'.le hz.1
  have h1 : s * z ≤ 1 := (le_div_iff₀' hs').1 hz.2
  have e : (s : ℝ) * (z - 1 / s) = s * z - 1 := by field_simp
  rw [univariateBump_eq, univariateBump_eq, e, abs_of_nonneg h0, abs_of_nonpos (by linarith),
    max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- The identity with `z + 1/s`, which the notes have at the end of the proof of Lemma 5.5, fails
for `s = z = 1`: there `h(1) + h(2) = 0`. -/
lemma univariateBump_one_add_two : univariateBump 1 1 + univariateBump 1 (1 + 1 / (1 : ℕ)) = 0 := by
  norm_num [univariateBump_eq]

/-- The grid S = {0, 1/s, …, 1}ᵈ. -/
noncomputable def uniformGrid (d s : ℕ) : Finset (Fin d → ℝ) :=
  (Fintype.piFinset (fun _ : Fin d =>
    (Finset.range (s + 1)).image (fun (k : ℕ) => ((k : ℝ) / (s : ℝ)))))

/-- The multivariate bump function for grid point v:
  f_v(x) = prod_{k,d}(h(x₁ − v₁), …, h(xd − vd)). -/
noncomputable def multivariateBump (k d s : ℕ) (v x : Fin d → ℝ) : ℝ :=
  approxProdL k d (fun i => univariateBump s (x i - v i))

/-- The approximate partition of unity: part_{k,s}(x)_v = f_v(x). -/
noncomputable def partitionOfUnity (k d s : ℕ) (x : Fin d → ℝ) (v : Fin d → ℝ) : ℝ :=
  multivariateBump k d s v x

/-- Lemma 5.5(1): Local support — part_{k,s}(x)_v = 0 for x ∉ ∏ⱼ [vⱼ − 1/s, vⱼ + 1/s]. -/
theorem partitionOfUnity_support (k d s : ℕ) (hs : 0 < s) (v x : Fin d → ℝ)
    (hx : ∃ j, x j ∉ Set.Icc (v j - 1 / s) (v j + 1 / s)) :
    partitionOfUnity k d s x v = 0 := by
  obtain ⟨j, hj⟩ := hx
  refine approxProdL_zero_of_zero k d _ (fun i => univariateBump_mem_Icc s _) j
    (univariateBump_support s hs _ (not_le.1 fun h => hj ?_))
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- The bumps at the points `0, 1/s, …, 1` are a partition of unity on `[0, 1]`, and at most two of
them do not vanish at a given point. -/
lemma sum_univariateBump {s : ℕ} (hs : 0 < s) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k ∈ range (s + 1), univariateBump s (x - k / s) = 1 ∧
      ∃ T ⊆ range (s + 1), #T ≤ 2 ∧
        ∀ k ∈ range (s + 1), k ∉ T → univariateBump s (x - k / s) = 0 := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨j, hj, h0, h1⟩ : ∃ j : ℕ, j + 1 ≤ s ∧ (j : ℝ) ≤ s * x ∧ s * x ≤ j + 1 := by
    rcases hx.2.lt_or_eq with h1 | rfl
    · have h0 : 0 ≤ s * x := mul_nonneg hs'.le hx.1
      exact ⟨⌊s * x⌋₊, (Nat.floor_lt h0).2 (by nlinarith), Nat.floor_le h0,
        (Nat.lt_floor_add_one _).le⟩
    · exact ⟨s - 1, by omega, by rw [Nat.cast_sub hs]; simp, by rw [Nat.cast_sub hs]; simp⟩
  have hT : ({j, j + 1} : Finset ℕ) ⊆ range (s + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_range]
    omega
  have hzero : ∀ k ∈ range (s + 1), k ∉ ({j, j + 1} : Finset ℕ) →
      univariateBump s (x - k / s) = 0 := fun k _ hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [univariateBump_eq, mul_sub, mul_div_cancel₀ _ hs'.ne']
    refine max_eq_right (sub_nonpos.2 (le_abs.2 ?_))
    rcases (show k + 1 ≤ j ∨ j + 2 ≤ k by omega) with h | h
    · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
      exact .inl (by linarith)
    · have : (j : ℝ) + 2 ≤ k := by exact_mod_cast h
      exact .inr (by linarith)
  refine ⟨?_, _, hT, Finset.card_le_two, hzero⟩
  rw [← Finset.sum_subset hT hzero, Finset.sum_pair (by omega)]
  have h := univariateBump_partition s hs (x - j / s)
    ⟨sub_nonneg.2 ((div_le_iff₀' hs').2 h0), by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀' hs']
      linarith⟩
  rwa [sub_sub, ← add_div, ← Nat.cast_add_one] at h

/-- Lemma 5.5(2): Approximate partition — |∑_v part_{k,s}(x)_v − 1| ≤ d · 2^d · 4^{−k} for
x ∈ [0, 1]ᵈ. -/
theorem partitionOfUnity_approx (k d s : ℕ) (hs : 0 < s) (x : Fin d → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    |∑ v ∈ uniformGrid d s, partitionOfUnity k d s x v - 1| ≤ d * 2^d * 4^(-(k : ℤ)) := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hinj : Function.Injective fun k : ℕ => (k : ℝ) / s := fun a b h => by
    exact_mod_cast (div_left_inj₀ hs').1 h
  choose h1 T hT hcard hzero using fun j => sum_univariateBump hs (hx j)
  let U : Finset (Fin d → ℝ) := Fintype.piFinset fun j => (T j).image fun k : ℕ => (k : ℝ) / s
  have hU : U ⊆ uniformGrid d s := Fintype.piFinset_subset _ _ fun j => image_subset_image (hT j)
  have hout : ∀ v ∈ uniformGrid d s, v ∉ U → ∃ j, univariateBump s (x j - v j) = 0 := by
    intro v hv hvU
    simp only [U, Fintype.mem_piFinset, not_forall] at hvU
    obtain ⟨j, hj⟩ := hvU
    obtain ⟨k, hk, hkv⟩ := Finset.mem_image.1 (Fintype.mem_piFinset.1 hv j)
    refine ⟨j, hkv ▸ hzero j k hk fun hkT => hj (hkv ▸ Finset.mem_image_of_mem _ hkT)⟩
  have hone : ∑ v ∈ uniformGrid d s, ∏ j, univariateBump s (x j - v j) = 1 := by
    rw [uniformGrid, Finset.sum_prod_piFinset _ fun j a => univariateBump s (x j - a)]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finset.sum_image hinj.injOn]
    exact h1 j
  have hcardU : (#U : ℝ) ≤ 2 ^ d := by
    have : #U ≤ ∏ _j : Fin d, 2 := by
      rw [Fintype.card_piFinset]
      exact Finset.prod_le_prod fun j _ => card_image_le.trans (hcard j)
    simpa using Nat.cast_le (α := ℝ).2 this
  rw [← hone, ← Finset.sum_sub_distrib, ← Finset.sum_subset hU fun v hv hvU => by
    obtain ⟨j, hj⟩ := hout v hv hvU
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, sub_zero]
    exact approxProdL_zero_of_zero k d _ (fun i => univariateBump_mem_Icc s _) j hj]
  calc |∑ v ∈ U, (partitionOfUnity k d s x v - ∏ j, univariateBump s (x j - v j))|
      ≤ ∑ _v ∈ U, d * (4 : ℝ) ^ (-(k : ℤ)) := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun v _ => approxProdL_eval k d _ fun i => univariateBump_mem_Icc s _)
    _ = #U * (d * (4 : ℝ) ^ (-(k : ℤ))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ d * (d * 4 ^ (-(k : ℤ))) := by gcongr
    _ = d * 2 ^ d * 4 ^ (-(k : ℤ)) := by ring

/-- Lemma 5.5(3): Network size — O(kd) layers, O((kd + d²) · s^d) nodes. -/
theorem partitionOfUnity_network_size (k d s : ℕ) (hk : 0 < k) (hd : 0 < d) (hs : 0 < s) :
    ∃ L : ℕ, ∃ net : ReLUNetwork L,
      L ≤ 3 * k * d ∧
      net.totalNodes ≤ 2 * (k * d + d^2) * s^d := by
  sorry

/-! ### Sobolev ball (Theorem 5.4) -/

/-- The Sobolev ball: functions g : ℝᵈ → ℝ with g(x) ∈ [0,1] and all partial derivatives
  of order ≤ r bounded by M. -/
def SobolevBall (d r : ℕ) : Set ((Fin d → ℝ) → ℝ) :=
  { g | (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ (α : Fin d → ℕ), ∑ i, α i ≤ r →
          True } -- placeholder for iterated partial derivative bound

/-- Taylor expansion of g at v of degree r. -/
noncomputable def taylorExpansion (d r : ℕ) (g : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  sorry

/-- Taylor error bound: |Taylor_r(g, v)(x) − g(x)| ≤ M · d^r / (r! · s^r)
  for x in [v − 1/s, v + 1/s]^d. -/
theorem taylorExpansion_error (d r : ℕ) (M : ℝ) (hM : 0 ≤ M) (g : (Fin d → ℝ) → ℝ)
    (hg : g ∈ SobolevBall d r) (s : ℕ) (hs : 0 < s) (v x : Fin d → ℝ)
    (hx : ∀ j, |x j - v j| ≤ 1 / s) :
    |taylorExpansion d r g v x - g x| ≤ M * d^r / (Nat.factorial r * s^r) := by
  sorry

/-- In the proof of Theorem 5.4 the notes bound the error of the Taylor polynomial of degree `r` by
`M d ^ r / (r! s ^ r)`, with a bound `M` for the derivatives up to the order `r`. This is false for
`d = r = s = 1`: for `g x = (1 + sin (3 π x / 2)) / 2`, `v = 0` and `x = 1` the error is larger than
`M = 3 π / 4`. The bound holds for the polynomial of degree `r - 1`. -/
theorem taylor_degree_source_counterexample : ∃ (g : ℝ → ℝ) (M : ℝ), ContDiff ℝ ⊤ g ∧
    (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, |g x| ≤ M) ∧ (∀ x, |deriv g x| ≤ M) ∧
      M < |g 0 + deriv g 0 * (1 - 0) - g 1| := by
  obtain ⟨a, ha'⟩ : ∃ a, a = 3 * Real.pi / 2 := ⟨_, rfl⟩
  have ha : 4 < a := by linarith [Real.pi_gt_three]
  have hd (x : ℝ) : deriv (fun x => (1 + Real.sin (a * x)) / 2) x = a * Real.cos (a * x) / 2 := by
    have h := (((hasDerivAt_id x).const_mul a).sin.const_add 1).div_const 2
    simpa [mul_comm] using h.deriv
  have h01 (x : ℝ) : (1 + Real.sin (a * x)) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith [Real.neg_one_le_sin (a * x), Real.sin_le_one (a * x)]
  refine ⟨fun x => (1 + Real.sin (a * x)) / 2, a / 2, by fun_prop, h01, fun x => ?_, fun x => ?_,
    ?_⟩
  · rw [abs_of_nonneg (h01 x).1]
    linarith [(h01 x).2]
  · rw [hd, abs_div, abs_mul, abs_of_pos (by linarith : 0 < a), abs_two]
    have := Real.abs_cos_le_one (a * x)
    gcongr
    nlinarith
  · have hs : Real.sin a = -1 := by
      rw [show a = Real.pi / 2 + Real.pi by rw [ha']; ring, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hd]
    simp only [mul_zero, mul_one, sub_zero, Real.sin_zero, Real.cos_zero, hs]
    rw [abs_of_pos (by linarith)]
    linarith

/-- Theorem 5.4 (Yarotsky 2016): For g ∈ SobolevBall d r, there exists a ReLU network f
  with O(k(r+d)) layers and O((kd + d² + r²d^r + krd^r) · s^d) nodes such that for all
  x ∈ [0,1]^d,
  |f(x) − g(x)| ≤ M · r · d^r · (s^{−r} + 4d · 2^d · 4^{−k}) + 3d · 2^d · 4^{−k}. -/
theorem sobolevBallApprox (d r : ℕ) (M : ℝ) (hM : 0 ≤ M) (k s : ℕ)
    (hk : 0 < k) (hs : 0 < s) (g : (Fin d → ℝ) → ℝ) (hg : g ∈ SobolevBall d r) :
    ∃ (L : ℕ) (net : ReLUNetwork L) (f : (Fin d → ℝ) → ℝ),
      L ≤ 6 * k * (r + d) ∧
      net.totalNodes ≤ 2 * (k*d + d^2 + r^2 * d^r + k*r*d^r) * s^d ∧
      ∀ x : Fin d → ℝ, x ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) →
        |f x - g x| ≤ M * r * d^r * ((1 : ℝ)/s^r + 4*d*2^d * 4^(-(k : ℤ))) +
                       3 * d * 2^d * 4^(-(k : ℤ)) := by
  sorry

/-- Corollary: to achieve error ε, choose s = ⌈ε^{−1/r}⌉ and k = O(log(1/ε)).
  The network has O(ln(1/ε)) layers and O(ε^{−d/r} · ln(1/ε)) nodes. -/
theorem sobolevBallApprox_optimalSize (d r : ℕ) (hd : 0 < d) (hr : 0 < r) (M ε : ℝ)
    (hM : 0 ≤ M) (hε : 0 < ε) (g : (Fin d → ℝ) → ℝ) (hg : g ∈ SobolevBall d r) :
    ∃ (L : ℕ) (net : ReLUNetwork L) (f : (Fin d → ℝ) → ℝ),
      (net.totalNodes : ℝ) ≤ (1/ε)^((d : ℝ)/r) * Real.log (1/ε) ∧
      ∀ x : Fin d → ℝ, x ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) →
        |f x - g x| ≤ ε := by
  sorry

end Depth

end
