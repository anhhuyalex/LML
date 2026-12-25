/-
Copyright (c) 2025 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.Optimization.Depth.Basic
public import LeanMachineLearning.Optimization.Depth.Products
import LeanMachineLearning.ForMathlib.Analysis.Calculus.MultivariateTaylor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Monomials, partition of unity, and Sobolev ball approximation (Section 5.4)

This file formalizes Lemmas 5.4 and 5.5 and Theorem 5.4 from the deep learning theory
notes (Telgarsky 2021), following Yarotsky (2016) and Schmidt-Hieber (2017).

## Main definitions

* `MultiIndex d r` : multi-indices α ∈ ℕᵈ with |α| ≤ r
* `monoApprox k d r` : the approximate monomials mono_{k,r}
* `univariateBump s` : the piecewise-linear bump h(a) = (1+sa)₊ − 2(sa)₊ + (sa−1)₊
* `partitionOfUnity k d s` : the approximate partition of unity part_{k,s}
* `SobolevBall d r M` : the functions of class C^r whose partial derivatives of order ≤ r are
  bounded by M

## Main results

* `numMultiIndices_eq_choose` : there are C(d + r, r) monomials of degree at most r. The bound
  d^r in the notes is false.
* `monoApprox_eval`, `monoApprox_network_size` : Lemma 5.4.
* `partitionOfUnity_support`, `partitionOfUnity_approx`, `partitionOfUnity_network_size` :
  Lemma 5.5.
* `taylorPolynomial_error` : the Taylor bound in the proof of Theorem 5.4, for the degree r - 1. The
  notes have the degree r, see `taylor_degree_source_counterexample`.
* `sobolevBallApprox` : Theorem 5.4 with explicit constants, which differ from those of the notes.
* `sobolevBallApprox_optimalSize` : error ε with O(log(1/ε)) layers and O(ε^{−d/r} log(1/ε)) nodes.

-/

@[expose] public section

open Real Finset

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

lemma numMultiIndices_def (d r : ℕ) : numMultiIndices d r = #{α ∈ Fintype.piFinset
    fun _ : Fin d => range (r + 1) | ∑ i, α i ≤ r} := (rfl)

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
  have h : numMultiIndices d r = Fintype.card (Sym (Fin (d + 1)) r) := by
    rw [numMultiIndices_eq_card_piAntidiag, ← map_sym_eq_piAntidiag, card_map, sym_univ]
    exact card_univ
  rw [h, Sym.card_sym_eq_choose, Fintype.card_fin]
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

lemma evalMonomial_def {d r : ℕ} (α : MultiIndex d r) (x : Fin d → ℝ) :
    evalMonomial α x = ∏ i, x i ^ α.exponents i := (rfl)

/-! ### Approximate monomials (Lemma 5.4) -/

/-- The approximate monomial `mono_{k,r}(x)_α = prod_{k,q}(x_{v₁}, …, x_{v_q})` for a multi-index
`α` of degree `q`. The word `v` contains the letter `i` exactly `α i` times. -/
noncomputable def monoApprox (k d r : ℕ) (x : Fin d → ℝ) (α : MultiIndex d r) : ℝ :=
  approxProdL k (∑ i, α.exponents i) fun l => x (finSigmaFinEquiv.symm l).1

lemma monoApprox_def (k d r : ℕ) (x : Fin d → ℝ) (α : MultiIndex d r) :
    monoApprox k d r x α =
      approxProdL k (∑ i, α.exponents i) fun l => x (finSigmaFinEquiv.symm l).1 := (rfl)

/-- Lemma 5.4: |mono_{k,r}(x)_α − x^α| ≤ r · 4^{−k} for x ∈ [0,1]ᵈ. -/
theorem monoApprox_eval (k d r : ℕ) (α : MultiIndex d r) (x : Fin d → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    |monoApprox k d r x α - evalMonomial α x| ≤ r * 4^(-(k : ℤ)) := by
  have h : ∏ l, x ((finSigmaFinEquiv (n := α.exponents)).symm l).1 = evalMonomial α x := by
    rw [Equiv.prod_comp finSigmaFinEquiv.symm fun p : (i : Fin d) × Fin (α.exponents i) => x p.1,
      Fintype.prod_sigma, evalMonomial_def]
    simp
  rw [← h]
  refine (approxProdL_eval k _ _ fun l => hx _).trans ?_
  gcongr
  exact α.degree_le

/-- The multi-indices as elements of a finite set. -/
def multiIndexEquiv (d r : ℕ) : MultiIndex d r ≃ {α // α ∈ (Finset.filter
    (fun α : Fin d → ℕ => ∑ i, α i ≤ r) (Fintype.piFinset fun _ => range (r + 1)))} where
  toFun α := ⟨α.exponents, by
    have h (i : Fin d) := (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans α.degree_le
    simpa [Nat.lt_succ_iff, α.degree_le] using h⟩
  invFun α := ⟨α.val, (Finset.mem_filter.1 α.property).2⟩

noncomputable instance (d r : ℕ) : Fintype (MultiIndex d r) := .ofEquiv _ (multiIndexEquiv d r).symm

theorem card_multiIndex (d r : ℕ) : Fintype.card (MultiIndex d r) = (d + r).choose r := by
  rw [← numMultiIndices_eq_choose, Fintype.card_congr (multiIndexEquiv d r), Fintype.card_coe,
    numMultiIndices_def]

/-- **Lemma 5.4**, the size. On `[0, 1]ᵈ` the approximate monomials of degree at most `r` are
computed by one ReLU network with `(k + 1) (r - 1)` hidden layers and
`C(d + r, r) (k + 1) (r - 1) (r + 16) / 2` nodes. -/
theorem monoApprox_network_size (k d r : ℕ) :
    ∃ (ws : List ℕ) (F : (Fin d → ℝ) → MultiIndex d r → ℝ), IsReLUNetwork ws F ∧
      ws.length = (k + 1) * (r - 1) ∧
      2 * ws.sum = (d + r).choose r * ((k + 1) * (r - 1) * (r + 16)) ∧
      ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → ∀ α, F x α = monoApprox k d r x α := by
  rw [← card_multiIndex]
  exact exists_isReLUNetwork_approxProdL_comp k r (fun α : MultiIndex d r => α.degree_le)
    fun α l => (finSigmaFinEquiv.symm l).1

/-! ### Partition of unity (Lemma 5.5) -/

/-- The univariate bump function: h(a) = (1 + sa) for a ∈ [−1/s, 0), (1 − sa) for a ∈ [0, 1/s].
  Implemented via ReLU: h(a) = σ(sa+1) − 2σ(sa) + σ(sa−1). -/
noncomputable def univariateBump (s : ℕ) (a : ℝ) : ℝ :=
  NeuralNetwork.relu (s * a + 1) - 2 * NeuralNetwork.relu (s * a) + NeuralNetwork.relu (s * a - 1)

lemma univariateBump_def (s : ℕ) (a : ℝ) : univariateBump s a = NeuralNetwork.relu (s * a + 1) -
    2 * NeuralNetwork.relu (s * a) + NeuralNetwork.relu (s * a - 1) := (rfl)

/-- The bump is `h(a) = max (1 - |s a|) 0`. -/
lemma univariateBump_eq (s : ℕ) (a : ℝ) : univariateBump s a = max (1 - |s * a|) 0 := by
  simp only [univariateBump_def, NeuralNetwork.relu]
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
  have h2 : univariateBump s z = 1 - s * z := by
    rw [univariateBump_eq, abs_of_nonneg h0, max_eq_left (by linarith)]
  have h3 : univariateBump s (z - 1 / s) = 1 - -(s * z - 1) := by
    rw [univariateBump_eq, e, abs_of_nonpos (by linarith), max_eq_left (by linarith)]
  rw [h2, h3]
  ring

/-- The identity with `z + 1/s`, which the notes have at the end of the proof of Lemma 5.5, fails
for `s = z = 1`: there `h(1) + h(2) = 0`. -/
lemma univariateBump_one_add_two : univariateBump 1 1 + univariateBump 1 (1 + 1 / (1 : ℕ)) = 0 := by
  norm_num [univariateBump_eq]

/-- The grid S = {0, 1/s, …, 1}ᵈ. -/
noncomputable def uniformGrid (d s : ℕ) : Finset (Fin d → ℝ) :=
  (Fintype.piFinset (fun _ : Fin d =>
    (Finset.range (s + 1)).image (fun (k : ℕ) => ((k : ℝ) / (s : ℝ)))))

lemma uniformGrid_def (d s : ℕ) : uniformGrid d s = Fintype.piFinset fun _ : Fin d =>
    (range (s + 1)).image fun k : ℕ => (k : ℝ) / s := (rfl)

/-- The multivariate bump function for grid point v:
  f_v(x) = prod_{k,d}(h(x₁ − v₁), …, h(xd − vd)). -/
noncomputable def multivariateBump (k d s : ℕ) (v x : Fin d → ℝ) : ℝ :=
  approxProdL k d (fun i => univariateBump s (x i - v i))

lemma multivariateBump_def (k d s : ℕ) (v x : Fin d → ℝ) :
    multivariateBump k d s v x = approxProdL k d fun i => univariateBump s (x i - v i) := (rfl)

/-- The approximate partition of unity: part_{k,s}(x)_v = f_v(x). -/
noncomputable def partitionOfUnity (k d s : ℕ) (x : Fin d → ℝ) (v : Fin d → ℝ) : ℝ :=
  multivariateBump k d s v x

lemma partitionOfUnity_def (k d s : ℕ) (x v : Fin d → ℝ) :
    partitionOfUnity k d s x v = multivariateBump k d s v x := (rfl)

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

/-- The products of the bumps are a partition of unity on `[0, 1]ᵈ`, and at most `2 ^ d` of them do
not vanish at a given point. -/
lemma sum_prod_univariateBump {d s : ℕ} (hs : 0 < s) {x : Fin d → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    ∑ v ∈ uniformGrid d s, ∏ j, univariateBump s (x j - v j) = 1 ∧
      ∃ U ⊆ uniformGrid d s, #U ≤ 2 ^ d ∧
        ∀ v ∈ uniformGrid d s, v ∉ U → ∃ j, univariateBump s (x j - v j) = 0 := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hinj : Function.Injective fun k : ℕ => (k : ℝ) / s := fun a b h => by
    exact_mod_cast (div_left_inj₀ hs').1 h
  choose h1 T hT hcard hzero using fun j => sum_univariateBump hs (hx j)
  refine ⟨?_, Fintype.piFinset fun j => (T j).image fun k : ℕ => (k : ℝ) / s,
    Fintype.piFinset_subset _ _ fun j => image_subset_image (hT j), ?_, fun v hv hvU => ?_⟩
  · rw [uniformGrid_def, Finset.sum_prod_piFinset _ fun j a => univariateBump s (x j - a)]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finset.sum_image hinj.injOn]
    exact h1 j
  · rw [Fintype.card_piFinset]
    simpa using Finset.prod_le_prod (s := univ) (g := fun _ : Fin d => 2) fun j _ =>
      card_image_le.trans (hcard j)
  · simp only [Fintype.mem_piFinset, not_forall] at hvU
    obtain ⟨j, hj⟩ := hvU
    obtain ⟨k, hk, hkv⟩ := Finset.mem_image.1 (Fintype.mem_piFinset.1 hv j)
    exact ⟨j, hkv ▸ hzero j k hk fun hkT => hj (hkv ▸ Finset.mem_image_of_mem _ hkT)⟩

/-- Lemma 5.5(2): Approximate partition — |∑_v part_{k,s}(x)_v − 1| ≤ d · 2^d · 4^{−k} for
x ∈ [0, 1]ᵈ. -/
theorem partitionOfUnity_approx (k d s : ℕ) (hs : 0 < s) (x : Fin d → ℝ)
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    |∑ v ∈ uniformGrid d s, partitionOfUnity k d s x v - 1| ≤ d * 2^d * 4^(-(k : ℤ)) := by
  obtain ⟨hone, U, hU, hcardU, hout⟩ := sum_prod_univariateBump hs hx
  rw [← hone, ← Finset.sum_sub_distrib, ← Finset.sum_subset hU fun v hv hvU => by
    obtain ⟨j, hj⟩ := hout v hv hvU
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, sub_zero]
    exact approxProdL_zero_of_zero k d _ (fun i => univariateBump_mem_Icc s _) j hj]
  calc |∑ v ∈ U, (partitionOfUnity k d s x v - ∏ j, univariateBump s (x j - v j))|
      ≤ ∑ _v ∈ U, d * (4 : ℝ) ^ (-(k : ℤ)) := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun v _ => approxProdL_eval k d _ fun i => univariateBump_mem_Icc s _)
    _ = #U * (d * (4 : ℝ) ^ (-(k : ℤ))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ d * (d * 4 ^ (-(k : ℤ))) := by gcongr; exact_mod_cast hcardU
    _ = d * 2 ^ d * 4 ^ (-(k : ℤ)) := by ring

theorem card_uniformGrid {d s : ℕ} (hs : 0 < s) : #(uniformGrid d s) = (s + 1) ^ d := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hcard : #((range (s + 1)).image fun k : ℕ => (k : ℝ) / s) = s + 1 := by
    rw [Finset.card_image_of_injective _ fun a b h => by exact_mod_cast (div_left_inj₀ hs').1 h,
      card_range]
  simp [uniformGrid_def, Fintype.card_piFinset, hcard]

/-- The number of nodes of `(s + 1) ^ d` parallel copies of a network. -/
private lemma sum_map_card_uniformGrid_mul {d s : ℕ} (hs : 0 < s) (l : List ℕ) :
    (l.map (Fintype.card (uniformGrid d s) * ·)).sum = (s + 1) ^ d * l.sum := by
  rw [List.sum_map_mul_left, List.map_id'' fun _ => rfl, Fintype.card_coe, card_uniformGrid hs]

/-- **Lemma 5.5(3)**, the size. The approximate partition of unity is computed by a ReLU network
with `(k + 1) (d - 1) + 1` hidden layers and `(s + 1) ^ d (3 d + (k + 1) (d - 1) (d + 16) / 2)`
nodes. -/
theorem partitionOfUnity_network_size (k d s : ℕ) (hs : 0 < s) :
    ∃ (ws : List ℕ) (F : (Fin d → ℝ) → uniformGrid d s → ℝ), IsReLUNetwork ws F ∧
      ws.length = (k + 1) * (d - 1) + 1 ∧
      2 * ws.sum = (s + 1) ^ d * (6 * d + (k + 1) * (d - 1) * (d + 16)) ∧
      ∀ x v, F x v = partitionOfUnity k d s x v := by
  obtain ⟨ws, hlen, hsum, h⟩ := exists_isReLUNetwork_approxProdL k d
  obtain ⟨P, hP, hPx⟩ := h d le_rfl
  have hA (v : Fin d → ℝ) (p : Fin d × Fin 3) : IsAffineFunctional fun x : Fin d → ℝ =>
      s * (x p.1 - v p.1) + ![1, 0, -1] p.2 :=
    (((IsAffineFunctional.apply _).sub (.const _)).const_mul _).add (.const _)
  have hB (j : Fin d) : IsAffineFunctional fun y : Fin d × Fin 3 → ℝ =>
      y (j, 0) - 2 * y (j, 1) + y (j, 2) :=
    ((IsAffineFunctional.apply _).sub ((IsAffineFunctional.apply _).const_mul _)).add (.apply _)
  have key := IsReLUNetwork.pi fun v : uniformGrid d s =>
    hP.comp (IsReLUNetwork.of_layer (hA v) hB)
  refine ⟨_, _, key.affine_comp (A := fun z v => z (v, 0)) fun v => .apply _, by simp [hlen],
    ?_, fun x v => ?_⟩
  · rw [sum_map_card_uniformGrid_mul hs, ← hsum]
    simp
    ring
  · have e (j : Fin d) : NeuralNetwork.relu (s * (x j - v.val j) + ![1, 0, -1] (0 : Fin 3)) -
        2 * NeuralNetwork.relu (s * (x j - v.val j) + ![1, 0, -1] (1 : Fin 3)) +
          NeuralNetwork.relu (s * (x j - v.val j) + ![1, 0, -1] (2 : Fin 3)) =
            univariateBump s (x j - v.val j) := by
      simp [univariateBump_def, sub_eq_add_neg]
    simp only [e]
    exact hPx _ fun j => univariateBump_mem_Icc s _

/-! ### Sobolev ball (Theorem 5.4) -/

/-- The Sobolev ball: the functions `g : ℝᵈ → ℝ` of class `C^r` whose partial derivatives of all
orders `n ≤ r`, including `g` itself, are bounded by `M`. A word `j` of length `n` stands for the
partial derivative with respect to `x_{j 0}, …, x_{j (n - 1)}`. The notes assume in addition that
`g` has values in `[0, 1]`, which is not used here. -/
def SobolevBall (d r : ℕ) (M : ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  {g | ContDiff ℝ r g ∧ ∀ n ≤ r, ∀ (j : Fin n → Fin d) x,
    |iteratedFDeriv ℝ n g x fun i => Pi.single (j i) 1| ≤ M}

lemma sobolevBall_def (d r : ℕ) (M : ℝ) : SobolevBall d r M =
    {g | ContDiff ℝ r g ∧ ∀ n ≤ r, ∀ (j : Fin n → Fin d) x,
      |iteratedFDeriv ℝ n g x fun i => Pi.single (j i) 1| ≤ M} := (rfl)

lemma mem_sobolevBall {d r : ℕ} {M : ℝ} {g : (Fin d → ℝ) → ℝ} : g ∈ SobolevBall d r M ↔
    ContDiff ℝ r g ∧ ∀ n ≤ r, ∀ (j : Fin n → Fin d) x,
      |iteratedFDeriv ℝ n g x fun i => Pi.single (j i) 1| ≤ M := .rfl

/-- **The Taylor bound in the proof of Theorem 5.4**, for the polynomial of degree `r - 1`: its
error is at most `M d ^ r / (r! s ^ r)` on the cube with centre `v` and side `2 / s`. -/
theorem taylorPolynomial_error {d r s : ℕ} {M : ℝ} {g : (Fin d → ℝ) → ℝ}
    (hg : g ∈ SobolevBall d r M) (v x : Fin d → ℝ) (hx : ∀ j, |x j - v j| ≤ 1 / s) :
    |∑ n ∈ range r, (n.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ n g v (fun _ => x - v) - g x| ≤
      M * d ^ r / (r.factorial * s ^ r) := by
  have h := hg.1.abs_sum_iteratedFDeriv_sub_le (hg.2 r le_rfl) v (y := x - v) hx
  rw [add_sub_cancel, Fintype.card_fin, mul_one_div, div_pow] at h
  exact h.trans_eq (by rw [← mul_div_assoc, div_div, mul_comm (_ ^ r : ℝ)])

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
  · have e : |a * Real.cos (a * x) / 2| = a * |Real.cos (a * x)| / 2 := by
      rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < a), abs_two]
    rw [hd, e]
    have := Real.abs_cos_le_one (a * x)
    gcongr
    nlinarith
  · have hs : Real.sin a = -1 := by
      rw [show a = Real.pi / 2 + Real.pi by rw [ha']; ring, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hd]
    simp only [mul_zero, mul_one, sub_zero, Real.sin_zero, Real.cos_zero, hs]
    rw [abs_of_pos (by linarith)]
    linarith

/-! ### The network of Theorem 5.4

For a grid point `v` let `b = v - (1 / s, …, 1 / s)` be the lower corner of the support of the bump
at `v`. On this support the numbers `s (x j - b j) / 2` are in `[0, 1]`. The network approximates
`∑ v, ∏ j, h (x j - v j) * p_b (x)`, where `p_b` is the Taylor polynomial of degree `r - 1` at `b`:
each product of a monomial of `p_b` and the bumps is one approximate product. -/

/-- The inputs of the products that belong to the grid point `v`: the values of the bumps, and the
numbers `(s (x j - v j) + 1) / 2`, clipped to `[0, 1]`. -/
noncomputable def cellInput (s : ℕ) {d : ℕ} (v x : Fin d → ℝ) : Fin d ⊕ Fin d → ℝ :=
  Sum.elim (fun j => univariateBump s (x j - v j)) fun j =>
    NeuralNetwork.relu ((s * (x j - v j) + 1) / 2) -
      NeuralNetwork.relu ((s * (x j - v j) + 1) / 2 - 1)

lemma cellInput_def (s : ℕ) {d : ℕ} (v x : Fin d → ℝ) : cellInput s v x =
    Sum.elim (fun j => univariateBump s (x j - v j)) fun j =>
      NeuralNetwork.relu ((s * (x j - v j) + 1) / 2) -
        NeuralNetwork.relu ((s * (x j - v j) + 1) / 2 - 1) := (rfl)

lemma cellInput_mem_Icc (s : ℕ) {d : ℕ} (v x : Fin d → ℝ) (p : Fin d ⊕ Fin d) :
    cellInput s v x p ∈ Set.Icc (0 : ℝ) 1 := by
  rcases p with j | j
  · exact univariateBump_mem_Icc s _
  · simp only [cellInput_def, Sum.elim_inr, NeuralNetwork.relu]
    generalize (s * (x j - v j) + 1) / 2 = t
    rcases le_total 0 t with h | h <;> rcases le_total 0 (t - 1) with h' | h' <;>
      simp only [max_eq_left, max_eq_right, h, h', Set.mem_Icc] <;> constructor <;> linarith

lemma cellInput_inr {s d : ℕ} (hs : 0 < s) {v x : Fin d → ℝ} {j : Fin d}
    (h : univariateBump s (x j - v j) ≠ 0) :
    x j - (v j - 1 / s) = 2 / s * cellInput s v x (.inr j) ∧ |x j - (v j - 1 / s)| ≤ 2 / s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h1 := abs_le.1 (not_lt.1 (mt (univariateBump_support s hs _) h))
  have e : (1 : ℝ) / s * s = 1 := one_div_mul_cancel hs'.ne'
  have h2 : -1 ≤ s * (x j - v j) := by nlinarith [h1.1]
  have h3 : s * (x j - v j) ≤ 1 := by nlinarith [h1.2]
  constructor
  · simp only [cellInput_def, Sum.elim_inr, NeuralNetwork.relu]
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    field_simp
    ring
  · rw [abs_le]
    have : (2 : ℝ) / s = 1 / s + 1 / s := by ring
    constructor <;> linarith [h1.1, h1.2, one_div_pos.2 hs']

/-- The factors of the product for the word `j`: the `d` bumps, and the clipped coordinates with the
indices `j i`. -/
def cellWord {d n : ℕ} (j : Fin n → Fin d) : Fin (d + n) → Fin d ⊕ Fin d :=
  Fin.append Sum.inl fun i => Sum.inr (j i)

lemma cellWord_def {d n : ℕ} (j : Fin n → Fin d) :
    cellWord j = Fin.append Sum.inl fun i => Sum.inr (j i) := (rfl)

lemma prod_cellInput_cellWord (s : ℕ) {d n : ℕ} (v x : Fin d → ℝ) (j : Fin n → Fin d) :
    ∏ i, cellInput s v x (cellWord j i) =
      (∏ i, univariateBump s (x i - v i)) * ∏ i, cellInput s v x (.inr (j i)) := by
  simp [Fin.prod_univ_add, cellWord_def, cellInput_def]

/-- The coefficient of the word `j` in the Taylor polynomial at the lower corner, in terms of the
clipped coordinates. -/
noncomputable def cellCoeff (s : ℕ) {d n : ℕ} (g : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ)
    (j : Fin n → Fin d) : ℝ :=
  (n.factorial : ℝ)⁻¹ * (2 / s) ^ n *
    iteratedFDeriv ℝ n g (fun i => v i - 1 / s) fun i => Pi.single (j i) 1

lemma cellCoeff_def (s : ℕ) {d n : ℕ} (g : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ) (j : Fin n → Fin d) :
    cellCoeff s g v j = (n.factorial : ℝ)⁻¹ * (2 / s) ^ n *
      iteratedFDeriv ℝ n g (fun i => v i - 1 / s) fun i => Pi.single (j i) 1 := (rfl)

lemma sum_abs_cellCoeff_le {d r s : ℕ} (hs : 0 < s) {M : ℝ} {g : (Fin d → ℝ) → ℝ}
    (hg : g ∈ SobolevBall d r M) (v : Fin d → ℝ) :
    ∑ n ∈ range r, ∑ j : Fin n → Fin d, |cellCoeff s g v j| ≤ M * (2 * d + 1) ^ r := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg.2 0 (Nat.zero_le _) Fin.elim0 0)
  have h2 : (2 : ℝ) / s ≤ 2 := div_le_self zero_le_two (by exact_mod_cast hs)
  calc _ ≤ ∑ n ∈ range r, ∑ _j : Fin n → Fin d, 2 ^ n * M := by
        refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun j _ => ?_
        rw [cellCoeff_def, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul ?_ (hg.2 n (Finset.mem_range.1 hn).le j _) (abs_nonneg _) (by positivity)
        refine (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ ?_)).trans
          (pow_le_pow_left₀ (by positivity) h2 n)
        exact_mod_cast n.factorial_pos
    _ = M * ∑ n ∈ range r, (2 * d : ℝ) ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp [mul_pow]
        ring
    _ ≤ M * ∑ n ∈ range (r + 1), (2 * d : ℝ) ^ n * 1 ^ (r - n) * r.choose n := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        rw [Finset.sum_range_succ]
        refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun n hn => ?_) (by positivity)
        rw [one_pow, mul_one]
        refine le_mul_of_one_le_right (by positivity) ?_
        exact_mod_cast Nat.choose_pos (Finset.mem_range.1 hn).le
    _ = M * (2 * d + 1) ^ r := by rw [← add_pow]

/-- The error of the part of the network that belongs to the grid point `v`. -/
lemma abs_sum_cellCoeff_mul_sub_le (k : ℕ) {d r s : ℕ} (hs : 0 < s) {M : ℝ} {g : (Fin d → ℝ) → ℝ}
    (hg : g ∈ SobolevBall d r M) (v x : Fin d → ℝ) :
    |∑ n ∈ range r, ∑ j : Fin n → Fin d, cellCoeff s g v j *
        approxProdL k (d + n) (fun i => cellInput s v x (cellWord j i)) -
      (∏ i, univariateBump s (x i - v i)) * g x| ≤
        M * (2 * d + 1) ^ r * ((d + r) * 4 ^ (-(k : ℤ))) +
          (∏ i, univariateBump s (x i - v i)) * (M * (2 * d) ^ r / (r.factorial * s ^ r)) := by
  obtain ⟨H, hH⟩ : ∃ H, H = ∏ i, univariateBump s (x i - v i) := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hH ▸ Finset.prod_nonneg fun i _ => (univariateBump_mem_Icc s _).1
  have h1 : |∑ n ∈ range r, ∑ j : Fin n → Fin d, cellCoeff s g v j *
      (approxProdL k (d + n) (fun i => cellInput s v x (cellWord j i)) -
        ∏ i, cellInput s v x (cellWord j i))| ≤
          M * (2 * d + 1) ^ r * ((d + r) * 4 ^ (-(k : ℤ))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_abs_cellCoeff_le hs hg v)
      (by positivity : (0 : ℝ) ≤ (d + r) * 4 ^ (-(k : ℤ))))
    simp only [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((approxProdL_eval k _ _ fun i =>
      cellInput_mem_Icc s v x _).trans ?_) (abs_nonneg _)
    have : (n : ℝ) ≤ r := by exact_mod_cast (Finset.mem_range.1 hn).le
    push_cast
    gcongr
  have h2 : |H * (∑ n ∈ range r, ∑ j : Fin n → Fin d, cellCoeff s g v j *
      ∏ i, cellInput s v x (.inr (j i)) - g x)| ≤
        H * (M * (2 * d) ^ r / (r.factorial * s ^ r)) := by
    rw [abs_mul, abs_of_nonneg hH0]
    rcases hH0.eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hH0
    have hne (j : Fin d) : univariateBump s (x j - v j) ≠ 0 :=
      Finset.prod_ne_zero_iff.1 (hH ▸ h.ne') j (Finset.mem_univ j)
    have ht := hg.1.abs_sum_iteratedFDeriv_sub_le (hg.2 r le_rfl) (fun i => v i - 1 / s)
      (y := fun i => x i - (v i - 1 / s)) fun j => (cellInput_inr hs (hne j)).2
    have e : (fun i => v i - 1 / (s : ℝ)) + (fun i => x i - (v i - 1 / s)) = x := by ext; simp
    have hb : M * (Fintype.card (Fin d) * (2 / s : ℝ)) ^ r / r.factorial =
        M * (2 * d) ^ r / (r.factorial * s ^ r) := by
      rw [Fintype.card_fin, mul_div_assoc', div_pow, mul_comm (d : ℝ)]
      field_simp
    rw [e, hb] at ht
    convert ht using 4 with n _
    rw [ContinuousMultilinearMap.apply_const_eq_sum_pi_single, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [fun i => (cellInput_inr hs (hne (j i))).1, Finset.prod_mul_distrib, smul_eq_mul,
      cellCoeff_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  refine le_trans (le_of_eq_of_le (congrArg abs ?_) (abs_add_le _ _)) (add_le_add h1 (hH ▸ h2))
  simp only [prod_cellInput_cellWord, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ← hH]
  have (n : ℕ) (j : Fin n → Fin d) (p : ℝ) : cellCoeff s g v j * (H * p) =
    H * (cellCoeff s g v j * p) := by ring
  simp only [this]
  ring

/-- The part of the network that belongs to a grid point. The hidden widths do not depend on the
grid point and on the function `g`. -/
lemma exists_isReLUNetwork_cell (k d r s : ℕ) : ∃ ws : List ℕ,
    ws.length = (k + 1) * (d + r - 2) + 1 ∧
      2 * ws.sum = 10 * d + (∑ n ∈ range r, d ^ n) * ((k + 1) * (d + r - 2) * (d + r + 15)) ∧
      ∀ (g : (Fin d → ℝ) → ℝ) (v : Fin d → ℝ), ∃ F : (Fin d → ℝ) → Fin 1 → ℝ, IsReLUNetwork ws F ∧
        ∀ x, F x 0 = ∑ n ∈ range r, ∑ j : Fin n → Fin d, cellCoeff s g v j *
          approxProdL k (d + n) fun i => cellInput s v x (cellWord j i) := by
  obtain ⟨ws, G, hG, hlen, hsum, h⟩ := exists_isReLUNetwork_approxProdL_comp k (d + r - 1)
    (τ := (n : Fin r) × (Fin n → Fin d)) (q := fun t => d + t.1) (fun t => by omega)
    fun t => cellWord t.2
  refine ⟨Fintype.card (Fin d × Fin 5) :: ws, by simp [hlen, Nat.sub_sub], ?_, fun g v => ?_⟩
  · have hc : Fintype.card ((n : Fin r) × (Fin n → Fin d)) = ∑ n ∈ range r, d ^ n := by
      simp [Fintype.card_sigma, Fin.sum_univ_eq_sum_range fun n => d ^ n]
    rw [List.sum_cons, mul_add, hsum, hc]
    obtain h0 | h0 := Nat.eq_zero_or_pos (d + r)
    · obtain ⟨rfl, rfl⟩ : d = 0 ∧ r = 0 := by omega
      simp
    · rw [show d + r - 1 - 1 = d + r - 2 by omega, show d + r - 1 + 16 = d + r + 15 by omega]
      simp
      ring
  have hA (p : Fin d × Fin 5) : IsAffineFunctional fun x : Fin d → ℝ =>
      ![1, 1, 1, 1 / 2, 1 / 2] p.2 * (s * (x p.1 - v p.1)) + ![1, 0, -1, 1 / 2, -1 / 2] p.2 :=
    ((((IsAffineFunctional.apply _).sub (.const _)).const_mul _).const_mul _).add (.const _)
  have hB (p : Fin d ⊕ Fin d) : IsAffineFunctional fun y : Fin d × Fin 5 → ℝ =>
      Sum.elim (fun j => y (j, 0) - 2 * y (j, 1) + y (j, 2)) (fun j => y (j, 3) - y (j, 4)) p := by
    rcases p with j | j
    · exact ((IsAffineFunctional.apply _).sub ((IsAffineFunctional.apply _).const_mul _)).add
        (.apply _)
    · exact (IsAffineFunctional.apply _).sub (.apply _)
  have key := (hG.comp (IsReLUNetwork.of_layer hA hB)).affine_comp
    (A := fun (z : (n : Fin r) × (Fin n → Fin d) → ℝ) (_ : Fin 1) =>
      ∑ t, cellCoeff s g v t.2 * z t) fun _ =>
    .sum fun t _ => (IsAffineFunctional.apply t).const_mul _
  refine ⟨_, key, fun x => ?_⟩
  have e : (fun p => Sum.elim (fun j => NeuralNetwork.relu (![1, 1, 1, 1 / 2, 1 / 2] (0 : Fin 5) *
      (s * (x j - v j)) + ![1, 0, -1, 1 / 2, -1 / 2] (0 : Fin 5)) - 2 * NeuralNetwork.relu
      (![1, 1, 1, 1 / 2, 1 / 2] (1 : Fin 5) * (s * (x j - v j)) + ![1, 0, -1, 1 / 2, -1 / 2]
      (1 : Fin 5)) + NeuralNetwork.relu (![1, 1, 1, 1 / 2, 1 / 2] (2 : Fin 5) * (s * (x j - v j)) +
      ![1, 0, -1, 1 / 2, -1 / 2] (2 : Fin 5))) (fun j => NeuralNetwork.relu
      (![1, 1, 1, 1 / 2, 1 / 2] (3 : Fin 5) * (s * (x j - v j)) + ![1, 0, -1, 1 / 2, -1 / 2]
      (3 : Fin 5)) - NeuralNetwork.relu (![1, 1, 1, 1 / 2, 1 / 2] (4 : Fin 5) * (s * (x j - v j)) +
      ![1, 0, -1, 1 / 2, -1 / 2] (4 : Fin 5))) p) = cellInput s v x := by
    ext p
    rcases p with j | j
    · simp [cellInput_def, univariateBump_def, sub_eq_add_neg]
    · simp only [Sum.elim_inr, cellInput_def]
      congr 2 <;> simp <;> ring
  simp only [e, h _ (cellInput_mem_Icc s v x)]
  rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range fun n => ∑ j : Fin n → Fin d, cellCoeff s g v j *
    approxProdL k (d + n) fun i => cellInput s v x (cellWord j i)]

/-- **Theorem 5.4** (Yarotsky 2016), with explicit constants. For `g` in the Sobolev ball there is a
ReLU network with `(k + 1) (d + r - 2) + 1` hidden layers and
`(s + 1) ^ d (5 d + (1 + d + ⋯ + d ^ (r - 1)) (k + 1) (d + r - 2) (d + r + 15) / 2)` nodes whose
error on `[0, 1]ᵈ` is at most
`M (2 d) ^ r / (r! s ^ r) + 2 ^ d M (2 d + 1) ^ r (d + r) 4 ^ (-k)`. -/
theorem sobolevBallApprox (k : ℕ) {d r s : ℕ} (hs : 0 < s) {M : ℝ} {g : (Fin d → ℝ) → ℝ}
    (hg : g ∈ SobolevBall d r M) :
    ∃ N : NeuralNetwork.MLP NeuralNetwork.relu d 1,
      N.hiddenWidths.length = (k + 1) * (d + r - 2) + 1 ∧
      2 * N.hiddenWidths.sum = (s + 1) ^ d *
        (10 * d + (∑ n ∈ range r, d ^ n) * ((k + 1) * (d + r - 2) * (d + r + 15))) ∧
      ∀ x : Fin d → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) →
        |N.eval x 0 - g x| ≤ M * (2 * d) ^ r / (r.factorial * s ^ r) +
          2 ^ d * (M * (2 * d + 1) ^ r * ((d + r) * 4 ^ (-(k : ℤ)))) := by
  obtain ⟨ws, hlen, hsum, h⟩ := exists_isReLUNetwork_cell k d r s
  choose F hF hFx using h g
  have key := (IsReLUNetwork.pi fun v : uniformGrid d s => hF v).affine_comp
    (A := fun z (_ : Fin 1) => ∑ v, z (v, 0)) fun _ => .sum fun v _ => .apply _
  obtain ⟨N, hN, hNe⟩ := isReLUNetwork_iff.1 key
  refine ⟨N, by simp [hN, hlen], ?_, fun x hx => ?_⟩
  · rw [hN, sum_map_card_uniformGrid_mul hs, ← hsum]
    ring
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg.2 0 (Nat.zero_le _) Fin.elim0 0)
  obtain ⟨hone, U, hU, hcardU, hout⟩ := sum_prod_univariateBump hs hx
  have hsumU : ∑ v ∈ U, ∏ j, univariateBump s (x j - v j) = 1 := by
    rw [← hone]
    refine Finset.sum_subset hU fun v hv hvU => ?_
    obtain ⟨j, hj⟩ := hout v hv hvU
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  have hNx : N.eval x 0 = ∑ v ∈ U, F v x 0 := by
    rw [hNe]
    refine (Finset.sum_coe_sort (uniformGrid d s) fun v => F v x 0).trans ?_
    refine (Finset.sum_subset hU fun v hv hvU => ?_).symm
    obtain ⟨j, hj⟩ := hout v hv hvU
    rw [hFx]
    refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun w _ => ?_
    rw [approxProdL_zero_of_zero k _ _ (fun i => cellInput_mem_Icc s v x _) (Fin.castAdd n j)
      (by simpa [cellWord_def, cellInput_def] using hj), mul_zero]
  have hg1 : g x = ∑ v ∈ U, (∏ j, univariateBump s (x j - v j)) * g x := by
    rw [← Finset.sum_mul, hsumU, one_mul]
  rw [hNx, hg1, ← Finset.sum_sub_distrib]
  simp only [hFx]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun v _ =>
    abs_sum_cellCoeff_mul_sub_le k hs hg v x).trans ?_)
  have hsplit (A B : ℝ) :
      ∑ v ∈ U, (A + (∏ j, univariateBump s (x j - v j)) * B) = B + #U * A := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsumU]
    simp [add_comm]
  rw [hsplit]
  gcongr
  exact_mod_cast hcardU

/-- The choice of the parameters in `sobolevBallApprox_optimalSize`: for given constants `A` and `B`
there are `s` of order `ε ^ (-1 / r)` and `k` of order `log (1 / ε)` with
`A / s ^ r + B 4 ^ (-k) ≤ ε`. -/
private lemma exists_grid_and_depth {r : ℕ} (hr : 0 < r) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ s k : ℕ, 0 < s ∧
      (s + 1 : ℝ) ≤ C * (1 / ε) ^ (1 / (r : ℝ)) ∧ (k + 1 : ℝ) ≤ C * Real.log (1 / ε) ∧
        A / s ^ r + B * 4 ^ (-(k : ℤ)) ≤ ε := by
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log (2 * (1 + B)) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ Real.log_nonneg (by linarith)
  refine ⟨3 + 2 * A + 2 * (b + 2), by positivity, fun ε hε hε2 => ?_⟩
  have h2 : 2 ≤ 1 / ε := (le_div_iff₀ hε).2 (by linarith)
  have hL : 1 / 2 ≤ Real.log (1 / ε) :=
    (by linarith [Real.log_two_gt_d9] : 1 / 2 ≤ Real.log 2).trans (Real.log_le_log two_pos h2)
  obtain ⟨t, ht⟩ : ∃ t, t = (1 / ε) ^ (1 / (r : ℝ)) := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := ht ▸ Real.one_le_rpow (by linarith) (by positivity)
  have htr : t ^ r = 1 / ε := by
    rw [ht, one_div (r : ℝ), Real.rpow_inv_natCast_pow (by positivity) hr.ne']
  have hs := Nat.le_ceil ((1 + 2 * A) * t)
  have hs' := Nat.ceil_lt_add_one (by positivity : 0 ≤ (1 + 2 * A) * t)
  have hk := Nat.le_ceil (b + Real.log (1 / ε))
  have hk' := Nat.ceil_lt_add_one (by linarith : 0 ≤ b + Real.log (1 / ε))
  have hs0 : (0 : ℝ) < ⌈(1 + 2 * A) * t⌉₊ := lt_of_lt_of_le (by positivity) hs
  refine ⟨⌈(1 + 2 * A) * t⌉₊, ⌈b + Real.log (1 / ε)⌉₊, by exact_mod_cast hs0, ?_, by nlinarith, ?_⟩
  · rw [← ht]
    nlinarith
  have h1 : A / (⌈(1 + 2 * A) * t⌉₊ : ℝ) ^ r ≤ ε / 2 := by
    have h3 : 2 * A / ε ≤ (⌈(1 + 2 * A) * t⌉₊ : ℝ) ^ r := by
      calc 2 * A / ε ≤ (1 + 2 * A) ^ r * t ^ r := by
            rw [htr, div_eq_mul_one_div]
            gcongr
            exact (by linarith : 2 * A ≤ 1 + 2 * A).trans (le_self_pow₀ (by linarith) hr.ne')
        _ ≤ _ := by rw [← mul_pow]; gcongr
    rw [div_le_iff₀ (by positivity)]
    calc A = ε / 2 * (2 * A / ε) := by field_simp
      _ ≤ _ := by gcongr
  have h4 : 2 * (1 + B) / ε ≤ 4 ^ ⌈b + Real.log (1 / ε)⌉₊ := by
    calc 2 * (1 + B) / ε = Real.exp (b + Real.log (1 / ε)) := by
          rw [Real.exp_add, hb, Real.exp_log (by positivity), Real.exp_log (by positivity)]
          ring
      _ ≤ Real.exp 1 ^ ⌈b + Real.log (1 / ε)⌉₊ := by
          rw [← Real.exp_natCast_mul, mul_one]
          exact Real.exp_le_exp.2 hk
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
  have h5 : B * 4 ^ (-(⌈b + Real.log (1 / ε)⌉₊ : ℤ)) ≤ ε / 2 := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc B ≤ ε / 2 * (2 * (1 + B) / ε) := by field_simp; linarith
      _ ≤ _ := by gcongr
  linarith

/-- **The size for a given accuracy** (compare Theorem 5.3 of the notes, due to Yarotsky 2016).
There is a constant `C`, depending on `d`, `r` and `M`, such that each function of the Sobolev
ball is approximated on `[0, 1]ᵈ` with the error `ε ≤ 1 / 2` by a ReLU network with at most
`C log (1 / ε)` hidden layers and at most `C ε ^ (-d / r) log (1 / ε)` nodes. -/
theorem sobolevBallApprox_optimalSize (d : ℕ) {r : ℕ} (hr : 0 < r) (M : ℝ) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ g ∈ SobolevBall d r M,
      ∃ N : NeuralNetwork.MLP NeuralNetwork.relu d 1,
        (N.hiddenWidths.length : ℝ) ≤ C * Real.log (1 / ε) ∧
        (N.hiddenWidths.sum : ℝ) ≤ C * (1 / ε) ^ ((d : ℝ) / r) * Real.log (1 / ε) ∧
        ∀ x : Fin d → ℝ, (∀ j, x j ∈ Set.Icc (0 : ℝ) 1) → |N.eval x 0 - g x| ≤ ε := by
  obtain ⟨C, hC, h⟩ := exists_grid_and_depth hr
    (A := |M| * (2 * d) ^ r / r.factorial) (B := 2 ^ d * (|M| * (2 * d + 1) ^ r * (d + r)))
    (by positivity) (by positivity)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = (∑ n ∈ range r, d ^ n) * ((d + r - 2) * (d + r + 15)) := ⟨_, rfl⟩
  refine ⟨C * (d + r - 2 : ℕ) + 2 + C ^ d * (10 * d + Q * C), fun ε hε hε2 g hg => ?_⟩
  obtain ⟨s, k, hs, hsC, hkC, hsk⟩ := h ε hε hε2
  obtain ⟨N, hlen, hsum, hN⟩ := sobolevBallApprox k hs hg
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg.2 0 (Nat.zero_le _) Fin.elim0 0)
  have h2 : 2 ≤ 1 / ε := (le_div_iff₀ hε).2 (by linarith)
  have hL : 1 / 2 ≤ Real.log (1 / ε) :=
    (by linarith [Real.log_two_gt_d9] : 1 / 2 ≤ Real.log 2).trans (Real.log_le_log two_pos h2)
  refine ⟨N, ?_, ?_, fun x hx => (hN x hx).trans (le_of_eq_of_le ?_ hsk)⟩
  · rw [hlen]
    push_cast
    have h3 : (k + 1 : ℝ) * (d + r - 2 : ℕ) ≤ C * Real.log (1 / ε) * (d + r - 2 : ℕ) := by gcongr
    have h4 : 0 ≤ C ^ d * (10 * d + Q * C) * Real.log (1 / ε) := by positivity
    linarith
  · have h3 : (s + 1 : ℝ) ^ d ≤ C ^ d * (1 / ε) ^ ((d : ℝ) / r) := by
      calc (s + 1 : ℝ) ^ d ≤ (C * (1 / ε) ^ (1 / (r : ℝ))) ^ d := by gcongr
        _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast (by positivity), one_div_mul_eq_div]
    have hsum' : (N.hiddenWidths.sum : ℝ) = (s + 1) ^ d * (5 * d + Q * (k + 1) / 2) := by
      have := congrArg (Nat.cast (R := ℝ)) hsum
      rw [hQ]
      push_cast at this ⊢
      linear_combination this / 2
    calc (N.hiddenWidths.sum : ℝ) ≤ C ^ d * (1 / ε) ^ ((d : ℝ) / r) *
          (10 * d * Real.log (1 / ε) + Q * (C * Real.log (1 / ε))) := by
          rw [hsum']
          refine mul_le_mul h3 (add_le_add ?_ ?_) (by positivity) (by positivity)
          · linarith [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
          · rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
              Q.cast_nonneg
      _ = C ^ d * (10 * d + Q * C) * (1 / ε) ^ ((d : ℝ) / r) * Real.log (1 / ε) := by ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)
  · rw [abs_of_nonneg hM]
    field_simp

end Depth

end
