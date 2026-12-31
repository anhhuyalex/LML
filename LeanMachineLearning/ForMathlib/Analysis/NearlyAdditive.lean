/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Volume averages of nearly additive functions of a box

Let `f n` be a quantity attached to the box with side lengths `n : ι → ℕ`, for a finite set `ι` of
directions, such that cutting the box across the direction `i` into two boxes changes `f` by at
most `c i` times the area `∏ j ≠ i, n j` of the cut. Then `f n / ∏ i, n i` converges as all the
sides tend to infinity. This is the multidimensional form of Fekete's lemma used for the
existence of thermodynamic limits.

## Main results

* `exists_tendsto_inv_prod_smul_of_norm_update_add_sub_le`: convergence of the volume average.
* `exists_tendsto_div_pow_of_pow_mul_le`: the one sided version for cubes, when `k ^ d` copies of
  a cube fit into every cube of `k` times the side.

## References

* S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press
  (2017), Theorem 3.6 (the existence of the pressure, the case that motivates this lemma).
-/

public section

open Filter Finset
open scoped Topology

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : (ι → ℕ) → E} {c : ι → ℝ}

omit [NormedSpace ℝ E] in
/-- Stacking `k` boxes along one direction multiplies `f` by `k`, up to the area of the `k - 1`
cuts. -/
private lemma norm_update_mul_sub_nsmul_le
    (hf : ∀ (n : ι → ℕ) (i : ι) (a b : ℕ), (∀ j, 0 < n j) → 0 < a → 0 < b →
      ‖f (Function.update n i (a + b)) - f (Function.update n i a) - f (Function.update n i b)‖ ≤
        c i * ∏ j ∈ univ.erase i, (n j : ℝ))
    {n : ι → ℕ} (hn : ∀ j, 0 < n j) (i : ι) {k : ℕ} (hk : 1 ≤ k) :
    ‖f (Function.update n i (k * n i)) - k • f n‖ ≤
      (k - 1) * (c i * ∏ j ∈ univ.erase i, (n j : ℝ)) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h := hf n i (k * n i) (n i) hn (Nat.mul_pos hk (hn i)) (hn i)
    rw [Function.update_eq_self, show k * n i + n i = (k + 1) * n i by ring] at h
    have hsplit : f (Function.update n i ((k + 1) * n i)) - (k + 1) • f n =
        (f (Function.update n i ((k + 1) * n i)) - f (Function.update n i (k * n i)) - f n) +
          (f (Function.update n i (k * n i)) - k • f n) := by
      rw [succ_nsmul]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add h ih).trans_eq ?_)
    push_cast
    ring

/-- Dilating a box by integer factors changes the volume average by at most `∑ i, c i / n i`. -/
private lemma norm_inv_prod_smul_mul_sub_le
    (hf : ∀ (n : ι → ℕ) (i : ι) (a b : ℕ), (∀ j, 0 < n j) → 0 < a → 0 < b →
      ‖f (Function.update n i (a + b)) - f (Function.update n i a) - f (Function.update n i b)‖ ≤
        c i * ∏ j ∈ univ.erase i, (n j : ℝ))
    {n k : ι → ℕ} (hn : ∀ j, 0 < n j) (hk : ∀ j, 0 < k j) :
    ‖(∏ i, ((k * n) i : ℝ))⁻¹ • f (k * n) - (∏ i, (n i : ℝ))⁻¹ • f n‖ ≤
      ∑ i, c i / n i := by
  set g : (ι → ℕ) → E := fun m ↦ (∏ i, (m i : ℝ))⁻¹ • f m with hg
  -- dilate one direction at a time
  have key : ∀ s : Finset ι, ‖g (s.piecewise (k * n) n) - g n‖ ≤ ∑ i ∈ s, c i / n i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      set m := s.piecewise (k * n) n with hm
      have hmpos : ∀ j, 0 < m j := fun j ↦ by
        by_cases hj : j ∈ s
        · simpa [hm, hj] using Nat.mul_pos (hk j) (hn j)
        · simpa [hm, hj] using hn j
      have hmi : m i = n i := by simp [hm, his]
      have hstep : (insert i s).piecewise (k * n) n = Function.update m i (k i * m i) := by
        rw [Finset.piecewise_insert, ← hm, hmi, Pi.mul_apply]
      have hstack := norm_update_mul_sub_nsmul_le hf hmpos i (hk i)
      set P := ∏ j ∈ univ.erase i, (m j : ℝ) with hP
      have hPpos : 0 < P := prod_pos fun j _ ↦ Nat.cast_pos.2 (hmpos j)
      have hvol : ∏ j, (m j : ℝ) = m i * P := (mul_prod_erase _ _ (mem_univ i)).symm
      have hvol' : ∏ j, (Function.update m i (k i * m i) j : ℝ) = k i * (m i * P) := by
        rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self, Nat.cast_mul, mul_assoc]
        refine congrArg _ (congrArg _ (prod_congr rfl fun j hj ↦ ?_))
        rw [Function.update_of_ne (ne_of_mem_erase hj)]
      have hci : 0 ≤ c i := nonneg_of_mul_nonneg_left
        ((norm_nonneg _).trans (hf m i 1 1 hmpos one_pos one_pos)) hPpos
      have hki : (0 : ℝ) < k i := Nat.cast_pos.2 (hk i)
      have hmi0 : (0 : ℝ) < m i := Nat.cast_pos.2 (hmpos i)
      have hone : ‖g (Function.update m i (k i * m i)) - g m‖ ≤ c i / n i := by
        have hdiff : g (Function.update m i (k i * m i)) - g m =
            (k i * (m i * P) : ℝ)⁻¹ • (f (Function.update m i (k i * m i)) - k i • f m) := by
          simp only [hg, hvol, hvol', smul_sub, ← Nat.cast_smul_eq_nsmul ℝ (k i), smul_smul]
          congr 2
          field_simp
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), ← hmi,
          inv_mul_le_iff₀ (by positivity)]
        refine hstack.trans ?_
        have : (k i : ℝ) * (m i * P) * (c i / m i) = k i * (c i * P) := by field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [hstep, sum_insert his]
      calc ‖g (Function.update m i (k i * m i)) - g n‖
          ≤ ‖g (Function.update m i (k i * m i)) - g m‖ + ‖g m - g n‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ c i / n i + ∑ i ∈ s, c i / n i := add_le_add hone ih
  simpa [hg] using key univ

/-- **Fekete's lemma for boxes.** If cutting a box across the direction `i` changes `f` by at most
`c i` times the area of the cut, then the volume average of `f` converges as all the sides of the
box tend to infinity. -/
theorem exists_tendsto_inv_prod_smul_of_norm_update_add_sub_le [CompleteSpace E]
    (hf : ∀ (n : ι → ℕ) (i : ι) (a b : ℕ), (∀ j, 0 < n j) → 0 < a → 0 < b →
      ‖f (Function.update n i (a + b)) - f (Function.update n i a) - f (Function.update n i b)‖ ≤
        c i * ∏ j ∈ univ.erase i, (n j : ℝ)) :
    ∃ L, Tendsto (fun n : ι → ℕ ↦ (∏ i, (n i : ℝ))⁻¹ • f n) atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
  have hsmall : Tendsto (fun K : ℕ ↦ ∑ i, c i / (K : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ ↦
      (tendsto_const_nhds (x := c i)).div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨K, hKε, hK0⟩ :=
    ((hsmall.eventually_lt_const (half_pos hε)).and (eventually_gt_atTop 0)).exists
  refine ⟨fun _ ↦ K, fun m hm n hn ↦ ?_⟩
  have hpos : ∀ a : ι → ℕ, (fun _ ↦ K) ≤ a → ∀ j, 0 < a j := fun a ha j ↦ hK0.trans_le (ha j)
  have hbound : ∀ a b : ι → ℕ, (fun _ ↦ K) ≤ a → (∀ j, 0 < b j) →
      ‖(∏ i, ((b * a) i : ℝ))⁻¹ • f (b * a) - (∏ i, (a i : ℝ))⁻¹ • f a‖ < ε / 2 := by
    intro a b ha hb
    refine (norm_inv_prod_smul_mul_sub_le hf (hpos a ha) hb).trans_lt (lt_of_le_of_lt ?_ hKε)
    refine sum_le_sum fun i _ ↦ ?_
    have hci : 0 ≤ c i := nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hf a i 1 1 (hpos a ha) one_pos one_pos))
      (prod_pos fun j _ ↦ Nat.cast_pos.2 (hpos a ha j))
    exact div_le_div_of_nonneg_left hci (Nat.cast_pos.2 hK0) (Nat.cast_le.2 (ha i))
  have h1 := hbound m n hm (hpos n hn)
  have h2 := hbound n m hn (hpos m hm)
  rw [mul_comm n m] at h1
  rw [dist_eq_norm]
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _
        ((∏ i, ((m * n) i : ℝ))⁻¹ • f (m * n)) _
    _ < ε / 2 + ε / 2 := add_lt_add (by rwa [norm_sub_rev]) h2
    _ = ε := add_halves ε

/-- **Fekete's lemma for cubes, one sided.** Let `a n ≥ 0` belong to the cube of side `n` in
dimension `d`, let `k ^ d * a n ≤ a N` whenever `k * n ≤ N`, and let `a n / n ^ d` be bounded.
Then `a n / n ^ d` converges. -/
theorem exists_tendsto_div_pow_of_pow_mul_le {a : ℕ → ℝ} {d : ℕ} {C : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hC : ∀ n, 0 < n → a n / (n : ℝ) ^ d ≤ C)
    (hsuper : ∀ n k N : ℕ, 0 < n → k * n ≤ N → (k : ℝ) ^ d * a n ≤ a N) :
    ∃ L, Tendsto (fun n : ℕ ↦ a n / (n : ℝ) ^ d) atTop (𝓝 L) := by
  set S := Set.range fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℝ) ^ d with hS
  have hbdd : BddAbove S := ⟨C, by rintro _ ⟨n, rfl⟩; exact hC _ n.succ_pos⟩
  have hle (n : ℕ) (hn : 0 < n) : a n / (n : ℝ) ^ d ≤ sSup S := by
    refine le_csSup hbdd ⟨n - 1, ?_⟩
    simp only [Nat.sub_add_cancel hn]
  refine ⟨sSup S, tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩⟩
  swap
  · filter_upwards [eventually_gt_atTop 0] with n hn using (hle n hn).trans_lt hb
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hb
  set n₀ := m + 1
  have hn₀ : (0 : ℝ) < n₀ := Nat.cast_pos.2 m.succ_pos
  have hlim : Tendsto (fun N : ℕ ↦ (1 - (n₀ : ℝ) / N) ^ d * (a n₀ / (n₀ : ℝ) ^ d)) atTop
      (𝓝 (a n₀ / (n₀ : ℝ) ^ d)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (n₀ : ℝ))).div_atTop tendsto_natCast_atTop_atTop)).pow d
    simpa using h.mul_const (a n₀ / (n₀ : ℝ) ^ d)
  filter_upwards [hlim.eventually_const_lt hm, eventually_ge_atTop n₀] with N hN hNn
  have hN0 : (0 : ℝ) < N := hn₀.trans_le (Nat.cast_le.2 hNn)
  refine hN.trans_le ?_
  set k := N / n₀
  have hk : (N : ℝ) - n₀ ≤ k * n₀ := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (Nat.lt_div_mul_add (a := N) (b := n₀) m.succ_pos).le
  have hfrac : 1 - (n₀ : ℝ) / N ≤ k * n₀ / N := by
    rw [one_sub_div hN0.ne']
    exact div_le_div_of_nonneg_right hk hN0.le
  have h0 : 0 ≤ 1 - (n₀ : ℝ) / N := sub_nonneg.2 ((div_le_one hN0).2 (Nat.cast_le.2 hNn))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hfrac d)
    (div_nonneg (ha _) (by positivity))).trans ?_
  rw [div_pow, mul_pow, show (k : ℝ) ^ d * (n₀ : ℝ) ^ d / (N : ℝ) ^ d * (a n₀ / (n₀ : ℝ) ^ d) =
    (k : ℝ) ^ d * a n₀ / (N : ℝ) ^ d by field_simp]
  exact div_le_div_of_nonneg_right (hsuper n₀ k N m.succ_pos (Nat.div_mul_le_self N n₀))
    (by positivity)
