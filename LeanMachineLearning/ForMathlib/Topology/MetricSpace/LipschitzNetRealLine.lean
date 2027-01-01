/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import LeanMachineLearning.ForMathlib.Topology.MetricSpace.LipschitzEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# A finite net of bounded Lipschitz functions on the real line

The `1`-Lipschitz functions `f : ℝ → ℝ` with `|f| ≤ 1` are not totally bounded for the supremum
distance. They are approximated by finitely many of them with an error that grows with `|x|`: there
are at most `exp (15 / s ^ 2) / 2` such functions `g` so that every `f` satisfies
`|f x - g x| ≤ s + 2 s |x|` for one of them and all `x`. The functions `g` come from a net of the
Lipschitz functions on `[-1 / s, 1 / s]`.

## Main results

* `Real.exists_finset_lipschitzWith_abs_sub_le`.

## References

* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities*, Oxford University Press
  (2013), Exercise 5.34 (the
  net is not in the book).
-/

public section

open Metric BoundedContinuousFunction
open scoped NNReal

namespace Real

/-- The logarithm of the size of the net. -/
private theorem log_two_mul_le_of_le_mul_three_pow {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {N : ℕ}
    (hN0 : 0 < N) (hN : (N : ℝ) ≤ (4 / s + 1) * 3 ^ ⌈8 / s ^ 2⌉₊) :
    log (2 * N) ≤ 15 / s ^ 2 := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hs3 : 1 ≤ 1 / s ^ 2 := (one_le_div hs2).2 (pow_le_one₀ hs.le hs1)
  have hs4 : 1 / s ≤ 1 / s ^ 2 :=
    one_div_le_one_div_of_le hs2 (pow_le_of_le_one hs.le hs1 two_ne_zero)
  have hceil : ((⌈8 / s ^ 2⌉₊ : ℕ) : ℝ) ≤ 9 * (1 / s ^ 2) := by
    have h := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 / s ^ 2 by positivity)).le
    linarith [show 8 / s ^ 2 = 8 * (1 / s ^ 2) by ring]
  have hlog : log (4 / s + 1) ≤ 4 * (1 / s ^ 2) := by
    have h := log_le_sub_one_of_pos (show (0 : ℝ) < 4 / s + 1 by positivity)
    linarith [show 4 / s = 4 * (1 / s) by ring]
  have h3 : log 3 ≤ 1.1 := by linarith [log_three_lt_d9]
  have h4 : ⌈8 / s ^ 2⌉₊ * log 3 ≤ 9 * (1 / s ^ 2) * 1.1 := by gcongr
  calc log (2 * N) ≤ log (2 * ((4 / s + 1) * 3 ^ ⌈8 / s ^ 2⌉₊)) :=
        log_le_log (by positivity) (by gcongr)
    _ = log 2 + log (4 / s + 1) + ⌈8 / s ^ 2⌉₊ * log 3 := by
        rw [log_mul two_ne_zero (by positivity), log_mul (by positivity) (by positivity),
          log_pow, add_assoc]
    _ ≤ 15 * (1 / s ^ 2) := by linarith [log_two_lt_d9]
    _ = 15 / s ^ 2 := by ring

/-- A function that is close to `f + 1` on `[-1 / s, 1 / s]`, extended by constants, is close to
`f + 1` on the line up to an error that grows with `|x|`. -/
private theorem abs_sub_comp_projIcc_sub_one_le {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ}
    (hf : ∀ x, |f x| ≤ 1) {hab : -(1 / s) ≤ 1 / s}
    {c : Set.Icc (-(1 / s)) (1 / s) → ℝ}
    (hc : ∀ y, c y ∈ Set.Icc 0 2)
    (h : ∀ y : Set.Icc (-(1 / s)) (1 / s), dist (f (y : ℝ) + 1) (c y) ≤ s) (x : ℝ) :
    |f x - (c (Set.projIcc _ _ hab x) - 1)| ≤ s + 2 * s * |x| := by
  by_cases hx : |x| ≤ 1 / s
  · have h1 := h ⟨x, abs_le.1 hx⟩
    rw [Set.projIcc_of_mem hab (abs_le.1 hx), sub_sub_eq_add_sub, ← Real.dist_eq]
    linarith [mul_nonneg hs.le (abs_nonneg x)]
  · have h1 := (div_lt_iff₀ hs).1 (not_le.1 hx)
    have h2 := abs_le.1 (hf x)
    have h3 := hc (Set.projIcc _ _ hab x)
    have h4 : |f x - (c (Set.projIcc _ _ hab x) - 1)| ≤ 2 :=
      abs_le.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
    linarith

/-- **A finite net of bounded Lipschitz functions on the line:** for `0 < s ≤ 1` there are finitely
many `1`-Lipschitz functions `g` with `|g| ≤ 1`, whose number `N` satisfies
`log (2 N) ≤ 15 / s ^ 2`, so that each `1`-Lipschitz function `f` with `|f| ≤ 1` satisfies
`|f x - g x| ≤ s + 2 s |x|` for one of them and all `x`. -/
theorem exists_finset_lipschitzWith_abs_sub_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∃ C : Finset (ℝ → ℝ), (∀ g ∈ C, LipschitzWith 1 g ∧ ∀ x, |g x| ≤ 1) ∧
      log (2 * C.card) ≤ 15 / s ^ 2 ∧
      ∀ f : ℝ → ℝ, LipschitzWith 1 f → (∀ x, |f x| ≤ 1) →
        ∃ g ∈ C, ∀ x, |f x - g x| ≤ s + 2 * s * |x| := by
  classical
  obtain ⟨e, rfl⟩ : ∃ e : ℝ≥0, (e : ℝ) = s := ⟨⟨s, hs.le⟩, rfl⟩
  have he : 0 < e := NNReal.coe_pos.1 hs
  have hab : -(1 / (e : ℝ)) ≤ 1 / (e : ℝ) := by linarith [one_div_pos.2 hs]
  let I := Set.Icc (-(1 / (e : ℝ))) (1 / (e : ℝ))
  let A : Set (I →ᵇ ℝ) := {f | LipschitzWith 1 f ∧ ∀ x, f x ∈ Set.Icc 0 2}
  have hcov := coveringNumber_lipschitzWith_Icc_le (M := 2) (L := 1) hab
    (ε := e) he
  obtain ⟨D, hDA, hDf, hD, hcard⟩ := exists_set_encard_eq_coveringNumber
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcov)
  rw [← hcard, hDf.encard_eq_coe_toFinset_card, Nat.cast_le] at hcov
  let F (g : I →ᵇ ℝ) (x : ℝ) : ℝ := g (Set.projIcc _ _ hab x) - 1
  have hA0 : (0 : I →ᵇ ℝ) ∈ A := ⟨LipschitzWith.const' 0, fun x ↦ by simp⟩
  refine ⟨hDf.toFinset.image F, ?_, ?_, fun f hf hf1 ↦ ?_⟩
  · simp only [Finset.mem_image, Set.Finite.mem_toFinset, forall_exists_index, and_imp]
    rintro _ g hg rfl
    obtain ⟨h1, h2⟩ := hDA hg
    refine ⟨.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
    · simpa [F, Real.dist_eq] using (h1.comp (LipschitzWith.projIcc hab)).dist_le_mul x y
    · have := h2 (Set.projIcc _ _ hab x)
      exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  · obtain ⟨g, hg, -⟩ := hD hA0
    have hC := Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem F (hDf.mem_toFinset.2 hg)⟩
    refine log_two_mul_le_of_le_mul_three_pow hs hs1 hC
      ((Nat.cast_le.2 (Finset.card_image_le.trans hcov)).trans ?_)
    push_cast
    have e4 : 4 * (1 : ℝ) * (1 / (e : ℝ) - -(1 / (e : ℝ))) / (e : ℝ) = 8 / (e : ℝ) ^ 2 := by
      field_simp
      ring
    have e5 : ((⌊2 * 2 / (e : ℝ)⌋₊ : ℕ) : ℝ) ≤ 4 / (e : ℝ) :=
      (Nat.floor_le (by positivity)).trans_eq (by norm_num)
    simp only [e4]
    gcongr
  · let g : I →ᵇ ℝ := ofNormedAddCommGroup (fun x ↦ f x + 1)
      ((hf.continuous.comp continuous_subtypeVal).add_const 1) 2 fun x ↦ by
        have := abs_le.1 (hf1 x)
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [this.1, this.2]
    have hg : g ∈ A := by
      refine ⟨.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ?_⟩
      · simpa [g, Real.dist_eq, Subtype.dist_eq] using hf.dist_le_mul x y
      · have := abs_le.1 (hf1 x)
        constructor <;> simp only [g, coe_ofNormedAddCommGroup] <;> linarith [this.1, this.2]
    obtain ⟨c, hc, hgc⟩ := hD hg
    have hdist : dist g c ≤ (e : ℝ) := by
      have : nnDist g c ≤ e := by exact_mod_cast edist_le_coe.1 hgc
      exact_mod_cast this
    refine ⟨F c, Finset.mem_image_of_mem F (hDf.mem_toFinset.2 hc), fun x ↦ ?_⟩
    exact abs_sub_comp_projIcc_sub_one_le hs hf1 (hDA hc).2
      (fun y ↦ (dist_coe_le_dist (f := g) (g := c) y).trans hdist) x

end Real
