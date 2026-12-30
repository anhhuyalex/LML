/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Combinatorics.FatShattering
import LeanMachineLearning.ForMathlib.Data.Finset.MaximalPairwise
import TauCeti.MeasureTheory.Function.LpSeminorm.Const
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Covering numbers in the supremum norm and combinatorial dimension

For a function on a finite set with `n` points, the supremum norm and the norm of `L^p` for the
uniform probability measure agree up to the factor `e` as soon as `p ≥ log n`. The bounds for the
covering numbers of a class of functions in `L^p` in terms of its combinatorial dimension grow with
`p`, and `p = log n` turns them into bounds for the supremum norm: the logarithm of the covering
number is at most of the order `d (log n)²`, where `d` is the dimension.

Splitting with other weights replaces `(log n)²` by `(log n) ^ (1 + 1 / m)`, for a constant which
grows linearly in `m`.

## Main results

* `MeasureTheory.enorm_le_exp_one_mul_eLpNorm_uniformOn`: the comparison of the norms.
* `FunctionClass.log_card_le_of_forall_exists_le_abs_sub`: classes that are separated in the
  supremum norm.
* `FunctionClass.exists_finset_cover_forall_abs_sub_lt`: covers in the supremum norm.

## References

* R. van Handel, *Probability in High Dimension*, version of December 2016, Problem 7.16(a)–(d).
* M. Rudelson and R. Vershynin, *Combinatorics of random processes and sections of convex bodies*,
  Annals of Mathematics 164 (2006), 603–648.
-/

public section

open Finset MeasureTheory Real
open scoped ENNReal

namespace MeasureTheory

variable {X E : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [SeminormedAddCommGroup E]
  {p : ℝ≥0∞}

/-- The mass of a point for the uniform probability measure. -/
private lemma uniformOn_univ_singleton_eq_ofReal [Fintype X] (x : X) :
    ProbabilityTheory.uniformOn (Set.univ : Set X) {x} =
      ENNReal.ofReal (Fintype.card X : ℝ)⁻¹ := by
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  simp only [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, one_div,
    ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast]

/-- **The supremum norm and the norm of `L^p`, `p ≥ log n`, on `n` points:** for the uniform
probability measure, `‖f x‖ ≤ e ‖f‖_p` for every `x`. -/
theorem enorm_le_exp_one_mul_eLpNorm_uniformOn [Fintype X] (f : X → E) (hp : p ≠ 0) (hp' : p ≠ ∞)
    (hpX : log (Fintype.card X) ≤ p.toReal) (x : X) :
    ‖f x‖ₑ ≤ ENNReal.ofReal (exp 1) * eLpNorm f p (ProbabilityTheory.uniformOn Set.univ) := by
  have h0 := ENNReal.toReal_pos hp hp'
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
  have h1 := enorm_mul_measure_singleton_rpow_le_eLpNorm
    (μ := ProbabilityTheory.uniformOn Set.univ) hp hp' f x
  have h2 : 1 ≤ ENNReal.ofReal (exp 1) *
      ProbabilityTheory.uniformOn (Set.univ : Set X) {x} ^ (1 / p.toReal) := by
    have h3 : (Fintype.card X : ℝ) ^ (1 / p.toReal) ≤ exp 1 := by
      rw [rpow_def_of_pos hn, exp_le_exp, mul_one_div]
      exact (div_le_one h0).2 hpX
    rw [uniformOn_univ_singleton_eq_ofReal, ENNReal.ofReal_rpow_of_pos (inv_pos.2 hn),
      ← ENNReal.ofReal_mul (exp_nonneg _), ENNReal.one_le_ofReal]
    rw [inv_rpow hn.le, ← div_eq_mul_inv]
    exact (one_le_div (by positivity)).2 h3
  calc ‖f x‖ₑ = 1 * ‖f x‖ₑ := (one_mul _).symm
    _ ≤ ENNReal.ofReal (exp 1) * _ ^ (1 / p.toReal) * ‖f x‖ₑ := by gcongr
    _ = ENNReal.ofReal (exp 1) * (‖f x‖ₑ * _ ^ (1 / p.toReal)) := by ring
    _ ≤ _ := by gcongr

end MeasureTheory

namespace FunctionClass

variable {X : Type*} [Fintype X] {a ε : ℝ} {d : ℕ}

/-- **Separation in the supremum norm and combinatorial dimension** ([van Handel],
Problem 7.16(b), (c) and (d)): let `G` be a finite class of functions on a set of `n` points, with
values in `[-a, a]`, such that any two functions differ by at least `17 (m + 1) e ε / 2` at some
point, where `s ≥ 2` and `log n ≤ s ^ m`, `m ≥ 1`. If every set that is `ε`-shattered has at most
`d ≤ n` points, then `log #G ≤ 2 d s log (4 e² a n / (ε d))`. For `m = 1` and `s = max(2, log n)`
the bound has order `log² n`, and for `s = max(2, (log n) ^ (1 / m))` it has order
`log ^ (1 + 1 / m) n`. -/
theorem log_card_le_of_forall_exists_le_abs_sub {G : Finset (X → ℝ)} {s : ℝ} {m : ℕ} (hs : 2 ≤ s)
    (hm : m ≠ 0) (hsX : log (Fintype.card X) ≤ s ^ m) (hε : 0 < ε) (hεa : ε ≤ a)
    (hdX : d ≤ Fintype.card X) (hbound : ∀ f ∈ G, ∀ x, |f x| ≤ a)
    (hsep : ∀ f ∈ G, ∀ g ∈ G, f ≠ g → ∃ x, 17 / 2 * ((m + 1) * (exp 1 * ε)) ≤ |f x - g x|)
    (hd : ∀ I : Finset X, Shatters (G : Set (X → ℝ)) ε I → #I ≤ d) :
    log #G ≤ 2 * d * s * log (4 * exp 1 ^ 2 * a * Fintype.card X / (ε * d)) := by
  set n := Fintype.card X with hn
  set p := s ^ m with hp
  set B := 4 * exp 1 ^ 2 * a * n / (ε * d) with hB
  have hs0 : 0 < s := by linarith
  have hp2 : 2 ≤ p := hs.trans (le_self_pow₀ (by linarith) hm)
  have ha : 0 < a := hε.trans_le hεa
  have hlog : 0 ≤ d * log B := by
    rcases d.eq_zero_or_pos with rfl | hd0
    · simp
    refine mul_nonneg d.cast_nonneg (log_nonneg ((one_le_div (by positivity)).2 ?_))
    have h1 : (d : ℝ) ≤ n := by exact_mod_cast hdX
    have h2 : 1 ≤ 4 * exp 1 ^ 2 := by nlinarith only [one_le_exp zero_le_one]
    calc ε * d ≤ a * n := by gcongr
      _ ≤ 4 * exp 1 ^ 2 * (a * n) := le_mul_of_one_le_left (by positivity) h2
      _ = _ := by ring
  rcases Nat.lt_or_ge 1 #G with hG | hG
  swap
  · refine (log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast hG)).trans ?_
    linarith only [mul_nonneg hs0.le hlog]
  obtain ⟨f, hf, g, hg, hfg⟩ := one_lt_card.1 hG
  have : Nonempty X := ⟨(hsep f hf g hg hfg).choose⟩
  let _ : MeasurableSpace X := ⊤
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have h1 := card_rpow_le_of_separated_of_sum_abs_le hs hp2 le_rfl hε hεa hdX
    (μ := ProbabilityTheory.uniformOn Set.univ) (fun f hf ↦ ?_) (fun f hf g hg hfg ↦ ?_) hd
  · have h2 := log_le_log (rpow_pos_of_pos (by exact_mod_cast one_pos.trans hG) _) h1
    rw [log_rpow (by exact_mod_cast one_pos.trans hG), log_pow, inv_mul_le_iff₀ hs0] at h2
    refine h2.trans_eq ?_
    push_cast
    ring
  · refine (sum_le_card_nsmul _ _ a fun x _ ↦ hbound f hf x).trans_eq ?_
    rw [card_univ, nsmul_eq_mul, mul_comm]
  · obtain ⟨x, hx⟩ := hsep f hf g hg hfg
    refine le_trans ?_ (setLIntegral_le_lintegral {x} _)
    rw [lintegral_singleton, uniformOn_univ_singleton_eq_ofReal,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((le_mul_inv_iff₀ hn0).2 ?_)
    have h2 : (n : ℝ) ≤ exp 1 ^ p := by
      rw [← exp_mul, one_mul]
      exact (log_le_iff_le_exp hn0).1 hsX
    calc (17 / 2 * ((m + 1) * ε)) ^ p * n ≤ (17 / 2 * ((m + 1) * ε)) ^ p * exp 1 ^ p := by gcongr
      _ = (17 / 2 * ((m + 1) * (exp 1 * ε))) ^ p := by
        rw [← mul_rpow (by positivity) (by positivity)]
        ring_nf
      _ ≤ _ := by gcongr

/-- **Covering numbers in the supremum norm** ([van Handel], Problem 7.16(b) and (d)): a class of
functions on `n` points with values in `[-a, a]`, whose `ε`-shattered sets have at most `d ≤ n`
points, has a finite net `G` of radius `17 (m + 1) e ε / 2` in the supremum norm with
`log #G ≤ 2 d s log (4 e² a n / (ε d))`, whenever `s ≥ 2`, `m ≥ 1` and `log n ≤ s ^ m`. -/
theorem exists_finset_cover_forall_abs_sub_lt {F : Set (X → ℝ)} {s : ℝ} {m : ℕ} (hs : 2 ≤ s)
    (hm : m ≠ 0) (hsX : log (Fintype.card X) ≤ s ^ m) (hε : 0 < ε) (hεa : ε ≤ a)
    (hdX : d ≤ Fintype.card X) (hbound : ∀ f ∈ F, ∀ x, |f x| ≤ a)
    (hd : ∀ I : Finset X, Shatters F ε I → #I ≤ d) :
    ∃ G : Finset (X → ℝ), (G : Set (X → ℝ)) ⊆ F ∧
      log #G ≤ 2 * d * s * log (4 * exp 1 ^ 2 * a * Fintype.card X / (ε * d)) ∧
      ∀ f ∈ F, ∃ g ∈ G, ∀ x, |f x - g x| < 17 / 2 * ((m + 1) * (exp 1 * ε)) := by
  obtain ⟨G, hGF, hcard, hcov⟩ := exists_finset_cover_of_log_card_le (F := F)
    (R := fun f g ↦ ∃ x, 17 / 2 * ((m + 1) * (exp 1 * ε)) ≤ |f x - g x|)
    (fun f g ⟨x, hx⟩ ↦ ⟨x, by rwa [abs_sub_comm]⟩)
    (fun f ⟨x, hx⟩ ↦ by
      rw [sub_self, abs_zero] at hx
      exact absurd hx (not_le.2 (by positivity)))
    fun G hGF hG ↦ log_card_le_of_forall_exists_le_abs_sub hs hm hsX hε hεa hdX
      (fun f hf ↦ hbound f (hGF hf)) (fun f hf g hg h ↦ hG hf hg h) fun I hI ↦ hd I (hI.mono hGF)
  exact ⟨G, hGF, hcard, fun f hf ↦ (hcov f hf).imp fun g hg ↦ ⟨hg.1, by simpa using hg.2⟩⟩

end FunctionClass
