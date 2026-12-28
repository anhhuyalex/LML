/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FieldFunctionalConcavity
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Hyperbolic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.Tanh
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables

/-!
# The growth of the field functional

The field functional `ℓ(h)` of the Ising perceptron tends to `-∞` linearly when the path `h` grows
and its partition is fixed. The leading term is `-½ ∫ h`, and the error is of the order `√h`. So,
for a path `q < 1` and a fixed partition, `ℓ(h) + ½ ∫ h q` is small if `h` is large.

## Main results

* `ProbabilityTheory.logMeanExp_abs_add_mul_gaussianReal_le`: one step of the recursion for `|x|`.
* `SpinGlasses.parisiRecursion_abs_le`: the recursion for `|x|`.
* `SpinGlasses.isingFieldFunctional_le_sqrt_mul_add_sub`: the bound for `ℓ(h)`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Lemma 5.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Asymptotics

/-- The absolute value has linear growth. -/
private theorem isBigO_abs_one_add_abs : (fun x : ℝ => |x|) =O[⊤] fun x => 1 + |x| :=
  isBigO_top.2 ⟨1, fun x => by simp [abs_of_nonneg (add_nonneg zero_le_one (abs_nonneg x))]⟩

/-- **One step of the Gaussian recursion for the absolute value:**
`t⁻¹ log 𝔼 exp (t |x + δ y|) ≤ |x| + t δ² / 2 + log 2 / t` for `t > 0`. -/
theorem ProbabilityTheory.logMeanExp_abs_add_mul_gaussianReal_le {t : ℝ} (ht : 0 < t) (x δ : ℝ) :
    logMeanExp (fun y => |x + δ * y|) (gaussianReal 0 1) t ≤
      |x| + (t * δ ^ 2 / 2 + Real.log 2 / t) := by
  have hcosh := logMeanExp_log_cosh_gaussianReal (t * x) (t * δ)
  simp only [logMeanExp_one, Real.exp_log (Real.cosh_pos _)] at hcosh
  have hexp : Integrable (fun y => Real.exp (t * |x + δ * y|)) (gaussianReal 0 1) :=
    integrable_exp_mul_comp_gaussianReal_of_isBigO (by fun_prop) isBigO_abs_one_add_abs t x δ
  have harg : ∀ y, |t * x + t * δ * y| = t * |x + δ * y| := fun y => by
    rw [mul_assoc, ← mul_add, abs_mul, abs_of_pos ht]
  have hi : Integrable (fun y => Real.cosh (t * x + t * δ * y)) (gaussianReal 0 1) :=
    hexp.mono' (by fun_prop) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), ← harg]
      exact Real.cosh_le_exp_abs _)
  have hle : ∀ y, Real.exp (t * |x + δ * y|) ≤ 2 * Real.cosh (t * x + t * δ * y) := fun y => by
    rw [← harg, ← Real.le_log_iff_exp_le (by positivity)]
    exact Real.abs_le_log_two_mul_cosh _
  have hlog : Real.log (∫ y, Real.exp (t * |x + δ * y|) ∂gaussianReal 0 1) ≤
      Real.log 2 + (t * |x| + (t * δ) ^ 2 / 2) := by
    refine (Real.log_le_log (integral_exp_pos hexp)
      (integral_mono hexp (hi.const_mul 2) hle)).trans ?_
    have hpos : 0 < ∫ y, Real.cosh (t * x + t * δ * y) ∂gaussianReal 0 1 := by
      have := (integral_exp_pos hexp).trans_le (integral_mono hexp (hi.const_mul 2) hle)
      rw [integral_const_mul] at this
      linarith
    rw [integral_const_mul, Real.log_mul two_ne_zero hpos.ne', hcosh]
    have := Real.log_cosh_le_abs (t * x)
    rw [abs_mul, abs_of_pos ht] at this
    linarith
  rw [logMeanExp_of_ne_zero ht.ne', inv_mul_le_iff₀ ht]
  refine hlog.trans_eq ?_
  field_simp
  ring

namespace SpinGlasses

variable {k r : ℕ} {ζ δ h : ℕ → ℝ}

/-- The recursion with positive weights for the terminal function `|x|` is at most `|x|` plus a
constant. -/
theorem parisiRecursion_abs_le : ∀ {r : ℕ} {ζ : ℕ → ℝ} (δ : ℕ → ℝ), (∀ p < r, 0 < ζ p) → ∀ x,
    parisiRecursion (fun x => |x|) r ζ δ x ≤
      |x| + ∑ p ∈ Finset.range r, (ζ p * δ p ^ 2 / 2 + Real.log 2 / ζ p)
  | 0, _, _, _, x => by simp [parisiRecursion_zero]
  | r + 1, ζ, δ, hζ, x => by
    have hm : Measurable fun x : ℝ => |x| := by fun_prop
    have hO := isBigO_abs_one_add_abs
    have hm' := measurable_parisiRecursion hm r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have hO' := isBigO_parisiRecursion hm hO r (fun p => ζ (p + 1)) fun p => δ (p + 1)
    have h0 := hζ 0 r.succ_pos
    have hne : ζ 0 = 0 → Integrable (fun y => |x + δ 0 * y|) (gaussianReal 0 1) :=
      fun h => absurd h h0.ne'
    obtain ⟨c, hc⟩ : ∃ c, c = ∑ p ∈ Finset.range r,
      (ζ (p + 1) * δ (p + 1) ^ 2 / 2 + Real.log 2 / ζ (p + 1)) := ⟨_, rfl⟩
    have hi := integrable_exp_mul_comp_gaussianReal_of_isBigO hm hO (ζ 0) x (δ 0)
    have hi' : Integrable (fun y => Real.exp (ζ 0 * (|x + δ 0 * y| + c))) (gaussianReal 0 1) := by
      simpa only [mul_add, Real.exp_add] using hi.mul_const (Real.exp (ζ 0 * c))
    calc parisiRecursion (fun x => |x|) (r + 1) ζ δ x
        ≤ logMeanExp (fun y => |x + δ 0 * y| + c) (gaussianReal 0 1) (ζ 0) :=
          logMeanExp_le_logMeanExp (fun h => absurd h h0.ne')
            (integrable_exp_mul_comp_gaussianReal_of_isBigO hm' hO' _ x _)
            (fun h => absurd h h0.ne') hi' (ae_of_all _ fun y => hc ▸
              parisiRecursion_abs_le (fun p => δ (p + 1)) (fun p hp => hζ _ (Nat.succ_lt_succ hp))
                (x + δ 0 * y))
      _ ≤ |x| + (ζ 0 * δ 0 ^ 2 / 2 + Real.log 2 / ζ 0) + c := by
          rw [logMeanExp_add_const hne hi]
          gcongr
          exact logMeanExp_abs_add_mul_gaussianReal_le h0 x (δ 0)
      _ = _ := by rw [Finset.sum_range_succ', hc]; ring

/-- **The field functional tends to `-∞` linearly** (Lemma 5.4 of the paper). For a step path `h`
with the positive weights `ζ 1 < … < ζ k = 1` and the first value `h 1`,
`ℓ(h) ≤ √(h 1) 𝔼|G| + ∑ log 2 / ζ p - ½ ∫₀¹ h`, where the sum is over `1 ≤ p < k`. -/
theorem isingFieldFunctional_le_sqrt_mul_add_sub (hh : IsStepPath k ζ h) :
    isingFieldFunctional k ζ h ≤ √(h 1) * ∫ y, |y| ∂gaussianReal 0 1 +
      ∑ p ∈ Finset.Ico 1 k, Real.log 2 / ζ p - (∫ u in (0 : ℝ)..1, stepPath k ζ h u) / 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := hh.one_le; omega⟩
  have hL := Real.lipschitzWith_log_cosh
  have hm : Measurable fun x : ℝ => |x| := by fun_prop
  have hO := isBigO_abs_one_add_abs
  have hpos : ∀ p < j, 0 < ζ (p + 1) := fun p hp => hh.weight_pos p.succ_pos (by omega)
  have hinc : ∀ p < j + 1, √(h (p + 1) - h p) ^ 2 = h (p + 1) - h p := fun p hp =>
    Real.sq_sqrt (sub_nonneg.2 (hh.value_le_succ hp))
  -- summation by parts
  have hint : ∫ u in (0 : ℝ)..1, stepPath (j + 1) ζ h u =
      h (j + 1) - ∑ p ∈ Finset.range j, ζ (p + 1) * (h (p + 2) - h (p + 1)) := by
    have h1 := hh.integral_eq_sum (fun i hi u hu => hh.stepPath_of_mem_Ico hi hu) (Nat.zero_le _)
    have h2 := Finset.sum_range_sub (fun p => ζ p * h p) (j + 1)
    have h3 := Finset.sum_range_succ' (fun p => ζ p * (h (p + 1) - h p)) j
    rw [hh.weight_zero, ← Finset.range_eq_Ico] at h1
    simp only [hh.weight_zero, hh.weight_last, zero_mul, one_mul, sub_zero, add_zero] at h2 h3
    rw [h1, ← h3, ← h2, eq_sub_iff_add_eq]
    refine Finset.sum_add_distrib.symm.trans ?_
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrec : parisiRecursion (fun x => Real.log (Real.cosh x)) (j + 1) ζ
      (fun p => √(h (p + 1) - h p)) 0 ≤ √(h 1) * ∫ y, |y| ∂gaussianReal 0 1 +
        ∑ p ∈ Finset.range j, (ζ (p + 1) * (h (p + 2) - h (p + 1)) / 2 +
          Real.log 2 / ζ (p + 1)) := by
    refine (parisiRecursion_le_parisiRecursion hL.continuous.measurable hL.isBigO_one_add_abs hm hO
      Real.log_cosh_le_abs _ (fun _ _ => le_rfl) 0).trans ?_
    have hi := integrable_comp_gaussianReal_of_isBigO hm hO 0 (√(h 1 - h 0))
    rw [parisiRecursion_succ, hh.weight_zero, logMeanExp_zero]
    refine (integral_mono (integrable_comp_gaussianReal_of_isBigO
      (measurable_parisiRecursion hm j _ _) (isBigO_parisiRecursion hm hO j _ _) 0 _)
      (hi.add (integrable_const _)) fun y =>
        parisiRecursion_abs_le (fun p => √(h (p + 1 + 1) - h (p + 1))) hpos _).trans_eq ?_
    rw [integral_add' hi (integrable_const _), hh.value_zero]
    simp only [zero_add, abs_mul, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    refine congrArg _ (Finset.sum_congr rfl fun p hp => ?_)
    rw [hinc (p + 1) (Nat.succ_lt_succ (Finset.mem_range.1 hp))]
  have hsum : ∑ p ∈ Finset.Ico 1 (j + 1), Real.log 2 / ζ p =
      ∑ p ∈ Finset.range j, Real.log 2 / ζ (p + 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, add_comm 1]
  rw [isingFieldFunctional_eq_parisiRecursion_sub hh, hint, hsum]
  rw [Finset.sum_add_distrib, ← Finset.sum_div] at hrec
  linarith

end SpinGlasses
