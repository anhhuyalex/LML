/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.StepPathOrder
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.VariationalFormula

/-!
# The variational value of the Ising perceptron as an infimum over paths below one

In the variational value of the Ising perceptron the largest value of the step path `q` may be `1`.
The infimum does not change if only paths with the largest value less than `1` are used: for `c < 1`
the path `c q` has at most the entropy of `q`, and the pattern term is continuous in `L¹`.

## Main declarations

* `SpinGlasses.perceptronParisiValue_eq_iInf_lt_one`: the infimum over paths with `q k < 1`.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Corollary 3.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Asymptotics Filter Topology Set

namespace SpinGlasses

variable {f : ℝ → ℝ} {k : ℕ} {ζ q : ℕ → ℝ}

/-- A multiple `c q` of a step path with `0 ≤ c` is a step path. -/
theorem IsStepPath.const_mul (h : IsStepPath k ζ q) {c : ℝ} (hc : 0 ≤ c) :
    IsStepPath k ζ fun p => c * q p where
  weight_zero := h.weight_zero
  weight_last := h.weight_last
  strictMonoOn_weight := h.strictMonoOn_weight
  value_zero := by rw [h.value_zero, mul_zero]
  monotoneOn_value := fun _ ha _ hb hab =>
    mul_le_mul_of_nonneg_left (h.monotoneOn_value ha hb hab) hc

theorem stepPath_const_mul (k : ℕ) (ζ q : ℕ → ℝ) (c u : ℝ) :
    stepPath k ζ (fun p => c * q p) u = c * stepPath k ζ q u := by
  simp only [stepPath_def, Finset.mul_sum, mul_ite, mul_zero, mul_sub]

/-- The value of the recursion is continuous at the end of the segment from the path `0` to a path
`q`: the value at `c q` tends to the value at `q` as `c` increases to `1`. -/
theorem tendsto_stepPathRecursion_const_mul (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (h : IsStepPath k ζ q) (hq : q k ≤ 1) :
    Tendsto (fun c : ℝ => stepPathRecursion f 1 k ζ fun p => c * q p) (𝓝[<] 1)
      (𝓝 (stepPathRecursion f 1 k ζ q)) := by
  have hc1 : ∀ {c : ℝ}, c ∈ Ioo (0 : ℝ) 1 → c * q k < 1 := fun hc =>
    (mul_le_of_le_one_right hc.1.le hq).trans_lt hc.2
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hb⟩ := exists_pos_forall_abs_stepPathRecursion_sub_lt hf hO 1 hε
  have hlt : ∀ᶠ c : ℝ in 𝓝[<] 1, |c - 1| * ∫ u in (0 : ℝ)..1, |stepPath k ζ q u| < δ := by
    refine nhdsWithin_le_nhds (Tendsto.eventually_lt_const hδ ?_)
    have : Continuous fun c : ℝ => |c - 1| * ∫ u in (0 : ℝ)..1, |stepPath k ζ q u| := by fun_prop
    simpa using this.tendsto 1
  filter_upwards [hlt, Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with c hcδ hc
  refine hb h (h.const_mul hc.1.le) hq (hc1 hc).le (lt_of_eq_of_lt ?_ hcδ)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ => by
    simp only [stepPath_const_mul, ← abs_mul, sub_mul, one_mul]

/-- **The infimum over step paths with the largest value less than `1`** for any
energy functional `V` with `V(c q) → V(q)` as `c` increases to `1`. The entropy does not need to be
continuous, because it is nondecreasing. -/
theorem iInf_isStepPath_lt_one_eq_of_tendsto {V : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ}
    (hV : ∀ k ζ q, IsStepPath k ζ q → q k ≤ 1 →
      Tendsto (fun c : ℝ => V k ζ fun p => c * q p) (𝓝[<] 1) (𝓝 (V k ζ q))) :
    (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k < 1),
      ((V k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)) =
    ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
      ((V k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) := by
  refine le_antisymm (le_iInf₂ fun k ζ => le_iInf₂ fun q h => le_iInf fun hq => ?_)
    (iInf₂_mono fun k ζ => iInf₂_mono fun q h => iInf_mono' fun hq => ⟨hq.le, le_rfl⟩)
  rcases eq_top_or_lt_top (isingEntropy (stepPath k ζ q)) with ht | ht
  · rw [ht, EReal.coe_add_top]
    exact le_top
  lift isingEntropy (stepPath k ζ q) to ℝ using
    ⟨ht.ne, (EReal.bot_lt_zero.trans_le (isingEntropy_nonneg _)).ne'⟩ with s hs
  have hc1 : ∀ {c : ℝ}, c ∈ Ioo (0 : ℝ) 1 → c * q k < 1 := fun hc =>
    (mul_le_of_le_one_right hc.1.le hq).trans_lt hc.2
  have hlim : Tendsto (fun c : ℝ => ((V k ζ (fun p => c * q p) + s : ℝ) :
      EReal)) (𝓝[<] 1) (𝓝 ((V k ζ q + s : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp ((hV k ζ q h hq).add_const s)
  rw [← EReal.coe_add]
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with c hc
  refine (iInf₂_le_of_le k ζ (iInf₂_le_of_le _ (h.const_mul hc.1.le)
    (iInf_le_of_le (hc1 hc) le_rfl))).trans ?_
  rw [EReal.coe_add, hs]
  refine add_le_add_right (isingEntropy_mono ?_ ?_ fun u hu => ?_) _
  · exact (h.const_mul hc.1.le).monotone_stepPath.intervalIntegrable
  · exact h.monotone_stepPath.intervalIntegrable
  · rw [stepPath_const_mul]
    exact mul_le_of_le_one_left (h.stepPath_nonneg u) hc.2.le

/-- **The infimum over step paths with the largest value less than `1`** (Corollary 3.3,
Eq. (3.11)), for every measurable function `f` of linear growth and every `α`. -/
theorem iInf_isStepPath_lt_one_eq (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (α : ℝ) :
    (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k < 1),
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)) =
    ⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k ≤ 1),
      ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q) :=
  iInf_isStepPath_lt_one_eq_of_tendsto fun _ _ _ h hq =>
    (tendsto_stepPathRecursion_const_mul hf hO h hq).const_mul α

/-- **The variational value is the infimum over step paths with the largest value less than `1`**
(Corollary 3.3). -/
theorem perceptronParisiValue_eq_iInf_lt_one (hf : Measurable f) (hO : f =O[⊤] fun x => 1 + |x|)
    (α : ℝ) :
    perceptronParisiValue f α =
      (⨅ (k : ℕ) (ζ : ℕ → ℝ) (q : ℕ → ℝ) (_ : IsStepPath k ζ q) (_ : q k < 1),
        ((α * stepPathRecursion f 1 k ζ q : ℝ) : EReal) + isingEntropy (stepPath k ζ q)).toReal :=
  congrArg EReal.toReal (iInf_isStepPath_lt_one_eq hf hO α).symm

end SpinGlasses
