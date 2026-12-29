/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherDyadicPenalty
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.Analysis.TwoParameterGrowth
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationLowerBound
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.MagnetizationFieldFunctional
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinLowerBound
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax

/-!
# A lower bound for the free energy of the perceptron with a teacher

Consider the Ising perceptron with a teacher, with `N` spins and `M` patterns, and let `R` be the
overlap with the teacher. Let `M / N → α`. This file proves that the free energy per spin is
asymptotically at least the infimum, over the paths `q` and the overlaps `m` in an interval
`[s₀ - ρ, s₀ + ρ]`, of
`log 2 + S(q) + α ∫ V_{f θ}(max ((q - m²) / (1 - m²)) 0) dν(θ)`,
where `S(q)` is the conjugate of the field functional at the magnetization `m`. The interval is
inside `(-1, 1)` and can be arbitrarily short. The proof sums the increments of
`TeacherDyadicPenalty.lean` over the sizes of the systems.

The configurations `± τ`, for the teacher `τ`, are left out. The activation `f θ` is a function of
the residual field, which is the part of the field that is independent of the field of the teacher.

## Main results

* `SpinGlasses.exists_finset_eventually_exists_le_integral_log_sum_exp_penalty`: the bound also
  holds with a penalty for the distance of `R` from `s₀`, for one of finitely many large strengths.
* `SpinGlasses.eventually_le_integral_log_sum_exp_nonTeacher`: the lower bound for the free energy.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, treats the case without
  a teacher. The version with a teacher is not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- The configuration with all spins equal to `1`, as the teacher. -/
local notation "𝟙[" N "]" => (fun _ : Fin N => (1 : ℤˣ))

private theorem addSpin_one (N : ℕ) : addSpin[𝟙[N], 1] = 𝟙[N + 1] :=
  funext fun i => Fin.lastCases (by simp) (fun j => by simp) i

/-- The averaged increments, summed over the sizes of the systems. The teacher has all spins equal
to `1`. The size `s n` of the perturbation for `n` spins is of a lower order than `√n`. -/
private theorem exists_eventually_le_sum_integral_teacherMeanLogZ {R D K K₀ α ρ s₀ : ℝ} (hα : 0 ≤ α)
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hK : ∀ θ x, |f θ x| ≤ K) (hρ : 0 < ρ) (hs₀ : |s₀| + ρ < 1)
    (hK₀ : 2 * (K * (α + 1)) + Real.log 2 + 3 ≤ 2 * K₀ * ρ ^ 2)
    {c : ℝ} (hc : ∀ m, |m - s₀| ≤ ρ → ∀ q, IsMonotonePath 1 q → ((c - (Real.log 2 +
      α * ∫ θ, monotonePathRecursion (f θ) 1
        (fun u => max ((q u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q)
    {J : ℕ} (hJ : J ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ s : ℕ → ℝ, (∀ n, 0 ≤ s n) ∧ Tendsto (fun n => s n ^ 2 / n) atTop (𝓝 0) ∧ ∀ ε > 0,
      ∀ᶠ q : ℕ × ℕ in comap (fun q : ℕ × ℕ => (q.1, (q.2 : ℝ) / q.1)) (atTop ×ˢ 𝓝 α),
        c - 4 * (2 * (K * (α + 1)) + Real.log 2 + 3) / J - δ - ε ≤
          (q.1 : ℝ)⁻¹ * ((J : ℝ)⁻¹ * ∑ j : Fin J, ∫ u in Icc (0 : ℝ) 1,
            parameterMean[ν, q.2, q.1, f, 𝟙[q.1],
              fun x => -(2 ^ ((j : ℕ) + 1) * K₀ * (x - s₀) ^ 2) + δ * u * x, s q.1]) := by
  obtain ⟨s, hs0, hst, hs4, hs2⟩ := exists_tendsto_atTop_and_tendsto_sq_sub_sq
  refine ⟨s, hs0, Tendsto.div_natCast_of_tendsto_sub (u := fun n => s n ^ 2) hs2, fun ε hε => ?_⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK ν.nonempty_of_neZero.some 0)
  have hJ' : (0 : ℝ) < J := by positivity
  have hne (n : ℕ) (hn : ¬ n < 4) : Nonempty nonTeacher[n, 𝟙[n]] :=
    nonempty_nonTeacher_of_four_le (not_lt.1 hn) _
  -- the averaged free energies as functions of two integers
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin J → ℕ → ℕ → ℝ, ∀ j n m, Φ j n m = ∫ u in Icc (0 : ℝ) 1,
    parameterMean[ν, m, n, f, 𝟙[n], fun x => -(2 ^ ((j : ℕ) + 1) * K₀ * (x - s₀) ^ 2) + δ * u * x,
      s n] := ⟨_, fun _ _ _ => rfl⟩
  let F : ℕ → ℕ → ℝ := fun n m => if n < 4 then 0 else (J : ℝ)⁻¹ * ∑ j, Φ j n m
  have hFB (n m) : |F n (m + 1) - F n m| ≤ K := by
    by_cases hn : n < 4
    · simpa [F, hn] using hK0
    · have := hne n hn
      simp only [F, ite_eq_right hn]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [abs_mul, abs_of_pos (inv_pos.2 hJ'), inv_mul_le_iff₀ hJ']
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ K fun j _ => ?_).trans_eq (by simp))
      rw [hΦ, hΦ]
      exact abs_integral_integral_teacherMeanLogZ_succ_pattern_sub_le hfm hK (by omega) m 𝟙[n]
        penalty[2 ^ ((j : ℕ) + 1) * K₀, s₀] (hs0 n) δ
  set l : Filter (ℕ × ℕ) := comap (fun q : ℕ × ℕ => (q.1, (q.2 : ℝ) / q.1)) (atTop ×ˢ 𝓝 α) with hl
  obtain ⟨h1, h2⟩ := tendsto_prod_iff'.1 (hl ▸ tendsto_comap : Tendsto _ l _)
  have hF : ∀ᶠ q in l, c - 4 * (2 * (K * (α + 1)) + Real.log 2 + 3) / J - δ - ε / 2 ≤
      F (q.1 + 1) (q.2 + 2) - F q.1 (q.2 + 2) + α * (F q.1 (q.2 + 1) - F q.1 q.2) := by
    obtain ⟨h3, h4⟩ := tendsto_perturbation_strength_comap α (squeeze_zero
      (fun n => by have := hs0 n; positivity) (fun n => by have := hs0 n; gcongr; linarith) hs4)
      hs2 hl
    have : l.IsCountablyGenerated := by rw [hl]; infer_instance
    filter_upwards [eventually_le_sum_integral_teacher_increments (ν := ν) (l := l)
      (N := fun q => q.1) (M := fun q => q.2) (τ := fun q => 𝟙[q.1]) (z₀ := fun _ => 1) h1 h2
      (fun q π => by rw [addSpin_one]; rfl) hfm hf hR hD hK (fun q => hs0 q.1)
      (fun q => hs0 (q.1 + 1)) (hst.comp h1) h3 (hs2.comp h1) h4 hρ hs₀ hK₀ hc hJ hδ hδ1
      (half_pos hε), h1.eventually_ge_atTop 4] with q hq hq4
    have := hne q.1 (by omega)
    simp only [F, ite_eq_right (by omega : ¬ q.1 < 4), ite_eq_right (by omega : ¬ q.1 + 1 < 4)]
    refine hq.trans_eq ((congrArg ((J : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun (j : Fin J) _ =>
      integral_integral_teacher_increments_eq (ν := ν) hfm hK (by omega) q.2 𝟙[q.1] 1
        (addSpin_one q.1) penalty[2 ^ ((j : ℕ) + 1) * K₀, s₀] (hs0 q.1) (hs0 (q.1 + 1)) α
          δ)).trans ?_)
    simp only [← hΦ, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  filter_upwards [Eventually.sub_le_inv_mul_of_le_add_mul hα hl hFB 2 hF (half_pos hε),
    h1.eventually_ge_atTop 4] with q hq hq4
  simp only [F, ite_eq_right (by omega : ¬ q.1 < 4), hΦ] at hq
  exact le_trans (by linarith) hq

/-- **A lower bound for the free energy with a teacher and a large penalty.** Let the teacher have
all spins equal to `1`, let `R` be the overlap with the teacher, and let `|s₀| + ρ < 1`. If the
number `c` is at most `log 2 + S(q) + α ∫ V_{f θ}(max ((q - m²) / (1 - m²)) 0) dν(θ)` for all paths
`q` and all overlaps `m` with `|m - s₀| ≤ ρ`, then there are finitely many numbers `a ≥ K₁` with the
following property. For large `N` and `M / N` close to `α`, one of them satisfies the bound `c - ε`
for the mean free energy per spin with the additional energy `-N a (R - s₀)²`. The number `K₁` is
arbitrary, so the overlap can be forced to be close to `s₀`. The configurations `±` the teacher are
left out. -/
theorem exists_finset_eventually_exists_le_integral_log_sum_exp_penalty {R D K α ρ s₀ : ℝ}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hK : ∀ θ x, |f θ x| ≤ K) (hρ : 0 < ρ) (hs₀ : |s₀| + ρ < 1)
    {c : ℝ} (hc : ∀ m, |m - s₀| ≤ ρ → ∀ q, IsMonotonePath 1 q → ((c - (Real.log 2 +
      α * ∫ θ, monotonePathRecursion (f θ) 1
        (fun u => max ((q u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q)
    {ε : ℝ} (hε : 0 < ε) (K₁ : ℝ) :
    ∃ A : Finset ℝ, (∀ a ∈ A, K₁ ≤ a) ∧
      ∀ᶠ q : ℕ × ℕ in comap (fun q : ℕ × ℕ => (q.1, (q.2 : ℝ) / q.1)) (atTop ×ˢ 𝓝 α), ∃ a ∈ A,
        c - ε ≤ (q.1 : ℝ)⁻¹ * ∫ z, Real.log (∑ σ : nonTeacher[q.1, 𝟙[q.1]], Real.exp (
          residualEnergy[q.1, f, 𝟙[q.1], z, σ.val] +
            q.1 * -(a * (overlap[q.1, 𝟙[q.1], σ.val] - s₀) ^ 2)))
              ∂(Measure.pi fun _ : Fin q.2 => typedPatternLaw[ν, q.1]) := by
  set l : Filter (ℕ × ℕ) := comap (fun q : ℕ × ℕ => (q.1, (q.2 : ℝ) / q.1)) (atTop ×ˢ 𝓝 α) with hl
  rcases l.eq_or_neBot with hbot | _
  · exact ⟨∅, by simp, by rw [hbot]; exact eventually_bot⟩
  obtain ⟨h1, h2⟩ := tendsto_prod_iff'.1 (hl ▸ tendsto_comap : Tendsto _ l _)
  have hα : 0 ≤ α := ge_of_tendsto' h2 fun q => by positivity
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK ν.nonempty_of_neZero.some 0)
  obtain ⟨B, hB⟩ : ∃ B, B = 4 * (2 * (K * (α + 1)) + Real.log 2 + 3) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨J, hJB⟩ := exists_nat_gt (B / (ε / 5))
  have hJ : (0 : ℝ) < J := (div_nonneg hB0 (by positivity)).trans_lt hJB
  have hJB' : B / J ≤ ε / 5 := (div_le_comm₀ hJ (by positivity)).2 hJB.le
  obtain ⟨K₀, hK₁, hK0', hK₀⟩ : ∃ K₀, K₁ ≤ K₀ ∧ 0 ≤ K₀ ∧ B ≤ K₀ * ρ ^ 2 :=
    ⟨max (max K₁ 0) (B / ρ ^ 2), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      (div_le_iff₀ (by positivity)).1 (le_max_right _ _)⟩
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ε / 5 :=
    ⟨min (1 / 2) (ε / 5), by positivity, (min_le_left _ _).trans_lt (by norm_num), min_le_right _ _⟩
  obtain ⟨s, hs0, hs, h⟩ := exists_eventually_le_sum_integral_teacherMeanLogZ (ν := ν) (J := J) hα
    hfm hf hR hD hK hρ hs₀ (K₀ := K₀) (by linarith) hc (by exact_mod_cast hJ.ne') hδ hδ1
  refine ⟨Finset.univ.image fun j : Fin J => 2 ^ ((j : ℕ) + 1) * K₀, fun a ha => ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
    exact hK₁.trans (le_mul_of_one_le_left hK0' (one_le_pow₀ one_le_two))
  filter_upwards [h (ε / 5) (by positivity), h1.eventually_ge_atTop 4,
    h1.eventually (hs.eventually_le_const (by positivity : 0 < ε / 5))] with q hq hq4 hsq
  have := nonempty_nonTeacher_of_four_le hq4 𝟙[q.1]
  have hq0 : (0 : ℝ) < q.1 := by exact_mod_cast (by omega : 0 < q.1)
  have hrest : (q.1 : ℝ)⁻¹ * (q.1 * δ + s q.1 ^ 2) = δ + s q.1 ^ 2 / q.1 := by field_simp
  have h3 (j : Fin J) := (mul_le_mul_of_nonneg_left (integral_integral_teacherMeanLogZ_le (ν := ν)
    hfm hK (N := q.1) (by omega) q.2 𝟙[q.1] penalty[2 ^ ((j : ℕ) + 1) * K₀, s₀] (hs0 q.1) hδ.le)
      (inv_nonneg.2 hq0.le)).trans_eq ((mul_add _ _ _).trans (congrArg _ hrest))
  have h4 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h3 j
  rw [← hB, mul_left_comm, Finset.mul_sum, le_inv_mul_iff₀ hJ] at hq
  have h5 := hq.trans h4
  have hsum (x : ℝ) : ∑ _j : Fin J, x = J * x := by simp
  rw [Finset.sum_add_distrib, hsum] at h5
  have h6 : ∑ _j : Fin J, (c - ε) ≤ J * (c - B / J - δ - ε / 5) - J * (δ + s q.1 ^ 2 / q.1) := by
    rw [hsum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) hJ.le
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le ⟨⟨0, by exact_mod_cast hJ⟩, Finset.mem_univ _⟩
    (h6.trans (sub_le_iff_le_add.2 h5))
  exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩

/-- **A lower bound for the free energy with a teacher.** Let the teacher have all spins equal to
`1`, and let `|s₀| + ρ < 1`. If the number `c` is at most
`log 2 + S(q) + α ∫ V_{f θ}(max ((q - m²) / (1 - m²)) 0) dν(θ)`
for all paths `q` and all overlaps `m` with `|m - s₀| ≤ ρ`, then the mean free energy per spin is at
least `c - ε` for large `N` and `M / N` close to `α`. The configurations `±` the teacher are left
out. -/
theorem eventually_le_integral_log_sum_exp_nonTeacher {R D K α ρ s₀ : ℝ}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hK : ∀ θ x, |f θ x| ≤ K) (hρ : 0 < ρ) (hs₀ : |s₀| + ρ < 1)
    {c : ℝ} (hc : ∀ m, |m - s₀| ≤ ρ → ∀ q, IsMonotonePath 1 q → ((c - (Real.log 2 +
      α * ∫ θ, monotonePathRecursion (f θ) 1
        (fun u => max ((q u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ × ℕ in comap (fun q : ℕ × ℕ => (q.1, (q.2 : ℝ) / q.1)) (atTop ×ˢ 𝓝 α),
      c - ε ≤ (q.1 : ℝ)⁻¹ * ∫ z, Real.log (∑ σ : nonTeacher[q.1, 𝟙[q.1]],
        Real.exp residualEnergy[q.1, f, 𝟙[q.1], z, σ.val])
          ∂(Measure.pi fun _ : Fin q.2 => typedPatternLaw[ν, q.1]) := by
  obtain ⟨A, hA, h⟩ := exists_finset_eventually_exists_le_integral_log_sum_exp_penalty (ν := ν) hfm
    hf hR hD hK hρ hs₀ hc hε 0
  filter_upwards [h] with q ⟨a, ha, hq⟩
  rcases isEmpty_or_nonempty nonTeacher[q.1, 𝟙[q.1]] with _ | _
  · simpa using hq
  refine hq.trans (mul_le_mul_of_nonneg_left (integral_mono ?_ ?_ fun z => ?_) (by positivity))
  · exact integrable_log_sum_exp fun σ =>
      (integrable_residualEnergy hfm hK ν q.2 𝟙[q.1] σ.val).add (integrable_const _)
  · exact integrable_log_sum_exp fun σ => integrable_residualEnergy hfm hK ν q.2 𝟙[q.1] σ.val
  · refine Finset.log_sum_exp_mono fun σ _ => add_le_of_nonpos_right ?_
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (neg_nonpos.2 (mul_nonneg (hA a ha) (sq_nonneg _)))

end SpinGlasses
