/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.NormIntegralLe
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIncrementSum
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherOverlapConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTiltedComparison
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RestrictedReplicaLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFreeEnergyLimit
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinIncrementLimit
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableConcentration
import LeanMachineLearning.SpinGlasses.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The increments of the free energy with a teacher and a linear energy

Consider the Ising perceptron with a teacher, with `N` spins, `M` patterns and the additional energy
`N ψ(R)`, where `R` is the overlap with the teacher. Let `M / N → α`. The bound for the increments
of the free energy (`TeacherIncrementSum.lean`) needs that `R` concentrates at a number. With the
further energy `N t R` this holds for every `t` where the limit `p` of the free energies per spin is
differentiable, and then `R` concentrates at `p' t`. This file proves the bound for the increments
at such a `t`, if `ψ` is so small for `|R - s₀| > ρ` that these overlaps do not matter.

The limit `p` is convex, so almost every `t` is allowed. The file therefore also contains what is
needed to integrate over `t = δ u` with `u ∈ [0, 1]`: the means are continuous in `t`, the
increments have a lower bound that does not depend on `t`, and the linear energy changes the free
energy per spin by at most `δ`.

## Main results

* `SpinGlasses.measureReal_lt_abs_overlap_teacher_sub_le`: the Gibbs mass of `|R - s₀| > ρ` is
  exponentially small.
* `SpinGlasses.eventually_le_integral_teacher_increments_of_differentiableAt`: the bound for the
  increments at a `t` where `p` is differentiable.
* `SpinGlasses.integral_integral_teacherMeanLogZ_le`: the average over `t` is close to the free
  energy without the linear energy.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, treats the case without
  a teacher. The version with a teacher is not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The mean of `log ∑ exp` for the patterns and the additional energy `N (ψ(R) + x R)`. -/
scoped notation "linearMeanLogZ[" ν ", " M ", " N ", " f ", " τ ", " ψ ", " x "]" =>
  ∫ z, Real.log (∑ σ : nonTeacher[N, τ], Real.exp (residualEnergy[N, f, τ, z, σ.val] +
    ((N : ℕ) : ℝ) * (ψ overlap[N, τ, σ.val] + x * overlap[N, τ, σ.val])))
      ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])

/-- The mean of `log ∑ exp` over the parameters of the perturbation. -/
scoped notation "parameterMean[" ν ", " M ", " N ", " f ", " τ ", " ψ ", " s "]" =>
  ∫ y, teacherMeanLogZ[ν, M, N, f, τ, ψ, s, y] ∂uniformParameters[ℕ]

/-- The mean, over the parameters of the perturbation, of the increment for one more spin plus `α`
times the increment for one more pattern. -/
scoped notation "meanIncrement[" ν ", " M ", " N ", " f ", " τ ", " z₀ ", " ψ ", " s ", " s' ", "
    α "]" =>
  ∫ y, (teacherMeanLogZ[ν, M + 2, N + 1, f, addSpin[τ, z₀], ψ, s', y] -
      teacherMeanLogZ[ν, M + 2, N, f, τ, ψ, s, y] +
    α * (teacherMeanLogZ[ν, M + 1, N, f, τ, ψ, s, y] - teacherMeanLogZ[ν, M, N, f, τ, ψ, s, y]))
      ∂uniformParameters[ℕ]

variable {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} {ν : Measure Θ} [IsProbabilityMeasure ν]

omit [MeasurableSpace Θ] in
/-- **The Gibbs mass of the large overlaps is exponentially small.** Let `|f| ≤ K` and `M ≤ r N`.
Let the additional energy be `N ψ(R)`, where `ψ` is Lipschitz with the constant `b`, and is smaller
for `|R - s₀| > ρ` than at `s₀` by the gap `2 K r + log 2 + 1`. Then the configurations with
`|R - s₀| > ρ` have at most the mass `exp (2 b - N)`, for every value `z` of the patterns. -/
theorem measureReal_lt_abs_overlap_teacher_sub_le [Nonempty Θ] {K r ρ b s₀ : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K)
    {ψ : ℝ → ℝ} (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1, |ψ x' - ψ x| ≤ b * |x' - x|)
    (hs₀ : |s₀| + ρ < 1) (hgap : ∀ x ∈ Icc (-1 : ℝ) 1, ρ < |x - s₀| →
      ψ x + (2 * (K * r) + Real.log 2 + 1) ≤ ψ s₀)
    {N M : ℕ} (hN : N ≠ 0) (hM : (M : ℝ) / N ≤ r) (hρ : 2 / N ≤ ρ) (τ : Fin N → ℤˣ)
    (z : Fin M → Θ × (Fin N → ℝ)) :
    (Measure.count.tilted fun σ : nonTeacher[N, τ] =>
      residualEnergy[N, f, τ, z, σ.val] + N * ψ overlap[N, τ, σ.val]).real
        {σ | ρ < |overlap[N, τ, σ.val] - s₀|} ≤ Real.exp (2 * b - N) := by
  have hN' : (0 : ℝ) < N := by positivity
  have h2 : 0 < 2 / (N : ℝ) := by positivity
  have hs1 : s₀ ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by linarith)
  obtain ⟨σ₀, hσ₀⟩ := exists_overlap_mem_Icc hN τ hs1
  have hd : |overlap[N, τ, σ₀] - s₀| ≤ 2 / N := abs_le.2 ⟨by linarith [hσ₀.1], by linarith [hσ₀.2]⟩
  have hσ1 : |overlap[N, τ, σ₀]| < 1 := by
    linarith [abs_sub_abs_le_abs_sub overlap[N, τ, σ₀] s₀]
  have hb : 0 ≤ b := by
    have h := hψ 0 (by simp) 1 (by simp)
    simp only [sub_zero, abs_one, mul_one] at h
    exact (abs_nonneg _).trans h
  have hH (σ : Fin N → ℤˣ) : |residualEnergy[N, f, τ, z, σ]| ≤ K * r * N := by
    have h := abs_residualEnergy_le hK τ σ z
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK (Classical.arbitrary Θ) 0)
    linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hN').1 hM) hK0]
  refine (real_count_tilted_le_card_mul_exp_neg _ (a₀ := ⟨σ₀, hσ1⟩)
    (g := N * (Real.log 2 + 1) - 2 * b) fun σ hσ => ?_).trans ?_
  · have h1 := mul_le_mul_of_nonneg_left (hgap _ (overlap_mem_Icc τ σ.val) hσ) hN'.le
    have h3 := (hψ _ hs1 _ (overlap_mem_Icc τ σ₀)).trans (mul_le_mul_of_nonneg_left hd hb)
    have h4 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h3) hN'.le
    have h5 : (N : ℝ) * -(b * (2 / N)) = -(2 * b) := by field_simp
    linarith [le_of_abs_le (hH σ.val), neg_le_of_abs_le (hH σ₀)]
  · have : Nonempty nonTeacher[N, τ] := ⟨⟨σ₀, hσ1⟩⟩
    have hcard := (Real.log_le_iff_le_exp (Nat.cast_pos.2 Fintype.card_pos)).1
      (log_card_nonTeacher_le τ)
    calc _ ≤ Real.exp (N * Real.log 2) * Real.exp (-(N * (Real.log 2 + 1) - 2 * b)) := by gcongr
      _ = Real.exp (2 * b - N) := by rw [← Real.exp_add]; ring_nf

/-- **The derivative of the limiting free energy is close to `s₀`,** if the additional energy is
much smaller for `|R - s₀| > ρ` than at `s₀`. -/
theorem abs_deriv_teacher_free_energy_sub_le {ι : Type*} {l : Filter ι} [l.NeBot]
    {N M : ι → ℕ} (hN : Tendsto N l atTop) {K r ρ b s₀ : ℝ} (hM : ∀ᶠ i in l, (M i : ℝ) / N i ≤ r)
    (hfm : Measurable (uncurry f)) (hK : ∀ θ x, |f θ x| ≤ K) (τ : ∀ i, Fin (N i) → ℤˣ)
    [∀ i, Nonempty nonTeacher[N i, τ i]]
    {ψ : ℝ → ℝ} (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1, |ψ x' - ψ x| ≤ b * |x' - x|)
    (hρ : 0 < ρ) (hs₀ : |s₀| + ρ < 1) {p : ℝ → ℝ} {t : ℝ}
    (hgap : ∀ x ∈ Icc (-1 : ℝ) 1, ρ < |x - s₀| →
      ψ x + t * x + (2 * (K * r) + Real.log 2 + 1) ≤ ψ s₀ + t * s₀)
    (hp : ∀ᶠ x in 𝓝 t, Tendsto (fun i =>
      linearMeanLogZ[ν, M i, N i, f, τ i, ψ, x] / N i) l (𝓝 (p x)))
    (hd : DifferentiableAt ℝ p t) : |deriv p t - s₀| ≤ ρ := by
  have h := tendsto_integral_integral_sq_overlap_teacher_sub_deriv (ν := ν) hN hM hfm hK (τ := τ) ψ
    (s := fun _ => 0) (fun _ => le_rfl) (by simp) (y := fun _ _ => 0) (by simp) hp hd
  have := ν.nonempty_of_neZero
  have hNr : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have h2 := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hNr
  have h3 := Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left l (2 * (b + |t|))
    (tendsto_neg_atTop_atBot.comp hNr))
  refine abs_le_of_tendsto_integral_sq_sub_count_tilted (P := fun i => teacherLaw[ν, M i, N i])
    (H := fun i z (σ : nonTeacher[N i, τ i]) =>
      teacherEnergy[N i, f, τ i, fun r => ψ r + t * r, 0, fun _ => 0, z, σ.val])
    (D := fun i σ => overlap[N i, τ i, σ.val]) (K := 1) (fun i σ =>
      measurable_perturbedTeacherEnergy hfm (N i) (M i) (τ i) (fun r => ψ r + t * r) 0 (fun _ => 0)
        σ.val) (fun i σ => abs_le.2 (overlap_mem_Icc _ _)) h ?_
  filter_upwards [hN.eventually_ne_atTop 0, hM, h2.eventually_le_const hρ,
    h3.eventually_le_const one_half_pos] with i hi hMi hsi hexp z
  have hG := measureReal_lt_abs_overlap_teacher_sub_le hK (ψ := fun r => ψ r + t * r)
    (b := b + |t|) (fun x hx x' hx' => ?_) hs₀ hgap hi hMi hsi (τ i) z.1
  · refine le_trans ?_ (hG.trans hexp)
    simp
  · calc |ψ x' + t * x' - (ψ x + t * x)| = |(ψ x' - ψ x) + t * (x' - x)| := by ring_nf
      _ ≤ b * |x' - x| + |t| * |x' - x| := (abs_add_le _ _).trans
          (add_le_add (hψ x hx x' hx') (abs_mul _ _).le)
      _ = (b + |t|) * |x' - x| := by ring

section Average

variable {Θ : Type} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- The mean of `log ∑ exp` with the additional energy `N (ψ(R) + t R)` is a Lipschitz function of
`t` with the constant `N`. -/
theorem abs_integral_teacherMeanLogZ_add_mul_sub_le (hfm : Measurable (uncurry f)) {K : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ : Fin N → ℤˣ)
    [Nonempty nonTeacher[N, τ]] (ψ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (t t' : ℝ) :
    |parameterMean[ν, M, N, f, τ, fun x => ψ x + t * x, s] -
      parameterMean[ν, M, N, f, τ, fun x => ψ x + t' * x, s]| ≤ N * |t - t'| := by
  have hi (t : ℝ) := (integrable_teacherMeanLogZ_and_integral_mem_Icc (ν := ν) hfm hK hN M τ
    (fun x => ψ x + t * x) hs).1
  rw [← integral_sub (hi t) (hi t')]
  have h (y : ℕ → ℝ) (hy : ∀ q, |y q| ≤ 2) :
      ‖teacherMeanLogZ[ν, M, N, f, τ, fun x => ψ x + t * x, s, y] -
        teacherMeanLogZ[ν, M, N, f, τ, fun x => ψ x + t' * x, s, y]‖ ≤ N * |t - t'| := by
    have hH (σ : nonTeacher[N, τ]) := integrable_residualEnergy_add hfm hK ν M τ σ.val
      ((integrable_perturbation hN hs hy σ.val).add (integrable_const (N * ψ overlap[N, τ, σ.val])))
    have h1 := abs_integral_log_sum_exp_add_mul_sub_le (P := teacherLaw[ν, M, N])
      (X := fun z (σ : nonTeacher[N, τ]) => teacherEnergy[N, f, τ, ψ, s, y, z, σ.val])
      (b := fun _ σ => N * overlap[N, τ, σ.val]) (fun σ => (hH σ).aemeasurable)
      (fun σ => aemeasurable_const) (integrable_log_sum_exp hH) (C := N) (fun _ σ => by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_of_le_one_right N.cast_nonneg (abs_le.2 (overlap_mem_Icc _ _))) t t'
    simpa only [Real.norm_eq_abs, mul_add, add_assoc, mul_left_comm] using h1
  exact norm_integral_le_of_ae_norm_le
    (ae_forall_abs_le_two_uniformParameters.mono fun y hy => h y hy)

private theorem integral_sub_add_mul_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b c d : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hd : Integrable d μ) (α : ℝ) : ∫ y, (a y - b y + α * (c y - d y)) ∂μ =
      ∫ y, a y ∂μ - ∫ y, b y ∂μ + α * (∫ y, c y ∂μ - ∫ y, d y ∂μ) := by
  rw [integral_add (f := fun y => a y - b y) (g := fun y => α * (c y - d y)) (ha.sub hb)
    ((hc.sub hd).const_mul α), integral_sub ha hb, integral_const_mul, integral_sub hc hd]

/-- **The increments at a strength where the limit is differentiable.** Let `p x` be the limit of
the free energies per spin with the additional energy `N (ψ(R) + x R)`, for `x` near `t`, both for
`N i` spins and `M i` patterns and for one more spin and two more patterns. If `p` is differentiable
at `t`, then the overlap with the teacher concentrates at `p' t`, and `|p' t - s₀| ≤ ρ`. Let `c` be
at most the variational expression without `ψ` for every overlap `m` with `|m - s₀| ≤ ρ`. Then the
sum of the increments, averaged over the parameters of the perturbation, is asymptotically at least
`c + ψ (p' t) - |t|`. -/
theorem eventually_le_integral_teacher_increments_of_differentiableAt {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {N M : ι → ℕ} {τ : ∀ i, Fin (N i) → ℤˣ} {z₀ : ι → ℤˣ}
    {R D K L α ρ s₀ : ℝ} {ψ ψ' : ℝ → ℝ} {s s' : ι → ℝ} (hN : Tendsto N l atTop)
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α)) [∀ i, Nonempty nonTeacher[N i, τ i]]
    (hτ : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)), addSpin[τ i, z₀ i] ∘ π = addSpin[τ i, z₀ i])
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hK : ∀ θ x, |f θ x| ≤ K)
    (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
      |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2)
    (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) (hρ : 0 < ρ)
    (hs₀ : |s₀| + ρ < 1) {t : ℝ} (hgap : ∀ x ∈ Icc (-1 : ℝ) 1, ρ < |x - s₀| →
      ψ x + t * x + (2 * (K * (α + 1)) + Real.log 2 + 1) ≤ ψ s₀ + t * s₀) {p : ℝ → ℝ}
    (hp : ∀ᶠ x in 𝓝 t, Tendsto (fun i =>
      linearMeanLogZ[ν, M i, N i, f, τ i, ψ, x] / N i) l (𝓝 (p x)))
    (hp' : ∀ᶠ x in 𝓝 t, Tendsto (fun i =>
      linearMeanLogZ[ν, M i + 2, N i + 1, f, addSpin[τ i, z₀ i], ψ, x] / ((N i + 1 : ℕ) : ℝ)) l
        (𝓝 (p x)))
    (hd : DifferentiableAt ℝ p t)
    {c : ℝ} (hc : ∀ m, |m - s₀| ≤ ρ → ∀ q, IsMonotonePath 1 q → ((c - (Real.log 2 +
      α * ∫ θ, monotonePathRecursion (f θ) 1
        (fun u => max ((q u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, c + ψ (deriv p t) - |t| - ε ≤
      meanIncrement[ν, M i, N i, f, τ i, z₀ i, fun x => ψ x + t * x, s i, s' i, α] := by
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have hNr : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hN1 : Tendsto (fun i => N i + 1) l atTop := (tendsto_add_atTop_nat 1).comp hN
  have hM := hα.eventually_le_const (lt_add_one α)
  have hα₂ := hα.div_of_abs_sub_le hNr (b := fun i => ((M i + 2 : ℕ) : ℝ)) (R := 2) fun i => by simp
  have hM' : ∀ᶠ i in l, ((M i + 2 : ℕ) : ℝ) / ((N i + 1 : ℕ) : ℝ) ≤ α + 1 := by
    filter_upwards [hα₂.eventually_le_const (lt_add_one α), hN.eventually_ne_atTop 0] with i hi h0
    refine le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_) hi
    exact Nat.cast_le.2 (Nat.le_succ _)
  have hsN0 : Tendsto (fun i => s i ^ 2 / N i) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => by positivity) ?_
      ((hsN.const_mul 2).trans_eq (by rw [mul_zero]))
    filter_upwards [hN.eventually_ge_atTop 1] with i hi
    have hi' : (1 : ℝ) ≤ N i := Nat.one_le_cast.2 hi
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (s i)]
  have hsN' : Tendsto (fun i => s' i ^ 2 / ((N i + 1 : ℕ) : ℝ)) l (𝓝 0) := by
    have h := (hss.div_atTop (tendsto_natCast_atTop_atTop.comp hN1)).add hsN
    simpa [← add_div] using h
  obtain ⟨b, -, hψb⟩ := exists_forall_abs_le_mul_abs_sub_of_abs_sub_sub_le
    (Metric.isBounded_Icc (-1 : ℝ) 1) hψ
  have hm := abs_deriv_teacher_free_energy_sub_le hN hM hfm hK τ
    (fun x hx x' hx' => (hψb x hx x' hx').1) hρ hs₀ hgap hp hd
  have hm1 : |deriv p t| < 1 := by linarith [abs_sub_abs_le_abs_sub (deriv p t) s₀]
  refine (eventually_le_integral_teacher_increments (L := L) hN hα hτ hfm hf hR hD
    (ψ := fun x => ψ x + t * x) (ψ' := fun x => ψ' x + t) (fun x hx x' hx' => ?_) hs hs' hst hMs
    hss hsN hm1 (fun n hn y hy => ⟨?_, ?_⟩) (c := c + ψ (deriv p t) - |t|) (fun q hq => ?_) hε)
  · convert hψ x hx x' hx' using 2
    ring
  · exact tendsto_integral_integral_sq_overlap_teacher_sub_deriv (hN.comp hn) (hn.eventually hM) hfm
      hK ψ (fun j => hs (n j)) (hsN0.comp hn) hy (hp.mono fun x hx => hx.comp hn) hd
  · exact tendsto_integral_integral_sq_overlap_teacher_sub_deriv (N := fun j => N (n j) + 1)
      (M := fun j => M (n j) + 2) (τ := fun j => addSpin[τ (n j), z₀ (n j)]) (hN1.comp hn)
      (hn.eventually hM') hfm hK ψ (fun j => hs' (n j)) (hsN'.comp hn) hy
      (hp'.mono fun x hx => hx.comp hn) hd
  · refine le_trans (EReal.coe_le_coe_iff.2 ?_) (hc _ hm q hq)
    have h1 : -|t| ≤ t * deriv p t := (neg_le_neg ((abs_mul _ _).trans_le
      (mul_le_of_le_one_right (abs_nonneg t) hm1.le))).trans (neg_abs_le _)
    linarith

/-- The mean of `log ∑ exp` with the additional energy `N (ψ(R) + t R)` is continuous in `t`. -/
theorem continuous_integral_teacherMeanLogZ_add_mul (hfm : Measurable (uncurry f)) {K : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ : Fin N → ℤˣ)
    [Nonempty nonTeacher[N, τ]] (ψ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Continuous fun t : ℝ => parameterMean[ν, M, N, f, τ, fun x => ψ x + t * x, s] :=
  (LipschitzWith.of_dist_le_mul (K := N) fun t t' => by
    simpa only [Real.dist_eq, NNReal.coe_natCast] using
      abs_integral_teacherMeanLogZ_add_mul_sub_le hfm hK hN M τ ψ hs t t').continuous

/-- The mean, over the parameters of the perturbation, of the increment for one more spin plus `α`
times the increment for one more pattern, in terms of the means of `log ∑ exp`. -/
theorem integral_teacher_increments_eq (hfm : Measurable (uncurry f)) {K : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ : Fin N → ℤˣ) (z₀ : ℤˣ)
    [Nonempty nonTeacher[N, τ]] (ψ : ℝ → ℝ) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (α : ℝ) :
    Integrable (fun y => teacherMeanLogZ[ν, M + 2, N + 1, f, addSpin[τ, z₀], ψ, s', y] -
        teacherMeanLogZ[ν, M + 2, N, f, τ, ψ, s, y] +
      α * (teacherMeanLogZ[ν, M + 1, N, f, τ, ψ, s, y] -
        teacherMeanLogZ[ν, M, N, f, τ, ψ, s, y])) uniformParameters[ℕ] ∧
    meanIncrement[ν, M, N, f, τ, z₀, ψ, s, s', α] =
      parameterMean[ν, M + 2, N + 1, f, addSpin[τ, z₀], ψ, s'] -
          parameterMean[ν, M + 2, N, f, τ, ψ, s] +
        α * (parameterMean[ν, M + 1, N, f, τ, ψ, s] - parameterMean[ν, M, N, f, τ, ψ, s]) := by
  have := nonempty_nonTeacher_addSpin hN ‹Nonempty nonTeacher[N, τ]› z₀
  have h (M) := (integrable_teacherMeanLogZ_and_integral_mem_Icc (ν := ν) hfm hK hN M τ ψ hs).1
  have h' := (integrable_teacherMeanLogZ_and_integral_mem_Icc (ν := ν) hfm hK N.succ_ne_zero
    (M + 2) addSpin[τ, z₀] ψ hs').1
  exact ⟨(h'.sub (h _)).add (((h _).sub (h _)).const_mul α),
    integral_sub_add_mul_sub h' (h _) (h _) (h _) α⟩

/-- The mean of the two increments over the parameters of the perturbation is continuous in the
strength `t` of the additional energy `N t R`. -/
theorem continuous_integral_teacher_increments (hfm : Measurable (uncurry f)) {K : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ : Fin N → ℤˣ) (z₀ : ℤˣ)
    [Nonempty nonTeacher[N, τ]] (ψ : ℝ → ℝ) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (α : ℝ) :
    Continuous fun t : ℝ =>
      meanIncrement[ν, M, N, f, τ, z₀, fun x => ψ x + t * x, s, s', α] := by
  have := nonempty_nonTeacher_addSpin hN ‹Nonempty nonTeacher[N, τ]› z₀
  have h (M : ℕ) := continuous_integral_teacherMeanLogZ_add_mul (ν := ν) hfm hK hN M τ ψ hs
  have h' := continuous_integral_teacherMeanLogZ_add_mul (ν := ν) hfm hK (N := N + 1)
    N.succ_ne_zero (M + 2) addSpin[τ, z₀] ψ hs'
  exact ((h'.sub (h (M + 2))).add (((h (M + 1)).sub (h M)).const_mul α)).congr fun t =>
    (integral_teacher_increments_eq hfm hK hN M τ z₀ (fun x => ψ x + t * x) hs hs' α).2.symm

/-- The mean of the two increments over the parameters of the perturbation is bounded from below by
a constant that does not depend on the numbers `N` and `M ≤ r N` or on the teacher, for all
functions `ψ` with the same bounds. -/
theorem exists_forall_neg_le_integral_teacher_increments {R D K α : ℝ}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hK : ∀ θ x, |f θ x| ≤ K) (hα : 0 ≤ α) (r L b : ℝ) :
    ∃ C, ∀ ψ ψ' : ℝ → ℝ, (∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
        |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2) →
      (∀ x ∈ Icc (-1 : ℝ) 1, |ψ x| ≤ b ∧ |ψ' x| ≤ b) →
      ∀ N M : ℕ, 4 ≤ N → ((M + 2 : ℕ) : ℝ) / N ≤ r → ∀ (τ : Fin N → ℤˣ) (z₀ : ℤˣ)
        [Nonempty nonTeacher[N, τ]] (s s' : ℝ), 0 ≤ s → 0 ≤ s' → |s' ^ 2 - s ^ 2| ≤ 1 →
        s ^ 2 / ((N : ℝ) + 1) ≤ 1 → -C ≤ meanIncrement[ν, M, N, f, τ, z₀, ψ, s, s', α] := by
  obtain ⟨C, -, hC⟩ := exists_forall_neg_le_teacher_spin_increment (ν := ν) hfm hf hR hD r L b
  refine ⟨C + α * K, fun ψ ψ' hψ hψb N M hN hM τ z₀ _ s s' hs hs' hss hsN => ?_⟩
  have h := integral_mono_ae (integrable_const (μ := uniformParameters[ℕ]) (-(C + α * K)))
    (integral_teacher_increments_eq (ν := ν) hfm hK (by omega) M τ z₀ ψ hs hs' α).1
    (ae_forall_abs_le_two_uniformParameters.mono fun y hy => ?_)
  · simpa using h
  · refine (neg_add _ _).trans_le (add_le_add
      (hC ψ ψ' hψ hψb N (M + 2) hN hM τ z₀ s s' hs hs' hss hsN y hy) ?_)
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le (abs_teacherMeanLogZ_succ_pattern_sub_le hfm
      hK (by omega) M τ ψ hs hy)) hα

/-- The increments have a lower bound that does not depend on the strength `δ u` of the linear
energy, for `0 ≤ u ≤ 1`. -/
theorem exists_eventually_forall_neg_le_meanIncrement {ι : Type*} {l : Filter ι} [l.NeBot]
    {N M : ι → ℕ} (τ : ∀ i, Fin (N i) → ℤˣ) (z₀ : ι → ℤˣ) {R D K L α : ℝ} {ψ ψ' : ℝ → ℝ}
    {s s' : ι → ℝ} (hN : Tendsto N l atTop) (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α))
    [∀ i, Nonempty nonTeacher[N i, τ i]] (hfm : Measurable (uncurry f))
    (hf : ∀ θ, ContDiff ℝ 3 (f θ)) (hR : ∀ θ x, R < ‖x‖ → f θ x = 0)
    (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D) (hK : ∀ θ x, |f θ x| ≤ K)
    (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
      |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2)
    (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i)
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ C, ∀ᶠ i in l, ∀ u ∈ Icc (0 : ℝ) 1, -C ≤
      meanIncrement[ν, M i, N i, f, τ i, z₀ i, fun x => ψ x + δ * u * x, s i, s' i, α] := by
  obtain ⟨b, hψb, -⟩ := exists_forall_abs_le_mul_abs_sub_of_abs_sub_sub_le
    (Metric.isBounded_Icc (-1 : ℝ) 1) hψ
  obtain ⟨C, hC⟩ := exists_forall_neg_le_integral_teacher_increments (ν := ν) hfm hf hR hD hK
    (ge_of_tendsto' hα fun i => by positivity) (α + 1) L (b + 1)
  have hα₂ := hα.div_of_abs_sub_le (tendsto_natCast_atTop_atTop.comp hN)
    (b := fun i => ((M i + 2 : ℕ) : ℝ)) (R := 2) fun i => by simp
  refine ⟨C, ?_⟩
  filter_upwards [hN.eventually_ge_atTop 4, hα₂.eventually_le_const (lt_add_one α),
    hss.abs.eventually_le_const (u := 1) (by simp), hsN.eventually_le_const one_pos]
    with i h0 h1 h2 h3 u hu
  refine hC (fun x => ψ x + δ * u * x) (fun x => ψ' x + δ * u) (fun x hx x' hx' => ?_)
    (fun x hx => ?_) _ _ h0 h1 _ _ _ _ (hs i) (hs' i) h2 h3
  · convert hψ x hx x' hx' using 2
    ring
  · have h4 : |δ * u| ≤ 1 := abs_le.2 ⟨by nlinarith [hu.1], by nlinarith [hu.1, hu.2]⟩
    have h5 : |δ * u * x| ≤ 1 := (abs_mul _ _).trans_le
      ((mul_le_mul h4 (abs_le.2 hx) (abs_nonneg x) zero_le_one).trans_eq (one_mul 1))
    exact ⟨(abs_add_le _ _).trans (add_le_add (hψb x hx).1 h5),
      (abs_add_le _ _).trans (add_le_add (hψb x hx).2 h4)⟩

/-- The mean of `log ∑ exp` with the additional energy `N δ u R` is an integrable function of
`u ∈ [0, 1]`. -/
theorem integrable_integral_teacherMeanLogZ_add_mul (hfm : Measurable (uncurry f)) {K : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ : Fin N → ℤˣ)
    [Nonempty nonTeacher[N, τ]] (ψ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (δ : ℝ) :
    Integrable (fun u => parameterMean[ν, M, N, f, τ, fun x => ψ x + δ * u * x, s])
      (volume.restrict (Icc (0 : ℝ) 1)) :=
  ((continuous_integral_teacherMeanLogZ_add_mul (ν := ν) hfm hK hN M τ ψ hs).comp
    (continuous_const_mul δ)).integrableOn_Icc

/-- The mean of the two increments over the parameters of the perturbation and over the strength of
the linear energy, in terms of the means of `log ∑ exp`. The teacher with the additional spin is
called `τ'`. -/
theorem integral_integral_teacher_increments_eq (hfm : Measurable (uncurry f)) {K : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ : Fin N → ℤˣ) (z₀ : ℤˣ)
    {τ' : Fin (N + 1) → ℤˣ} (hτ' : addSpin[τ, z₀] = τ')
    [Nonempty nonTeacher[N, τ]] (ψ : ℝ → ℝ) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (α δ : ℝ) :
    ∫ u in Icc (0 : ℝ) 1, meanIncrement[ν, M, N, f, τ, z₀, fun x => ψ x + δ * u * x, s, s', α] =
    (∫ u in Icc (0 : ℝ) 1, parameterMean[ν, M + 2, N + 1, f, τ', fun x => ψ x + δ * u * x, s']) -
      (∫ u in Icc (0 : ℝ) 1, parameterMean[ν, M + 2, N, f, τ, fun x => ψ x + δ * u * x, s]) +
      α * ((∫ u in Icc (0 : ℝ) 1, parameterMean[ν, M + 1, N, f, τ, fun x => ψ x + δ * u * x, s]) -
        ∫ u in Icc (0 : ℝ) 1, parameterMean[ν, M, N, f, τ, fun x => ψ x + δ * u * x, s]) := by
  subst hτ'
  have := nonempty_nonTeacher_addSpin hN ‹Nonempty nonTeacher[N, τ]› z₀
  have h (M : ℕ) := integrable_integral_teacherMeanLogZ_add_mul (ν := ν) hfm hK hN M τ ψ hs δ
  have h' := integrable_integral_teacherMeanLogZ_add_mul (ν := ν) hfm hK (N := N + 1)
    N.succ_ne_zero (M + 2) addSpin[τ, z₀] ψ hs' δ
  exact (integral_congr_ae (.of_forall fun u => (integral_teacher_increments_eq (ν := ν) hfm hK hN
    M τ z₀ (fun x => ψ x + δ * u * x) hs hs' α).2)).trans
      (integral_sub_add_mul_sub h' (h (M + 2)) (h (M + 1)) (h M) α)

/-- One more pattern changes the mean of `log ∑ exp`, over the parameters of the perturbation and
over the strength of the linear energy, by at most `sup |f|`. -/
theorem abs_integral_integral_teacherMeanLogZ_succ_pattern_sub_le
    (hfm : Measurable (uncurry f)) {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ)
    (τ : Fin N → ℤˣ) [Nonempty nonTeacher[N, τ]] (ψ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (δ : ℝ) :
    |(∫ u in Icc (0 : ℝ) 1, parameterMean[ν, M + 1, N, f, τ, fun x => ψ x + δ * u * x, s]) -
      ∫ u in Icc (0 : ℝ) 1, parameterMean[ν, M, N, f, τ, fun x => ψ x + δ * u * x, s]| ≤ K := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hi (M : ℕ) := integrable_integral_teacherMeanLogZ_add_mul (ν := ν) hfm hK hN M τ ψ hs δ
  rw [← integral_sub (hi (M + 1)) (hi M)]
  have h (u : ℝ) : ‖parameterMean[ν, M + 1, N, f, τ, fun x => ψ x + δ * u * x, s] -
      parameterMean[ν, M, N, f, τ, fun x => ψ x + δ * u * x, s]‖ ≤ K := by
    have hy (M) := (integrable_teacherMeanLogZ_and_integral_mem_Icc (ν := ν) hfm hK hN M τ
      (fun x => ψ x + δ * u * x) hs).1
    rw [← integral_sub (hy _) (hy _)]
    exact norm_integral_le_of_ae_norm_le (ae_forall_abs_le_two_uniformParameters.mono
      fun y hy => (Real.norm_eq_abs _).trans_le (abs_teacherMeanLogZ_succ_pattern_sub_le (ν := ν)
        hfm hK hN M τ (fun x => ψ x + δ * u * x) hs hy))
  exact norm_integral_le_of_ae_norm_le (μ := volume.restrict (Icc (0 : ℝ) 1))
    (.of_forall h)

/-- **The averaged free energy is close to the free energy.** The perturbation of the size `s` and
the additional energy `N δ u R`, for `0 ≤ u ≤ 1`, increase the mean of `log ∑ exp` by at most
`N δ + s²`. -/
theorem integral_integral_teacherMeanLogZ_le (hfm : Measurable (uncurry f)) {K : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ : Fin N → ℤˣ)
    [Nonempty nonTeacher[N, τ]] (ψ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ u in Icc (0 : ℝ) 1, parameterMean[ν, M, N, f, τ, fun x => ψ x + δ * u * x, s] ≤
      ∫ z, Real.log (∑ σ : nonTeacher[N, τ], Real.exp (residualEnergy[N, f, τ, z, σ.val] +
        N * ψ overlap[N, τ, σ.val])) ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N]) +
          (N * δ + s ^ 2) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hi := integrable_integral_teacherMeanLogZ_add_mul (ν := ν) hfm hK hN M τ ψ hs δ
  have h0 := (integrable_teacherMeanLogZ_and_integral_mem_Icc (ν := ν) hfm hK hN M τ ψ hs).2.2
  refine (setIntegral_mono_on hi (integrable_const _) measurableSet_Icc fun u hu => ?_).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])
  have h1 := (le_abs_self _).trans (abs_integral_teacherMeanLogZ_add_mul_sub_le (ν := ν) hfm hK hN M
    τ ψ hs (δ * u) 0)
  have h2 : (N : ℝ) * |δ * u - 0| ≤ N * δ := by
    rw [sub_zero, abs_of_nonneg (mul_nonneg hδ hu.1)]
    gcongr
    exact mul_le_of_le_one_right hδ hu.2
  simp only [zero_mul, add_zero] at h1
  linarith

end Average

end SpinGlasses
