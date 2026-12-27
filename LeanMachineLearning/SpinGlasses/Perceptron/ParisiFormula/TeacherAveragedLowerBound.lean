/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIncrementSum
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherOverlapConcentration
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTiltedComparison
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import LeanMachineLearning.ForMathlib.Analysis.Cesaro
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivLimitSupremum
import LeanMachineLearning.ForMathlib.Analysis.TwoParameterGrowth
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ParameterSelection
import LeanMachineLearning.ForMathlib.Probability.Gibbs.RestrictedReplicaLimit
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.RandomActivationLowerBound
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFreeEnergyLimit

/-!
# The lower bound for the free energy with a teacher and an additional energy

Consider the Ising perceptron with a teacher, with `N` spins, `M` patterns and the additional energy
`N ψ(R)`, where `R` is the overlap with the teacher. Let `M / N → α`. This file proves that the free
energy per spin is asymptotically at least the infimum, over the paths `q` and the overlaps
`m ∈ [-ρ, ρ]`, of
`log 2 + S(q) + ψ m + α ∫ V_{f θ}(max ((q - m²) / (1 - m²)) 0) dν(θ)`,
where `S(q)` is the conjugate of the field functional at the magnetization `m`. The function `ψ` is
so small for `|R| > ρ` that these overlaps do not matter.

The bound for the increments of the free energy (`TeacherIncrementSum.lean`) needs that `R`
concentrates at a number. With the further energy `N t R` this holds for almost every `t`, namely
where the limit `p` of the free energies is differentiable, but `p` depends on a subsequence. So the
bound is proved on average over `t ∈ [0, δ]`. The further energy changes the free energy per spin by
at most `δ`. The sum of the increments over the sizes of the system then gives the bound.

## Main results

* `SpinGlasses.measureReal_lt_abs_overlap_teacher_le`: the Gibbs mass of `|R| > ρ` is exponentially
  small.
* `SpinGlasses.eventually_le_integral_teacher_increments_of_differentiableAt`: the bound for the
  increments at a `t` where `p` is differentiable.
* `SpinGlasses.eventually_le_integral_integral_teacher_increments`: the bound for the increments on
  average over `t`.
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

variable {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} {ν : Measure Θ} [IsProbabilityMeasure ν]

omit [MeasurableSpace Θ] in
/-- **The Gibbs mass of the large overlaps is exponentially small.** Let `|f| ≤ K` and `M ≤ r N`.
Let the additional energy be `N ψ(R)`, where `ψ` is Lipschitz with the constant `b`, and is smaller
for `|R| > ρ` than at `s₀` by the gap `2 K r + log 2 + 1`. Then the configurations with `|R| > ρ`
have at most the mass `exp (2 b - N)`, for every value `z` of the patterns. -/
theorem measureReal_lt_abs_overlap_teacher_le [Nonempty Θ] {K r ρ b s₀ : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K)
    {ψ : ℝ → ℝ} (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1, |ψ x' - ψ x| ≤ b * |x' - x|)
    (hρ : ρ < 1) (hgap : ∀ x ∈ Icc (-1 : ℝ) 1, ρ < |x| →
      ψ x + (2 * (K * r) + Real.log 2 + 1) ≤ ψ s₀)
    {N M : ℕ} (hN : N ≠ 0) (hM : (M : ℝ) / N ≤ r) (hs₀ : |s₀| + 2 / N ≤ ρ) (τ : Fin N → ℤˣ)
    (z : Fin M → Θ × (Fin N → ℝ)) :
    (Measure.count.tilted fun σ : nonTeacher[N, τ] =>
      residualEnergy[N, f, τ, z, σ.val] + N * ψ overlap[N, τ, σ.val]).real
        {σ | ρ < |overlap[N, τ, σ.val]|} ≤ Real.exp (2 * b - N) := by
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
    have h : |residualEnergy[N, f, τ, z, σ]| ≤ M * K := (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ K fun _ _ => hK _ _).trans_eq (by simp))
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK (Classical.arbitrary Θ) 0)
    linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hN').1 hM) hK0]
  refine (real_count_tilted_le_card_mul_exp_neg _ (a₀ := ⟨σ₀, hσ1⟩)
    (g := N * (Real.log 2 + 1) - 2 * b) fun σ hσ => ?_).trans ?_
  · have h1 := mul_le_mul_of_nonneg_left (hgap _ (overlap_mem_Icc τ σ.val) hσ) hN'.le
    have h3 := (hψ _ hs1 _ (overlap_mem_Icc τ σ₀)).trans (mul_le_mul_of_nonneg_left hd hb)
    have h4 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h3) hN'.le
    have h5 : (N : ℝ) * -(b * (2 / N)) = -(2 * b) := by field_simp
    linarith [le_of_abs_le (hH σ.val), neg_le_of_abs_le (hH σ₀)]
  · have hcard : (Fintype.card nonTeacher[N, τ] : ℝ) ≤ Real.exp (N * Real.log 2) := by
      have h := log_card_spin_configurations (ι := Fin N)
      rw [Fintype.card_fin] at h
      rw [← h, Real.exp_log (by positivity)]
      exact Nat.cast_le.2 (Fintype.card_subtype_le _)
    calc _ ≤ Real.exp (N * Real.log 2) * Real.exp (-(N * (Real.log 2 + 1) - 2 * b)) := by gcongr
      _ = Real.exp (2 * b - N) := by rw [← Real.exp_add]; ring_nf

/-- **The derivative of the limiting free energy is at most `ρ` in absolute value.** -/
theorem abs_deriv_teacher_free_energy_le {ι : Type*} {l : Filter ι} [l.NeBot]
    {N M : ι → ℕ} (hN : Tendsto N l atTop) {K r ρ b s₀ : ℝ} (hM : ∀ᶠ i in l, (M i : ℝ) / N i ≤ r)
    (hfm : Measurable (uncurry f)) (hK : ∀ θ x, |f θ x| ≤ K) (τ : ∀ i, Fin (N i) → ℤˣ)
    [∀ i, Nonempty nonTeacher[N i, τ i]]
    {ψ : ℝ → ℝ} (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1, |ψ x' - ψ x| ≤ b * |x' - x|)
    (hρ : ρ < 1) (hs₀ : |s₀| < ρ) {p : ℝ → ℝ} {t : ℝ}
    (hgap : ∀ x ∈ Icc (-1 : ℝ) 1, ρ < |x| →
      ψ x + t * x + (2 * (K * r) + Real.log 2 + 1) ≤ ψ s₀ + t * s₀)
    (hp : ∀ᶠ x in 𝓝 t, Tendsto (fun i =>
      (∫ z, Real.log (∑ σ : nonTeacher[N i, τ i], Real.exp (residualEnergy[N i, f, τ i, z, σ.val] +
        N i * (ψ overlap[N i, τ i, σ.val] + x * overlap[N i, τ i, σ.val])))
          ∂(Measure.pi fun _ : Fin (M i) => typedPatternLaw[ν, N i])) / N i) l (𝓝 (p x)))
    (hd : DifferentiableAt ℝ p t) : |deriv p t| ≤ ρ := by
  have h := tendsto_integral_integral_sq_overlap_teacher_sub_deriv (ν := ν) hN hM hfm hK (τ := τ) ψ
    (s := fun _ => 0) (fun _ => le_rfl) (by simp) (y := fun _ _ => 0) (by simp) hp hd
  have := ν.nonempty_of_neZero
  have hNr : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have h2 := (tendsto_const_nhds (x := |s₀|)).add
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hNr)
  rw [add_zero] at h2
  have h3 := Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left l (2 * (b + |t|))
    (tendsto_neg_atTop_atBot.comp hNr))
  refine abs_le_of_tendsto_integral_sq_sub_count_tilted (P := fun i => teacherLaw[ν, M i, N i])
    (H := fun i z (σ : nonTeacher[N i, τ i]) =>
      teacherEnergy[N i, f, τ i, fun r => ψ r + t * r, 0, fun _ => 0, z, σ.val])
    (D := fun i σ => overlap[N i, τ i, σ.val]) (K := 1) (fun i σ =>
      measurable_perturbedTeacherEnergy hfm (N i) (M i) (τ i) (fun r => ψ r + t * r) 0 (fun _ => 0)
        σ.val) (fun i σ => abs_le.2 (overlap_mem_Icc _ _)) h ?_
  filter_upwards [hN.eventually_ne_atTop 0, hM, h2.eventually_le_const hs₀,
    h3.eventually_le_const one_half_pos] with i hi hMi hsi hexp z
  have hG := measureReal_lt_abs_overlap_teacher_le hK (ψ := fun r => ψ r + t * r)
    (b := b + |t|) (fun x hx x' hx' => ?_) hρ hgap hi hMi hsi (τ i) z.1
  · refine le_trans ?_ (hG.trans hexp)
    simp
  · calc |ψ x' + t * x' - (ψ x + t * x)| = |(ψ x' - ψ x) + t * (x' - x)| := by ring_nf
      _ ≤ b * |x' - x| + |t| * |x' - x| := (abs_add_le _ _).trans
          (add_le_add (hψ x hx x' hx') (abs_mul _ _).le)
      _ = (b + |t|) * |x' - x| := by ring

section Average

variable {Θ : Type} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- The mean of `log ∑ exp` over the parameters of the perturbation. -/
local notation "parameterMean[" ν ", " M ", " N ", " f ", " τ ", " ψ ", " s "]" =>
  ∫ y, teacherMeanLogZ[ν, M, N, f, τ, ψ, s, y] ∂uniformParameters[ℕ]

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
  simpa using norm_integral_le_of_norm_le_const
    (ae_forall_abs_le_two_uniformParameters.mono fun y hy => h y hy)

private theorem integral_sub_add_mul_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b c d : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ)
    (hd : Integrable d μ) (α : ℝ) : ∫ y, (a y - b y + α * (c y - d y)) ∂μ =
      ∫ y, a y ∂μ - ∫ y, b y ∂μ + α * (∫ y, c y ∂μ - ∫ y, d y ∂μ) := by
  rw [integral_add (f := fun y => a y - b y) (g := fun y => α * (c y - d y)) (ha.sub hb)
    ((hc.sub hd).const_mul α), integral_sub ha hb, integral_const_mul, integral_sub hc hd]

/-- Two more patterns do not change the limit of the number of patterns per spin. -/
private theorem tendsto_natCast_add_two_div {ι : Type*} {l : Filter ι} {N M : ι → ℕ} {α : ℝ}
    (hN : Tendsto N l atTop) (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α)) :
    Tendsto (fun i => ((M i + 2 : ℕ) : ℝ) / N i) l (𝓝 α) := by
  simpa [add_mul, div_eq_mul_inv] using hα.add ((tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp hN)).const_mul 2)

/-- **The increments at a strength where the limit is differentiable.** Let `p x` be the limit of
the free energies per spin with the additional energy `N (ψ(R) + x R)`, for `x` near `t`, both for
`N i` spins and `M i` patterns and for one more spin and two more patterns. If `p` is differentiable
at `t`, then the overlap with the teacher concentrates at `p' t`, and `|p' t| ≤ ρ < 1`. So the sum
of the increments, averaged over the parameters of the perturbation, is asymptotically at least
`c - |t|`, if `c` is at most the variational expression for `ψ` at every `m ∈ [-ρ, ρ]`. -/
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
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) (hρ : ρ < 1) (hs₀ : |s₀| < ρ)
    {t : ℝ} (hgap : ∀ x ∈ Icc (-1 : ℝ) 1, ρ < |x| →
      ψ x + t * x + (2 * (K * (α + 1)) + Real.log 2 + 1) ≤ ψ s₀ + t * s₀) {p : ℝ → ℝ}
    (hp : ∀ᶠ x in 𝓝 t, Tendsto (fun i =>
      (∫ z, Real.log (∑ σ : nonTeacher[N i, τ i], Real.exp (residualEnergy[N i, f, τ i, z, σ.val] +
        N i * (ψ overlap[N i, τ i, σ.val] + x * overlap[N i, τ i, σ.val])))
          ∂(Measure.pi fun _ : Fin (M i) => typedPatternLaw[ν, N i])) / N i) l (𝓝 (p x)))
    (hp' : ∀ᶠ x in 𝓝 t, Tendsto (fun i =>
      (∫ z, Real.log (∑ σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]], Real.exp (
        residualEnergy[N i + 1, f, addSpin[τ i, z₀ i], z, σ.val] + ((N i + 1 : ℕ) : ℝ) *
          (ψ overlap[N i + 1, addSpin[τ i, z₀ i], σ.val] +
            x * overlap[N i + 1, addSpin[τ i, z₀ i], σ.val])))
          ∂(Measure.pi fun _ : Fin (M i + 2) => typedPatternLaw[ν, N i + 1])) /
            ((N i + 1 : ℕ) : ℝ)) l (𝓝 (p x)))
    (hd : DifferentiableAt ℝ p t)
    {c : ℝ} (hc : ∀ m, |m| ≤ ρ → ∀ q, IsMonotonePath 1 q → ((c - (Real.log 2 + ψ m +
      α * ∫ θ, monotonePathRecursion (f θ) 1
        (fun u => max ((q u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, c - |t| - ε ≤ ∫ y,
      (teacherMeanLogZ[ν, M i + 2, N i + 1, f, addSpin[τ i, z₀ i], fun x => ψ x + t * x, s' i, y] -
        teacherMeanLogZ[ν, M i + 2, N i, f, τ i, fun x => ψ x + t * x, s i, y] +
      α * (teacherMeanLogZ[ν, M i + 1, N i, f, τ i, fun x => ψ x + t * x, s i, y] -
        teacherMeanLogZ[ν, M i, N i, f, τ i, fun x => ψ x + t * x, s i, y]))
          ∂uniformParameters[ℕ] := by
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  have hNr : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hN1 : Tendsto (fun i => N i + 1) l atTop := (tendsto_add_atTop_nat 1).comp hN
  have hM := hα.eventually_le_const (lt_add_one α)
  have hM' : ∀ᶠ i in l, ((M i + 2 : ℕ) : ℝ) / ((N i + 1 : ℕ) : ℝ) ≤ α + 1 := by
    filter_upwards [(tendsto_natCast_add_two_div hN hα).eventually_le_const (lt_add_one α),
      hN.eventually_ne_atTop 0] with i hi h0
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
  have hm := abs_deriv_teacher_free_energy_le hN hM hfm hK τ
    (fun x hx x' hx' => (hψb x hx x' hx').1) hρ hs₀ hgap hp hd
  refine (eventually_le_integral_teacher_increments (L := L) hN hα hτ hfm hf hR hD
    (ψ := fun x => ψ x + t * x) (ψ' := fun x => ψ' x + t) (fun x hx x' hx' => ?_) hs hs' hst hMs
    hss hsN (hm.trans_lt hρ) (fun n hn y hy => ⟨?_, ?_⟩) (c := c - |t|) (fun q hq => ?_) hε)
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
      (mul_le_of_le_one_right (abs_nonneg t) (hm.trans hρ.le)))).trans (neg_abs_le _)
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
    ∫ y, (teacherMeanLogZ[ν, M + 2, N + 1, f, addSpin[τ, z₀], ψ, s', y] -
        teacherMeanLogZ[ν, M + 2, N, f, τ, ψ, s, y] +
      α * (teacherMeanLogZ[ν, M + 1, N, f, τ, ψ, s, y] -
        teacherMeanLogZ[ν, M, N, f, τ, ψ, s, y])) ∂uniformParameters[ℕ] =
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
    Continuous fun t : ℝ => ∫ y,
      (teacherMeanLogZ[ν, M + 2, N + 1, f, addSpin[τ, z₀], fun x => ψ x + t * x, s', y] -
        teacherMeanLogZ[ν, M + 2, N, f, τ, fun x => ψ x + t * x, s, y] +
      α * (teacherMeanLogZ[ν, M + 1, N, f, τ, fun x => ψ x + t * x, s, y] -
        teacherMeanLogZ[ν, M, N, f, τ, fun x => ψ x + t * x, s, y])) ∂uniformParameters[ℕ] := by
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
        s ^ 2 / ((N : ℝ) + 1) ≤ 1 → -C ≤ ∫ y,
          (teacherMeanLogZ[ν, M + 2, N + 1, f, addSpin[τ, z₀], ψ, s', y] -
            teacherMeanLogZ[ν, M + 2, N, f, τ, ψ, s, y] +
          α * (teacherMeanLogZ[ν, M + 1, N, f, τ, ψ, s, y] -
            teacherMeanLogZ[ν, M, N, f, τ, ψ, s, y])) ∂uniformParameters[ℕ] := by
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

/-- The bound of `eventually_le_integral_integral_teacher_increments`, if the free energies per spin
with the additional energy `N (ψ(R) + x R)` have the same limit `p x` for the systems with `N i` and
with `N i + 1` spins. The convex function `p` is differentiable at almost every `x`. -/
private theorem eventually_le_integral_integral_teacher_increments_of_convexOn {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {N M : ι → ℕ} {τ : ∀ i, Fin (N i) → ℤˣ} {z₀ : ι → ℤˣ}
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
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) (hρ : ρ < 1) (hs₀ : |s₀| < ρ)
    (hgap : ∀ x ∈ Icc (-1 : ℝ) 1, ρ < |x| →
      ψ x + (2 * (K * (α + 1)) + Real.log 2 + 3) ≤ ψ s₀)
    {p : ℝ → ℝ} (hconv : ConvexOn ℝ univ p) (hp : ∀ x, Tendsto (fun i =>
      (∫ z, Real.log (∑ σ : nonTeacher[N i, τ i], Real.exp (residualEnergy[N i, f, τ i, z, σ.val] +
        N i * (ψ overlap[N i, τ i, σ.val] + x * overlap[N i, τ i, σ.val])))
          ∂(Measure.pi fun _ : Fin (M i) => typedPatternLaw[ν, N i])) / N i) l (𝓝 (p x)))
    (hp' : ∀ x, |x| ≤ 1 → Tendsto (fun i =>
      (∫ z, Real.log (∑ σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]], Real.exp (
        residualEnergy[N i + 1, f, addSpin[τ i, z₀ i], z, σ.val] + (N i + 1) * (
          ψ overlap[N i + 1, addSpin[τ i, z₀ i], σ.val] +
            x * overlap[N i + 1, addSpin[τ i, z₀ i], σ.val])))
          ∂(Measure.pi fun _ : Fin (M i + 2) => typedPatternLaw[ν, N i + 1])) / (N i + 1)) l
            (𝓝 (p x)))
    {c : ℝ} (hc : ∀ m, |m| ≤ ρ → ∀ q, IsMonotonePath 1 q → ((c - (Real.log 2 + ψ m +
      α * ∫ θ, monotonePathRecursion (f θ) 1
        (fun u => max ((q u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, c - δ - ε ≤ ∫ u in Icc (0 : ℝ) 1, ∫ y,
      (teacherMeanLogZ[ν, M i + 2, N i + 1, f, addSpin[τ i, z₀ i], fun x => ψ x + δ * u * x,
          s' i, y] -
        teacherMeanLogZ[ν, M i + 2, N i, f, τ i, fun x => ψ x + δ * u * x, s i, y] +
      α * (teacherMeanLogZ[ν, M i + 1, N i, f, τ i, fun x => ψ x + δ * u * x, s i, y] -
        teacherMeanLogZ[ν, M i, N i, f, τ i, fun x => ψ x + δ * u * x, s i, y]))
          ∂uniformParameters[ℕ] := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  rcases l.eq_or_neBot with rfl | _
  · exact eventually_bot
  obtain ⟨b, hψb, -⟩ := exists_forall_abs_le_mul_abs_sub_of_abs_sub_sub_le
    (Metric.isBounded_Icc (-1 : ℝ) 1) hψ
  obtain ⟨C, hC⟩ := exists_forall_neg_le_integral_teacher_increments (ν := ν) hfm hf hR hD hK
    (ge_of_tendsto' hα fun i => by positivity) (α + 1) L (b + 1)
  refine eventually_sub_le_integral_of_ae_forall_eventually (m := -C) ?_ ?_ ?_ hε
  · filter_upwards [hN.eventually_ne_atTop 0] with i hi
    exact ((continuous_integral_teacher_increments hfm hK hi _ _ _ ψ (hs i) (hs' i) α).comp
      (continuous_const_mul δ)).integrableOn_Icc
  · filter_upwards [hN.eventually_ge_atTop 4,
      (tendsto_natCast_add_two_div hN hα).eventually_le_const (lt_add_one α),
      hss.abs.eventually_le_const (u := 1) (by simp), hsN.eventually_le_const one_pos]
      with i h0 h1 h2 h3
    refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu => ?_)
    refine hC (fun x => ψ x + δ * u * x) (fun x => ψ' x + δ * u) (fun x hx x' hx' => ?_)
      (fun x hx => ?_) _ _ h0 h1 _ _ _ _ (hs i) (hs' i) h2 h3
    · convert hψ x hx x' hx' using 2
      ring
    · have h4 : |δ * u| ≤ 1 := abs_le.2 ⟨by nlinarith [hu.1], by nlinarith [hu.1, hu.2]⟩
      have h5 : |δ * u * x| ≤ 1 := (abs_mul _ _).trans_le
        ((mul_le_mul h4 (abs_le.2 hx) (abs_nonneg x) zero_le_one).trans_eq (one_mul 1))
      exact ⟨(abs_add_le _ _).trans (add_le_add (hψb x hx).1 h5),
        (abs_add_le _ _).trans (add_le_add (hψb x hx).2 h4)⟩
  · have hcount := (hconv.countable_not_differentiableAt.preimage
      (mul_right_injective₀ hδ.ne')).ae_notMem (volume.restrict (Icc (0 : ℝ) 1))
    filter_upwards [hcount, ae_restrict_mem measurableSet_Icc] with u hu hu01 ε' hε'
    have ht0 : 0 ≤ δ * u := mul_nonneg hδ.le hu01.1
    have htδ : δ * u ≤ δ := mul_le_of_le_one_right hδ.le hu01.2
    have hnear : ∀ᶠ x in 𝓝 (δ * u), |x| ≤ 1 := (continuous_abs.tendsto (δ * u)).eventually_le_const
      (by rw [abs_of_nonneg ht0]; linarith)
    have h := eventually_le_integral_teacher_increments_of_differentiableAt (ν := ν) (t := δ * u) hN
      hα hτ hfm hf hR hD hK hψ hs hs' hst hMs hss hsN hρ hs₀ (fun x hx hxρ => ?_) (.of_forall hp)
      (hnear.mono fun x hx => by simpa using hp' x hx) (by simpa using hu) hc hε'
    · filter_upwards [h] with i hi
      rw [abs_of_nonneg ht0] at hi
      exact le_trans (by linarith) hi
    · nlinarith [hgap x hx hxρ, hx.1, hx.2, abs_le.1 (hs₀.trans hρ).le]

/-- **The increments on average over the strength of a linear energy.** Add the energy `N t R` with
`t = δ u`, for `u` uniform on `[0, 1]`. The mean of the increment for one more spin plus `α` times
the increment for one more pattern, over the parameters of the perturbation and over `u`, is
asymptotically at least `c - δ`. Here `c` is at most the variational expression for `ψ` at every
overlap `m ∈ [-ρ, ρ]` with the teacher. No concentration of this overlap is assumed: along a
subsequence it holds for almost every `u`. -/
theorem eventually_le_integral_integral_teacher_increments {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {N M : ι → ℕ} {τ : ∀ i, Fin (N i) → ℤˣ} {z₀ : ι → ℤˣ}
    {R D K L α ρ s₀ : ℝ} {ψ ψ' : ℝ → ℝ} {s s' : ι → ℝ} (hN : Tendsto N l atTop)
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α))
    (hτ : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)), addSpin[τ i, z₀ i] ∘ π = addSpin[τ i, z₀ i])
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hK : ∀ θ x, |f θ x| ≤ K)
    (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
      |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2)
    (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) (hρ : ρ < 1) (hs₀ : |s₀| < ρ)
    (hgap : ∀ x ∈ Icc (-1 : ℝ) 1, ρ < |x| →
      ψ x + (2 * (K * (α + 1)) + Real.log 2 + 3) ≤ ψ s₀)
    {c : ℝ} (hc : ∀ m, |m| ≤ ρ → ∀ q, IsMonotonePath 1 q → ((c - (Real.log 2 + ψ m +
      α * ∫ θ, monotonePathRecursion (f θ) 1
        (fun u => max ((q u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, c - δ - ε ≤ ∫ u in Icc (0 : ℝ) 1, ∫ y,
      (teacherMeanLogZ[ν, M i + 2, N i + 1, f, addSpin[τ i, z₀ i], fun x => ψ x + δ * u * x,
          s' i, y] -
        teacherMeanLogZ[ν, M i + 2, N i, f, τ i, fun x => ψ x + δ * u * x, s i, y] +
      α * (teacherMeanLogZ[ν, M i + 1, N i, f, τ i, fun x => ψ x + δ * u * x, s i, y] -
        teacherMeanLogZ[ν, M i, N i, f, τ i, fun x => ψ x + δ * u * x, s i, y]))
          ∂uniformParameters[ℕ] := by
  by_contra hcon
  obtain ⟨n, hn, hev⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually (hN.eventually_ge_atTop 4))
  have hne (j : ℕ) : Nonempty nonTeacher[N (n j), τ (n j)] :=
    nonempty_nonTeacher_of_four_le (hev j).2 (τ (n j))
  obtain ⟨b, -, hψL⟩ := exists_forall_abs_le_mul_abs_sub_of_abs_sub_sub_le
    (Metric.isBounded_Icc (-1 : ℝ) 1) hψ
  -- one limit for all strengths, along a subsequence
  obtain ⟨k, p, hk, hconv, hp, hp'⟩ := exists_subseq_tendsto_teacher_free_energy (ν := ν) hfm hf hR
    hD hK hρ (fun x hx x' hx' => (hψL x hx x' hx').1) hs₀ (T := 1)
    (fun x hx h => by linarith [hgap x hx h]) 2 (N := fun j => N (n j))
    (M := fun j => M (n j)) (hN.comp hn) ((hα.comp hn).eventually_le_const (lt_add_one α))
    (fun j => τ (n j)) fun j => z₀ (n j)
  have hnk : Tendsto (fun j => n (k j)) atTop l := hn.comp hk.tendsto_atTop
  obtain ⟨j, hj⟩ := (eventually_le_integral_integral_teacher_increments_of_convexOn (ν := ν)
    (N := fun j => N (n (k j))) (M := fun j => M (n (k j))) (τ := fun j => τ (n (k j)))
    (z₀ := fun j => z₀ (n (k j))) (s := fun j => s (n (k j))) (s' := fun j => s' (n (k j)))
    (hN.comp hnk) (hα.comp hnk) (fun j => hτ (n (k j))) hfm hf hR hD hK hψ (fun j => hs _)
    (fun j => hs' _) (hst.comp hnk) (hMs.comp hnk) (hss.comp hnk) (hsN.comp hnk) hρ hs₀ hgap hconv
    hp hp' hc hδ hδ1 hε).exists
  exact (hev (k j)).1 hj

/-- The configuration with all spins equal to `1`, as the teacher. -/
local notation "𝟙[" N "]" => (fun _ : Fin N => (1 : ℤˣ))

private theorem addSpin_one (N : ℕ) : addSpin[𝟙[N], 1] = 𝟙[N + 1] :=
  funext fun i => Fin.lastCases (by simp) (fun j => by simp) i

/-- The mean of `log ∑ exp` with the additional energy `N δ u R` is an integrable function of
`u ∈ [0, 1]`. -/
private theorem integrable_integral_teacherMeanLogZ_add_mul (hfm : Measurable (uncurry f)) {K : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ : Fin N → ℤˣ)
    [Nonempty nonTeacher[N, τ]] (ψ : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) (δ : ℝ) :
    Integrable (fun u => parameterMean[ν, M, N, f, τ, fun x => ψ x + δ * u * x, s])
      (volume.restrict (Icc (0 : ℝ) 1)) :=
  ((continuous_integral_teacherMeanLogZ_add_mul (ν := ν) hfm hK hN M τ ψ hs).comp
    (continuous_const_mul δ)).integrableOn_Icc

/-- The mean of the two increments over the parameters of the perturbation and over the strength of
the linear energy, in terms of the means of `log ∑ exp`. The teacher with the additional spin is
called `τ'`. -/
private theorem integral_integral_teacher_increments_eq (hfm : Measurable (uncurry f)) {K : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ : Fin N → ℤˣ) (z₀ : ℤˣ)
    {τ' : Fin (N + 1) → ℤˣ} (hτ' : addSpin[τ, z₀] = τ')
    [Nonempty nonTeacher[N, τ]] (ψ : ℝ → ℝ) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (α δ : ℝ) :
    ∫ u in Icc (0 : ℝ) 1, ∫ y,
      (teacherMeanLogZ[ν, M + 2, N + 1, f, addSpin[τ, z₀], fun x => ψ x + δ * u * x, s', y] -
        teacherMeanLogZ[ν, M + 2, N, f, τ, fun x => ψ x + δ * u * x, s, y] +
      α * (teacherMeanLogZ[ν, M + 1, N, f, τ, fun x => ψ x + δ * u * x, s, y] -
        teacherMeanLogZ[ν, M, N, f, τ, fun x => ψ x + δ * u * x, s, y])) ∂uniformParameters[ℕ] =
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
private theorem abs_integral_integral_teacherMeanLogZ_succ_pattern_sub_le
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
    simpa using norm_integral_le_of_norm_le_const (ae_forall_abs_le_two_uniformParameters.mono
      fun y hy => (Real.norm_eq_abs _).trans_le (abs_teacherMeanLogZ_succ_pattern_sub_le (ν := ν)
        hfm hK hN M τ (fun x => ψ x + δ * u * x) hs hy))
  simpa using norm_integral_le_of_norm_le_const (μ := volume.restrict (Icc (0 : ℝ) 1))
    (.of_forall h)

/-- **The averaged free energy is close to the free energy.** The perturbation of the size `s` and
the additional energy `N δ u R`, for `0 ≤ u ≤ 1`, increase the mean of `log ∑ exp` by at most
`N δ + s²`. -/
private theorem integral_integral_teacherMeanLogZ_le (hfm : Measurable (uncurry f)) {K : ℝ}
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

/-- **A lower bound for the free energy with a teacher and an additional energy.** Let the teacher
have all spins equal to `1`, and add the energy `N ψ(R)`, where `R` is the overlap with the teacher.
The function `ψ` has a uniform first-order expansion on `[-1, 1]`, and it is much smaller for
`|R| > ρ` than at a point `s₀` with `|s₀| < ρ < 1`. If the number `c` is at most
`log 2 + S(q) + ψ m + α ∫ V_{f θ}(max ((q - m²) / (1 - m²)) 0) dν(θ)` for all paths `q` and all
overlaps `m ∈ [-ρ, ρ]`, then the mean free energy per spin is at least `c - ε` for large `N` and
`M / N` close to `α`. The configurations `±` the teacher are left out. -/
theorem eventually_le_integral_log_sum_exp_nonTeacher {R D K L α ρ s₀ : ℝ} {ψ ψ' : ℝ → ℝ}
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hK : ∀ θ x, |f θ x| ≤ K)
    (hψ : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
      |ψ x' - ψ x - ψ' x * (x' - x)| ≤ L * (x' - x) ^ 2) (hρ : ρ < 1) (hs₀ : |s₀| < ρ)
    (hgap : ∀ x ∈ Icc (-1 : ℝ) 1, ρ < |x| →
      ψ x + (2 * (K * (α + 1)) + Real.log 2 + 3) ≤ ψ s₀)
    {c : ℝ} (hc : ∀ m, |m| ≤ ρ → ∀ q, IsMonotonePath 1 q → ((c - (Real.log 2 + ψ m +
      α * ∫ θ, monotonePathRecursion (f θ) 1
        (fun u => max ((q u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ × ℕ in comap (fun q : ℕ × ℕ => (q.1, (q.2 : ℝ) / q.1)) (atTop ×ˢ 𝓝 α),
      c - ε ≤ (q.1 : ℝ)⁻¹ * ∫ z, Real.log (∑ σ : nonTeacher[q.1, 𝟙[q.1]], Real.exp (
        residualEnergy[q.1, f, 𝟙[q.1], z, σ.val] + q.1 * ψ overlap[q.1, 𝟙[q.1], σ.val]))
          ∂(Measure.pi fun _ : Fin q.2 => typedPatternLaw[ν, q.1]) := by
  obtain ⟨s, hs0, hst, hs4, hs2⟩ := exists_tendsto_atTop_and_tendsto_sq_sub_sq
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ε / 5 :=
    ⟨min (1 / 2) (ε / 5), by positivity, (min_le_left _ _).trans_lt (by norm_num), min_le_right _ _⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK ν.nonempty_of_neZero.some 0)
  have hne (n : ℕ) (hn : ¬ n < 4) : Nonempty nonTeacher[n, 𝟙[n]] :=
    nonempty_nonTeacher_of_four_le (not_lt.1 hn) _
  -- the averaged free energy as a function of two integers
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℕ → ℝ, ∀ n m, Φ n m = ∫ u in Icc (0 : ℝ) 1,
    parameterMean[ν, m, n, f, 𝟙[n], fun x => ψ x + δ * u * x, s n] := ⟨_, fun _ _ => rfl⟩
  let F : ℕ → ℕ → ℝ := fun n m => if n < 4 then 0 else Φ n m
  have hFB (n m) : |F n (m + 1) - F n m| ≤ K := by
    by_cases hn : n < 4
    · simpa [F, hn] using hK0
    · have := hne n hn
      simp only [F, ite_eq_right hn, hΦ]
      exact abs_integral_integral_teacherMeanLogZ_succ_pattern_sub_le hfm hK (by omega) m 𝟙[n] ψ
        (hs0 n) δ
  set l : Filter (ℕ × ℕ) := comap (fun q : ℕ × ℕ => (q.1, (q.2 : ℝ) / q.1)) (atTop ×ˢ 𝓝 α) with hl
  rcases l.eq_or_neBot with hbot | _
  · rw [hbot]
    exact eventually_bot
  obtain ⟨h1, h2⟩ := tendsto_prod_iff'.1 (hl ▸ tendsto_comap : Tendsto _ l _)
  have hα : 0 ≤ α := ge_of_tendsto' h2 fun q => by positivity
  have hF : ∀ᶠ q in l, c - δ - ε / 5 ≤
      F (q.1 + 1) (q.2 + 2) - F q.1 (q.2 + 2) + α * (F q.1 (q.2 + 1) - F q.1 q.2) := by
    obtain ⟨h3, h4⟩ := tendsto_perturbation_strength_comap α (squeeze_zero
      (fun n => by have := hs0 n; positivity) (fun n => by have := hs0 n; gcongr; linarith) hs4)
      hs2 hl
    have : l.IsCountablyGenerated := by rw [hl]; infer_instance
    filter_upwards [eventually_le_integral_integral_teacher_increments (ν := ν) (l := l)
      (N := fun q => q.1) (M := fun q => q.2) (τ := fun q => 𝟙[q.1]) (z₀ := fun _ => 1) h1 h2
      (fun q π => by rw [addSpin_one]; rfl) hfm hf hR hD hK hψ (fun q => hs0 q.1)
      (fun q => hs0 (q.1 + 1)) (hst.comp h1) h3 (hs2.comp h1) h4 hρ hs₀ hgap hc hδ hδ1
      (by positivity : 0 < ε / 5), h1.eventually_ge_atTop 4] with q hq hq4
    have := hne q.1 (by omega)
    simp only [F, ite_eq_right (by omega : ¬ q.1 < 4), ite_eq_right (by omega : ¬ q.1 + 1 < 4), hΦ]
    exact hq.trans_eq (integral_integral_teacher_increments_eq hfm hK (by omega) q.2 𝟙[q.1] 1
      (addSpin_one q.1) ψ (hs0 q.1) (hs0 (q.1 + 1)) α δ)
  filter_upwards [Eventually.sub_le_inv_mul_of_le_add_mul hα hl hFB 2 hF
      (by positivity : 0 < ε / 5), h1.eventually_ge_atTop 4,
    h1.eventually ((Tendsto.div_natCast_of_tendsto_sub (u := fun n => s n ^ 2)
      hs2).eventually_le_const (by positivity : 0 < ε / 5))] with q hq hq4 hsq
  have := hne q.1 (by omega)
  have hq0 : (0 : ℝ) < q.1 := by exact_mod_cast (by omega : 0 < q.1)
  have h2 := integral_integral_teacherMeanLogZ_le (ν := ν) hfm hK (N := q.1) (by omega) q.2 𝟙[q.1] ψ
    (hs0 q.1) hδ.le
  simp only [F, ite_eq_right (by omega : ¬ q.1 < 4), hΦ] at hq
  have h3 := hq.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hq0.le))
  rw [mul_add, mul_add, inv_mul_cancel_left₀ hq0.ne', inv_mul_eq_div _ (s q.1 ^ 2)] at h3
  linarith

end Average

end SpinGlasses
