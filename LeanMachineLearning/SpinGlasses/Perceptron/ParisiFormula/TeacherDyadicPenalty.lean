/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherIncrementAverage
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.ParameterSelection
import LeanMachineLearning.ForMathlib.Probability.Gibbs.DyadicPenalty
import LeanMachineLearning.ForMathlib.Topology.SubseqTendsto
import LeanMachineLearning.ForMathlib.Analysis.Calculus.QuadraticTaylor
import LeanMachineLearning.ForMathlib.Analysis.Convex.DerivLimitSupremum
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherFreeEnergyLimit
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherOverlapConcentration
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The increments of the free energy with a teacher, on average over dyadic penalties

Consider the Ising perceptron with a teacher, and let `R` be the overlap with the teacher. The bound
for the increments of the free energy (`TeacherIncrementAverage.lean`) needs an additional energy
that forces `R` to be close to a number `s₀`. This file uses the penalty `N a (R - s₀)²`, and shows
that it does not change the bound, on average over the strengths `a = 2 K₀, 4 K₀, …, 2 ^ J K₀`.

The free energy is convex in `a`, so `a ⟨(R - s₀)²⟩` is at most twice its decrease between `a / 2`
and `a`. These decreases have a sum that depends neither on `J` nor on `K₀`. Hence the average of
the penalties over the `J` strengths is at most a constant divided by `J`.

## Main results

* `SpinGlasses.eventually_le_sum_integral_teacher_increments`: the lower bound for the increments,
  on average over the strengths `a` and over a small linear energy.

## References

* OpenAI, *The free energy of the Ising random perceptron*, 2026, Section 7, treats the case without
  a teacher. The version with a teacher is not in that paper.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

/-- The energy per spin that penalizes the distance of the overlap from `s₀`, of the strength `A`.
-/
scoped notation "penalty[" A ", " s₀ "]" => (fun r : ℝ => -(A * (r - s₀) ^ 2))

variable {Θ : Type} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- The free energies per spin with the additional energy `N (ψ(R) + x R)` have the convex limit
`p x`, for every `x`, and for `|x| ≤ 1` also with one more spin and two more patterns. -/
private structure HasTeacherFreeEnergyLimit {ι : Type*} (ν : Measure Θ) (M N : ι → ℕ)
    (f : Θ → ℝ → ℝ) (τ : ∀ i, Fin (N i) → ℤˣ) (z₀ : ι → ℤˣ) (ψ : ℝ → ℝ) (l : Filter ι)
    (p : ℝ → ℝ) : Prop where
  convexOn : ConvexOn ℝ univ p
  tendsto (x : ℝ) :
    Tendsto (fun i => linearMeanLogZ[ν, M i, N i, f, τ i, ψ, x] / N i) l (𝓝 (p x))
  tendsto_succ (x : ℝ) (hx : |x| ≤ 1) : Tendsto (fun i =>
    (∫ z, Real.log (∑ σ : nonTeacher[N i + 1, addSpin[τ i, z₀ i]], Real.exp (
      residualEnergy[N i + 1, f, addSpin[τ i, z₀ i], z, σ.val] + (N i + 1) * (
        ψ overlap[N i + 1, addSpin[τ i, z₀ i], σ.val] +
          x * overlap[N i + 1, addSpin[τ i, z₀ i], σ.val])))
        ∂(Measure.pi fun _ : Fin (M i + 2) => typedPatternLaw[ν, N i + 1])) / (N i + 1)) l
          (𝓝 (p x))

/-- **The increments at almost every strength of the linear energy.** Along a sequence of systems
for which the free energies per spin converge to `p`, the bound with the overlap `p' (δ u)` holds
for almost every `u ∈ [0, 1]`, because the convex function `p` is differentiable except at countably
many points. -/
private theorem ae_differentiableAt_and_eventually_le_meanIncrement {ι : Type*} {l : Filter ι}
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
    (hs₀ : |s₀| + ρ < 1) (hgap : ∀ x ∈ Icc (-1 : ℝ) 1, ρ < |x - s₀| →
      ψ x + (2 * (K * (α + 1)) + Real.log 2 + 3) ≤ ψ s₀)
    {p : ℝ → ℝ} (hp : HasTeacherFreeEnergyLimit ν M N f τ z₀ ψ l p)
    {c : ℝ} (hc : ∀ m, |m - s₀| ≤ ρ → ∀ q, IsMonotonePath 1 q → ((c - (Real.log 2 +
      α * ∫ θ, monotonePathRecursion (f θ) 1
        (fun u => max ((q u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), DifferentiableAt ℝ p (δ * u) ∧ ∀ ε > 0, ∀ᶠ i in l,
      c + ψ (deriv p (δ * u)) - δ - ε ≤
        meanIncrement[ν, M i, N i, f, τ i, z₀ i, fun x => ψ x + δ * u * x, s i, s' i, α] := by
  obtain ⟨hconv, hp, hp'⟩ := hp
  have hcount := (hconv.countable_not_differentiableAt.preimage
    (mul_right_injective₀ hδ.ne')).ae_notMem (volume.restrict (Icc (0 : ℝ) 1))
  filter_upwards [hcount, ae_restrict_mem measurableSet_Icc] with u hu hu01
  have hd : DifferentiableAt ℝ p (δ * u) := by simpa using hu
  refine ⟨hd, fun ε hε => ?_⟩
  have ht0 : 0 ≤ δ * u := mul_nonneg hδ.le hu01.1
  have htδ : δ * u ≤ δ := mul_le_of_le_one_right hδ.le hu01.2
  have hnear : ∀ᶠ x in 𝓝 (δ * u), |x| ≤ 1 := (continuous_abs.tendsto (δ * u)).eventually_le_const
    (by rw [abs_of_nonneg ht0]; linarith)
  have h := eventually_le_integral_teacher_increments_of_differentiableAt (ν := ν) (t := δ * u) hN
    hα hτ hfm hf hR hD hK hψ hs hs' hst hMs hss hsN hρ hs₀ (fun x hx hxρ => ?_) (.of_forall hp)
    (hnear.mono fun x hx => by simpa using hp' x hx) hd hc hε
  · filter_upwards [h] with i hi
    rw [abs_of_nonneg ht0] at hi
    exact le_trans (by linarith) hi
  · have h1 : x - s₀ ≤ 2 := by linarith [hx.2, neg_abs_le s₀]
    have h2 : δ * u * (x - s₀) ≤ 2 := by nlinarith
    linarith [hgap x hx hxρ]

omit [MeasurableSpace Θ] in
/-- **The free energy with a penalty.** Let `|t| ≤ 1` and `|f| ≤ K`. The energy of the patterns with
the linear energy `N t R` and the penalty `N a (R - s₀)²` has a `log ∑ exp` between
`-N (K r + 2)` and `N (K r + 1 + log 2)`, if `a` is small compared to `N²`. For the lower bound one
uses a configuration with an overlap close to `s₀`. -/
private theorem log_sum_exp_penalty_mem_Icc [Nonempty Θ] {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K)
    {r a s₀ t : ℝ} (ha : 0 ≤ a) (ht : |t| ≤ 1) {N M : ℕ} (hN : N ≠ 0) (hM : (M : ℝ) / N ≤ r)
    (hs₀ : |s₀| + 2 / N < 1) (haN : a * (2 / N) ^ 2 ≤ 1) (τ : Fin N → ℤˣ)
    (z : Fin M → Θ × (Fin N → ℝ)) :
    Real.log (∑ σ : nonTeacher[N, τ], Real.exp (residualEnergy[N, f, τ, z, σ.val] +
      N * (t * overlap[N, τ, σ.val]) - N * (a * (overlap[N, τ, σ.val] - s₀) ^ 2))) ∈
        Icc (-(N * (K * r) + 2 * N)) (N * (K * r) + N + N * Real.log 2) := by
  have hN' : (0 : ℝ) < N := by positivity
  have h2 : 0 < 2 / (N : ℝ) := by positivity
  obtain ⟨σ₀, hσ₀⟩ := exists_overlap_mem_Icc hN τ (abs_le.1 (by linarith : |s₀| ≤ 1))
  have hd : |overlap[N, τ, σ₀] - s₀| ≤ 2 / N := abs_le.2 ⟨by linarith [hσ₀.1], by linarith [hσ₀.2]⟩
  have hσ1 : |overlap[N, τ, σ₀]| < 1 := by linarith [abs_sub_abs_le_abs_sub overlap[N, τ, σ₀] s₀]
  have : Nonempty nonTeacher[N, τ] := ⟨⟨σ₀, hσ1⟩⟩
  have hKM : M * K ≤ N * (K * r) := by
    linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hN').1 hM)
      ((abs_nonneg _).trans (hK (Classical.arbitrary Θ) 0))]
  have hX (σ : nonTeacher[N, τ]) :
      |residualEnergy[N, f, τ, z, σ.val] + N * (t * overlap[N, τ, σ.val])| ≤ N * (K * r) + N := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_residualEnergy_le hK _ _ z).trans hKM) ?_)
    rw [abs_mul, Nat.abs_cast, abs_mul]
    exact mul_le_of_le_one_right hN'.le ((mul_le_mul ht (abs_le.2 (overlap_mem_Icc _ _))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hpos := Finset.sum_pos (fun (σ : nonTeacher[N, τ]) _ => Real.exp_pos
    (residualEnergy[N, f, τ, z, σ.val] + N * (t * overlap[N, τ, σ.val]) -
      N * (a * (overlap[N, τ, σ.val] - s₀) ^ 2))) Finset.univ_nonempty
  constructor
  · have hD := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (sq_le_sq₀ (abs_nonneg _) h2.le |>.2 hd) ha).trans haN) hN'.le
    rw [sq_abs] at hD
    rw [Real.le_log_iff_exp_le hpos]
    refine le_trans (Real.exp_le_exp.2 ?_) (Finset.single_le_sum
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ (⟨σ₀, hσ1⟩ : nonTeacher[N, τ])))
    linarith [neg_le_of_abs_le (hX ⟨σ₀, hσ1⟩)]
  · refine (Real.log_le_log hpos (Finset.sum_le_card_nsmul _ _ (Real.exp (N * (K * r) + N))
      fun σ _ => Real.exp_le_exp.2 ((sub_le_self _ (by positivity)).trans
        (le_of_abs_le (hX σ))))).trans ?_
    rw [nsmul_eq_mul, Real.log_mul (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 Finset.univ_nonempty))
      (Real.exp_pos _).ne', Real.log_exp, Finset.card_univ]
    linarith [log_card_nonTeacher_le τ]

/-- **The penalty is small on average over dyadic strengths.** Let `t` be the strength of the linear
energy with `|t| ≤ 1`, and consider the penalties `2 ^ (j + 1) K₀ (R - s₀)²` for `j < J`. The sum of
their mean Gibbs averages, each in the system with this penalty, has a bound that depends neither on
`J` nor on `K₀`, if `N` is large. -/
private theorem sum_integral_integral_penalty_le (hfm : Measurable (uncurry f)) {K : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K) {r K₀ s₀ t : ℝ} (hK₀ : 0 ≤ K₀) (ht : |t| ≤ 1) (J : ℕ) {N M : ℕ}
    (hN : N ≠ 0) (hM : (M : ℝ) / N ≤ r) (hs₀ : |s₀| + 2 / N < 1)
    (hNJ : 2 ^ J * K₀ * (2 / N) ^ 2 ≤ 1) (τ : Fin N → ℤˣ) [Nonempty nonTeacher[N, τ]] :
    ∑ j : Fin J, ∫ z, ∫ σ : nonTeacher[N, τ],
        2 ^ ((j : ℕ) + 1) * K₀ * (overlap[N, τ, σ.val] - s₀) ^ 2
      ∂(Measure.count.tilted fun σ : nonTeacher[N, τ] => teacherEnergy[N, f, τ,
        fun x => -(2 ^ ((j : ℕ) + 1) * K₀ * (x - s₀) ^ 2) + t * x, 0, fun _ => 0, z, σ.val])
          ∂teacherLaw[ν, M, N] ≤ 2 * (2 * (K * r) + Real.log 2 + 3) := by
  have hN' : (0 : ℝ) < N := by positivity
  let X : (Fin M → Θ × (Fin N → ℝ)) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) → nonTeacher[N, τ] → ℝ :=
    fun z σ => residualEnergy[N, f, τ, z.1, σ.val] + N * (t * overlap[N, τ, σ.val])
  let D : nonTeacher[N, τ] → ℝ := fun σ => N * (K₀ * (overlap[N, τ, σ.val] - s₀) ^ 2)
  have hXi (σ : nonTeacher[N, τ]) (c : ℝ) : Integrable (fun z => X z σ - c * D σ)
      teacherLaw[ν, M, N] := by
    simpa only [X, add_sub_assoc] using integrable_residualEnergy_add hfm hK ν M τ σ.val
      (Q := tensorField[N]) (integrable_const (N * (t * overlap[N, τ, σ.val]) - c * D σ))
  have hZ (c : ℝ) : Integrable (fun z => Real.log (∑ σ, Real.exp (X z σ - c * D σ)))
    teacherLaw[ν, M, N] := integrable_log_sum_exp fun σ => hXi σ c
  have hX (σ : nonTeacher[N, τ]) := by simpa using hXi σ 0
  have h := sum_integral_integral_count_tilted_two_pow_mul_le (P := teacherLaw[ν, M, N]) (X := X)
    (D := fun _ => D) (fun σ => (hX σ).aemeasurable) (by simpa using hZ 0)
    (fun _ => integrable_const _) J
  -- the two free energies
  have := ν.nonempty_of_neZero
  have e (c : ℝ) (σ : nonTeacher[N, τ]) :
      c * D σ = N * (c * K₀ * (overlap[N, τ, σ.val] - s₀) ^ 2) := by
    simp only [D]
    ring
  have hJ := one_le_pow₀ (one_le_two (α := ℝ)) (n := J)
  have hup (z : (Fin M → Θ × (Fin N → ℝ)) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ)) :=
    (log_sum_exp_penalty_mem_Icc (a := 1 * K₀) hK (by positivity) ht hN hM hs₀
      (le_trans (by gcongr) hNJ) τ z.1).2
  have hlow (z : (Fin M → Θ × (Fin N → ℝ)) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ)) :=
    (log_sum_exp_penalty_mem_Icc (a := 2 ^ J * K₀) hK (by positivity) ht hN hM hs₀ hNJ τ z.1).1
  simp only [← e] at hup hlow
  have h1 := integral_mono (hZ 1) (integrable_const _) hup
  have h2 := integral_mono (integrable_const _) (hZ (2 ^ J)) hlow
  rw [integral_const, probReal_univ, one_smul] at h1 h2
  simp only [one_mul] at h1
  refine le_of_mul_le_mul_left ?_ hN'
  refine le_trans (le_of_eq ?_) (h.trans (by linarith))
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∫ z, ∫ σ, 2 ^ (j + 1) * D σ
    ∂Measure.count.tilted (fun σ => X z σ - 2 ^ (j + 1) * D σ) ∂teacherLaw[ν, M, N]),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [← integral_const_mul]
  congr 1
  · congr 1
    funext σ
    simp [X, D]
    ring
  · funext σ
    simp only [D]
    ring

/-- **The sum of the penalties at the limiting overlaps.** In the situation of
`sum_integral_integral_penalty_le`, the overlaps concentrate at `p j' t`, where `p j` is the limit
of the free energies per spin with the `j`-th penalty. -/
private theorem sum_penalty_deriv_le {ι : Type*} {l : Filter ι} [l.NeBot] {N M : ι → ℕ}
    {τ : ∀ i, Fin (N i) → ℤˣ} [∀ i, Nonempty nonTeacher[N i, τ i]] (hN : Tendsto N l atTop)
    (hfm : Measurable (uncurry f)) {K r : ℝ} (hK : ∀ θ x, |f θ x| ≤ K)
    (hM : ∀ᶠ i in l, (M i : ℝ) / N i ≤ r) {K₀ s₀ t : ℝ} (hK₀ : 0 ≤ K₀) (hs₀ : |s₀| < 1)
    (ht : |t| ≤ 1) {J : ℕ} {p : Fin J → ℝ → ℝ} (hd : ∀ j, DifferentiableAt ℝ (p j) t)
    (hp : ∀ (j : Fin J) x, Tendsto (fun i => linearMeanLogZ[ν, M i, N i, f, τ i,
      penalty[2 ^ ((j : ℕ) + 1) * K₀, s₀], x] / N i) l (𝓝 (p j x))) :
    ∑ j : Fin J, 2 ^ ((j : ℕ) + 1) * K₀ * (deriv (p j) t - s₀) ^ 2 ≤
      4 * (2 * (K * r) + Real.log 2 + 3) := by
  have hNr : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have h2N := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hNr
  have hG (j : Fin J) := tendsto_integral_integral_sq_overlap_teacher_sub_deriv (ν := ν) hN hM hfm
    hK (τ := τ) penalty[2 ^ ((j : ℕ) + 1) * K₀, s₀] (s := fun _ => 0) (fun _ => le_rfl) (by simp)
    (y := fun _ _ => 0) (by simp) (.of_forall (hp j)) (hd j)
  have hlim := ((tendsto_finsetSum Finset.univ fun j _ =>
    (hG j).const_mul (2 * (2 ^ ((j : ℕ) + 1) * K₀))).add_const
      (2 * (2 * (2 * (K * r) + Real.log 2 + 3))))
  refine (ge_of_tendsto hlim ?_).trans_eq (by
    simp only [mul_zero, Finset.sum_const_zero, zero_add]
    ring)
  filter_upwards [hN.eventually_ne_atTop 0, hM,
    ((tendsto_const_nhds (x := |s₀|)).add h2N).eventually_lt_const (by simpa using hs₀),
    ((h2N.pow 2).const_mul (2 ^ J * K₀)).eventually_le_const (u := 1) (by simp)]
    with i h0 h1 h2 h3
  have hB := sum_integral_integral_penalty_le (ν := ν) hfm hK hK₀ ht J h0 h1 h2 h3 (τ i)
  have hj (j : Fin J) := mul_le_mul_of_nonneg_left (sq_sub_le_two_mul_integral_integral_add
    (P := teacherLaw[ν, M i, N i]) (H := fun z (σ : nonTeacher[N i, τ i]) => teacherEnergy[N i, f,
      τ i, fun x => -(2 ^ ((j : ℕ) + 1) * K₀ * (x - s₀) ^ 2) + t * x, 0, fun _ => 0, z, σ.val])
    (fun σ => (measurable_perturbedTeacherEnergy hfm (N i) (M i) (τ i)
      (fun x => -(2 ^ ((j : ℕ) + 1) * K₀ * (x - s₀) ^ 2) + t * x) 0 (fun _ => 0)
        σ.val).aemeasurable)
    (fun σ => overlap[N i, τ i, σ.val]) (deriv (p j) t) s₀)
    (by positivity : 0 ≤ 2 ^ ((j : ℕ) + 1) * K₀)
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  simp only [integral_const_mul] at hB
  have e (a x y : ℝ) : a * (2 * x + 2 * y) = 2 * a * x + 2 * (a * y) := by ring
  refine le_trans (le_of_eq ?_) (add_le_add_right (mul_le_mul_of_nonneg_left hB zero_le_two) _)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => e _ _ _

/-- The penalties `2 ^ (j + 1) K₀ (x - s₀)²` have a first-order expansion, and their values at a
distance larger than `ρ` from `s₀` are at least `G`, if this holds for `2 K₀ (x - s₀)²`. -/
private theorem dyadic_penalty_bounds {K₀ ρ G : ℝ} (s₀ : ℝ) (hG : 0 ≤ G) (hρ : 0 < ρ)
    (hK₀ : G ≤ 2 * K₀ * ρ ^ 2) : 0 ≤ K₀ ∧ ∀ j : ℕ,
      (∀ x ∈ Icc (-1 : ℝ) 1, ∀ x' ∈ Icc (-1 : ℝ) 1,
        |-(2 ^ (j + 1) * K₀ * (x' - s₀) ^ 2) - -(2 ^ (j + 1) * K₀ * (x - s₀) ^ 2) -
          -(2 * (2 ^ (j + 1) * K₀) * (x - s₀)) * (x' - x)| ≤ 2 ^ (j + 1) * K₀ * (x' - x) ^ 2) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, ρ < |x - s₀| →
        -(2 ^ (j + 1) * K₀ * (x - s₀) ^ 2) + G ≤ -(2 ^ (j + 1) * K₀ * (s₀ - s₀) ^ 2) := by
  have hK : 0 ≤ K₀ :=
    nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (2 * ρ ^ 2) * K₀) (by positivity)
  refine ⟨hK, fun j => ⟨fun x _ x' _ => ?_, fun x _ hx => ?_⟩⟩
  · rw [← abs_of_nonneg (by positivity : 0 ≤ 2 ^ (j + 1) * K₀ * (x' - x) ^ 2), ← abs_neg]
    exact le_of_eq (congrArg _ (by ring))
  · have h1 : ρ ^ 2 ≤ (x - s₀) ^ 2 := by
      rw [← sq_abs (x - s₀)]
      exact pow_le_pow_left₀ hρ.le hx.le 2
    have h2 : (2 : ℝ) * K₀ ≤ 2 ^ (j + 1) * K₀ :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two j.succ_ne_zero) hK
    have h3 := mul_le_mul h2 h1 (sq_nonneg ρ) (by positivity)
    rw [sub_self, zero_pow two_ne_zero, mul_zero, neg_zero]
    linarith

/-- The bound of `eventually_le_sum_integral_teacher_increments` along systems for which the free
energies per spin converge, for all `J` penalties. -/
private theorem eventually_le_sum_integral_teacher_increments_of_tendsto {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot]
    {N M : ι → ℕ} {τ : ∀ i, Fin (N i) → ℤˣ} {z₀ : ι → ℤˣ}
    {R D K K₀ α ρ s₀ : ℝ} {s s' : ι → ℝ} (hN : Tendsto N l atTop)
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α)) [∀ i, Nonempty nonTeacher[N i, τ i]]
    (hτ : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)), addSpin[τ i, z₀ i] ∘ π = addSpin[τ i, z₀ i])
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hK : ∀ θ x, |f θ x| ≤ K) (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) (hρ : 0 < ρ)
    (hs₀ : |s₀| + ρ < 1) (hK₀ : 2 * (K * (α + 1)) + Real.log 2 + 3 ≤ 2 * K₀ * ρ ^ 2)
    {c : ℝ} (hc : ∀ m, |m - s₀| ≤ ρ → ∀ q, IsMonotonePath 1 q → ((c - (Real.log 2 +
      α * ∫ θ, monotonePathRecursion (f θ) 1
        (fun u => max ((q u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q)
    {J : ℕ} (hJ : J ≠ 0) {p : Fin J → ℝ → ℝ}
    (hp : ∀ j : Fin J, HasTeacherFreeEnergyLimit ν M N f τ z₀
      penalty[2 ^ ((j : ℕ) + 1) * K₀, s₀] l (p j))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, c - 4 * (2 * (K * (α + 1)) + Real.log 2 + 3) / J - δ - ε ≤
      (J : ℝ)⁻¹ * ∑ j : Fin J, ∫ u in Icc (0 : ℝ) 1, meanIncrement[ν, M i, N i, f, τ i, z₀ i,
        fun x => -(2 ^ ((j : ℕ) + 1) * K₀ * (x - s₀) ^ 2) + δ * u * x, s i, s' i, α] := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK ν.nonempty_of_neZero.some 0)
  have hα0 : 0 ≤ α := ge_of_tendsto' hα fun i => by positivity
  have hG0 : 0 ≤ 2 * (K * (α + 1)) + Real.log 2 + 3 := by positivity
  obtain ⟨hK₀0, hb⟩ := dyadic_penalty_bounds s₀ hG0 hρ hK₀
  have hae (j : Fin J) := ae_differentiableAt_and_eventually_le_meanIncrement (ν := ν) hN hα hτ hfm
    hf hR hD hK (hb j).1 hs hs' hst hMs hss hsN hρ hs₀ (hb j).2 (hp j) hc hδ hδ1
  choose C hC using fun j : Fin J => exists_eventually_forall_neg_le_meanIncrement (ν := ν) τ z₀ hN
    hα hfm hf hR hD hK (hb j).1 hs hs' hss hsN hδ hδ1
  have hJ' : (0 : ℝ) < J := by positivity
  have hint (i) (hi : N i ≠ 0) (j : Fin J) : IntegrableOn (fun u => meanIncrement[ν, M i, N i, f,
      τ i, z₀ i, fun x => -(2 ^ ((j : ℕ) + 1) * K₀ * (x - s₀) ^ 2) + δ * u * x, s i, s' i, α])
        (Icc (0 : ℝ) 1) :=
    ((continuous_integral_teacher_increments hfm hK hi _ _ _ penalty[2 ^ ((j : ℕ) + 1) * K₀, s₀]
      (hs i) (hs' i) α).comp (continuous_const_mul δ)).integrableOn_Icc
  have key := eventually_sub_le_integral_of_ae_forall_eventually (l := l)
    (μ := volume.restrict (Icc (0 : ℝ) 1)) (A := fun i u => (J : ℝ)⁻¹ * ∑ j : Fin J,
      meanIncrement[ν, M i, N i, f, τ i, z₀ i,
        fun x => -(2 ^ ((j : ℕ) + 1) * K₀ * (x - s₀) ^ 2) + δ * u * x, s i, s' i, α])
    (P := c - 4 * (2 * (K * (α + 1)) + Real.log 2 + 3) / J - δ) (m := (J : ℝ)⁻¹ * ∑ j, -C j)
    ?_ ?_ ?_ hε
  · filter_upwards [key, hN.eventually_ne_atTop 0] with i hi h0
    rwa [integral_const_mul, integral_finsetSum _ fun j _ => hint i h0 j] at hi
  · filter_upwards [hN.eventually_ne_atTop 0] with i h0
    exact (integrable_finsetSum _ fun j _ => hint i h0 j).const_mul _
  · filter_upwards [eventually_all.2 hC] with i hi
    refine (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun u hu => ?_)
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hi j u hu) (by positivity)
  · filter_upwards [ae_all_iff.2 hae, ae_restrict_mem measurableSet_Icc] with u hu hu01 ε' hε'
    have hbud := sum_penalty_deriv_le (ν := ν) (t := δ * u) hN hfm hK
      (hα.eventually_le_const (lt_add_one α)) hK₀0 (by linarith)
      (abs_le.2 ⟨by nlinarith [hu01.1], by nlinarith [hu01.1, hu01.2]⟩) (fun j => (hu j).1)
      fun j => (hp j).tendsto
    filter_upwards [eventually_all.2 fun j => (hu j).2 ε' hε'] with i hi
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hi j
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hJ'.le))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    obtain ⟨S, hS⟩ : ∃ S,
        ∑ j : Fin J, 2 ^ ((j : ℕ) + 1) * K₀ * (deriv (p j) (δ * u) - s₀) ^ 2 = S := ⟨_, rfl⟩
    rw [hS] at hbud ⊢
    rw [← sub_nonneg]
    have h2 := mul_nonneg (inv_nonneg.2 hJ'.le) (sub_nonneg.2 hbud)
    refine h2.trans_eq ?_
    field_simp
    ring

/-- **The increments on average over dyadic penalties.** Give the configurations the additional
energy `N (δ u R - 2 ^ (j + 1) K₀ (R - s₀)²)`, where `u` is uniform on `[0, 1]` and `j < J`. The
increment for one more spin plus `α` times the increment for one more pattern is, on average over
the parameters of the perturbation, over `u` and over `j`, asymptotically at least `c - C / J - δ`.
Here `c` is at most the variational expression for every overlap `m` with `|m - s₀| ≤ ρ`, and `C`
does not depend on `J`. The penalties do not appear in this expression, because they are small on
average over `j`. No concentration of the overlap is assumed. -/
theorem eventually_le_sum_integral_teacher_increments {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated]
    {N M : ι → ℕ} {τ : ∀ i, Fin (N i) → ℤˣ} {z₀ : ι → ℤˣ}
    {R D K K₀ α ρ s₀ : ℝ} {s s' : ι → ℝ} (hN : Tendsto N l atTop)
    (hα : Tendsto (fun i => (M i : ℝ) / N i) l (𝓝 α))
    (hτ : ∀ i, ∀ π : Equiv.Perm (Fin (N i + 1)), addSpin[τ i, z₀ i] ∘ π = addSpin[τ i, z₀ i])
    (hfm : Measurable (uncurry f)) (hf : ∀ θ, ContDiff ℝ 3 (f θ))
    (hR : ∀ θ x, R < ‖x‖ → f θ x = 0) (hD : ∀ θ x, ‖iteratedDeriv 3 (f θ) x‖ ≤ D)
    (hK : ∀ θ x, |f θ x| ≤ K) (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, 0 ≤ s' i) (hst : Tendsto s l atTop)
    (hMs : Tendsto (fun i => M i / s i ^ 4) l (𝓝 0))
    (hss : Tendsto (fun i => s' i ^ 2 - s i ^ 2) l (𝓝 0))
    (hsN : Tendsto (fun i => s i ^ 2 / ((N i : ℝ) + 1)) l (𝓝 0)) (hρ : 0 < ρ)
    (hs₀ : |s₀| + ρ < 1) (hK₀ : 2 * (K * (α + 1)) + Real.log 2 + 3 ≤ 2 * K₀ * ρ ^ 2)
    {c : ℝ} (hc : ∀ m, |m - s₀| ≤ ρ → ∀ q, IsMonotonePath 1 q → ((c - (Real.log 2 +
      α * ∫ θ, monotonePathRecursion (f θ) 1
        (fun u => max ((q u - m ^ 2) / (1 - m ^ 2)) 0) ∂ν) : ℝ) : EReal) ≤
          stepPathConjugate (fun k ζ h => magnetizationFieldFunctional k ζ h m) q)
    {J : ℕ} (hJ : J ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, c - 4 * (2 * (K * (α + 1)) + Real.log 2 + 3) / J - δ - ε ≤
      (J : ℝ)⁻¹ * ∑ j : Fin J, ∫ u in Icc (0 : ℝ) 1, meanIncrement[ν, M i, N i, f, τ i, z₀ i,
        fun x => -(2 ^ ((j : ℕ) + 1) * K₀ * (x - s₀) ^ 2) + δ * u * x, s i, s' i, α] := by
  by_contra hcon
  obtain ⟨n, hn, hev⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually (hN.eventually_ge_atTop 4))
  have hne (j : ℕ) : Nonempty nonTeacher[N (n j), τ (n j)] :=
    nonempty_nonTeacher_of_four_le (hev j).2 (τ (n j))
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK ν.nonempty_of_neZero.some 0)
  have hα0 : 0 ≤ α := ge_of_tendsto' (hα.comp hn) fun i => by dsimp only [comp_apply]; positivity
  have hG0 : 0 ≤ 2 * (K * (α + 1)) + Real.log 2 + 3 := by positivity
  obtain ⟨hK₀0, hb⟩ := dyadic_penalty_bounds s₀ hG0 hρ hK₀
  -- one subsequence for all penalties
  obtain ⟨k, hk, hp⟩ := exists_strictMono_forall_of_finite
    (P := fun (j : Fin J) (k : ℕ → ℕ) => ∃ p : ℝ → ℝ, HasTeacherFreeEnergyLimit ν
      (fun i => M (n (k i))) (fun i => N (n (k i))) f (fun i => τ (n (k i)))
        (fun i => z₀ (n (k i))) penalty[2 ^ ((j : ℕ) + 1) * K₀, s₀] atTop p)
    (fun j k k' hk' ⟨p, h1, h2, h3⟩ => ⟨p, h1, fun x => (h2 x).comp hk'.tendsto_atTop,
      fun x hx => (h3 x hx).comp hk'.tendsto_atTop⟩) fun j k hk => by
      obtain ⟨b, -, hψL⟩ := exists_forall_abs_le_mul_abs_sub_of_abs_sub_sub_le
        (Metric.isBounded_Icc (-1 : ℝ) 1) (hb j).1
      have hnk := hn.comp hk.tendsto_atTop
      obtain ⟨k', p, hk', h⟩ := exists_subseq_tendsto_teacher_free_energy (ν := ν) (T := 1)
        (ρ := |s₀| + ρ) hfm hf hR hD hK hs₀ (fun x hx x' hx' => (hψL x hx x' hx').1)
        (lt_add_of_pos_right _ hρ) (fun x hx hxρ => by
          linarith [(hb j).2 x hx (by linarith [abs_sub_abs_le_abs_sub x s₀])]) 2
        (N := fun i => N (n (k i))) (M := fun i => M (n (k i))) (hN.comp hnk)
        ((hα.comp hnk).eventually_le_const (lt_add_one α)) (fun i => τ (n (k i)))
        fun i => z₀ (n (k i))
      exact ⟨k', hk', p, h.1, h.2.1, h.2.2⟩
  choose p hp using hp
  have hnk : Tendsto (fun j => n (k j)) atTop l := hn.comp hk.tendsto_atTop
  obtain ⟨j, hj⟩ := (eventually_le_sum_integral_teacher_increments_of_tendsto (ν := ν)
    (N := fun j => N (n (k j))) (M := fun j => M (n (k j))) (τ := fun j => τ (n (k j)))
    (z₀ := fun j => z₀ (n (k j))) (s := fun j => s (n (k j))) (s' := fun j => s' (n (k j)))
    (hN.comp hnk) (hα.comp hnk) (fun j => hτ (n (k j))) hfm hf hR hD hK (fun j => hs _)
    (fun j => hs' _) (hst.comp hnk) (hMs.comp hnk) (hss.comp hnk) (hsN.comp hnk) hρ hs₀ hK₀ hc hJ hp
    hδ hδ1 hε).exists
  exact (hev (k j)).1 hj

end SpinGlasses
