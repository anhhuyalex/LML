/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherSpinAverages
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableExponentialConcentration
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedIndependentTerms
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExpMax
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FreeEnergyParameterDerivative
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ObservableDerivativeInterval
import LeanMachineLearning.SpinGlasses.Basic
import LeanMachineLearning.SpinGlasses.Panchenko.ParisiFormula.PerturbedFreeEnergy

/-!
# The overlap with the teacher concentrates

The energy of the perceptron with a teacher contains the term `N (ψ(R) + x R)`, where `R` is the
overlap with the teacher and `x` is a real parameter. Let `p x` be the limit of the free energies
per spin. At every `t` where `p` is differentiable, the overlap `R` is close to the number `p' t`
under the Gibbs measure with the coefficient `t`. The limit `p` is convex, so this excludes only
countably many `t`.

A small perturbation of the energy, as in the proof of the Ghirlanda–Guerra identities, does not
change `p`. So one `t` serves for all parameters of the perturbation.

## Main results

* `SpinGlasses.teacher_free_energy_perturbation_bounds`: the effect of the perturbation on the mean
  free energy, and the fluctuations of the free energy.
* `SpinGlasses.tendsto_integral_integral_sq_overlap_teacher_sub_deriv`: the overlap with the teacher
  converges to `p' t` in mean square.
* `SpinGlasses.exists_tendsto_measure_overlap_teacher_sub_deriv`: the Gibbs mass of the overlaps
  at a distance `ε` from `p' t` is exponentially small, with a probability that tends to `1`.

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Theorem 3.8, has the
  argument for a Gaussian term of the energy. The version for the overlap with a teacher is not in
  the book.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology
open scoped Matrix

namespace SpinGlasses

open scoped IsingPerturbation

variable {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} {ν : Measure Θ} [IsProbabilityMeasure ν]

/-- The perturbation changes the mean free energy by at most `s²`, and the free energy of the
perceptron with a teacher deviates from its mean by at most `2 s + √(M e^K)` on average. The
additional energy `h` is not random. -/
theorem teacher_free_energy_perturbation_bounds (hfm : Measurable (uncurry f)) {K : ℝ}
    (hK : ∀ θ x, |f θ x| ≤ K) {N : ℕ} (hN : N ≠ 0) (M : ℕ) (τ : Fin N → ℤˣ) {S : Type*} [Fintype S]
    (σ : S → Fin N → ℤˣ) (h : S → ℝ) {s : ℝ} (hs : 0 ≤ s) {y : ℕ → ℝ}
    (hy : ∀ q, |y q| ≤ 2) {φ : (Fin M → Θ × (Fin N → ℝ)) × (∀ q : ℕ, (Fin (q + 1) → Fin N) → ℝ) →
      ℝ}
    (hφ : ∀ z, φ z = Real.log (∑ a, Real.exp (residualEnergy[N, f, τ, z.1, σ a] +
      (perturbation[N, s, y, σ a, z.2] + h a)))) :
    |∫ z, φ z ∂teacherLaw[ν, M, N] - ∫ z, Real.log (∑ a, Real.exp (
        residualEnergy[N, f, τ, z, σ a] + h a))
          ∂(Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])| ≤ s ^ 2 ∧
      ∫ z, |φ z - ∫ z', φ z' ∂teacherLaw[ν, M, N]| ∂teacherLaw[ν, M, N] ≤
        2 * s + √(M * Real.exp K) := by
  rcases isEmpty_or_nonempty S with _ | _
  · simpa [hφ] using And.intro (sq_nonneg s) (by positivity : 0 ≤ 2 * s + √(M * Real.exp K))
  have hb : Summable fun q : ℕ => s * (1 / 2 : ℝ) ^ (q + 1) :=
    ((summable_nat_add_iff 1).2 summable_geometric_two).mul_left s
  have hb0 (q : ℕ) : 0 ≤ s * (1 / 2 : ℝ) ^ (q + 1) := by positivity
  have hc (a : S) (q : ℕ) : tensor[N, σ a, q] ⬝ᵥ tensor[N, σ a, q] = 1 := by
    rw [tensor_dotProduct_tensor, inv_mul_units_dotProduct_self (by simp) (Nat.cast_ne_zero.2 hN),
      one_pow]
  have hi (a : S) := (integrable_residualEnergy hfm hK ν M τ (σ a)).add
    (integrable_const (h a))
  have hφ' (z) : φ z = Real.log (∑ a, Real.exp (residualEnergy[N, f, τ, z.1, σ a] + h a +
      perturbation[N, s, y, σ a, z.2])) := by simp only [hφ, add_assoc, add_comm (h _)]
  have hsum := (hasSum_sq_mul_half_pow_succ s).tsum_eq
  constructor
  · obtain ⟨-, h1, h2⟩ := integral_log_sum_exp_perturbation_mem_Icc
      (P₀ := Measure.pi fun _ : Fin M => typedPatternLaw[ν, N])
      (H := fun z a => residualEnergy[N, f, τ, z, σ a] + h a) (fun a => (hi a).aemeasurable)
      (integrable_log_sum_exp hi) hb hb0 hc hy
    simp only [hsum] at h1 h2
    simp only [hφ']
    exact abs_le.2 ⟨by linarith [sq_nonneg s], by linarith [sq_nonneg s]⟩
  · have hm (a : S) : Measurable fun x : Θ × (Fin N → ℝ) =>
        f x.1 residualField[N, τ, overlap[N, τ, σ a], σ a, x.2] :=
      hfm.comp (g := uncurry f) (by fun_prop :
        Measurable fun x : Θ × (Fin N → ℝ) => (x.1,
          residualField[N, τ, overlap[N, τ, σ a], σ a, x.2]))
    have hle (a : S) (x : Θ × (Fin N → ℝ)) :
        Real.exp |f x.1 residualField[N, τ, overlap[N, τ, σ a], σ a, x.2]| ≤ Real.exp K :=
      Real.exp_le_exp.2 (hK _ _)
    have hie (a : S) : Integrable (fun x : Θ × (Fin N → ℝ) => Real.exp
        |f x.1 residualField[N, τ, overlap[N, τ, σ a], σ a, x.2]|) typedPatternLaw[ν, N] :=
      .of_bound (continuous_abs.measurable.comp (hm a)).exp.aestronglyMeasurable (Real.exp K)
        (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hle a x)
    refine (integral_abs_log_sum_exp_independent_terms_perturbation_sub_le
      (μ := fun _ : Fin M => typedPatternLaw[ν, N]) (fun _ a => hm a) (fun _ a => hie a)
      (C := fun _ => Real.exp K) (fun _ a => (integral_mono (hie a) (integrable_const _)
        (hle a)).trans_eq (by simp)) h hb hb0 hc hy fun z => ?_).trans ?_
    · simp only [hφ', add_comm (h _)]
    · simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine add_le_add_left ((Real.sqrt_le_left (by positivity)).2 ?_) _
      nlinarith [sq_nonneg s]

/-- The bound for the fluctuations of the free energy is small compared with the number of spins. -/
private theorem tendsto_two_mul_add_sqrt_div {ι : Type*} {l : Filter ι} {N M : ι → ℕ}
    (hN : Tendsto N l atTop) {r : ℝ} (hM : ∀ᶠ i in l, (M i : ℝ) / N i ≤ r) {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hsN : Tendsto (fun i => s i ^ 2 / N i) l (𝓝 0)) {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun i => (2 * s i + √(M i * C)) / N i) l (𝓝 0) := by
  have hNr : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have h1 : Tendsto (fun i => (1 + s i ^ 2) / N i + √(r * C / N i)) l (𝓝 0) := by
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hNr).add hsN
    simpa [add_div] using h2.add ((tendsto_const_nhds (x := r * C)).div_atTop hNr).sqrt
  refine squeeze_zero' (.of_forall fun i => div_nonneg (add_nonneg (mul_nonneg zero_le_two (hs i))
    (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)) ?_ h1
  filter_upwards [hN.eventually_ne_atTop 0, hM] with i hi hM
  rw [add_div]
  refine add_le_add (by gcongr; nlinarith [sq_nonneg (s i - 1)]) (Real.le_sqrt_of_sq_le ?_)
  rw [div_pow, Real.sq_sqrt (by positivity)]
  calc _ = (M i : ℝ) / N i * C / N i := by field_simp
    _ ≤ _ := by gcongr

/-- **The perturbation does not change the limit of the free energies per spin,** and the
fluctuations of the free energy are small compared with the number of spins. The additional energy
`h` is not random. -/
private theorem tendsto_perturbed_teacher_free_energy {ι : Type*} {l : Filter ι} {N M : ι → ℕ}
    (hN : Tendsto N l atTop) {r : ℝ} (hM : ∀ᶠ i in l, (M i : ℝ) / N i ≤ r)
    (hfm : Measurable (uncurry f)) {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) {τ : ∀ i, Fin (N i) → ℤˣ}
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) (hsN : Tendsto (fun i => s i ^ 2 / N i) l (𝓝 0))
    {y : ι → ℕ → ℝ} (hy : ∀ i q, |y i q| ≤ 2) (h : ∀ i, nonTeacher[N i, τ i] → ℝ)
    {φ : ∀ i, (Fin (M i) → Θ × (Fin (N i) → ℝ)) × (∀ q : ℕ, (Fin (q + 1) → Fin (N i)) → ℝ) → ℝ}
    (hφ : ∀ i z, φ i z = Real.log (∑ σ : nonTeacher[N i, τ i], Real.exp (
      residualEnergy[N i, f, τ i, z.1, σ.val] + (perturbation[N i, s i, y i, σ.val, z.2] + h i σ))))
    {L : ℝ} (hL : Tendsto (fun i => (∫ z, Real.log (∑ σ : nonTeacher[N i, τ i], Real.exp (
      residualEnergy[N i, f, τ i, z, σ.val] + h i σ))
        ∂(Measure.pi fun _ : Fin (M i) => typedPatternLaw[ν, N i])) / N i) l (𝓝 L)) :
    Tendsto (fun i => (∫ z, φ i z ∂teacherLaw[ν, M i, N i]) / N i) l (𝓝 L) ∧
      Tendsto (fun i => (∫ z, |φ i z - ∫ z', φ i z' ∂teacherLaw[ν, M i, N i]|
        ∂teacherLaw[ν, M i, N i]) / N i) l (𝓝 0) := by
  have h0 : ∀ᶠ i in l, N i ≠ 0 := hN.eventually_ne_atTop 0
  have hbd (i) (hi : N i ≠ 0) := teacher_free_energy_perturbation_bounds (ν := ν) hfm hK hi (M i)
    (τ i) (fun σ : nonTeacher[N i, τ i] => σ.val) (h i) (hs i) (hy i) (hφ i)
  constructor
  · refine tendsto_of_tendsto_of_dist hL (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (h0.mono fun i hi => ?_) hsN)
    rw [dist_comm, Real.dist_eq, ← sub_div]
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hbd i hi).1 (Nat.cast_nonneg _)
  · exact squeeze_zero' (.of_forall fun i => div_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (Nat.cast_nonneg _)) (h0.mono fun i hi => div_le_div_of_nonneg_right (hbd i hi).2
        (Nat.cast_nonneg _)) (tendsto_two_mul_add_sqrt_div hN hM hs hsN (Real.exp_pos K).le)

/-- **The overlap with the teacher concentrates at the derivative of the limiting free energy.**
Let `p x` be the limit of the free energies per spin with the additional energy `N (ψ(R) + x R)`,
for `x` near `t`, where `R` is the overlap with the teacher. If `p` is differentiable at `t`, then
for the coefficient `t` the overlap `R` is close to `p' t` in mean square. The model may contain the
perturbation of the size `s i`, with any parameters in `[-2, 2]`. -/
theorem tendsto_integral_integral_sq_overlap_teacher_sub_deriv {ι : Type*} {l : Filter ι}
    {N M : ι → ℕ} (hN : Tendsto N l atTop) {r : ℝ} (hM : ∀ᶠ i in l, (M i : ℝ) / N i ≤ r)
    (hfm : Measurable (uncurry f)) {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) {τ : ∀ i, Fin (N i) → ℤˣ}
    (ψ : ℝ → ℝ) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hsN : Tendsto (fun i => s i ^ 2 / N i) l (𝓝 0)) {y : ι → ℕ → ℝ} (hy : ∀ i q, |y i q| ≤ 2)
    {p : ℝ → ℝ} {t : ℝ} (hp : ∀ᶠ x in 𝓝 t, Tendsto (fun i =>
      (∫ z, Real.log (∑ σ : nonTeacher[N i, τ i], Real.exp (residualEnergy[N i, f, τ i, z, σ.val] +
        N i * (ψ overlap[N i, τ i, σ.val] + x * overlap[N i, τ i, σ.val])))
          ∂(Measure.pi fun _ : Fin (M i) => typedPatternLaw[ν, N i])) / N i) l (𝓝 (p x)))
    (hd : DifferentiableAt ℝ p t) :
    Tendsto (fun i => ∫ z, ∫ σ : nonTeacher[N i, τ i], (overlap[N i, τ i, σ.val] - deriv p t) ^ 2
      ∂(Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
        teacherEnergy[N i, f, τ i, fun r => ψ r + t * r, s i, y i, z, σ.val])
          ∂teacherLaw[ν, M i, N i]) l (𝓝 0) := by
  have hNr : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hN
  have hφ (x : ℝ) {L : ℝ} := tendsto_perturbed_teacher_free_energy (ν := ν) (τ := τ) hN hM hfm hK
    hs hsN hy (fun i σ => N i * (ψ overlap[N i, τ i, σ.val] + x * overlap[N i, τ i, σ.val]))
      (fun _ _ => rfl) (L := L)
  have h0 : ∀ᶠ i in l, N i ≠ 0 := hN.eventually_ne_atTop 0
  have hi (i) (hi : N i ≠ 0) (σ : Fin (N i) → ℤˣ) := integrable_residualEnergy_add hfm hK ν (M i)
    (τ i) σ ((integrable_perturbation hi (hs i) (hy i) σ).add
      (integrable_const (N i * ψ overlap[N i, τ i, σ])))
  have h := tendsto_integral_integral_abs_div_sub_of_hasDerivAt
    (P := fun i => teacherLaw[ν, M i, N i])
    (X := fun i z (σ : nonTeacher[N i, τ i]) => teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val])
    (b := fun i _ σ => N i * overlap[N i, τ i, σ.val]) (n := fun i => N i) (φ := fun i x z =>
      Real.log (∑ σ : nonTeacher[N i, τ i], Real.exp (residualEnergy[N i, f, τ i, z.1, σ.val] +
        (perturbation[N i, s i, y i, σ.val, z.2] +
          N i * (ψ overlap[N i, τ i, σ.val] + x * overlap[N i, τ i, σ.val])))))
    (h0.mono fun i h σ => (hi i h σ.val).aemeasurable)
    (.of_forall fun i σ => integrable_const _)
    (h0.mono fun i h => by
      rcases isEmpty_or_nonempty nonTeacher[N i, τ i] with _ | _
      · simp
      · exact integrable_log_sum_exp fun σ => hi i h σ.val)
    (fun i x z => congrArg Real.log (Finset.sum_congr rfl fun σ _ => congrArg Real.exp (by ring)))
    hNr (hp.mono fun x hp => (hφ x hp).1) (hp.mono fun x hp => (hφ x hp).2) hd.hasDerivAt
  -- the mean square is at most a constant times the mean distance
  refine squeeze_zero' (.of_forall fun i => integral_nonneg fun z => integral_nonneg fun σ =>
    sq_nonneg _) (h0.mono fun i h' => ?_)
      (by simpa only [mul_zero] using h.const_mul (1 + |deriv p t|))
  have hE (z : (Fin (M i) → Θ × (Fin (N i) → ℝ)) × (∀ q : ℕ, (Fin (q + 1) → Fin (N i)) → ℝ)) :
      (fun σ : nonTeacher[N i, τ i] =>
        teacherEnergy[N i, f, τ i, fun r => ψ r + t * r, s i, y i, z, σ.val]) = fun σ =>
        teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val] +
          t * (N i * overlap[N i, τ i, σ.val]) := funext fun σ => by ring
  simp only [hE]
  refine (integral_integral_sq_sub_count_tilted_le (fun σ => ?_) (fun σ =>
    abs_le.2 (overlap_mem_Icc _ _)) _).trans_eq ?_
  · exact ((hi i h' σ.val).add (integrable_const _)).aemeasurable
  · simp only [mul_div_cancel_left₀ _ (Nat.cast_ne_zero (R := ℝ).2 h')]

/-- **The overlap with the teacher is exponentially concentrated.** Under the hypotheses of
`tendsto_integral_integral_sq_overlap_teacher_sub_deriv`, for every `ε > 0` there is a rate `c > 0`
such that the Gibbs mass of `{ε ≤ |R - p' t|}` is at most `2 exp (-(N c))`, with a probability that
tends to `1`. Here `R` is the overlap with the teacher. -/
theorem exists_tendsto_measure_overlap_teacher_sub_deriv {ι : Type*} {l : Filter ι}
    {N M : ι → ℕ} (hN : Tendsto N l atTop) {r : ℝ} (hM : ∀ᶠ i in l, (M i : ℝ) / N i ≤ r)
    (hfm : Measurable (uncurry f)) {K : ℝ} (hK : ∀ θ x, |f θ x| ≤ K) {τ : ∀ i, Fin (N i) → ℤˣ}
    (ψ : ℝ → ℝ) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hsN : Tendsto (fun i => s i ^ 2 / N i) l (𝓝 0)) {y : ι → ℕ → ℝ} (hy : ∀ i q, |y i q| ≤ 2)
    {p : ℝ → ℝ} {t : ℝ} (hp : ∀ᶠ x in 𝓝 t, Tendsto (fun i =>
      (∫ z, Real.log (∑ σ : nonTeacher[N i, τ i], Real.exp (residualEnergy[N i, f, τ i, z, σ.val] +
        N i * (ψ overlap[N i, τ i, σ.val] + x * overlap[N i, τ i, σ.val])))
          ∂(Measure.pi fun _ : Fin (M i) => typedPatternLaw[ν, N i])) / N i) l (𝓝 (p x)))
    (hd : DifferentiableAt ℝ p t) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, Tendsto (fun i => teacherLaw[ν, M i, N i] {z | 2 * Real.exp (-(N i * c)) <
      (Measure.count.tilted fun σ : nonTeacher[N i, τ i] =>
        teacherEnergy[N i, f, τ i, fun r => ψ r + t * r, s i, y i, z, σ.val]).real
          {σ | ε ≤ |overlap[N i, τ i, σ.val] - deriv p t|}}) l (𝓝 0) := by
  have hφ (x : ℝ) {L : ℝ} := tendsto_perturbed_teacher_free_energy (ν := ν) (τ := τ) hN hM hfm hK
    hs hsN hy (fun i σ => N i * (ψ overlap[N i, τ i, σ.val] + x * overlap[N i, τ i, σ.val]))
      (fun _ _ => rfl) (L := L)
  have h0 : ∀ᶠ i in l, N i ≠ 0 := hN.eventually_ne_atTop 0
  have hi (i) (hi : N i ≠ 0) (σ : Fin (N i) → ℤˣ) := integrable_residualEnergy_add hfm hK ν (M i)
    (τ i) σ ((integrable_perturbation hi (hs i) (hy i) σ).add
      (integrable_const (N i * ψ overlap[N i, τ i, σ])))
  obtain ⟨c, hc, h⟩ := exists_tendsto_measure_two_mul_exp_neg_lt_count_tilted_abs_of_hasDerivAt
    (P := fun i => teacherLaw[ν, M i, N i])
    (X := fun i z (σ : nonTeacher[N i, τ i]) => teacherEnergy[N i, f, τ i, ψ, s i, y i, z, σ.val])
    (b := fun i _ σ => N i * overlap[N i, τ i, σ.val]) (n := fun i => N i) (φ := fun i x z =>
      Real.log (∑ σ : nonTeacher[N i, τ i], Real.exp (residualEnergy[N i, f, τ i, z.1, σ.val] +
        (perturbation[N i, s i, y i, σ.val, z.2] +
          N i * (ψ overlap[N i, τ i, σ.val] + x * overlap[N i, τ i, σ.val])))))
    (h0.mono fun i h σ => (hi i h σ.val).aemeasurable)
    (.of_forall fun i σ => integrable_const _)
    (h0.mono fun i h => by
      rcases isEmpty_or_nonempty nonTeacher[N i, τ i] with _ | _
      · simp
      · exact integrable_log_sum_exp fun σ => hi i h σ.val)
    (fun i x z => congrArg Real.log (Finset.sum_congr rfl fun σ _ => congrArg Real.exp (by ring)))
    (h0.mono fun i h => Nat.cast_pos.2 (Nat.pos_of_ne_zero h))
    (hp.mono fun x hp => (hφ x hp).1) (hp.mono fun x hp => (hφ x hp).2) hd.hasDerivAt hε
  refine ⟨c, hc, h.congr' (h0.mono fun i hN => ?_)⟩
  have hN : (0 : ℝ) < N i := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hset (R : ℝ) : N i * ε ≤ |N i * R - N i * deriv p t| ↔ ε ≤ |R - deriv p t| := by
    rw [← mul_sub, abs_mul, abs_of_pos hN, mul_le_mul_iff_right₀ hN]
  simp only [hset]
  congr! 7
  ring

end SpinGlasses
