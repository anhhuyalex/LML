/-
Copyright (c) 2027 Alex Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Nguyen
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.TeacherParisiFormula
public import TauCeti.Probability.Distributions.Rademacher.Basic
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.ExponentialRate
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Order.Interval.UnitIoo
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.StandardVector.SquareLinearizationBall
import LeanMachineLearning.ForMathlib.Probability.Gibbs.LinearEnergyRetainedEntries
import LeanMachineLearning.ForMathlib.Probability.Independence.PiPi
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.MatrixNormMoment
import LeanMachineLearning.ForMathlib.Topology.Order.TendstoAtTopOfRatio
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.AddConst
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.BoundedMoments
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldGroundState
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldLinearForm
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.HopfieldPatternComparison
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.PatternLawUniversality
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Retrieval in the Hopfield model

The Hopfield model with the patterns `x a`, `a < M N`, has the energy
`b / 2 ∑ₐ (N^{-1/2} σ · x a)²`. Let `M N / N → α > 0`, let the entries of the patterns be
independent and bounded with mean `0` and variance `1`, and let `P` and `P₀` be the limits of the
free energy per spin for these patterns and for Gaussian patterns. If `P₀ < P`, then there are
`η, c > 0` such that, with probability tending to `1`, the configurations with `|N⁻¹ σ · x a| ≤ η`
for all `a` have a Gibbs weight of at most `exp (-c N)`. So some pattern has a macroscopic overlap
with the configuration.

The proof restricts the partition function to the configurations with small overlaps. A standard
Gaussian vector `z` makes the energy linear in the entries of the patterns, and for these
configurations `z` can be restricted to vectors whose coordinates are all at most `δ √N`. Then all
coefficients of the entries are small, and all patterns can be replaced by Gaussian patterns. So the
restricted free energy per spin is at most `P₀ + ε`.

## Main results

* `SpinGlasses.exists_tendsto_measureReal_lt_gibbs_small_overlap`: a pattern is retrieved if the
  free energy is larger than for Gaussian patterns.
* `SpinGlasses.exists_tendsto_measureReal_lt_gibbs_small_overlap_rademacher`: retrieval for random
  signs at explicit small loads and low temperatures.

## References

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306: they expect that a limit above the one for Gaussian patterns
  marks the retrieval phase. No source was found for the proof.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti.Probability
open scoped Matrix NNReal RealInnerProductSpace Matrix.Norms.L2Operator

namespace SpinGlasses

open HopfieldLinear
open scoped IsingPerturbation

variable {b T : ℝ} {N m : ℕ}

/-- **Linearization for the configurations with small overlaps.** Let `D` contain the vectors `z`
with `‖z‖ ^ 2 ≤ T` and `|z a| ≤ δ √N` for all `a`. Then the partition function of the
configurations with `|N⁻¹ σ · x a| ≤ η` for all `a` is at most four times the partition function of
the linear energy on `D`, if `√b η ≤ δ / 2`. -/
private theorem inv_two_pow_mul_sum_filter_exp_le (hb : 0 ≤ b) {D : Set (EuclideanSpace ℝ (Fin m))}
    (hDm : MeasurableSet D) (hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ T) {δ η Q : ℝ} (hδ : 0 ≤ δ)
    (hbox : ∀ z : EuclideanSpace ℝ (Fin m), ‖z‖ ^ 2 ≤ T → (∀ a, |z a| ≤ δ * √N) → z ∈ D)
    (hT : 4 * (m + b * Q) ≤ T) (hQ : 0 ≤ Q) (hη : √b * η ≤ δ / 2)
    (hr : 8 * m * Real.exp (-(δ * √N / 2) ^ 2 / 2) ≤ 1) (x : Fin m × Fin N → ℝ)
    (hx : ∀ σ : Fin N → ℤˣ, ∑ a, patternField[N, σ, fun i => x (a, i)] ^ 2 ≤ Q) :
    (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ with ∀ a, |patternField[N, σ, fun i => x (a, i)]| ≤ η * √N,
        Real.exp (∑ a, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2) ≤
      4 * ∫ p, Real.exp (∑ k, x k * coef[b, N, D] k p) ∂signGaussian[N, m] := by
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  rw [integral_exp_sum_mul_coef_eq hb hT0 hDm hD, mul_left_comm, Finset.mul_sum (a := (4 : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_sum fun σ hσ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun σ _ _ =>
      mul_nonneg zero_le_four (integral_nonneg fun _ => (Real.exp_pos _).le))
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin m),
      u = WithLp.toLp 2 fun a => √b * patternField[N, σ, fun i => x (a, i)] := ⟨_, rfl⟩
  have hn := half_norm_sq_toLp hb (fun a i => x (a, i)) σ
  rw [← hu] at hn
  have hn2 : ‖u‖ ^ 2 = b * ∑ a, patternField[N, σ, fun i => x (a, i)] ^ 2 := by
    rw [← Finset.mul_sum] at hn
    linarith
  have hua (a : Fin m) : |u a| ≤ δ * √N / 2 := by
    rw [hu]
    change |√b * _| ≤ _
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg b)]
    calc √b * _ ≤ √b * (η * √N) :=
          mul_le_mul_of_nonneg_left ((Finset.mem_filter.1 hσ).2 a) (Real.sqrt_nonneg b)
      _ = √b * η * √N := by ring
      _ ≤ δ / 2 * √N := mul_le_mul_of_nonneg_right hη (Real.sqrt_nonneg _)
      _ = _ := by ring
  rw [← hn, ← hu]
  refine (exp_half_norm_sq_le_four_mul_integral_indicator u (T := T) (r := δ * √N) (by
    rw [Fintype.card_fin, hn2]
    exact le_trans (by gcongr; exact hx σ) hT) (by positivity) hua
      (by rwa [Fintype.card_fin])).trans (mul_le_mul_of_nonneg_left ?_ zero_le_four)
  refine integral_mono_of_nonneg (ae_of_all _ fun z => indicator_nonneg
    (fun _ _ => (Real.exp_pos _).le) z) (integrable_and_integral_exp_indicator_inner_le hDm u).1
    (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ {z : EuclideanSpace ℝ (Fin m) | ‖z‖ ^ 2 ≤ T ∧ ∀ a, |z a| ≤ δ * √N}
  · beta_reduce
    rw [indicator_of_mem hz, indicator_of_mem (hbox z hz.1 hz.2)]
  · beta_reduce
    rw [indicator_of_notMem hz]
    exact (Real.exp_pos _).le

/-- **The restricted partition function for a fixed number of spins.** Let `G` bound the mean free
energy for Gaussian patterns. Up to an exponentially small probability, the partition function of
the configurations with small overlaps is at most `exp (G + …)` if all sums of squares of the fields
are at most `Λ N`. -/
private theorem measureReal_lt_sum_filter_exp_le (hb : 0 ≤ b) (hN : N ≠ 0) [Nonempty (Fin m)]
    {ρ : Fin m × Fin N → Measure ℝ} [∀ k, IsProbabilityMeasure (ρ k)] {R : ℝ}
    (h0 : ∀ k, ∫ y, y ∂ρ k = 0) (h1 : ∀ k, ∫ y, y ^ 2 ∂ρ k = 1) (hR : ∀ k, ∀ᵐ y ∂ρ k, |y| ≤ R)
    {a L Λ δ η B G t u : ℝ} (ha : (m : ℝ) ≤ a * N) (hΛ : 0 ≤ Λ) (hL : L = 4 * (a + b * Λ))
    (hL0 : 0 ≤ L) (hδ : 0 ≤ δ) (hη : √b * η ≤ δ / 2)
    (hr : 8 * m * Real.exp (-(δ * √N / 2) ^ 2 / 2) ≤ 1)
    (hB : R ^ 3 * Real.exp (2 * (√b * δ) * R) +
      ∫ y, |y| ^ 3 * Real.exp (2 * (√b * δ) * |y|) ∂gaussianReal 0 1 ≤ B)
    (hG : ∫ g : Fin m × Fin N → ℝ, Real.log ((2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ,
      Real.exp (∑ a, b / 2 * patternField[N, σ, fun i => g (a, i)] ^ 2))
        ∂(Measure.pi fun _ => gaussianReal 0 1) ≤ G) (ht0 : 0 < t) (ht1 : t ≤ 1) (hu : 0 ≤ u) :
    (Measure.pi ρ).real {x | (∀ σ : Fin N → ℤˣ,
        ∑ a, patternField[N, σ, fun i => x (a, i)] ^ 2 ≤ Λ * N) ∧
      Real.exp (Real.log 4 + (Real.log 2 + G + Real.exp (2 * (√b * δ) * 1) * B *
          (√b * δ * (b * (L * N))) + 2 * R ^ 2 * (b * (L * N)) * t) + u * N) <
        (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ with ∀ a, |patternField[N, σ, fun i => x (a, i)]| ≤ η * √N,
          Real.exp (∑ a, b / 2 * patternField[N, σ, fun i => x (a, i)] ^ 2)} ≤
      Real.exp (-(u ^ 2 / (2 * ((2 * R) ^ 2 * (b * L) + 1)) * N)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hT0 : 0 ≤ L * N := by positivity
  let D : Set (EuclideanSpace ℝ (Fin m)) := {z | ‖z‖ ^ 2 ≤ L * N ∧
    ∀ a ∉ (∅ : Finset (Fin m)), |z a| ≤ δ * √N}
  have hDm : MeasurableSet D := measurableSet_ballOutside _ _ _
  have hD : ∀ z ∈ D, ‖z‖ ^ 2 ≤ L * N := fun z hz => hz.1
  have hmean := integral_log_sum_linear_le (T := L * N) (J := Unit) (P := G) hb hb hN hT0 h0 h1 hR
    (fun _ => ∅) (w := fun _ _ => 1) (fun _ _ => by simp) (fun _ _ _ => rfl) hδ hB
    (fun _ => by simpa using hG) ht0 ht1
  rw [Fintype.card_unit, Nat.cast_one, Real.log_one, zero_div, zero_add] at hmean
  have h := measureReal_le_log_sum_linear_le (T := L * N) (J := Unit) (D := fun _ => D) hb hb hT0
    hR (fun _ => hDm) (fun _ => hD) (w := fun _ _ => 1) (fun _ _ => by simp) hmean (u := u * N)
    (by positivity) (v := Real.toNNReal (((2 * R) ^ 2 * (b * L) + 1) * N)) (by
      rw [Real.coe_toNNReal _ (by positivity)]
      linarith)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at h
  refine (measureReal_mono fun x hx => ?_).trans (h.trans_eq ?_)
  · have h := hx.2.trans_le (inv_two_pow_mul_sum_filter_exp_le (Q := Λ * N) hb hDm hD hδ
      (fun z hz h => ⟨hz, fun a _ => h a⟩) (by rw [hL]; linarith) (by positivity) hη hr x hx.1)
    have hI := one_le_integral_exp_sum_mul_coef hb hT0 hDm hD x
    rw [← Real.lt_log_iff_exp_lt (by positivity), Real.log_mul (by norm_num) (by positivity)] at h
    change _ ≤ _
    linarith
  · rw [Real.coe_toNNReal _ (by positivity)]
    congr 1
    field_simp

/-- The bound per spin for the iterated product of the laws of the entries. -/
private theorem measureReal_lt_sum_filter_exp_le_add (hb : 0 ≤ b) (hN : N ≠ 0) [Nonempty (Fin m)]
    {ρ : Fin m → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (ρ a i)] {R : ℝ} (hR0 : 0 < R)
    (h0 : ∀ a i, ∫ y, y ∂ρ a i = 0) (h1 : ∀ a i, ∫ y, y ^ 2 ∂ρ a i = 1)
    (hR : ∀ a i, ∀ᵐ y ∂ρ a i, |y| ≤ R) {a L Λ δ η B P t u : ℝ} (ha : (m : ℝ) ≤ a * N)
    (hΛ : Λ = 16 * (4 + (Real.log 2 + a * Real.log 5 + R ^ 2 / 2) ^ 2))
    (hL : L = 4 * (a + b * Λ)) (hL0 : 0 ≤ L) (hδ : 0 ≤ δ) (hη : √b * η ≤ δ / 2)
    (hr : 8 * a * (N * Real.exp (-(δ ^ 2 / 8 * N))) ≤ 1)
    (hB : R ^ 3 * Real.exp (2 * (√b * δ) * R) +
      ∫ y, |y| ^ 3 * Real.exp (2 * (√b * δ) * |y|) ∂gaussianReal 0 1 ≤ B)
    (hP : (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x ∂patternLaw[m, N] ≤ P)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hu : 0 ≤ u) :
    (Measure.pi fun a => Measure.pi (ρ a)).real {x |
        Real.exp (N * ((Real.log 4 + Real.log 2) / N + P + Real.exp (2 * (√b * δ)) * B *
          (√b * δ * (b * L)) + 2 * R ^ 2 * (b * L) * t + u)) <
        (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ with ∀ a, |patternField[N, σ, x a]| ≤ η * √N,
          Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2)} ≤
      Real.exp (-N) + Real.exp (-(u ^ 2 / (2 * ((2 * R) ^ 2 * (b * L) + 1)) * N)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have hmp := measurePreserving_curry_symm ρ
  have hmγ := measurePreserving_curry_symm fun (_ : Fin m) (_ : Fin N) => gaussianReal 0 1
  have hE := measureReal_lt_sum_filter_exp_le (ρ := fun p => ρ p.1 p.2) (u := u) (t := t)
    (G := N * P) hb hN (fun p => h0 p.1 p.2) (fun p => h1 p.1 p.2) (fun p => hR p.1 p.2) ha
    (by rw [hΛ]; positivity) hL hL0 hδ hη (by
      refine le_trans ?_ hr
      rw [div_pow, mul_pow, Real.sq_sqrt N.cast_nonneg, ← mul_assoc]
      refine mul_le_mul (by linarith) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
        (by linarith [m.cast_nonneg (α := ℝ)])) hB (by
      rw [← hmγ.integral_comp']
      exact (inv_mul_le_iff₀ hN0).1 hP) ht0 ht1 hu
  rw [measureReal_def, ← hmp.measure_preimage_equiv, ← measureReal_def] at hE
  have hF := measureReal_not_forall_sum_sq_patternField_le hN hR0 h0 hR ha
  rw [← hΛ] at hF
  refine (measureReal_mono fun x hx => ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add hF hE))
  by_cases h : ∀ σ : Fin N → ℤˣ, ∑ a, patternField[N, σ, x a] ^ 2 ≤ Λ * N
  · refine .inr ⟨h, lt_of_le_of_lt (Real.exp_le_exp.2 (le_of_eq ?_)) hx⟩
    field_simp
    ring_nf
  · exact .inl h

/-- **The configurations with small overlaps have at most the free energy of Gaussian patterns.**
Let `b ≥ 0`, `M N / N → α > 0`, and let `P₀` be the limit of the mean free energy per spin for
Gaussian patterns. For every `R` and `ε > 0` there are `η, c > 0` such that for all large `N` and
all independent entries of the patterns with mean `0`, variance `1` and values in `[-R, R]` the
following holds. With probability at least `1 - exp (-c N)`, the partition function of the
configurations with `|N⁻¹ σ · x a| ≤ η` for all `a` is at most `exp (N (P₀ + ε))`. -/
theorem exists_eventually_measureReal_lt_sum_small_overlap_le {α : ℝ} {M : ℕ → ℕ} (hb : 0 ≤ b)
    (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {P₀ : ℝ}
    (hP₀ : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
      ∂patternLaw[M N, N]) atTop (𝓝 P₀)) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ c > 0, ∀ᶠ N : ℕ in atTop, ∀ (ρ : Fin (M N) → Fin N → Measure ℝ)
      [∀ a i, IsProbabilityMeasure (ρ a i)], (∀ a i, ∫ y, y ∂ρ a i = 0) →
      (∀ a i, ∫ y, y ^ 2 ∂ρ a i = 1) → (∀ a i, ∀ᵐ y ∂ρ a i, |y| ≤ R) →
      (Measure.pi fun a => Measure.pi (ρ a)).real {x | Real.exp (N * (P₀ + ε)) <
        (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ with ∀ a, |patternField[N, σ, x a]| ≤ η * √N,
          Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2)} ≤ Real.exp (-(c * N)) := by
  -- the constants
  obtain ⟨r, hrR, hr0⟩ : ∃ r, R ≤ r ∧ 0 < r := ⟨max R 1, le_max_left _ _, by positivity⟩
  set Λ := 16 * (4 + (Real.log 2 + (α + 1) * Real.log 5 + r ^ 2 / 2) ^ 2) with hΛ
  set L := 4 * (α + 1 + b * Λ) with hL
  have hL0 : 0 < L := by positivity
  obtain ⟨δ, t, B, hδ0, ht0, ht1, hB, herr⟩ := exists_replacement_error_le b hr0
    (by positivity : 0 ≤ b * L) (by positivity : 0 < ε / 4)
  obtain ⟨η, hη0, -, hη⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ √b * η ≤ δ / 2 :=
    exists_pos_le_one_mul_le (Real.sqrt_nonneg b) (by positivity)
  obtain ⟨c, hc, hcN⟩ := Real.exists_eventually_exp_neg_add_exp_neg_le one_pos
    (by positivity : 0 < (ε / 8) ^ 2 / (2 * ((2 * r) ^ 2 * (b * L) + 1)))
  refine ⟨η, hη0, c, hc, ?_⟩
  have hbox : Tendsto (fun N : ℕ => 8 * (α + 1) * (N * Real.exp (-(δ ^ 2 / 8 * N)))) atTop
      (𝓝 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (δ ^ 2 / 8)
      (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul (8 * (α + 1))
  filter_upwards [hM.eventually_le_const (lt_add_one α),
    hP₀.eventually_le_const (by linarith : P₀ < P₀ + ε / 8),
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4 + Real.log 2)).eventually_le_const
      (by positivity : 0 < ε / 8), hbox.eventually_le_const one_pos, hcN,
    eventually_ne_atTop 0,
    (tendsto_id.atTop_of_tendsto_natCast_div hα hM).eventually_ge_atTop 1]
    with N hMN hGN hlog hbN hcN hN0 hM1 ρ hρ h0 h1 hR
  have hne : Nonempty (Fin (M N)) := ⟨⟨0, hM1⟩⟩
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN0)
  have hRr (a : Fin (M N)) (i : Fin N) : ∀ᵐ y ∂ρ a i, |y| ≤ r :=
    (hR a i).mono fun y hy => hy.trans hrR
  have h := measureReal_lt_sum_filter_exp_le_add (u := ε / 8) (t := t) hb hN0 hr0 h0 h1 hRr
    ((div_le_iff₀ hN).1 hMN) hΛ hL hL0.le hδ0.le hη hbN hB hGN ht0 ht1 (by positivity)
  rw [one_mul] at hcN
  exact (measureReal_mono fun x hx => lt_of_le_of_lt (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (by linarith) hN.le)) hx).trans (h.trans hcN)

/-- **From a partial partition function to the Gibbs mass.** Let `p x` be a property of the
configurations, and let the patterns have any law. If the Gibbs mass of `p x` is more than
`exp (-c N)`, then its part of the partition function is more than `exp (N (P - c))`, unless the
free energy per spin is less than `P`. -/
theorem measureReal_exp_neg_lt_gibbs_le {N m : ℕ} (hN : N ≠ 0) (μ : Measure (Fin m → Fin N → ℝ))
    [IsFiniteMeasure μ] (b c P : ℝ) (p : (Fin m → Fin N → ℝ) → (Fin N → ℤˣ) → Prop)
    [∀ x, DecidablePred (p x)] :
    μ.real {x | Real.exp (-(c * N)) < (Measure.count.tilted fun σ : Fin N → ℤˣ =>
        ∑ a, b / 2 * patternField[N, σ, x a] ^ 2).real {σ | p x σ}} ≤
      μ.real {x | Real.exp (N * (P - c)) < (2 ^ N)⁻¹ * ∑ σ : Fin N → ℤˣ with p x σ,
        Real.exp (∑ a, b / 2 * patternField[N, σ, x a] ^ 2)} +
      μ.real {x | (N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x < P} := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  refine (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  refine or_iff_not_imp_right.2 fun hF => ?_
  have hF' : N * P ≤ perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x :=
    (le_inv_mul_iff₀ hN0).1 (not_lt.1 (notMem_ofPred_iff.1 hF))
  rw [perceptronFreeEnergy_def, Real.le_log_iff_exp_le (by positivity)] at hF'
  rw [mem_ofPred_eq, real_count_tilted_setOf, lt_div_iff₀ (by positivity)] at hx
  rw [mem_ofPred_eq, Finset.sum_subtype _ (p := p x) (by simp)]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hx (by positivity : (0 : ℝ) < (2 ^ N)⁻¹))
  rw [mul_left_comm]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hF' (Real.exp_pos _).le)
  rw [← Real.exp_add]
  congr 1
  ring

/-- If the free energy per spin converges to `P` in `L¹` and `P' < P`, then the probability that it
is less than `P'` tends to `0`, for independent entries of the patterns with values in `[-R, R]`. -/
theorem tendsto_measureReal_perceptronFreeEnergy_half_mul_sq_lt {M : ℕ → ℕ}
    {μ : ∀ N, Fin (M N) → Fin N → Measure ℝ} [∀ N a i, IsProbabilityMeasure (μ N a i)] {R P P' : ℝ}
    (hR : ∀ N a i, ∀ᵐ y ∂μ N a i, |y| ≤ R)
    (hP : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x -
      P| ∂(Measure.pi fun a => Measure.pi (μ N a))) atTop (𝓝 0)) (hlt : P' < P) :
    Tendsto (fun N : ℕ => (Measure.pi fun a => Measure.pi (μ N a)).real
      {x | (N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x < P'}) atTop (𝓝 0) := by
  have hi (N : ℕ) : Integrable (fun x => (N : ℝ)⁻¹ * perceptronFreeEnergy
      (fun y => b / 2 * y ^ 2) x - P) (Measure.pi fun a => Measure.pi (μ N a)) :=
    ((integrable_perceptronFreeEnergy_half_mul_sq_of_integrable_sq (fun a i =>
      (integrable_and_integral_norm_pow_le_of_ae_norm_le (f := fun y : ℝ => y) (by fun_prop)
        (hR N a i) 2).1.congr (.of_forall fun y => by simp)) b).const_mul (N : ℝ)⁻¹).sub
          (integrable_const P)
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun N => measureReal_mono fun x hx => ?_)
    (tendsto_measureReal_le_abs_of_tendsto_integral_abs (.of_forall hi) hP (sub_pos.2 hlt))
  rw [mem_ofPred_eq] at hx ⊢
  exact le_abs.2 (.inr (by linarith))

/-- **Retrieval of a pattern.** Let `b ≥ 0` and `M N / N → α > 0`, and let the entries of the
patterns be independent with mean `0`, variance `1` and values in `[-R, R]`. Let `P₀` be the limit
of the mean free energy per spin for Gaussian patterns, and let `P₀ < P`. If the free energy per
spin is at least `P` with probability tending to `1`, then there are `η, c > 0`, which do not depend
on the laws of the entries, such that with probability tending to `1` the configurations with
`|N⁻¹ σ · x a| ≤ η` for all `a` have a Gibbs mass of at most `exp (-c N)`. So some pattern has an
overlap of more than `η` with the configuration, up to an exponentially small Gibbs mass. The free
energy per spin need not converge. -/
theorem exists_tendsto_measureReal_lt_gibbs_small_overlap {α : ℝ} {M : ℕ → ℕ} (hb : 0 ≤ b)
    (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {P₀ P : ℝ}
    (hP₀ : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x
      ∂patternLaw[M N, N]) atTop (𝓝 P₀)) (hlt : P₀ < P) (R : ℝ) :
    ∃ η > 0, ∃ c > 0, ∀ (μ : ∀ N, Fin (M N) → Fin N → Measure ℝ)
      [∀ N a i, IsProbabilityMeasure (μ N a i)], (∀ N a i, ∫ y, y ∂μ N a i = 0) →
      (∀ N a i, ∫ y, y ^ 2 ∂μ N a i = 1) → (∀ N a i, ∀ᵐ y ∂μ N a i, |y| ≤ R) →
      Tendsto (fun N : ℕ => (Measure.pi fun a => Measure.pi (μ N a)).real
        {x | (N : ℝ)⁻¹ * perceptronFreeEnergy (fun y => b / 2 * y ^ 2) x < P}) atTop (𝓝 0) →
      Tendsto (fun N : ℕ => (Measure.pi fun a => Measure.pi (μ N a)).real {x |
        Real.exp (-(c * N)) < (Measure.count.tilted fun σ : Fin N → ℤˣ =>
          ∑ a, b / 2 * patternField[N, σ, x a] ^ 2).real
            {σ | ∀ a, |patternField[N, σ, x a]| ≤ η * √N}}) atTop (𝓝 0) := by
  obtain ⟨g, hg⟩ : ∃ g, g = (P - P₀) / 2 := ⟨_, rfl⟩
  have hg0 : 0 < g := by linarith
  obtain ⟨η, hη, c, hc, h⟩ := exists_eventually_measureReal_lt_sum_small_overlap_le hb hα hM hP₀ R
    hg0
  refine ⟨η, hη, g, hg0, fun μ _ h0 h1 hR hP => ?_⟩
  have hexp : Tendsto (fun N : ℕ => Real.exp (-(c * N))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  refine squeeze_zero' (.of_forall fun N => measureReal_nonneg) ?_
    (by simpa only [add_zero] using hexp.add hP)
  filter_upwards [h, eventually_ne_atTop 0] with N h hN0
  refine (measureReal_exp_neg_lt_gibbs_le hN0 _ b g P
    fun x σ => ∀ a, |patternField[N, σ, x a]| ≤ η * √N).trans (add_le_add_left ?_ _)
  rw [show P - g = P₀ + g by rw [hg]; ring]
  exact h _ (h0 N) (h1 N) (hR N)

/-- **Retrieval for random signs at a small load and a low temperature.** Let `M N / N → α > 0`, and
let `E_G` be the limit of the largest energy per spin for Gaussian patterns. Let `b > 0` and
`b E_G + log 2 < b (1 + α) / 2`, and let the entries of the patterns be independent uniform signs.
This is possible for `E_G < (1 + α) / 2`, and
`exists_tendsto_integral_abs_max_half_mul_sq_mul_add_log_two_lt` gives explicit regions. Then there
are `η, c > 0` such that with probability tending to `1` the configurations with
`|N⁻¹ σ · x a| ≤ η` for all `a` have a Gibbs mass of at most `exp (-c N)`. -/
theorem exists_tendsto_measureReal_lt_gibbs_small_overlap_rademacher {α : ℝ} {M : ℕ → ℕ}
    (hα : 0 < α) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α)) {E_G : ℝ}
    (hE_G : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E_G| ∂patternLaw[M N, N]) atTop (𝓝 0))
    (hb0 : 0 < b) (hb : b * E_G + Real.log 2 < b * ((1 + α) / 2)) :
    ∃ η > 0, ∃ c > 0, Tendsto (fun N : ℕ =>
      (Measure.pi fun _ : Fin (M N) => Measure.pi fun _ : Fin N => rademacherMeasure).real {x |
        Real.exp (-(c * N)) < (Measure.count.tilted fun σ : Fin N → ℤˣ =>
          ∑ a, b / 2 * patternField[N, σ, x a] ^ 2).real
            {σ | ∀ a, |patternField[N, σ, x a]| ≤ η * √N}}) atTop (𝓝 0) := by
  obtain ⟨P, P₀, hlt, hlim⟩ :=
    exists_tendsto_integral_abs_perceptronFreeEnergy_rademacher_gaussian_lt hα hM hE_G hb0 hb
  obtain ⟨hP, hP₀⟩ := hlim M hM
  have hmean : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∫ x, perceptronFreeEnergy
      (fun y => b / 2 * y ^ 2) x ∂patternLaw[M N, N]) atTop (𝓝 P₀) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun N => ?_) hP₀)
    have hi := (integrable_perceptronFreeEnergy_half_mul_sq (M := M N) (N := N) b).const_mul
      (N : ℝ)⁻¹
    rw [← integral_const_mul,
      ← integral_sub_const_of_isProbabilityMeasure _ _ _ hi]
    exact norm_integral_le_integral_norm _
  obtain ⟨P', hP₀', hP'⟩ := exists_between hlt
  obtain ⟨η, hη, c, hc, hmain⟩ :=
    exists_tendsto_measureReal_lt_gibbs_small_overlap hb0.le hα hM hmean hP₀' 1
  obtain ⟨-, h2, h3⟩ := moments_rademacherMeasure
  have hR (N : ℕ) (_ : Fin (M N)) (_ : Fin N) : ∀ᵐ y ∂rademacherMeasure, |y| ≤ 1 :=
    HasLaw.id.ae_norm_eq_one_of_rademacherMeasure.mono fun _ hy => hy.le
  exact ⟨η, hη, c, hc, hmain (fun _ _ _ => rademacherMeasure) (fun _ _ _ => h2) (fun _ _ _ => h3)
    hR (tendsto_measureReal_perceptronFreeEnergy_half_mul_sq_lt hR hP hP')⟩

end SpinGlasses
