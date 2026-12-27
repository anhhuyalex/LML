/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.SinCosEndpoint
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.Channel.SeparableChannel
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.SpikedMatrix.SpikeModel
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Replica.TwoReplicaOverlap
import LeanMachineLearning.ForMathlib.Algebra.Order.Ring.AbsMul
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegrableOfBound

/-!
# Guerra interpolation for the spike-Wigner free entropy

Krzakala--Zdeborová, Section 8.4.  The spike-Wigner channel (matrix observation
`Y_{ij} = √(lam / N) x*_i x*_j + ξ_{ij}`, `i ≤ j`) is interpolated, through the angle `θ`, with `N`
parallel scalar channels `y_i = √(lam m) x*_i + ω_i`.  Both are *separable* Gaussian channels, so
the derivative of the free entropy in `θ` is given by the generic formula of
`Gaussian/SeparableChannel.lean` (Gaussian integration by parts and the Nishimori identity); here we
specialise it to the spike features `x_i x_j` (`i ≤ j`) and `x_i`, complete a square in the
two-replica overlap, and integrate over `θ ∈ [0, π / 2]`.

## Main definitions

* `ProbabilityTheory.spikeFeature`, `ProbabilityTheory.spikeStrength`

## Main results

* The fixed-signal derivative for a finite nonzero reference measure is
  ProbabilityTheory.hasDerivAt_integral_separableLogZ_spikeStrength.
* The fixed-overlap derivative bound is ProbabilityTheory.spike_derivative_integrand_le.

* `ProbabilityTheory.neg_div_two_le_sum_symPairs_sq_integral_sub`: the pointwise overlap bound
  `-(lam N m² / 2) ≤ (lam / N) ∑_{i ≤ j} ⟨x_i x_j⟩² - lam m ∑_i ⟨x_i⟩²`
* `ProbabilityTheory.hasDerivAt_spikeFreeEntropy`: the derivative along the interpolation
* `ProbabilityTheory.separableFreeEntropy_spike_zero_sub_le`: for `lam, m ≥ 0`,
  `F_scalar(lam m) - lam N m² / 4 ≤ F_Wigner(lam)`, with no remainder in `N`

## References

* Krzakala, Zdeborová, *Statistical physics of inference*, Section 8.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Topology Set Finset
open scoped BigOperators

namespace ProbabilityTheory

section Pointwise

variable {ι α : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace α]

/-- **Overlap lower bound.**  For a probability measure `T` and bounded measurable
coordinates `v · i`,
`-(lam N m² / 2) ≤ (lam / N) ∑_{i ≤ j} ⟨v_i v_j⟩² - lam m ∑_i ⟨v_i⟩²`
(complete the square in the two-replica overlap `∑_i v_i(x) v_i(y) - N m`). -/
theorem neg_div_two_le_sum_symPairs_sq_integral_sub {T : Measure α} [IsProbabilityMeasure T]
    {v : α → ι → ℝ} (hv : ∀ i, Measurable fun x => v x i) {R : ℝ} (hR : ∀ x i, |v x i| ≤ R)
    {lam m : ℝ} (hlam : 0 ≤ lam) [Nonempty ι] :
    -(lam * Fintype.card ι * m ^ 2 / 2) ≤
      lam / Fintype.card ι * ∑ p : SymPairs ι, (∫ x, v x p.val.1 * v x p.val.2 ∂T) ^ 2 -
        lam * m * ∑ i, (∫ x, v x i ∂T) ^ 2 := by
  set Nr : ℝ := (Fintype.card ι : ℝ) with hNr
  have hN : 0 < Nr := Nat.cast_pos.2 Fintype.card_pos
  set f : ι → ι → ℝ := fun i j => (∫ x, v x i * v x j ∂T) ^ 2 with hf
  have h1 : (∑ i, ∑ j, f i j) ≤ 2 * ∑ p : SymPairs ι, f p.val.1 p.val.2 := by
    have := two_mul_sum_symPairs_eq f (fun i j => by simp only [hf, mul_comm (v _ i)])
    have hd : 0 ≤ ∑ i, f i i := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have h2 := sum_sum_sq_integral_mul_sub_nonneg (T := T) (v := fun i x => v x i)
    (fun i => .of_bound (hv i).aestronglyMeasurable R (.of_forall fun x => hR x i)) (Nr * m)
  have hk : 0 ≤ lam / (2 * Nr) * ((∑ i, ∑ j, f i j) - 2 * (Nr * m) * ∑ i, (∫ x, v x i ∂T) ^ 2 +
      (Nr * m) ^ 2) := mul_nonneg (by positivity) h2
  have h3 : lam / Nr * ((∑ i, ∑ j, f i j) / 2) ≤ lam / Nr * ∑ p : SymPairs ι, f p.val.1 p.val.2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : lam / Nr * ((∑ i, ∑ j, f i j) / 2) - lam * m * ∑ i, (∫ x, v x i ∂T) ^ 2 +
      lam * Nr * m ^ 2 / 2 = lam / (2 * Nr) * ((∑ i, ∑ j, f i j) -
        2 * (Nr * m) * ∑ i, (∫ x, v x i ∂T) ^ 2 + (Nr * m) ^ 2) := by
    field_simp
  linarith

omit [MeasurableSpace α] in
private theorem two_mul_sum_symPairs_mul_sub_eq (a : ι → ℝ) (c : ℝ) :
    2 * (∑ p : SymPairs ι, a p.val.1 * a p.val.2) - 2 * c * ∑ i, a i =
      ((∑ i, a i) - c) ^ 2 - c ^ 2 + ∑ i, a i ^ 2 := by
  rw [sum_symPairs_mul_eq]
  ring

/-- The planted part of the Guerra derivative on an overlap bin. The bin controls the
second moment of the centered overlap, and the diagonal contributes at most `N * R ^ 4`. -/
private theorem sum_symPairs_mul_integral_sub_le_of_ae_abs_sum_sub_le {T : Measure α}
    [IsProbabilityMeasure T] {v : α → ι → ℝ} (hv : ∀ i, Measurable fun x => v x i)
    {b : ι → ℝ} {R m ε : ℝ} (hb : ∀ i, |b i| ≤ R) (hR : ∀ x i, |v x i| ≤ R)
    (hbin : ∀ᵐ x ∂T, |(∑ i, b i * v x i) - Fintype.card ι * m| ≤ Fintype.card ι * ε) :
    2 * (∑ p : SymPairs ι, b p.val.1 * b p.val.2 *
        ∫ x, v x p.val.1 * v x p.val.2 ∂T) -
      2 * (Fintype.card ι * m) * ∑ i, b i * ∫ x, v x i ∂T ≤
    (Fintype.card ι * ε) ^ 2 - (Fintype.card ι * m) ^ 2 + Fintype.card ι * R ^ 4 := by
  have hbnd (x : α) (i : ι) : |b i * v x i| ≤ R ^ 2 :=
    abs_mul_le_mul_of_abs_le (hb i) (hR x i) |>.trans_eq (sq R).symm
  have hpair (p : SymPairs ι) : Integrable
      (fun x => (b p.val.1 * v x p.val.1) * (b p.val.2 * v x p.val.2)) T :=
    integrable_of_measurable_bound ((hv _).const_mul _ |>.mul ((hv _).const_mul _))
      fun x => abs_mul_le_mul_of_abs_le (hbnd x _) (hbnd x _)
  have hsite (i : ι) : Integrable (fun x => b i * v x i) T :=
    integrable_of_measurable_bound ((hv i).const_mul _) (hbnd · i)
  have hpair' (p : SymPairs ι) :
      (∫ x, (b p.val.1 * v x p.val.1) * (b p.val.2 * v x p.val.2) ∂T) =
      b p.val.1 * b p.val.2 * ∫ x, v x p.val.1 * v x p.val.2 ∂T := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  calc
    _ = ∫ x, 2 * (∑ p : SymPairs ι, (b p.val.1 * v x p.val.1) * (b p.val.2 * v x p.val.2)) -
        2 * (Fintype.card ι * m) * ∑ i, b i * v x i ∂T := by
      rw [integral_sub ((integrable_finsetSum _ fun p _ => hpair p).const_mul _)
        ((integrable_finsetSum _ fun i _ => hsite i).const_mul _), integral_const_mul,
        integral_const_mul, integral_finsetSum _ (fun p _ => hpair p),
        integral_finsetSum _ (fun i _ => hsite i)]
      simp_rw [hpair', integral_const_mul]
    _ ≤ ∫ _x : α, ((Fintype.card ι * ε) ^ 2 - (Fintype.card ι * m) ^ 2 +
        Fintype.card ι * R ^ 4) ∂T := by
      refine integral_mono_ae ?_ (integrable_const _) ?_
      · exact ((integrable_finsetSum _ fun p _ => hpair p).const_mul _).sub
          ((integrable_finsetSum _ fun i _ => hsite i).const_mul _)
      filter_upwards [hbin] with x hx
      rw [two_mul_sum_symPairs_mul_sub_eq (fun i => b i * v x i)]
      have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs] at hs
      have hd : (∑ i, (b i * v x i) ^ 2) ≤ Fintype.card ι * R ^ 4 := by
        calc
          _ ≤ ∑ _i : ι, (R ^ 2) ^ 2 :=
            sum_le_sum fun i _ => by
              simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbnd x i) 2
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      linarith only [hs, hd]
    _ = _ := by simp

/-- For a Gibbs law carried by a bin of radius `ε` around `m`, the fixed-signal
Guerra integrand is bounded by `-lam * N * m² / 2 + lam * N * ε² + lam * R⁴`. -/
theorem spike_derivative_integrand_le {T : Measure α} [IsProbabilityMeasure T] [Nonempty ι]
    {v : α → ι → ℝ} (hv : ∀ i, Measurable fun x => v x i)
    {b : ι → ℝ} {R lam m ε : ℝ} (hlam : 0 ≤ lam) (hb : ∀ i, |b i| ≤ R)
    (hR : ∀ x i, |v x i| ≤ R)
    (hbin : ∀ᵐ x ∂T, |(∑ i, b i * v x i) - Fintype.card ι * m| ≤ Fintype.card ι * ε) :
    lam / Fintype.card ι * ∑ p : SymPairs ι,
      (2 * b p.val.1 * b p.val.2 * (∫ x, v x p.val.1 * v x p.val.2 ∂T) -
        (∫ x, v x p.val.1 * v x p.val.2 ∂T) ^ 2) -
      lam * m * ∑ i, (2 * b i * (∫ x, v x i ∂T) - (∫ x, v x i ∂T) ^ 2) ≤
    -(lam * Fintype.card ι * m ^ 2 / 2) + lam * Fintype.card ι * ε ^ 2 + lam * R ^ 4 := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hp := mul_le_mul_of_nonneg_left
    (sum_symPairs_mul_integral_sub_le_of_ae_abs_sum_sub_le hv hb hR hbin) (div_nonneg hlam hN.le)
  have hr := neg_div_two_le_sum_symPairs_sq_integral_sub (T := T) hv hR (m := m) hlam
  simp_rw [Finset.sum_sub_distrib, mul_assoc (2 : ℝ), ← Finset.mul_sum]
  field_simp [hN.ne'] at hp ⊢
  have hr' := mul_le_mul_of_nonneg_right hr hN.le
  field_simp [hN.ne'] at hr'
  linarith only [hp, hr']

end Pointwise


section Path

variable {ι α : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace α]

/-- The features of the spike-Wigner channel: `x_i x_j` for `i ≤ j` and `x_i` for the scalar
channels, for the signal `x = v a`. -/
def spikeFeature (v : α → ι → ℝ) : SymPairs ι ⊕ ι → α → ℝ :=
  Sum.elim (fun p x => v x p.val.1 * v x p.val.2) (fun i x => v x i)

omit [Fintype ι] [MeasurableSpace α] in
theorem spikeFeature_def (v : α → ι → ℝ) :
    spikeFeature v = Sum.elim (fun p x => v x p.val.1 * v x p.val.2) (fun i x => v x i) :=
  (rfl)

omit [Fintype ι] [MeasurableSpace α] in
/-- The features at `x` depend on the configuration `v x` only. -/
theorem spikeFeature_congr {v w : α → ι → ℝ} {x : α} (h : v x = w x) (k : SymPairs ι ⊕ ι) :
    spikeFeature v k x = spikeFeature w k x := by
  rcases k with p | i <;> simp [spikeFeature_def, h]

/-- The strengths of the Guerra interpolation at the angle `θ`: the matrix channel has
signal-to-noise ratio `lam / N * sin θ ^ 2` and the `N` scalar channels `lam * m * cos θ ^ 2`. -/
noncomputable def spikeStrength (lam m θ : ℝ) : SymPairs ι ⊕ ι → ℝ :=
  Sum.elim (fun _ => √(lam / Fintype.card ι) * sin θ) (fun _ => √(lam * m) * cos θ)

theorem spikeStrength_def (lam m θ : ℝ) :
    spikeStrength (ι := ι) lam m θ =
      Sum.elim (fun _ => √(lam / Fintype.card ι) * sin θ) (fun _ => √(lam * m) * cos θ) :=
  (rfl)

/-- The `θ`-derivative of `spikeStrength`. -/
noncomputable def spikeStrengthDeriv (lam m θ : ℝ) : SymPairs ι ⊕ ι → ℝ :=
  Sum.elim (fun _ => √(lam / Fintype.card ι) * cos θ) (fun _ => -(√(lam * m) * sin θ))

theorem hasDerivAt_spikeStrength (lam m : ℝ) (k : SymPairs ι ⊕ ι) (θ : ℝ) :
    HasDerivAt (fun r => spikeStrength (ι := ι) lam m r k) (spikeStrengthDeriv lam m θ k) θ := by
  rcases k with p | i
  · simpa [spikeStrength, spikeStrengthDeriv] using (hasDerivAt_sin θ).const_mul
      (√(lam / Fintype.card ι))
  · simpa [spikeStrength, spikeStrengthDeriv] using (hasDerivAt_cos θ).const_mul (√(lam * m))

theorem abs_spikeStrength_le (lam m θ : ℝ) (k : SymPairs ι ⊕ ι) :
    |spikeStrength (ι := ι) lam m θ k| ≤ √(lam / Fintype.card ι) + √(lam * m) := by
  rcases k with p | i
  · simp only [spikeStrength, Sum.elim_inl, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith [abs_sin_le_one θ, Real.sqrt_nonneg (lam / Fintype.card ι),
      Real.sqrt_nonneg (lam * m), mul_le_of_le_one_right (Real.sqrt_nonneg (lam / Fintype.card ι))
        (abs_sin_le_one θ)]
  · simp only [spikeStrength, Sum.elim_inr, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith [abs_cos_le_one θ, Real.sqrt_nonneg (lam / Fintype.card ι),
      Real.sqrt_nonneg (lam * m), mul_le_of_le_one_right (Real.sqrt_nonneg (lam * m))
        (abs_cos_le_one θ)]

/-- At the matrix endpoint of the interpolation the scalar channels are absent. -/
theorem abs_spikeStrength_zero_pi_div_two_le (lam : ℝ) (k : SymPairs ι ⊕ ι) :
    |spikeStrength (ι := ι) lam 0 (π / 2) k| ≤ √(lam / Fintype.card ι) := by
  simpa using abs_spikeStrength_le lam 0 (π / 2) k

theorem abs_spikeStrengthDeriv_le (lam m θ : ℝ) (k : SymPairs ι ⊕ ι) :
    |spikeStrengthDeriv (ι := ι) lam m θ k| ≤ √(lam / Fintype.card ι) + √(lam * m) := by
  rcases k with p | i
  · simp only [spikeStrengthDeriv, Sum.elim_inl, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith [abs_cos_le_one θ, Real.sqrt_nonneg (lam / Fintype.card ι),
      Real.sqrt_nonneg (lam * m), mul_le_of_le_one_right (Real.sqrt_nonneg (lam / Fintype.card ι))
        (abs_cos_le_one θ)]
  · simp only [spikeStrengthDeriv, Sum.elim_inr, abs_neg, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith [abs_sin_le_one θ, Real.sqrt_nonneg (lam / Fintype.card ι),
      Real.sqrt_nonneg (lam * m), mul_le_of_le_one_right (Real.sqrt_nonneg (lam * m))
        (abs_sin_le_one θ)]

end Path


section Derivative

variable {ι α : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace α] [StandardBorelSpace α]
  [Nonempty α] {ν : Measure α} [IsProbabilityMeasure ν] {v : α → ι → ℝ} {R : ℝ}

omit [Fintype ι] [StandardBorelSpace α] [Nonempty α] in
theorem measurable_spikeFeature (hv : ∀ i, Measurable fun x => v x i) (k : SymPairs ι ⊕ ι) :
    Measurable (spikeFeature v k) := by
  rcases k with p | i
  · exact (hv _).mul (hv _)
  · exact hv i

omit [Fintype ι] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] in
theorem abs_spikeFeature_le (hv : ∀ x i, |v x i| ≤ R) (hR0 : 0 ≤ R) (k : SymPairs ι ⊕ ι)
    (x : α) : |spikeFeature v k x| ≤ R * R + R := by
  rcases k with p | i
  · have : |v x p.val.1 * v x p.val.2| ≤ R * R := by
      rw [abs_mul]; exact mul_le_mul (hv _ _) (hv _ _) (abs_nonneg _) hR0
    simpa [spikeFeature] using this.trans (by linarith)
  · simpa [spikeFeature] using (hv x i).trans (by have := mul_nonneg hR0 hR0; linarith)



omit [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] in
private theorem sum_spikeStrength_mul_deriv {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 ≤ m)
    (θ : ℝ) (f : SymPairs ι ⊕ ι → ℝ) :
    ∑ k, spikeStrength lam m θ k * spikeStrengthDeriv lam m θ k * f k =
      sin θ * cos θ * (lam / Fintype.card ι * ∑ p : SymPairs ι, f (Sum.inl p) -
        lam * m * ∑ i : ι, f (Sum.inr i)) := by
  have hc1 : √(lam / Fintype.card ι) * √(lam / Fintype.card ι) = lam / Fintype.card ι :=
    Real.mul_self_sqrt (by positivity)
  have hc2 : √(lam * m) * √(lam * m) = lam * m := Real.mul_self_sqrt (mul_nonneg hlam hm)
  rw [Fintype.sum_sum_type]
  simp only [spikeStrength_def, spikeStrengthDeriv, Sum.elim_inl, Sum.elim_inr]
  have e1 : ∀ x : ℝ, √(lam / Fintype.card ι) * sin θ * (√(lam / Fintype.card ι) * cos θ) * x =
      sin θ * cos θ * (lam / Fintype.card ι * x) := fun x => by
    calc _ = (√(lam / Fintype.card ι) * √(lam / Fintype.card ι)) * (sin θ * cos θ) * x := by ring
      _ = _ := by rw [hc1]; ring
  have e2 : ∀ x : ℝ, √(lam * m) * cos θ * -(√(lam * m) * sin θ) * x =
      sin θ * cos θ * (-(lam * m * x)) := fun x => by
    calc _ = -((√(lam * m) * √(lam * m)) * (sin θ * cos θ) * x) := by ring
      _ = _ := by rw [hc2]; ring
  have s1 : ∀ f : SymPairs ι → ℝ, ∑ x, sin θ * cos θ * (lam / Fintype.card ι * f x) =
      sin θ * cos θ * (lam / Fintype.card ι * ∑ x, f x) := fun f => by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have s2 : ∀ f : ι → ℝ, ∑ x, sin θ * cos θ * (-(lam * m * f x)) =
      sin θ * cos θ * (-(lam * m * ∑ x, f x)) := fun f => by
    rw [← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun p _ => e1 _, Finset.sum_congr rfl fun i _ => e2 _, s1, s2]
  ring

/-- **Derivative of the spike free entropy along the Guerra interpolation** (Section 8.4):
`d/dθ 𝔼 log Z = sin θ cos θ (lam / N ∑_{i ≤ j} 𝔼⟨x_i x_j⟩² - lam m ∑_i 𝔼⟨x_i⟩²)`. -/
theorem hasDerivAt_spikeFreeEntropy (hv : ∀ i, Measurable fun x => v x i)
    (hR0 : 0 ≤ R) (hR : ∀ x i, |v x i| ≤ R) {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 ≤ m) (θ : ℝ) :
    HasDerivAt (fun r => separableFreeEntropy ν (spikeStrength lam m r) (spikeFeature v))
      (sin θ * cos θ * (lam / Fintype.card ι * ∑ p : SymPairs ι,
          ∫ q : α × ((SymPairs ι ⊕ ι) → ℝ), separableMean ν (spikeStrength lam m θ)
            (spikeFeature v) q.1 q.2 (Sum.inl p) ^ 2
          ∂ν.prod (Measure.pi fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1) -
        lam * m * ∑ i : ι, ∫ q : α × ((SymPairs ι ⊕ ι) → ℝ), separableMean ν
          (spikeStrength lam m θ) (spikeFeature v) q.1 q.2 (Sum.inr i) ^ 2
          ∂ν.prod (Measure.pi fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1))) θ := by
  have h := hasDerivAt_separableFreeEntropy (ν := ν) (u := spikeFeature v)
    (measurable_spikeFeature hv) (B := R * R + R) (by positivity) (abs_spikeFeature_le hR hR0 ·)
    (a := fun k r => spikeStrength lam m r k) (a' := fun k r => spikeStrengthDeriv lam m r k)
    (fun k r => hasDerivAt_spikeStrength lam m k r) (A := √(lam / Fintype.card ι) + √(lam * m))
    (fun k r => abs_spikeStrength_le lam m r k) (C := √(lam / Fintype.card ι) + √(lam * m))
    (fun k r => abs_spikeStrengthDeriv_le lam m r k) θ
  exact h.congr_deriv (sum_spikeStrength_mul_deriv hlam hm θ _)


omit [StandardBorelSpace α] [Nonempty α] [IsProbabilityMeasure ν] in
/-- The angular Guerra derivative at a fixed hidden signal, for a finite nonzero
reference measure. Each coordinate contributes its planted term minus its two-replica term. -/
theorem hasDerivAt_integral_separableLogZ_spikeStrength {T : Measure α} [IsFiniteMeasure T]
    [NeZero T] (hv : ∀ i, Measurable fun x => v x i) (hR0 : 0 ≤ R) (hR : ∀ x i, |v x i| ≤ R)
    {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 ≤ m) (ξ : α) (θ : ℝ) :
    HasDerivAt (fun r => ∫ z, separableLogZ T (spikeStrength lam m r) (spikeFeature v) ξ z
        ∂Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1))
      (sin θ * cos θ * (lam / Fintype.card ι * (∑ p : SymPairs ι,
        ∫ z, (2 * spikeFeature v (Sum.inl p) ξ *
          separableMean T (spikeStrength lam m θ) (spikeFeature v) ξ z (Sum.inl p) -
          separableMean T (spikeStrength lam m θ) (spikeFeature v) ξ z (Sum.inl p) ^ 2)
        ∂Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1)) - lam * m * ∑ i : ι,
        ∫ z, (2 * spikeFeature v (Sum.inr i) ξ *
          separableMean T (spikeStrength lam m θ) (spikeFeature v) ξ z (Sum.inr i) -
          separableMean T (spikeStrength lam m θ) (spikeFeature v) ξ z (Sum.inr i) ^ 2)
        ∂Measure.pi (fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1))) θ := by
  have h := hasDerivAt_integral_separableLogZ (ν := T) (u := spikeFeature v)
    (measurable_spikeFeature hv) (B := R * R + R) (by positivity) (abs_spikeFeature_le hR hR0 ·)
    ξ (a := fun k r => spikeStrength lam m r k) (a' := fun k r => spikeStrengthDeriv lam m r k)
    (fun k r => hasDerivAt_spikeStrength lam m k r) (fun k r => abs_spikeStrength_le lam m r k)
    (fun k r => abs_spikeStrengthDeriv_le lam m r k) θ
  exact h.congr_deriv (sum_spikeStrength_mul_deriv hlam hm θ _)


omit [StandardBorelSpace α] [Nonempty α] in
/-- **The Guerra remainder is bounded below** (Section 8.4): the Nishimori form of the derivative
integrand satisfies `-(lam N m² / 2) ≤ lam / N ∑_{i ≤ j} 𝔼⟨x_i x_j⟩² - lam m ∑_i 𝔼⟨x_i⟩²`. -/
theorem neg_le_spike_derivative_value [Nonempty ι] (hv : ∀ i, Measurable fun x => v x i)
    (hR0 : 0 ≤ R) (hR : ∀ x i, |v x i| ≤ R) {lam m : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    -(lam * Fintype.card ι * m ^ 2 / 2) ≤ lam / Fintype.card ι * ∑ p : SymPairs ι,
          ∫ q : α × ((SymPairs ι ⊕ ι) → ℝ), separableMean ν (spikeStrength lam m θ)
            (spikeFeature v) q.1 q.2 (Sum.inl p) ^ 2
          ∂ν.prod (Measure.pi fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1) -
        lam * m * ∑ i : ι, ∫ q : α × ((SymPairs ι ⊕ ι) → ℝ), separableMean ν
          (spikeStrength lam m θ) (spikeFeature v) q.1 q.2 (Sum.inr i) ^ 2
          ∂ν.prod (Measure.pi fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1) := by
  set P : Measure (α × ((SymPairs ι ⊕ ι) → ℝ)) :=
    ν.prod (Measure.pi fun _ : SymPairs ι ⊕ ι => gaussianReal 0 1) with hP
  have hP1 : IsProbabilityMeasure P := by rw [hP]; infer_instance
  set Φ : SymPairs ι ⊕ ι → α × ((SymPairs ι ⊕ ι) → ℝ) → ℝ := fun k q =>
    separableMean ν (spikeStrength lam m θ) (spikeFeature v) q.1 q.2 k with hΦ
  have hI : ∀ k, Integrable (fun q => Φ k q ^ 2) P := fun k =>
    integrable_of_measurable_bound (((measurable_separableMean (ν := ν)
      (measurable_spikeFeature hv) _ k).pow_const 2)) (M := (R * R + R) ^ 2) fun q => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_separableMean_le (by positivity)
          (abs_spikeFeature_le hR hR0 ·) _ q.1 q.2 k) 2
  have hpt : ∀ q : α × ((SymPairs ι ⊕ ι) → ℝ), -(lam * Fintype.card ι * m ^ 2 / 2) ≤
      lam / Fintype.card ι * ∑ p : SymPairs ι, Φ (Sum.inl p) q ^ 2 -
        lam * m * ∑ i : ι, Φ (Sum.inr i) q ^ 2 := fun q => by
    have := isProbabilityMeasure_separablePosterior (ν := ν) (measurable_spikeFeature hv)
      (spikeStrength lam m θ) q.1 q.2
    exact neg_div_two_le_sum_symPairs_sq_integral_sub (T := separablePosterior ν
      (spikeStrength lam m θ) (spikeFeature v) q.1 q.2) hv hR hlam
  have hint : Integrable (fun q => lam / Fintype.card ι * ∑ p : SymPairs ι, Φ (Sum.inl p) q ^ 2 -
      lam * m * ∑ i : ι, Φ (Sum.inr i) q ^ 2) P :=
    ((integrable_finsetSum _ fun p _ => hI _).const_mul _).sub
      ((integrable_finsetSum _ fun i _ => hI _).const_mul _)
  have hmono := integral_mono (integrable_const (-(lam * Fintype.card ι * m ^ 2 / 2))) hint hpt
  rw [integral_const, integral_sub ((integrable_finsetSum _ fun p _ => hI _).const_mul _)
    ((integrable_finsetSum _ fun i _ => hI _).const_mul _), integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun p _ => hI _, integral_finsetSum _ fun i _ => hI _] at hmono
  simpa [hP1] using hmono


/-- **Guerra's lower bound for the spike-Wigner free entropy** (Section 8.4): for `lam, m ≥ 0`,
`𝔼 log Z_{N parallel scalar channels at SNR lam m} - lam N m² / 4 ≤ 𝔼 log Z_{Wigner}`,
where the left free entropy is the interpolation at `θ = 0` and the right one at `θ = π / 2`. -/
theorem separableFreeEntropy_spike_zero_sub_le [Nonempty ι] (hv : ∀ i, Measurable fun x => v x i)
    (hR0 : 0 ≤ R) (hR : ∀ x i, |v x i| ≤ R) {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 ≤ m) :
    separableFreeEntropy ν (spikeStrength lam m 0) (spikeFeature v) -
        lam * Fintype.card ι * m ^ 2 / 4 ≤
      separableFreeEntropy ν (spikeStrength lam m (π / 2)) (spikeFeature v) := by
  have hd (r : ℝ) := hasDerivAt_spikeFreeEntropy (ν := ν) hv hR0 hR hlam hm r
  have hle := neg_half_le_sub_of_le_deriv hd (K := lam * Fintype.card ι * m ^ 2 / 2)
    fun r hr => by
      have hsc := (sin_nonneg_and_cos_nonneg_of_mem_Icc hr).elim mul_nonneg
      have h := mul_le_mul_of_nonneg_left
        (neg_le_spike_derivative_value (ν := ν) hv hR0 hR hlam (m := m) r) hsc
      simpa only [neg_mul, mul_comm (sin r * cos r)] using h
  linarith only [hle]


end Derivative

end ProbabilityTheory
