/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponential
public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.LogSumExp
import LeanMachineLearning.ForMathlib.Probability.Independence.PiPi
import LeanMachineLearning.ForMathlib.Probability.Moments.SubExponentialMatrixImage
import LeanMachineLearning.ForMathlib.Probability.Moments.SubGaussian.MatrixNormMoment
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.QuadraticTruncation

/-!
# The Hopfield free energies of two families of patterns

The free energy of the Hopfield model depends on the patterns only through the sums of the squares
of the fields. Two families of patterns whose difference has small fields, uniformly in the
configuration, therefore have close free energies. The largest field sum over all configurations is
of order `N` for independent sub-exponential entries, and it is a small multiple of `N` for the
difference if the entries of the difference are sub-exponential with small parameters.

## Main results

* `SpinGlasses.abs_perceptronFreeEnergy_half_mul_sq_sub_le`: the comparison for two fixed families.
* `SpinGlasses.integrable_and_integral_sup'_sum_sq_patternField_le`: the mean and the tail of the
  largest field sum.
* `SpinGlasses.integrable_and_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_comp_le`: the mean
  and the tail of the difference of the free energies if every entry `x` is replaced by a function
  of `x`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace SpinGlasses

open scoped IsingPerturbation

variable {b δ : ℝ} {N m : ℕ}

/-- **Comparison of the Hopfield free energies of two families of patterns.** Let `S z` be the
largest value of `∑ₐ (N^{-1/2} σ · zₐ)²` over all configurations `σ`. For all `b ≥ 0` and `δ > 0`
the free energies for the patterns `x` and `y` differ by at most
`b / 2 * (δ S x + (1 + δ⁻¹) S (x - y))`. -/
theorem abs_perceptronFreeEnergy_half_mul_sq_sub_le (hb : 0 ≤ b) (hδ : 0 < δ)
    (x y : Fin m → Fin N → ℝ) :
    |perceptronFreeEnergy (fun t => b / 2 * t ^ 2) x -
        perceptronFreeEnergy (fun t => b / 2 * t ^ 2) y| ≤
      b / 2 * (δ * Finset.univ.sup' Finset.univ_nonempty
          (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2) +
        (1 + δ⁻¹) * Finset.univ.sup' Finset.univ_nonempty
          (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a - y a] ^ 2)) := by
  have key (p q : ℝ) : |b / 2 * p ^ 2 - b / 2 * q ^ 2| ≤
      b / 2 * (δ * p ^ 2 + (1 + δ⁻¹) * (p - q) ^ 2) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ b / 2)]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by positivity)
    · have h : 0 ≤ δ⁻¹ * (δ * p + (p - q)) ^ 2 := by positivity
      have e : δ⁻¹ * (δ * p + (p - q)) ^ 2 =
          δ * p ^ 2 + 2 * p * (p - q) + δ⁻¹ * (p - q) ^ 2 := by field_simp; ring
      nlinarith
    · have h : 0 ≤ δ⁻¹ * (δ * p - (p - q)) ^ 2 + 2 * (p - q) ^ 2 := by positivity
      have e : δ⁻¹ * (δ * p - (p - q)) ^ 2 =
          δ * p ^ 2 - 2 * p * (p - q) + δ⁻¹ * (p - q) ^ 2 := by field_simp; ring
      nlinarith
  rw [perceptronFreeEnergy_eq_log_sum_exp, perceptronFreeEnergy_eq_log_sum_exp]
  simp only [add_comm (-Real.log (2 ^ N))]
  refine abs_log_sum_exp_sub_le_of_forall _ _ _ fun σ => ?_
  have h1 := Finset.le_sup' (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2)
    (Finset.mem_univ σ)
  have h2 := Finset.le_sup' (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a - y a] ^ 2)
    (Finset.mem_univ σ)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun a _ => key patternField[N, σ, x a] patternField[N, σ, y a]).trans ?_)
  simp only [← dotProduct_sub, ← Finset.mul_sum, Finset.sum_add_distrib]
  gcongr

/-- **The largest field sum for sub-exponential patterns.** Let the entries of `m ≤ c N` random
patterns be independent and sub-exponential with the parameters `V` and `K⁻¹`. Then the mean of the
maximum over `σ` of `∑ₐ (N^{-1/2} σ · xₐ)²` is at most `C N` with
`C = 16 / K² (4 + (log 2 + c log 5 + V K² / 2)²)`, and the probability that the maximum is at least
`C N` is at most `exp (-N)`. -/
theorem integrable_and_integral_sup'_sum_sq_patternField_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {x : Ω → Fin m → Fin N → ℝ} {V K c : ℝ}
    (hx : iIndepFun (fun (p : Fin m × Fin N) ω => x ω p.1 p.2) P)
    (hX : ∀ a i, HasSubexponentialMGF (fun ω => x ω a i) V K⁻¹ P) (hV : 0 ≤ V) (hK : 0 < K)
    (hN : N ≠ 0) (hm : (m : ℝ) ≤ c * N) :
    Integrable (fun ω => Finset.univ.sup' Finset.univ_nonempty
        fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x ω a] ^ 2) P ∧
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x ω a] ^ 2) ∂P ≤
          16 / K ^ 2 * (4 + (Real.log 2 + c * Real.log 5 + V * K ^ 2 / 2) ^ 2) * N ∧
      P.real {ω | 16 / K ^ 2 * (4 + (Real.log 2 + c * Real.log 5 + V * K ^ 2 / 2) ^ 2) * N ≤
        Finset.univ.sup' Finset.univ_nonempty
          fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x ω a] ^ 2} ≤ Real.exp (-N) := by
  have := hx.isProbabilityMeasure
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hN)
  have hN0 : (0 : ℝ) < N := by linarith
  have hsN : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.2 hN0).ne'
  have hv (σ : Fin N → ℤˣ) (i : Fin N) : |(√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ)| ≤ (√(N : ℝ))⁻¹ := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√(N : ℝ))⁻¹)]
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
  have hl : K * √(N : ℝ) * (√(N : ℝ))⁻¹ * K⁻¹ ≤ 1 := by
    rw [mul_inv_cancel_right₀ hsN, mul_inv_cancel₀ hK.ne']
  set G := Real.log 2 + c * Real.log 5 + V * K ^ 2 / 2 with hG
  have h := iIndepFun.integral_sup'_sum_sq_mul_le (A := fun ω => Matrix.of (x ω)) (V := V)
    (v := fun (σ : Fin N → ℤˣ) i => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ))
    Finset.univ_nonempty hx hX hV (by positivity)
    (fun σ _ => sum_sq_inv_sqrt_mul_units_le_one (by simp) σ) (fun σ _ => hv σ) (by positivity) hl
  have h' := iIndepFun.measureReal_sq_le_sup'_sum_sq_mul_le (A := fun ω => Matrix.of (x ω))
    (V := V) (v := fun (σ : Fin N → ℤˣ) i => (√(N : ℝ))⁻¹ * ((σ i : ℤ) : ℝ))
    Finset.univ_nonempty hx hX hV (by positivity)
    (fun σ _ => sum_sq_inv_sqrt_mul_units_le_one (by simp) σ) (fun σ _ => hv σ) (by positivity) hl
    (u := 2 * (G + 1) / K * √N)
  have hcard : Real.log ((Finset.univ : Finset (Fin N → ℤˣ)).card) = N * Real.log 2 := by
    simp
  simp only [Matrix.of_apply, hcard, Fintype.card_fin, mul_pow, Real.sq_sqrt hN0.le] at h h'
  simp only [dotProduct_comm _ (x _ _)]
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left (m.cast_nonneg.trans hm) hN0
  have hG0 : 0 ≤ G := by positivity
  have h3 : N * Real.log 2 + m * Real.log 5 + V * (K ^ 2 * N) / 2 ≤ N * G := by
    nlinarith [mul_le_mul_of_nonneg_right hm h5]
  refine ⟨h.1, h.2.trans ?_, (measureReal_mono fun ω hω => ?_).trans
    ((h' (by positivity)).trans (Real.exp_le_exp.2 ?_))⟩
  · calc _ ≤ 16 / (K ^ 2 * N) * (4 * (N : ℝ) ^ 2 + (N * G) ^ 2) := by
          gcongr
          nlinarith
      _ = _ := by field_simp
  · refine le_trans ?_ (mem_ofPred.1 hω)
    rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
    gcongr
    nlinarith only [sq_nonneg (G - 1)]
  · have h4 : K * √(N : ℝ) * (2 * (G + 1) / K * √N) / 2 = (G + 1) * N := by
      rw [show K * √(N : ℝ) * (2 * (G + 1) / K * √N) / 2 = (G + 1) * (√N * √N) by field_simp,
        Real.mul_self_sqrt hN0.le]
    linarith

/-- **Replacement of the entries of the patterns.** Let the entries of `m ≤ c N` patterns be
independent and sub-exponential with the parameters `V` and `K⁻¹`. Let `g a i` be measurable
functions such that every difference `y - g a i y` is sub-exponential with the parameters `V'` and
`K'⁻¹`. If every entry `y` of the patterns is replaced by `g a i y`, then the mean change of the
Hopfield free energy is at most `B N`, and the change is larger than `B N` with probability at most
`2 exp (-N)`. The constant `B` is small for small `δ` and large `K'`, if `V' K'²` is bounded. -/
theorem integrable_and_integral_abs_perceptronFreeEnergy_half_mul_sq_sub_comp_le (hb : 0 ≤ b)
    (hδ : 0 < δ) {μ : Fin m → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (μ a i)]
    {V K V' K' c : ℝ} (hV : 0 ≤ V) (hK : 0 < K) (hV' : 0 ≤ V') (hK' : 0 < K')
    (h : ∀ a i, HasSubexponentialMGF id V K⁻¹ (μ a i)) {g : Fin m → Fin N → ℝ → ℝ}
    (hg : ∀ a i, Measurable (g a i))
    (h' : ∀ a i, HasSubexponentialMGF (fun y => y - g a i y) V' K'⁻¹ (μ a i))
    (hN : N ≠ 0) (hm : (m : ℝ) ≤ c * N) :
    Integrable (fun x => perceptronFreeEnergy (fun t => b / 2 * t ^ 2) x -
        perceptronFreeEnergy (fun t => b / 2 * t ^ 2) fun a i => g a i (x a i))
          (Measure.pi fun a => Measure.pi (μ a)) ∧
      ∫ x, |perceptronFreeEnergy (fun t => b / 2 * t ^ 2) x -
        perceptronFreeEnergy (fun t => b / 2 * t ^ 2) fun a i => g a i (x a i)|
          ∂(Measure.pi fun a => Measure.pi (μ a)) ≤
        b / 2 * (δ * (16 / K ^ 2 * (4 + (Real.log 2 + c * Real.log 5 + V * K ^ 2 / 2) ^ 2)) +
          (1 + δ⁻¹) * (16 / K' ^ 2 *
            (4 + (Real.log 2 + c * Real.log 5 + V' * K' ^ 2 / 2) ^ 2))) * N ∧
      (Measure.pi fun a => Measure.pi (μ a)).real {x |
        b / 2 * (δ * (16 / K ^ 2 * (4 + (Real.log 2 + c * Real.log 5 + V * K ^ 2 / 2) ^ 2)) +
          (1 + δ⁻¹) * (16 / K' ^ 2 *
            (4 + (Real.log 2 + c * Real.log 5 + V' * K' ^ 2 / 2) ^ 2))) * N <
        |perceptronFreeEnergy (fun t => b / 2 * t ^ 2) x -
          perceptronFreeEnergy (fun t => b / 2 * t ^ 2) fun a i => g a i (x a i)|} ≤
            2 * Real.exp (-N) := by
  have hmp (a : Fin m) (i : Fin N) : MeasurePreserving (fun x : Fin m → Fin N → ℝ => x a i)
      (Measure.pi fun a => Measure.pi (μ a)) (μ a i) :=
    (measurePreserving_eval (μ a) i).comp (measurePreserving_eval (fun a => Measure.pi (μ a)) a)
  have hcomp {f : ℝ → ℝ} {W L : ℝ} (hf : Measurable f) (a : Fin m) (i : Fin N)
      (hs : HasSubexponentialMGF f W L (μ a i)) :
      HasSubexponentialMGF (fun x : Fin m → Fin N → ℝ => f (x a i)) W L
        (Measure.pi fun a => Measure.pi (μ a)) :=
    HasSubexponentialMGF.of_map (X := f) (hmp a i).measurable.aemeasurable
      (by rwa [(hmp a i).map_eq])
  obtain ⟨h1, h2, h5⟩ := integrable_and_integral_sup'_sum_sq_patternField_le
    (x := fun x : Fin m → Fin N → ℝ => x)
    (iIndepFun_uncurry_pi (μ := μ) (X := fun _ _ y => y) fun _ _ => measurable_id)
    (fun a i => hcomp measurable_id a i (h a i)) hV hK hN hm
  obtain ⟨h3, h4, h6⟩ := integrable_and_integral_sup'_sum_sq_patternField_le
    (x := fun (x : Fin m → Fin N → ℝ) a => x a - fun i => g a i (x a i))
    (iIndepFun_uncurry_pi (μ := μ) (X := fun a i y => y - g a i y)
      fun a i => measurable_id.sub (hg a i))
    (fun a i => hcomp (measurable_id.sub (hg a i)) a i (h' a i)) hV' hK' hN hm
  have hle (x : Fin m → Fin N → ℝ) :=
    abs_perceptronFreeEnergy_half_mul_sq_sub_le hb hδ x fun a i => g a i (x a i)
  have hF : Measurable (perceptronFreeEnergy (N := N) (M := m) fun t => b / 2 * t ^ 2) :=
    measurable_perceptronFreeEnergy (by fun_prop)
  have hgm : Measurable fun (x : Fin m → Fin N → ℝ) a i => g a i (x a i) := by fun_prop
  have hi := ((h1.const_mul δ).add (h3.const_mul (1 + δ⁻¹))).const_mul (b / 2)
  have hint := hi.mono' (hF.sub (hF.comp hgm)).aestronglyMeasurable (.of_forall hle)
  have key (A C : ℝ) : b / 2 * (δ * A + (1 + δ⁻¹) * C) * N =
      b / 2 * (δ * (A * N) + (1 + δ⁻¹) * (C * N)) := by ring
  refine ⟨hint, (integral_mono hint.abs hi hle).trans ?_, ?_⟩
  · rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add (h1.const_mul δ) (h3.const_mul _), integral_const_mul, integral_const_mul, key]
    gcongr
  · refine (measureReal_mono fun x hx => ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add h5 h6).trans_eq (two_mul _).symm))
    by_contra hn
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hn
    refine (hx.trans_le (hle x)).not_ge ?_
    rw [key]
    gcongr
    · exact hn.1.le
    · exact hn.2.le

/-- For bounded entries the sums of the squares of the fields exceed a multiple of `N` with
probability at most `exp (-N)`. -/
theorem measureReal_not_forall_sum_sq_patternField_le (hN : N ≠ 0)
    {ρ : Fin m → Fin N → Measure ℝ} [∀ a i, IsProbabilityMeasure (ρ a i)] {R a : ℝ} (hR0 : 0 < R)
    (h0 : ∀ a i, ∫ y, y ∂ρ a i = 0) (hR : ∀ a i, ∀ᵐ y ∂ρ a i, |y| ≤ R) (ha : (m : ℝ) ≤ a * N) :
    (Measure.pi fun a => Measure.pi (ρ a)).real {x | ¬ ∀ σ : Fin N → ℤˣ,
      ∑ a, patternField[N, σ, x a] ^ 2 ≤
        16 * (4 + (Real.log 2 + a * Real.log 5 + R ^ 2 / 2) ^ 2) * N} ≤ Real.exp (-N) := by
  have hs (a : Fin m) (i : Fin N) : HasSubexponentialMGF (fun x : Fin m → Fin N → ℝ => x a i)
      (R ^ 2) (1 : ℝ)⁻¹ (Measure.pi fun a => Measure.pi (ρ a)) := by
    obtain ⟨c, hc, hs⟩ := exists_hasSubgaussianMGF_eval_pi_of_abs_le (ρ := ρ a) hR0 (h0 a) (hR a)
    rw [← hc]
    exact HasSubexponentialMGF.of_map (X := fun y : Fin N → ℝ => y i)
      (measurable_pi_apply a).aemeasurable (by
        rw [(measurePreserving_eval (fun a => Measure.pi (ρ a)) a).map_eq]
        exact (hs i).toHasSubexponentialMGF _)
  refine (measureReal_mono fun x hx => ?_).trans
    (integrable_and_integral_sup'_sum_sq_patternField_le (x := fun x : Fin m → Fin N → ℝ => x)
      (iIndepFun_uncurry_pi (μ := ρ) (X := fun _ _ y => y)
      fun _ _ => measurable_id) hs (sq_nonneg R) one_pos hN ha).2.2
  obtain ⟨σ, hσ⟩ := not_forall.1 hx
  refine le_trans ?_ (Finset.le_sup'
    (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2) (Finset.mem_univ σ))
  simpa only [one_pow, div_one, mul_one] using (not_le.1 hσ).le

end SpinGlasses
