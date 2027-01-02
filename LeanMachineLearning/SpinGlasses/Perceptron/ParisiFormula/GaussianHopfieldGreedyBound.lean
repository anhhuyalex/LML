/-
Copyright (c) 2027 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.FiniteFreeEnergy
public import LeanMachineLearning.ForMathlib.MeasureTheory.Order.MeasurableArg
import LeanMachineLearning.ForMathlib.Analysis.Calculus.EulerComparison
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiTranspose
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MeanSquareConvergence
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.MaxNormSignedSum
import LeanMachineLearning.SpinGlasses.Perceptron.ParisiFormula.GaussianHopfieldGroundState
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The largest energy of the Gaussian Hopfield model: a lower bound from a greedy choice

Let `E` be the limit of the largest energy per spin of the Hopfield model with Gaussian patterns and
`M / N → α`. Choose the spins one at a time, each with the better sign. The energy after the
fraction `t` of the spins is then close to `N r t / 2`, where `r 0 = 0` and
`r' = α + 2 √(2 / π) √r`. So `E ≥ r 1 / 2`.

Here this is proved without the solution `r`: every function `r` with `r 0 ≤ 0` and
`r' < α + 2 √(2 / π) √r` on `[0, 1]` gives the bound `E ≥ r 1 / 2`. The proof does not follow the
greedy choice, but the largest norm of a signed sum of the first `k` columns of the matrix of the
patterns. Its second moment satisfies the recursive inequality of the greedy choice, and its
variance is at most `k` by the Gaussian Poincaré inequality.

## Main results

* `SpinGlasses.div_two_le_of_tendsto_integral_abs_max_half_mul_sq`: the bound `r 1 / 2 ≤ E`.
* `SpinGlasses.add_add_div_two_le_of_tendsto_integral_abs_max_half_mul_sq`:
  `E ≥ (α + (4 / 3) √(2 / π) √α + 4 / (3 π)) / 2`.
* `SpinGlasses.one_add_div_two_lt_of_tendsto_integral_abs_max_half_mul_sq`: `E > (1 + α) / 2` at
  `α = 0.229`. The solution `r` reaches `1 + α` at `α ≈ 0.2287`.

## References

No source was found for the bounds. The comparison with `(1 + α) / 2`, the energy of a stored
pattern of signs, is in

* A. Ali, J. Boursier, H.-B. Chen, F.-H. Ho, V. Issa, J.-C. Mourrat, *Free energy of the Hopfield
  model*, 2026, arXiv:2611.03306, Proposition 1.6.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix

namespace SpinGlasses

variable {α E : ℝ}

/-- The columns of a Gaussian matrix are independent standard Gaussian vectors. -/
private theorem measurePreserving_toLp_columns (M N : ℕ) :
    MeasurePreserving (fun (x : Fin M → Fin N → ℝ) (i : Fin N) => WithLp.toLp 2 fun a => x a i)
      patternLaw[M, N] (Measure.pi fun _ => stdGaussian (EuclideanSpace ℝ (Fin M))) :=
  (measurePreserving_pi _ _ fun _ => ⟨by fun_prop, map_pi_eq_stdGaussian⟩).comp
    (measurePreserving_pi_pi_swap fun _ _ => gaussianReal 0 1)

/-- Twice the mean of the largest energy per spin is the second moment of the largest norm of a
signed sum of `N` standard Gaussian vectors in dimension `M`, divided by `N²`. -/
private theorem two_mul_integral_max_half_mul_sq (M N : ℕ) :
    2 * ∫ x, (N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) ∂patternLaw[M, N] =
      ((N : ℝ) ^ 2)⁻¹ * ∫ x : Fin N → EuclideanSpace ℝ (Fin M),
        (Function.max fun σ : Fin N → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖) ^ 2
          ∂(Measure.pi fun _ => stdGaussian (EuclideanSpace ℝ (Fin M))) := by
  have h := measurePreserving_toLp_columns M N
  have hm := (memLp_max_norm_signed_sum (ι := Fin N)
    (E := EuclideanSpace ℝ (Fin M))).integrable_sq.aestronglyMeasurable
  rw [← h.map_eq] at hm ⊢
  rw [integral_map h.measurable.aemeasurable hm, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h0 : 0 ≤ 2 * ((N : ℝ)⁻¹ * Function.max
      fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2) := by
    have h1 := Function.le_max (fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2) 1
    have h2 : 0 ≤ Function.max fun σ : Fin N → ℤˣ => ∑ a, patternField[N, σ, x a] ^ 2 / 2 :=
      le_trans (by positivity) h1
    positivity
  have hcol (σ : Fin N → ℤˣ) : WithLp.toLp 2 (Matrix.of x *ᵥ fun i => ((σ i : ℤ) : ℝ)) =
      ∑ i, ((σ i : ℤ) : ℝ) • WithLp.toLp 2 fun a => x a i := by
    ext a
    simp [Matrix.mulVec, dotProduct, mul_comm]
  dsimp only
  rw [← Real.sq_sqrt h0, sqrt_two_mul_max_sum_patternField_sq, mul_pow, inv_pow]
  simp only [hcol]

/-- **A lower bound for the largest energy of the Gaussian Hopfield model.** Let `M N / N → α`, and
let the largest energy per spin converge in `L¹` to `E`. Let `r` be continuous on `[0, 1]` with a
derivative `r'` on `(0, 1)` that extends continuously to `[0, 1]`. If `r 0 ≤ 0` and
`r' < α + 2 √(2 / π) √r` on `[0, 1]`, then `r 1 / 2 ≤ E`. -/
theorem div_two_le_of_tendsto_integral_abs_max_half_mul_sq {r r' : ℝ → ℝ}
    (hr : ContinuousOn r (Icc 0 1)) (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt r (r' t) t)
    (hr' : ContinuousOn r' (Icc 0 1)) (h0 : r 0 ≤ 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, r' t < α + 2 * √(2 / Real.pi) * √(r t))
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hE : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E| ∂patternLaw[M N, N]) atTop (𝓝 0)) :
    r 1 / 2 ≤ E := by
  set c := 2 * √(2 / Real.pi) with hc
  have hc0 : 0 ≤ c := by positivity
  let R := fun N k : ℕ => ∫ x : Fin k → EuclideanSpace ℝ (Fin (M N)),
    (Function.max fun σ : Fin k → ℤˣ => ‖∑ i, ((σ i : ℤ) : ℝ) • x i‖) ^ 2
      ∂(Measure.pi fun _ => stdGaussian (EuclideanSpace ℝ (Fin (M N))))
  have hR0 (N k : ℕ) : 0 ≤ R N k := integral_nonneg fun _ => sq_nonneg _
  have hstep (N k : ℕ) : R N k + M N + c * (√(R N k) - √k) ≤ R N (k + 1) := by
    have h1 := integral_sq_max_norm_signed_sum_add_sqrt_le (E := EuclideanSpace ℝ (Fin (M N))) k
    rw [finrank_euclideanSpace_fin] at h1
    exact h1
  have hε : Tendsto (fun N : ℕ => α - (M N : ℝ) / N + c * √((N : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (hM.const_sub α).add
      (((Real.continuous_sqrt.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat).const_mul c)
  have hcmp := eventually_forall_le_of_hasDerivAt_lt (φ := fun z => α + c * √z)
    (y := fun N k => ((N : ℝ) ^ 2)⁻¹ * R N k)
    (fun a b hab => by dsimp only; gcongr) hr hd hr'
    (continuousOn_const.add (continuousOn_const.mul hr.sqrt)) h hε
    (.of_forall fun N => h0.trans (mul_nonneg (by positivity) (hR0 N 0))) (by
      filter_upwards [eventually_gt_atTop 0] with N hN k hk
      have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hstep N k) (by positivity))
      have e1 : √(((N : ℝ) ^ 2)⁻¹ * R N k) = (N : ℝ)⁻¹ * √(R N k) := by
        rw [Real.sqrt_mul (by positivity), ← inv_pow, Real.sqrt_sq (by positivity)]
      have h5 : √(k : ℝ) ≤ N * √((N : ℝ)⁻¹) := by
        rw [← Real.sqrt_sq hN'.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hN'.le]
        refine Real.sqrt_le_sqrt ?_
        rw [sq, mul_assoc, mul_inv_cancel₀ hN'.ne', mul_one]
        exact_mod_cast hk.le
      have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hc0)
        (by positivity : 0 ≤ ((N : ℝ) ^ 2)⁻¹)
      have e2 : ((N : ℝ) ^ 2)⁻¹ * (c * (N * √((N : ℝ)⁻¹))) = (N : ℝ)⁻¹ * (c * √((N : ℝ)⁻¹)) := by
        field_simp
      rw [e2] at h6
      calc _ = ((N : ℝ) ^ 2)⁻¹ * (R N k + M N + c * √(R N k)) -
            (N : ℝ)⁻¹ * (c * √((N : ℝ)⁻¹)) := by rw [e1]; ring
        _ ≤ _ := by
          rw [mul_sub c, ← add_sub_assoc, mul_sub]
          exact sub_le_sub_left h6 _)
  have hlim := (tendsto_integral_of_tendsto_integral_norm_sub (E := ℝ)
    (.of_forall fun N => (integrable_max_half_mul_sq (M N) N).const_mul (N : ℝ)⁻¹) hE).const_mul 2
  refine (div_le_iff₀' two_pos).2 (ge_of_tendsto hlim ?_)
  filter_upwards [hcmp, eventually_ne_atTop 0] with N hN hN0
  have := hN N le_rfl
  rw [div_self (Nat.cast_ne_zero.2 hN0)] at this
  exact this.trans_eq (two_mul_integral_max_half_mul_sq (M N) N).symm

/-- The bound of `div_two_le_of_tendsto_integral_abs_max_half_mul_sq` for `r t = g (√t)`. If
`g' s = 2 s h s`, then `r' t = h (√t)`. -/
private theorem div_two_le_of_comp_sqrt {g h : ℝ → ℝ} (hg : Continuous g)
    (hd : ∀ s, HasDerivAt g (2 * s * h s) s) (hh : Continuous h) (h0 : g 0 ≤ 0)
    (hlt : ∀ s ∈ Icc (0 : ℝ) 1, h s < α + 2 * √(2 / Real.pi) * √(g s))
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hE : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E| ∂patternLaw[M N, N]) atTop (𝓝 0)) :
    g 1 / 2 ≤ E := by
  have h1 := div_two_le_of_tendsto_integral_abs_max_half_mul_sq (r := fun t => g √t)
    (r' := fun t => h √t) (by fun_prop) (fun t ht => by
      have hs := Real.sqrt_pos.2 ht.1
      refine ((hd √t).comp t (Real.hasDerivAt_sqrt ht.1.ne')).congr_deriv ?_
      field_simp) (by fun_prop) (by simpa using h0)
    (fun t ht => hlt √t ⟨Real.sqrt_nonneg t, Real.sqrt_le_one.2 ht.2⟩) hM hE
  simpa using h1

/-- **An explicit lower bound for the largest energy of the Gaussian Hopfield model:** let
`M N / N → α > 0`, and let the largest energy per spin converge in `L¹` to `E`. Then
`E ≥ (α + (4 / 3) √(2 / π) √α + 4 / (3 π)) / 2`. -/
theorem add_add_div_two_le_of_tendsto_integral_abs_max_half_mul_sq (hα : 0 < α)
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α))
    (hE : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E| ∂patternLaw[M N, N]) atTop (𝓝 0)) :
    (α + 4 / 3 * √(2 / Real.pi) * √α + 4 / (3 * Real.pi)) / 2 ≤ E := by
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 / Real.pi) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 2 / Real.pi := by rw [hc, Real.sq_sqrt (by positivity)]
  have e : 4 / (3 * Real.pi) = 2 / 3 * c ^ 2 := by rw [hc2]; field_simp; norm_num
  rw [e, ← hc]
  have hcont : Continuous fun a : ℝ => (a + 4 / 3 * c * √a + 2 / 3 * c ^ 2) / 2 := by fun_prop
  refine le_of_tendsto ((hcont.tendsto α).mono_left (nhdsWithin_le_nhds (s := Iio α))) ?_
  filter_upwards [Ioo_mem_nhdsLT hα] with a ha
  have h := div_two_le_of_comp_sqrt (g := fun s => a * s ^ 2 + 4 / 3 * c * √a * s ^ 3 +
      2 / 3 * c ^ 2 * s ^ 4) (h := fun s => a + 2 * c * √a * s + 4 / 3 * c ^ 2 * s ^ 2)
    (by fun_prop) (fun s => ?_) (by fun_prop) (by simp) (fun s hs => ?_) hM hE
  · simpa using h
  · refine ((((hasDerivAt_pow 2 s).const_mul a).add ((hasDerivAt_pow 3 s).const_mul _)).add
      ((hasDerivAt_pow 4 s).const_mul _)).congr_deriv ?_
    push_cast
    ring
  · have h1 : √a * s + 2 / 3 * c * s ^ 2 ≤
        √(a * s ^ 2 + 4 / 3 * c * √a * s ^ 3 + 2 / 3 * c ^ 2 * s ^ 4) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h2 : 0 ≤ c ^ 2 * s ^ 4 := by positivity
      have h3 := Real.sq_sqrt ha.1.le
      calc (√a * s + 2 / 3 * c * s ^ 2) ^ 2
          = √a ^ 2 * s ^ 2 + 4 / 3 * c * √a * s ^ 3 + 4 / 9 * (c ^ 2 * s ^ 4) := by ring
        _ ≤ _ := by rw [h3]; linarith
    rw [← hc]
    linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg two_pos.le hc0), ha.2]

/-- The polynomial inequality behind `one_add_div_two_lt_of_tendsto_integral_abs_max_half_mul_sq`.
In the Bernstein basis of degree `8` all coefficients of the difference of the two sides, divided by
`s²`, are nonnegative. -/
private theorem sq_greedy_polynomial_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (0.75894 * s + 0.87496 * s ^ 2 + 0.173925 * s ^ 3 - 0.03894 * s ^ 4) ^ 2 ≤
      2.5464 * (0.22899 * s ^ 2 + 0.50596 * s ^ 3 + 0.43748 * s ^ 4 + 0.06957 * s ^ 5 -
        0.01298 * s ^ 6) := by
  have h (i j : ℕ) : 0 ≤ s ^ i * (1 - s) ^ j :=
    mul_nonneg (pow_nonneg hs.1 i) (pow_nonneg (sub_nonneg.2 hs.2) j)
  have key : 0 ≤ 2.5464 * (0.22899 + 0.50596 * s + 0.43748 * s ^ 2 + 0.06957 * s ^ 3 -
      0.01298 * s ^ 4) - (0.75894 + 0.87496 * s + 0.173925 * s ^ 2 - 0.03894 * s ^ 3) ^ 2 := by
    have h0 := h 0 8
    have h1 := h 1 7
    have h2 := h 2 6
    have h3 := h 3 5
    have h4 := h 4 4
    have h5 := h 5 3
    have h6 := h 6 2
    have h7 := h 7 1
    have h8 := h 8 0
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
    linarith
  have := mul_nonneg (sq_nonneg s) key
  linarith

/-- **The largest energy of the Gaussian Hopfield model exceeds the one of a stored sign pattern**
at `α = 0.229`: if `M N / N → 0.229` and the largest energy per spin converges in `L¹` to `E`, then
`(1 + 0.229) / 2 < E`. -/
theorem one_add_div_two_lt_of_tendsto_integral_abs_max_half_mul_sq
    {M : ℕ → ℕ} (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 0.229))
    (hE : Tendsto (fun N : ℕ => ∫ x, |(N : ℝ)⁻¹ * Function.max (fun σ : Fin N → ℤˣ =>
        ∑ a, patternField[N, σ, x a] ^ 2 / 2) - E| ∂patternLaw[M N, N]) atTop (𝓝 0)) :
    (1 + 0.229) / 2 < E := by
  have h := div_two_le_of_comp_sqrt (g := fun s => 0.22899 * s ^ 2 + 0.50596 * s ^ 3 +
      0.43748 * s ^ 4 + 0.06957 * s ^ 5 - 0.01298 * s ^ 6)
    (h := fun s => 0.22899 + (0.75894 * s + 0.87496 * s ^ 2 + 0.173925 * s ^ 3 - 0.03894 * s ^ 4))
    (by fun_prop) (fun s => ?_) (by fun_prop) (by simp) (fun s hs => ?_) hM hE
  · norm_num at h ⊢
    linarith
  · refine (((((hasDerivAt_pow 2 s).const_mul _).add ((hasDerivAt_pow 3 s).const_mul _)).add
      ((hasDerivAt_pow 4 s).const_mul _)).add ((hasDerivAt_pow 5 s).const_mul _)).sub
      ((hasDerivAt_pow 6 s).const_mul _) |>.congr_deriv ?_
    norm_num
    ring
  · have h1 := Real.le_sqrt_of_sq_le (sq_greedy_polynomial_le hs)
    rw [Real.sqrt_mul (by norm_num)] at h1
    have h2 : √2.5464 ≤ 2 * √(2 / Real.pi) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_d4]
    have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
    norm_num at h3 ⊢
    linarith

end SpinGlasses
