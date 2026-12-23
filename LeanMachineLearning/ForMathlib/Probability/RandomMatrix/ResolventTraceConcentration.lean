/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ResolventBounds
public import LeanMachineLearning.ForMathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace
public import TauCeti.Probability.McDiarmid.RCLike

/-!
# Concentration of the resolvent trace of a Gram matrix with independent columns

Let `X` be a random complex `M × N` matrix with independent columns. The columns may have any laws,
the entries of one column may depend on each other, and no moments are assumed. For real `c` and
nonreal `z`, the normalized resolvent trace `M⁻¹ tr (c X Xᴴ - z)⁻¹` is close to its mean: changing
one column moves it by at most `2 / (M |Im z|)`, so McDiarmid's inequality applies.

## Main results

* `ProbabilityTheory.measureReal_norm_normalizedResolventTrace_gram_sub_integral_ge_le`: the
  Gaussian tail bound for each size.
* `ProbabilityTheory.ae_tendsto_normalizedResolventTrace_gram_sub_integral`: along a sequence of
  matrices, which may depend on each other in any way, the trace minus its mean tends to zero
  almost surely.

Tau Ceti's `TauCeti.Probability.ae_tendsto_spectralMeasure_sampleCovariance_iff_tendsto_expected`
is the analogue for spectral measures and independent rows.

## References

* Z. Bai and J. Silverstein, *Spectral analysis of large dimensional random matrices*, 2010,
  Chapter 3.
-/

@[expose] public section

open TauCeti.Probability
open MeasureTheory Filter Matrix Complex
open scoped NNReal Topology Matrix

namespace ProbabilityTheory

variable {m n Ω : Type*} [Fintype m] [DecidableEq m] [Fintype n] [MeasurableSpace Ω]
  {P : Measure Ω}

/-- The normalized resolvent trace of a real-scaled complex Gram matrix concentrates
when its data columns are independent, with arbitrary column laws. -/
theorem measureReal_norm_normalizedResolventTrace_gram_sub_integral_ge_le
    {X : Ω → Matrix m n ℂ} (hX : ∀ i j, AEMeasurable (fun ω => X ω i j) P)
    (hind : iIndepFun (fun j ω => (X ω).col j) P) (c : ℝ) {z : ℂ} (hz : z.im ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖((c : ℂ) • (X ω * (X ω)ᴴ)).normalizedResolventTrace z -
      ∫ ω', ((c : ℂ) • (X ω' * (X ω')ᴴ)).normalizedResolventTrace z ∂P‖} ≤
      4 * Real.exp (-(t ^ 2 * Fintype.card m ^ 2 * z.im ^ 2 / (8 * Fintype.card n))) := by
  have hrate : -(t ^ 2 * Fintype.card m ^ 2 * z.im ^ 2 / (8 * Fintype.card n)) =
      -t ^ 2 / (2 * (Fintype.card n * (2 / (Fintype.card m * |z.im|)) ^ 2)) := by
    simp only [div_eq_mul_inv, mul_pow, mul_inv, inv_pow, inv_inv, sq_abs]
    ring
  rw [hrate]
  set b : ℝ≥0 := (2 / (Fintype.card m * |z.im|)).toNNReal
  have hbr : (b : ℝ) = 2 / (Fintype.card m * |z.im|) := Real.coe_toNNReal _ (by positivity)
  let M (x : n → m → ℂ) : Matrix m n ℂ := Matrix.of fun i j => x j i
  have hM : Continuous fun x => (c : ℂ) • (M x * (M x)ᴴ) := by
    simp only [M]
    fun_prop
  have hH (x : n → m → ℂ) : ((c : ℂ) • (M x * (M x)ᴴ)).IsHermitian :=
    (isHermitian_mul_conjTranspose_self (M x)).smul (Complex.conj_ofReal c)
  have hmeas := (hM.matrix_normalizedResolventTrace_of_isHermitian hH hz).measurable
  have hMX (ω : Ω) : M (fun j => (X ω).col j) = X ω := by
    ext i j
    rfl
  have h := hind.measureReal_norm_sub_integral_ge_le_of_bounded_differences
    (fun j => aemeasurable_pi_iff.2 fun i => hX i j) _ hmeas (fun _ => b) (fun j x y hxy => ?_) ht
  · simpa only [Function.comp_apply, hMX, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hbr] using h
  have hcol (k : n) (hk : k ≠ j) : (M x).col k = (M y).col k := hxy k hk
  have htrace := Matrix.norm_trace_inv_smul_mul_conjTranspose_sub_le hz c j hcol
  rw [normalizedResolventTrace_def, normalizedResolventTrace_def,
    ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, hbr]
  exact (mul_le_mul_of_nonneg_left htrace (by positivity)).trans_eq (by ring)

variable {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [∀ k, Fintype (n k)]

/-- Almost sure concentration of the normalized resolvent traces of real-scaled complex Gram
matrices with independent columns. The row/column aspect ratio is eventually bounded below
by a positive number and the exponential tails in the column count are summable. -/
theorem ae_tendsto_normalizedResolventTrace_gram_sub_integral
    {Y : (k : ℕ) → Ω → Matrix (m k) (n k) ℂ}
    (hY : ∀ k i j, AEMeasurable (fun ω => Y k ω i j) P)
    (hind : ∀ k, iIndepFun (fun j ω => (Y k ω).col j) P) (c : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsum : ∀ a : ℝ, 0 < a → Summable fun k => Real.exp (-a * Fintype.card (n k)))
    (hdim : ∀ᶠ k in atTop, δ ≤ (Fintype.card (m k) : ℝ) / Fintype.card (n k))
    {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun k =>
      ((c k : ℂ) • (Y k ω * (Y k ω)ᴴ)).normalizedResolventTrace z -
      ∫ ω', ((c k : ℂ) • (Y k ω' * (Y k ω')ᴴ)).normalizedResolventTrace z ∂P)
      atTop (𝓝 0) := by
  have := (hind 0).isProbabilityMeasure
  set S : ℕ → Ω → ℂ := fun k ω =>
    ((c k : ℂ) • (Y k ω * (Y k ω)ᴴ)).normalizedResolventTrace z
  refine ae_tendsto_zero_of_summable_measureReal fun t ht =>
    ⟨fun k => 4 * Real.exp (-(t ^ 2 * δ ^ 2 * z.im ^ 2 / 8) * Fintype.card (n k)), ?_, ?_⟩
  · exact (hsum _ (by positivity)).mul_left 4
  · set a : ℝ := t ^ 2 * δ ^ 2 * z.im ^ 2 / 8 with ha
    filter_upwards [hdim] with k hr
    have h := measureReal_norm_normalizedResolventTrace_gram_sub_integral_ge_le
      (hY k) (hind k) (c k) hz ht.le
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
    have hNr : (0 : ℝ) < Fintype.card (n k) := Nat.cast_pos.2 <|
      Nat.pos_of_ne_zero fun hzero => hδ.not_ge (by simpa [hzero] using hr)
    rw [le_div_iff₀ hNr] at hr
    have hMr : (0 : ℝ) < Fintype.card (m k) := lt_of_lt_of_le (by positivity) hr
    rw [neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity), ha]
    have h2 := pow_le_pow_left₀ (by positivity) hr 2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ t ^ 2 * z.im ^ 2)
    linear_combination h3

end ProbabilityTheory
