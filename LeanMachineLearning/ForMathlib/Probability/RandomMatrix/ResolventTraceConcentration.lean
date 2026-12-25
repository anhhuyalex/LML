/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.RankSupport
public import LeanMachineLearning.ForMathlib.LinearAlgebra.Matrix.ResolventBounds
public import LeanMachineLearning.ForMathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.ResolventTraceIntegrable
public import TauCeti.Analysis.Matrix.Resolvent.RankBound
public import TauCeti.Probability.McDiarmid.RCLike

/-!
# Concentration of the resolvent trace of a random Hermitian matrix

Let a Hermitian matrix be a function of independent random inputs, with arbitrary laws, such that
changing input `j` alone changes the matrix by rank at most `r j`. Then for nonreal `z` the
normalized resolvent trace `N⁻¹ tr (H - z)⁻¹` is close to its mean: changing input `j` moves it by
at most `r j / (N |Im z|)`, so McDiarmid's inequality applies. No moments are assumed.

Two structures give rank two. A Gram matrix `c X Xᴴ` with independent columns is one. A matrix
whose entry `(a, b)` depends only on the inputs `a` and `b` is another; this covers kernel matrices
and the linear pencil of random features regression.

## Main results

* `ProbabilityTheory.measureReal_norm_normalizedResolventTrace_sub_integral_ge_le_of_rank`: the
  Gaussian tail bound under a rank condition.
* `ProbabilityTheory.measureReal_norm_normalizedResolventTrace_kernel_sub_integral_ge_le`: the
  case of entries `h a b (x a) (x b)`, and
  `ProbabilityTheory.ae_tendsto_normalizedResolventTrace_kernel_sub_integral` its almost sure form.
* `ProbabilityTheory.measureReal_norm_normalizedResolventTrace_gram_sub_integral_ge_le` and
  `ProbabilityTheory.ae_tendsto_normalizedResolventTrace_gram_sub_integral`: Gram matrices with
  independent columns.

Tau Ceti has the deterministic rank bound, and
`TauCeti.Probability.ae_tendsto_spectralMeasure_sampleCovariance_iff_tendsto_expected` is the
analogue for spectral measures and independent rows.

## References

* Z. Bai and J. Silverstein, *Spectral analysis of large dimensional random matrices*, 2010,
  Chapter 3 (the martingale or bounded differences argument).
* S. Mei and A. Montanari, *The generalization error of random features regression*,
  arXiv:1908.05355 (the linear pencil).
-/

@[expose] public section

open TauCeti.Probability
open MeasureTheory Filter Matrix Complex
open scoped NNReal Topology Matrix

namespace ProbabilityTheory

variable {m n Ω : Type*} [Fintype m] [DecidableEq m] [Fintype n] [MeasurableSpace Ω]
  {P : Measure Ω}

/-- **Concentration of the resolvent trace.** If `H x` is Hermitian and changing the input `x j`
alone changes it by rank at most `r j`, then at independent inputs its normalized resolvent trace
has a Gaussian tail around its mean. -/
theorem measureReal_norm_normalizedResolventTrace_sub_integral_ge_le_of_rank
    {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ j, MeasurableSpace (α j)]
    {X : ∀ j, Ω → α j} (hX : ∀ j, AEMeasurable (X j) P) (hind : iIndepFun X P)
    {H : (∀ j, α j) → Matrix m m ℂ} (hH : Measurable H) (hHh : ∀ x, (H x).IsHermitian)
    (r : ι → ℕ) (hrank : ∀ j x y, (∀ k ≠ j, x k = y k) → (H x - H y).rank ≤ r j)
    {z : ℂ} (hz : z.im ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖(H fun j => X j ω).normalizedResolventTrace z -
      ∫ ω', (H fun j => X j ω').normalizedResolventTrace z ∂P‖} ≤
      4 * Real.exp (-(t ^ 2 * Fintype.card m ^ 2 * z.im ^ 2 / (2 * ∑ j, (r j : ℝ) ^ 2))) := by
  set b : ι → ℝ≥0 := fun j => (r j / (Fintype.card m * |z.im|)).toNNReal
  have hbr (j : ι) : (b j : ℝ) = r j / (Fintype.card m * |z.im|) :=
    Real.coe_toNNReal _ (by positivity)
  have hrate : -(t ^ 2 * Fintype.card m ^ 2 * z.im ^ 2 / (2 * ∑ j, (r j : ℝ) ^ 2)) =
      -t ^ 2 / (2 * ∑ j, (b j : ℝ) ^ 2) := by
    have hsum : ∑ j, (b j : ℝ) ^ 2 =
        (∑ j, (r j : ℝ) ^ 2) / (Fintype.card m ^ 2 * z.im ^ 2) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by rw [hbr, div_pow, mul_pow, sq_abs]
    rw [hsum]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [hrate]
  refine hind.measureReal_norm_sub_integral_ge_le_of_bounded_differences hX _
    (hH.normalizedResolventTrace z) b (fun j x y hxy => ?_) ht
  refine ((hHh x).norm_normalizedResolventTrace_sub_le_rank (hHh y) hz).trans ?_
  rw [hbr]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hrank j x y hxy) (by positivity)

/-- **Kernel-type matrices.** If the entry `(a, b)` of a Hermitian matrix depends only on the two
independent inputs `x a` and `x b`, its normalized resolvent trace has a Gaussian tail around its
mean, with rate proportional to the size. -/
theorem measureReal_norm_normalizedResolventTrace_kernel_sub_integral_ge_le
    {α : m → Type*} [∀ a, MeasurableSpace (α a)]
    {X : ∀ a, Ω → α a} (hX : ∀ a, AEMeasurable (X a) P) (hind : iIndepFun X P)
    {h : ∀ a b, α a → α b → ℂ} (hh : ∀ a b, Measurable fun p : α a × α b => h a b p.1 p.2)
    (hHh : ∀ x : ∀ a, α a, (Matrix.of fun a b => h a b (x a) (x b)).IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖(Matrix.of fun a b => h a b (X a ω) (X b ω)).normalizedResolventTrace z -
      ∫ ω', (Matrix.of fun a b => h a b (X a ω') (X b ω')).normalizedResolventTrace z ∂P‖} ≤
      4 * Real.exp (-(t ^ 2 * Fintype.card m * z.im ^ 2 / 8)) := by
  have hmeas : Measurable fun x : ∀ a, α a => Matrix.of fun a b => h a b (x a) (x b) :=
    Measurable.of_eval_matrix _ fun a b =>
      (hh a b).comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b))
  refine (measureReal_norm_normalizedResolventTrace_sub_integral_ge_le_of_rank hX hind hmeas hHh
    (fun _ => 2) (fun j x y hxy => ?_) hz ht).trans_eq ?_
  · refine rank_le_card_add_card_of_forall_eq_zero {j} {j} fun a ha b hb => ?_
    rw [Finset.mem_singleton] at ha hb
    simp [hxy a ha, hxy b hb]
  · rcases eq_or_ne (Fintype.card m) 0 with h0 | h0
    · simp [h0]
    have h0' : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 3
    field_simp
    ring

/-- The normalized resolvent trace of a real-scaled complex Gram matrix concentrates
when its data columns are independent, with arbitrary column laws. -/
theorem measureReal_norm_normalizedResolventTrace_gram_sub_integral_ge_le
    {X : Ω → Matrix m n ℂ} (hX : ∀ i j, AEMeasurable (fun ω => X ω i j) P)
    (hind : iIndepFun (fun j ω => (X ω).col j) P) (c : ℝ) {z : ℂ} (hz : z.im ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖((c : ℂ) • (X ω * (X ω)ᴴ)).normalizedResolventTrace z -
      ∫ ω', ((c : ℂ) • (X ω' * (X ω')ᴴ)).normalizedResolventTrace z ∂P‖} ≤
      4 * Real.exp (-(t ^ 2 * Fintype.card m ^ 2 * z.im ^ 2 / (8 * Fintype.card n))) := by
  let M (x : n → m → ℂ) : Matrix m n ℂ := Matrix.of fun i j => x j i
  have hM : Continuous fun x => (c : ℂ) • (M x * (M x)ᴴ) := by
    simp only [M]
    fun_prop
  have h := measureReal_norm_normalizedResolventTrace_sub_integral_ge_le_of_rank
    (X := fun j ω => (X ω).col j) (fun j => aemeasurable_pi_iff.2 fun i => hX i j) hind
    (H := fun x => (c : ℂ) • (M x * (M x)ᴴ)) (Measurable.of_eval_matrix _ fun a b =>
      (hM.matrix_elem a b).measurable)
    (fun x => (isHermitian_mul_conjTranspose_self (M x)).smul (Complex.conj_ofReal c))
    (fun _ => 2) (fun j x y hxy => rank_smul_mul_conjTranspose_sub_le _ j hxy) hz ht
  refine h.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 3
  ring

/-- **Almost sure concentration for kernel-type matrices** of growing size. -/
theorem ae_tendsto_normalizedResolventTrace_kernel_sub_integral
    {m : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)]
    {α : ∀ k, m k → Type*} [∀ k a, MeasurableSpace (α k a)]
    {X : ∀ k a, Ω → α k a} (hX : ∀ k a, AEMeasurable (X k a) P) (hind : ∀ k, iIndepFun (X k) P)
    {h : ∀ k a b, α k a → α k b → ℂ}
    (hh : ∀ k a b, Measurable fun p : α k a × α k b => h k a b p.1 p.2)
    (hHh : ∀ k (x : ∀ a, α k a), (Matrix.of fun a b => h k a b (x a) (x b)).IsHermitian)
    (hsum : ∀ c : ℝ, 0 < c → Summable fun k => Real.exp (-c * Fintype.card (m k)))
    {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun k =>
      (Matrix.of fun a b => h k a b (X k a ω) (X k b ω)).normalizedResolventTrace z -
      ∫ ω', (Matrix.of fun a b => h k a b (X k a ω') (X k b ω')).normalizedResolventTrace z ∂P)
      atTop (𝓝 0) := by
  have := (hind 0).isProbabilityMeasure
  refine ae_tendsto_zero_of_summable_measureReal fun t ht =>
    ⟨fun k => 4 * Real.exp (-(t ^ 2 * z.im ^ 2 / 8) * Fintype.card (m k)),
      (hsum _ (by positivity)).mul_left 4, .of_forall fun k => ?_⟩
  refine (measureReal_norm_normalizedResolventTrace_kernel_sub_integral_ge_le
    (hX k) (hind k) (hh k) (hHh k) hz ht.le).trans_eq ?_
  congr 2
  ring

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
