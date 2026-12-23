/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.MarchenkoPasturConvergence
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace
public import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
public import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
public import TauCeti.Probability.Independence.Matrix
public import TauCeti.Probability.McDiarmid.RCLike

/-!
# The Marchenko--Pastur law almost surely

Changing one column of `X` moves the resolvent trace of `X Xᵀ / N` by at most `2 / |Im z|`, so for
independent columns McDiarmid's inequality gives sub-Gaussian concentration of the Stieltjes
transform about its mean. With the Borel--Cantelli lemma and the convergence in mean, the empirical
spectral measures of `X Xᵀ / N` converge weakly, almost surely, to the Marchenko--Pastur law.

## Main results

* `ProbabilityTheory.measureReal_norm_normalizedResolventTrace_gram_sub_integral_ge_le`
* `ProbabilityTheory.ae_tendsto_normalizedResolventTrace_gram_sub_integral`
* `ProbabilityTheory.ae_tendsto_empiricalFiniteMeasure_marchenkoPastur`

## References

* F. Krzakala and L. Zdeborová, *Statistical Physics Methods in Optimization and Machine
  Learning*, Exercise 3.1.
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
      4 * Real.exp (-t ^ 2 / (2 * (Fintype.card n * (2 / (Fintype.card m * |z.im|)) ^ 2))) := by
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

section Sequence

variable {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [∀ k, Fintype (n k)]
  [IsProbabilityMeasure P] {X : (k : ℕ) → Ω → m k × n k → ℝ} {α : ℝ}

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
  set S : ℕ → Ω → ℂ := fun k ω =>
    ((c k : ℂ) • (Y k ω * (Y k ω)ᴴ)).normalizedResolventTrace z
  have htail (t : ℝ) (ht : 0 < t) :
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ‖S k ω - ∫ ω', S k ω' ∂P‖ < t := by
    set a : ℝ := t ^ 2 * δ ^ 2 * |z.im| ^ 2 / 8 with ha
    have hz' : 0 < |z.im| := abs_pos.2 hz
    have ha0 : 0 < a := by positivity
    have hbound : ∀ᶠ k in atTop, P.real {ω | t ≤ ‖S k ω - ∫ ω', S k ω' ∂P‖} ≤
        4 * Real.exp (-a * Fintype.card (n k)) := by
      filter_upwards [hdim] with k hr
      have h := measureReal_norm_normalizedResolventTrace_gram_sub_integral_ge_le
        (hY k) (hind k) (c k) hz ht.le
      refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
      have hNr : (0 : ℝ) < Fintype.card (n k) := Nat.cast_pos.2 <|
        Nat.pos_of_ne_zero fun hzero => hδ.not_ge (by simpa [hzero] using hr)
      rw [le_div_iff₀ hNr] at hr
      have hMr : (0 : ℝ) < Fintype.card (m k) := lt_of_lt_of_le (by positivity) hr
      have e : -t ^ 2 / (2 * (Fintype.card (n k) * (2 / (Fintype.card (m k) * |z.im|)) ^ 2)) =
          -(t ^ 2 * |z.im| ^ 2 * (Fintype.card (m k) : ℝ) ^ 2 / (8 * Fintype.card (n k))) := by
        field_simp
        ring
      rw [e, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity), ha]
      have h2 := pow_le_pow_left₀ (by positivity) hr 2
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ t ^ 2 * |z.im| ^ 2)
      linear_combination h3
    filter_upwards [TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le
      ((hsum a ha0).mul_left 4) hbound] with ω hω
    exact hω.mono fun k hk => not_le.1 hk
  have h := ae_all_iff.2 fun r : ℕ => htail (1 / (r + 1)) (by positivity)
  filter_upwards [h] with ω hω
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  exact (hω r).mono fun k hk => hk.trans hr

variable {ν : (k : ℕ) → m k × n k → Measure ℝ} [∀ k q, IsProbabilityMeasure (ν k q)]

omit [∀ k, DecidableEq (m k)] in
/-- Entries with a product law have independent columns. -/
private theorem iIndepFun_columns (hlaw : ∀ k, HasLaw (X k) (Measure.pi (ν k)) P) (k : ℕ) :
    iIndepFun (fun j ω i => X k ω (i, j)) P := by
  have hentry (q : m k × n k) : HasLaw (fun ω => X k ω q) (ν k q) P :=
    (measurePreserving_eval (ν k) q).hasLaw.comp (hlaw k)
  exact ((iIndepFun_iff_hasLaw_pi_pi hentry).2 (hlaw k)).matrix_col
    (X := fun ω => Matrix.of fun i j => X k ω (i, j)) (fun i j => (hentry (i, j)).aemeasurable)

variable (h1 : ∀ k q, ∫ y, y ∂ν k q = 0) (h2 : ∀ k q, ∫ y, y ^ 2 ∂ν k q = 1)
  (h4 : ∀ k q, MemLp (fun y => y) 4 (ν k q))

include h1 h2 h4

/-- **The Marchenko--Pastur theorem for the Stieltjes transform, almost surely.** -/
theorem ae_tendsto_trace_wishart_resolvent {κ : ℝ} (hκ : 0 ≤ κ)
    (hmom : ∀ k q, ∫ y, y ^ 4 ∂ν k q ≤ 3 + κ) (hlaw : ∀ k, HasLaw (X k) (Measure.pi (ν k)) P)
    (hα : 0 < α) (hsum : ∀ a : ℝ, 0 < a → Summable fun k => Real.exp (-a * Fintype.card (n k)))
    (hratio : Tendsto (fun k => (Fintype.card (m k) : ℝ) / Fintype.card (n k)) atTop (𝓝 α))
    {z : ℂ} (hz : 0 < z.im) :
    ∀ᵐ ω ∂P, Tendsto (fun k => (Fintype.card (m k) : ℂ)⁻¹ *
      (((((Fintype.card (n k) : ℂ)⁻¹) • (Matrix.of (fun i j => (X k ω (i, j) : ℂ)) *
        (Matrix.of (fun i j => (X k ω (i, j) : ℂ)))ᵀ) - z • 1)⁻¹).trace))
      atTop (𝓝 (resolventTransform (marchenkoPastur α) z)) := by
  have := isProbabilityMeasure_marchenkoPastur hα
  have hN : Tendsto (fun k => Fintype.card (n k)) atTop atTop := by
    have he := Real.tendsto_exp_comp_nhds_zero.mp ((hsum 1 one_pos).tendsto_atTop_zero)
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    simpa only [neg_one_mul, tendsto_neg_atBot_iff] using he
  have hmean := tendsto_integral_norm_trace_wishart_resolvent_sub h1 h2 h4 hκ hmom hα hN hratio hz
  have hX (k : ℕ) (q : m k × n k) : AEMeasurable (fun ω => X k ω q) P :=
    (measurable_pi_apply q).comp_aemeasurable (hlaw k).aemeasurable
  let Xc (k : ℕ) (ω : Ω) : Matrix (m k) (n k) ℂ :=
    Matrix.of fun i j => (X k ω (i, j) : ℂ)
  have hXc (k : ℕ) (i : m k) (j : n k) : AEMeasurable (fun ω => Xc k ω i j) P :=
    measurable_ofReal.comp_aemeasurable (hX k (i, j))
  have hindc (k : ℕ) : iIndepFun (fun j ω => (Xc k ω).col j) P :=
    (iIndepFun_columns hlaw k).comp (fun _ v i => (v i : ℂ)) fun _ => by fun_prop
  have hstar (k : ℕ) (ω : Ω) : (Xc k ω)ᴴ = (Xc k ω)ᵀ := by
    ext i j
    simp [Xc]
  have hconc := ae_tendsto_normalizedResolventTrace_gram_sub_integral hXc hindc
      (fun k => (Fintype.card (n k) : ℝ)⁻¹) (half_pos hα) hsum
      ((hratio.eventually (lt_mem_nhds (half_lt_self hα))).mono fun _ h => h.le) hz.ne'
  simp only [normalizedResolventTrace_def, ofReal_inv, ofReal_natCast, hstar, Xc] at hconc
  filter_upwards [hconc] with ω hω
  set F : (k : ℕ) → (m k × n k → ℝ) → ℂ := fun k y => (Fintype.card (m k) : ℂ)⁻¹ *
    (((((Fintype.card (n k) : ℂ)⁻¹) • (Matrix.of (fun i j => (y (i, j) : ℂ)) *
      (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ) - z • 1)⁻¹).trace) with hF
  have hcont (k : ℕ) : Continuous (F k) := by
    have hc : Continuous fun y : m k × n k → ℝ =>
        (Fintype.card (n k) : ℂ)⁻¹ • (Matrix.of (fun i j => (y (i, j) : ℂ)) *
          (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ) := by fun_prop
    have hH (y : m k × n k → ℝ) := isHermitian_smul_mul_transpose_ofReal
      ((Fintype.card (n k) : ℝ)⁻¹) y
    simpa only [normalizedResolventTrace_def, ofReal_inv, ofReal_natCast] using
      hc.matrix_normalizedResolventTrace_of_isHermitian
        (fun y => by simpa only [ofReal_inv, ofReal_natCast] using hH y) hz.ne'
  have hFint (k : ℕ) : Integrable (F k) (Measure.pi (ν k)) := by
    refine Integrable.of_bound (hcont k).aestronglyMeasurable |z.im|⁻¹ (ae_of_all _ fun y => ?_)
    have hH := isHermitian_smul_mul_transpose_ofReal ((Fintype.card (n k) : ℝ)⁻¹) y
    rw [ofReal_inv, ofReal_natCast] at hH
    exact hH.norm_inv_card_mul_trace_inv_le hz.ne'
  have hEF : Tendsto (fun k => ∫ ω', F k (X k ω') ∂P) atTop
      (𝓝 (resolventTransform (marchenkoPastur α) z)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun k => ?_) hmean)
    have e : ∫ ω', F k (X k ω') ∂P = ∫ y, F k y ∂Measure.pi (ν k) :=
      (hlaw k).integral_comp (hcont k).aestronglyMeasurable
    have hc : ∫ y, F k y ∂Measure.pi (ν k) - resolventTransform (marchenkoPastur α) z =
        ∫ y, (F k y - resolventTransform (marchenkoPastur α) z) ∂Measure.pi (ν k) := by
      rw [integral_sub (hFint k) (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [e, hc]
    exact norm_integral_le_integral_norm _
  have h := hω.add hEF
  rw [zero_add] at h
  exact h.congr fun k => sub_add_cancel _ _

/-- **The Marchenko--Pastur law, almost surely** (Krzakala--Zdeborová, Exercise 3.1): with
probability one, the empirical spectral measures of `X Xᵀ / N` converge weakly to the
Marchenko--Pastur law of ratio `α`. -/
theorem ae_tendsto_empiricalFiniteMeasure_marchenkoPastur {κ : ℝ} (hκ : 0 ≤ κ)
    (hmom : ∀ k q, ∫ y, y ^ 4 ∂ν k q ≤ 3 + κ) (hlaw : ∀ k, HasLaw (X k) (Measure.pi (ν k)) P)
    (hα : 0 < α) (hsum : ∀ a : ℝ, 0 < a → Summable fun k => Real.exp (-a * Fintype.card (n k)))
    (hratio : Tendsto (fun k => (Fintype.card (m k) : ℝ) / Fintype.card (n k)) atTop (𝓝 α)) :
    ∀ᵐ ω ∂P, Tendsto (fun k => empiricalFiniteMeasure
      (isHermitian_smul_mul_transpose_ofReal ((Fintype.card (n k) : ℝ)⁻¹) (X k ω)).eigenvalues)
      atTop (𝓝 ⟨marchenkoPastur α, by
        let := isProbabilityMeasure_marchenkoPastur hα
        infer_instance⟩) := by
  have := isProbabilityMeasure_marchenkoPastur hα
  have hne : ∀ᶠ k in atTop, Nonempty (m k) := by
    filter_upwards [hratio.eventually (lt_mem_nhds hα)] with k hk
    exact Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h => by simp [h] at hk)
  let hH k ω := isHermitian_smul_mul_transpose_ofReal
    ((Fintype.card (n k) : ℝ)⁻¹) (X k ω)
  classical
  let μs (k : ℕ) (ω : Ω) : ProbabilityMeasure ℝ :=
    if h : Nonempty (m k) then
      ⟨(empiricalFiniteMeasure (hH k ω).eigenvalues : Measure ℝ), inferInstance⟩
    else ⟨marchenkoPastur α, inferInstance⟩
  have heq (ω : Ω) : ∀ᶠ k in atTop,
      (μs k ω : Measure ℝ) = (empiricalFiniteMeasure (hH k ω).eigenvalues : Measure ℝ) :=
    hne.mono fun k hk => by simp [μs, hk]
  have hlim : ∀ᵐ ω ∂P,
      Tendsto (fun k => μs k ω) atTop (𝓝 ⟨marchenkoPastur α, inferInstance⟩) := by
    refine ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform fun z hz => ?_
    filter_upwards [ae_tendsto_trace_wishart_resolvent h1 h2 h4 hκ hmom hlaw hα hsum hratio hz]
      with ω hω
    refine hω.congr' ?_
    filter_upwards [heq ω] with k hk
    have hev (i : m k) : (((hH k ω).eigenvalues i : ℝ) : ℂ) ≠ z := fun h =>
      hz.ne' (by rw [← h, ofReal_im])
    rw [hk, (hH k ω).resolventTransform_eigenvalues_eq_trace_inv hev]
    simp only [ofReal_inv, ofReal_natCast]
  filter_upwards [hlim] with ω hω
  refine ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).1 hω).congr' ?_
  exact (heq ω).mono fun k hk => FiniteMeasure.toMeasure_injective hk

end Sequence

end ProbabilityTheory
