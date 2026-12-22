/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.RandomMatrix.MarchenkoPasturConvergence
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.MatrixInverse
public import TauCeti.Probability.McDiarmid.RCLike

/-!
# The Marchenko--Pastur law almost surely

Changing one column of `X` moves the resolvent trace of `X Xᵀ / N` by at most `2 / |Im z|`, so for
independent columns McDiarmid's inequality gives sub-Gaussian concentration of the Stieltjes
transform about its mean. With the Borel--Cantelli lemma and the convergence in mean, the empirical
spectral measures of `X Xᵀ / N` converge weakly, almost surely, to the Marchenko--Pastur law.

## Main results

* `ProbabilityTheory.measureReal_norm_trace_wishart_resolvent_sub_integral_ge_le`
* `ProbabilityTheory.ae_tendsto_trace_wishart_resolvent_sub_integral`
* `ProbabilityTheory.ae_forall_tendsto_integral_eigenvalues_marchenkoPastur`

## References

* F. Krzakala and L. Zdeborová, *Statistical Physics Methods in Optimization and Machine
  Learning*, Exercise 3.1.
* Z. Bai and J. Silverstein, *Spectral analysis of large dimensional random matrices*, 2010,
  Chapter 3.
-/

@[expose] public section

open TauCeti.Probability
open MeasureTheory Filter Matrix Complex
open scoped NNReal Topology

namespace ProbabilityTheory

variable {m n Ω : Type*} [Fintype m] [DecidableEq m] [Fintype n] [MeasurableSpace Ω]
  {P : Measure Ω}

private theorem measurable_trace_wishart_resolvent {β : Type*} [MeasurableSpace β]
    {M : β → Matrix m n ℂ} (hM : ∀ i j, Measurable fun x => M x i j) (c z : ℂ) :
    Measurable fun x => (Fintype.card m : ℂ)⁻¹ *
      (((c • (M x * (M x)ᵀ) - z • 1)⁻¹).trace) := by
  have hA : Measurable fun x => c • (M x * (M x)ᵀ) - z • (1 : Matrix m m ℂ) := by
    refine Measurable.of_eval fun i => Measurable.of_eval fun i' => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  have h := measurable_nonsing_inv.comp hA
  refine Measurable.const_mul ?_ _
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp
    ((measurable_pi_apply i).comp h)

/-- **Concentration of the Stieltjes transform of a sample covariance matrix** with independent
columns, of arbitrary laws. -/
theorem measureReal_norm_trace_wishart_resolvent_sub_integral_ge_le {X : Ω → m × n → ℝ}
    (hX : ∀ q, AEMeasurable (fun ω => X ω q) P)
    (hind : iIndepFun (fun j ω i => X ω (i, j)) P) {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : z.im ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    let S : Ω → ℂ := fun ω => (Fintype.card m : ℂ)⁻¹ *
      ((((c : ℂ) • (Matrix.of (fun i j => (X ω (i, j) : ℂ)) *
        (Matrix.of (fun i j => (X ω (i, j) : ℂ)))ᵀ) - z • 1)⁻¹).trace)
    P.real {ω | t ≤ ‖S ω - ∫ ω', S ω' ∂P‖} ≤
      4 * Real.exp (-t ^ 2 / (2 * (Fintype.card n * (2 / (Fintype.card m * |z.im|)) ^ 2))) := by
  classical
  intro S
  set b : ℝ≥0 := (2 / (Fintype.card m * |z.im|)).toNNReal with hb
  have hbr : (b : ℝ) = 2 / (Fintype.card m * |z.im|) := Real.coe_toNNReal _ (by positivity)
  have h := hind.measureReal_norm_sub_integral_ge_le_of_bounded_differences
    (fun j => aemeasurable_pi_iff.2 fun i => hX (i, j)) _
    (measurable_trace_wishart_resolvent (M := fun x : n → m → ℝ => Matrix.of fun i j => (x j i : ℂ))
      (fun i j => by simp only [Matrix.of_apply]; fun_prop) c z) (fun _ => b) (fun j x y hxy => ?_) ht
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hbr] using h
  have hstar (w : n → m → ℝ) : (Matrix.of (fun i j => (w j i : ℂ)))ᴴ =
      (Matrix.of (fun i j => (w j i : ℂ)))ᵀ := by
    ext a a'
    simp
  have key := Matrix.norm_trace_inv_smul_mul_conjTranspose_sub_le (z := z) hz hc
    (X := Matrix.of fun i k => (x k i : ℂ)) (Y := Matrix.of fun i k => (y k i : ℂ)) j
    (fun i k hk => by simp [hxy k hk])
  rw [hstar, hstar] at key
  rw [← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, hbr]
  refine (mul_le_mul_of_nonneg_left key (by positivity)).trans_eq ?_
  ring

section Sequence

variable {m n : ℕ → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)] [∀ k, Fintype (n k)]
  [IsProbabilityMeasure P] {X : (k : ℕ) → Ω → m k × n k → ℝ} {α : ℝ}

/-- **Almost sure concentration of the Stieltjes transforms** of `M × N` sample covariance matrices
with independent columns, for `M / N → α > 0` and `N` growing fast enough that
`∑ exp (-a N)` converges for every `a > 0` (for instance `N ≥ k`). -/
theorem ae_tendsto_trace_wishart_resolvent_sub_integral (hX : ∀ k q, AEMeasurable (fun ω => X k ω q) P)
    (hind : ∀ k, iIndepFun (fun j ω i => X k ω (i, j)) P) (hα : 0 < α)
    (hsum : ∀ a : ℝ, 0 < a → Summable fun k => Real.exp (-a * Fintype.card (n k)))
    (hratio : Tendsto (fun k => (Fintype.card (m k) : ℝ) / Fintype.card (n k)) atTop (𝓝 α))
    {z : ℂ} (hz : z.im ≠ 0) :
    let S : (k : ℕ) → Ω → ℂ := fun k ω => (Fintype.card (m k) : ℂ)⁻¹ *
      (((((Fintype.card (n k) : ℂ)⁻¹) • (Matrix.of (fun i j => (X k ω (i, j) : ℂ)) *
        (Matrix.of (fun i j => (X k ω (i, j) : ℂ)))ᵀ) - z • 1)⁻¹).trace)
    ∀ᵐ ω ∂P, Tendsto (fun k => S k ω - ∫ ω', S k ω' ∂P) atTop (𝓝 0) := by
  intro S
  have htail (t : ℝ) (ht : 0 < t) :
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ‖S k ω - ∫ ω', S k ω' ∂P‖ < t := by
    set a : ℝ := t ^ 2 * α ^ 2 * |z.im| ^ 2 / 32 with ha
    have hz' : 0 < |z.im| := abs_pos.2 hz
    have ha0 : 0 < a := by positivity
    have hN : ∀ᶠ k in atTop, 0 < Fintype.card (n k) := by
      have h1 := (hsum 1 one_pos).tendsto_atTop_zero
      filter_upwards [h1.eventually (gt_mem_nhds one_pos)] with k hk
      refine Nat.pos_of_ne_zero fun h0 => ?_
      simp [h0] at hk
    have hbound : ∀ᶠ k in atTop, P.real {ω | t ≤ ‖S k ω - ∫ ω', S k ω' ∂P‖} ≤
        4 * Real.exp (-a * Fintype.card (n k)) := by
      filter_upwards [hN, hratio.eventually (lt_mem_nhds (half_lt_self hα))] with k hk hr
      have h := measureReal_norm_trace_wishart_resolvent_sub_integral_ge_le (hX k) (hind k)
        (c := (Fintype.card (n k) : ℝ)⁻¹) (by positivity) hz ht.le
      simp only [ofReal_inv, ofReal_natCast] at h
      refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num))
      have hNr : (0 : ℝ) < Fintype.card (n k) := Nat.cast_pos.2 hk
      rw [lt_div_iff₀ hNr] at hr
      have hMr : (0 : ℝ) < Fintype.card (m k) := lt_trans (by positivity) hr
      have e : -t ^ 2 / (2 * (Fintype.card (n k) * (2 / (Fintype.card (m k) * |z.im|)) ^ 2)) =
          -(t ^ 2 * |z.im| ^ 2 * (Fintype.card (m k) : ℝ) ^ 2 / (8 * Fintype.card (n k))) := by
        field_simp
        ring
      rw [e, neg_mul, neg_le_neg_iff, le_div_iff₀ (by positivity), ha]
      have h2 := pow_le_pow_left₀ (by positivity) hr.le 2
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ t ^ 2 * |z.im| ^ 2)
      linear_combination h3
    have hs : Summable fun k => P.real {ω | t ≤ ‖S k ω - ∫ ω', S k ω' ∂P‖} :=
      Summable.of_norm_bounded_eventually_nat ((hsum a ha0).mul_left 4)
        (hbound.mono fun k hk => by rwa [Real.norm_of_nonneg measureReal_nonneg])
    have htop : ∑' k, P {ω | t ≤ ‖S k ω - ∫ ω', S k ω' ∂P‖} ≠ ⊤ := by
      have h := hs.tsum_ofReal_ne_top
      simp_rw [ofReal_measureReal (measure_ne_top P _)] at h
      exact h
    filter_upwards [ae_eventually_notMem htop] with ω hω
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
  have hm (q : m k × n k) : AEMeasurable (fun ω => X k ω q) P :=
    (measurable_pi_apply q).comp_aemeasurable (hlaw k).aemeasurable
  have hmap (q : m k × n k) : P.map (fun ω => X k ω q) = ν k q := by
    have h := (measurePreserving_eval (ν k) q).hasLaw.comp (hlaw k)
    exact h.map_eq
  have h : iIndepFun (fun q ω => X k ω q) P := by
    refine (iIndepFun_iff_map_fun_eq_pi_map hm).2 ?_
    rw [(hlaw k).map_eq]
    simp only [hmap]
  -- pass to measurable versions of the entries
  have h' := h.congr fun q => (hm q).ae_eq_mk
  have hc := iIndepFun.curry' (X := fun j i => (hm (i, j)).mk _)
    (fun j i => (hm (i, j)).measurable_mk) (h'.precomp (g := Prod.swap) Prod.swap_injective)
  exact hc.congr fun j => by
    filter_upwards [ae_all_iff.2 fun i => (hm (i, j)).ae_eq_mk] with ω hω
    exact funext fun i => (hω i).symm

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
    refine tendsto_atTop.2 fun N => ?_
    have h := (hsum 1 one_pos).tendsto_atTop_zero
    filter_upwards [h.eventually (gt_mem_nhds (Real.exp_pos (-N)))] with k hk
    rw [Real.exp_lt_exp, neg_one_mul, neg_lt_neg_iff, Nat.cast_lt] at hk
    exact hk.le
  have hmean := tendsto_integral_norm_trace_wishart_resolvent_sub h1 h2 h4 hκ hmom hα hN hratio hz
  have hX (k : ℕ) (q : m k × n k) : AEMeasurable (fun ω => X k ω q) P :=
    (measurable_pi_apply q).comp_aemeasurable (hlaw k).aemeasurable
  filter_upwards [ae_tendsto_trace_wishart_resolvent_sub_integral hX (iIndepFun_columns hlaw) hα
    hsum hratio hz.ne'] with ω hω
  set F : (k : ℕ) → (m k × n k → ℝ) → ℂ := fun k y => (Fintype.card (m k) : ℂ)⁻¹ *
    (((((Fintype.card (n k) : ℂ)⁻¹) • (Matrix.of (fun i j => (y (i, j) : ℂ)) *
      (Matrix.of (fun i j => (y (i, j) : ℂ)))ᵀ) - z • 1)⁻¹).trace) with hF
  have hFm (k : ℕ) : Measurable (F k) :=
    measurable_trace_wishart_resolvent (M := fun y : m k × n k → ℝ =>
      Matrix.of fun i j => (y (i, j) : ℂ))
      (fun i j => by simp only [Matrix.of_apply]; fun_prop) _ _
  have hFint (k : ℕ) : Integrable (F k) (Measure.pi (ν k)) := by
    refine Integrable.of_bound (hFm k).aestronglyMeasurable |z.im|⁻¹ (ae_of_all _ fun y => ?_)
    have hH := isHermitian_smul_mul_transpose_ofReal ((Fintype.card (n k) : ℝ)⁻¹) y
    rw [ofReal_inv, ofReal_natCast] at hH
    exact hH.norm_inv_card_mul_trace_inv_le hz.ne'
  have hEF : Tendsto (fun k => ∫ ω', F k (X k ω') ∂P) atTop
      (𝓝 (resolventTransform (marchenkoPastur α) z)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun k => ?_) hmean)
    have e : ∫ ω', F k (X k ω') ∂P = ∫ y, F k y ∂Measure.pi (ν k) :=
      (hlaw k).integral_comp (hFm k).aestronglyMeasurable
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
theorem ae_forall_tendsto_integral_eigenvalues_marchenkoPastur {κ : ℝ} (hκ : 0 ≤ κ)
    (hmom : ∀ k q, ∫ y, y ^ 4 ∂ν k q ≤ 3 + κ) (hlaw : ∀ k, HasLaw (X k) (Measure.pi (ν k)) P)
    (hα : 0 < α) (hsum : ∀ a : ℝ, 0 < a → Summable fun k => Real.exp (-a * Fintype.card (n k)))
    (hratio : Tendsto (fun k => (Fintype.card (m k) : ℝ) / Fintype.card (n k)) atTop (𝓝 α)) :
    ∀ᵐ ω ∂P, ∀ f : BoundedContinuousFunction ℝ ℝ, Tendsto (fun k => ∫ t, f t ∂(empiricalFiniteMeasure
      (isHermitian_smul_mul_transpose_ofReal ((Fintype.card (n k) : ℝ)⁻¹) (X k ω)).eigenvalues :
        Measure ℝ)) atTop (𝓝 (∫ t, f t ∂marchenkoPastur α)) := by
  have := isProbabilityMeasure_marchenkoPastur hα
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense {z : ℂ // 0 < z.im}
  have hae := (ae_ball_iff hDc).2 fun z (_ : z ∈ D) =>
    ae_tendsto_trace_wishart_resolvent h1 h2 h4 hκ hmom hlaw hα hsum hratio z.2
  filter_upwards [hae] with ω hω f
  set hH := fun k => isHermitian_smul_mul_transpose_ofReal
    ((Fintype.card (n k) : ℝ)⁻¹) (X k ω) with hHdef
  have hne : ∀ᶠ k in atTop, Nonempty (m k) := by
    filter_upwards [hratio.eventually (lt_mem_nhds hα)] with k hk
    exact Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h => by simp [h] at hk)
  classical
  set μs : ℕ → ProbabilityMeasure ℝ := fun k =>
    if h : Nonempty (m k) then
      ⟨(empiricalFiniteMeasure (hH k).eigenvalues : Measure ℝ), inferInstance⟩
    else ⟨marchenkoPastur α, inferInstance⟩ with hμs
  have heq : ∀ᶠ k in atTop,
      (μs k : Measure ℝ) = (empiricalFiniteMeasure (hH k).eigenvalues : Measure ℝ) :=
    hne.mono fun k hk => by simp [hμs, hk]
  have hlim : Tendsto μs atTop (𝓝 ⟨marchenkoPastur α, inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_iff_forall_tendsto_resolventTransform.2 ?_
    refine tendsto_resolventTransform_of_dense (μs := fun k => (μs k : Measure ℝ))
      (μ := marchenkoPastur α) hDd fun w hw => ?_
    refine (hω w hw).congr' ?_
    filter_upwards [heq] with k hk
    have hev : ∀ i, (((hH k).eigenvalues i : ℝ) : ℂ) ≠ (w : ℂ) := fun i h =>
      w.2.ne (by rw [← h, ofReal_im])
    rw [hk, (hH k).resolventTransform_eigenvalues_eq_trace_inv hev]
    simp only [ofReal_inv, ofReal_natCast]
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim f).congr' ?_
  filter_upwards [heq] with k hk
  rw [hk]

end Sequence

end ProbabilityTheory
