/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Gaussian.GaussianIBPCountable
public import LeanMachineLearning.SpinGlasses.Panchenko.Cascade.Tree.CascadeGibbsReal

/-!
# Gaussian integration by parts with random weights

Let `α` be a countable configuration space, `(x, y)` a centred Gaussian field on `α`, and
`W z a ≥ 0` random summable weights that are independent of the field. The Gibbs measure has the
weights `W z a * exp (y a)`. Gaussian integration by parts holds in expectation over the weights and
the field. No integrability has to be assumed, because the expected Gibbs average of `|x a|` has a
bound that does not depend on the weights (`lintegral_gibbs_mul_abs_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SpinGlasses

/-- The Gibbs average of a bounded observable is bounded by the same constant, also when the total
mass of the weights may vanish. -/
theorem abs_tsum_prod_div_mul_le_of_nonneg {J α : Type*} [Fintype J] {W : α → ℝ} (hW : ∀ a, 0 ≤ W a)
    {Φ : (J → α) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hΦ : ∀ σ, |Φ σ| ≤ M) :
    |∑' σ : J → α, (∏ k, W (σ k) / ∑' b, W b) * Φ σ| ≤ M := by
  by_cases h0 : ∑' b, W b = 0
  · rcases isEmpty_or_nonempty J with hJ | ⟨⟨j⟩⟩
    · rw [tsum_eq_single (fun j => hJ.elim j) fun σ h => absurd (Subsingleton.elim _ _) h]
      simpa using hΦ _
    · have : ∀ σ : J → α, (∏ k, W (σ k) / ∑' b, W b) * Φ σ = 0 := fun σ => by
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0, div_zero]), zero_mul]
      simp_rw [this, tsum_zero, abs_zero]; exact hM
  · exact abs_tsum_prod_div_mul_le hW h0 hΦ

/-- **A Cauchy--Schwarz inequality for exponential weights:**
`(∑ G)² ≤ (∑ G e^y) (∑ G e^{-y})`. -/
theorem sq_tsum_le_tsum_mul_exp_mul_tsum {α : Type*} {G y : α → ℝ} (hG : ∀ a, 0 ≤ G a)
    (hs : Summable G) (h1 : Summable fun a => G a * Real.exp (y a))
    (h2 : Summable fun a => G a * Real.exp (-y a)) :
    (∑' a, G a) ^ 2 ≤ (∑' a, G a * Real.exp (y a)) * ∑' a, G a * Real.exp (-y a) := by
  set T := ∑' a, G a
  set Z := ∑' a, G a * Real.exp (y a)
  set N := ∑' a, G a * Real.exp (-y a)
  have hZ : 0 ≤ Z := tsum_nonneg fun a => mul_nonneg (hG a) (Real.exp_pos _).le
  have key : ∀ c : ℝ, 2 * c * T ≤ c ^ 2 * Z + N := fun c => by
    have h := hs.mul_left (2 * c)
    have h' := (h1.mul_left (c ^ 2)).add h2
    have := h.tsum_le_tsum (fun a => ?_) h'
    · rwa [tsum_mul_left, (h1.mul_left (c ^ 2)).tsum_add h2, tsum_mul_left] at this
    · have e : Real.exp (y a) * Real.exp (-y a) = 1 := by rw [← Real.exp_add]; simp
      have p := Real.exp_pos (-y a)
      have : 2 * c ≤ c ^ 2 * Real.exp (y a) + Real.exp (-y a) := by
        have hh : 0 ≤ (c * Real.exp (y a) - 1) ^ 2 * Real.exp (-y a) := by positivity
        have : (c * Real.exp (y a) - 1) ^ 2 * Real.exp (-y a) =
          c ^ 2 * Real.exp (y a) * (Real.exp (y a) * Real.exp (-y a))
            - 2 * c * (Real.exp (y a) * Real.exp (-y a)) + Real.exp (-y a) := by ring
        rw [this, e] at hh
        linarith
      nlinarith [mul_le_mul_of_nonneg_left this (hG a)]
  have hT : 0 ≤ T := tsum_nonneg hG
  rcases hZ.eq_or_lt with h0 | hpos
  · have hz : T = 0 := by
      have h := (hasSum_zero_iff_of_nonneg
        (fun a => mul_nonneg (hG a) (Real.exp_pos (y a)).le)).1
        (by have := h1.hasSum; rwa [show ∑' a, G a * Real.exp (y a) = 0 from h0.symm] at this)
      have : G = 0 := funext fun a => by
        have := congrFun h a
        simpa [(Real.exp_pos (y a)).ne'] using this
      simp [T, this]
    rw [hz, ← h0]; simp
  · have h := key (T / Z)
    have e1 : 2 * (T / Z) * T = 2 * (T ^ 2 / Z) := by ring
    have e2 : (T / Z) ^ 2 * Z = T ^ 2 / Z := by field_simp
    rw [e1, e2] at h
    have : T ^ 2 / Z ≤ N := by linarith
    rwa [div_le_iff₀ hpos, mul_comm] at this

/-- **A bound that does not depend on the weights.** For Gaussian variables `y a` that are centred
with variance at most `v`, and variables `x a` with second moment at most `v`, the expected Gibbs
average of `|x a|` for the weights `G a * exp (y a)` is at most `√v * exp (4 v)`. -/
theorem lintegral_gibbs_mul_abs_le {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Countable α] {x y : α → Ω → ℝ} (hy : IsGaussianProcess y μ)
    (hy0 : ∀ a, ∫ ω, y a ω ∂μ = 0) {v : ℝ} (hx : ∀ a, MemLp (x a) 2 μ)
    (hxv : ∀ a, ∫ ω, x a ω ^ 2 ∂μ ≤ v) (hyv : ∀ a, ∫ ω, y a ω ^ 2 ∂μ ≤ v) {G : α → ℝ}
    (hG : ∀ a, 0 ≤ G a) (hGs : Summable G) :
    ∫⁻ ω, ENNReal.ofReal (∑' a, G a * Real.exp (y a ω) / (∑' b, G b * Real.exp (y b ω)) *
      |x a ω|) ∂μ ≤ ENNReal.ofReal (√v * Real.exp (4 * v)) := by
  have hP := hy.isProbabilityMeasure
  set K := √v * Real.exp (4 * v)
  set T := ∑' a, G a with hTdef
  have hT : 0 ≤ T := tsum_nonneg hG
  have hym : ∀ b, MemLp (y b) 2 μ := fun b => (hy.hasGaussianLaw_eval b).memLp_two
  have hZv : ∀ a b, ∫ ω, (y a ω - y b ω) ^ 2 ∂μ ≤ 4 * v := fun a b => by
    have h := integral_sq_sub_le_two_mul_add (Y := fun _ => 0) ((hym a).sub (hym b)).integrable_sq
      (by simpa using (hym a).integrable_sq) (by simpa using (hym b).integrable_sq)
    simp only [sub_zero, zero_sub, neg_sq] at h
    linarith [hyv a, hyv b]
  have hterm : ∀ a b, ∫⁻ ω, ENNReal.ofReal (|x a ω| * Real.exp (y a ω - y b ω)) ∂μ ≤
      ENNReal.ofReal K := fun a b => by
    have h := eLpNorm_one_mul_exp_le (X := fun ω => |x a ω|) (Z := fun ω => y a ω - y b ω)
      hy.hasGaussianLaw_fun_sub
      (by rw [integral_sub ((hym a).integrable one_le_two) ((hym b).integrable one_le_two),
        hy0, hy0, sub_zero]) (hx a).abs (a := v) (v := 4 * v) (by simpa using hxv a) (hZv a b)
    have hh : AEStronglyMeasurable (fun ω => |x a ω| * Real.exp (y a ω - y b ω)) μ :=
      (hx a).abs.aestronglyMeasurable.mul (Real.measurable_exp.comp_aemeasurable
      ((hym a).aestronglyMeasurable.aemeasurable.sub
        (hym b).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm hh] at h
    refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h
    rw [Real.enorm_eq_ofReal (by positivity)]
  have hpos1 := (ae_summable_and_integrable_tsum_exp hG hGs hy.hasGaussianLaw_eval hyv).1
  have hneg := (ae_summable_and_integrable_tsum_exp (Z := fun a ω => - y a ω) hG hGs
    (fun a => (hy.hasGaussianLaw_eval a).fun_neg) (v := v) (by simpa using hyv)).1
  have hxs := (ae_summable_and_integrable_tsum_mul_exp hG hGs hy.hasGaussianLaw_eval hx hxv hyv).1
  rcases hT.eq_or_lt with h0 | hTpos
  · have : G = 0 := (hasSum_zero_iff_of_nonneg hG).1 (by rw [h0]; exact hGs.hasSum)
    simp [this]
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (∑' a, G a * Real.exp (y a ω) /
      (∑' b, G b * Real.exp (y b ω)) * |x a ω|) ≤
      ∑' a, ∑' b, ENNReal.ofReal (G a / T) * ENNReal.ofReal (G b / T) *
        ENNReal.ofReal (|x a ω| * Real.exp (y a ω - y b ω)) := by
    filter_upwards [hpos1, hneg, hxs] with ω h1 h2 h3
    have hJ := sq_tsum_le_tsum_mul_exp_mul_tsum hG hGs h1 h2
    set Z := ∑' b, G b * Real.exp (y b ω) with hZdef
    set N := ∑' b, G b * Real.exp (-y b ω)
    have hZ0 : 0 ≤ Z := tsum_nonneg fun a => mul_nonneg (hG a) (Real.exp_pos _).le
    have hN0 : 0 ≤ N := tsum_nonneg fun a => mul_nonneg (hG a) (Real.exp_pos _).le
    have hZ : 0 < Z := hZ0.lt_of_ne fun h => by
      rw [← h, zero_mul] at hJ
      nlinarith
    have hA0 : ∀ a, 0 ≤ G a * (|x a ω| * Real.exp (y a ω)) := fun a =>
      mul_nonneg (hG a) (by positivity)
    have e : ∑' a, G a * Real.exp (y a ω) / Z * |x a ω| =
        (∑' a, G a * (|x a ω| * Real.exp (y a ω))) / Z := by
      rw [← tsum_div_const]; exact tsum_congr fun a => by ring
    rw [e]
    have hle : (∑' a, G a * (|x a ω| * Real.exp (y a ω))) / Z ≤
        (∑' a, G a * (|x a ω| * Real.exp (y a ω))) * N / T ^ 2 := by
      rw [div_le_div_iff₀ hZ (by positivity)]
      have hA : 0 ≤ ∑' a, G a * (|x a ω| * Real.exp (y a ω)) := tsum_nonneg hA0
      calc _ ≤ (∑' a, G a * (|x a ω| * Real.exp (y a ω))) * (Z * N) :=
            mul_le_mul_of_nonneg_left hJ hA
        _ = _ := by ring
    refine (ENNReal.ofReal_le_ofReal hle).trans (le_of_eq ?_)
    have e2 : (∑' a, G a * (|x a ω| * Real.exp (y a ω))) * N / T ^ 2 =
        (∑' a, G a / T * (|x a ω| * Real.exp (y a ω))) * ∑' b, G b / T * Real.exp (-y b ω) := by
      simp_rw [div_mul_eq_mul_div, tsum_div_const]
      field_simp
      rfl
    have s1 : Summable fun a => G a / T * (|x a ω| * Real.exp (y a ω)) := by
      simpa only [div_mul_eq_mul_div] using h3.div_const T
    have s2 : Summable fun b => G b / T * Real.exp (-y b ω) := by
      simpa only [div_mul_eq_mul_div] using h2.div_const T
    have p1 : ∀ a, 0 ≤ G a / T := fun a => div_nonneg (hG a) hT
    rw [e2, ENNReal.ofReal_mul (tsum_nonneg fun a => mul_nonneg (p1 a) (by positivity)),
      ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (p1 a) (by positivity)) s1,
      ENNReal.ofReal_tsum_of_nonneg (fun a => mul_nonneg (p1 a) (by positivity)) s2,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun b => ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (p1 a) (by positivity)), ← ENNReal.ofReal_mul (p1 a),
      ← ENNReal.ofReal_mul (mul_nonneg (p1 a) (p1 b)), sub_eq_add_neg, Real.exp_add]
    congr 1; ring
  refine (lintegral_mono_ae hpt).trans ?_
  have hm : ∀ a b, AEMeasurable (fun ω => ENNReal.ofReal (|x a ω| *
      Real.exp (y a ω - y b ω))) μ := fun a b =>
    (((hx a).abs.aestronglyMeasurable.aemeasurable).mul (Real.measurable_exp.comp_aemeasurable
      ((hym a).aestronglyMeasurable.aemeasurable.sub
        (hym b).aestronglyMeasurable.aemeasurable))).ennreal_ofReal
  rw [lintegral_tsum fun a => AEMeasurable.tsum fun b => (hm a b).const_mul _]
  have hsum1 : ∑' a, ENNReal.ofReal (G a / T) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a => div_nonneg (hG a) hT) (hGs.div_const _),
      tsum_div_const, div_self hTpos.ne', ENNReal.ofReal_one]
  calc _ ≤ ∑' a, ∑' b, ENNReal.ofReal (G a / T) * ENNReal.ofReal (G b / T) * ENNReal.ofReal K := by
        refine _root_.tsum_le_tsum fun a => ?_
        rw [lintegral_tsum fun b => (hm a b).const_mul _]
        refine _root_.tsum_le_tsum fun b => ?_
        rw [lintegral_const_mul'' _ (hm a b)]
        gcongr
        exact hterm a b
    _ = ENNReal.ofReal K := by
        simp_rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hsum1, mul_one, hsum1, one_mul]

section Product

variable {E Ω α R : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [Countable α] [Fintype R]
  {ρ : Measure E} [IsFiniteMeasure ρ] {μ : Measure Ω} {x y : α → Ω → ℝ} {v : ℝ}
  {W : E → α → ℝ}

/-- **Integrability of the Gibbs average of a field with random weights.** The weights
`W z a * exp (y a)` contain random variables `W z a` that are independent of the fields `x` and
`y`. -/
theorem integrable_prod_gibbs_mul_eval (hy : IsGaussianProcess y μ)
    (hxm : ∀ a, Measurable (x a)) (hym : ∀ a, Measurable (y a))
    (hx2 : ∀ a, MemLp (x a) 2 μ) (hy0 : ∀ a, ∫ ω, y a ω ∂μ = 0)
    (hxv : ∀ a, ∫ ω, x a ω ^ 2 ∂μ ≤ v) (hyv : ∀ a, ∫ ω, y a ω ^ 2 ∂μ ≤ v)
    (hWm : ∀ a, Measurable fun z => W z a)
    (hW : ∀ᵐ z ∂ρ, (∀ a, 0 ≤ W z a) ∧ Summable (W z))
    (r₀ : R) {Φ : (R → α) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hΦ : ∀ σ, |Φ σ| ≤ M) :
    Integrable (fun p : E × Ω => ∑' σ : R → α, (∏ r, W p.1 (σ r) * Real.exp (y (σ r) p.2) /
        ∑' b, W p.1 b * Real.exp (y b p.2)) * (Φ σ * x (σ r₀) p.2)) (ρ.prod μ) := by
  have hP := hy.isProbabilityMeasure
  have hLm := measurable_tsum_prod_div_mul (K := R) (fun (p : E × Ω) a =>
    W p.1 a * Real.exp (y a p.2)) (fun a =>
    ((hWm a).comp measurable_fst).mul (Real.measurable_exp.comp ((hym a).comp measurable_snd)))
    (fun σ p => Φ σ * x (σ r₀) p.2)
    fun σ => measurable_const.mul ((hxm _).comp measurable_snd)
  refine ⟨hLm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hLm.enorm.aemeasurable]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal M *
    ENNReal.ofReal (√v * Real.exp (4 * v))) ?_) (by
      rw [lintegral_const]; exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _))
  filter_upwards [hW] with z ⟨hz0, hzs⟩
  refine le_trans ?_ (mul_le_mul_right (lintegral_gibbs_mul_abs_le hy hy0 hx2 hxv hyv hz0 hzs) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [(ae_summable_and_integrable_tsum_mul_exp hz0 hzs hy.hasGaussianLaw_eval hx2
    hxv hyv).1] with ω hω
  rw [← ENNReal.ofReal_mul hM, Real.enorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw0 : ∀ a, 0 ≤ W z a * Real.exp (y a ω) := fun a => mul_nonneg (hz0 a) (Real.exp_pos _).le
  by_cases h0 : ∑' b, W z b * Real.exp (y b ω) = 0
  · have : ∀ σ : R → α, (∏ r, W z (σ r) * Real.exp (y (σ r) ω) /
        ∑' b, W z b * Real.exp (y b ω)) * (Φ σ * x (σ r₀) ω) = 0 := fun σ => by
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [h0, div_zero]), zero_mul]
    simp_rw [this, tsum_zero, abs_zero]
    exact mul_nonneg hM (tsum_nonneg fun a => mul_nonneg (div_nonneg (hw0 a) (tsum_nonneg hw0))
      (abs_nonneg _))
  · exact abs_tsum_prod_pi_mul_eval_le (w := fun a => W z a * Real.exp (y a ω) /
      ∑' b, W z b * Real.exp (y b ω)) (fun a => div_nonneg (hw0 a) (tsum_nonneg hw0))
      ((by_contra fun h => h0 (tsum_eq_zero_of_not_summable h) :
        Summable fun a => W z a * Real.exp (y a ω)).div_const _)
      (tsum_div_tsum_eq_one_of_ne_zero h0)
      ((hω.div_const (∑' b, W z b * Real.exp (y b ω))).congr fun a => by ring) hΦ r₀

/-- Integrability of the Gibbs average of a bounded observable for the weights
`W z a * exp (y a)`. -/
theorem integrable_prod_gibbs_of_bound (hym : ∀ a, Measurable (y a))
    [IsFiniteMeasure μ] (hWm : ∀ a, Measurable fun z => W z a)
    (hW : ∀ᵐ z ∂ρ, ∀ a, 0 ≤ W z a)
    {Ψ : (R → α) → ℝ} {K : ℝ} (hK : 0 ≤ K) (hΨ : ∀ σ, |Ψ σ| ≤ K) :
    Integrable (fun p : E × Ω => ∑' σ : R → α, (∏ r, W p.1 (σ r) * Real.exp (y (σ r) p.2) /
        ∑' b, W p.1 b * Real.exp (y b p.2)) * Ψ σ) (ρ.prod μ) := by
  have hLm := measurable_tsum_prod_div_mul (K := R) (fun (p : E × Ω) a =>
    W p.1 a * Real.exp (y a p.2)) (fun a =>
    ((hWm a).comp measurable_fst).mul (Real.measurable_exp.comp ((hym a).comp measurable_snd)))
    (fun σ _ => Ψ σ) fun σ => measurable_const
  have hae : ∀ᵐ p : E × Ω ∂ρ.prod μ, ∀ a, 0 ≤ W p.1 a :=
    Measure.quasiMeasurePreserving_fst.ae hW
  refine Integrable.of_bound hLm.aestronglyMeasurable K (hae.mono fun p hz0 => ?_)
  have h := abs_tsum_prod_div_mul_le_of_nonneg (W := fun a => W p.1 a * Real.exp (y a p.2))
    (fun a => mul_nonneg (hz0 a) (Real.exp_pos _).le) hK hΨ
  rw [Real.norm_eq_abs]
  exact h

/-- **Gaussian integration by parts with random weights.** For the Gibbs weights
`W z a * exp (y a)`, where the random variables `W z a` are nonnegative, summable and independent of
the centred Gaussian fields `x` and `y` with `C a b = E x(a) y(b)`,
`E⟨Φ x(σ^{r₀})⟩ = E⟨Φ (∑_r C(σ^{r₀}, σ^r) - n C(σ^{r₀}, σ^{n+1}))⟩`.
The proof applies the formula for deterministic weights for every `z` and integrates over `z`. -/
theorem integral_prod_gibbs_ibp (hxy : IsGaussianProcess (Sum.elim x y) μ)
    (hxm : ∀ a, Measurable (x a)) (hym : ∀ a, Measurable (y a))
    (hx0 : ∀ a, ∫ ω, x a ω ∂μ = 0) (hy0 : ∀ a, ∫ ω, y a ω ∂μ = 0)
    (hxv : ∀ a, ∫ ω, x a ω ^ 2 ∂μ ≤ v) (hyv : ∀ a, ∫ ω, y a ω ^ 2 ∂μ ≤ v)
    (C : α → α → ℝ) (hC : ∀ a b, C a b = ∫ ω, x a ω * y b ω ∂μ)
    (hWm : ∀ a, Measurable fun z => W z a)
    (hW : ∀ᵐ z ∂ρ, (∀ a, 0 ≤ W z a) ∧ Summable (W z))
    (r₀ : R) {Φ : (R → α) → ℝ} {M : ℝ} (hΦ : ∀ σ, |Φ σ| ≤ M) :
    ∫ p : E × Ω, ∑' σ : R → α, (∏ r, W p.1 (σ r) * Real.exp (y (σ r) p.2) /
        ∑' b, W p.1 b * Real.exp (y b p.2)) * (Φ σ * x (σ r₀) p.2) ∂(ρ.prod μ) =
      ∫ p : E × Ω, ∑' τ : Option R → α, (∏ o, W p.1 (τ o) * Real.exp (y (τ o) p.2) /
        ∑' b, W p.1 b * Real.exp (y b p.2)) * (Φ (fun r => τ (some r)) *
          (∑ r, C (τ (some r₀)) (τ (some r)) -
            Fintype.card R * C (τ (some r₀)) (τ none))) ∂(ρ.prod μ) := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · have : IsEmpty (R → α) := ⟨fun σ => hα.elim (σ r₀)⟩
    have : IsEmpty (Option R → α) := ⟨fun σ => hα.elim (σ none)⟩
    simp only [tsum_empty]
  have hP := hxy.isProbabilityMeasure
  have hM : 0 ≤ M := (abs_nonneg _).trans (hΦ fun _ => a₀)
  have hy : IsGaussianProcess y μ := hxy.comp_right Sum.inr
  have hx2 : ∀ b, MemLp (x b) 2 μ := fun b =>
    (hxy.hasGaussianLaw_eval (t := Sum.inl b)).memLp_two
  have hCb : ∀ a b, |C a b| ≤ v := fun a b => by
    have h := abs_integral_mul_le_weighted_add (hx2 a) (hy.hasGaussianLaw_eval b).memLp_two one_pos
    rw [hC]
    linarith [hxv a, hyv b]
  have hv : 0 ≤ v := (abs_nonneg _).trans (hCb a₀ a₀)
  rw [integral_prod _ (integrable_prod_gibbs_mul_eval hy hxm hym hx2 hy0 hxv hyv hWm hW r₀ hM hΦ),
    integral_prod _ (integrable_prod_gibbs_of_bound (R := Option R) hym hWm (hW.mono fun _ h => h.1)
      (K := M * (Fintype.card R * v + Fintype.card R * v)) (by positivity)
      (abs_mul_sum_sub_card_mul_le hCb hΦ r₀))]
  refine integral_congr_ae ?_
  filter_upwards [hW] with z ⟨hz0, hzs⟩
  exact integral_gibbs_replica_average_gaussian_countable x y hxy hx0 hxv hyv C hC (W z) hz0 hzs
    r₀ Φ hΦ

end Product

end SpinGlasses
