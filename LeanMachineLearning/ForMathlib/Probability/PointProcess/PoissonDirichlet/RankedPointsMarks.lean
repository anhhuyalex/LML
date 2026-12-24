/-
Copyright (c) 2026 LML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.HomogeneousFunctional
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProdMapWithDensity
public import LeanMachineLearning.ForMathlib.Probability.HasLaw
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.GaussianMarks
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.LogSum
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.PowerMap
public import LeanMachineLearning.ForMathlib.Probability.PointProcess.PoissonDirichlet.RankedPointsLaw
import TauCeti.Probability.Moments.LaplaceDeterminacy.Multivariate

/-!
# Marks, sums and powers of the ranked points

Let `u₀ > u₁ > …` be the points of the Poisson process with intensity `ζ x ^ (-1 - ζ) dx` on `(0,
∞)`, with `0 < ζ < 1`, and let `Yₙ` be i.i.d. marks of law `τ`, independent of the points. The
hypothesis `h` of this file says this for the pair `(u, Y)`.

## Main results

* `ProbabilityTheory.exists_perm_hasLaw_ranked_marks`: if `X ^ ζ • τ` is mapped to `c ^ ζ • τ'` by
  `Φ`, then the points `uₙ X(Yₙ) / c` with the marks `Φ(Yₙ)`, in decreasing order, are ranked points
  of the same process with i.i.d. marks of law `τ'`. This is Theorem 2.6 of Panchenko with Eq.
  (2.24).
* `ProbabilityTheory.exists_perm_identDistrib_ranked_marks_parameter`: the version in which `X`, `Φ`
  and `τ'` depend on a parameter, with a permutation that is measurable in the parameter.
* `ProbabilityTheory.exists_perm_hasLaw_poissonDirichlet_marks`: the same for the normalized points,
  which have the Poisson-Dirichlet distribution, and for Gaussian marks Eq. (2.26).
* `ProbabilityTheory.identDistrib_tsum_ranked_mul_marks`: `∑ uₙ X(Yₙ)` has the law of
  `(E X(Y) ^ ζ) ^ (1 / ζ) ∑ uₙ`, with the consequences for the moments and the logarithm.
* `ProbabilityTheory.identDistrib_tsum_ranked_pair_of_rescaled`,
  `ProbabilityTheory.identDistrib_tsum_ranked_of_rescaled`: if `X(t, ·)` has the law of `c(t) V`,
  then `∑ uₙ X(tₙ, sₙ)` has the law of `(E c ^ ζ) ^ (1 / ζ) ∑ uₙ V(sₙ)`.
* `ProbabilityTheory.HasLaw.rankedZetaPoissonLaw_rpow`: the powers `uₙ ^ e` are the ranked points of
  the process with parameter `ζ / e`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω T S : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
  {P : Measure Ω} {ζ : ℝ} {τ : Measure T} [IsProbabilityMeasure τ] {u : Ω → ℕ → ℝ≥0∞}
  {Y : Ω → ℕ → T} {X : T → ℝ≥0∞}

/-- Multiplication by `y ∈ (0, ∞)` multiplies the intensity `ζ x ^ (-1 - ζ) dx` by `y ^ ζ`. -/
theorem zetaPoissonMeasure_map_ofReal_map_mul (hζ : 0 < ζ) {y : ℝ≥0∞} (hy0 : 0 < y) (hy : y < ∞) :
    ((zetaPoissonMeasure ζ).map ENNReal.ofReal).map (fun x => x * y) =
      y ^ ζ • (zetaPoissonMeasure ζ).map ENNReal.ofReal := by
  have hy' : 0 < y.toReal := ENNReal.toReal_pos hy0.ne' hy.ne
  rw [Measure.map_map (by fun_prop) ENNReal.measurable_ofReal]
  have : (fun x : ℝ≥0∞ => x * y) ∘ ENNReal.ofReal = ENNReal.ofReal ∘ fun x => x * y.toReal := by
    funext x
    simp [ENNReal.ofReal_mul' hy'.le, ENNReal.ofReal_toReal hy.ne]
  rw [this, ← Measure.map_map ENNReal.measurable_ofReal (by fun_prop),
    zetaPoissonMeasure_map_mul hζ hy', Measure.map_smul, ← ENNReal.ofReal_rpow_of_pos hy',
    ENNReal.ofReal_toReal hy.ne]
  exact ENNReal.measurable_ofReal.aemeasurable

/-- **Invariance of the ranked points under a change of the points and of the marks** (Panchenko,
Theorem 2.6 and Eq. (2.24)). Let `u₀ > u₁ > …` be the points of the Poisson process with intensity
`ζ x ^ (-1 - ζ) dx`, with i.i.d. marks `Yₙ` of law `τ`. Let `X > 0`, and let `Φ`
map the measure with density `X ^ ζ` with respect to `τ` to `c ^ ζ • τ'`, for a probability measure
`τ'`. There is a random permutation `π` that puts the points `uₙ X(Yₙ)` in decreasing order. In this
order, the points divided by `c` are the ranked points of the same process, and the new marks
`Φ(Yₙ)` are i.i.d. with law `τ'` and independent of them. -/
theorem exists_perm_hasLaw_ranked_marks (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hX : Measurable X)
    (hX0 : ∀ᵐ t ∂τ, 0 < X t) {Φ : T → S} (hΦ : Measurable Φ)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) {τ' : Measure S} [IsProbabilityMeasure τ']
    (hτ : (τ.withDensity fun t => X t ^ ζ).map Φ = c ^ ζ • τ')
    (h : HasLaw (fun ω => (u ω, Y ω))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ)) P) :
    ∃ π : Ω → Equiv.Perm ℕ, (∀ n m, MeasurableSet {ω | π ω n = m}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun n => u ω (π ω n) * X (Y ω (π ω n))) ∧
      HasLaw (fun ω => (fun n => u ω (π ω n) * X (Y ω (π ω n)) / c, fun n => Φ (Y ω (π ω n))))
        ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ')) P := by
  obtain ⟨hu, hY, huY⟩ := h.fst_snd_indepFun_of_prod
  have hum := hu.aemeasurable
  have hYm := hY.aemeasurable
  -- the density has the finite total mass `c ^ ζ`
  have hXt : ∀ᵐ t ∂τ, X t < ∞ := by
    have hm := congrArg (fun m : Measure S => m univ) hτ
    simp only [Measure.map_apply hΦ .univ, preimage_univ, withDensity_apply _ .univ,
      Measure.restrict_univ, smul_apply, measure_univ, smul_eq_mul, mul_one] at hm
    exact (ae_lt_top (hX.pow_const ζ) (hm ▸ ENNReal.rpow_ne_top_of_nonneg hζ0.le hc)).mono
      fun t ht => lt_top_iff_ne_top.2 fun h => by simp [h, hζ0] at ht
  have hf : Measurable fun p : ℝ≥0∞ × T => (p.1 * (X p.2 / c), Φ p.2) := by fun_prop
  have hmap : (((zetaPoissonMeasure ζ).map ENNReal.ofReal).prod τ).map
      (fun p => (p.1 * (X p.2 / c), Φ p.2)) =
      ((zetaPoissonMeasure ζ).map ENNReal.ofReal).prod τ' := by
    rw [Measure.prod_map_eq_prod_map_withDensity _ τ (a := fun p => p.1 * (X p.2 / c))
      (w := fun t => (c ^ ζ)⁻¹ * X t ^ ζ) (by fun_prop) (by fun_prop) ?_ hΦ]
    · have hs := withDensity_smul (μ := τ) (c ^ ζ)⁻¹ (hX.pow_const ζ)
      rw [show (fun t => (c ^ ζ)⁻¹ * X t ^ ζ) = (c ^ ζ)⁻¹ • fun t => X t ^ ζ from rfl, hs,
        Measure.map_smul, hτ, smul_smul, ENNReal.inv_mul_cancel
          (by simp [ENNReal.rpow_eq_zero_iff, hc0, hc])
          (by simp [ENNReal.rpow_eq_top_iff, hc0, hc]), one_smul]
      exact hΦ.aemeasurable
    · filter_upwards [hX0, hXt] with t h1 h2
      rw [zetaPoissonMeasure_map_ofReal_map_mul hζ0 (ENNReal.div_pos h1.ne' hc)
        (ENNReal.div_lt_top h2.ne hc0), ENNReal.div_rpow_of_nonneg _ _ hζ0.le, mul_comm,
        div_eq_mul_inv]
  have hpts : HasLaw (fun ω => Measure.sum fun n =>
      Measure.dirac (u ω n * (X (Y ω n) / c), Φ (Y ω n)))
      (poissonProcessLaw (((zetaPoissonMeasure ζ).map ENNReal.ofReal).prod τ')) P := by
    have h1 := hasLaw_sum_dirac_marks hum (hu.sum_dirac_rankedZetaPoissonLaw hζ0 hζ1) hY huY
    have h2 := HasLaw.comp ⟨(Measure.measurable_map _ hf).aemeasurable, poissonProcessLaw_map hf⟩ h1
    simpa only [Function.comp_def, Measure.map_sum_dirac hf, hmap]
      using h2
  obtain ⟨π, hπ, hanti, hlaw⟩ := exists_equiv_hasLaw_ranked_poissonProcess
    ((HasLaw.id.ae_rankedZetaPoissonLaw hζ0 hζ1).mono fun _ h => h.1)
    (HasLaw.id.sum_dirac_rankedZetaPoissonLaw hζ0 hζ1)
    (x := fun ω n => u ω n * (X (Y ω n) / c)) (y := fun ω n => Φ (Y ω n))
    (by fun_prop) (by fun_prop) hpts
  simp only [← mul_div_assoc] at hanti hlaw
  exact ⟨π, hπ, hanti.mono fun ω hω m n hmn => (ENNReal.div_lt_div_iff_left hc0 hc).1 (hω hmn),
    hlaw⟩

/-- **The change of the points and of the marks with a parameter.** In
`exists_perm_hasLaw_ranked_marks` let the density `W x`, the map `F x` and the law of the new marks,
given as the image of a fixed law under `F' x`, depend on a parameter `x` in a measurable way. The
random permutation can be chosen as a measurable function of the parameter, the points and the
marks. -/
theorem exists_perm_identDistrib_ranked_marks_parameter {A R : Type*} [MeasurableSpace A]
    [MeasurableSpace R] (hζ0 : 0 < ζ) (hζ1 : ζ < 1) {W : A → T → ℝ≥0∞}
    (hW : Measurable (Function.uncurry W))
    (hW0 : ∀ x, ∀ᵐ t ∂τ, 0 < W x t) {F : A → T → S} (hF : Measurable (Function.uncurry F))
    {τ' : Measure R}
    [IsProbabilityMeasure τ'] {F' : A → R → S} (hF' : Measurable (Function.uncurry F'))
    (hτ : ∀ x, (τ.withDensity fun t => W x t ^ ζ).map (F x) = τ'.map (F' x)) :
    ∃ σ : A → (ℕ → ℝ≥0∞) × (ℕ → T) → Equiv.Perm ℕ,
      (Measurable fun (q : A × (ℕ → ℝ≥0∞) × (ℕ → T)) n => σ q.1 q.2 n) ∧
      ∀ x, IdentDistrib
        (fun d n => (d.1 (σ x d n) * W x (d.2 (σ x d n)), F x (d.2 (σ x d n))))
        (fun (d : (ℕ → ℝ≥0∞) × (ℕ → R)) n => (d.1 n, F' x (d.2 n)))
        ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ))
        ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ')) := by
  obtain ⟨ρ, hρm, hρ⟩ := exists_measurableSet_strictAnti_equiv (α := ℕ) (E := ℝ≥0∞)
  have hm : Measurable fun (q : A × (ℕ → ℝ≥0∞) × (ℕ → T)) k => q.2.1 k * W q.1 (q.2.2 k) :=
    measurable_pi_iff.2 fun k => .mul (by fun_prop) (hW.comp
      (f := fun q : A × (ℕ → ℝ≥0∞) × (ℕ → T) => (q.1, q.2.2 k)) (by fun_prop))
  refine ⟨fun x d => ρ fun n => d.1 n * W x (d.2 n), measurable_pi_iff.2 fun n =>
    measurable_to_countable' fun m => hm (hρm n m), fun x => ?_⟩
  have hFx' : Measurable (F' x) := hF'.of_uncurry_left
  have := (Measure.isProbabilityMeasure_map_iff (μ := τ') hFx'.aemeasurable).2 inferInstance
  obtain ⟨π, -, hanti, hlaw⟩ := exists_perm_hasLaw_ranked_marks hζ0 hζ1 hW.of_uncurry_left (hW0 x)
    hF.of_uncurry_left one_ne_zero ENNReal.one_ne_top (τ' := τ'.map (F' x))
    (by rw [hτ x, ENNReal.one_rpow, one_smul])
    (HasLaw.id (μ := (rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ)))
  have hl' : HasLaw (fun d : (ℕ → ℝ≥0∞) × (ℕ → R) => (d.1, fun n => F' x (d.2 n)))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ'.map (F' x)))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ')) := by
    have hm : Measurable fun (w : ℕ → R) n => F' x (w n) := by fun_prop
    refine ⟨(measurable_fst.prodMk (hm.comp measurable_snd)).aemeasurable, ?_⟩
    rw [← Measure.infinitePi_map_pi (fun _ : ℕ => τ') fun _ => hFx']
    exact (Measure.map_prod_map _ _ measurable_id hm).symm.trans (by rw [Measure.map_id])
  have hid := (hlaw.identDistrib hl').comp
    (u := fun (y : (ℕ → ℝ≥0∞) × (ℕ → S)) n => (y.1 n, y.2 n)) (by fun_prop)
  refine (IdentDistrib.of_ae_eq hid.aemeasurable_fst ?_).symm.trans hid
  filter_upwards [hanti] with d hd
  simp only [hρ (fun n => d.1 n * W x (d.2 n)) (π d) hd, Function.comp_apply, div_one]

/-- The integral of `1 - exp(-x y)` for the intensity `ζ x ^ (-1 - ζ) dx` is proportional to `y ^
ζ`, for every `y ∈ [0, ∞]`. -/
theorem lintegral_one_sub_exp_neg_mul_zetaPoissonMeasure (hζ : 0 < ζ) (y : ℝ≥0∞) :
    ∫⁻ x, (1 - EReal.exp (-((x * y : ℝ≥0∞) : EReal))) ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal =
      y ^ ζ * ∫⁻ x, (1 - EReal.exp (-(x : EReal))) ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal := by
  have hm : Measurable fun x : ℝ≥0∞ => 1 - EReal.exp (-(x : EReal)) :=
    measurable_const.sub EReal.continuous_exp_neg_coe.measurable
  have hpos : ∀ᵐ x ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal, 0 < x :=
    (ae_map_iff (by fun_prop) measurableSet_Ioi).2
      ((ae_pos_zetaPoissonMeasure ζ).mono fun t ht => ENNReal.ofReal_pos.2 ht)
  have htop : (zetaPoissonMeasure ζ).map ENNReal.ofReal univ = ∞ := by
    rw [Measure.map_apply ENNReal.measurable_ofReal .univ]
    exact top_le_iff.1 (zetaPoissonMeasure_Ioi_zero hζ ▸ measure_mono (subset_univ _))
  rcases eq_or_ne y 0 with rfl | h0
  · simp [ENNReal.zero_rpow_of_pos hζ]
  rcases eq_or_ne y ∞ with rfl | hy
  · have hK : ∫⁻ x, (1 - EReal.exp (-(x : EReal))) ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal ≠ 0 :=
      fun h => by
        have h1 : ∀ᵐ x ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal, False := by
          filter_upwards [(lintegral_eq_zero_iff hm).1 h, hpos] with x hx hx0
          have h2 : EReal.exp (-(x : EReal)) < 1 := by
            rw [← EReal.exp_zero]
            exact EReal.exp_strictMono (by simpa using hx0)
          exact (tsub_pos_of_lt h2).ne' hx
        rw [ae_iff] at h1
        simp [htop] at h1
    rw [ENNReal.top_rpow_of_pos hζ, ENNReal.top_mul hK]
    have h1 : ∀ᵐ x ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal,
        1 - EReal.exp (-((x * ∞ : ℝ≥0∞) : EReal)) = 1 := hpos.mono fun x hx => by
      simp [ENNReal.mul_top hx.ne']
    rw [lintegral_congr_ae h1, lintegral_one, htop]
  · rw [← lintegral_map (g := fun x : ℝ≥0∞ => x * y) hm (by fun_prop),
      zetaPoissonMeasure_map_ofReal_map_mul hζ h0.bot_lt hy.lt_top, lintegral_smul_measure,
      smul_eq_mul]

/-- **The Laplace transform of the sum of the ranked points with marks.** For every measurable `X`
with values in `[0, ∞]`, `E exp(-∑ uₙ X(Yₙ)) = exp(-K E X(Y) ^ ζ)` with
`K = ∫ (1 - exp(-x)) ζ x ^ (-1 - ζ) dx`. -/
theorem lintegral_exp_neg_tsum_ranked_mul_marks (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hX : Measurable X)
    (h : HasLaw (fun ω => (u ω, Y ω))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ)) P) :
    ∫⁻ ω, EReal.exp (-((∑' n, u ω n * X (Y ω n) : ℝ≥0∞) : EReal)) ∂P =
      EReal.exp (-(((∫⁻ t, X t ^ ζ ∂τ) * ∫⁻ x, (1 - EReal.exp (-(x : EReal)))
        ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal : ℝ≥0∞) : EReal)) := by
  obtain ⟨hu, hY, huY⟩ := h.fst_snd_indepFun_of_prod
  have := h.isProbabilityMeasure
  have hpts := hasLaw_sum_dirac_marks hu.aemeasurable
    (hu.sum_dirac_rankedZetaPoissonLaw hζ0 hζ1) hY huY
  have hf : Measurable fun p : ℝ≥0∞ × T => p.1 * X p.2 := by fun_prop
  have hL := (hasLaw_poissonProcessLaw_iff hpts.aemeasurable).1 hpts _ hf
  simp only [lintegral_sum_measure, lintegral_dirac' _ hf] at hL
  rw [hL, lintegral_prod_symm (fun p : ℝ≥0∞ × T => 1 - EReal.exp (-((p.1 * X p.2 : ℝ≥0∞) : EReal)))
    (measurable_const.sub (EReal.measurable_exp_neg_coe_comp hf)).aemeasurable]
  simp only [lintegral_one_sub_exp_neg_mul_zetaPoissonMeasure hζ0]
  rw [lintegral_mul_const _ (hX.pow_const ζ)]

/-- **The sum of the ranked points with marks.** For every measurable `X` with values in `[0, ∞]`,
the sum `∑ uₙ X(Yₙ)` has the law of `c ∑ uₙ` with `c = (E X(Y) ^ ζ) ^ (1 / ζ)`. No moment of `X(Y)`
has to be finite: if `c = ∞`, both sides are almost surely infinite. -/
theorem identDistrib_tsum_ranked_mul_marks (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hX : Measurable X)
    (h : HasLaw (fun ω => (u ω, Y ω))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ)) P) :
    IdentDistrib (fun ω => ∑' n, u ω n * X (Y ω n))
      (fun ω => (∫⁻ t, X t ^ ζ ∂τ) ^ ζ⁻¹ * ∑' n, u ω n) P P := by
  obtain ⟨hu, hY, -⟩ := h.fst_snd_indepFun_of_prod
  have hum := hu.aemeasurable
  have hYm := hY.aemeasurable
  have := h.isProbabilityMeasure
  have hm1 : AEMeasurable (fun ω => ∑' n, u ω n * X (Y ω n)) P := by fun_prop
  have hm2 : AEMeasurable (fun ω => (∫⁻ t, X t ^ ζ ∂τ) ^ ζ⁻¹ * ∑' n, u ω n) P := by fun_prop
  refine ⟨hm1, hm2, ?_⟩
  have := (Measure.isProbabilityMeasure_map_iff hm1).2 ‹_›
  have := (Measure.isProbabilityMeasure_map_iff hm2).2 ‹_›
  refine Measure.ext_of_lintegral_exp_neg_nat_mul fun n => ?_
  have hn : Measurable fun x : ℝ≥0∞ => EReal.exp (-((n * x : ℝ≥0∞) : EReal)) :=
    EReal.measurable_exp_neg_coe_comp (measurable_const_mul _)
  rw [lintegral_map' hn.aemeasurable hm1, lintegral_map' hn.aemeasurable hm2]
  have h1 := lintegral_exp_neg_tsum_ranked_mul_marks hζ0 hζ1 (hX.const_mul (n : ℝ≥0∞)) h
  have h2 := lintegral_exp_neg_tsum_ranked_mul_marks hζ0 hζ1
    (X := fun _ => (n : ℝ≥0∞) * (∫⁻ t, X t ^ ζ ∂τ) ^ ζ⁻¹) measurable_const h
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hζ0.le, ENNReal.rpow_inv_rpow hζ0.ne', lintegral_const,
    measure_univ, mul_one, lintegral_const_mul _ (hX.pow_const ζ)] at h1 h2
  simp only [← ENNReal.tsum_mul_left, mul_left_comm (n : ℝ≥0∞)]
  refine h1.trans (h2.symm.trans ?_)
  simp only [mul_comm, mul_assoc]

/-- **Scaling of the pair intensity integral** for `zetaPoissonMeasure ζ`: multiplying `(x₁, x₂)`
by `(c, c²)` multiplies the integral of `1 - exp(-(a x x₁ + b x² x₂))` by `c ^ ζ`. -/
theorem lintegral_one_sub_exp_neg_pair_mul_zetaPoissonMeasure (hζ : 0 < ζ)
    (a b c x₁ x₂ : ℝ≥0∞) :
    ∫⁻ x, (1 - EReal.exp (-((a * (x * (c * x₁)) + b * (x ^ 2 * (c ^ 2 * x₂)) : ℝ≥0∞) : EReal)))
        ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal =
      c ^ ζ * ∫⁻ x, (1 - EReal.exp (-((a * (x * x₁) + b * (x ^ 2 * x₂) : ℝ≥0∞) : EReal)))
        ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal := by
  have hm : Measurable fun x : ℝ≥0∞ =>
      1 - EReal.exp (-((a * (x * x₁) + b * (x ^ 2 * x₂) : ℝ≥0∞) : EReal)) :=
    measurable_const.sub (EReal.measurable_exp_neg_coe_comp (by fun_prop))
  have hpos : ∀ᵐ x ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal, 0 < x :=
    (ae_map_iff (by fun_prop) measurableSet_Ioi).2
      ((ae_pos_zetaPoissonMeasure ζ).mono fun t ht => ENNReal.ofReal_pos.2 ht)
  have htop : (zetaPoissonMeasure ζ).map ENNReal.ofReal Set.univ = ∞ := by
    rw [Measure.map_apply ENNReal.measurable_ofReal .univ]
    exact top_le_iff.1 (zetaPoissonMeasure_Ioi_zero hζ ▸ measure_mono (Set.subset_univ _))
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [ENNReal.zero_rpow_of_pos hζ]
  rcases eq_or_ne c ∞ with rfl | hctop
  · by_cases hzero : a * x₁ = 0 ∧ b * x₂ = 0
    · rcases hzero with ⟨h1, h2⟩
      have hL : ∀ x : ℝ≥0∞, a * (x * (∞ * x₁)) + b * (x ^ 2 * (∞ ^ 2 * x₂)) = 0 := fun x => by
        have h1' : a * (x * (∞ * x₁)) = (a * x₁) * (x * ∞) := by ring
        have h2' : b * (x ^ 2 * (∞ ^ 2 * x₂)) = (b * x₂) * (x ^ 2 * ∞ ^ 2) := by ring
        rw [h1', h2', h1, h2]; simp
      have hR : ∀ x : ℝ≥0∞, a * (x * x₁) + b * (x ^ 2 * x₂) = 0 := fun x => by
        have h1' : a * (x * x₁) = (a * x₁) * x := by ring
        have h2' : b * (x ^ 2 * x₂) = (b * x₂) * x ^ 2 := by ring
        rw [h1', h2', h1, h2]; simp
      simp_rw [hL, hR]; simp
    · have hne : a * x₁ ≠ 0 ∨ b * x₂ ≠ 0 := not_and_or.1 hzero
      have hK : ∫⁻ x, (1 - EReal.exp (-((a * (x * x₁) + b * (x ^ 2 * x₂) : ℝ≥0∞) : EReal)))
          ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal ≠ 0 := fun h => by
        have h1 : ∀ᵐ x ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal, False := by
          filter_upwards [(lintegral_eq_zero_iff hm).1 h, hpos] with x hx hx0
          have harg : 0 < a * (x * x₁) + b * (x ^ 2 * x₂) := by
            rcases hne with h1 | h2
            · refine lt_of_lt_of_le ?_ le_self_add
              rw [show a * (x * x₁) = (a * x₁) * x by ring]
              exact ENNReal.mul_pos h1 hx0.ne'
            · refine lt_of_lt_of_le ?_ le_add_self
              rw [show b * (x ^ 2 * x₂) = (b * x₂) * x ^ 2 by ring]
              exact ENNReal.mul_pos h2 (pow_ne_zero 2 hx0.ne')
          have h2 : EReal.exp (-((a * (x * x₁) + b * (x ^ 2 * x₂) : ℝ≥0∞) : EReal)) < 1 := by
            rw [← EReal.exp_zero]
            have harg' : (0 : EReal) < ((a * (x * x₁) + b * (x ^ 2 * x₂) : ℝ≥0∞) : EReal) := by
              exact_mod_cast harg
            exact EReal.exp_strictMono (by simpa using EReal.neg_lt_neg_iff.2 harg')
          exact (tsub_pos_of_lt h2).ne' hx
        rw [ae_iff] at h1
        simp [htop] at h1
      rw [ENNReal.top_rpow_of_pos hζ, ENNReal.top_mul hK]
      have h1 : ∀ᵐ x ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal,
          1 - EReal.exp (-((a * (x * (∞ * x₁)) + b * (x ^ 2 * (∞ ^ 2 * x₂)) : ℝ≥0∞) : EReal)) =
            1 := hpos.mono fun x hx => by
        have harg : a * (x * (∞ * x₁)) + b * (x ^ 2 * (∞ ^ 2 * x₂)) = ∞ := by
          rcases hne with h1 | h2
          · rw [show a * (x * (∞ * x₁)) = ∞ * ((a * x₁) * x) by ring,
              ENNReal.top_mul (ENNReal.mul_pos h1 hx.ne').ne', top_add]
          · rw [show b * (x ^ 2 * (∞ ^ 2 * x₂)) = ∞ * (∞ * ((b * x₂) * x ^ 2)) by ring,
              ENNReal.top_mul (ENNReal.mul_pos h2 (pow_ne_zero 2 hx.ne')).ne',
              ENNReal.top_mul ENNReal.top_ne_zero, add_top]
        rw [harg]; simp
      rw [lintegral_congr_ae h1, lintegral_one, htop]
  · have heq : ∀ x : ℝ≥0∞,
        a * (x * (c * x₁)) + b * (x ^ 2 * (c ^ 2 * x₂)) =
        a * ((x * c) * x₁) + b * ((x * c) ^ 2 * x₂) := fun x => by ring
    simp_rw [heq]
    rw [← lintegral_map (g := fun x : ℝ≥0∞ => x * c) hm (by fun_prop),
      zetaPoissonMeasure_map_ofReal_map_mul hζ hc0.bot_lt hctop.lt_top, lintegral_smul_measure,
      smul_eq_mul]

/-- **Joint Laplace transform of `(∑' n, u n * X (Y n), ∑' n, u n ^ 2 * Z (Y n))`** for
`(u, Y) ~ rankedZetaPoissonLaw ζ × τ^ℕ`. -/
theorem lintegral_exp_neg_tsum_ranked_pair (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (h : HasLaw (fun ω => (u ω, Y ω))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ)) P)
    {Z : T → ℝ≥0∞} (hX : Measurable X) (hZ : Measurable Z) (a b : ℝ≥0∞) :
    ∫⁻ ω, EReal.exp (-((a * ∑' n, u ω n * X (Y ω n) +
        b * ∑' n, u ω n ^ 2 * Z (Y ω n) : ℝ≥0∞) : EReal)) ∂P =
      EReal.exp (-((∫⁻ t, ∫⁻ x,
        (1 - EReal.exp (-((a * (x * X t) + b * (x ^ 2 * Z t) : ℝ≥0∞) : EReal)))
        ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal ∂τ : ℝ≥0∞) : EReal)) := by
  obtain ⟨hu, hY, huY⟩ := h.fst_snd_indepFun_of_prod
  have := h.isProbabilityMeasure
  have hpts := hasLaw_sum_dirac_marks hu.aemeasurable
    (hu.sum_dirac_rankedZetaPoissonLaw hζ0 hζ1) hY huY
  have hf : Measurable fun p : ℝ≥0∞ × T => a * (p.1 * X p.2) + b * (p.1 ^ 2 * Z p.2) := by
    fun_prop
  have hL := (hasLaw_poissonProcessLaw_iff hpts.aemeasurable).1 hpts _ hf
  simp only [lintegral_sum_measure, lintegral_dirac' _ hf,
    tsum_add, ENNReal.tsum_mul_left] at hL
  rw [hL, lintegral_prod_symm
    (fun p : ℝ≥0∞ × T =>
      1 - EReal.exp (-((a * (p.1 * X p.2) + b * (p.1 ^ 2 * Z p.2) : ℝ≥0∞) : EReal)))
    (measurable_const.sub (EReal.measurable_exp_neg_coe_comp hf)).aemeasurable]

/-- **Pair equality in law for marked ranked points:** if `(X, Z)` and `(X', Z')` are pairs of
measurable marks whose `ζ`-scaled pair Laplace exponents agree, then
`(∑' n, u n * X (Y n), ∑' n, u n ^ 2 * Z (Y n))` has the same law as
`(∑' n, u' n * X' (Y' n), ∑' n, u' n ^ 2 * Z' (Y' n))`. -/
theorem identDistrib_tsum_ranked_pair {Ω' T' : Type*} [MeasurableSpace Ω'] [MeasurableSpace T']
    {P' : Measure Ω'} {τ' : Measure T'} [IsProbabilityMeasure τ']
    {u' : Ω' → ℕ → ℝ≥0∞} {Y' : Ω' → ℕ → T'}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (h : HasLaw (fun ω => (u ω, Y ω))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ)) P)
    (h' : HasLaw (fun ω => (u' ω, Y' ω))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ')) P')
    {Z : T → ℝ≥0∞} (hX : Measurable X) (hZ : Measurable Z)
    {X' Z' : T' → ℝ≥0∞} (hX' : Measurable X') (hZ' : Measurable Z')
    (heq : ∀ a b : ℝ≥0∞,
      ∫⁻ t, ∫⁻ x, (1 - EReal.exp (-((a * (x * X t) + b * (x ^ 2 * Z t) : ℝ≥0∞) : EReal)))
        ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal ∂τ =
      ∫⁻ t, ∫⁻ x, (1 - EReal.exp (-((a * (x * X' t) + b * (x ^ 2 * Z' t) : ℝ≥0∞) : EReal)))
        ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal ∂τ') :
    IdentDistrib
      (fun ω => (∑' n, u ω n * X (Y ω n), ∑' n, u ω n ^ 2 * Z (Y ω n)))
      (fun ω => (∑' n, u' ω n * X' (Y' ω n), ∑' n, u' ω n ^ 2 * Z' (Y' ω n))) P P' := by
  have := h.isProbabilityMeasure
  have := h'.isProbabilityMeasure
  obtain ⟨hu, hY, -⟩ := h.fst_snd_indepFun_of_prod
  obtain ⟨hu', hY', -⟩ := h'.fst_snd_indepFun_of_prod
  have hum := hu.aemeasurable
  have hYm := hY.aemeasurable
  have hum' := hu'.aemeasurable
  have hYm' := hY'.aemeasurable
  have hm1 : AEMeasurable (fun ω => (∑' n, u ω n * X (Y ω n), ∑' n, u ω n ^ 2 * Z (Y ω n))) P := by
    fun_prop
  have hm2 : AEMeasurable (fun ω =>
      (∑' n, u' ω n * X' (Y' ω n), ∑' n, u' ω n ^ 2 * Z' (Y' ω n))) P' := by
    fun_prop
  let toPi : ℝ≥0∞ × ℝ≥0∞ → (Bool → ℝ≥0∞) := fun p b => if b then p.1 else p.2
  let ofPi : (Bool → ℝ≥0∞) → ℝ≥0∞ × ℝ≥0∞ := fun f => (f true, f false)
  have htoPi : Measurable toPi := measurable_pi_iff.2 fun b => by cases b <;> fun_prop
  have hofPi : Measurable ofPi := by fun_prop
  have hpi : IdentDistrib
      (fun ω => toPi (∑' n, u ω n * X (Y ω n), ∑' n, u ω n ^ 2 * Z (Y ω n)))
      (fun ω => toPi (∑' n, u' ω n * X' (Y' ω n), ∑' n, u' ω n ^ 2 * Z' (Y' ω n))) P P' := by
    have h1 : AEMeasurable (fun ω =>
        toPi (∑' n, u ω n * X (Y ω n), ∑' n, u ω n ^ 2 * Z (Y ω n))) P :=
      htoPi.comp_aemeasurable hm1
    have h2 : AEMeasurable (fun ω =>
        toPi (∑' n, u' ω n * X' (Y' ω n), ∑' n, u' ω n ^ 2 * Z' (Y' ω n))) P' :=
      htoPi.comp_aemeasurable hm2
    refine ⟨h1, h2, ?_⟩
    have := (Measure.isProbabilityMeasure_map_iff h1).2 ‹_›
    have := (Measure.isProbabilityMeasure_map_iff h2).2 ‹_›
    refine TauCeti.Measure.ext_of_forall_lintegral_prod_exp_neg_pow_eq fun n => ?_
    simp only [← EReal.exp_neg_coe_nat_mul, ← EReal.exp_neg_coe_sum]
    have hn : Measurable fun x : Bool → ℝ≥0∞ =>
        EReal.exp (-((∑ i : Bool, (n i : ℝ≥0∞) * x i : ℝ≥0∞) : EReal)) :=
      EReal.measurable_exp_neg_coe_comp (by fun_prop)
    rw [lintegral_map' hn.aemeasurable h1, lintegral_map' hn.aemeasurable h2]
    simp only [toPi, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [lintegral_exp_neg_tsum_ranked_pair hζ0 hζ1 h hX hZ (n true) (n false),
      lintegral_exp_neg_tsum_ranked_pair hζ0 hζ1 h' hX' hZ' (n true) (n false), heq]
  exact hpi.comp hofPi

/-- **Ranked points with rescaled marks, for pairs.** Let the marks be independent pairs `(t, s)`.
Suppose that for almost every `t` the pair `X (t, ·)` has the law of `(c t * V.1, c t ^ 2 * V.2)`,
and let `C ^ ζ = E (c t) ^ ζ`. Then the sums of `X`, weighted by the points and by their squares,
have the joint law of the same sums for `V`, multiplied by `C` and by `C ^ 2`. -/
theorem identDistrib_tsum_ranked_pair_of_rescaled {κ : Measure S} [IsProbabilityMeasure κ]
    {Y : Ω → ℕ → T × S} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (h : HasLaw (fun ω => (u ω, Y ω))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ.prod κ)) P)
    {X : T × S → ℝ≥0∞ × ℝ≥0∞} (hX : Measurable X) {V : S → ℝ≥0∞ × ℝ≥0∞} (hV : Measurable V)
    {c : T → ℝ≥0∞} (hc : AEMeasurable c τ) {C : ℝ≥0∞} (hC : C ^ ζ = ∫⁻ t, c t ^ ζ ∂τ)
    (hXV : ∀ᵐ t ∂τ, IdentDistrib (fun s => X (t, s))
      (fun s => (c t * (V s).1, c t ^ 2 * (V s).2)) κ κ) :
    IdentDistrib
      (fun ω => (∑' n, u ω n * (X (Y ω n)).1, ∑' n, u ω n ^ 2 * (X (Y ω n)).2))
      (fun ω => (C * ∑' n, u ω n * (V (Y ω n).2).1, C ^ 2 * ∑' n, u ω n ^ 2 * (V (Y ω n).2).2))
      P P := by
  have hψ (a b : ℝ≥0∞) : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ =>
      ∫⁻ x, (1 - EReal.exp (-((a * (x * p.1) + b * (x ^ 2 * p.2) : ℝ≥0∞) : EReal)))
        ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal := by
    have : Measurable fun q : (ℝ≥0∞ × ℝ≥0∞) × ℝ≥0∞ =>
        1 - EReal.exp (-((a * (q.2 * q.1.1) + b * (q.2 ^ 2 * q.1.2) : ℝ≥0∞) : EReal)) :=
      measurable_const.sub (EReal.measurable_exp_neg_coe_comp (by fun_prop))
    exact this.lintegral_prod_right'
  have hpair := identDistrib_tsum_ranked_pair hζ0 hζ1 h h hX.fst hX.snd
    (X' := fun p => C * (V p.2).1) (Z' := fun p => C ^ 2 * (V p.2).2) (by fun_prop) (by fun_prop)
    fun a b => lintegral_comp_eq_of_homogeneous (hψ a b) (δ := fun c p => (c * p.1, c ^ 2 * p.2))
      (fun c p => lintegral_one_sub_exp_neg_pair_mul_zetaPoissonMeasure hζ0 a b c p.1 p.2)
      hX hV hc hC hXV
  convert hpair using 3 <;>
    exact ENNReal.tsum_mul_left.symm.trans (tsum_congr fun n => mul_left_comm _ _ _)

/-- **Ranked points with rescaled marks.** Let the marks be independent pairs `(t, s)`. If for
almost every `t` the variable `X (t, ·)` has the law of `c t * V`, and if `C ^ ζ = E (c t) ^ ζ`,
then `∑ n, u n * X (t n, s n)` has the law of `C * ∑ n, u n * V (s n)`. -/
theorem identDistrib_tsum_ranked_of_rescaled {κ : Measure S} [IsProbabilityMeasure κ]
    {Y : Ω → ℕ → T × S} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (h : HasLaw (fun ω => (u ω, Y ω))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ.prod κ)) P)
    {X : T × S → ℝ≥0∞} (hX : Measurable X) {V : S → ℝ≥0∞} (hV : Measurable V)
    {c : T → ℝ≥0∞} (hc : AEMeasurable c τ) {C : ℝ≥0∞} (hC : C ^ ζ = ∫⁻ t, c t ^ ζ ∂τ)
    (hXV : ∀ᵐ t ∂τ, IdentDistrib (fun s => X (t, s)) (fun s => c t * V s) κ κ) :
    IdentDistrib (fun ω => ∑' n, u ω n * X (Y ω n)) (fun ω => C * ∑' n, u ω n * V (Y ω n).2)
      P P :=
  (identDistrib_tsum_ranked_pair_of_rescaled hζ0 hζ1 h (X := fun p => (X p, 0))
    (V := fun s => (V s, 0)) (by fun_prop) (by fun_prop) hc hC (hXV.mono fun t ht => by
      simpa only [mul_zero, Function.comp_def] using
        ht.comp (u := fun x : ℝ≥0∞ => (x, (0 : ℝ≥0∞))) (by fun_prop))).comp measurable_fst

/-! ### The normalized points with marks -/

/-- **Invariance of the Poisson-Dirichlet weights with their marks** (Panchenko, Eq. (2.26)). Let
`vₙ = uₙ / ∑ uₘ` be the `PD(ζ)` weights, with marks `Yₙ`. Give `vₙ` the new weight
`uₙ X(Yₙ) / ∑ uₘ X(Yₘ)` and the new mark `Φ(Yₙ)`. There is a random permutation that puts the new
weights in decreasing order. In this order, they have the law `PD(ζ)`, and the new marks are i.i.d.
with law `τ'` and independent of them. -/
theorem exists_perm_hasLaw_poissonDirichlet_marks (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hX : Measurable X)
    (hX0 : ∀ᵐ t ∂τ, 0 < X t) {Φ : T → S} (hΦ : Measurable Φ)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) {τ' : Measure S} [IsProbabilityMeasure τ']
    (hτ : (τ.withDensity fun t => X t ^ ζ).map Φ = c ^ ζ • τ')
    (h : HasLaw (fun ω => (u ω, Y ω))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ)) P) :
    ∃ π : Ω → Equiv.Perm ℕ, (∀ n m, MeasurableSet {ω | π ω n = m}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun n => u ω (π ω n) * X (Y ω (π ω n))) ∧
      HasLaw (fun ω => (fun n => (u ω (π ω n) * X (Y ω (π ω n)) /
        ∑' m, u ω m * X (Y ω m)).toReal, fun n => Φ (Y ω (π ω n))))
        ((poissonDirichletLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ')) P := by
  obtain ⟨π, hπ, hanti, hlaw⟩ := exists_perm_hasLaw_ranked_marks hζ0 hζ1 hX hX0 hΦ hc0 hc hτ h
  refine ⟨π, hπ, hanti, ?_⟩
  have hn : Measurable fun (x : ℕ → ℝ≥0∞) n => (x n / ∑' m, x m).toReal := by fun_prop
  have h2 := HasLaw.comp (Y := Prod.map (fun (x : ℕ → ℝ≥0∞) n => (x n / ∑' m, x m).toReal) id)
    (μ := (rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ'))
    ⟨(hn.prodMap measurable_id).aemeasurable, by
      rw [← Measure.map_prod_map _ _ hn measurable_id, Measure.map_id]⟩ hlaw
  refine h2.congr (.of_forall fun ω => Prod.ext (funext fun n => ?_) rfl)
  have hs : ∑' m, u ω (π ω m) * X (Y ω (π ω m)) * c⁻¹ = (∑' m, u ω m * X (Y ω m)) * c⁻¹ := by
    rw [ENNReal.tsum_mul_right, Equiv.tsum_eq (π ω) fun n => u ω n * X (Y ω n)]
  simp only [Function.comp_apply, Prod.map_apply, div_eq_mul_inv _ c, hs]
  rw [ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.2 hc) (ENNReal.inv_ne_top.2 hc0)]

/-- **Eq. (2.26) of Panchenko for Gaussian marks.** Let `vₙ = uₙ / ∑ uₘ` be the `PD(ζ)` weights and
let `gₙ` be independent standard Gaussian variables. A random permutation puts the weights
`vₙ exp(t gₙ)` in decreasing order. After normalization, these weights have the law `PD(ζ)`, and the
marks `gₙ - t ζ` are independent standard Gaussian variables, independent of the weights. -/
theorem exists_perm_hasLaw_poissonDirichlet_gaussian (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (t : ℝ)
    {g : Ω → ℕ → ℝ} (h : HasLaw (fun ω => (u ω, g ω))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)) P) :
    ∃ π : Ω → Equiv.Perm ℕ, (∀ n m, MeasurableSet {ω | π ω n = m}) ∧
      (∀ᵐ ω ∂P, StrictAnti fun n => u ω (π ω n) * ENNReal.ofReal (Real.exp (t * g ω (π ω n)))) ∧
      HasLaw (fun ω => (fun n => (u ω (π ω n) * ENNReal.ofReal (Real.exp (t * g ω (π ω n))) /
        ∑' m, u ω m * ENNReal.ofReal (Real.exp (t * g ω m))).toReal,
        fun n => g ω (π ω n) - t * ζ))
        ((poissonDirichletLaw ζ).prod (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)) P := by
  refine exists_perm_hasLaw_poissonDirichlet_marks (c := ENNReal.ofReal
    (Real.exp (t * (t * ζ / 2)))) (X := fun x => ENNReal.ofReal (Real.exp (t * x)))
    (Φ := fun x => x - t * ζ) hζ0 hζ1 (by fun_prop)
    (.of_forall fun x => ENNReal.ofReal_pos.2 (Real.exp_pos _))
    (by fun_prop) (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top ?_ h
  conv_rhs => rw [← gaussianReal_withDensity_cameronMartin_map_sub ζ t]
  rw [← Measure.map_smul]
  swap
  · fun_prop
  have hs := withDensity_smul (μ := gaussianReal 0 1)
    (ENNReal.ofReal (Real.exp (t * (t * ζ / 2))) ^ ζ)
    (f := fun g => ENNReal.ofReal (Real.exp (t * (g - t * ζ / 2))) ^ ζ) (by fun_prop)
  rw [← hs]
  congr 2
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hζ0.le, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add]
  ring_nf

/-! ### Moments and the logarithm of the sum of the points -/

/-- The sum of the ranked points has the law of the total mass of any block construction. -/
private theorem exists_blocks_identDistrib_tsum (hu : HasLaw u (rankedZetaPoissonLaw ζ) P) :
    ∃ (ν : ℕ → Measure ℝ) (r : ℕ → ℝ≥0) (Q : Measure (ℕ → ℕ × (ℕ → ℝ))),
      (∀ n, IsProbabilityMeasure (ν n)) ∧ IsProbabilityMeasure Q ∧
      (zetaPoissonMeasure ζ = Measure.sum fun n => (r n : ℝ≥0∞) • ν n) ∧
      iIndepFun (fun n ω => ω n) Q ∧
      (∀ n, HasLaw (fun ω => ω n) (Po(r n).prod (Measure.infinitePi fun _ : ℕ => ν n)) Q) ∧
      IdentDistrib (fun ω => ∑' n, u ω n) (fun ω => ∫⁻ x in Ioi 0, ENNReal.ofReal x
        ∂poissonCountingMeasure (fun n => (ω n).1) fun n l => (ω n).2 l) P Q := by
  obtain ⟨ν, r, Q, hν, hQ, hμ, hB, hlaw, h⟩ := exists_poissonBlocks_hasLaw (zetaPoissonMeasure ζ)
  refine ⟨ν, r, Q, hν, hQ, hμ, hB, hlaw, ?_⟩
  simp only [← tsum_nthLargestAtom_poissonCountingMeasure]
  have hm : Measurable fun (M : Measure ℝ) (n : ℕ) => nthLargestAtom n M :=
    measurable_pi_iff.2 measurable_nthLargestAtom
  have h1 : HasLaw (fun ω n => nthLargestAtom n
      (poissonCountingMeasure (fun n => (ω n).1) fun n l => (ω n).2 l))
      (rankedZetaPoissonLaw ζ) Q := HasLaw.comp ⟨hm.aemeasurable, rfl⟩ h
  exact (hu.identDistrib h1).comp (u := fun x : ℕ → ℝ≥0∞ => ∑' n, x n) (by fun_prop)

/-- Almost surely the sum of the ranked points is positive and finite. -/
theorem HasLaw.ae_tsum_pos_lt_top (hu : HasLaw u (rankedZetaPoissonLaw ζ) P) (hζ0 : 0 < ζ)
    (hζ1 : ζ < 1) : ∀ᵐ ω ∂P, 0 < ∑' n, u ω n ∧ ∑' n, u ω n < ∞ :=
  (hu.ae_rankedZetaPoissonLaw hζ0 hζ1).mono fun _ hω =>
    ⟨(hω.2.1 0).trans_le (le_tsum _ 0), hω.2.2⟩

/-- **The moments of order `a < ζ` of the sum of the points are finite** (Panchenko, Lemma 2.1). -/
theorem HasLaw.lintegral_tsum_rpow_lt_top (hu : HasLaw u (rankedZetaPoissonLaw ζ) P) {a : ℝ}
    (ha0 : 0 ≤ a) (haζ : a < ζ) (hζ1 : ζ < 1) : ∫⁻ ω, (∑' n, u ω n) ^ a ∂P < ∞ := by
  have := hu.isProbabilityMeasure_iff.2 inferInstance
  rcases ha0.eq_or_lt with rfl | ha0
  · simp
  obtain ⟨ν, r, Q, _, _, hμ, hB, hlaw, hid⟩ := exists_blocks_identDistrib_tsum hu
  refine (hid.comp (u := fun x : ℝ≥0∞ => x ^ a) (by fun_prop)).lintegral_eq.trans_lt ?_
  exact (lintegral_poisson_sum_rpow_le ha0 haζ hζ1
    (aemeasurable_poissonCountingMeasure_of_hasLaw hlaw) (fun _ => ⟨_, _, rfl⟩)
    fun f hf => lintegral_lintegral_zeta_of_blocks ν r hlaw hμ (fun _ => rfl) hf).trans_lt
    (by simp [ENNReal.add_lt_top])

/-- The logarithm of the sum of the points is in `L^p` for every `1 ≤ p < ∞`. -/
theorem HasLaw.memLp_log_tsum (hu : HasLaw u (rankedZetaPoissonLaw ζ) P) (hζ0 : 0 < ζ)
    (hζ1 : ζ < 1) {p : ℝ≥0} (hp : 1 ≤ p) :
    MemLp (fun ω => Real.log (∑' n, u ω n).toReal) p P := by
  obtain ⟨ν, r, Q, _, _, hμ, hB, hlaw, hid⟩ := exists_blocks_identDistrib_tsum hu
  exact (hid.comp (u := fun x : ℝ≥0∞ => Real.log x.toReal) (by fun_prop)).memLp_iff.2
    (memLp_log_lintegral_of_blocks ν r hζ0 hζ1 hB hlaw hμ (fun _ => rfl) hp)

/-- The logarithm of the sum of the points is integrable. -/
theorem HasLaw.integrable_log_tsum (hu : HasLaw u (rankedZetaPoissonLaw ζ) P) (hζ0 : 0 < ζ)
    (hζ1 : ζ < 1) : Integrable (fun ω => Real.log (∑' n, u ω n).toReal) P :=
  memLp_one_iff_integrable.1 (hu.memLp_log_tsum hζ0 hζ1 (p := 1) le_rfl)

/-- The logarithm of the sum of the points is square-integrable. -/
theorem HasLaw.memLp_two_log_tsum (hu : HasLaw u (rankedZetaPoissonLaw ζ) P) (hζ0 : 0 < ζ)
    (hζ1 : ζ < 1) : MemLp (fun ω => Real.log (∑' n, u ω n).toReal) 2 P :=
  hu.memLp_log_tsum hζ0 hζ1 (p := 2) one_le_two

/-- The logarithm of the largest ranked point `u 0` is integrable. -/
theorem HasLaw.integrable_log_zero (hu : HasLaw u (rankedZetaPoissonLaw ζ) P) (hζ0 : 0 < ζ)
    (hζ1 : ζ < 1) : Integrable (fun ω => Real.log (u ω 0).toReal) P := by
  suffices hcan : Integrable (fun v : ℕ → ℝ≥0∞ => Real.log (v 0).toReal) (rankedZetaPoissonLaw ζ) by
    exact hu.integrable_comp hcan
  have hu_id : HasLaw (id : (ℕ → ℝ≥0∞) → ℕ → ℝ≥0∞) (rankedZetaPoissonLaw ζ)
      (rankedZetaPoissonLaw ζ) := HasLaw.id
  have hm0 : Measurable (fun v : ℕ → ℝ≥0∞ => v 0) := measurable_pi_apply 0
  have hsum_int : Integrable (fun v : ℕ → ℝ≥0∞ => (∑' n, v n).toReal ^ (ζ / 2))
      (rankedZetaPoissonLaw ζ) := by
    have hlt := hu_id.lintegral_tsum_rpow_lt_top (a := ζ / 2) (by linarith) (by linarith) hζ1
    have hm_tsum : Measurable (fun v : ℕ → ℝ≥0∞ => (∑' n, v n).toReal ^ (ζ / 2)) :=
      ((Measurable.tsum fun n => measurable_pi_apply n).ennreal_toReal).pow_const _
    refine (lintegral_ofReal_ne_top_iff_integrable hm_tsum.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)).1 ?_
    refine lt_top_iff_ne_top.1 ((lintegral_mono_ae ?_).trans_lt hlt)
    filter_upwards [hu_id.ae_rankedZetaPoissonLaw hζ0 hζ1] with v hv
    simp only [id_eq] at hv ⊢
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
      ENNReal.ofReal_toReal hv.2.2.ne]
  have hpos_int : Integrable (fun v : ℕ → ℝ≥0∞ => (v 0).toReal ^ (ζ / 2))
      (rankedZetaPoissonLaw ζ) := by
    refine hsum_int.mono' (hm0.ennreal_toReal.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hu_id.ae_rankedZetaPoissonLaw hζ0 hζ1] with v hv
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hv.2.2.ne (le_tsum (fun n => v n) 0)) (by linarith)
  refine integrable_log_toReal_of_tail hm0.aemeasurable (ζ := ζ) (a := ζ / 2)
    (by linarith) (by linarith) (fun s hs => ?_) hpos_int
  have hpts := hu_id.sum_dirac_rankedZetaPoissonLaw hζ0 hζ1
  have hL := (hasLaw_poissonProcessLaw_iff hpts.aemeasurable).1 hpts
    (Set.indicator (Set.Ioi (ENNReal.ofReal s)) (fun _ => (∞ : ℝ≥0∞)))
    (measurable_const.indicator measurableSet_Ioi)
  have hms : MeasurableSet {v : ℕ → ℝ≥0∞ | v 0 < ENNReal.ofReal s} :=
    measurableSet_lt hm0 measurable_const
  have hle1 : rankedZetaPoissonLaw ζ {v : ℕ → ℝ≥0∞ | v 0 < ENNReal.ofReal s} ≤
      ∫⁻ v, EReal.exp (-((∫⁻ x, Set.indicator (Set.Ioi (ENNReal.ofReal s)) (fun _ => (∞ : ℝ≥0∞)) x
        ∂Measure.sum fun n => Measure.dirac (v n) : ℝ≥0∞) : EReal)) ∂rankedZetaPoissonLaw ζ := by
    rw [← lintegral_indicator_one hms]
    refine lintegral_mono_ae ?_
    filter_upwards [hu_id.ae_rankedZetaPoissonLaw hζ0 hζ1] with v hv
    by_cases h0 : v 0 < ENNReal.ofReal s
    · rw [Set.indicator_of_mem h0]
      have hzero : (∫⁻ x, Set.indicator (Set.Ioi (ENNReal.ofReal s)) (fun _ => (∞ : ℝ≥0∞)) x
          ∂(Measure.sum fun n => Measure.dirac (v n))) = 0 := by
        rw [lintegral_sum_measure, tsum_eq_zero_iff]
        intro n
        rw [lintegral_dirac' _ (measurable_const.indicator measurableSet_Ioi)]
        have hnot : v n ∉ Set.Ioi (ENNReal.ofReal s) :=
          not_lt.2 ((hv.1.antitone (Nat.zero_le n)).trans h0.le)
        simp [hnot]
      simp [hzero]
    · simp [h0]
  refine hle1.trans (hL.le.trans ?_)
  have hrhs : ∫⁻ x, (1 - EReal.exp (-((Set.indicator (Set.Ioi (ENNReal.ofReal s))
      (fun _ => (∞ : ℝ≥0∞)) x : ℝ≥0∞) : EReal)))
      ∂(zetaPoissonMeasure ζ).map ENNReal.ofReal = ENNReal.ofReal (s ^ (-ζ)) := by
    have hpt : (fun x : ℝ≥0∞ => 1 - EReal.exp (-((Set.indicator (Set.Ioi (ENNReal.ofReal s))
        (fun _ => (∞ : ℝ≥0∞)) x : ℝ≥0∞) : EReal))) =
        Set.indicator (Set.Ioi (ENNReal.ofReal s)) (1 : ℝ≥0∞ → ℝ≥0∞) := by
      funext x
      by_cases hx : x ∈ Set.Ioi (ENNReal.ofReal s) <;> simp [hx]
    rw [hpt, lintegral_indicator_one measurableSet_Ioi,
      Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ioi]
    have hpre : ENNReal.ofReal ⁻¹' Set.Ioi (ENNReal.ofReal s) = Set.Ioi s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi]
      exact ⟨fun hx => by by_contra h; exact not_lt.2 (ENNReal.ofReal_le_ofReal (not_lt.1 h)) hx,
        fun hx => (ENNReal.ofReal_lt_ofReal_iff (hs.trans hx)).2 hx⟩
    rw [hpre, zetaPoissonMeasure_Ioi hζ0 hs]
  rw [hrhs]
  have hpos_rpow : 0 < s ^ (-ζ) := Real.rpow_pos_of_pos hs (-ζ)
  have hexp_eq : EReal.exp (-(ENNReal.ofReal (s ^ (-ζ)) : EReal)) =
      ENNReal.ofReal (Real.exp (-(s ^ (-ζ)))) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hpos_rpow.le, ← EReal.coe_neg, EReal.exp_coe]
  rw [hexp_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.exp (-(s ^ (-ζ))) = (Real.exp (s ^ (-ζ)))⁻¹ := Real.exp_neg _
    _ ≤ (s ^ (-ζ))⁻¹ := inv_anti₀ hpos_rpow (by linarith [Real.add_one_le_exp (s ^ (-ζ))])
    _ = s ^ ζ := by rw [Real.rpow_neg hs.le, inv_inv]

/-- **Moments of a sum with marks**: `E (∑ uₙ X(Yₙ)) ^ a = (E X(Y) ^ ζ) ^ (a / ζ) E (∑ uₙ) ^ a`. -/
theorem lintegral_tsum_ranked_mul_marks_rpow (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hX : Measurable X)
    (h : HasLaw (fun ω => (u ω, Y ω))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ)) P) {a : ℝ}
    (ha : 0 ≤ a) :
    ∫⁻ ω, (∑' n, u ω n * X (Y ω n)) ^ a ∂P =
      (∫⁻ t, X t ^ ζ ∂τ) ^ (a / ζ) * ∫⁻ ω, (∑' n, u ω n) ^ a ∂P := by
  have hid := identDistrib_tsum_ranked_mul_marks hζ0 hζ1 hX h
  have hum := h.fst_snd_indepFun_of_prod.1.aemeasurable
  refine (hid.comp (u := fun x : ℝ≥0∞ => x ^ a) (by fun_prop)).lintegral_eq.trans ?_
  simp only [Function.comp_def, ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul]
  rw [lintegral_const_mul'' _ (by fun_prop), inv_mul_eq_div]

/-- **Lemma 2.2 (Panchenko)**: if `0 < E X(Y) ^ ζ < ∞`, then
`E log ∑ uₙ X(Yₙ) = E log ∑ uₙ + (1 / ζ) log E X(Y) ^ ζ`. The variable `X(Y)` can be zero with
positive probability. -/
theorem integral_log_tsum_ranked_mul_marks (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hX : Measurable X)
    (hm0 : ∫⁻ t, X t ^ ζ ∂τ ≠ 0) (hm : ∫⁻ t, X t ^ ζ ∂τ ≠ ∞)
    (h : HasLaw (fun ω => (u ω, Y ω))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ)) P) :
    Integrable (fun ω => Real.log (∑' n, u ω n * X (Y ω n)).toReal) P ∧
    ∫ ω, Real.log (∑' n, u ω n * X (Y ω n)).toReal ∂P =
      ∫ ω, Real.log (∑' n, u ω n).toReal ∂P + ζ⁻¹ * Real.log (∫⁻ t, X t ^ ζ ∂τ).toReal := by
  have hid := (identDistrib_tsum_ranked_mul_marks hζ0 hζ1 hX h).comp
    (u := fun x : ℝ≥0∞ => Real.log x.toReal) (by fun_prop)
  have hu := h.fst_snd_indepFun_of_prod.1
  have := h.isProbabilityMeasure
  have hlog := hu.integrable_log_tsum hζ0 hζ1
  have hae : (fun ω => Real.log ((∫⁻ t, X t ^ ζ ∂τ) ^ ζ⁻¹ * ∑' n, u ω n).toReal) =ᵐ[P]
      fun ω => Real.log (∑' n, u ω n).toReal + ζ⁻¹ * Real.log (∫⁻ t, X t ^ ζ ∂τ).toReal := by
    filter_upwards [hu.ae_tsum_pos_lt_top hζ0 hζ1] with ω hω
    have h1 := ENNReal.toReal_pos hω.1.ne' hω.2.ne
    have h2 : 0 < (∫⁻ t, X t ^ ζ ∂τ).toReal := ENNReal.toReal_pos hm0 hm
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Real.log_mul (by positivity) h1.ne',
      Real.log_rpow h2, add_comm]
  refine ⟨hid.integrable_iff.2 ((hlog.add (integrable_const _)).congr hae.symm), ?_⟩
  rw [show ∫ ω, Real.log (∑' n, u ω n * X (Y ω n)).toReal ∂P = _ from hid.integral_eq]
  refine (integral_congr_ae hae).trans ?_
  rw [integral_add hlog (integrable_const _)]
  simp

/-- **Removing one of two independent factors** (Panchenko, Eq. (2.22)). If `X(Y)` and `Z(Y)` are
independent, with `0 < E X(Y) ^ ζ < ∞` and `0 < E Z(Y) ^ ζ < ∞`, then
`E log ∑ uₙ X(Yₙ) Z(Yₙ) = E log ∑ uₙ Z(Yₙ) + (1 / ζ) log E X(Y) ^ ζ`. -/
theorem integral_log_tsum_ranked_mul_marks_mul (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hX : Measurable X)
    {Z : T → ℝ≥0∞} (hZ : Measurable Z) (hXZ : IndepFun X Z τ) (hX0 : ∫⁻ t, X t ^ ζ ∂τ ≠ 0)
    (hXt : ∫⁻ t, X t ^ ζ ∂τ ≠ ∞) (hZ0 : ∫⁻ t, Z t ^ ζ ∂τ ≠ 0) (hZt : ∫⁻ t, Z t ^ ζ ∂τ ≠ ∞)
    (h : HasLaw (fun ω => (u ω, Y ω))
      ((rankedZetaPoissonLaw ζ).prod (Measure.infinitePi fun _ : ℕ => τ)) P) :
    ∫ ω, Real.log (∑' n, u ω n * (X (Y ω n) * Z (Y ω n))).toReal ∂P =
      ∫ ω, Real.log (∑' n, u ω n * Z (Y ω n)).toReal ∂P +
        ζ⁻¹ * Real.log (∫⁻ t, X t ^ ζ ∂τ).toReal := by
  have hmul : ∫⁻ t, (X t * Z t) ^ ζ ∂τ = (∫⁻ t, X t ^ ζ ∂τ) * ∫⁻ t, Z t ^ ζ ∂τ := by
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hζ0.le]
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (by fun_prop) (by fun_prop)
      (hXZ.comp (φ := (· ^ ζ)) (ψ := (· ^ ζ)) (by fun_prop) (by fun_prop))
  rw [(integral_log_tsum_ranked_mul_marks (X := fun t => X t * Z t) hζ0 hζ1 (by fun_prop)
      (hmul ▸ mul_ne_zero hX0 hZ0)
      (hmul ▸ ENNReal.mul_ne_top hXt hZt) h).2,
    (integral_log_tsum_ranked_mul_marks hζ0 hζ1 hZ hZ0 hZt h).2]
  rw [hmul, ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_ne_zero.2 ⟨hX0, hXt⟩)
    (ENNReal.toReal_ne_zero.2 ⟨hZ0, hZt⟩)]
  ring

/-! ### Powers of the points -/

/-- Powers of the points of the Poisson process with intensity `ζ x ^ (-1 - ζ) dx`. -/
theorem zetaPoissonMeasure_map_ofReal_map_rpow {e : ℝ} (he : 0 < e) :
    ((zetaPoissonMeasure ζ).map ENNReal.ofReal).map (fun x => x ^ e) =
      (zetaPoissonMeasure (ζ / e)).map ENNReal.ofReal := by
  rw [← zetaPoissonMeasure_map_rpow he, Measure.map_map (by fun_prop) ENNReal.measurable_ofReal,
    Measure.map_map ENNReal.measurable_ofReal (by fun_prop)]
  refine Measure.map_congr ((ae_pos_zetaPoissonMeasure ζ).mono fun x hx => ?_)
  simp [ENNReal.ofReal_rpow_of_pos hx]

/-- **Powers of the ranked points** (Panchenko, Lemma 2.6). If `u₀ > u₁ > …` are the points of the
Poisson process with intensity `ζ x ^ (-1 - ζ) dx`, and `ζ < e`, then `u₀ ^ e > u₁ ^ e > …` are the
points of the process with parameter `ζ / e`. -/
theorem HasLaw.rankedZetaPoissonLaw_rpow (hu : HasLaw u (rankedZetaPoissonLaw ζ) P)
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) {e : ℝ} (he : ζ < e) :
    HasLaw (fun ω n => u ω n ^ e) (rankedZetaPoissonLaw (ζ / e)) P := by
  have he0 := hζ0.trans he
  have h01 : 0 < ζ / e := div_pos hζ0 he0
  have h02 : ζ / e < 1 := (div_lt_one he0).2 he
  have hum := hu.aemeasurable
  have hf : Measurable fun x : ℝ≥0∞ => x ^ e := by fun_prop
  have h2 := HasLaw.comp ⟨(Measure.measurable_map _ hf).aemeasurable, poissonProcessLaw_map hf⟩
    (hu.sum_dirac_rankedZetaPoissonLaw hζ0 hζ1)
  simp only [Function.comp_def, Measure.map_sum_dirac hf,
    zetaPoissonMeasure_map_ofReal_map_rpow he0] at h2
  -- the points of the process with parameter `ζ / e`
  have hv : HasLaw (fun x : ℕ → ℝ≥0∞ => x) (rankedZetaPoissonLaw (ζ / e))
    (rankedZetaPoissonLaw (ζ / e)) := HasLaw.id
  have hid : IdentDistrib (fun ω => Measure.sum fun n => Measure.dirac (u ω n ^ e))
      (fun x : ℕ → ℝ≥0∞ => Measure.sum fun n => Measure.dirac (x n)) P
      (rankedZetaPoissonLaw (ζ / e)) :=
    h2.identDistrib (hv.sum_dirac_rankedZetaPoissonLaw h01 h02)
  have hanti : ∀ᵐ ω ∂P, StrictAnti fun n => id (u ω n ^ e) :=
    (hu.ae_rankedZetaPoissonLaw hζ0 hζ1).mono fun ω hω m n hmn =>
      ENNReal.rpow_lt_rpow (hω.1 hmn) he0
  have hanti' : ∀ᵐ x ∂rankedZetaPoissonLaw (ζ / e), StrictAnti fun n => id (x n) :=
    (hv.ae_rankedZetaPoissonLaw h01 h02).mono fun x hx => hx.1
  exact (identDistrib_of_identDistrib_sum_dirac measurable_id (fun n => by fun_prop)
    (fun n => (measurable_pi_apply n).aemeasurable) hanti hanti' hid).symm.hasLaw hv

end ProbabilityTheory
