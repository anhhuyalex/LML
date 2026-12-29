/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IntegralRatio
import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityParameters
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKOldSpinCavity
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKLastSpinGaussian
import LeanMachineLearning.ForMathlib.Analysis.SpecialFunctions.AddPowEstimates
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Moment.SqSub
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Energy
public import Mathlib.MeasureTheory.Measure.Tilted
import LeanMachineLearning.ForMathlib.Probability.Gibbs.FiniteGibbsMeasure
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKGaussianCorollaries
import LeanMachineLearning.SpinGlasses.Talagrand.GaussianFluctuation.SKLastSpinApprox
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FixedPoint
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The TAP equations with the Onsager reaction term (Talagrand, Theorem 1.7.7, Eq. (1.193))

For the `(N+1)`-spin SK system at `|β| ≤ β₀`, `4 β₀² < 1`, with `q` a fixed point and `⟨·⟩` the
Gibbs mean of the `(N+1)`-spin system,
`𝔼 (⟨σ_{N+1}⟩ - tanh (β (N+1)^{-1/2} ∑_{i ≤ N} g_i ⟨σ_i⟩ + h - β² (1-q) ⟨σ_{N+1}⟩))^{2k}
  ≤ K/(N+1)^k` (`SpinGlasses.sk_tap_equation`), where `g_i = g_{i,N+1}` are the couplings of the
last spin.

Proof (source text lines 3152-3190).  Both magnetizations are written by the cavity formulas as
ratios of Gibbs averages of the `N`-spin system at `β_- = β √(N/(N+1))`
(`integral_last_spin_eq_sinh_div_cosh`, `integral_old_spin_eq_mul_cosh_div`), so that Eq. (1.210)
becomes a statement on the Gibbs means of the `(N+1)`-spin system (`sk_reaction_approx_succ`).  This
bound controls the difference between the `tanh` of the theorem and the `tanh` of Lemma 1.7.4;
replacing `β_-², q_-` by `β², q` costs `O(1/N)` (`abs_tap_coef_le`).  The three pieces are combined
in `integral_tap_defect_pow_le`, for arbitrary bounded random variables in the place of the Gibbs
means.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Theorem 1.7.7.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace SpinGlasses

/-- **The deterministic core of the TAP equation.**  With `c √N = b_-`, `X` the integrand of
(1.210), `|s| ≤ 1`, and `A = c ∑ yᵢ mᵢ + h` the (1.185) field,
`|s - tanh (c ∑ yᵢ fᵢ + h - β²(1-q) s)| ≤ |s - tanh A| + |b_-| |X| + |β²(1-q) - b_-²(1-q_-)|`. -/
theorem abs_sub_tanh_tap_le {N : ℕ} (c bm β q qm s h : ℝ) (hs : |s| ≤ 1) (y m f : Fin N → ℝ)
    (hc : c * Real.sqrt N = bm) (hN : 0 < N) :
    |s - Real.tanh (c * ∑ i, y i * f i + h - β ^ 2 * (1 - q) * s)| ≤
      |s - Real.tanh (c * ∑ i, y i * m i + h)| +
        (|bm| * |(Real.sqrt N)⁻¹ * ∑ i, y i * f i - bm * (1 - qm) * s -
            (Real.sqrt N)⁻¹ * ∑ i, y i * m i| +
          |β ^ 2 * (1 - q) - bm ^ 2 * (1 - qm)|) := by
  set X := (Real.sqrt N)⁻¹ * ∑ i, y i * f i - bm * (1 - qm) * s -
    (Real.sqrt N)⁻¹ * ∑ i, y i * m i with hX
  have hAB : c * ∑ i, y i * m i + h - (c * ∑ i, y i * f i + h - β ^ 2 * (1 - q) * s) =
      -(bm * X) + (β ^ 2 * (1 - q) - bm ^ 2 * (1 - qm)) * s := by
    rw [hX, ← hc]
    field_simp
    ring
  calc _ ≤ |s - Real.tanh (c * ∑ i, y i * m i + h)| +
        |Real.tanh (c * ∑ i, y i * m i + h) -
          Real.tanh (c * ∑ i, y i * f i + h - β ^ 2 * (1 - q) * s)| := by
        refine (abs_sub_le s (Real.tanh (c * ∑ i, y i * m i + h)) _).trans le_rfl
    _ ≤ _ := by
        refine add_le_add le_rfl ((Real.abs_tanh_sub_tanh_le _ _).trans ?_)
        rw [hAB]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_neg, abs_mul]
        · rw [abs_mul]
          calc _ ≤ |β ^ 2 * (1 - q) - bm ^ 2 * (1 - qm)| * 1 :=
                mul_le_mul_of_nonneg_left hs (abs_nonneg _)
            _ = _ := mul_one _

/-- The integrand of (1.210) is in `L^p` as soon as the variables `y_i` are: the coefficients `F_i`,
`m_i` and the function `s` are measurable and bounded by `1`. -/
theorem memLp_tap_field {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsFiniteMeasure P] {p : ENNReal} {y F m : ι → Ω → ℝ} {s : Ω → ℝ} (hy : ∀ i, MemLp (y i) p P)
    (hF : ∀ i, Measurable (F i)) (hm : ∀ i, Measurable (m i)) (hs : Measurable s)
    (hF1 : ∀ i ω, |F i ω| ≤ 1) (hm1 : ∀ i ω, |m i ω| ≤ 1) (hs1 : ∀ ω, |s ω| ≤ 1) (b c : ℝ) :
    MemLp (fun ω => c * ∑ i, y i ω * F i ω - b * s ω - c * ∑ i, y i ω * m i ω) p P := by
  have hsum : ∀ u : ι → Ω → ℝ, (∀ i, Measurable (u i)) → (∀ i ω, |u i ω| ≤ 1) →
      MemLp (fun ω => ∑ i, y i ω * u i ω) p P := fun u hu hu1 =>
    memLp_finsetSum _ fun i _ => (hy i).of_le
      ((hy i).aestronglyMeasurable.mul (hu i).aestronglyMeasurable) (ae_of_all _ fun ω => by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hu1 i ω))
  exact (((hsum F hF hF1).const_mul c).sub
    ((MemLp.of_bound hs.aestronglyMeasurable 1 (ae_of_all _ hs1)).const_mul b)).sub
      ((hsum m hm hm1).const_mul c)

/-- **The moments of a TAP defect.**  Let `s`, `F_i`, `m_i` be random variables with values in
`[-1, 1]`, let the variables `y_i` have moments of order `2k`, and let `c √N = b_-`. The `2k`-th
moment of the TAP defect `s - tanh (c ∑ y_i F_i + h - β² (1 - q) s)` is bounded by those of
`s - tanh (c ∑ y_i m_i + h)` and of the integrand of (1.210), and by the error
`ε ≥ |β² (1 - q) - b_-² (1 - q_-)|` of the coefficient. -/
theorem integral_tap_defect_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N k : ℕ} (hN : 0 < N) {y F m : Fin N → Ω → ℝ} {s : Ω → ℝ}
    (hy : ∀ i, MemLp (y i) (2 * k : ℕ) P) (hF : ∀ i, Measurable (F i))
    (hm : ∀ i, Measurable (m i)) (hs : Measurable s) (hF1 : ∀ i ω, |F i ω| ≤ 1)
    (hm1 : ∀ i ω, |m i ω| ≤ 1) (hs1 : ∀ ω, |s ω| ≤ 1) {c bm β q qm h b ε : ℝ}
    (hc : c * √N = bm) (hb : |bm| ≤ b) (hε : |β ^ 2 * (1 - q) - bm ^ 2 * (1 - qm)| ≤ ε) :
    ∫ ω, (s ω - Real.tanh (c * ∑ i, y i ω * F i ω + h - β ^ 2 * (1 - q) * s ω)) ^ (2 * k) ∂P ≤
      2 ^ (2 * k - 1) * ∫ ω, (s ω - Real.tanh (c * ∑ i, y i ω * m i ω + h)) ^ (2 * k) ∂P +
        2 ^ (2 * k - 1) * (2 ^ (2 * k - 1) * (b ^ (2 * k) * ∫ ω, ((√N)⁻¹ * ∑ i, y i ω * F i ω -
          bm * (1 - qm) * s ω - (√N)⁻¹ * ∑ i, y i ω * m i ω) ^ (2 * k) ∂P) +
            2 ^ (2 * k - 1) * ε ^ (2 * k)) := by
  have he : Even (2 * k) := even_two_mul k
  have hX := (memLp_tap_field hy hF hm hs hF1 hm1 hs1 (bm * (1 - qm)) (√N)⁻¹).integrable_norm_pow'
  have hym : AEMeasurable (fun ω => c * ∑ i, y i ω * m i ω + h) P :=
    ((Finset.aemeasurable_fun_sum _ fun i _ => (hy i).aestronglyMeasurable.aemeasurable.mul
      (hm i).aemeasurable).const_mul c).add_const h
  have hU : Integrable (fun ω => (s ω - Real.tanh (c * ∑ i, y i ω * m i ω + h)) ^ (2 * k)) P :=
    integrable_pow_of_abs_le (hs.aemeasurable.sub
      (Real.continuous_tanh.measurable.comp_aemeasurable hym)).aestronglyMeasurable _
      fun ω => (abs_sub _ _).trans (add_le_add (hs1 ω) (Real.abs_tanh_lt_one _).le)
  have h := integral_pow_le_of_abs_le_add_add (μ := P) (k := k) (c := fun _ => ε)
    (ae_of_all _ fun ω => (abs_sub_tanh_tap_le c bm β q qm (s ω) h (hs1 ω) (fun i => y i ω)
      (fun i => m i ω) (fun i => F i ω) hc hN).trans <| (add_assoc _ _ _).symm.trans_le <|
        add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right hb (abs_nonneg _)) _) hε)
    (by simpa only [he.pow_abs] using hU)
    (by simpa only [mul_pow, Real.norm_eq_abs] using hX.const_mul (b ^ (2 * k)))
    (integrable_const _)
  simpa only [mul_pow, he.pow_abs, integral_const_mul, integral_const, probReal_univ,
    one_smul] using h

/-- **The reaction term in the `(N+1)`-spin system** (Eq. (1.210) at `β_- = β √(N/(N+1))`, written
with the Gibbs means of the `(N+1)`-spin system).  With `y` the couplings of the last spin, `⟨·⟩`
the Gibbs mean of the `(N+1)`-spin system at `β`, `⟨·⟩_-` that of the `N`-spin system at `β_-` and
`q_-` a fixed point at `β_-`, the `2k`-th moment of
`N^{-1/2} ∑ y_i ⟨σ_i⟩ - β_- (1 - q_-) ⟨σ_{N+1}⟩ - N^{-1/2} ∑ y_i ⟨σ_i⟩_-` is at most
`K / (N+1)^k`. -/
theorem sk_reaction_approx_succ (β₀ : ℝ) (hβ₀ : 4 * β₀ ^ 2 < 1) (h : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ β qm : ℝ, ∀ N : ℕ, 0 < N → |β * √((N : ℝ) / (N + 1))| ≤ β₀ →
      (∫ x : ℝ, Real.tanh (β * √((N : ℝ) / (N + 1)) * √qm * x + h) ^ 2 ∂(gaussianReal 0 1) = qm) →
      ∫ g : FinPairs (N + 1) → ℝ,
        ((√N)⁻¹ * ∑ i : Fin N, (skCavityDisorderEquiv N g).2 i *
            ∫ σ : Fin (N + 1) → ℤˣ, ((σ i.castSucc : ℤ) : ℝ)
              ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g)) -
          β * √((N : ℝ) / (N + 1)) * (1 - qm) * ∫ σ, ((σ (Fin.last N) : ℤ) : ℝ)
              ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g)) -
          (√N)⁻¹ * ∑ i : Fin N, (skCavityDisorderEquiv N g).2 i *
            ∫ b, ((b i : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy N
              (β * √((N : ℝ) / (N + 1))) h (skCavityDisorderEquiv N g).1))) ^ (2 * k)
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤ K / ((N : ℝ) + 1) ^ k := by
  obtain ⟨K, hK0, hK⟩ := sk_cavity_field_reaction_approx_cosh_ratios β₀ hβ₀ h hk
  refine ⟨2 ^ k * K, by positivity, fun β qm N hN hβ hqm => le_trans ?_
    ((hK _ qm hqm hβ N hN).trans (div_pow_le_two_pow_mul_div_succ_pow hN k hK0.le))⟩
  simp only [integral_last_spin_eq_sinh_div_cosh hN, integral_old_spin_eq_mul_cosh_div hN]
  set bm : ℝ := β * √((N : ℝ) / (N + 1))
  let G : (FinPairs N → ℝ) → Measure (Fin N → ℤˣ) := fun g =>
    Measure.count.tilted (skGibbsEnergy N bm h g)
  let L : (Fin N → ℝ) → (Fin N → ℤˣ) → ℝ := fun y a =>
    ((fun i => (√N)⁻¹ * (bm * ((a i : ℤ) : ℝ))) ⬝ᵥ y) + h
  exact ((measurePreserving_skCavityDisorderEquiv N).integral_comp' fun w =>
    ((√N)⁻¹ * ∑ i, w.2 i * ((∫ a, ((a i : ℤ) : ℝ) * Real.cosh (L w.2 a) ∂(G w.1)) /
        ∫ a, Real.cosh (L w.2 a) ∂(G w.1)) -
      bm * (1 - qm) * ((∫ a, Real.sinh (L w.2 a) ∂(G w.1)) / ∫ a, Real.cosh (L w.2 a) ∂(G w.1)) -
      (√N)⁻¹ * ∑ i, w.2 i * ∫ b, ((b i : ℤ) : ℝ) ∂(G w.1)) ^ (2 * k)).trans_le
    (integral_prod_le_integral_integral_of_nonneg fun w => (even_two_mul k).pow_nonneg _)

/-- **Talagrand, Theorem 1.7.7, Eq. (1.193): the TAP equations with the Onsager reaction term, in
`L^{2k}`.**  For `4 β₀² < 1`, `h` and `k` there is `K = K(β₀, h, k)` such that for all `|β| ≤ β₀`,
every fixed point `q` and `N ≥ 1`,
`𝔼 (⟨σ_{N+1}⟩ - tanh (β (N+1)^{-1/2} ∑_{i ≤ N} g_i ⟨σ_i⟩ + h - β² (1-q) ⟨σ_{N+1}⟩))^{2k}
  ≤ K / (N+1)^k`, where `⟨·⟩` is the Gibbs mean of the `(N+1)`-spin system and
`g_i = (skCavityDisorderEquiv N g).2 i` are the couplings of the last spin. -/
theorem sk_tap_equation (β₀ : ℝ) (hβ₀' : 4 * β₀ ^ 2 < 1) (h : ℝ) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, |β| ≤ β₀ → ∀ q : ℝ,
      (∫ x : ℝ, Real.tanh (β * Real.sqrt q * x + h) ^ 2 ∂(gaussianReal 0 1) = q) →
      ∀ N : ℕ, 0 < N →
      ∫ g : FinPairs (N + 1) → ℝ,
        (∫ σ, ((σ (Fin.last N) : ℤ) : ℝ) ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g)) -
          Real.tanh ((Real.sqrt ((N : ℝ) + 1))⁻¹ * β *
            ∑ i : Fin N, (skCavityDisorderEquiv N g).2 i *
              (∫ σ : Fin (N + 1) → ℤˣ, ((σ i.castSucc : ℤ) : ℝ)
                ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g))) + h -
            β ^ 2 * (1 - q) * ∫ σ, ((σ (Fin.last N) : ℤ) : ℝ)
              ∂(Measure.count.tilted (skGibbsEnergy (N + 1) β h g)))) ^ (2 * k)
          ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) ≤ K / ((N : ℝ) + 1) ^ k := by
  obtain rfl | hk := k.eq_zero_or_pos
  · exact ⟨1, one_pos, fun β _ q _ N _ => by simp⟩
  have hβ₀'' : 4 * |β₀| ^ 2 < 1 := by rwa [sq_abs]
  obtain ⟨K₁, hK₁0, hK₁⟩ := sk_last_spin_tanh_approx_pow |β₀| hβ₀'' h hk
  obtain ⟨K₂, hK₂0, hK₂⟩ := sk_reaction_approx_succ |β₀| hβ₀'' h hk
  refine ⟨2 ^ (2 * k - 1) * K₁ + 2 ^ (2 * k - 1) * (2 ^ (2 * k - 1) *
    (|β₀| ^ (2 * k) * K₂) + 2 ^ (2 * k - 1)), by positivity, fun β hβ q hq N hN => ?_⟩
  have hβ' := hβ.trans (le_abs_self β₀)
  have hβ4 : 4 * β ^ 2 < 1 := by linarith only [hβ₀', sq_le_sq.2 hβ']
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨qm, -, hqm, hshift⟩ := exists_fixedPoint_cavity (N := N) h q
    (by linarith only [hβ4, sq_nonneg β]) hq
  have hcoef := abs_tap_coef_le hβ4 (fixedPoint_mem_Icc hq) hshift
  have hbm : |β * √((N : ℝ) / (N + 1))| ≤ |β₀| := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg β)
      (Real.sqrt_le_one.2 ((div_le_one hN1).2 (by linarith)))).trans hβ'
  specialize hK₁ β hβ' N hN
  specialize hK₂ β qm N hN hbm hqm
  have hc : (√((N : ℝ) + 1))⁻¹ * β * √N = β * √((N : ℝ) / (N + 1)) := by
    rw [← sk_beta_minus_coefficient N β hN]
    field_simp
  have hsm := measurable_integral_spin_skGibbsEnergy (N + 1) β h
  have hy : ∀ i : Fin N, MemLp (fun g => (skCavityDisorderEquiv N g).2 i) (2 * k : ℕ)
      (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := fun i =>
    (memLp_id_gaussianReal' _ (ENNReal.natCast_ne_top _)).comp_measurePreserving
      ((measurePreserving_eval _ i).comp
        (measurePreserving_snd.comp (measurePreserving_skCavityDisorderEquiv N)))
  refine (integral_tap_defect_pow_le hN hy (fun i => hsm (Fin.castSucc i))
    (fun i => (measurable_integral_spin_skGibbsEnergy N (β * √((N : ℝ) / (N + 1))) h i).comp
      (skCavityDisorderEquiv N).measurable.fst) (hsm (Fin.last N))
    (fun _ _ => abs_integral_spin_le_one _ _) (fun _ _ => abs_integral_spin_le_one _ _)
    (fun _ => abs_integral_spin_le_one _ _) hc hbm hcoef).trans ?_
  have hconst : ((1 : ℝ) / ((N : ℝ) + 1)) ^ (2 * k) ≤ 1 / ((N : ℝ) + 1) ^ k := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith [N.cast_nonneg (α := ℝ)]) (by omega))
  calc _ ≤ 2 ^ (2 * k - 1) * (K₁ / ((N : ℝ) + 1) ^ k) + 2 ^ (2 * k - 1) * (2 ^ (2 * k - 1) *
        (|β₀| ^ (2 * k) * (K₂ / ((N : ℝ) + 1) ^ k)) + 2 ^ (2 * k - 1) *
          (1 / ((N : ℝ) + 1) ^ k)) := by gcongr <;> assumption
    _ = _ := by ring

end SpinGlasses
