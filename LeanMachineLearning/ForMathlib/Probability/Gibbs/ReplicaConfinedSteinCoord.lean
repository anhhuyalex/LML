/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Analysis.Normed.Group.PolyGrowthIsBigO
public import LeanMachineLearning.ForMathlib.LinearAlgebra.DotProductBound
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaConfinedGaussianProduct
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.QuenchedReplicaFieldStein

/-!
# Gaussian Stein integration by parts for confined extended replica Gibbs states

Continuing `Gibbs/ReplicaConfinedGaussianProduct`: the state `(x, ξ)` now also sees a shared
standard Gaussian vector `w : K → ℝ` through the field `A x ⬝ᵥ w + c_A ξ`.

The confined state is a tilt by the bounded-above energy `u (A x ⬝ᵥ w + c_A ξ) ≤ 0` of the base law
`(μ × 𝒩(0, 1)).tilted E₀`, a probability measure with all polynomial moments. Its partition function
is bounded from below by the inverse of a function `W` of `w` that grows exponentially
(`exists_forall_exp_le_mul_integral_exp_tilted_prod_gaussianReal`). The theorems are therefore cases
of the ones for quenched replica averages in `Gibbs/QuenchedReplicaFieldStein`.

## Main statements

* `MeasureTheory.exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal`,
  `MeasureTheory.integrable_pi_tilted_prod_gaussianReal_of_poly`: polynomial bounds and
  integrability in `w`.
* `MeasureTheory.integrable_and_integrable_integral_pi_tilted_prod_gaussianReal_of_isBigO`: the
  same integrability from one growth relation, for an observable at most linear in `w`.
* `MeasureTheory.stein_pi_tilted_prod_gaussianReal`: joint Gaussian integration by parts in `w`
  and in the replica coordinate `ξ^{i₀}`, for a polynomially growing observable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Set Filter Asymptotics
open scoped NNReal Topology BigOperators

namespace MeasureTheory

section ConfinedExtended

variable {E K R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
/-- A confined state is a tilt of the base law `(μ × 𝒩(0, 1)).tilted E₀`, which is a probability
measure. -/
theorem tilted_prod_gaussianReal_add_eq_tilted_tilted {κ B₀ : ℝ} (hκ : 0 < κ) {E₀ : E → ℝ}
    (hE₀m : Measurable E₀) (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) :
    IsProbabilityMeasure ((μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1) ∧
      ∀ U : E × ℝ → ℝ, (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + U p) =
        ((μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1).tilted U := by
  have h : Integrable (fun p : E × ℝ => Real.exp (E₀ p.1)) (μ.prod (gaussianReal 0 1)) :=
    (integrable_exp_of_confining (μ := μ) hκ hE₀m.aestronglyMeasurable (A := 0)
      fun x => by simpa only [zero_add] using hE₀_conf x).comp_fst _
  exact ⟨isProbabilityMeasure_tilted h, fun U => (tilted_tilted h U).symm⟩

/-- Observables of polynomial growth are integrable for the replicas of the confined base law. -/
theorem integrable_pi_tilted_prod_gaussianReal_base_of_poly {ι : Type*} [Fintype ι] {κ B₀ : ℝ}
    (hκ : 0 < κ) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) {G : (ι → E × ℝ) → ℝ} (hG : Measurable G)
    {C : ℝ} {m : ℕ} (hGb : ∀ σ, |G σ| ≤ C * ∏ o, (1 + ‖σ o‖) ^ m) :
    Integrable G (Measure.pi fun _ : ι =>
      (μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1) := by
  rw [tilted_prod_gaussianReal_zero_one μ]
  refine integrable_pi_tilted_of_confining (μ := μ.prod volume) (lt_min hκ one_half_pos)
    (A := 0) (B := |B₀|) ((hE₀m.comp measurable_fst).sub ((measurable_snd.pow_const 2).div_const
      2)).aestronglyMeasurable (fun p => ?_) hG.aestronglyMeasurable hGb
  simpa only [add_zero, Pi.sub_apply, comp_apply] using
    prod_gaussian_exponent_confining (B₀ := |B₀|) hκ (abs_nonneg _)
    (fun x => (hE₀_conf x).trans (by gcongr; exact le_abs_self _)) (u := fun _ => 0)
    (fun _ => le_rfl) (fun _ => 0) p

/-- Functions of polynomial growth are integrable for the confined base law. -/
theorem integrable_tilted_prod_gaussianReal_base_of_poly {κ B₀ : ℝ} (hκ : 0 < κ) {E₀ : E → ℝ}
    (hE₀m : Measurable E₀) (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) {g : E × ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} {m : ℕ} (hgb : ∀ p, |g p| ≤ C * (1 + ‖p‖) ^ m) :
    Integrable g ((μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1) := by
  have := (tilted_prod_gaussianReal_add_eq_tilted_tilted μ hκ hE₀m hE₀_conf).1
  have h := integrable_pi_tilted_prod_gaussianReal_base_of_poly (ι := Unit) μ hκ hE₀m hE₀_conf
    (G := fun σ => g (σ ())) (hg.comp (measurable_pi_apply ())) (C := C) (m := m)
    fun σ => by simpa using hgb (σ ())
  exact ((measurePreserving_eval (fun _ : Unit => (μ.prod (gaussianReal 0 1)).tilted
    fun p => E₀ p.1) ()).integrable_comp hg.aestronglyMeasurable).1 h

/-- **A lower bound for the partition functions of a confined state in a Gaussian field.** Let the
coefficients `A x k` be at most `s_A` on the unit ball, let `|c_A| ≤ c`, and let `u` have a bounded
derivative. Then the partition function of `u (A x ⬝ᵥ w + c_A ξ)` for the base law is at least the
inverse of a function `W w` that does not depend on `A` and `c_A`. All powers of `W` times
polynomials of `∑ k, |w k|` are integrable for the Gaussian law of `w`. -/
theorem exists_forall_exp_le_mul_integral_exp_tilted_prod_gaussianReal [Fintype K] {κ B₀ : ℝ}
    (hκ : 0 < κ) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (hu0 : ∀ x, u x ≤ 0) {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁) (s_A c : ℝ) :
    ∃ W : (K → ℝ) → ℝ, Measurable W ∧ (∀ N n : ℕ, Integrable
        (fun w => W w ^ N * (1 + ∑ k, |w k|) ^ n) (Measure.pi fun _ : K => gaussianReal 0 1)) ∧
      ∀ {A : E → K → ℝ}, (∀ k, Measurable fun x => A x k) → (∀ k x, ‖x‖ ≤ 1 → |A x k| ≤ s_A) →
      ∀ {c_A : ℝ}, |c_A| ≤ c → ∀ w, Real.exp 0 ≤ W w * ∫ p, Real.exp (u (A p.1 ⬝ᵥ w + c_A * p.2))
        ∂((μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1) := by
  have := (tilted_prod_gaussianReal_add_eq_tilted_tilted μ hκ hE₀m hE₀_conf).1
  set ν₀ : Measure (E × ℝ) := (μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1 with hν₀
  -- the unit ball has positive mass
  set b : ℝ := ν₀.real (Metric.closedBall 0 1)
  have hb : 0 < b := by
    refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
    have hexp := integrable_exp_prod_gaussian_exponent_of_confining μ hκ hE₀m hE₀_conf
      (u := fun _ => 0) measurable_const (fun _ => le_rfl) (S := fun _ => 0) measurable_const
    rw [hν₀, tilted_prod_gaussianReal_zero_one μ] at h0
    simp only [add_zero] at hexp
    exact (Metric.measure_closedBall_pos (μ.prod volume) (0 : E × ℝ) one_pos).ne'
      (absolutelyContinuous_tilted hexp h0)
  set L : ℝ := |u 0| + |D₁| * (|s_A| + |c|)
  refine ⟨fun w => b⁻¹ * Real.exp (L * (1 + ∑ k, |w k|)), by fun_prop, fun N n => ?_,
    fun {A} hAm hA_low {c_A} hc w => ?_⟩
  · refine ((integrable_exp_mul_one_add_sum_abs_pow_pi_gaussianReal (N * L) n).const_mul
      (b⁻¹ ^ N)).congr (ae_of_all _ fun w => ?_)
    beta_reduce
    rw [mul_pow, ← Real.exp_natCast_mul]
    ring_nf
  have hs : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hum : Measurable fun p : E × ℝ => u (A p.1 ⬝ᵥ w + c_A * p.2) := by
    have := hu.continuous.measurable
    fun_prop [dotProduct]
  have hlow : ∀ p ∈ Metric.closedBall (0 : E × ℝ) 1, Real.exp (-(L * (1 + ∑ k, |w k|))) ≤
      Real.exp (u (A p.1 ⬝ᵥ w + c_A * p.2)) := fun p hp => by
    rw [mem_closedBall_zero_iff] at hp
    have h1 := abs_dotProduct_le_mul_sum_abs (fun k => (hA_low k p.1
      ((norm_fst_le p).trans hp)).trans (le_abs_self s_A)) w
    have h2 := abs_mul_le_mul_of_abs_le (hc.trans (le_abs_self c)) ((norm_snd_le p).trans hp)
    have h3 := norm_le_norm_zero_add_of_norm_deriv_le hu
      (fun z => (hD₁ z).trans (le_abs_self D₁)) (A p.1 ⬝ᵥ w + c_A * p.2)
    simp only [Real.norm_eq_abs] at h3
    refine Real.exp_le_exp.2 (neg_le_of_abs_le (h3.trans ?_))
    have h4 := mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2))
      (abs_nonneg D₁)
    refine (add_le_add_right h4 _).trans ?_
    have h5 := mul_nonneg (abs_nonneg D₁) (abs_nonneg s_A)
    have h6 := mul_nonneg (mul_nonneg (abs_nonneg D₁) (abs_nonneg c)) hs
    have h7 := mul_nonneg (abs_nonneg (u 0)) hs
    simp only [L]
    linarith
  have h := (setIntegral_mono_on (integrable_const _).integrableOn
    (integrable_exp_of_ae_le hum.aemeasurable (ae_of_all ν₀ fun p => hu0 _)).integrableOn
    Metric.isClosed_closedBall.measurableSet hlow).trans (setIntegral_le_integral
      (integrable_exp_of_ae_le hum.aemeasurable (ae_of_all ν₀ fun p => hu0 _))
      (ae_of_all _ fun p => (Real.exp_pos _).le))
  rw [setIntegral_const, smul_eq_mul, Real.exp_neg] at h
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ b⁻¹ * Real.exp (L * (1 + ∑ k, |w k|))))
  rw [Real.exp_zero]
  field_simp
  rfl

/-- A replica average whose observable grows linearly in `w` and polynomially in the replicas is
bounded polynomially in the disorder and is integrable against the Gaussian law of `w`. -/
theorem exists_integrable_and_abs_le_integral_pi_tilted_prod_gaussianReal
    {ι : Type*} [Fintype K] [Fintype ι] {κ : ℝ} (hκ : 0 < κ) (m : ℕ) :
    ∃ A_m : ℝ, 0 ≤ A_m ∧
      ∀ {B₀ c₀ : ℝ}, 0 ≤ B₀ → 0 ≤ c₀ →
        ∀ {E₀ : E → ℝ}, Measurable E₀ →
        (∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2) → (∀ x, ‖x‖ ≤ 1 → -c₀ ≤ E₀ x) →
        ∀ (A : E → K → ℝ), (∀ k, Measurable fun x => A x k) →
        ∀ {s_A : ℝ}, 0 ≤ s_A → (∀ k x, ‖x‖ ≤ 1 → |A x k| ≤ s_A) →
        ∀ (c_A : ℝ) {u : ℝ → ℝ}, Differentiable ℝ u → (∀ x, u x ≤ 0) →
        ∀ {D₁ : ℝ}, (∀ x, |deriv u x| ≤ D₁) →
        ∀ {G : (K → ℝ) → (ι → E × ℝ) → ℝ},
        Measurable (fun p : (K → ℝ) × (ι → E × ℝ) => G p.1 p.2) →
        ∀ {C₀ C₁ : ℝ}, 0 ≤ C₀ → 0 ≤ C₁ →
        (∀ w σ, |G w σ| ≤ (C₀ + C₁ * ∑ k, |w k|) * ∏ o, (1 + ‖σ o‖) ^ m) →
        let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
        let ν (w : K → ℝ) :=
          (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2))
        (∀ w, |∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν w)| ≤
          (C₀ + C₁ * ∑ k, |w k|) * A_m ^ Fintype.card ι *
            (1 + B₀ + (c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_A|)) + 1 / 2)) ^
              (m * Fintype.card ι)) ∧
          Integrable (fun w => ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν w)) γ_sh := by
  obtain ⟨A_m, hAm0, hAm_le⟩ :=
    exists_integral_one_add_norm_pow_tilted_prod_gaussian_le (K := K) μ hκ m
  refine ⟨A_m, hAm0, fun {B₀ c₀} hB₀ hc₀ {E₀} hE₀m hE₀_conf hE₀_low A hAm {s_A} hs_A hA_low
    c_A {u} hu hu0 {D₁} hD₁ {G} hGm {C₀ C₁} hC₀ hC₁ hGb => ?_⟩
  intro γ_sh ν
  have hum : Measurable u := hu.continuous.measurable
  have hκ' : 0 < min κ (1 / 2) := lt_min hκ (by positivity)
  have hpt : ∀ w, |∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν w)| ≤
      (C₀ + C₁ * ∑ k, |w k|) * A_m ^ Fintype.card ι *
        (1 + B₀ + (c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_A|)) + 1 / 2)) ^
          (m * Fintype.card ι) := fun w => by
    have hν_eq : ν w = (μ.prod (volume : Measure ℝ)).tilted
        (fun p => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2) - p.2 ^ 2 / 2) :=
      tilted_prod_gaussianReal_zero_one μ _
    have hem : Measurable fun p : E × ℝ => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2) - p.2 ^ 2 / 2 := by
      fun_prop [dotProduct]
    have hconf : ∀ p : E × ℝ, E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2) - p.2 ^ 2 / 2 ≤
        0 + B₀ * ‖p‖ - min κ (1 / 2) * ‖p‖ ^ 2 :=
      prod_gaussian_exponent_confining hκ hB₀ hE₀_conf hu0 _
    have h1 : |∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν w)| ≤
        (C₀ + C₁ * ∑ k, |w k|) * (∫ p, (1 + ‖p‖) ^ m ∂(ν w)) ^ Fintype.card ι := by
      simp_rw [hν_eq]
      exact abs_integral_pi_tilted_le_of_confining (μ := μ.prod volume) hκ' hem hconf (hGb w)
    have h2 := pow_le_pow_left₀ (integral_nonneg fun _ => by positivity)
      (hAm_le E₀ hE₀m B₀ c₀ hB₀ hE₀_conf hE₀_low A hAm s_A hs_A hA_low c_A u D₁ hu hu0 hD₁ w)
      (Fintype.card ι)
    have hCw : 0 ≤ C₀ + C₁ * ∑ k, |w k| := by
      have : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity
    refine (h1.trans (mul_le_mul_of_nonneg_left h2 hCw)).trans_eq ?_
    rw [mul_pow, ← pow_mul]
    ring
  refine ⟨hpt, ?_⟩
  have hIm : Measurable fun w => ∫ σ, G w σ ∂(Measure.pi fun _ : ι => ν w) := by
    have hν_eq : ∀ w, ν w = (μ.prod (volume : Measure ℝ)).tilted
        (fun p => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2) - p.2 ^ 2 / 2) :=
      fun w => tilted_prod_gaussianReal_zero_one μ _
    simp_rw [hν_eq]
    have he_joint : Measurable fun q : (K → ℝ) × (E × ℝ) =>
        E₀ q.2.1 + u (A q.2.1 ⬝ᵥ q.1 + c_A * q.2.2) - q.2.2 ^ 2 / 2 := by fun_prop [dotProduct]
    exact measurable_integral_pi_tilted
      (μ := μ.prod (volume : Measure ℝ)) he_joint hGm
  set P₀ : ℝ := 1 + C₀ + B₀ + c₀ + |u 0| + |D₁| * |c_A| + 1 / 2
  set P₁ : ℝ := C₁ + |D₁| * s_A
  set deg : ℕ := m * Fintype.card ι + 1
  have hdom : Integrable (fun w : K → ℝ => A_m ^ Fintype.card ι *
      (P₀ + P₁ * ∑ k, |w k|) ^ deg) γ_sh :=
    (integrable_const_add_mul_sum_abs_pow_pi_gaussianReal P₀ P₁ deg).const_mul _
  refine hdom.mono' hIm.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs]
  refine (hpt w).trans ?_
  have hw0 : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb1 : C₀ + C₁ * ∑ k, |w k| ≤ P₀ + P₁ * ∑ k, |w k| := by
    dsimp only [P₀, P₁]
    nlinarith [abs_nonneg (u 0), mul_nonneg (abs_nonneg D₁) (abs_nonneg c_A),
      mul_nonneg (mul_nonneg (abs_nonneg D₁) hs_A) hw0]
  have hb2 : 1 + B₀ + (c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_A|)) + 1 / 2) ≤
      P₀ + P₁ * ∑ k, |w k| := by
    dsimp only [P₀, P₁]
    nlinarith [mul_nonneg hC₁ hw0]
  calc (C₀ + C₁ * ∑ k, |w k|) * A_m ^ Fintype.card ι *
          (1 + B₀ + (c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_A|)) + 1 / 2)) ^
            (m * Fintype.card ι)
      = A_m ^ Fintype.card ι * ((C₀ + C₁ * ∑ k, |w k|) *
          (1 + B₀ + (c₀ + (|u 0| + |D₁| * (s_A * (∑ k, |w k|) + |c_A|)) + 1 / 2)) ^
            (m * Fintype.card ι)) := by ring
    _ ≤ A_m ^ Fintype.card ι * ((P₀ + P₁ * ∑ k, |w k|) *
          (P₀ + P₁ * ∑ k, |w k|) ^ (m * Fintype.card ι)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hb1 (pow_le_pow_left₀ (by positivity) hb2 _) (by positivity) (by positivity))
          (pow_nonneg hAm0 _)
    _ = A_m ^ Fintype.card ι * (P₀ + P₁ * ∑ k, |w k|) ^ deg := by
        dsimp only [deg]; rw [pow_succ']

/-- Replica observables of polynomial growth are integrable for the extended Gibbs state. -/
theorem integrable_pi_tilted_prod_gaussianReal_of_poly [Fintype K] {ι : Type*} [Fintype ι]
    {κ B₀ : ℝ} (hκ : 0 < κ) (hB₀ : 0 ≤ B₀) {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (A : E → K → ℝ) (hAm : ∀ k, Measurable fun x => A x k)
    (c_A : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    (w : K → ℝ) (G : (ι → E × ℝ) → ℝ) (hGm : Measurable G) {C : ℝ} {m : ℕ}
    (hGb : ∀ σ, |G σ| ≤ C * ∏ o, (1 + ‖σ o‖) ^ m) :
    Integrable G (Measure.pi fun _ : ι =>
      ((μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2)))) := by
  rw [tilted_prod_gaussianReal_zero_one μ]
  have hκ' : 0 < min κ (1 / 2) := lt_min hκ (by positivity)
  have hem : Measurable fun p : E × ℝ => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2) - p.2 ^ 2 / 2 := by
    have := hu.continuous.measurable
    fun_prop [dotProduct]
  exact integrable_pi_tilted_of_confining (μ := μ.prod volume) hκ' hem.aestronglyMeasurable
    (prod_gaussian_exponent_confining hκ hB₀ hE₀_conf hu0 _) hGm.aestronglyMeasurable
    (fun σ => by simpa only [Real.norm_eq_abs] using hGb σ)

/-- **Integrability criterion for replica averages in a Gaussian field.** Let the observable
`G w σ` be jointly measurable and of polynomial growth in the replicas `σ`, and at most linear in
the disorder `w`. Then `G w` is integrable for the replicas of the extended Gibbs state at every
`w`, and its Gibbs average is integrable for the Gaussian law of `w`. -/
theorem integrable_and_integrable_integral_pi_tilted_prod_gaussianReal_of_isBigO
    {ι : Type*} [Fintype K] [Fintype ι] {κ B₀ : ℝ} (hκ : 0 < κ)
    {E₀ : E → ℝ} (hE₀m : Measurable E₀) (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    {A : E → K → ℝ} (hAm : ∀ k, Measurable fun x => A x k)
    {s_A : ℝ} (hA_low : ∀ k x, ‖x‖ ≤ 1 → |A x k| ≤ s_A) (c_A : ℝ) {u : ℝ → ℝ}
    (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0) {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    {G : (K → ℝ) → (ι → E × ℝ) → ℝ}
    (hGm : Measurable fun p : (K → ℝ) × (ι → E × ℝ) => G p.1 p.2) {m : ℕ}
    (hG : (fun p : (K → ℝ) × (ι → E × ℝ) => G p.1 p.2) =O[⊤]
      fun p => (1 + ∑ k, |p.1 k|) * ∏ o, (1 + ‖p.2 o‖) ^ m) :
    (∀ w, Integrable (G w) (Measure.pi fun _ : ι =>
        (μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2))) ∧
      Integrable (fun w => ∫ σ, G w σ ∂(Measure.pi fun _ : ι =>
        (μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1 + u (A p.1 ⬝ᵥ w + c_A * p.2)))
        (Measure.pi fun _ : K => gaussianReal 0 1) := by
  obtain ⟨hν₀, hν⟩ := tilted_prod_gaussianReal_add_eq_tilted_tilted μ hκ hE₀m hE₀_conf
  obtain ⟨C, hC⟩ := isBigO_top.1 hG
  have hb (w σ) : |G w σ| ≤ C * (1 + ∑ k, |w k|) * ∏ o, (1 + ‖σ o‖) ^ m :=
    (hC (w, σ)).trans_eq (by rw [Real.norm_of_nonneg (by positivity), mul_assoc])
  have hum := hu.continuous.measurable
  have hE : Measurable fun p : (K → ℝ) × (E × ℝ) => u (A p.2.1 ⬝ᵥ p.1 + c_A * p.2.2) := by
    fun_prop [dotProduct]
  have hexp (w : K → ℝ) : Integrable (fun p : E × ℝ => Real.exp (u (A p.1 ⬝ᵥ w + c_A * p.2)))
      ((μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1) :=
    integrable_exp_of_ae_le (hE.comp measurable_prodMk_left).aemeasurable
      (ae_of_all _ fun _ => hu0 _)
  simp only [hν]
  refine ⟨fun w => ?_, ?_⟩
  · rw [pi_tilted_eq_tilted_pi]
    exact integrable_tilted_of_ae_le (C := ∑ _o : ι, 0) (Finset.measurable_sum _ fun o _ =>
      (hE.comp measurable_prodMk_left).comp (measurable_pi_apply o)).aemeasurable
      (ae_of_all _ fun σ => Finset.sum_le_sum fun o _ => hu0 _)
      (integrable_pi_tilted_prod_gaussianReal_base_of_poly μ hκ hE₀m hE₀_conf
        (hGm.comp measurable_prodMk_left) (hb w))
  obtain ⟨W, hWm, hWi, hW⟩ := exists_forall_exp_le_mul_integral_exp_tilted_prod_gaussianReal
    (K := K) μ hκ hE₀m hE₀_conf hu hu0 hD₁ s_A |c_A|
  refine integrable_integral_pi_tilted_of_integrable_pow_smul (X := fun p => G p.1 p.2) hE
    (fun _ _ => hu0 _) hWm (hW hAm hA_low le_rfl) le_rfl
    ((((hWi (Fintype.card ι) 1).const_mul C).mul_prod
      (integrable_pi_tilted_prod_gaussianReal_base_of_poly (ι := ι) μ hκ hE₀m hE₀_conf
        (G := fun σ => ∏ o, (1 + ‖σ o‖) ^ m) (by fun_prop) (C := 1) (m := m)
        fun σ => by rw [one_mul, abs_of_nonneg (by positivity)])).mono
      (((hWm.comp measurable_fst).pow_const _).smul hGm).aestronglyMeasurable
      (ae_of_all _ fun p => ?_))
  have hs : 0 ≤ ∑ k, |p.1 k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  simp only [pow_one, norm_smul, norm_mul]
  refine (mul_le_mul_of_nonneg_left ((hb p.1 p.2).trans (le_abs_self _))
    (norm_nonneg _)).trans_eq ?_
  simp only [Real.norm_eq_abs, abs_mul]
  ring

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A linear form in `(w, ξ)` with coefficients of polynomial growth is at most linear in `w` and
grows polynomially in the state. -/
theorem abs_dotProduct_add_mul_snd_le [Fintype K] {B : E → K → ℝ} {L : ℝ} {n : ℕ}
    (hB : ∀ k x, |B x k| ≤ L * (1 + ‖x‖) ^ n) (c : ℝ) (w : K → ℝ) (p : E × ℝ) :
    |B p.1 ⬝ᵥ w + c * p.2| ≤
      (|L| + |c|) * ((1 + ∑ k, |w k|) * (1 + ‖p‖) ^ (n + 1)) := by
  have hs : 0 ≤ ∑ k, |w k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp : (1 : ℝ) ≤ 1 + ‖p‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h1 : |B p.1 ⬝ᵥ w| ≤ |L| * (1 + ‖p‖) ^ (n + 1) * ∑ k, |w k| :=
    abs_dotProduct_le_mul_sum_abs (fun k => (hB k p.1).trans (mul_le_mul (le_abs_self _)
      ((pow_le_pow_left₀ (by positivity) (add_le_add_right (norm_fst_le p) 1) n).trans
        (pow_le_pow_right₀ hp n.le_succ)) (by positivity) (abs_nonneg _))) w
  have h2 : |c * p.2| ≤ |c| * (1 + ‖p‖) ^ (n + 1) :=
    abs_mul_le_mul_of_abs_le le_rfl (((norm_snd_le p).trans
      (le_add_of_nonneg_left zero_le_one)).trans (le_self_pow₀ hp n.succ_ne_zero))
  have h3 : 0 ≤ |L| * (1 + ‖p‖) ^ (n + 1) := by positivity
  have h4 : 0 ≤ |c| * (1 + ‖p‖) ^ (n + 1) * ∑ k, |w k| := by positivity
  linarith [abs_add_le (B p.1 ⬝ᵥ w) (c * p.2)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A combination, with factors at most `γ`, of a field of polynomial growth and of the constant
field with an auxiliary Gaussian coordinate is at most linear in `w` and grows polynomially in the
state. -/
theorem abs_mul_dotProduct_add_mul_dotProduct_add_le [Fintype K] {X : E → K → ℝ} {L_X : ℝ}
    {n_X : ℕ} (hXb : ∀ k x, |X x k| ≤ L_X * (1 + ‖x‖) ^ n_X) (Y : K → ℝ) {a b γ : ℝ}
    (ha : |a| ≤ γ) (hb : |b| ≤ γ) (c : ℝ) (w : K → ℝ) (p : E × ℝ) :
    |a * (X p.1 ⬝ᵥ w) + b * (Y ⬝ᵥ w + c * p.2)| ≤
      γ * (|L_X| + ∑ k, |Y k| + |c|) * (1 + ∑ k, |w k|) * (1 + ‖p‖) ^ (n_X + 1) := by
  have hγ : 0 ≤ γ := (abs_nonneg a).trans ha
  rw [mul_dotProduct_add_mul_dotProduct_add, mul_assoc (γ * (|L_X| + ∑ k, |Y k| + |c|))]
  refine (abs_dotProduct_add_mul_snd_le (abs_mul_add_mul_le_mul_one_add_norm_pow hXb Y ha hb) _ w
    p).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [abs_of_nonneg (by positivity)]
  exact (add_le_add le_rfl ((abs_mul b c).trans_le (mul_le_mul_of_nonneg_right hb
    (abs_nonneg c)))).trans_eq (by ring)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The scalar product of two coefficient vectors of polynomial growth, taken at two replicas, grows
polynomially. -/
private theorem isBigO_dotProduct_comp_eval [Fintype K] {W ι : Type*} [Fintype ι]
    {A B : E → K → ℝ} {L_A L_B : ℝ} {n_A n_B : ℕ} (hB : ∀ k x, |B x k| ≤ L_B * (1 + ‖x‖) ^ n_B)
    (hA : ∀ k x, |A x k| ≤ L_A * (1 + ‖x‖) ^ n_A) (i j : ι) :
    (fun p : W × (ι → E × ℝ) => B (p.2 i).1 ⬝ᵥ A (p.2 j).1) =O[⊤]
      fun p => ∏ o, (1 + ‖p.2 o‖) ^ (n_B + n_A) :=
  .fun_sum fun k _ => (isBigO_comp_eval_prod_one_add_norm_pow (σ := Prod.snd) (f := fun x => B x k)
    (hB k) norm_fst_le i).mul_prod_one_add_norm_pow (isBigO_comp_eval_prod_one_add_norm_pow
      (σ := Prod.snd) (f := fun x => A x k) (hA k) norm_fst_le j)

/-- A bound that does not see `w` stays true after multiplication by `1 + ∑ k, |w k|`. -/
private theorem _root_.Asymptotics.IsBigO.one_add_sum_abs_mul [Fintype K] {α : Type*} {F P : α → ℝ}
    (h : F =O[⊤] P) (w : α → K → ℝ) : F =O[⊤] fun a => (1 + ∑ k, |w a k|) * P a :=
  h.trans (.of_bound 1 (.of_forall fun a => by
    rw [one_mul, norm_mul, Real.norm_of_nonneg (r := 1 + _) (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (by positivity))))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An observable of polynomial growth stays of polynomial growth after multiplication by the field
`B x ⬝ᵥ w + c * ξ` of one replica; the bound gets the factor `1 + ∑ k, |w k|`. -/
private theorem _root_.Asymptotics.IsBigO.mul_dotProduct_add_mul_snd [Fintype K] {ι : Type*}
    [Fintype ι] {F : (K → ℝ) × (ι → E × ℝ) → ℝ} {m : ℕ}
    (hF : F =O[⊤] fun p => ∏ r, (1 + ‖p.2 r‖) ^ m) {B : E → K → ℝ} {L : ℝ} {n : ℕ}
    (hB : ∀ k x, |B x k| ≤ L * (1 + ‖x‖) ^ n) (c : ℝ) (i : ι) :
    (fun p => F p * (B (p.2 i).1 ⬝ᵥ p.1 + c * (p.2 i).2)) =O[⊤]
      fun p => (1 + ∑ k, |p.1 k|) * ∏ r, (1 + ‖p.2 r‖) ^ (m + (n + 1)) := by
  refine (hF.mul (.of_bound (|L| + |c|) (g := fun p : (K → ℝ) × (ι → E × ℝ) =>
    (1 + ∑ k, |p.1 k|) * ∏ r, (1 + ‖p.2 r‖) ^ (n + 1)) (.of_forall fun p => ?_))).congr_right
      fun p => ?_
  · rw [Real.norm_of_nonneg (r := (1 + _) * _) (by positivity)]
    refine (abs_dotProduct_add_mul_snd_le hB c p.1 (p.2 i)).trans ?_
    gcongr
    exact one_add_norm_pow_le_prod p.2 (n + 1) i
  · simp only [pow_add _ m, Finset.prod_mul_distrib]
    ring

/-- **Joint Gaussian integration by parts in `(w, ξ^{i₀})`** for an `R`-replica expectation of a
polynomially growing observable under `(μ.prod (gaussianReal 0 1)).tilted (E₀ + u ∘ S)`. -/
theorem stein_pi_tilted_prod_gaussianReal [Fintype K]
    [Fintype R] [DecidableEq R]
    {κ B₀ : ℝ} (hκ : 0 < κ)
    {E₀ : E → ℝ} (hE₀m : Measurable E₀)
    (hE₀_conf : ∀ x, E₀ x ≤ B₀ * ‖x‖ - κ * ‖x‖ ^ 2)
    (A B : E → K → ℝ) (hAm : ∀ k, Measurable fun x => A x k)
    (hBm : ∀ k, Measurable fun x => B x k)
    {L_A L_B : ℝ} {n_A n_B : ℕ}
    (hAb : ∀ k x, |A x k| ≤ L_A * (1 + ‖x‖) ^ n_A)
    (hBb : ∀ k x, |B x k| ≤ L_B * (1 + ‖x‖) ^ n_B)
    (c_A c_B : ℝ) {u : ℝ → ℝ} (hu : Differentiable ℝ u) (hu0 : ∀ x, u x ≤ 0)
    {D₁ : ℝ} (hD₁ : ∀ x, |deriv u x| ≤ D₁)
    (ψ : R → ℝ → ℝ) (hψd : ∀ r, Differentiable ℝ (ψ r))
    {M₀ M₁ : ℝ} (hM₀ : ∀ r x, |ψ r x| ≤ M₀) (hM₁ : ∀ r x, |deriv (ψ r) x| ≤ M₁)
    {f : (R → E) → ℝ} (hf : Measurable f) {C_f : ℝ} {m_f : ℕ}
    (hfb : ∀ a, |f a| ≤ C_f * ∏ r, (1 + ‖a r‖) ^ m_f)
    (i₀ : R) :
    let γ_sh := Measure.pi fun _ : K => gaussianReal 0 1
    let S (w : K → ℝ) (p : E × ℝ) : ℝ := A p.1 ⬝ᵥ w + c_A * p.2
    let W (w : K → ℝ) (p : E × ℝ) : ℝ := B p.1 ⬝ᵥ w + c_B * p.2
    let ν (w : K → ℝ) : Measure (E × ℝ) :=
      (μ.prod (gaussianReal 0 1)).tilted (fun p => E₀ p.1 + u (S w p))
    let ψ_d (r : R) (x : ℝ) : ℝ := deriv (ψ r) x + ψ r x * deriv u x
    Integrable (fun w => ∫ σ : R → E × ℝ,
        f (fun r => (σ r).1) * W w (σ i₀) * ∏ r, ψ r (S w (σ r))
        ∂(Measure.pi fun _ : R => ν w)) γ_sh ∧
      (∀ j : R, Integrable (fun w => ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) *
            (B (σ i₀).1 ⬝ᵥ A (σ j).1 + if j = i₀ then c_B * c_A else 0) *
            (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
          ∂(Measure.pi fun _ : R => ν w)) γ_sh) ∧
      Integrable (fun w => ∫ σ : Option R → E × ℝ,
          f (fun r => (σ (some r)).1) * (B (σ (some i₀)).1 ⬝ᵥ A (σ none).1) *
            (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
          ∂(Measure.pi fun _ : Option R => ν w)) γ_sh ∧
      ∫ w, ∫ σ : R → E × ℝ,
          f (fun r => (σ r).1) * W w (σ i₀) * ∏ r, ψ r (S w (σ r))
          ∂(Measure.pi fun _ : R => ν w) ∂γ_sh =
        (∑ j : R, ∫ w, ∫ σ : R → E × ℝ,
            f (fun r => (σ r).1) *
              (B (σ i₀).1 ⬝ᵥ A (σ j).1 + if j = i₀ then c_B * c_A else 0) *
              (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r)))
            ∂(Measure.pi fun _ : R => ν w) ∂γ_sh) -
          (Fintype.card R : ℝ) * ∫ w, ∫ σ : Option R → E × ℝ,
            f (fun r => (σ (some r)).1) * (B (σ (some i₀)).1 ⬝ᵥ A (σ none).1) *
              (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none))
            ∂(Measure.pi fun _ : Option R => ν w) ∂γ_sh := by
  classical
  intro γ_sh S W ν ψ_d
  obtain ⟨hν₀, hν⟩ := tilted_prod_gaussianReal_add_eq_tilted_tilted μ hκ hE₀m hE₀_conf
  set ν₀ : Measure (E × ℝ) := (μ.prod (gaussianReal 0 1)).tilted fun p => E₀ p.1 with hν₀_def
  have hum := hu.continuous.measurable
  have hψm r := (hψd r).continuous.measurable
  have hum' := measurable_deriv u
  have hψm' r := measurable_deriv (ψ r)
  obtain ⟨V, hVm, hVi, hV⟩ := exists_forall_exp_le_mul_integral_exp_tilted_prod_gaussianReal
    (K := K) μ hκ hE₀m hE₀_conf hu hu0 hD₁ (L_A * 2 ^ n_A) |c_A|
  -- observables of polynomial growth are integrable for the base law
  have hfR := abs_comp_le_prod_of_injective hfb (g := Prod.fst (α := E) (β := ℝ)) norm_fst_le
    Function.injective_id
  have hAR {C : E → K → ℝ} {L : ℝ} {n : ℕ} (hC : ∀ k x, |C x k| ≤ L * (1 + ‖x‖) ^ n) (k : K)
      (j : R) (σ : R → E × ℝ) : |C (σ j).1 k| ≤ |L| * ∏ o, (1 + ‖σ o‖) ^ n :=
    (hC k _).trans (mul_le_mul (le_abs_self L) ((pow_le_pow_left₀ (by positivity)
      (add_le_add_right (norm_fst_le (σ j)) 1) n).trans (one_add_norm_pow_le_prod σ n j))
      (by positivity) (abs_nonneg L))
  have hpoly {G : (R → E × ℝ) → ℝ} (hG : Measurable G) {C : ℝ} {m : ℕ}
      (hGb : ∀ σ, |G σ| ≤ C * ∏ o, (1 + ‖σ o‖) ^ m) : Integrable G (Measure.pi fun _ => ν₀) :=
    integrable_pi_tilted_prod_gaussianReal_base_of_poly μ hκ hE₀m hE₀_conf hG hGb
  have hfB k σ := abs_mul_le_mul_prod_one_add_norm_pow (hfR σ) (hAR hBb k i₀ σ)
  have h := integral_integral_pi_tilted_sum_add_sum_mul_prod_comp_field (P := γ_sh) (μ := ν₀)
    (c := fun k w => w k) (c' := fun (_ : Unit) p => p.2)
    (fun k => IsStdGaussianCoord.pi (μ := fun _ : K => gaussianReal 0 1) (j := k)
      isStdGaussianCoord_gaussianReal) (fun k w => Function.update_eq_self k w)
    (upd' := fun _ p τ => (p.1, τ)) (fun _ => by
      rw [hν₀_def, tilted_prod_comp_fst]
      exact isStdGaussianCoord_gaussianReal.prod_right) (fun _ p => rfl) (S := S)
    (by dsimp only [S]; fun_prop [dotProduct]) (a := fun k p => A p.1 k) (a' := fun _ _ => c_A)
    (fun k => (hAm k).comp measurable_fst) (fun k =>
      integrable_tilted_prod_gaussianReal_base_of_poly μ hκ hE₀m hE₀_conf
        ((hAm k).comp measurable_fst) (C := |L_A|) (m := n_A) fun p =>
          (hAb k p.1).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity)
            (add_le_add_right (norm_fst_le p) 1) _) (by positivity) (abs_nonneg _)))
    (fun k w p τ => (hasDerivAt_dotProduct_update _ _ _ _).add_const _)
    (fun _ w p => by
      simpa only [id, mul_one] using ((hasDerivAt_id p.2).const_mul c_A).const_add (A p.1 ⬝ᵥ w))
    hu hu0 hD₁ hVm (hV hAm (fun k x hx => norm_le_mul_two_pow_of_norm_le_one
      (f := fun x => A x k) (hAb k) hx) le_rfl)
    (by simpa only [pow_zero, mul_one] using hVi (Fintype.card R + 1) 0)
    (fun k => (hVi (Fintype.card R + 1) 1).mono (by fun_prop) (ae_of_all _ fun w => by
      have h1 := Finset.single_le_sum (f := fun k => |w k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)
      rw [norm_mul, norm_mul, pow_one]
      exact mul_le_mul_of_nonneg_left (h1.trans ((le_add_of_nonneg_left zero_le_one).trans
        (le_abs_self _))) (norm_nonneg _)))
    (ψ' := ψ_d) (fun r x => (hψd r x).hasDerivAt.congr_deriv (by simp only [ψ_d]; ring))
    (fun r => (hψm' r).add ((hψm r).mul hum')) hM₀
    (M₁ := fun _ => M₁ + M₀ * D₁) (fun r x => (abs_add_le _ _).trans (add_le_add (hM₁ r x)
      (abs_mul_le_mul_of_abs_le (hM₀ r x) (hD₁ x)))) (g := fun _ => 1) (differentiable_const 1)
    (C := 1) (C' := 0) (fun _ => by simp) (fun _ => by simp) i₀
    (F := fun k σ => f (fun r => (σ r).1) * B (σ i₀).1 k)
    (fun k => hpoly (by fun_prop) (hfB k))
    (fun k j => hpoly (by fun_prop) fun σ =>
      abs_mul_le_mul_prod_one_add_norm_pow (hfB k σ) (hAR hAb k j σ))
    (F' := fun _ σ => f (fun r => (σ r).1) * c_B)
    (fun _ => ((hpoly (by fun_prop) hfR).mul_const c_B).mul_const c_A)
    (fun _ => hpoly (by fun_prop) fun σ => abs_mul_le_mul_prod_one_add_norm_pow (n := 1)
      (abs_mul_le_mul_of_abs_le (hfR σ) le_rfl |>.trans_eq (mul_right_comm _ _ _))
      ((norm_snd_le (σ i₀)).trans ((le_add_of_nonneg_left zero_le_one).trans
        ((pow_one _).symm.trans_le ((one_add_norm_pow_le_prod σ 1 i₀).trans_eq
          (one_mul _).symm))))) (fun _ σ τ => by
      have he r : (Function.update σ i₀ ((σ i₀).1, τ) r).1 = (σ r).1 := by
        rcases eq_or_ne r i₀ with rfl | hr
        · rw [Function.update_self]
        · rw [Function.update_of_ne hr]
      simp only [he])
  simp only [sum_mul_mul_eq_mul_dotProduct, Finset.univ_unique, Finset.sum_singleton, mul_one,
    deriv_const', zero_sub, mul_neg, integral_neg, integral_mul_const] at h
  simp only [← hν, ← mul_ite_zero, mul_assoc (f _) c_B, ← mul_add] at h
  simp only [mul_ite_zero, eq_comm (a := i₀), ← sub_eq_add_neg,
    mul_comm _ (Fintype.card R : ℝ)] at h
  -- the three observables have polynomial growth, uniformly in `w`
  have hψB : ∀ x : R → ℝ, |∏ r, ψ r (x r)| ≤ (1 + |M₀| + |M₁|) ^ Fintype.card R :=
    abs_prod_le_one_add_pow hM₀ M₁ _
  have hA_low (k : K) (x : E) (hx : ‖x‖ ≤ 1) : |A x k| ≤ L_A * 2 ^ n_A :=
    norm_le_mul_two_pow_of_norm_le_one (f := fun x => A x k) (hAb k) hx
  have hcrit {ι : Type _} [Fintype ι] :=
    @integrable_and_integrable_integral_pi_tilted_prod_gaussianReal_of_isBigO E K _ _ _ _ _ μ _ ι
      _ _ κ B₀ hκ E₀ hE₀m hE₀_conf A hAm _ hA_low c_A u hu hu0 D₁ hD₁
  have hf' : (fun p : (K → ℝ) × (R → E × ℝ) => f fun r => (p.2 r).1) =O[⊤]
      fun p => ∏ r, (1 + ‖p.2 r‖) ^ m_f :=
    isBigO_comp_injective_prod_one_add_norm_pow hfb norm_fst_le injective_id
  have hf'' : (fun p : (K → ℝ) × (Option R → E × ℝ) => f fun r => (p.2 (some r)).1) =O[⊤]
      fun p => ∏ r, (1 + ‖p.2 r‖) ^ m_f :=
    isBigO_comp_injective_prod_one_add_norm_pow hfb norm_fst_le (Option.some_injective R)
  refine ⟨(hcrit (G := fun w σ => f (fun r => (σ r).1) * W w (σ i₀) * ∏ r, ψ r (S w (σ r)))
      (by dsimp only [S, W]; fun_prop [dotProduct])
      ((hf'.mul_dotProduct_add_mul_snd hBb c_B i₀).mul_of_forall_norm_le fun _ => hψB _)).2,
    fun j => (hcrit (G := fun w σ => f (fun r => (σ r).1) *
      (B (σ i₀).1 ⬝ᵥ A (σ j).1 + if j = i₀ then c_B * c_A else 0) *
        (ψ_d j (S w (σ j)) * ∏ r ∈ Finset.univ.erase j, ψ r (S w (σ r))))
      (by dsimp only [S, ψ_d]; fun_prop [dotProduct]) ((hf'.mul_prod_one_add_norm_pow
        ((isBigO_dotProduct_comp_eval hBb hAb i₀ j).add
          (isBigO_prod_one_add_norm_pow_of_forall_norm_le (fun _ => le_rfl) _)))
        |>.mul_of_forall_norm_le (fun p => abs_tiltedDeriv_mul_prod_erase_le hM₀ hM₁ hD₁ j
          fun r => S p.1 (p.2 r))
        |>.one_add_sum_abs_mul Prod.fst)).2,
    (hcrit (G := fun w σ => f (fun r => (σ (some r)).1) *
      (B (σ (some i₀)).1 ⬝ᵥ A (σ none).1) * (∏ r, ψ r (S w (σ (some r)))) * deriv u (S w (σ none)))
      (by dsimp only [S]; fun_prop [dotProduct]) (((hf''.mul_prod_one_add_norm_pow
        (isBigO_dotProduct_comp_eval hBb hAb (some i₀) none)).mul_of_forall_norm_le
          fun _ => hψB _).mul_of_forall_norm_le (fun _ => hD₁ _)
            |>.one_add_sum_abs_mul Prod.fst)).2, h⟩

end ConfinedExtended

end MeasureTheory
