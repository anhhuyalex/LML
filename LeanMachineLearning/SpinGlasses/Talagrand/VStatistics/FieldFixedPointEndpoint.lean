/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ExpectedTiltedProd
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPoint
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry

/-!
# The decoupled endpoint of the proof of Theorem 5.4.3

Talagrand, *Spin Glasses* Vol. I, Section 5.4, (5.59)--(5.62). In the second interpolation of the
cavity constraint `k₀` (angle `s = π / 2`) the field of `k₀` is `θ = √q z_{k₀} + √(1 - q) ξ̂_{k₀}`,
independent of the smart-path state. The energy is `V_{K*}(S) + B(θ)`,
`B(y) = c ∑_{k ∈ K*} u(S_k, y)`, for the constraints `K* = K \ {k₀}`.

* `SpinGlasses.cavityFieldEnergy_pairFieldSum_pi_div_two`: that energy identity (5.59), from
  `pairFieldSum_erase_add`;
* `SpinGlasses.exists_abs_cavity_endpoint_le`: the endpoint average of
  `(α u(θ, y) - γ(y)) A_*(y)` is at most `L α D (E⟨A_*(y)²⟩_* + sup_y' E⟨A_*(y')²⟩_*)`. The proof
  is the model-free `abs_integral_integral_tilted_prod_mul_le` (the linear tilt
  `s B(θ) + (1 - s) γ(θ)` and the Cauchy--Schwarz bound (5.62)), the fixed-point equation
  `tiltedFieldOperator … γ = γ` giving `ψ_*(0) = 0`, and the reduction of the Gaussian vectors to
  the coordinate `k₀`.

The averages are written out in full (no notation): `∫ ω, ∫ x, F ∂(smartPathBase.tilted
(smartPathFieldEnergy V t ω)) ∂P` is the book's `E⟨F⟩`, and the cavity average is the iterated
integral over `(ω, z)` and `(x, ξ̂)` against `cavityFieldEnergy V {k₀} t q (π / 2)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal

namespace SpinGlasses

/-- **The energy of the decoupled endpoint, (5.59).** At `s = π / 2` the field of the cavity
constraint `k₀ ∈ K` is `θ = √q z_{k₀} + √(1 - q) ξ̂_{k₀}` and the energy of the two-body field sum
over `K` is the smart-path energy of the sum over `K \ {k₀}` plus `c ∑_{k ∈ K \ {k₀}} u(S_k, θ)`. -/
theorem cavityFieldEnergy_pairFieldSum_pi_div_two {N M : ℕ} {u : ℝ → ℝ → ℝ}
    (hsymm : ∀ x y, u x y = u y x) {K : Finset (Fin M)} {k₀ : Fin M} (hk₀ : k₀ ∈ K) (c t q : ℝ)
    (ω : SmartPathDisorder N M) (z : Fin M → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldEnergy (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂))
        {k₀} t q (Real.pi / 2) ω z x =
      smartPathFieldEnergy (fun S : Fin M → ℝ =>
        c / 2 * ∑ k₁ ∈ K.erase k₀, ∑ k₂ ∈ (K.erase k₀).erase k₁, u (S k₁) (S k₂)) t ω x.1 +
      c * ∑ k ∈ K.erase k₀, u (smartPathField t ω x.1 k)
        (√q * z k₀ + √(1 - q) * x.2 k₀) := by
  have hY : ∀ k ∈ K.erase k₀, cavityFieldVec {k₀} t q (Real.pi / 2) ω z x k =
      smartPathField t ω x.1 k := fun k hk =>
    cavityFieldVec_of_notMem (by simpa using (Finset.mem_erase.1 hk).1) t q _ ω z x
  have hY0 : cavityFieldVec {k₀} t q (Real.pi / 2) ω z x k₀ =
      √q * z k₀ + √(1 - q) * x.2 k₀ := by
    rw [cavityFieldVec_def]; simp
  rw [cavityFieldEnergy_def, smartPathFieldEnergy_eq, add_assoc]
  congr 1
  rw [pairFieldSum_erase_add c hsymm hk₀]
  congr 1
  · refine congrArg (c / 2 * ·) (Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl
      fun k₂ hk₂ => ?_)
    rw [hY k₁ hk₁, hY k₂ (Finset.mem_of_mem_erase hk₂)]
  · rw [hY0]
    exact congrArg (c * ·) (Finset.sum_congr rfl fun k hk => by rw [hY k hk])


/-- A normalized sum `c ∑_{k ∈ J} u(S_k, y)` over `c |J| ≤ α` constraints is at most `αD`. -/
private theorem abs_mul_sum_le {M : ℕ} {u : ℝ → ℝ → ℝ} {D : ℝ} (hu : ∀ x y, |u x y| ≤ D) {c α : ℝ}
    (hc : 0 ≤ c) {J : Finset (Fin M)} (hJ : c * J.card ≤ α) (S : Fin M → ℝ) (y : ℝ) :
    |c * ∑ k ∈ J, u (S k) y| ≤ α * D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu 0 0)
  rw [abs_mul, abs_of_nonneg hc]
  calc c * |∑ k ∈ J, u (S k) y| ≤ c * (J.card * D) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hc
        refine (Finset.sum_le_card_nsmul _ _ D fun k _ => hu _ _).trans ?_
        rw [nsmul_eq_mul]
    _ = (c * J.card) * D := by ring
    _ ≤ α * D := mul_le_mul_of_nonneg_right hJ hD

/-- **The decoupled endpoint is small, (5.59)--(5.62).** For the constraints `K ∋ k₀`, density
`α = c |K|`, `α D ≤ 1`, and `γ` the fixed point of Lemma 5.4.2 at density `α`, the cavity average of
`(α u(θ, y) - γ(y)) A_*(y)` at `s = π / 2`, with `A_*(y) = c ∑_{k ∈ K \ {k₀}} u(S_k, y) - γ(y)`,
is at most `C α D (E⟨A_*(y)²⟩_* + Sb)`; here `⟨·⟩_*` is the smart-path Gibbs average of the energy
on `K \ {k₀}`, and `Sb` is any upper bound of `y' ↦ E⟨A_*(y')²⟩_*` (the book's `sup_{y'}`, (5.65)).
The constant `C = 2 e²` is universal. -/
theorem exists_abs_cavity_endpoint_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (_hu : PairPotential u w w₁ D)
      (_hsymm : ∀ x y, u x y = u y x) {K : Finset (Fin M)} {k₀ : Fin M} (_hk₀ : k₀ ∈ K)
      {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold] (v : ℝ≥0) {c α : ℝ}
      (_hc : c = 1 / ((N : ℝ) + 1)) (_hα : α = c * K.card) (_hαD : α * D ≤ 1)
      {γ : ℝ → ℝ} (_hγm : Measurable γ) {q : ℝ}
      (_hγfix : ∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) (t y : ℝ) {Sb : ℝ}
      (_hSb : ∀ y', ∫ ω, ∫ x, (c * ∑ k ∈ K.erase k₀, u (smartPathField t ω x k) y' - γ y') ^ 2
        ∂((smartPathBase N M).tilted (smartPathFieldEnergy (fun S : Fin M → ℝ =>
          c / 2 * ∑ k₁ ∈ K.erase k₀, ∑ k₂ ∈ (K.erase k₀).erase k₁, u (S k₁) (S k₂)) t ω))
        ∂(smartPathDisorder Pold v) ≤ Sb),
      |∫ p, ∫ a, (α * u (√q * p.2 k₀ + √(1 - q) * a.2 k₀) y - γ y) *
          (c * ∑ k ∈ K.erase k₀, u (smartPathField t p.1 a.1 k) y - γ y)
        ∂(((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy (fun S : Fin M → ℝ =>
            c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) {k₀} t q (Real.pi / 2)
            p.1 p.2))
        ∂(Measure.prod (smartPathDisorder Pold v) (Measure.pi fun _ : Fin M => gaussianReal 0 1))| ≤
      C * (α * D) *
        ((∫ ω, ∫ x, (c * ∑ k ∈ K.erase k₀, u (smartPathField t ω x k) y - γ y) ^ 2
          ∂((smartPathBase N M).tilted (smartPathFieldEnergy (fun S : Fin M → ℝ =>
            c / 2 * ∑ k₁ ∈ K.erase k₀, ∑ k₂ ∈ (K.erase k₀).erase k₁, u (S k₁) (S k₂)) t ω))
          ∂(smartPathDisorder Pold v)) + Sb) := by
  refine ⟨2 * Real.exp 2, by positivity, ?_⟩
  intro N M u w w₁ D hu hsymm K k₀ hk₀ Pold _ v c α hc hα hαD γ hγm q hγfix t y Sb hSb
  have hD : 0 ≤ D := hu.D_nonneg
  have hc0 : 0 < c := by rw [hc]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hp0 : 0 ≤ α * D := mul_nonneg hα0 hD
  have hγb : ∀ y, |γ y| ≤ α * D := fun y => by
    rw [hγfix y]; exact abs_tiltedFieldOperator_le hα0 hu.abs_le _ y
  have hPprob : IsProbabilityMeasure (smartPathDisorder Pold v) := by
    rw [smartPathDisorder_eq]; infer_instance
  have hcard : c * ((K.erase k₀).card : ℝ) ≤ α := by
    rw [hα]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_erase_le) hc0.le
  have hV := hu.toFieldOn (M := M) c (K.erase k₀)
  have hVm : Measurable (fun S : Fin M → ℝ =>
      c / 2 * ∑ k₁ ∈ K.erase k₀, ∑ k₂ ∈ (K.erase k₀).erase k₁, u (S k₁) (S k₂)) := hV.measurable
  have hB : ∀ S : Fin M → ℝ, (fun S : Fin M → ℝ =>
      c / 2 * ∑ k₁ ∈ K.erase k₀, ∑ k₂ ∈ (K.erase k₀).erase k₁, u (S k₁) (S k₂)) S ≤
      |c| * ((K.erase k₀).card : ℝ) ^ 2 * D / 2 := fun S => hV.le S
  have hprob : ∀ ω, IsProbabilityMeasure ((smartPathBase N M).tilted (smartPathFieldEnergy
      (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K.erase k₀, ∑ k₂ ∈ (K.erase k₀).erase k₁,
        u (S k₁) (S k₂)) t ω)) := fun ω =>
    isProbabilityMeasure_tilted_smartPathFieldEnergy hVm hB ω t
  obtain ⟨f, hf⟩ : ∃ f : SmartPathDisorder N M → SmartPathState N M → ℝ, ∀ ω x,
      f ω x = c * ∑ k ∈ K.erase k₀, u (smartPathField t ω x k) y - γ y := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : (Fin M → ℝ) → (Fin M → ℝ) → ℝ, ∀ z ξ,
      h z ξ = α * u (√q * z k₀ + √(1 - q) * ξ k₀) y - γ y := ⟨_, fun _ _ => rfl⟩
  obtain ⟨γt, hγt⟩ : ∃ g : (Fin M → ℝ) → (Fin M → ℝ) → ℝ, ∀ z ξ,
      g z ξ = γ (√q * z k₀ + √(1 - q) * ξ k₀) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : SmartPathDisorder N M × (Fin M → ℝ) →
      SmartPathState N M × (Fin M → ℝ) → ℝ, ∀ p a,
      W p a = c * ∑ k ∈ K.erase k₀, u (smartPathField t p.1 a.1 k)
        (√q * p.2 k₀ + √(1 - q) * a.2 k₀) := ⟨_, fun _ _ => rfl⟩
  have hum := hu.measurable_uncurry
  have hθ : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) => √q * p.1 k₀ + √(1 - q) * p.2 k₀ := by
    fun_prop
  -- measurability
  have hfm : Measurable fun p : SmartPathDisorder N M × SmartPathState N M => f p.1 p.2 := by
    simp only [hf]
    exact measurable_empiricalField hum c γ y t (K.erase k₀)
  have hhm : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) => h p.1 p.2 := by
    simp only [hh]
    exact (((hum.comp (hθ.prodMk measurable_const))).const_mul α).sub measurable_const
  have hγtm : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) => γt p.1 p.2 := by
    simp only [hγt]
    exact hγm.comp hθ
  have hWm : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => W p.1 p.2 := by
    simp only [hW]
    refine (Finset.measurable_sum _ fun k _ => ?_).const_mul c
    have h1 : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) => smartPathField t p.1.1 p.2.1 k :=
      (measurable_smartPathField t k).comp
        (f := fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
          (SmartPathState N M × (Fin M → ℝ)) => (p.1.1, p.2.1)) (by fun_prop)
    have h2 : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) => √q * p.1.2 k₀ + √(1 - q) * p.2.2 k₀ := by
      fun_prop
    exact hum.comp (h1.prodMk h2)
  have hEm : Measurable fun p : SmartPathDisorder N M × SmartPathState N M =>
      smartPathFieldEnergy (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K.erase k₀,
        ∑ k₂ ∈ (K.erase k₀).erase k₁, u (S k₁) (S k₂)) t p.1 p.2 :=
    measurable_smartPathFieldEnergy hVm t
  -- bounds
  have hfb : ∀ ω x, |f ω x| ≤ 2 * (α * D) := fun ω x => by
    rw [hf]
    exact abs_empiricalField_le hu.abs_le hc0.le hcard hγb (smartPathField t ω x) y
  have hhb : ∀ z ξ, |h z ξ| ≤ 2 * (α * D) := fun z ξ => by
    rw [hh]
    refine (abs_sub _ _).trans ?_
    have : |α * u (√q * z k₀ + √(1 - q) * ξ k₀) y| ≤ α * D := by
      rw [abs_mul, abs_of_nonneg hα0]
      exact mul_le_mul_of_nonneg_left (hu.abs_le _ _) hα0
    linarith [hγb y]
  have hγtb : ∀ z ξ, |γt z ξ| ≤ α * D := fun z ξ => by rw [hγt]; exact hγb _
  have hWb : ∀ p a, |W p a| ≤ α * D := fun p a => by
    rw [hW]; exact abs_mul_sum_le hu.abs_le hc0.le hcard _ _
  have hSb' : ∀ z ξ, ∫ ω, ∫ x, (W (ω, z) (x, ξ) - γt z ξ) ^ 2 ∂((smartPathBase N M).tilted
      (smartPathFieldEnergy (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K.erase k₀,
        ∑ k₂ ∈ (K.erase k₀).erase k₁, u (S k₁) (S k₂)) t ω)) ∂(smartPathDisorder Pold v) ≤ Sb :=
    fun z ξ => by
      simp only [hW, hγt]
      exact hSb (√q * z k₀ + √(1 - q) * ξ k₀)
  -- the fixed-point equation on the coordinate spaces
  have hfix : ∫ z, ∫ ξ, h z ξ ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted (γt z)
      ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) = 0 := by
    have hmap : (Measure.pi fun _ : Fin M => gaussianReal 0 1).map
        (fun z : Fin M → ℝ => z k₀) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin M => gaussianReal 0 1) k₀).map_eq
    have hθ' : Measurable fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2 := by fun_prop
    have hh₀ : Measurable fun p : ℝ × ℝ => α * u (√q * p.1 + √(1 - q) * p.2) y - γ y :=
      ((hum.comp (hθ'.prodMk measurable_const)).const_mul α).sub measurable_const
    have hγ₀ : Measurable fun p : ℝ × ℝ => γ (√q * p.1 + √(1 - q) * p.2) := hγm.comp hθ'
    have hred := integral_integral_tilted_comp_of_map_eq
      (Tz := fun z : Fin M → ℝ => z k₀) (Tξ := fun ξ : Fin M → ℝ => ξ k₀)
      (measurable_pi_apply k₀) (measurable_pi_apply k₀) hmap hmap
      (h := fun z₀ ξ₀ : ℝ => α * u (√q * z₀ + √(1 - q) * ξ₀) y - γ y)
      (γ := fun z₀ ξ₀ : ℝ => γ (√q * z₀ + √(1 - q) * ξ₀)) hh₀ hγ₀
    have e1 : (∫ z, ∫ ξ, h z ξ ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted (γt z)
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)) = ∫ z : Fin M → ℝ, ∫ ξ : Fin M → ℝ,
          (α * u (√q * z k₀ + √(1 - q) * ξ k₀) y - γ y)
          ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1).tilted
            (fun ξ => γ (√q * z k₀ + √(1 - q) * ξ k₀))
          ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1) := by
      have hγt' : ∀ z, γt z = fun ξ => γ (√q * z k₀ + √(1 - q) * ξ k₀) := fun z =>
        funext (hγt z)
      simp only [hh, hγt']
    rw [e1, hred]
    obtain ⟨a, ha⟩ : ∃ a : ℝ → ℝ, ∀ z₀, a z₀ = ∫ ξ, u (√q * z₀ + √(1 - q) * ξ) y
        ∂(gaussianReal 0 1).tilted (fun ξ => γ (√q * z₀ + √(1 - q) * ξ)) := ⟨_, fun _ => rfl⟩
    have ham : Measurable a := by
      rw [funext ha]
      exact measurable_integral_tilted_dep (μ := gaussianReal 0 1)
        (e := fun z₀ ξ => γ (√q * z₀ + √(1 - q) * ξ))
        (Y := fun z₀ ξ => u (√q * z₀ + √(1 - q) * ξ) y)
        hγ₀ (hum.comp (hθ'.prodMk measurable_const))
    have hprobz : ∀ z₀ : ℝ, IsProbabilityMeasure
        ((gaussianReal 0 1).tilted (fun ξ => γ (√q * z₀ + √(1 - q) * ξ))) := fun z₀ =>
      isProbabilityMeasure_tilted_of_ae_le (C := α * D)
        (hγ₀.comp (measurable_const.prodMk measurable_id)).aemeasurable
        (Filter.Eventually.of_forall fun ξ => (le_abs_self _).trans (hγb _))
    have hab : ∀ z₀, |a z₀| ≤ D := fun z₀ => by
      have := hprobz z₀
      rw [ha]; exact MeasureTheory.abs_integral_le_of_abs_le fun ξ => hu.abs_le _ _
    have hin : ∀ z₀ : ℝ, ∫ ξ, (α * u (√q * z₀ + √(1 - q) * ξ) y - γ y)
        ∂(gaussianReal 0 1).tilted (fun ξ => γ (√q * z₀ + √(1 - q) * ξ)) = α * a z₀ - γ y :=
      fun z₀ => by
        have := hprobz z₀
        have hm : Measurable fun ξ : ℝ => u (√q * z₀ + √(1 - q) * ξ) y :=
          hum.comp ((by fun_prop : Measurable fun ξ : ℝ => √q * z₀ + √(1 - q) * ξ).prodMk
            measurable_const)
        rw [integral_sub ((integrable_of_measurable_bound (M := D) hm
          fun ξ => hu.abs_le _ _).const_mul α) (integrable_const _), integral_const_mul, ← ha]
        simp
    simp_rw [hin]
    have hai : Integrable a (gaussianReal 0 1) := integrable_of_measurable_bound ham hab
    rw [integral_sub (hai.const_mul α) (integrable_const _), integral_const_mul]
    have hfp := hγfix y
    rw [tiltedFieldOperator_def] at hfp
    have hfp' : γ y = α * ∫ z₀, a z₀ ∂(gaussianReal 0 1) := by
      rw [hfp]; simp only [ha]
    rw [← hfp']
    simp
  -- the energy of the cavity system at `s = π / 2`
  have hE : ∀ p : SmartPathDisorder N M × (Fin M → ℝ), cavityFieldEnergy
      (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K, ∑ k₂ ∈ K.erase k₁, u (S k₁) (S k₂)) {k₀} t q
      (Real.pi / 2) p.1 p.2 = fun a => smartPathFieldEnergy (fun S : Fin M → ℝ =>
        c / 2 * ∑ k₁ ∈ K.erase k₀, ∑ k₂ ∈ (K.erase k₀).erase k₁, u (S k₁) (S k₂)) t p.1 a.1 +
        W p a := fun p => funext fun a => by
    rw [cavityFieldEnergy_pairFieldSum_pi_div_two hsymm hk₀, hW]
  simp only [hE]
  by_cases hp : α * D = 0
  · have hh0 : ∀ z ξ, h z ξ = 0 := fun z ξ =>
      abs_nonpos_iff.1 ((hhb z ξ).trans (by rw [hp]; norm_num))
    have h0 : ∀ (z ξ : Fin M → ℝ), α * u (√q * z k₀ + √(1 - q) * ξ k₀) y - γ y = 0 :=
      fun z ξ => by rw [← hh]; exact hh0 z ξ
    simp only [h0, zero_mul, integral_zero, abs_zero]
    rw [hp]
    simp
  · have hpp : 0 < α * D := lt_of_le_of_ne hp0 (Ne.symm hp)
    have key := abs_integral_integral_tilted_prod_mul_le (μ := smartPathBase N M)
      (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1) (P := smartPathDisorder Pold v)
      (ρ := Measure.pi fun _ : Fin M => gaussianReal 0 1)
      (E := fun ω x => smartPathFieldEnergy (fun S : Fin M → ℝ => c / 2 * ∑ k₁ ∈ K.erase k₀,
        ∑ k₂ ∈ (K.erase k₀).erase k₁, u (S k₁) (S k₂)) t ω x) (f := f) (h := h) (γ := γt)
      (W := W) (l := (α * D)⁻¹) hEm hprob hfm hhm hγtm hWm hfb hhb hγtb hWb hfix hSb'
      (inv_pos.2 hpp)
    simp only [hf, hh] at key
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∫ ω, ∫ x, (c * ∑ k ∈ K.erase k₀, u (smartPathField t ω x k) y -
        γ y) ^ 2 ∂((smartPathBase N M).tilted (smartPathFieldEnergy (fun S : Fin M → ℝ =>
          c / 2 * ∑ k₁ ∈ K.erase k₀, ∑ k₂ ∈ (K.erase k₀).erase k₁, u (S k₁) (S k₂)) t ω))
        ∂(smartPathDisorder Pold v) := ⟨_, rfl⟩
    have hA0 : 0 ≤ A := by
      rw [hA]; exact integral_nonneg fun ω => integral_nonneg fun x => sq_nonneg _
    have hASb : A ≤ Sb := by rw [hA]; exact hSb y
    rw [← hA] at key ⊢
    have hbound : Real.exp (2 * (α * D)) * (((α * D)⁻¹ * ((2 * (α * D)) ^ 2 * A) +
        (α * D)⁻¹⁻¹ * Sb) / 2) ≤ 2 * Real.exp 2 * (α * D) * (A + Sb) := by
      rw [inv_inv, ← mul_assoc ((α * D)⁻¹), show (α * D)⁻¹ * (2 * (α * D)) ^ 2 = 4 * (α * D) by
        field_simp; ring]
      have hexp : Real.exp (2 * (α * D)) ≤ Real.exp 2 :=
        Real.exp_le_exp.2 (by linarith)
      have hq : (4 * (α * D) * A + α * D * Sb) / 2 ≤ 2 * (α * D) * (A + Sb) := by
        nlinarith [mul_nonneg hp0 hA0, mul_nonneg hp0 (hA0.trans hASb)]
      calc _ ≤ Real.exp 2 * (2 * (α * D) * (A + Sb)) :=
            mul_le_mul hexp hq (by
              have h1 := mul_nonneg hp0 hA0
              have h2 := mul_nonneg hp0 (hA0.trans hASb)
              linarith) (Real.exp_pos _).le
        _ = _ := by ring
    exact key.trans hbound

end SpinGlasses
