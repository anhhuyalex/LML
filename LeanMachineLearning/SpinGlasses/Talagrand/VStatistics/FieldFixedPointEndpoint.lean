/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ExpectedTiltedProd
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedBlockSplit
public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiUnique
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationZero
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPoint
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry

/-!
# The decoupled endpoint of the proof of Theorem 5.4.3

Talagrand, *Spin Glasses* Vol. I, Section 5.4, (5.59)--(5.62), for the extended deleted system
(background angle `φ`, spin law `ρ`; `φ = 0` and `ρ` the counting measure is the smart path). In the
second interpolation of the cavity constraint `k₀` (angle `ψ = π / 2`) the field of `k₀` is
`θ = √q z_{k₀} + √(1 - q) ξ̂_{k₀}`. Gluing two copies of `(z, ξ̂)` along `J = {k₀}`
(`integral_integral_pi_tilted_comp_glue_of_energy`) makes `θ` independent of the rest: the energy is
`V_{K*}(Y) + B(θ)`, `B(y) = c ∑_{k ∈ K*} u(Y_k, y)`, for the constraints `K* = K \ {k₀}`, where
`Y = cavityFieldVecBg ∅ t q φ φ` are the fields of the deleted system.

* `SpinGlasses.cavityFieldEnergyBg_pairFieldSum_glue`: that energy identity (5.59), from
  `pairFieldSum_erase_add`;
* `SpinGlasses.exists_abs_cavity_endpoint_le`: the endpoint average of
  `(α u(θ, y) - γ(y)) A_*(y)` is at most `L α D (E⟨A_*(y)²⟩_* + sup_y' E⟨A_*(y')²⟩_*)`. The proof
  is the model-free `abs_integral_integral_tilted_prod_mul_le` (the linear tilt
  `s B(θ) + (1 - s) γ(θ)` and the Cauchy--Schwarz bound (5.62)), the fixed-point equation
  `tiltedFieldOperator … γ = γ` giving `ψ_*(0) = 0`, and the reduction of the Gaussian vectors to
  the coordinate `k₀`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal

namespace SpinGlasses

open scoped SpinGlasses.FieldEnergyNotation

/-- **The energy of the decoupled endpoint, (5.59).** Glue two copies of `(z, ξ̂)` along `{k₀}`:
`(z, ξ̂)` off `k₀` and `(z'', ξ̂'')` at `k₀`. At `ψ = π / 2` the field of the cavity constraint
`k₀ ∈ K` is `θ'' = √q z''_{k₀} + √(1 - q) ξ̂''_{k₀}`, and the energy of the two-body field sum over
`K` is the energy of the deleted system on `K \ {k₀}` (fields at the background angle `φ`) plus
`c ∑_{k ∈ K \ {k₀}} u(Y_k, θ'')`. -/
theorem cavityFieldEnergyBg_pairFieldSum_glue {N M : ℕ} {u : ℝ → ℝ → ℝ}
    (hsymm : ∀ x y, u x y = u y x) {K : Finset (Fin M)} {k₀ : Fin M} (hk₀ : k₀ ∈ K)
    (c t q φ : ℝ) (ω : SmartPathDisorder N M) (z z'' : Fin M → ℝ) (a : SmartPathState N M)
    (ξ ξ'' : Fin M → ℝ) :
    cavityFieldEnergyBg (VK[c, u, K]) {k₀} t q φ (Real.pi / 2) ω
        (fun i => if i ∈ ({k₀} : Finset (Fin M)) then z'' i else z i)
        (a, fun i => if i ∈ ({k₀} : Finset (Fin M)) then ξ'' i else ξ i) =
      cavityFieldEnergyBg (VK[c, u, K.erase k₀]) ∅ t q φ φ ω z (a, ξ) +
        c * ∑ k ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ ω z (a, ξ) k)
          (√q * z'' k₀ + √(1 - q) * ξ'' k₀) := by
  have hY : ∀ k ∈ K.erase k₀, cavityFieldVecBg {k₀} t q φ (Real.pi / 2) ω
      (fun i => if i ∈ ({k₀} : Finset (Fin M)) then z'' i else z i)
      (a, fun i => if i ∈ ({k₀} : Finset (Fin M)) then ξ'' i else ξ i) k =
      cavityFieldVecBg ∅ t q φ φ ω z (a, ξ) k := fun k hk =>
    cavityFieldVecBg_glue_of_notMem (by simpa using (Finset.mem_erase.1 hk).1) t q φ ω z z'' a ξ ξ''
  have hY0 := cavityFieldVecBg_glue_of_mem (Finset.mem_singleton_self k₀) t q φ ω z z'' a ξ ξ''
  rw [cavityFieldEnergyBg_def, cavityFieldEnergyBg_def, add_assoc]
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


/-- **The decoupled endpoint is small, (5.59)--(5.62), for the extended deleted system.** For the
constraints `K ∋ k₀`, density `α = c |K|`, `α D ≤ 1`, and `γ` the fixed point of Lemma 5.4.2 at
density `α`, the cavity average of `(α u(θ, y) - γ(y)) A_*(y)` at `ψ = π / 2`, with
`A_*(y) = c ∑_{k ∈ K \ {k₀}} u(Y_k, y) - γ(y)` and the fields `Y_k = cos φ S_k + sin φ θ_k`
off `k₀`, is at most `C α D (E⟨A_*(y)²⟩_* + Sb)`; here `⟨·⟩_*` is the Gibbs average of the deleted
system on `K \ {k₀}`, and `Sb` is any upper bound of `y' ↦ E⟨A_*(y')²⟩_*` (the book's `sup_{y'}`,
(5.65)). The constant `C = 2 e²` is universal (it does not depend on `φ`, `ρ`). -/
theorem exists_abs_cavity_endpoint_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}, PairPotential u w w₁ D →
      (∀ x y, u x y = u y x) → ∀ {K : Finset (Fin M)} {k₀ : Fin M}, k₀ ∈ K →
      ∀ {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold] (v : ℝ≥0) {c α : ℝ},
      c = 1 / ((N : ℝ) + 1) → α = c * K.card → α * D ≤ 1 →
      ∀ {γ : ℝ → ℝ}, Measurable γ → ∀ {q : ℝ},
      (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      ∀ {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] (t φ y : ℝ) {Sb : ℝ},
      (∀ y', 𝔼Bg⟨Aemp[c, u, γ, K.erase k₀, y', cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a;
          ρ, VK[c, u, K.erase k₀], ∅, t, q, φ, φ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] ≤ Sb) →
      |𝔼Bg⟨(α * u (√q * p.2 k₀ + √(1 - q) * a.2 k₀) y - γ y) *
          Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]⟩[p, a; ρ,
          VK[c, u, K], {k₀}, t, q, φ, Real.pi / 2,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]| ≤
      C * (α * D) *
        (𝔼Bg⟨Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ,
          VK[c, u, K.erase k₀], ∅, t, q, φ, φ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] +
          Sb) := by
  refine ⟨2 * Real.exp 2, by positivity, ?_⟩
  intro N M u w w₁ D hu hsymm K k₀ hk₀ Pold _ v c α hc hα hαD γ hγm q hγfix ρ _ _ t φ y Sb hSb
  have hD : 0 ≤ D := hu.D_nonneg
  have hc0 : 0 < c := by rw [hc]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hp0 : 0 ≤ α * D := mul_nonneg hα0 hD
  have hγb : ∀ y, |γ y| ≤ α * D := fun y => by
    rw [hγfix y]; exact abs_tiltedFieldOperator_le hα0 hu.abs_le _ y
  have hcard : c * ((K.erase k₀).card : ℝ) ≤ α := by
    rw [hα]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_erase_le) hc0.le
  have hV := hu.toFieldOn (M := M) c (K.erase k₀)
  have hVm : Measurable (VK[c, u, K.erase k₀] : (Fin M → ℝ) → ℝ) := hV.measurable
  have hB : ∀ S : Fin M → ℝ, (VK[c, u, K.erase k₀] : (Fin M → ℝ) → ℝ) S ≤
      |c| * ((K.erase k₀).card : ℝ) ^ 2 * D / 2 := fun S => hV.le S
  have hprob : ∀ p : SmartPathDisorder N M × (Fin M → ℝ), IsProbabilityMeasure
      (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (VK[c, u, K.erase k₀]) ∅ t q φ φ p.1 p.2)) := fun p =>
    isProbabilityMeasure_tilted_cavityFieldEnergyBg (ρ := ρ) hVm hB ∅ t q φ φ p
  obtain ⟨f, hf⟩ : ∃ f : SmartPathDisorder N M × (Fin M → ℝ) →
      SmartPathState N M × (Fin M → ℝ) → ℝ, ∀ p a,
      f p a = c * ∑ k ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a k) y - γ y :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : (Fin M → ℝ) → (Fin M → ℝ) → ℝ, ∀ z ξ,
      h z ξ = α * u (√q * z k₀ + √(1 - q) * ξ k₀) y - γ y := ⟨_, fun _ _ => rfl⟩
  obtain ⟨γt, hγt⟩ : ∃ g : (Fin M → ℝ) → (Fin M → ℝ) → ℝ, ∀ z ξ,
      g z ξ = γ (√q * z k₀ + √(1 - q) * ξ k₀) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : (SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ) →
      (SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ) → ℝ, ∀ p a,
      W p a = c * ∑ k ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ p.1.1 p.1.2 a.1 k)
        (√q * p.2 k₀ + √(1 - q) * a.2 k₀) := ⟨_, fun _ _ => rfl⟩
  have hum := hu.measurable_uncurry
  have hθ : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) => √q * p.1 k₀ + √(1 - q) * p.2 k₀ := by
    fun_prop
  -- measurability
  have hfm : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => f p.1 p.2 := by
    simp only [hf]
    exact measurable_empiricalField hum c γ y (K.erase k₀) ∅ t q φ φ
  have hhm : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) => h p.1 p.2 := by
    simp only [hh]
    exact (((hum.comp (hθ.prodMk measurable_const))).const_mul α).sub measurable_const
  have hγtm : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) => γt p.1 p.2 := by
    simp only [hγt]
    exact hγm.comp hθ
  have hWm : Measurable fun p : ((SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ)) ×
      ((SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ)) => W p.1 p.2 := by
    simp only [hW]
    refine (Finset.measurable_sum _ fun k _ => ?_).const_mul c
    have h1 : Measurable fun p : ((SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ)) ×
        ((SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ)) =>
        cavityFieldVecBg ∅ t q φ φ p.1.1.1 p.1.1.2 p.2.1 k :=
      (measurable_pi_apply k).comp (measurable_cavityFieldVecBg_comp ∅ t q φ φ
        (measurable_fst.comp (measurable_fst.comp measurable_fst))
        (measurable_snd.comp (measurable_fst.comp measurable_fst))
        (measurable_fst.comp measurable_snd))
    have h2 : Measurable fun p : ((SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ)) ×
        ((SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ)) =>
        √q * p.1.2 k₀ + √(1 - q) * p.2.2 k₀ := by
      fun_prop
    exact hum.comp (h1.prodMk h2)
  have hEm : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) =>
      cavityFieldEnergyBg (VK[c, u, K.erase k₀]) ∅ t q φ φ p.1.1 p.1.2 p.2 :=
    measurable_cavityFieldEnergyBg (N := N) hVm ∅ t q φ φ
  -- bounds
  have hfb : ∀ p a, |f p a| ≤ 2 * (α * D) := fun p a => by
    rw [hf]
    exact abs_empiricalField_le hu.abs_le hc0.le hcard hγb (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a) y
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
  have hSb' : ∀ z ξ, ∫ p, ∫ x, (W (p, z) (x, ξ) - γt z ξ) ^ 2 ∂(((smartBase[ρ, M]).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (VK[c, u, K.erase k₀]) ∅ t q φ φ p.1 p.2))
      ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ≤ Sb :=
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
    have hcenter := integral_integral_sub_tiltedFieldOperator_eq_zero
      (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) hθ' hγm
      (fun t => (le_abs_self _).trans (hγb t)) α y (fun t => hu.abs_le t y)
      (hum.comp (measurable_id.prodMk measurable_const))
    rw [← hγfix y] at hcenter
    exact hcenter
  -- the average at `ψ = π / 2` as a product average on the doubled space
  have hglue : 𝔼Bg⟨(α * u (√q * p.2 k₀ + √(1 - q) * a.2 k₀) y - γ y) *
          Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a]⟩[p, a; ρ,
          VK[c, u, K], {k₀}, t, q, φ, Real.pi / 2,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      ∫ p, ∫ a, h p.2 a.2 * f p.1 a.1 ∂(((smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (fun a => cavityFieldEnergyBg (VK[c, u, K.erase k₀]) ∅ t q φ φ p.1.1 p.1.2 a.1 + W p a)
      ∂(((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
    have hEJm := measurable_cavityFieldEnergyBg (N := N)
      (V := (VK[c, u, K] : (Fin M → ℝ) → ℝ)) (hu.toFieldOn (M := M) c K).measurable
      ({k₀} : Finset (Fin M)) t q φ (Real.pi / 2)
    have hvec : ∀ (ω : SmartPathDisorder N M) (z z'' : Fin M → ℝ) (a : SmartPathState N M)
        (ξ ξ'' : Fin M → ℝ) (k : Fin M), k ∈ K.erase k₀ →
        cavityFieldVecBg ∅ t q φ φ ω (fun i => if i ∈ ({k₀} : Finset (Fin M)) then z'' i else z i)
          (a, fun i => if i ∈ ({k₀} : Finset (Fin M)) then ξ'' i else ξ i) k =
        cavityFieldVecBg ∅ t q φ φ ω z (a, ξ) k := fun ω z z'' a ξ ξ'' k hk => by
      simp [cavityFieldVecBg_def, Finset.ne_of_mem_erase hk]
    have hH : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (Unit → SmartPathState N M × (Fin M → ℝ)) =>
        (α * u (√q * r.1.2 k₀ + √(1 - q) * (r.2 ()).2 k₀) y - γ y) *
          (c * ∑ k ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ r.1.1 r.1.2 (r.2 ()) k) y -
            γ y) := by
      have h1 : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
          (SmartPathState N M × (Fin M → ℝ)) =>
          (α * u (√q * r.1.2 k₀ + √(1 - q) * r.2.2 k₀) y - γ y) *
            (c * ∑ k ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ r.1.1 r.1.2 r.2 k) y - γ y) := by
        refine Measurable.mul ?_ (by simpa only [hf] using hfm)
        exact ((hum.comp ((by fun_prop : Measurable fun r : (SmartPathDisorder N M ×
          (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ)) =>
            √q * r.1.2 k₀ + √(1 - q) * r.2.2 k₀).prodMk measurable_const)).const_mul α).sub
          measurable_const
      exact h1.comp (f := fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (Unit → SmartPathState N M × (Fin M → ℝ)) => (r.1, r.2 ()))
        (measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd))
    have hs : ∀ (ω : SmartPathDisorder N M) (z z'' : Fin M → ℝ) (a : SmartPathState N M)
        (ξ ξ'' : Fin M → ℝ), ∑ k ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ ω
          (fun i => if i ∈ ({k₀} : Finset (Fin M)) then z'' i else z i)
          (a, fun i => if i ∈ ({k₀} : Finset (Fin M)) then ξ'' i else ξ i) k) y =
        ∑ k ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ ω z (a, ξ) k) y :=
      fun ω z z'' a ξ ξ'' => Finset.sum_congr rfl fun k hk => by
        rw [hvec ω z z'' a ξ ξ'' k hk]
    have hG := integral_integral_pi_tilted_comp_glue_of_energy ({k₀} : Finset (Fin M))
      (R := Unit) (P₀ := smartPathDisorder Pold v) (μα := smartBase[ρ, M])
      (ν := gaussianReal 0 1)
      (E := fun p a => cavityFieldEnergyBg (VK[c, u, K]) {k₀} t q φ (Real.pi / 2) p.1 p.2 a)
      (Ed := fun p x => cavityFieldEnergyBg (VK[c, u, K.erase k₀]) ∅ t q φ φ p.1.1 p.1.2 x.1 +
        W p x)
      (fun ω z z'' a ξ ξ'' => by
        rw [hW]
        exact cavityFieldEnergyBg_pairFieldSum_glue hsymm hk₀ c t q φ ω z z'' a ξ ξ'')
      hEJm (H := fun p σ => (α * u (√q * p.2 k₀ + √(1 - q) * (σ ()).2 k₀) y - γ y) *
        (c * ∑ k ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ ()) k) y - γ y)) hH
    refine Eq.trans ?_ (hG.trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun p => ?_)
      exact (integral_pi_unique _ (fun a : SmartPathState N M × (Fin M → ℝ) =>
        (α * u (√q * p.2 k₀ + √(1 - q) * a.2 k₀) y - γ y) *
          (c * ∑ k ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a k) y - γ y))).symm
    · refine integral_congr_ae (ae_of_all _ fun p => ?_)
      refine (integral_pi_unique _ (fun a : (SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ) =>
        (α * u (√q * (fun i => if i ∈ ({k₀} : Finset (Fin M)) then p.2 i else p.1.2 i) k₀ +
            √(1 - q) * (fun i => if i ∈ ({k₀} : Finset (Fin M)) then a.2 i else a.1.2 i) k₀) y -
          γ y) *
        (c * ∑ k ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ p.1.1
          (fun i => if i ∈ ({k₀} : Finset (Fin M)) then p.2 i else p.1.2 i)
          (a.1.1, fun i => if i ∈ ({k₀} : Finset (Fin M)) then a.2 i else a.1.2 i) k) y -
          γ y))).trans ?_
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      beta_reduce
      rw [hh, hf]
      simp only [Finset.mem_singleton_self, ite_true, hs]
  rw [hglue]
  by_cases hp : α * D = 0
  · have hh0 : ∀ z ξ, h z ξ = 0 := fun z ξ =>
      abs_nonpos_iff.1 ((hhb z ξ).trans (by rw [hp]; norm_num))
    simp only [hh0, zero_mul, integral_zero, abs_zero]
    rw [hp]
    have : 0 ≤ 𝔼Bg⟨Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a;
        ρ, VK[c, u, K.erase k₀], ∅, t, q, φ, φ,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] :=
      integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    have hSb0 := hSb y
    simp
  · have hpp : 0 < α * D := lt_of_le_of_ne hp0 (Ne.symm hp)
    have key := abs_integral_integral_tilted_prod_mul_le
      (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1)
      (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (ρ := Measure.pi fun _ : Fin M => gaussianReal 0 1)
      (E := fun p a => cavityFieldEnergyBg (VK[c, u, K.erase k₀]) ∅ t q φ φ p.1 p.2 a)
      (f := f) (h := h) (γ := γt) (W := W) (l := (α * D)⁻¹) hEm hprob hfm hhm hγtm hWm hfb hhb
      hγtb hWb hfix hSb' (inv_pos.2 hpp)
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 𝔼Bg⟨Aemp[c, u, γ, K.erase k₀, y,
        cavityFieldVecBg ∅ t q φ φ p.1 p.2 a] ^ 2⟩[p, a; ρ, VK[c, u, K.erase k₀], ∅, t, q, φ, φ,
        (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] :=
      ⟨_, rfl⟩
    have hA0 : 0 ≤ A := by
      rw [hA]; exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    have hASb : A ≤ Sb := by rw [hA]; exact hSb y
    have hsq : ∫ p, ∫ x, f p x ^ 2 ∂(((smartBase[ρ, M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg (VK[c, u, K.erase k₀]) ∅ t q φ φ p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) = A := by
      rw [hA]
      refine integral_congr_ae (ae_of_all _ fun p => integral_congr_ae (ae_of_all _ fun a => ?_))
      beta_reduce
      rw [hf]
    rw [hsq] at key
    rw [← hA]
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
