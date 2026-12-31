/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ExpectedTiltedProd
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
import LeanMachineLearning.ForMathlib.Probability.Gibbs.TiltedBlockSplit
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityInterpolationZero
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPoint
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointSymmetry
import LeanMachineLearning.ForMathlib.Data.Finset.SumBound
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldEnergyNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpCavityPath
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityGaussianCoordinates
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FieldFixedPointDerivative

/-!
# The decoupled endpoint of the proof of Theorem 5.4.3

Talagrand, *Spin Glasses* Vol. I, Section 5.4, (5.59)--(5.62), for the extended deleted system
(background angle `φ`, spin law `ρ`; `φ = 0` and `ρ` the counting measure is the smart path). In the
second interpolation of the cavity constraint `k₀` (angle `ψ = π / 2`) the field of `k₀` is
`θ = √q z_{k₀} + √(1 - q) ξ̂_{k₀}`. Gluing two copies of `(z, ξ̂)` along `J = {k₀}`
(`integral_integral_tilted_comp_glue_of_energy`) makes `θ` independent of the rest: the energy is
`V_{K*}(Y) + B(θ)`, `B(y) = c ∑_{k ∈ K*} u(Y_k, y)`, for the constraints `K* = K \ {k₀}`, where
`Y = cavityFieldVecBg ∅ t q φ φ` are the fields of the deleted system.

* `SpinGlasses.cavityFieldEnergyBg_pairFieldSum_glue`: that energy identity (5.59), from
  `pairFieldSum_erase_add`;
* `SpinGlasses.integral_integral_cavityBg_pi_div_two_eq`: the endpoint average of `h(θ) F(Y)` as an
  average over the deleted system and an independent copy of the Gaussian layer;
* `SpinGlasses.integral_integral_pi_tilted_sub_eq_zero_of_fixedPoint`: `ψ_*(0) = 0`, from the
  fixed-point equation;
* `SpinGlasses.exists_abs_cavity_endpoint_le`: the endpoint average of
  `(α u(θ, y) - γ(y)) A_*(y)` is at most `L α D (E⟨A_*(y)²⟩_* + sup_y' E⟨A_*(y')²⟩_*)`. The proof
  is the model-free `abs_integral_integral_tilted_prod_mul_le_of_le_one` (the linear tilt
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

/-- **The endpoint `ψ = π / 2` as an average over independent blocks, (5.59).** For the energy
of the two-body field sum over `K ∋ k₀`, the average at the angle `ψ = π / 2` of a product
`h(θ) F(Y)`, where `θ = √q z_{k₀} + √(1 - q) ξ̂_{k₀}` is the field of `k₀` and `F` reads only the
fields `Y_k`, `k ∈ K \ {k₀}`, is an average over the deleted system `(ω, z, σ, ξ̂)` and an
independent copy `(z'', ξ̂'')` of the Gaussian layer: `θ` is a function of the copy, and the energy
is that of the deleted system plus `c ∑_{k ∈ K \ {k₀}} u(Y_k, θ)`. -/
theorem integral_integral_cavityBg_pi_div_two_eq {N M : ℕ} {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) (hsymm : ∀ x y, u x y = u y x) {K : Finset (Fin M)} {k₀ : Fin M}
    (hk₀ : k₀ ∈ K) (c t q φ : ℝ) (P : Measure (SmartPathDisorder N M)) [SFinite P]
    (ρ : Measure (PerceptronSpin N)) [IsFiniteMeasure ρ] {h : ℝ → ℝ} (hh : Measurable h)
    {F : (Fin M → ℝ) → ℝ} (hFm : Measurable F)
    (hF : ∀ S S' : Fin M → ℝ, (∀ k ∈ K.erase k₀, S k = S' k) → F S = F S') :
    𝔼Bg⟨h (√q * p.2 k₀ + √(1 - q) * a.2 k₀) * F (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a)⟩[p, a; ρ,
        VK[c, u, K], {k₀}, t, q, φ, Real.pi / 2,
        P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] =
      ∫ p, ∫ a, h (√q * p.2 k₀ + √(1 - q) * a.2 k₀) *
          F (cavityFieldVecBg ∅ t q φ φ p.1.1 p.1.2 a.1)
        ∂(((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted (fun a =>
            cavityFieldEnergyBg (VK[c, u, K.erase k₀]) ∅ t q φ φ p.1.1 p.1.2 a.1 +
              c * ∑ k ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ p.1.1 p.1.2 a.1 k)
                (√q * p.2 k₀ + √(1 - q) * a.2 k₀))
        ∂((P.prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
  have hEm := measurable_cavityFieldEnergyBg (N := N) (V := (VK[c, u, K] : (Fin M → ℝ) → ℝ))
    (hu.toFieldOn (M := M) c K).measurable ({k₀} : Finset (Fin M)) t q φ (Real.pi / 2)
  have hH : Measurable fun r : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) => h (√q * r.1.2 k₀ + √(1 - q) * r.2.2 k₀) *
        F (cavityFieldVecBg ∅ t q φ φ r.1.1 r.1.2 r.2) :=
    (hh.comp (by fun_prop)).mul (hFm.comp (measurable_cavityFieldVecBg ∅ t q φ φ))
  have hG := integral_integral_tilted_comp_glue_of_energy ({k₀} : Finset (Fin M))
    (P₀ := P) (μα := smartBase[ρ, M]) (ν := gaussianReal 0 1)
    (E := fun p a => cavityFieldEnergyBg (VK[c, u, K]) {k₀} t q φ (Real.pi / 2) p.1 p.2 a)
    (Ed := fun p a => cavityFieldEnergyBg (VK[c, u, K.erase k₀]) ∅ t q φ φ p.1.1 p.1.2 a.1 +
      c * ∑ k ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ p.1.1 p.1.2 a.1 k)
        (√q * p.2 k₀ + √(1 - q) * a.2 k₀))
    (cavityFieldEnergyBg_pairFieldSum_glue hsymm hk₀ c t q φ) hEm
    (H := fun p a => h (√q * p.2 k₀ + √(1 - q) * a.2 k₀) *
      F (cavityFieldVecBg ∅ t q φ φ p.1 p.2 a)) hH
  refine hG.trans (integral_congr_ae (ae_of_all _ fun p => integral_congr_ae
    (ae_of_all _ fun a => ?_)))
  beta_reduce
  simp only [Finset.mem_singleton_self, ite_true]
  refine congrArg (_ * ·) (hF _ _ fun k hk => ?_)
  simp [cavityFieldVecBg_def, Finset.ne_of_mem_erase hk]

/-- **The fixed-point equation on the coordinate spaces, `ψ_*(0) = 0`.** Let `γ` be a fixed point
of the operator `U` of Lemma 5.4.2 at the point `x`, and let `z`, `ξ` be vectors of independent
coordinates with laws `μ` and `ν`. The average of `α u(θ, x) - γ(x)`, where `θ = θ(z_k, ξ_k)` is
read from the coordinate `k` and `ξ` has the law tilted by `γ(θ)`, vanishes. -/
theorem integral_integral_pi_tilted_sub_eq_zero_of_fixedPoint {ι T Z Ξ : Type*} [Fintype ι]
    [MeasurableSpace T] [MeasurableSpace Z] [MeasurableSpace Ξ] {μ : Measure Z} {ν : Measure Ξ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {θ : Z × Ξ → T} (hθ : Measurable θ)
    {γ : T → ℝ} (hγ : Measurable γ) {B D : ℝ} (hγB : ∀ t, γ t ≤ B) {α : ℝ} {u : T → T → ℝ} {x : T}
    (hu : ∀ t, |u t x| ≤ D) (hum : Measurable (u · x))
    (hfix : γ x = tiltedFieldOperator μ ν θ α u γ x) (k : ι) :
    ∫ z : ι → Z, ∫ ξ : ι → Ξ, (α * u (θ (z k, ξ k)) x - γ x)
      ∂(Measure.pi fun _ : ι => ν).tilted (fun ξ => γ (θ (z k, ξ k)))
      ∂(Measure.pi fun _ : ι => μ) = 0 := by
  have hred := integral_integral_tilted_comp_of_map_eq
    (Tz := fun z : ι → Z => z k) (Tξ := fun ξ : ι → Ξ => ξ k)
    (measurable_pi_apply k) (measurable_pi_apply k)
    (measurePreserving_eval (fun _ : ι => μ) k).map_eq
    (measurePreserving_eval (fun _ : ι => ν) k).map_eq
    (h := fun z₀ ξ₀ => α * u (θ (z₀, ξ₀)) x - γ x) (γ := fun z₀ ξ₀ => γ (θ (z₀, ξ₀)))
    (((hum.comp hθ).const_mul α).sub_const _) (hγ.comp hθ)
  refine hred.trans ?_
  have hcenter := integral_integral_sub_tiltedFieldOperator_eq_zero (μ := μ) (ν := ν) hθ hγ hγB α x
    hu hum
  rwa [← hfix] at hcenter

/-- The interaction `c ∑_{k ∈ J} u(Y_k, θ)` of the fields `Y` of the deleted system with the field
`θ = √q z''_{k₀} + √(1 - q) ξ̂''_{k₀}` read from an independent copy of the Gaussian layer is
jointly measurable. -/
theorem measurable_sum_cavityFieldVecBg_field {N M : ℕ} {u : ℝ → ℝ → ℝ}
    (hu : Measurable (uncurry u)) (J : Finset (Fin M)) (k₀ : Fin M) (c t q φ : ℝ) :
    Measurable fun p : ((SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ)) ×
        ((SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ)) =>
      c * ∑ k ∈ J, u (cavityFieldVecBg ∅ t q φ φ p.1.1.1 p.1.1.2 p.2.1 k)
        (√q * p.1.2 k₀ + √(1 - q) * p.2.2 k₀) := by
  refine (Finset.measurable_sum _ fun k _ => ?_).const_mul c
  have h := measurable_cavityFieldVecBg_comp (N := N) ∅ t q φ φ
    (measurable_fst.comp (measurable_fst.comp measurable_fst))
    (measurable_snd.comp (measurable_fst.comp measurable_fst))
    (measurable_fst.comp measurable_snd)
    (β := ((SmartPathDisorder N M × (Fin M → ℝ)) × (Fin M → ℝ)) ×
        ((SmartPathState N M × (Fin M → ℝ)) × (Fin M → ℝ)))
  exact hu.comp (((measurable_pi_apply k).comp h).prodMk (by fun_prop))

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
      ∀ {γ : ℝ → ℝ} {q : ℝ},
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
  intro N M u w w₁ D hu hsymm K k₀ hk₀ Pold _ v c α hc hα hαD γ q hγfix ρ _ _ t φ y Sb hSb
  have hγm : Measurable γ :=
    measurable_of_tiltedFieldOperator_fixedPoint_pairPotential hu (by fun_prop) hγfix
  have hD : 0 ≤ D := hu.D_nonneg
  have hc0 : 0 < c := by rw [hc]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hγb : ∀ y, |γ y| ≤ α * D := fun y => by
    rw [hγfix y]; exact abs_tiltedFieldOperator_le hα0 hu.abs_le _ y
  have hcard : c * ((K.erase k₀).card : ℝ) ≤ α := by
    rw [hα]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_erase_le) hc0.le
  have hV := hu.toFieldOn (M := M) c (K.erase k₀)
  have hum := hu.measurable_uncurry
  have hhm : Measurable fun θ : ℝ => α * u θ y - γ y :=
    ((hum.comp (measurable_id.prodMk measurable_const)).const_mul α).sub_const _
  have hhb : ∀ θ : ℝ, |α * u θ y - γ y| ≤ 2 * (α * D) := fun θ => (abs_sub _ _).trans <| by
    rw [abs_mul, abs_of_nonneg hα0]
    linarith only [hγb y, mul_le_mul_of_nonneg_left (hu.abs_le θ y) hα0]
  have hθ : Measurable fun p : (Fin M → ℝ) × (Fin M → ℝ) => √q * p.1 k₀ + √(1 - q) * p.2 k₀ := by
    fun_prop
  rw [integral_integral_cavityBg_pi_div_two_eq hu hsymm hk₀ c t q φ (smartPathDisorder Pold v) ρ
    (h := fun θ => α * u θ y - γ y) hhm (F := fun S => Aemp[c, u, γ, K.erase k₀, y, S])
    ((Finset.measurable_sum _ fun k _ => hum.comp
      ((measurable_pi_apply k).prodMk measurable_const)).const_mul c |>.sub_const _)
    fun S S' hS => by rw [Finset.sum_congr rfl fun k hk => by rw [hS k hk]]]
  have hfix := integral_integral_pi_tilted_sub_eq_zero_of_fixedPoint
    (θ := fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) (by fun_prop) hγm
    (fun t => (le_abs_self _).trans (hγb t)) (fun t => hu.abs_le t y)
    (hum.comp (measurable_id.prodMk measurable_const)) (hγfix y) k₀
  exact abs_integral_integral_tilted_prod_mul_le_of_le_one
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (ρ := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (E := fun p a => cavityFieldEnergyBg (VK[c, u, K.erase k₀]) ∅ t q φ φ p.1 p.2 a)
    (f := fun p a => Aemp[c, u, γ, K.erase k₀, y, cavityFieldVecBg ∅ t q φ φ p.1 p.2 a])
    (h := fun z ξ => α * u (√q * z k₀ + √(1 - q) * ξ k₀) y - γ y)
    (γ := fun z ξ => γ (√q * z k₀ + √(1 - q) * ξ k₀))
    (W := fun p a => c * ∑ k ∈ K.erase k₀, u (cavityFieldVecBg ∅ t q φ φ p.1.1 p.1.2 a.1 k)
      (√q * p.2 k₀ + √(1 - q) * a.2 k₀))
    (measurable_cavityFieldEnergyBg (N := N) hV.measurable ∅ t q φ φ)
    (isProbabilityMeasure_tilted_cavityFieldEnergyBg (ρ := ρ) hV.measurable hV.le ∅ t q φ φ)
    (measurable_empiricalField hum c γ y (K.erase k₀) ∅ t q φ φ) (hhm.comp hθ) (hγm.comp hθ)
    (measurable_sum_cavityFieldVecBg_field hum (K.erase k₀) k₀ c t q φ)
    (mul_nonneg hα0 hD) hαD
    (fun p a => abs_empiricalField_le hu.abs_le hc0.le hcard hγb _ y) (fun _ _ => hhb _)
    (fun _ _ => hγb _)
    (fun p a => (abs_mul_sum_le_mul_card_mul_of_abs_le hc0.le _ _ fun k _ =>
      hu.abs_le _ _).trans (mul_le_mul_of_nonneg_right hcard hD))
    hfix fun z ξ => hSb (√q * z k₀ + √(1 - q) * ξ k₀)

end SpinGlasses
