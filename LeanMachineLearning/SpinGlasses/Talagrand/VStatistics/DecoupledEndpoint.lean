/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.ProductTiltedMarginal
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.TanhSqSqrt
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensityTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDecoupled
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Section 5.5, free energy: the endpoint `t = 0` of the interpolating system

Talagrand, *Spin Glasses* Vol. I, Lemma 5.2.1 as used in the proof of Theorem 5.5.8, extension of
(5.84). Along the smart path of the interpolating system the last of the `N + 1` spins carries,
besides the smart-path field `√(1 - t) y`, the external field `b_N = √(1 - s) z'_N √r` of (5.87);
the first `N` spins carry the external fields `b_i`. At `t = 0` the last spin decouples from the
rest and sees the field `y + b_N`. Since `y ∼ 𝒩(0, s r)` and `b_N ∼ 𝒩(0, (1 - s) r)` are
independent, `y + b_N ∼ 𝒩(0, r)` (`gaussianReal_conv_gaussianReal`), so
`E tanh²(y + b_N) = E tanh²(z √r) = q` and `E ν₀((ε₁ε₂ - q) f) = 0`. The two Gaussians `y` and
`b_N` cannot be integrated separately: only their sum `y + b_N` has the law `𝒩(0, r)`, so the
statement is an iterated integral over both.

The external fields of the first `N` spins are an arbitrary spin energy `h` of the old spins
(`h σ = ∑_{i < N} σ_i b_i` for (5.87)); `h`, the disorder `(g, a)` and the field energy `W`
(the effective energy `V_eff` of `InterpMarginal` for a fixed disorder `z`) are arbitrary, and the
conclusion holds for every value of them, hence for every outer average over `(g, a, z, b_{<N})`.

* `integral_pi_tilted_spinLaw_decoupled_endpoint`: at fixed `y`, `b_N`, the two-replica average of
  `(ε₁ε₂ - q) F(σ⁻)` for the Gibbs law with spin law `count.withDensity (exp (h(σ⁻) + ε b_N))`
  and energy `ε y + W(S_{·,0})` is `(tanh²(y + b_N) - q)` times a number which does not depend on
  `y` and `b_N`;
* `integral_integral_pi_tilted_spinLaw_decoupled_endpoint_eq_zero`: the iterated integral over
  `b_N ∼ 𝒩(0, v₂)` and `y ∼ 𝒩(0, v₁)` vanishes if `q = E tanh²(z √(v₁ + v₂))`;
* `integral_integral_pi_tilted_interpSpinLaw_endpoint_eq_zero`: the same in the parametrization of
  (5.87), `b_N = √(1 - s) z'_N √r`, `z'_N ∼ 𝒩(0, 1)`, `y ∼ 𝒩(0, s r)`, `q = E tanh²(z √r)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SpinGlasses

/-- **Lemma 5.2.1 at `t = 0` with an external field, at fixed `y` and `b_N`.**
The smart-path energy `ε y + W(S_{·,0})` (`smartPathFieldEnergy W 0`) of a measurable field energy
`W` bounded above, with the spin law `count.withDensity (exp (h(σ⁻) + ε β))`, `β = b_N` the
external field of the last spin and `h` the external field energy of the old spins `σ⁻`. For a
function `F` of the old spins of two replicas, the two-replica Gibbs average of
`(ε₁ε₂ - q) F(σ⁻)` equals `tanh²(y + β) - q` times the two-replica average of `F` under the Gibbs
law of the old spins with energy `h(σ⁻) + log ∫ exp W(S⁰ + √(1/(N+1)) z) dγ^M(z)`, which depends
neither on `y` nor on `β`. -/
theorem integral_pi_tilted_spinLaw_decoupled_endpoint {N M : ℕ} {W : (Fin M → ℝ) → ℝ}
    (hW : Measurable W) {B : ℝ} (hB : ∀ S, W S ≤ B) (h : (Fin N → ℤˣ) → ℝ) (β y q : ℝ)
    (g : Fin M → Fin N → ℝ) (a : Fin M → ℝ) (F : (Fin 2 → Fin N → ℤˣ) → ℝ) :
    ∫ x : Fin 2 → SmartPathState N M,
        ((((x 0).1.2 : ℤˣ) : ℝ) * (((x 1).1.2 : ℤˣ) : ℝ) - q) * F (fun l => (x l).1.1)
      ∂(Measure.pi fun _ : Fin 2 =>
        (((Measure.count : Measure (PerceptronSpin N)).withDensity fun σ =>
            ENNReal.ofReal (Real.exp (h σ.1 + ((σ.2 : ℤˣ) : ℝ) * β))).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (smartPathFieldEnergy W 0 ((g, a), y))) =
      (Real.tanh (y + β) ^ 2 - q) *
        ∫ ρ, F ρ ∂(Measure.pi fun _ : Fin 2 =>
          (Measure.count : Measure (Fin N → ℤˣ)).tilted fun σ => h σ +
            Real.log (∫ z, Real.exp (W fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ *
              (∑ i, g k i * ((σ i : ℤˣ) : ℝ)) + Real.sqrt (1 / ((N : ℝ) + 1)) * z k)
              ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1))) := by
  have hfin := isFiniteMeasure_withDensity_ofReal
    (μ := (Measure.count : Measure (PerceptronSpin N))) (f := fun σ => Real.exp (h σ.1 +
      ((σ.2 : ℤˣ) : ℝ) * β)) Integrable.of_finite.2
  have hE : smartPathFieldEnergy W 0 ((g, a), y) = fun p : PerceptronSpin N × (Fin M → ℝ) =>
      ((p.1.2 : ℤˣ) : ℝ) * y + W fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ *
        (∑ i, g k i * ((p.1.1 i : ℤˣ) : ℝ)) + Real.sqrt (1 / ((N : ℝ) + 1)) * p.2 k := by
    funext p
    simp [smartPathFieldEnergy_eq, smartPathField_eq, smartPathFieldNoAux_eq]
  -- integrate out the auxiliary Gaussian coordinates and absorb the external field
  rw [hE, integral_pi_tilted_prod_add (R := Fin 2) _ (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (D := fun σ : PerceptronSpin N => ((σ.2 : ℤˣ) : ℝ) * y) (measurable_of_countable _) (M := |y|)
    (fun σ => (le_abs_self _).trans_eq (by rw [abs_mul, abs_unit_intCast, one_mul]))
    (W := fun σ z => W fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ *
      (∑ i, g k i * ((σ.1 i : ℤˣ) : ℝ)) + Real.sqrt (1 / ((N : ℝ) + 1)) * z k)
    (measurable_from_prod_countable_right fun σ => hW.comp (by fun_prop)) (fun _ _ => hB _)
    (f := fun σ => (((σ 0).2 : ℤˣ) * (((σ 1).2 : ℤˣ) : ℝ) - q) * F fun l => (σ l).1)
    (measurable_of_countable _).aestronglyMeasurable,
    Measure.tilted_withDensity_exp _ (measurable_of_countable _)]
  generalize hA : (fun σ : Fin N → ℤˣ => h σ + Real.log (∫ z, Real.exp (W fun k =>
    (Real.sqrt (N + 1 : ℕ))⁻¹ * (∑ i, g k i * ((σ i : ℤˣ) : ℝ)) +
      Real.sqrt (1 / ((N : ℝ) + 1)) * z k) ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1))) = A
  have hfun (σ : PerceptronSpin N) := congrFun hA σ.1
  simp only [← add_assoc, add_right_comm _ _ (Real.log _), hfun]
  -- the last spins of the two replicas are independent of the old spins
  have h2 := integral_pi_count_tilted_decoupled_spin A (y + β) F Finset.univ
  have h0 := integral_pi_count_tilted_decoupled_spin A (y + β) F ∅
  simp only [Fin.prod_univ_two, Finset.prod_empty, mul_one, Finset.card_univ, Fintype.card_fin,
    Finset.card_empty, pow_zero, one_mul] at h2 h0
  simp only [add_assoc, ← mul_add, add_comm β]
  have h20 : _ - q * _ = _ := (congrArg₂ (fun a b => a - q * b) h2 h0).trans (sub_mul _ _ _).symm
  rw [← h20, ← integral_const_mul, ← integral_sub .of_finite .of_finite]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  ring_nf

/-- The second moment of `tanh` under `𝒩(0, v)`, in terms of a standard Gaussian. -/
theorem integral_tanh_sq_gaussianReal (v : ℝ≥0) :
    ∫ y, Real.tanh y ^ 2 ∂gaussianReal 0 v =
      ∫ z, Real.tanh (z * √(v : ℝ)) ^ 2 ∂gaussianReal 0 1 := by
  rw [gaussianReal_zero_eq_map_sqrt_mul, integral_map (by fun_prop)
    (by fun_prop : AEStronglyMeasurable (fun y : ℝ => Real.tanh y ^ 2) _)]
  simp only [mul_comm]

/-- **Lemma 5.2.1 at `t = 0` with an external field: the iterated integral over `b_N` and `y`
vanishes.** In the setting of `integral_pi_tilted_spinLaw_decoupled_endpoint`, let the external
field `b_N` of the last spin be `𝒩(0, v₂)` and `y ∼ 𝒩(0, v₁)` independent. If
`q = E tanh²(z √(v₁ + v₂))`, `z ∼ 𝒩(0, 1)`, then
`E_{b_N, y} ν₀((ε₁ε₂ - q) F(σ⁻)) = 0`, for every field energy `W`, old-spin energy `h` and
disorder `(g, a)`. The proof uses `y + b_N ∼ 𝒩(0, v₁ + v₂)`
(`gaussianReal_conv_gaussianReal`); the double integral cannot be split in `b_N` and `y`
separately. In the interpolating system, `v₁ = s r` and `v₂ = (1 - s) r`. -/
theorem integral_integral_pi_tilted_spinLaw_decoupled_endpoint_eq_zero {N M : ℕ}
    {W : (Fin M → ℝ) → ℝ} (hW : Measurable W) {B : ℝ} (hB : ∀ S, W S ≤ B)
    (h : (Fin N → ℤˣ) → ℝ) (v₁ v₂ : ℝ≥0) (q : ℝ)
    (hq : q = ∫ z, Real.tanh (z * √((v₁ + v₂ : ℝ≥0) : ℝ)) ^ 2 ∂gaussianReal 0 1)
    (g : Fin M → Fin N → ℝ) (a : Fin M → ℝ) (F : (Fin 2 → Fin N → ℤˣ) → ℝ) :
    ∫ β, ∫ y, ∫ x : Fin 2 → SmartPathState N M,
        ((((x 0).1.2 : ℤˣ) : ℝ) * (((x 1).1.2 : ℤˣ) : ℝ) - q) * F (fun l => (x l).1.1)
      ∂(Measure.pi fun _ : Fin 2 =>
        (((Measure.count : Measure (PerceptronSpin N)).withDensity fun σ =>
            ENNReal.ofReal (Real.exp (h σ.1 + ((σ.2 : ℤˣ) : ℝ) * β))).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (smartPathFieldEnergy W 0 ((g, a), y))) ∂gaussianReal 0 v₁ ∂gaussianReal 0 v₂ = 0 := by
  simp_rw [integral_pi_tilted_spinLaw_decoupled_endpoint hW hB h _ _ q g a F, integral_mul_const]
  have hconv : (gaussianReal 0 v₂).conv (gaussianReal 0 v₁) = gaussianReal 0 (v₁ + v₂) := by
    rw [gaussianReal_conv_gaussianReal, add_zero, add_comm]
  rw [integral_integral_tanh_sq_sub_eq_zero (gaussianReal 0 v₂) (gaussianReal 0 v₁) q, zero_mul]
  rw [hconv, hq, integral_tanh_sq_gaussianReal]

/-- **The endpoint `t = 0` of the interpolating system (Lemma 5.2.1 extended to (5.84)).**
For the external fields `b_i = √(1 - s) z'_i √r` of (5.87) (the first `N` ones are collected in the
spin energy `h`, `h σ = ∑_{i<N} σ_i b_i`, and are arbitrary), the last one `b_N = √(1 - s) z'_N √r`
with `z'_N ∼ 𝒩(0, 1)`, and the smart-path field `y ∼ 𝒩(0, s r)` of the last spin: if
`q = E tanh²(z √r)`, then `E_{z'_N, y} ν₀((ε₁ε₂ - q) F(σ⁻)) = 0` for every field energy `W`
(measurable, bounded above; for (5.87) the effective energy of `InterpMarginal`), every old-spin
energy `h` and every disorder `(g, a)`; hence also for every outer average over the remaining
disorder (`g`, `a`, `z`, `z'_{<N}`). Here `s ∈ [0, 1]` and `r ≥ 0`, so that
`s r + (1 - s) r = r`. -/
theorem integral_integral_pi_tilted_interpSpinLaw_endpoint_eq_zero {N M : ℕ}
    {W : (Fin M → ℝ) → ℝ} (hW : Measurable W) {B : ℝ} (hB : ∀ S, W S ≤ B)
    (h : (Fin N → ℤˣ) → ℝ) {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) {r : ℝ} (hr : 0 ≤ r) (q : ℝ)
    (hq : q = ∫ z, Real.tanh (z * √r) ^ 2 ∂gaussianReal 0 1)
    (g : Fin M → Fin N → ℝ) (a : Fin M → ℝ) (F : (Fin 2 → Fin N → ℤˣ) → ℝ) :
    ∫ z', ∫ y, ∫ x : Fin 2 → SmartPathState N M,
        ((((x 0).1.2 : ℤˣ) : ℝ) * (((x 1).1.2 : ℤˣ) : ℝ) - q) * F (fun l => (x l).1.1)
      ∂(Measure.pi fun _ : Fin 2 =>
        (((Measure.count : Measure (PerceptronSpin N)).withDensity fun σ =>
            ENNReal.ofReal (Real.exp (h σ.1 +
              ((σ.2 : ℤˣ) : ℝ) * Real.sqrt (1 - s) * z' * Real.sqrt r))).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (smartPathFieldEnergy W 0 ((g, a), y))) ∂gaussianReal 0 (s * r).toNNReal
        ∂gaussianReal 0 1 = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt (1 - s) * Real.sqrt r := ⟨_, rfl⟩
  have hcsq : c ^ 2 = (1 - s) * r := by
    rw [hc, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hr]
  have hβ : ∀ (σ : PerceptronSpin N) (z' : ℝ), ((σ.2 : ℤˣ) : ℝ) * Real.sqrt (1 - s) * z' *
      Real.sqrt r = ((σ.2 : ℤˣ) : ℝ) * (c * z') := fun σ z' => by rw [hc]; ring
  simp_rw [hβ, integral_pi_tilted_spinLaw_decoupled_endpoint hW hB h _ _ q g a F,
    integral_mul_const]
  have hmap : IsProbabilityMeasure ((gaussianReal 0 1).map (c * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hvar : (NNReal.mk (c ^ 2) (sq_nonneg c) * 1 + (s * r).toNNReal : ℝ≥0) = r.toNNReal := by
    ext
    simp only [mul_one, NNReal.coe_add, NNReal.coe_mk, Real.coe_toNNReal _ (mul_nonneg hs₀ hr),
      Real.coe_toNNReal _ hr, hcsq]
    ring
  have hconv : ((gaussianReal 0 1).map (c * ·)).conv (gaussianReal 0 (s * r).toNNReal) =
      gaussianReal 0 r.toNNReal := by
    rw [gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal, hvar]
    simp only [mul_zero, add_zero]
  have key := integral_integral_tanh_sq_sub_eq_zero ((gaussianReal 0 1).map (c * ·))
    (gaussianReal 0 (s * r).toNNReal) q (by
      rw [hconv, hq, integral_tanh_sq_gaussianReal, Real.coe_toNNReal _ hr])
  rw [integral_map (by fun_prop)
    (StronglyMeasurable.integral_prod_right'
      (f := fun p : ℝ × ℝ => Real.tanh (p.2 + p.1) ^ 2 - q)
      (Continuous.stronglyMeasurable (by fun_prop))).aestronglyMeasurable] at key
  rw [key, zero_mul]

end SpinGlasses
