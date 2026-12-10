/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ProductTiltedMarginal
public import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
public import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensityTilted
public import LeanMachineLearning.SpinGlasses.Talagrand.CavityMethod.SKCavityDecoupled
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathModel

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
* `integral_integral_tanh_sq_sub_eq_zero`: `∫∫ (tanh²(y + b) - q) = 0` for independent laws of `b`
  and `y` with `∫ tanh² d(μ ∗ ν) = q`;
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
  -- absorb the external field into the energy
  have hH : Measurable fun x : SmartPathState N M => h x.1.1 + ((x.1.2 : ℤˣ) : ℝ) * β :=
    (measurable_of_countable (fun σ : PerceptronSpin N => h σ.1 + ((σ.2 : ℤˣ) : ℝ) * β)).comp
      measurable_fst
  have hbase : (((Measure.count : Measure (PerceptronSpin N)).withDensity fun σ =>
            ENNReal.ofReal (Real.exp (h σ.1 + ((σ.2 : ℤˣ) : ℝ) * β))).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (smartPathFieldEnergy W 0 ((g, a), y)) =
      (smartPathBase N M).tilted fun x : SmartPathState N M =>
        (h x.1.1 + ((x.1.2 : ℤˣ) : ℝ) * β) + smartPathFieldEnergy W 0 ((g, a), y) x := by
    rw [prod_withDensity_left (measurable_of_countable _)]
    exact Measure.tilted_withDensity_exp (smartPathBase N M) hH
      (measurable_smartPathFieldEnergy_slice hW 0 _)
  simp_rw [hbase]
  -- integrate out the auxiliary Gaussian coordinates
  obtain ⟨A, hA⟩ : ∃ A : (Fin N → ℤˣ) → ℝ, A = fun σ => h σ +
      Real.log (∫ z, Real.exp (W fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ *
        (∑ i, g k i * ((σ i : ℤˣ) : ℝ)) + Real.sqrt (1 / ((N : ℝ) + 1)) * z k)
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : (Fin 2 → PerceptronSpin N) → ℝ, G = fun σ =>
      ((((σ 0).2 : ℤˣ) : ℝ) * (((σ 1).2 : ℤˣ) : ℝ) - q) * F (fun l => (σ l).1) :=
    ⟨_, rfl⟩
  have hE : (fun x : SmartPathState N M => (h x.1.1 + ((x.1.2 : ℤˣ) : ℝ) * β) +
      smartPathFieldEnergy W 0 ((g, a), y) x) = fun p : PerceptronSpin N × (Fin M → ℝ) =>
      (h p.1.1 + ((p.1.2 : ℤˣ) : ℝ) * (y + β)) +
        W fun k => smartPathFieldNoAux 0 ((g, a), y) (p.1, 0) k +
          Real.sqrt ((1 - 0) / ((N : ℝ) + 1)) * p.2 k := by
    funext p
    simp only [smartPathFieldEnergy_eq, smartPathField_eq, smartPathFieldNoAux_eq, sub_zero,
      Real.sqrt_one, mul_one]
    ring
  rw [hE]
  have hstep := integral_pi_tilted_prod_add (A := PerceptronSpin N) (R := Fin 2)
    (Measure.count : Measure (PerceptronSpin N)) (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (D := fun σ => h σ.1 + ((σ.2 : ℤˣ) : ℝ) * (y + β)) (measurable_of_countable _)
    (M := ∑ τ : PerceptronSpin N, |h τ.1 + ((τ.2 : ℤˣ) : ℝ) * (y + β)|)
    (fun σ => (le_abs_self _).trans (Finset.single_le_sum
      (f := fun τ : PerceptronSpin N => |h τ.1 + ((τ.2 : ℤˣ) : ℝ) * (y + β)|)
      (fun τ _ => abs_nonneg _) (Finset.mem_univ σ)))
    (W := fun σ z => W fun k => smartPathFieldNoAux 0 ((g, a), y) (σ, 0) k +
      Real.sqrt ((1 - 0) / ((N : ℝ) + 1)) * z k)
    (measurable_from_prod_countable_right fun σ => hW.comp (by fun_prop)) (C := B)
    (fun _ _ => hB _) (f := G) (measurable_of_countable G).aestronglyMeasurable
  have hfun : (fun σ : PerceptronSpin N => (h σ.1 + ((σ.2 : ℤˣ) : ℝ) * (y + β)) +
      Real.log (∫ z, Real.exp (W fun k => smartPathFieldNoAux 0 ((g, a), y) (σ, 0) k +
        Real.sqrt ((1 - 0) / ((N : ℝ) + 1)) * z k)
        ∂(Measure.pi fun _ : Fin M => gaussianReal 0 1))) =
      fun x : PerceptronSpin N => A x.1 + ((x.2 : ℤˣ) : ℝ) * (y + β) := by
    funext σ
    simp only [hA, smartPathFieldNoAux_eq, zero_div, Real.sqrt_zero, zero_mul, add_zero, sub_zero,
      one_div]
    ring
  rw [hfun] at hstep
  have hlhs : (∫ x : Fin 2 → SmartPathState N M,
        ((((x 0).1.2 : ℤˣ) : ℝ) * (((x 1).1.2 : ℤˣ) : ℝ) - q) * F (fun l => (x l).1.1)
      ∂(Measure.pi fun _ : Fin 2 => (smartPathBase N M).tilted fun p : SmartPathState N M =>
        (h p.1.1 + ((p.1.2 : ℤˣ) : ℝ) * (y + β)) +
          W fun k => smartPathFieldNoAux 0 ((g, a), y) (p.1, 0) k +
            Real.sqrt ((1 - 0) / ((N : ℝ) + 1)) * p.2 k)) =
      ∫ σ : Fin 2 → PerceptronSpin N, G σ ∂(Measure.pi fun _ : Fin 2 =>
        (Measure.count : Measure (PerceptronSpin N)).tilted
          fun x : PerceptronSpin N => A x.1 + ((x.2 : ℤˣ) : ℝ) * (y + β)) := by
    rw [← hstep]
    subst hG
    rfl
  rw [hlhs]
  have hG' : G = fun σ => (F (fun l => (σ l).1) * ∏ r ∈ (Finset.univ : Finset (Fin 2)),
        (((σ r).2 : ℤˣ) : ℝ)) - q * (F (fun l => (σ l).1) * ∏ r ∈ (∅ : Finset (Fin 2)),
        (((σ r).2 : ℤˣ) : ℝ)) := by
    funext σ
    simp only [hG, Fin.prod_univ_two, Finset.prod_empty, mul_one]
    ring
  rw [hG', integral_sub (Integrable.of_finite) ((Integrable.of_finite).const_mul q),
    integral_const_mul,
    integral_pi_count_tilted_decoupled_spin (n := 2) (fun x => A x) (y + β) F Finset.univ,
    integral_pi_count_tilted_decoupled_spin (n := 2) (fun x => A x) (y + β) F ∅]
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_empty, pow_zero, one_mul, hA]
  ring

/-- **The Gaussian-field average of `tanh²(y + b) - q` vanishes.** For independent probability
laws `μ` of `b` and `ν` of `y` such that `E tanh²(y + b) = q`, i.e. `∫ tanh² d(μ ∗ ν) = q`, the
iterated integral of `tanh²(y + b) - q` is zero. -/
theorem integral_integral_tanh_sq_sub_eq_zero (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (q : ℝ) (hq : ∫ u, Real.tanh u ^ 2 ∂(μ ∗ ν) = q) :
    ∫ β, ∫ y, (Real.tanh (y + β) ^ 2 - q) ∂ν ∂μ = 0 := by
  have hint₂ : Integrable (fun u : ℝ => Real.tanh u ^ 2) (μ ∗ ν) :=
    Integrable.of_bound (C := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (Real.tanh_sq_lt_one u).le)
  have hint : Integrable (fun u : ℝ => Real.tanh u ^ 2 - q) (μ ∗ ν) :=
    hint₂.sub (integrable_const q)
  simp_rw [add_comm _ (_ : ℝ)]
  rw [← integral_conv hint, integral_sub hint₂ (integrable_const q), hq]
  simp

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
  rw [integral_integral_tanh_sq_sub_eq_zero (gaussianReal 0 v₂) (gaussianReal 0 v₁) q, zero_mul]
  rw [gaussianReal_conv_gaussianReal, add_zero, hq, gaussianReal_zero_eq_map_sqrt_mul,
    integral_map (by fun_prop)
      (by fun_prop : AEStronglyMeasurable (fun y : ℝ => Real.tanh y ^ 2) _)]
  simp only [add_comm v₂, mul_comm]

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
  have key := integral_integral_tanh_sq_sub_eq_zero ((gaussianReal 0 1).map (c * ·))
    (gaussianReal 0 (s * r).toNNReal) q (by
      rw [gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal, mul_zero, add_zero, hvar,
        hq, gaussianReal_zero_eq_map_sqrt_mul, integral_map (by fun_prop)
          (by fun_prop : AEStronglyMeasurable (fun y : ℝ => Real.tanh y ^ 2) _)]
      simp only [mul_comm, Real.coe_toNNReal _ hr])
  rw [integral_map (by fun_prop)
    (StronglyMeasurable.integral_prod_right'
      (f := fun p : ℝ × ℝ => Real.tanh (p.2 + p.1) ^ 2 - q)
      (Continuous.stronglyMeasurable (by fun_prop))).aestronglyMeasurable] at key
  rw [key, zero_mul]

end SpinGlasses
