/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeEndpoint
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.Pi
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.MulAddBound
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.OverlapVarianceEndpoints
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Iterated.IteratedBound
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.BoundedTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.ForMathlib.Probability.Distributions.Gaussian.ChangeOfVariables
import Statlib.ForMathlib.MeasureTheory.Measure.Prod
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathBounds
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDisorderDerivative
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivativeIntegrated

/-!
# Bridge between the interpolating system and the smart-path overlap inequality: averages

Talagrand, *Mean Field Models for Spin Glasses*, Section 5.5 (Theorem 5.5.8). The interpolating
system with external field `b_i = √(1-s) z'_i √r` is a smart-path Gibbs average whose spin law is
the external-field law `extSpin[N, b]`, whose energy is the effective energy
`interpEff[M, V, q, s, z]`, and whose parameters `(z, z')` are averaged out.

## Main declarations

* `SpinGlasses.extSpin_eq_withDensity`, `SpinGlasses.map_snoc_extSpin`: transport of the external
  spin law along `Fin.snoc` to the counting measure on `Fin (N + 1) → ℤˣ` with density
  `exp (∑ i, σ i * b i)`.
* `SpinGlasses.effectiveFieldEnergy_le`, `SpinGlasses.interpEff_le`: upper bounds for `V_eff`.
* `SpinGlasses.InterpBridgeNotation.𝔼ₑ⟨F⟩[τ; N, M, R, V, q, r, s, v, t]`: the quenched
  interpolating average `ν_{t,s}(F)` (scoped notation).
* `SpinGlasses.measurable_integral_pi_extSpin`, `SpinGlasses.isProbabilityMeasure_tilted_extSpin`,
  `SpinGlasses.integrable_integral_pi_extSpin`: measurability, normalisation and integrability.
* `SpinGlasses.extAvg_le_of_le`: pointwise bounds `F ≤ a G + c` pass through `𝔼ₑ`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal SpinGlasses.InterpTimeNotation

namespace SpinGlasses

/-- The external spin law `extSpin[N, b]` is the counting measure on `PerceptronSpin N` with
density `exp (∑_{i<N} σ_i b_i + ε b_N)`, the sum over the first `N` sites plus the last spin. -/
theorem extSpin_eq_withDensity {N : ℕ} (b : Fin (N + 1) → ℝ) :
    extSpin[N, b] = (Measure.count : Measure (PerceptronSpin N)).withDensity fun σ =>
      ENNReal.ofReal (Real.exp ((∑ i : Fin N, ((σ.1 i : ℤ) : ℝ) * b i.castSucc) +
        ((σ.2 : ℤ) : ℝ) * b (Fin.last N))) := by
  congr 1
  funext σ
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

/-- **Transport of the external spin law along `Fin.snoc`.** Under the identification
`PerceptronSpin N ≃ (Fin (N + 1) → ℤˣ)` by `Fin.snoc`, `extSpin[N, b]` becomes the counting measure
on `Fin (N + 1) → ℤˣ` with density `exp (∑_{i : Fin (N+1)} σ_i b_i)`. -/
theorem map_snoc_extSpin {N : ℕ} (b : Fin (N + 1) → ℝ) :
    (extSpin[N, b]).map (fun σ : PerceptronSpin N =>
      (Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) σ.1 σ.2 : Fin (N + 1) → ℤˣ)) =
      (Measure.count : Measure (Fin (N + 1) → ℤˣ)).withDensity fun τ =>
        ENNReal.ofReal (Real.exp (∑ i, ((τ i : ℤ) : ℝ) * b i)) := by
  let e : PerceptronSpin N ≃ᵐ (Fin (N + 1) → ℤˣ) := (MeasurableEquiv.finSuccProd ℤˣ N).symm
  have he (σ : PerceptronSpin N) : e σ = Fin.snoc σ.1 σ.2 :=
    MeasurableEquiv.finSuccProd_symm_apply N σ
  have hf : Measurable fun σ : PerceptronSpin N => ENNReal.ofReal (Real.exp (∑ i : Fin (N + 1),
      (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst σ) (Prod.snd σ) i : ℤˣ) : ℤ) : ℝ) *
        b i)) := measurable_of_countable _
  have h1 : (fun σ : PerceptronSpin N =>
      (Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) σ.1 σ.2 : Fin (N + 1) → ℤˣ)) = e :=
    funext fun σ => (he σ).symm
  rw [h1]
  have h2 := map_equiv_withDensity (μ := (Measure.count : Measure (PerceptronSpin N))) (e := e) hf
  have hmp : MeasurePreserving e (Measure.count : Measure (PerceptronSpin N)) Measure.count :=
    e.toEquiv.measurePreserving_count
  rw [h2, hmp.map_eq]
  congr 1
  funext τ
  have hs : (Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (e.symm τ).1 (e.symm τ).2 :
      Fin (N + 1) → ℤˣ) = τ := by
    rw [← he]; exact e.apply_symm_apply τ
  simp only [Function.comp, hs]


/-- **The effective energy is bounded above by the bound on `V`**, for any measurable shift `Θ`
and probability law `ν`. -/
theorem effectiveFieldEnergy_le {M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) {c : Fin M → ℝ} {Θ : Ξ → Fin M → ℝ}
    (hΘ : Measurable Θ) (ν : Measure Ξ) [IsProbabilityMeasure ν] (S : Fin M → ℝ) :
    effectiveFieldEnergy V c Θ ν S ≤ B := by
  have hm : AEMeasurable (fun b => V fun j => c j * S j + Θ b j) ν :=
    (hV.comp (measurable_affineField_right hΘ S)).aemeasurable
  have hb : ∀ᵐ b ∂ν, (V fun j => c j * S j + Θ b j) ≤ B := ae_of_all _ fun _ => hB _
  have hpos := integral_exp_pos_of_ae_le hm hb
  have hint := integrable_exp_of_ae_le hm hb
  refine (Real.log_le_iff_le_exp hpos).2 ?_
  calc ∫ b, Real.exp (V fun j => c j * S j + Θ b j) ∂ν ≤ ∫ _b, Real.exp B ∂ν :=
      integral_mono hint (integrable_const _) fun b => Real.exp_le_exp.2 (hB _)
    _ = Real.exp B := by simp

/-- The effective energy `interpEff[M, V, q, s, z]` is bounded above by any upper bound of `V`. -/
theorem interpEff_le {M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {B : ℝ}
    (hB : ∀ S, V S ≤ B) (q s : ℝ) (z S : Fin M → ℝ) : interpEff[M, V, q, s, z] S ≤ B :=
  effectiveFieldEnergy_le hV hB (measurable_interpShift q s z) _ S


namespace InterpBridgeNotation

/-- `𝔼ₑ⟨F⟩[τ; N, M, R, V, q, r, s, v, t]` is the replica average `ν_{t,s}(F)` of the interpolating
system along the smart path: the smart-path Gibbs law of the effective energy `V_eff`
(`interpEff[M, V, q, s, z]`) with the external spin law `extSpin[N, b]`, `b_i = √(1-s) z'_i √r`,
averaged over the smart-path disorder `(g, a, y)` with `y ∼ 𝒩(0, v)` and over `(z, z')` standard
Gaussian. The identifier `τ` is the state of the `R` replicas in `F`. -/
scoped macro "𝔼ₑ⟨" F:term "⟩[" τ:ident "; " N:term ", " M:term ", " R:term ", " V:term ", "
    q:term ", " r:term ", " s:term ", " v:term ", " t:term "]" : term =>
  `(∫ p : (Fin $M → ℝ) × (Fin ($N + 1) → ℝ), ∫ ω, ∫ $τ:ident : $R → SmartPathState $N $M, $F
      ∂(Measure.pi fun _ : $R => (smartBase[extSpin[$N,
        fun i => Real.sqrt (1 - $s) * p.2 i * Real.sqrt $r], $M]).tilted
        (smartPathFieldEnergy interpEff[$M, $V, $q, $s, p.1] $t ω))
      ∂smartPathDisorder (Measure.pi fun _ : Fin $M => Measure.pi fun _ : Fin $N =>
        gaussianReal 0 1) $v
    ∂((Measure.pi fun _ : Fin $M => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin ($N + 1) => gaussianReal 0 1)))

end InterpBridgeNotation

open scoped InterpBridgeNotation

/-- **Joint measurability of the quenched average in the parameters and the disorder.** -/
theorem measurable_integral_pi_extSpin {N M : ℕ} {R : Type*} [Fintype R] {Ω' : Type*}
    [MeasurableSpace Ω'] {z : Ω' → Fin M → ℝ} (hz : Measurable z) {b : Ω' → Fin (N + 1) → ℝ}
    (hb : Measurable b) {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) (s q t : ℝ)
    (f : (R → PerceptronSpin N) → ℝ) :
    Measurable fun a : Ω' × SmartPathDisorder N M => ∫ x : R → SmartPathState N M,
      f (fun r => (x r).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b a.1], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, z a.1] t a.2)) := by
  have hF : Measurable fun x : R → SmartPathState N M => f (fun r => (x r).1) :=
    measurable_spin_only f
  have hEn := measurable_smartPathFieldEnergy_interpEff (N := N) hz hV s q t
  have hE := (measurable_extField (M := M) (hb.comp measurable_fst)).add hEn
  have hm := measurable_integral_pi_tilted
    (μ := (Measure.count : Measure (PerceptronSpin N)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)) (ι := R)
    (E := fun (a : Ω' × SmartPathDisorder N M) (x : SmartPathState N M) =>
      (∑ i : Fin (N + 1), (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst (Prod.fst x))
        (Prod.snd (Prod.fst x)) i : ℤˣ) : ℤ) : ℝ) * b a.1 i) +
        smartPathFieldEnergy interpEff[M, V, q, s, z a.1] t a.2 x) hE
    (G := fun _ σ => f (fun r => (σ r).1))
    (hF.comp (measurable_pi_iff.2 fun r => (measurable_pi_apply r).comp measurable_snd))
  convert hm using 1
  funext a
  simp only [tilted_smartBase_extSpin (b a.1)]


/-- The Gibbs law of the interpolating system along the smart path, with the external spin law,
is a probability measure. -/
theorem isProbabilityMeasure_tilted_extSpin {N M : ℕ} {V : (Fin M → ℝ) → ℝ} (hV : Measurable V)
    {B : ℝ} (hB : ∀ S, V S ≤ B) (b : Fin (N + 1) → ℝ) (q s t : ℝ) (z : Fin M → ℝ)
    (ω : SmartPathDisorder N M) :
    IsProbabilityMeasure ((smartBase[extSpin[N, b], M]).tilted
      (smartPathFieldEnergy interpEff[M, V, q, s, z] t ω)) :=
  isProbabilityMeasure_tilted_smartPathFieldEnergy
    ((measurable_interpEff hV q s).comp (measurable_const.prodMk measurable_id))
    (interpEff_le hV hB q s z) ω t

/-- The quenched average over the smart-path disorder, for fixed parameters `(z, b)`, is an
integrable function of the disorder (it is measurable and bounded by the supremum of the
observable). -/
theorem integrable_integral_pi_extSpin {N M : ℕ} {R : Type*} [Fintype R] {Ω' : Type*}
    [MeasurableSpace Ω'] {z : Ω' → Fin M → ℝ} (hz : Measurable z) {b : Ω' → Fin (N + 1) → ℝ}
    (hb : Measurable b) {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {B : ℝ}
    (hB : ∀ S, V S ≤ B) (s q t : ℝ) (f : (R → PerceptronSpin N) → ℝ) (a : Ω') {P : Measure
      (SmartPathDisorder N M)} [IsFiniteMeasure P] :
    Integrable (fun ω => ∫ x : R → SmartPathState N M, f (fun i => (x i).1)
      ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b a], M]).tilted
        (smartPathFieldEnergy interpEff[M, V, q, s, z a] t ω))) P := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |f x|
  refine Integrable.of_bound
    ((measurable_integral_pi_extSpin hz hb hV s q t f).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable |C|
      (ae_of_all _ fun ω => ?_)
  have := isProbabilityMeasure_tilted_extSpin hV hB (b a) q s t (z a) ω
  rw [Real.norm_eq_abs]
  exact abs_integral_le_of_forall_abs_le _ fun σ => (hC _).trans (le_abs_self _)

/-- **Affine comparison for the interpolating average.** If `F ≤ a G + c` pointwise on spin
configurations, then `ν_{t,s}(F) ≤ a ν_{t,s}(G) + c` for the quenched interpolating average `𝔼ₑ`
(for `V` measurable and bounded above). -/
theorem extAvg_le_of_le {N M : ℕ} {R : Type*} [Fintype R] {V : (Fin M → ℝ) → ℝ}
    (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (q r s : ℝ) (v : ℝ≥0) (t : ℝ)
    (F G : (R → PerceptronSpin N) → ℝ) {a c : ℝ} (h : ∀ σ, F σ ≤ a * G σ + c) :
    𝔼ₑ⟨F (fun i => (τ i).1)⟩[τ; N, M, R, V, q, r, s, v, t] ≤
      a * 𝔼ₑ⟨G (fun i => (τ i).1)⟩[τ; N, M, R, V, q, r, s, v, t] + c := by
  have hz : Measurable (Prod.fst : (Fin M → ℝ) × (Fin (N + 1) → ℝ) → Fin M → ℝ) := measurable_fst
  have hb : Measurable fun (p : (Fin M → ℝ) × (Fin (N + 1) → ℝ)) (i : Fin (N + 1)) =>
      Real.sqrt (1 - s) * p.2 i * Real.sqrt r :=
    measurable_pi_iff.2 fun i =>
      (((measurable_pi_apply i).comp measurable_snd).const_mul _).mul_const _
  have hpt : ∀ (p : (Fin M → ℝ) × (Fin (N + 1) → ℝ)) (ω : SmartPathDisorder N M),
      (∫ x : R → SmartPathState N M, F (fun i => (x i).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N,
          fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, p.1] t ω))) ≤
      a * (∫ x : R → SmartPathState N M, G (fun i => (x i).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N,
          fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, p.1] t ω))) + c := fun p ω => by
    have := isProbabilityMeasure_tilted_extSpin hV hB
      (fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r) q s t p.1 ω
    have hGi := integrable_spin_pi_smartPathFieldEnergy (R := R)
      (smartPathFieldEnergy interpEff[M, V, q, s, p.1] t ω)
      (smartBase[extSpin[N, fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r], M]) G
    exact integral_le_mul_integral_add (integrable_spin_pi_smartPathFieldEnergy (R := R)
      (smartPathFieldEnergy interpEff[M, V, q, s, p.1] t ω)
      (smartBase[extSpin[N, fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r], M]) F) hGi
      (fun x => h _)
  have hint : ∀ (f : (R → PerceptronSpin N) → ℝ) (p : (Fin M → ℝ) × (Fin (N + 1) → ℝ)),
      Integrable (fun ω => ∫ x : R → SmartPathState N M, f (fun i => (x i).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N,
          fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, p.1] t ω)))
        (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v) := fun f p =>
    integrable_integral_pi_extSpin hz hb hV hB s q t f p
  have hω : ∀ p : (Fin M → ℝ) × (Fin (N + 1) → ℝ),
      (∫ ω, ∫ x : R → SmartPathState N M, F (fun i => (x i).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N,
          fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, p.1] t ω))
        ∂smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v) ≤
      a * (∫ ω, ∫ x : R → SmartPathState N M, G (fun i => (x i).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N,
          fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, p.1] t ω))
        ∂smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v) + c := fun p => by
    exact integral_le_mul_integral_add (hint F p) (hint G p) (fun ω => hpt p ω)
  have hP := fun f => integrable_integral_integral_pi_interpEffective
    (P := (Measure.pi fun _ : Fin M => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) (R := R) hz hb hV s q t v
    (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) f
  exact integral_le_mul_integral_add (hP F) (hP G) hω

end SpinGlasses
