/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSnoc
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaProduct
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaTransport
import LeanMachineLearning.SpinGlasses.Talagrand.FieldInterpolation.InterpolatingPressureDerivative
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityBgNotation
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import TauCeti.MeasureTheory.Measure.Count.Basic
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensityTilted
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.GaussianFieldSplit

/-!
# The extended cavity at the end of the smart path is the interpolating system

Talagrand, *Spin Glasses* Vol. I, Section 5.5, (5.86)--(5.87); used for Exercise 5.5.9. At
smart-path time `t = 1`, with the background angle `φ` (`cos φ = √s`, `sin φ = √(1 - s)`) on every
constraint (so that the set `J` of removed constraints plays no role) and the external spin law
`extSpin[N, b(z')]`, `b_i = √(1-s) z'_i √r`, the extended
cavity of `cavityFieldEnergyBg` is the interpolating system of `interpEnergy` with `N + 1` spins:
the last spin `ε` is the spin `N`, the last-column Gaussians `a_k` of the smart path are the last
column of the Gaussian matrix, the auxiliary Gaussians of the smart path and the variable `y` do
not enter, and the external field moves from the spin law into the energy.  This is the field
version of `integral_integral_integral_pi_interpEffective_one_eq`, which identifies only the spin
marginals; here the observable may depend on the fields `S_{k,s}` of every replica.

## Main declarations

* `SpinGlasses.cavityFieldVecBg_one_eq_interpField`: the field identity at `t = 1`;
* `SpinGlasses.integrable_and_integral_cavityBg_one_eq_interp`: the replica averages agree for every
  bounded measurable observable of the spins and the fields of the replicas.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal SpinGlasses.FieldEnergyNotation SpinGlasses.InterpTimeNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- The Gaussian matrix with the columns `g` and the last column `a`. -/
local notation "snocCols[" g ", " a "]" =>
  fun k : Fin M => Fin.snoc (α := fun _ : Fin (N + 1) => ℝ) (g k) (a k)

/-- The spins `(σ_{<N}, σ_N)` of the smart path as `N + 1` spins. -/
local notation "snocSpin[" x "]" =>
  Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst x) (Prod.snd x)

/-- **The field identity at `t = 1`.** For `cos φ = √s` and `sin φ = √(1 - s)`, the field of the
extended cavity at the end of the smart path is the interpolated field `S_{k,s}` of the
`(N + 1)`-spin system whose Gaussian matrix has the columns `g` and the last column `a`; the
auxiliary Gaussian of the smart path and the variable `y` do not enter. -/
theorem cavityFieldVecBg_one_eq_interpField (J : Finset (Fin M)) (q s φ : ℝ) (hc : Real.cos φ = √s)
    (hs : Real.sin φ = √(1 - s)) (g : Fin M → Fin N → ℝ) (a : Fin M → ℝ) (y : ℝ)
    (z : Fin M → ℝ) (z' : Fin (N + 1) → ℝ) (x : SmartPathState N M × (Fin M → ℝ)) :
    cavityFieldVecBg J 1 q φ φ ((g, a), y) z x =
      interpField N M q s ((snocCols[g, a], z), z') (snocSpin[x.1.1], x.2) := by
  funext k
  have hsum := normalized_constraint_field_snoc x.1.1.1 x.1.1.2 (Fin.snoc (g k) (a k))
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
  simp only [cavityFieldVecBg_def, smartPathField_eq, smartPathFieldNoAux_eq, interpField_def,
    ite_self, hc, hs, sub_self, zero_div, Real.sqrt_zero, zero_mul,
    add_zero]
  rw [hsum]
  have h1 : Real.sqrt (1 / ((N : ℝ) + 1)) = (Real.sqrt (N + 1 : ℕ))⁻¹ := by
    rw [one_div, Real.sqrt_inv]; push_cast; ring
  rw [h1]

/-- **The energy identity at `t = 1`.** The external field of the spin law `extSpin[N, b(z')]` plus
the energy of the extended cavity at the end of the smart path is the interpolating energy. -/
theorem extField_add_cavityFieldEnergyBg_one_eq_interpEnergy (V : (Fin M → ℝ) → ℝ)
    (J : Finset (Fin M)) (q r s φ : ℝ) (hc : Real.cos φ = √s) (hs : Real.sin φ = √(1 - s))
    (g : Fin M → Fin N → ℝ)
    (a : Fin M → ℝ) (y : ℝ) (z : Fin M → ℝ) (z' : Fin (N + 1) → ℝ)
    (x : SmartPathState N M × (Fin M → ℝ)) :
    (∑ i, ((snocSpin[x.1.1] i : ℤˣ) : ℝ) * (Real.sqrt (1 - s) * z' i * Real.sqrt r)) +
        cavityFieldEnergyBg V J 1 q φ φ ((g, a), y) z x =
      interpEnergy N M V q r s ((snocCols[g, a], z), z') (snocSpin[x.1.1], x.2) := by
  rw [cavityFieldEnergyBg_def, cavityFieldVecBg_one_eq_interpField J q s φ hc hs g a y z z' x,
    interpEnergy_def]
  simp only [sub_self, Real.sqrt_zero, mul_zero, zero_mul, zero_add, mul_assoc]
  ring

/-- The base law of the extended cavity with the counting spin law is carried to the base law of
the interpolating system by forgetting the auxiliary Gaussians and gluing the last spin. -/
theorem map_count_prod_prod_snocSpin :
    (((Measure.count : Measure (PerceptronSpin N)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).map
      (fun x : SmartPathState N M × (Fin M → ℝ) => ((snocSpin[x.1.1], x.2) : InterpState N M)) =
      interpBase N M := by
  let e : PerceptronSpin N ≃ (Fin (N + 1) → ℤˣ) :=
    (MeasurableEquiv.finSuccProd ℤˣ N).symm.toEquiv
  have he (σ : PerceptronSpin N) : e σ = Fin.snoc σ.1 σ.2 :=
    MeasurableEquiv.finSuccProd_symm_apply N σ
  have hfst : ((Measure.count : Measure (PerceptronSpin N)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).map Prod.fst = Measure.count := by
    rw [Measure.map_fst_prod]; simp
  have hcount := e.measurePreserving_count.map_eq
  have hcomp : (fun x : SmartPathState N M × (Fin M → ℝ) =>
      ((snocSpin[x.1.1], x.2) : InterpState N M)) =
      Prod.map (e ∘ Prod.fst) id := by
    funext x
    exact Prod.ext (he x.1.1).symm rfl
  have hspin : ((Measure.count : Measure (PerceptronSpin N)).prod
      (Measure.pi fun _ : Fin M => gaussianReal 0 1)).map (e ∘ Prod.fst) = Measure.count := by
    rw [← Measure.map_map (measurable_of_countable e) measurable_fst, hfst, hcount]
  rw [hcomp, ← Measure.map_prod_map _ _ ((measurable_of_countable e).comp measurable_fst)
    measurable_id, Measure.map_id, hspin]
  exact (interpBase_def N M).symm

/-- **The external spin law of the extended cavity moves into the energy.** The Gibbs law of `E` on
the extended base law with the spin law `extSpin[N, b]` is the Gibbs law of
`∑_i σ_i b_i + E` on the extended base law with the counting spin law. -/
theorem tilted_smartBase_extSpin_prod (b : Fin (N + 1) → ℝ)
    {E : SmartPathState N M × (Fin M → ℝ) → ℝ} :
    ((smartBase[extSpin[N, b], M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted E =
      (((Measure.count : Measure (PerceptronSpin N)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        fun x => (∑ i, ((snocSpin[x.1.1] i : ℤˣ) : ℝ) * b i) + E x := by
  have hf : Measurable fun σ : PerceptronSpin N => ENNReal.ofReal (Real.exp (∑ i : Fin (N + 1),
      (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst σ) (Prod.snd σ) i : ℤˣ) : ℤ) : ℝ) *
        b i)) := measurable_of_countable _
  have hh : Measurable fun x : SmartPathState N M × (Fin M → ℝ) =>
      ∑ i, ((snocSpin[x.1.1] i : ℤˣ) : ℝ) * b i :=
    (measurable_of_countable (fun σ : PerceptronSpin N => ∑ i : Fin (N + 1),
      (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst σ) (Prod.snd σ) i : ℤˣ) : ℤ) : ℝ) *
        b i)).comp (measurable_fst.comp measurable_fst)
  have hf2 : Measurable fun z : PerceptronSpin N × (Fin M → ℝ) => ENNReal.ofReal (Real.exp
      (∑ i : Fin (N + 1), (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) z.1.1 z.1.2 i : ℤˣ) :
        ℤ) : ℝ) * b i)) := hf.comp measurable_fst
  rw [prod_withDensity_left hf, prod_withDensity_left hf2]
  exact Measure.tilted_withDensity_exp _ hh

/-- **The disorder of the extended cavity is carried to the disorder of the interpolating
system.** Forgetting `y` and gluing the last column `a` to the old columns `g` carries the law of
`(z', ((g, a), y), z)` to the law of `((g', z), z')`. -/
theorem measurePreserving_snocCols_interpDisorder (v : ℝ≥0) :
    MeasurePreserving (fun w : (Fin (N + 1) → ℝ) × (SmartPathDisorder N M × (Fin M → ℝ)) =>
      (((snocCols[w.2.1.1.1, w.2.1.1.2], w.2.2), w.1) : InterpDisorder N M))
      ((Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1).prod
        ((smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)))
      (interpDisorderLaw N M) := by
  let E := (MeasurableEquiv.piCongrRight fun _ : Fin M => MeasurableEquiv.finSuccProd ℝ N).trans
    (MeasurableEquiv.arrowProdEquivProdArrow (Fin N → ℝ) ℝ (Fin M))
  have hE := measurePreserving_pi_finSuccProd (fun _ : Fin M => gaussianReal 0 1) N
  have hEapp (h : Fin M → Fin (N + 1) → ℝ) :
      E h = (fun k j => h k j.castSucc, fun k => h k (Fin.last N)) := by
    refine Prod.ext (funext fun k => funext fun j => ?_) (funext fun k => ?_)
    · exact congrFun (congrArg Prod.fst (MeasurableEquiv.finSuccProd_apply N (h k))) j
    · exact congrArg Prod.snd (MeasurableEquiv.finSuccProd_apply N (h k))
  have hEsymm (g : Fin M → Fin N → ℝ) (a : Fin M → ℝ) : E.symm (g, a) = snocCols[g, a] := by
    rw [MeasurableEquiv.symm_apply_eq, hEapp]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have h1 := Measure.measurePreserving_swap
    (μ := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)
    (ν := (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
      gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
  have h2 := ((measurePreserving_fst (μ := (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
      gaussianReal 0 1).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (ν := gaussianReal 0 v)).prod (MeasurePreserving.id
        (Measure.pi fun _ : Fin M => gaussianReal 0 1))).prod
    (MeasurePreserving.id (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
  have h3 := (hE.symm.prod (MeasurePreserving.id
      (Measure.pi fun _ : Fin M => gaussianReal 0 1))).prod
    (MeasurePreserving.id (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1))
  have h := (h3.comp h2).comp h1
  rw [interpDisorderLaw_def]
  convert h using 1
  funext w
  exact Prod.ext (Prod.ext (hEsymm w.2.1.1.1 w.2.1.1.2).symm rfl) rfl

/-- **The extended cavity at `t = 1` is the interpolating system, for observables of the spins
and the fields.** Let `cos φ = √s`, `sin φ = √(1 - s)` and `V` measurable. For every bounded
measurable observable `G` of the spins and the field vectors of `R` replicas, the average over the
external-field Gaussians `z'` of the extended-cavity average at `t = 1` (no removed constraint,
background angle `φ`, spin law `extSpin[N, b(z')]`, `b_i = √(1-s) z'_i √r`) is the interpolating
average `ν_s` of the Gibbs law of `interpEnergy`; the extended-cavity average is moreover an
integrable function of `z'`. -/
theorem integrable_and_integral_cavityBg_one_eq_interp {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) (J : Finset (Fin M)) (q r s φ : ℝ)
    (hc : Real.cos φ = √s)
    (hs : Real.sin φ = √(1 - s)) (v : ℝ≥0)
    {G : (R → (Fin (N + 1) → ℤˣ) × (Fin M → ℝ)) → ℝ} (hG : Measurable G) {C : ℝ}
    (hGC : ∀ x, |G x| ≤ C) :
    Integrable (fun z' : Fin (N + 1) → ℝ => 𝔼νBg⟨G (fun l => (snocSpin[(σ l).1.1],
        cavityFieldVecBg J 1 q φ φ p.1 p.2 (σ l)))⟩[p, σ;
        extSpin[N, fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r], R, V, J, 1, q, φ, φ,
        (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)])
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) ∧
    ∫ z' : Fin (N + 1) → ℝ, 𝔼νBg⟨G (fun l => (snocSpin[(σ l).1.1],
        cavityFieldVecBg J 1 q φ φ p.1 p.2 (σ l)))⟩[p, σ;
        extSpin[N, fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r], R, V, J, 1, q, φ, φ,
        (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]
      ∂(Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) =
    ∫ ω, ∫ τ : R → InterpState N M, G (fun l => ((τ l).1, interpField N M q s ω (τ l)))
      ∂(Measure.pi fun _ : R => (interpBase N M).tilted (interpEnergy N M V q r s ω))
      ∂interpDisorderLaw N M := by
  have hTξ : MeasurePreserving (fun x : SmartPathState N M × (Fin M → ℝ) =>
      ((snocSpin[x.1.1], x.2) : InterpState N M))
      (((Measure.count : Measure (PerceptronSpin N)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) (interpBase N M) :=
    ⟨((measurable_of_countable fun σ : PerceptronSpin N =>
      Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) σ.1 σ.2).comp
      (measurable_fst.comp measurable_fst)).prodMk measurable_snd, map_count_prod_prod_snocSpin⟩
  have hh : Measurable fun p : InterpDisorder N M × (R → InterpState N M) =>
      G fun l => ((p.2 l).1, interpField N M q s p.1 (p.2 l)) :=
    hG.comp (measurable_pi_iff.2 fun l =>
      (measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd)).prodMk
        (measurable_pi_iff.2 fun k => (measurable_interpField_uncurry N M q s k).comp
          (f := fun p : InterpDisorder N M × (R → InterpState N M) => (p.1, p.2 l))
          (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd))))
  have h := integrable_and_integral_integral_pi_tilted_comp_of_measurePreserving (R := R)
    (measurePreserving_snocCols_interpDisorder (N := N) (M := M) v) hTξ
    (h := fun ω τ => G fun l => ((τ l).1, interpField N M q s ω (τ l))) hh
    (measurable_interpEnergy_uncurry N M hV q r s) fun _ _ => hGC _
  have hEn (z' : Fin (N + 1) → ℝ) (p : SmartPathDisorder N M × (Fin M → ℝ)) :
      ((smartBase[extSpin[N, fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r], M]).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergyBg V J 1 q φ φ p.1 p.2) =
      (((Measure.count : Measure (PerceptronSpin N)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted fun x => interpEnergy N M V q r s
          ((snocCols[p.1.1.1, p.1.1.2], p.2), z') (snocSpin[x.1.1], x.2) := by
    rw [tilted_smartBase_extSpin_prod]
    exact congrArg _ (funext fun x =>
      extField_add_cavityFieldEnergyBg_one_eq_interpEnergy V J q r s φ hc hs _ _ _ _ z' x)
  have hY (z' : Fin (N + 1) → ℝ) (p : SmartPathDisorder N M × (Fin M → ℝ))
      (x : SmartPathState N M × (Fin M → ℝ)) : cavityFieldVecBg J 1 q φ φ p.1 p.2 x =
        interpField N M q s ((snocCols[p.1.1.1, p.1.1.2], p.2), z') (snocSpin[x.1.1], x.2) :=
    cavityFieldVecBg_one_eq_interpField J q s φ hc hs _ _ _ _ z' x
  simp only [← hY] at h
  simp only [hEn]
  exact h

/-- **The spin marginal of the extended cavity at `t = 1` is the interpolating system.** The
spin-only form of `integrable_and_integral_cavityBg_one_eq_interp`: for every observable `F` of the
spins of `R` replicas, the `t = 1` smart-path average with the effective energy `bgEff` and the
spin law `extSpin[N, b(z')]` is integrable in `z'`, and its average over `z'` is the interpolating
average of `F`. Here `V` is measurable and bounded above (so that the Gibbs laws exist). -/
theorem integrable_and_integral_bgEff_one_eq_interp {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (q r s φ : ℝ)
    (hc : Real.cos φ = √s) (hs : Real.sin φ = √(1 - s)) (v : ℝ≥0)
    (F : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    Integrable (fun z' : Fin (N + 1) → ℝ => 𝔼ρ⟨F (fun l => snocSpin[(σ l).1])⟩[p, σ;
        extSpin[N, fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r], R,
        fun z => bgEff[M, V, q, φ, z], 1,
        (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)])
      (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) ∧
    ∫ z' : Fin (N + 1) → ℝ, 𝔼ρ⟨F (fun l => snocSpin[(σ l).1])⟩[p, σ;
        extSpin[N, fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r], R,
        fun z => bgEff[M, V, q, φ, z], 1,
        (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]
      ∂(Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) =
    ∫ ω, ∫ τ : R → InterpState N M, F (fun l => (τ l).1)
      ∂(Measure.pi fun _ : R => (interpBase N M).tilted (interpEnergy N M V q r s ω))
      ∂interpDisorderLaw N M := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun x ↦ |F x|
  have hW := integrable_and_integral_cavityBg_one_eq_interp (R := R) hV ∅ q r s φ hc hs v
    (G := fun x => F (fun l => (x l).1))
    ((measurable_of_finite F).comp (measurable_pi_iff.2 fun l =>
      measurable_fst.comp (measurable_pi_apply l))) (C := C) fun x => hC _
  have hmarg (z' : Fin (N + 1) → ℝ) :=
    integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin (R := R)
      (ρ := extSpin[N, fun i => Real.sqrt (1 - s) * z' i * Real.sqrt r]) hV hB ∅ 1 q φ
    ((smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
      gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (fun σ => F (fun l => snocSpin[σ l]))
  refine ⟨hW.1.congr (ae_of_all _ fun z' => hmarg z'), ?_⟩
  rw [← hW.2]
  exact integral_congr_ae (ae_of_all _ fun z' => (hmarg z').symm)

end SpinGlasses
