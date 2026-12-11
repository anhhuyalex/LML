/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.Constructions.PiSnoc
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteReplicaTilted
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.IteratedBound
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.ProductTiltedMarginal
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteSymmetry
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.GaussianFieldSplit
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathEndpoints
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpTimeDerivativeIntegrated

/-!
# Section 5.5, free energy: the terminal endpoint `t = 1` of the interpolating smart path

Talagrand, *Spin Glasses* Vol. I, Section 5.5, (5.86)--(5.87). At `t = 1` the auxiliary Gaussian
spins and the last field drop out of the smart path, so the smart path of the effective energy
with the external spin law (`InterpTimeDerivative`) is the Gibbs measure of the `(N+1)`-spin
interpolating system with its Gaussian layer integrated out (`InterpMarginal`). This identifies
the right-hand side `ν_{1,s}` of the Grönwall bounds with the interpolating average `ν_s`.

* `integral_pi_smartPathFieldEnergy_one_extSpin`: the `t = 1` endpoint with the external spin law
  (the case `b = 0` is `integral_pi_smartPathFieldEnergy_one`);
* `integral_integral_pi_smartPathFieldEnergy_one_extSpin_eq`: the same after the average over the
  smart-path disorder `(g, a, y)` (the case `b = 0` is
  `integral_integral_pi_smartPathFieldEnergy_one_eq`);
* `integral_integral_integral_pi_interpEffective_one_eq`: `ν_{1,s}(F) = ν_s(F)`, the average over
  `(z, z')` of the `t = 1` smart-path averages equals the spin-only replica average of
  the interpolating Gibbs law, averaged over `ω = ((g, z), z')`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal SpinGlasses.InterpTimeNotation

namespace SpinGlasses

/-- **The endpoint `t = 1` with the external field.** A spin-only replica average at `t = 1`
with the external spin law `extSpin[N, b]` equals the Gibbs average of the `(N + 1)`-spin system
with the energy `∑_i τ_i b_i + V((N+1)^{-1/2} ∑_i g_{k,i} τ_i)`. (The case `b = 0` is
`integral_pi_smartPathFieldEnergy_one`, whose proof is followed.) -/
theorem integral_pi_smartPathFieldEnergy_one_extSpin {N M : ℕ} {R : Type*} [Fintype R]
    (V : (Fin M → ℝ) → ℝ) (hV : Measurable V) (b : Fin (N + 1) → ℝ)
    (g : Fin M → Fin (N + 1) → ℝ) (y : ℝ) (F : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ x : R → SmartPathState N M,
      F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
      ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b], M]).tilted
        (smartPathFieldEnergy V 1 ((fun k i => g k i.castSucc, fun k => g k (Fin.last N)), y))) =
    ∫ σ : R → Fin (N + 1) → ℤˣ, F σ ∂(Measure.pi fun _ : R =>
      (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
      (fun τ : Fin (N + 1) → ℤˣ => (∑ i, ((τ i : ℤ) : ℝ) * b i) +
        V fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))) := by
  let e : ((Fin N → ℤˣ) × ℤˣ) ≃ (Fin (N + 1) → ℤˣ) :=
    (MeasurableEquiv.finSuccProd ℤˣ N).symm.toEquiv
  have he (σ : (Fin N → ℤˣ) × ℤˣ) : e σ = Fin.snoc σ.1 σ.2 :=
    MeasurableEquiv.finSuccProd_symm_apply N σ
  let H : (Fin (N + 1) → ℤˣ) → ℝ := fun τ => (∑ i, ((τ i : ℤ) : ℝ) * b i) +
    V fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ)
  have hreindex := integral_pi_count_tilted_equiv (R := R) e H F
  refine Eq.trans ?_ hreindex.symm
  set ω : SmartPathDisorder N M := ((fun k i => g k i.castSucc, fun k => g k (Fin.last N)), y)
  have hH : (fun σ => H (e σ)) = fun σ => (∑ i : Fin (N + 1),
      (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst σ) (Prod.snd σ) i : ℤˣ) : ℤ) : ℝ) *
        b i) + V fun k => smartPathFieldNoAux 1 ω (σ, 0) k := by
    funext σ
    dsimp only [H]
    rw [he]
    congr 2
    funext k
    simpa only [smartPathFieldNoAux, div_one, one_div, Real.sqrt_inv, Nat.cast_add,
      Nat.cast_one] using normalized_constraint_field_snoc σ.1 σ.2 (g k)
  have hEn : smartPathFieldEnergy V 1 ω = fun x : SmartPathState N M =>
      V fun k => smartPathFieldNoAux 1 ω (x.1, 0) k := by
    funext x
    simp [smartPathFieldEnergy_eq, smartPathField_eq, smartPathFieldNoAux_eq]
  have hmeas := measurable_smartPathFieldEnergy_slice (N := N) hV 1 ω
  rw [hH, tilted_smartBase_extSpin b hmeas, hEn]
  have := integral_pi_tilted_prod_comp_fst (μ := (Measure.count : Measure (PerceptronSpin N)))
    (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1) (R := R)
    (E₁ := fun σ : PerceptronSpin N => (∑ i : Fin (N + 1), (((Fin.snoc (α := fun _ : Fin (N + 1) =>
      ℤˣ) (Prod.fst σ) (Prod.snd σ) i : ℤˣ) : ℤ) : ℝ) * b i) +
        V fun k => smartPathFieldNoAux 1 ω (σ, 0) k)
    Integrable.of_finite (f := fun σ : R → PerceptronSpin N => F (fun r => e (σ r)))
    (measurable_of_finite _)
  simpa only [he] using this


/-- **The terminal identity `ν_1 = ν` with the external field, at fixed `b`.** For `Pold` the
standard Gaussian old couplings and any `v`, the quenched `t = 1` smart-path average with the
external spin law is the average over the Gaussian matrix `g` of the `(N + 1)`-spin Gibbs average
with the energy `∑_i τ_i b_i + V((N+1)^{-1/2} ∑_i g_{k,i} τ_i)`. -/
theorem integral_integral_pi_smartPathFieldEnergy_one_extSpin_eq {N M : ℕ} {R : Type*}
    [Fintype R] (V : (Fin M → ℝ) → ℝ) (hV : Measurable V) (b : Fin (N + 1) → ℝ) (v : ℝ≥0)
    (F : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ ω, ∫ x : R → SmartPathState N M,
        F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b], M]).tilted
          (smartPathFieldEnergy V 1 ω))
        ∂smartPathDisorder
          (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v =
      ∫ g : Fin M → Fin (N + 1) → ℝ, ∫ σ : R → Fin (N + 1) → ℤˣ, F σ
        ∂(Measure.pi fun _ : R =>
          (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted
            fun τ : Fin (N + 1) → ℤˣ => (∑ i, ((τ i : ℤ) : ℝ) * b i) +
              V fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, g k i * ((τ i : ℤ) : ℝ))
        ∂(Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1) := by
  let γ₁ : Measure ℝ := gaussianReal 0 1
  let e_row : (Fin (N + 1) → ℝ) ≃ᵐ (Fin N → ℝ) × ℝ := MeasurableEquiv.finSuccProd ℝ N
  let e_rows : (Fin M → Fin (N + 1) → ℝ) ≃ᵐ (Fin M → (Fin N → ℝ) × ℝ) :=
    MeasurableEquiv.piCongrRight fun _ => e_row
  let e_split : (Fin M → Fin (N + 1) → ℝ) ≃ᵐ (Fin M → Fin N → ℝ) × (Fin M → ℝ) :=
    e_rows.trans (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)
  have hmp_split : MeasurePreserving ⇑e_split
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ₁)
      ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => γ₁).prod
        (Measure.pi fun _ : Fin M => γ₁)) :=
    measurePreserving_pi_finSuccProd (fun _ : Fin M => γ₁) N
  let Ψ : (Fin M → Fin N → ℝ) × (Fin M → ℝ) → ℝ := fun ga =>
    ∫ x : R → SmartPathState N M,
      F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
      ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b], M]).tilted
        (smartPathFieldEnergy V 1 (ga, 0)))
  have hpt_y (ω : SmartPathDisorder N M) :
      (∫ x : R → SmartPathState N M,
        F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b], M]).tilted
          (smartPathFieldEnergy V 1 ω))) = Ψ ω.1 := by
    dsimp only [Ψ]
    have hEn : smartPathFieldEnergy V 1 ω = smartPathFieldEnergy V 1 (ω.1, 0) := by
      funext x
      simp [smartPathFieldEnergy_eq, smartPathField_eq, smartPathFieldNoAux_eq]
    simp_rw [hEn]
  simp_rw [hpt_y]
  rw [smartPathDisorder_eq, integral_prod_fun_fst_of_isProbabilityMeasure]
  have hmap_eq : ((Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => γ₁).prod
      (Measure.pi fun _ : Fin M => γ₁)) =
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => γ₁).map e_split :=
    hmp_split.map_eq.symm
  rw [hmap_eq, integral_map_equiv e_split]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only [Ψ]
  have he_g : e_split g = (fun k i => g k i.castSucc, fun k => g k (Fin.last N)) := by
    refine Prod.ext (funext fun k => funext fun i => ?_) (funext fun k => ?_)
    · change (MeasurableEquiv.finSuccProd ℝ N (g k)).1 i = g k i.castSucc
      rw [MeasurableEquiv.finSuccProd_apply]
    · change (MeasurableEquiv.finSuccProd ℝ N (g k)).2 = g k (Fin.last N)
      rw [MeasurableEquiv.finSuccProd_apply]
  rw [he_g]
  exact integral_pi_smartPathFieldEnergy_one_extSpin V hV b g 0 F


/-- **The terminal identity `ν_{1,s} = ν_s` for the interpolating system.** The quenched
`t = 1` smart-path average with the external spin law, averaged over `z`, `z'` (with
`b_i = √(1-s) z'_i √r`) and the smart-path disorder `(g, a, y)`, is the spin-only replica average
of the interpolating Gibbs law of `interpEnergy` (5.87) on the state `(σ, ξ)`, averaged over
`ω = ((g, z), z')`. For two replicas this is the `𝔼ᵢ` average. -/
theorem integral_integral_integral_pi_interpEffective_one_eq {N M : ℕ} {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} (hV : Measurable V) {B : ℝ} (hB : ∀ S, V S ≤ B) (q r s : ℝ)
    (v : ℝ≥0) (F : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ p : (Fin M → ℝ) × (Fin (N + 1) → ℝ), ∫ ω, ∫ x : R → SmartPathState N M,
        F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, fun i =>
            Real.sqrt (1 - s) * p.2 i * Real.sqrt r], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, p.1] 1 ω))
        ∂smartPathDisorder
          (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v
      ∂((Measure.pi fun _ : Fin M => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1)) =
      ∫ ω, ∫ x : R → InterpState N M, F (fun i => (x i).1)
        ∂(Measure.pi fun _ : R => (interpBase N M).tilted (interpEnergy N M V q r s ω))
        ∂interpDisorderLaw N M := by
  let Pg : Measure (Fin M → Fin (N + 1) → ℝ) :=
    Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
  let Pz : Measure (Fin M → ℝ) := Measure.pi fun _ : Fin M => gaussianReal 0 1
  let Pz' : Measure (Fin (N + 1) → ℝ) := Measure.pi fun _ : Fin (N + 1) => gaussianReal 0 1
  obtain ⟨en, hen⟩ : ∃ en : (Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ) × (Fin (N + 1) → ℝ) →
      (Fin (N + 1) → ℤˣ) → ℝ, ∀ w τ, en w τ = (∑ i, ((τ i : ℤ) : ℝ) *
        (Real.sqrt (1 - s) * w.2.2 i * Real.sqrt r)) +
        interpEff[M, V, q, s, w.2.1] (fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ *
          ∑ i, w.1 k i * ((τ i : ℤ) : ℝ)) := ⟨fun w τ => _, fun _ _ => rfl⟩
  have hen' : ∀ w, en w = fun τ => (∑ i, ((τ i : ℤ) : ℝ) *
        (Real.sqrt (1 - s) * w.2.2 i * Real.sqrt r)) +
        interpEff[M, V, q, s, w.2.1] (fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ *
          ∑ i, w.1 k i * ((τ i : ℤ) : ℝ)) := fun w => funext (hen w)
  have hassoc : ∀ ω : ((Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ)) × (Fin (N + 1) → ℝ),
      (MeasurableEquiv.prodAssoc ω) = (ω.1.1, (ω.1.2, ω.2)) := fun _ => rfl
  obtain ⟨H, hH⟩ : ∃ H : (Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ) × (Fin (N + 1) → ℝ) → ℝ,
      ∀ w, H w = ∫ σ : R → Fin (N + 1) → ℤˣ, F σ
        ∂(Measure.pi fun _ : R => (Measure.count : Measure (Fin (N + 1) → ℤˣ)).tilted (en w)) :=
    ⟨fun w => _, fun _ => rfl⟩
  have hL : ∀ p : (Fin M → ℝ) × (Fin (N + 1) → ℝ), (∫ ω, ∫ x : R → SmartPathState N M,
        F (fun r => Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (x r).1.1 (x r).1.2)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, fun i =>
            Real.sqrt (1 - s) * p.2 i * Real.sqrt r], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, p.1] 1 ω))
        ∂smartPathDisorder
          (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v) =
      ∫ g, H (g, p) ∂Pg := fun p => by
    have hmV : Measurable interpEff[M, V, q, s, p.1] :=
      (measurable_interpEff hV q s).comp (measurable_const.prodMk measurable_id)
    rw [integral_integral_pi_smartPathFieldEnergy_one_extSpin_eq interpEff[M, V, q, s, p.1] hmV
      (fun i => Real.sqrt (1 - s) * p.2 i * Real.sqrt r) v F]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    beta_reduce
    rw [hH, hen']
  have hR : (∫ ω, ∫ x : R → InterpState N M, F (fun i => (x i).1)
        ∂(Measure.pi fun _ : R => (interpBase N M).tilted (interpEnergy N M V q r s ω))
        ∂interpDisorderLaw N M) =
      ∫ ω, H (MeasurableEquiv.prodAssoc ω) ∂((Pg.prod Pz).prod Pz') := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    beta_reduce
    rw [integral_pi_tilted_interpEnergy_marginal hV hB q r s ω F, hH]
    rw [hassoc, hen']
    have hsum : ∀ σ : Fin (N + 1) → ℤˣ, ∑ i, ((σ i : ℤ) : ℝ) * Real.sqrt (1 - s) * ω.2 i *
        Real.sqrt r = ∑ i, ((σ i : ℤ) : ℝ) * (Real.sqrt (1 - s) * ω.2 i * Real.sqrt r) :=
      fun σ => Finset.sum_congr rfl fun i _ => by ring
    simp only [hsum]
  have hmen : ∀ τ : Fin (N + 1) → ℤˣ, Measurable fun w :
      (Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ) × (Fin (N + 1) → ℝ) => en w τ := by
    intro τ
    simp_rw [hen]
    refine Measurable.add (by fun_prop) ?_
    exact (measurable_interpEff hV q s).comp (by fun_prop :
      Measurable fun w : (Fin M → Fin (N + 1) → ℝ) × (Fin M → ℝ) × (Fin (N + 1) → ℝ) =>
        (w.2.1, fun k => (Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, w.1 k i * ((τ i : ℤ) : ℝ)))
  have hint : Integrable H (Pg.prod (Pz.prod Pz')) := by
    have := integrable_integral_pi_count_tilted_det (P := Pg.prod (Pz.prod Pz'))
      (α := Fin (N + 1) → ℤˣ) (R := R) (g := fun τ w => en w τ)
      (fun τ => (hmen τ).aemeasurable) F
    exact this.congr (ae_of_all _ fun w => (hH w).symm)
  calc _ = ∫ p, ∫ g, H (g, p) ∂Pg ∂(Pz.prod Pz') := integral_congr_ae (ae_of_all _ hL)
    _ = ∫ w, H w ∂(Pg.prod (Pz.prod Pz')) := (integral_prod_symm H hint).symm
    _ = ∫ ω, H (MeasurableEquiv.prodAssoc ω) ∂((Pg.prod Pz).prod Pz') :=
      ((measurePreserving_prodAssoc Pg Pz Pz').integral_comp' H).symm
    _ = _ := hR.symm

end SpinGlasses
