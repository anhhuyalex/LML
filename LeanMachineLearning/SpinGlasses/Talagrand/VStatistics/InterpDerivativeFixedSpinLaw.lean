/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpKernelExtendedSystem
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpOverlapPairTerm

/-!
# The derivative of the interpolating average at a fixed external spin law

Talagrand, *Mean Field Models for Spin Glasses*, Section 5.5 (proof of Corollary 5.5.3 for the
interpolating system). At a fixed external spin law `ρ` (that is, at fixed `z'`), the derivative of
the average over the Gaussian field `z` is a combination of pair terms, each bounded by (5.77).

## Main declarations

* `SpinGlasses.integrable_replicaPairAverage_interpKernel`,
  `SpinGlasses.integrable_replicaPairAverage_lastSpin`: integrability in `(ω, z)`, for Fubini.
* `SpinGlasses.integral_interpDerivative_eq_cavityBg`: the `z`-average of the derivative
  expression as `s` times the extended-system expression.
* `SpinGlasses.abs_interpDerivative_le_of_pairTerms`: the combination step, (5.22) and the
  expansion in pair terms.
* `SpinGlasses.exists_abs_interpZAverage_le`: Corollary 5.5.3 (5.80) for the `z`-average of the
  derivative at a fixed external spin law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal SpinGlasses.FieldEnergyNotation SpinGlasses.InterpTimeNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- The pair average of the kernel of the effective energy is integrable in the quenched
environment `(ω, z)`. -/
theorem integrable_replicaPairAverage_interpKernel {R : Type*} [Fintype R] [LinearOrder R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {ρ : Measure (PerceptronSpin N)}
    [IsFiniteMeasure ρ] [NeZero ρ] {s φ : ℝ} (hc : Real.cos φ = Real.sqrt s)
    (hs : Real.sin φ = Real.sqrt (1 - s)) (t q : ℝ)
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsFiniteMeasure P] (k : Fin M)
    (f : (R → PerceptronSpin N) → ℝ) :
    Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) => replicaPairAverage
      ((smartBase[ρ, M]).tilted (smartPathFieldEnergy interpEff[M, V, q, s, p.2] t p.1))
      (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
      (smartPathFieldKernel interpEffPartial[M, V, V', q, s, p.2] t p.1 k)) P := by
  have hD : 0 ≤ D := (abs_nonneg _).trans (hV.abs_partial_le k (fun _ => 0))
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have hFm : Measurable fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1 :=
    (measurable_of_finite f).comp (measurable_pi_iff.2 fun r =>
      measurable_fst.comp (measurable_fst.comp (measurable_pi_apply r)))
  have hYm : ∀ (g : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ)) →
        SmartPathState N M × (Fin M → ℝ)), Measurable g →
      Measurable fun b => V' k (cavityFieldVecBg ∅ t q φ φ b.1.1 b.1.2 (g b)) := fun g hg =>
    hV.measurable_partial k |>.comp (measurable_cavityFieldVecBg_comp ∅ t q φ φ
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) hg)
  have hεm : ∀ g : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ)) →
        SmartPathState N M × (Fin M → ℝ), Measurable g →
      Measurable fun b => ((((g b).1.1.2 : ℤˣ) : ℤ) : ℝ) := fun g hg =>
    (measurable_of_countable (fun a : PerceptronSpin N => (((a.2 : ℤˣ) : ℤ) : ℝ))).comp
      (measurable_fst.comp (measurable_fst.comp hg))
  have hU : Measurable fun b : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ)) =>
      (((b.2.1.1.1.2 : ℤ) : ℝ) * V' k (cavityFieldVecBg ∅ t q φ φ b.1.1 b.1.2 b.2.1)) *
        (((b.2.2.1.1.2 : ℤ) : ℝ) * V' k (cavityFieldVecBg ∅ t q φ φ b.1.1 b.1.2 b.2.2)) :=
    ((hεm _ (measurable_fst.comp measurable_snd)).mul
      (hYm _ (measurable_fst.comp measurable_snd))).mul
      ((hεm _ (measurable_snd.comp measurable_snd)).mul
      (hYm _ (measurable_snd.comp measurable_snd)))
  have hprob : ∀ p : SmartPathDisorder N M × (Fin M → ℝ), IsProbabilityMeasure
      (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg V ∅ t q φ φ p.1 p.2)) := fun p =>
    isProbabilityMeasure_tilted_cavityFieldEnergyBg hV.measurable (fun S => hV.le S) ∅ t q φ φ p
  have hint := integrable_replicaPairAverage_tilted_of_bound
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E := fun p x => cavityFieldEnergyBg V ∅ t q φ φ p.1 p.2 x) (R := R) (P := P)
    (measurable_cavityFieldEnergyBg (N := N) hV.measurable ∅ t q φ φ)
    (fun p => by exact hprob p) (U := fun p X Y => (((X.1.1.2 : ℤ) : ℝ) *
        V' k (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X)) *
        (((Y.1.1.2 : ℤ) : ℝ) * V' k (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y)))
    hU (K := D ^ 2) (fun p X Y => by
      rw [abs_mul, abs_mul, abs_mul, abs_units_cast_eq_one, abs_units_cast_eq_one, one_mul,
        one_mul, sq]
      exact mul_le_mul (hV.abs_partial_le _ _) (hV.abs_partial_le _ _) (abs_nonneg _) hD)
    (F := fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1) hFm (C := C)
    (fun σ => hC _)
  refine (hint.const_mul (Real.cos φ ^ 2)).congr (ae_of_all _ fun p => ?_)
  exact (replicaPairAverage_interpKernel_eq hV hc hs t q p.1 p.2 k f).symm

/-- The pair average of the last-spin kernel in the effective Gibbs law is integrable in the
quenched environment `(ω, z)`. -/
theorem integrable_replicaPairAverage_lastSpin {R : Type*} [Fintype R] [LinearOrder R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {s : ℝ} (hs : s ≤ 1)
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] (t q : ℝ)
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsFiniteMeasure P]
    (f : (R → PerceptronSpin N) → ℝ) :
    Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) => replicaPairAverage
      ((smartBase[ρ, M]).tilted (smartPathFieldEnergy interpEff[M, V, q, s, p.2] t p.1))
      (fun σ : R → SmartPathState N M => f (fun r => (σ r).1)) lastSpinKernel) P := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have hEmEff := measurable_smartPathFieldEnergy_interpEff_prod (N := N) (M := M)
    hV.measurable s q t
  have hprobEff : ∀ p : SmartPathDisorder N M × (Fin M → ℝ), IsProbabilityMeasure
      ((smartBase[ρ, M]).tilted
        (smartPathFieldEnergy interpEff[M, V, q, s, p.2] t p.1)) :=
    fun p => isProbabilityMeasure_tilted_smartPathFieldEnergy_interpEff hV hs q t p
  exact integrable_replicaPairAverage_tilted_of_bound
    (Ω := SmartPathDisorder N M × (Fin M → ℝ)) (α := SmartPathState N M) (R := R)
    (μ := smartBase[ρ, M])
    (E := fun p => smartPathFieldEnergy interpEff[M, V, q, s, p.2] t p.1) hEmEff
    (fun p => by exact hprobEff p) (P := P) (U := fun _ => lastSpinKernel)
    (measurable_lastSpinKernel.comp measurable_snd) (K := 1)
    (fun _ a b => abs_lastSpinKernel_le a b)
    (measurable_of_finite f |>.comp (measurable_pi_iff.2 fun r =>
      measurable_fst.comp (measurable_pi_apply r))) (C := C) (fun σ => hC _)

/-- The extended-system average of `|f|` is at most the square root of the effective-system
second moment of `f`: Cauchy-Schwarz in the extended Gibbs law, then the spin marginal. -/
theorem integral_integral_pi_tilted_abs_cavityBg_le_sqrt_interpEff {R : Type*} [Fintype R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {ρ : Measure (PerceptronSpin N)}
    [IsFiniteMeasure ρ] [NeZero ρ] {s t q φ : ℝ} (hcφ : Real.cos φ = Real.sqrt s)
    (hsφ : Real.sin φ = Real.sqrt (1 - s))
    {P : Measure (SmartPathDisorder N M × (Fin M → ℝ))} [IsProbabilityMeasure P]
    (f : (R → PerceptronSpin N) → ℝ) :
    𝔼νBg⟨|f (fun r => (σ r).1.1)|⟩[p, σ; ρ, R, V, ∅, t, q, φ, φ, P] ≤
      √(𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, R,
        fun z => interpEff[M, V, q, s, z], t, P]) := by
  have hmargBg := integral_integral_pi_tilted_cavityFieldEnergyBg_self_marginal_spin (R := R)
    (ρ := ρ) hV.measurable (fun S => hV.le S) (∅ : Finset (Fin M)) t q φ P
    (fun s : R → PerceptronSpin N => f s ^ 2)
  simp only [hcφ, hsφ] at hmargBg
  rw [← hmargBg]
  exact integral_integral_pi_tilted_cavityFieldEnergyBg_abs_le_sqrt hV.measurable
    (fun S => hV.le S) ∅ t q φ φ f

/-- The triple kernel of the extended system is jointly measurable. -/
theorem measurable_cavityBg_tripleKernel {w : ℝ → ℝ → ℝ} (hw : Measurable (uncurry w))
    (t q φ ψ : ℝ) (k₁ k₂ k₃ : Fin M) :
    Measurable fun b : (SmartPathDisorder N M × (Fin M → ℝ)) ×
        (SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ)) =>
      (((b.2.1.1.1.2 : ℤ) : ℝ) * ((b.2.2.1.1.2 : ℤ) : ℝ)) *
        (w (cavityFieldVecBg ∅ t q φ ψ b.1.1 b.1.2 b.2.1 k₁)
            (cavityFieldVecBg ∅ t q φ ψ b.1.1 b.1.2 b.2.1 k₂) *
          w (cavityFieldVecBg ∅ t q φ ψ b.1.1 b.1.2 b.2.2 k₁)
            (cavityFieldVecBg ∅ t q φ ψ b.1.1 b.1.2 b.2.2 k₃)) := by
  have hYm : ∀ (k : Fin M) (g : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ)) →
        SmartPathState N M × (Fin M → ℝ)), Measurable g →
      Measurable fun b => cavityFieldVecBg ∅ t q φ ψ b.1.1 b.1.2 (g b) k := fun k g hg =>
    (measurable_pi_apply k).comp (measurable_cavityFieldVecBg_comp ∅ t q φ ψ
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) hg)
  have hεm : ∀ g : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ)) →
        SmartPathState N M × (Fin M → ℝ), Measurable g →
      Measurable fun b => ((((g b).1.1.2 : ℤˣ) : ℤ) : ℝ) := fun g hg =>
    (measurable_of_countable (fun a : PerceptronSpin N => (((a.2 : ℤˣ) : ℤ) : ℝ))).comp
      (measurable_fst.comp (measurable_fst.comp hg))
  exact ((hεm _ (measurable_fst.comp measurable_snd)).mul
      (hεm _ (measurable_snd.comp measurable_snd))).mul
      ((hw.comp ((hYm k₁ _ (measurable_fst.comp measurable_snd)).prodMk
        (hYm k₂ _ (measurable_fst.comp measurable_snd)))).mul
      (hw.comp ((hYm k₁ _ (measurable_snd.comp measurable_snd)).prodMk
        (hYm k₃ _ (measurable_snd.comp measurable_snd)))))

/-- The triple kernel of the extended system is bounded by `D²`. -/
theorem abs_cavityBg_tripleKernel_le {w : ℝ → ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hw : ∀ x y, |w x y| ≤ D) (t q φ ψ : ℝ) (k₁ k₂ k₃ : Fin M)
    (p : SmartPathDisorder N M × (Fin M → ℝ)) (X Y : SmartPathState N M × (Fin M → ℝ)) :
    |(((X.1.1.2 : ℤ) : ℝ) * ((Y.1.1.2 : ℤ) : ℝ)) *
        (w (cavityFieldVecBg ∅ t q φ ψ p.1 p.2 X k₁) (cavityFieldVecBg ∅ t q φ ψ p.1 p.2 X k₂) *
          w (cavityFieldVecBg ∅ t q φ ψ p.1 p.2 Y k₁)
            (cavityFieldVecBg ∅ t q φ ψ p.1 p.2 Y k₃))| ≤ D ^ 2 := by
  rw [abs_mul, abs_mul, abs_mul, abs_units_cast_eq_one, abs_units_cast_eq_one, one_mul, one_mul,
    sq]
  exact mul_le_mul (hw _ _) (hw _ _) (abs_nonneg _) hD

/-- **Reduction of the `z`-average of the derivative to the extended system.** The average over
the Gaussian field `z` of the derivative expression of the interpolating average (the
`(1/(N+1)) ∑_k` pair averages of the kernels `U_k` minus `v` times the last-spin pair average) is
`s` times the extended-system expression minus `v` times the last-spin average, both averaged over
the quenched environment `(ω, z)` (Fubini and the kernel identity
`replicaPairAverage_interpKernel_eq`). -/
theorem integral_interpDerivative_eq_cavityBg {R : Type*} [Fintype R] [LinearOrder R]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {ρ : Measure (PerceptronSpin N)}
    [IsFiniteMeasure ρ] [NeZero ρ] {s φ : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hcφ : Real.cos φ = Real.sqrt s) (hsφ : Real.sin φ = Real.sqrt (1 - s)) (t q c : ℝ)
    (v : ℝ≥0) {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) :
    let ν (p : SmartPathDisorder N M × (Fin M → ℝ)) :=
      ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg V ∅ t q φ φ p.1 p.2)
    let P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (∫ z : Fin M → ℝ, (c * ∑ k : Fin M, ∫ ω, replicaPairAverage
          ((smartBase[ρ, M]).tilted (smartPathFieldEnergy interpEff[M, V, q, s, z] t ω))
          (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
          (smartPathFieldKernel interpEffPartial[M, V, V', q, s, z] t ω k)
          ∂(smartPathDisorder Pold v) -
        (v : ℝ) * ∫ ω, replicaPairAverage
          ((smartBase[ρ, M]).tilted (smartPathFieldEnergy interpEff[M, V, q, s, z] t ω))
          (fun σ : R → SmartPathState N M => f (fun r => (σ r).1)) lastSpinKernel
          ∂(smartPathDisorder Pold v)) ∂Measure.pi fun _ : Fin M => gaussianReal 0 1) =
      s * (c * ∑ k : Fin M, ∫ p, replicaPairAverage (ν p)
          (fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1)
          (fun X Y => (((X.1.1.2 : ℤ) : ℝ) * V' k (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X)) *
            (((Y.1.1.2 : ℤ) : ℝ) * V' k (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y))) ∂P) -
        (v : ℝ) * ∫ p, replicaPairAverage
          ((smartBase[ρ, M]).tilted (smartPathFieldEnergy interpEff[M, V, q, s, p.2] t p.1))
          (fun σ : R → SmartPathState N M => f (fun r => (σ r).1)) lastSpinKernel ∂P := by
  intro ν P
  obtain ⟨Ak, hAk⟩ : ∃ Ak : Fin M → SmartPathDisorder N M × (Fin M → ℝ) → ℝ, ∀ k p, Ak k p =
      replicaPairAverage
        ((smartBase[ρ, M]).tilted (smartPathFieldEnergy interpEff[M, V, q, s, p.2] t p.1))
        (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
        (smartPathFieldKernel interpEffPartial[M, V, V', q, s, p.2] t p.1 k) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Bf, hBf⟩ : ∃ Bf : SmartPathDisorder N M × (Fin M → ℝ) → ℝ, ∀ p, Bf p =
      replicaPairAverage
        ((smartBase[ρ, M]).tilted (smartPathFieldEnergy interpEff[M, V, q, s, p.2] t p.1))
        (fun σ : R → SmartPathState N M => f (fun r => (σ r).1)) lastSpinKernel :=
    ⟨_, fun _ => rfl⟩
  have hAkint : ∀ k, Integrable (Ak k) P := fun k => by
    have := integrable_replicaPairAverage_interpKernel (R := R) (ρ := ρ) (P := P)
      (t := t) hV hcφ hsφ q k f
    refine this.congr (ae_of_all _ fun p => ?_)
    rw [hAk]
  have hBint : Integrable Bf P := by
    have := integrable_replicaPairAverage_lastSpin (R := R) (ρ := ρ) (P := P) hV hs.2 t q f
    refine this.congr (ae_of_all _ fun p => ?_)
    rw [hBf]
  have hFub : ∀ g : SmartPathDisorder N M × (Fin M → ℝ) → ℝ, Integrable g P →
      ∫ z, ∫ ω, g (ω, z) ∂(smartPathDisorder Pold v) ∂(Measure.pi fun _ : Fin M =>
        gaussianReal 0 1) = ∫ p, g p ∂P := fun g hg => (integral_prod_symm g hg).symm
  have hFubI : ∀ g : SmartPathDisorder N M × (Fin M → ℝ) → ℝ, Integrable g P →
      Integrable (fun z => ∫ ω, g (ω, z) ∂(smartPathDisorder Pold v))
        (Measure.pi fun _ : Fin M => gaussianReal 0 1) := fun g hg => hg.integral_prod_right
  have hcos : Real.cos φ ^ 2 = s := by rw [hcφ, Real.sq_sqrt hs.1]
  have hAkE : ∀ k, ∫ p, Ak k p ∂P = s * ∫ p, replicaPairAverage (ν p)
      (fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1)
      (fun X Y => (((X.1.1.2 : ℤ) : ℝ) * V' k (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X)) *
        (((Y.1.1.2 : ℤ) : ℝ) * V' k (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y))) ∂P := fun k => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    rw [hAk, replicaPairAverage_interpKernel_eq hV hcφ hsφ t q p.1 p.2 k f, hcos]
  calc _ = ∫ z, (c * ∑ k : Fin M, ∫ ω, Ak k (ω, z) ∂(smartPathDisorder Pold v) -
          (v : ℝ) * ∫ ω, Bf (ω, z) ∂(smartPathDisorder Pold v))
          ∂Measure.pi fun _ : Fin M => gaussianReal 0 1 := by simp only [hAk, hBf]
    _ = c * ∑ k : Fin M, ∫ p, Ak k p ∂P - (v : ℝ) * ∫ p, Bf p ∂P := by
      rw [integral_sub ((integrable_finsetSum _ fun k _ => hFubI _ (hAkint k)).const_mul _)
        ((hFubI _ hBint).const_mul _), integral_const_mul, integral_const_mul,
        integral_finsetSum _ fun k _ => hFubI _ (hAkint k)]
      simp only [hFub _ (hAkint _), hFub _ hBint]
    _ = _ := by
      simp only [hAkE, ← Finset.mul_sum, hBf]
      ring

/-- The arithmetic of the combination step in Corollary 5.5.3 for the interpolating system:
`s x - s r z = s (x - a³ y) + s (a³ y - r z)` with `0 ≤ s ≤ 1`. -/
theorem abs_interpDerivative_arith {s r a3 x y z err B8 : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h1 : |x - a3 * y| ≤ err) (h2 : |a3 * y - r * z| ≤ B8) :
    |s * x - s * r * z| ≤ err + B8 := by
  have e : s * x - s * r * z = s * (x - a3 * y) + s * (a3 * y - r * z) := by ring
  have hs : ∀ u : ℝ, |s * u| ≤ |u| := fun u => by
    rw [abs_mul, abs_of_nonneg hs0]
    exact mul_le_of_le_one_left (abs_nonneg _) hs1
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add ((hs _).trans h1) ((hs _).trans h2))

/-- **Combination step of Corollary 5.5.3 for the interpolating system.** Let the pair terms
`a³ T₁(i, j) - r T₂(i, j)`, `i ≠ j`, be bounded by `b` (`T₁` the extended-system pair term, `T₂`
the last-spin pair term). Then the extended-system expression of the derivative is at most
`8 b + 8·4 D² a²/(N+1) ν(f²)^{1/2}` in absolute value: (5.22) for the extended system
(`abs_mul_sum_integral_replicaPairAverage_cavityBg_sub_le`), the expansion of the pair average of
the triple kernel and of the last-spin kernel in pair terms
(`integral_replicaPairAverage_tilted_eq_combination`), and the bound `2 n² b = 8 b` of the pair
combination. -/
theorem abs_interpDerivative_le_of_pairTerms {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ}
    (hu : PairPotential u w w₁ D) {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ]
    [NeZero ρ] {s φ : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hcφ : Real.cos φ = Real.sqrt s)
    (hsφ : Real.sin φ = Real.sqrt (1 - s)) (t q r : ℝ) (v : ℝ≥0) (hv : (v : ℝ) = s * r)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsProbabilityMeasure Pold]
    (hPerm : ∀ π : Equiv.Perm (Fin M),
      Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (π l)) = Pold)
    {k₀ k₁ k₂ : Fin M} (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    (f : (Fin 2 → PerceptronSpin N) → ℝ)
    (T₁ T₂ : Option (Option (Fin 2)) → Option (Option (Fin 2)) → ℝ) {b : ℝ}
    (hT₁ : ∀ i j, T₁ i j = 𝔼νBg⟨f (fun r => (σ (some (some r))).1.1) *
          ((((σ i).1.1.2 : ℤ) : ℝ) * (((σ j).1.1.2 : ℤ) : ℝ) *
            (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ i) k₀)
                (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ i) k₁) *
              w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ j) k₀)
                (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ j) k₂)))⟩[
          p, σ; ρ, Option (Option (Fin 2)), pairFieldEnergy (1 / ((N : ℝ) + 1)) u, ∅, t, q, φ, φ,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)])
    (hT₂ : ∀ i j, T₂ i j = 𝔼ρ⟨f (fun r => (σ (some (some r))).1) *
          lastSpinKernel (σ i) (σ j)⟩[p, σ; ρ, Option (Option (Fin 2)),
          fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)])
    (hb : ∀ i j, i ≠ j → |((M : ℝ) / ((N : ℝ) + 1)) ^ 3 * T₁ i j - r * T₂ i j| ≤ b) :
    |s * (1 / ((N : ℝ) + 1) * ∑ k : Fin M, ∫ p, replicaPairAverage
          (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ p.1 p.2))
          (fun σ : Fin 2 → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1)
          (fun X Y => (((X.1.1.2 : ℤ) : ℝ) * pairFieldPartial (1 / ((N : ℝ) + 1)) w k
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X)) *
            (((Y.1.1.2 : ℤ) : ℝ) * pairFieldPartial (1 / ((N : ℝ) + 1)) w k
              (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y)))
          ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) -
        (v : ℝ) * ∫ p, replicaPairAverage ((smartBase[ρ, M]).tilted (smartPathFieldEnergy
            interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, p.2] t p.1))
          (fun σ : Fin 2 → SmartPathState N M => f (fun r => (σ r).1)) lastSpinKernel
          ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))| ≤
      8 * b + 8 * 4 * D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 / ((N : ℝ) + 1) *
        √(𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, Fin 2,
          fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
          (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) := by
  have hV := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  have hD : 0 ≤ D := (abs_nonneg _).trans (hu.abs_partial_le 0 0)
  have hm0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  obtain ⟨P, hPdef⟩ : ∃ P : Measure (SmartPathDisorder N M × (Fin M → ℝ)),
      P = (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1) :=
    ⟨_, rfl⟩
  have hPprob : IsProbabilityMeasure P := by rw [hPdef]; infer_instance
  rw [← hPdef] at hT₁ hT₂ ⊢
  have key := abs_mul_sum_integral_replicaPairAverage_cavityBg_sub_le (R := Fin 2) hu (ρ := ρ) t q
    φ v (Pold := Pold) hPerm h01 h02 h12 f
  dsimp only at key
  rw [← hPdef] at key
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have hFmBg : Measurable fun σ : Fin 2 → SmartPathState N M × (Fin M → ℝ) =>
      f fun r => (σ r).1.1 :=
    (measurable_of_finite f).comp (measurable_pi_iff.2 fun r =>
      measurable_fst.comp (measurable_fst.comp (measurable_pi_apply r)))
  have hFmEff : Measurable fun σ : Fin 2 → SmartPathState N M => f fun r => (σ r).1 :=
    measurable_spin_only f
  have hprobBg : ∀ p : SmartPathDisorder N M × (Fin M → ℝ), IsProbabilityMeasure
      (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ p.1 p.2)) :=
    fun p => isProbabilityMeasure_tilted_cavityFieldEnergyBg hV.measurable (fun S => hV.le S)
      ∅ t q φ φ p
  have hprobEff : ∀ p : SmartPathDisorder N M × (Fin M → ℝ), IsProbabilityMeasure
      ((smartBase[ρ, M]).tilted
        (smartPathFieldEnergy interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, p.2] t
          p.1)) :=
    fun p => isProbabilityMeasure_tilted_smartPathFieldEnergy_interpEff hV hs.2 q t p
  have hexp1 := integral_replicaPairAverage_tilted_eq_combination
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) (P := P)
    (R := Fin 2)
    (E := fun p x => cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ
      p.1 p.2 x)
    (measurable_cavityFieldEnergyBg (N := N) hV.measurable ∅ t q φ φ)
    (fun p => by exact hprobBg p)
    (F := fun σ : Fin 2 → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1) hFmBg
    (C := C) (fun σ => hC _)
    (U := fun p X Y => (((X.1.1.2 : ℤ) : ℝ) * ((Y.1.1.2 : ℤ) : ℝ)) *
      (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X k₀) (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X k₁) *
        w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y k₀)
          (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y k₂)))
    (measurable_cavityBg_tripleKernel hu.measurable_partial t q φ φ k₀ k₁ k₂)
    (K := D ^ 2) (fun p X Y => abs_cavityBg_tripleKernel_le hD hu.abs_partial_le t q φ φ
      k₀ k₁ k₂ p X Y)
  have hexp2 := integral_replicaPairAverage_tilted_eq_combination
    (Ω := SmartPathDisorder N M × (Fin M → ℝ)) (α := SmartPathState N M)
    (μ := smartBase[ρ, M]) (P := P) (R := Fin 2)
    (E := fun p => smartPathFieldEnergy interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s,
      p.2] t p.1)
    (measurable_smartPathFieldEnergy_interpEff_prod (N := N) (M := M) hV.measurable s q t)
    (fun p => by exact hprobEff p)
    (F := fun σ : Fin 2 → SmartPathState N M => f fun r => (σ r).1) hFmEff (C := C)
    (fun σ => hC _) (U := fun _ => lastSpinKernel)
    (measurable_lastSpinKernel.comp measurable_snd) (K := 1)
    (fun _ a b => abs_lastSpinKernel_le a b)
  obtain ⟨comb, hcomb⟩ : ∃ comb : (Option (Option (Fin 2)) → Option (Option (Fin 2)) → ℝ) → ℝ,
      ∀ T', comb T' =
        (∑ p : Fin 2 × Fin 2 with p.1 < p.2, T' (some (some p.1)) (some (some p.2))) -
          (Fintype.card (Fin 2) : ℝ) * (∑ r : Fin 2, T' (some (some r)) (some none)) +
          (Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin 2) : ℝ) + 1) / 2 *
            T' (some none) none := ⟨_, fun _ => rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ∫ p, replicaPairAverage
      (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg (pairFieldEnergy (1 / ((N : ℝ) + 1)) u) ∅ t q φ φ p.1 p.2))
      (fun σ : Fin 2 → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1)
      (fun X Y => (((X.1.1.2 : ℤ) : ℝ) * ((Y.1.1.2 : ℤ) : ℝ)) *
        (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X k₀) (cavityFieldVecBg ∅ t q φ φ p.1 p.2 X k₁) *
          w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y k₀)
            (cavityFieldVecBg ∅ t q φ φ p.1 p.2 Y k₂))) ∂P := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ∫ p, replicaPairAverage
      ((smartBase[ρ, M]).tilted (smartPathFieldEnergy
        interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, p.2] t p.1))
      (fun σ : Fin 2 → SmartPathState N M => f (fun r => (σ r).1)) lastSpinKernel ∂P :=
    ⟨_, rfl⟩
  have e1 : y = comb T₁ := by
    rw [hy, hcomb]
    simp only [hT₁]
    exact hexp1
  have e2 : z = comb T₂ := by
    rw [hz, hcomb]
    simp only [hT₂]
    exact hexp2
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have hcombT : ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 * y - r * z =
      comb (fun i j => ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 * T₁ i j - r * T₂ i j) := by
    simp only [e1, e2, hcomb, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have h2 : |((M : ℝ) / ((N : ℝ) + 1)) ^ 3 * y - r * z| ≤ 8 * b := by
    have hscal := abs_replicaPairCombination_scalar_le
      (fun i j => ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 * T₁ i j - r * T₂ i j) hb
    rw [hcombT, hcomb]
    refine hscal.trans_eq ?_
    rw [hcard]
    ring
  have hA := integral_integral_pi_tilted_abs_cavityBg_le_sqrt_interpEff (R := Fin 2) hV hcφ hsφ
    (ρ := ρ) (t := t) (q := q) (P := P) f
  rw [hv]
  rw [← hy] at key
  rw [← hz]
  refine (abs_interpDerivative_arith (r := r) hs.1 hs.2 key h2).trans ?_
  have hcoef : 0 ≤ 8 * (Fintype.card (Fin 2) : ℝ) ^ 2 * D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 /
      ((N : ℝ) + 1) := by positivity
  rw [hcard] at hcoef ⊢
  have := mul_le_mul_of_nonneg_left hA hcoef
  linarith

/-- **Corollary 5.5.3 for the interpolating system at a fixed external spin law** (the `z`-average
of the derivative; (5.80) before the average over `z'`). With `a = M/(N+1)`, `X² = ν(f²)`,
`Y² = ν(R₁₂²)`, `ν` the smart-path Gibbs law of `interpEff` at `t` averaged over `(ω, z)`, the
`z`-average of the derivative of `t ↦ ν_t(f)` is at most
`8 (L a² D X Y + (Kc/√(N+1) + L ρ') X) + 8·4 D² a²/(N+1) X`: the pair terms by
`exists_abs_interpPairTerm_le`, combined by `abs_interpDerivative_le_of_pairTerms` after the
reduction `integral_interpDerivative_eq_cavityBg`. Here `v = s r`, `cos φ = √s`,
`sin φ = √(1-s)`. -/
theorem exists_abs_interpZAverage_le :
    ∃ c₀ L : ℝ, 0 < c₀ ∧ 0 ≤ L ∧ ∀ {u w w₁ w₂ w₁₁ w₁₂ w₂₂ : ℝ → ℝ → ℝ} {D : ℝ},
      PairPotentialTwo u w w₁ w₂ w₁₁ w₁₂ w₂₂ D → (∀ x y, u x y = u y x) →
      ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ {N M : ℕ} {k₀ k₁ k₂ : Fin M} {J K : Finset (Fin M)},
      J = {k₀, k₁, k₂} → K = Jᶜ → k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ → ∀ (v : ℝ≥0) {α r ρ' : ℝ},
      α = K.card / ((N : ℝ) + 1) → 0 ≤ ρ' → c₀ * ((M : ℝ) / ((N : ℝ) + 1) * D) ≤ 1 →
      1 ≤ D → ∀ {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {s t q φ : ℝ},
      s ∈ Set.Icc (0 : ℝ) 1 → Real.cos φ = Real.sqrt s → Real.sin φ = Real.sqrt (1 - s) →
      (v : ℝ) = s * r → t ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → ∀ {γ : ℝ → ℝ},
      Measurable γ → (∀ y, γ y = tiltedFieldOperator (gaussianReal 0 1) (gaussianReal 0 1)
        (fun p : ℝ × ℝ => √q * p.1 + √(1 - q) * p.2) α u γ y) →
      |r - α * rStar[q, γ]| ≤ ρ' → ∀ f : (Fin 2 → PerceptronSpin N) → ℝ,
      |∫ z : Fin M → ℝ, (1 / ((N : ℝ) + 1) * ∑ k : Fin M, ∫ ω, replicaPairAverage
          ((smartBase[ρ, M]).tilted (smartPathFieldEnergy
            interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z] t ω))
          (fun σ : Fin 2 → SmartPathState N M => f (fun r => (σ r).1))
          (smartPathFieldKernel interpEffPartial[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u,
            pairFieldPartial (1 / ((N : ℝ) + 1)) w, q, s, z] t ω k)
          ∂(smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v) -
        (v : ℝ) * ∫ ω, replicaPairAverage
          ((smartBase[ρ, M]).tilted (smartPathFieldEnergy
            interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z] t ω))
          (fun σ : Fin 2 → SmartPathState N M => f (fun r => (σ r).1)) lastSpinKernel
          ∂(smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v)) ∂Measure.pi fun _ : Fin M => gaussianReal 0 1| ≤
        8 * (L * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 * D *
          √(𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, Fin 2,
            fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
            (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) *
          √(𝔼ρ⟨Rov[N, (fun r => (σ r).1), q] ^ 2⟩[p, σ; ρ, Fin 2,
            fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
            (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) +
          (Kc / √((N : ℝ) + 1) + L * ρ') *
          √(𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, Fin 2,
            fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
            (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)])) +
        8 * 4 * D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 2 / ((N : ℝ) + 1) *
          √(𝔼ρ⟨f (fun r => (σ r).1) ^ 2⟩[p, σ; ρ, Fin 2,
            fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
            (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
              gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)]) := by
  obtain ⟨c1, L1, hc1, hL1, H⟩ := exists_abs_interpPairTerm_le
  refine ⟨c1, L1, hc1, hL1, ?_⟩
  intro u w w₁ w₂ w₁₁ w₁₂ w₂₂ D hu hsymm
  obtain ⟨Kc, hKc, Hn⟩ := H hu hsymm
  refine ⟨Kc, hKc, ?_⟩
  intro N M k₀ k₁ k₂ J K hJ hK h01 h02 h12 v α r ρ' hα hρ' hc hD1 ρ _ _ s t q φ hs hcφ hsφ hv ht hq
    γ hγm hγ hr f
  have hP := hu.toPairPotential
  have hV := hu.toField (M := M) (1 / ((N : ℝ) + 1))
  have hPerm : ∀ π : Equiv.Perm (Fin M),
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1).map
        (fun g : Fin M → Fin N → ℝ => fun l => g (π l)) =
      Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1 :=
    fun π => gaussianRows_map_perm π
  have hS1 := integral_interpDerivative_eq_cavityBg (R := Fin 2) hV (ρ := ρ) hs hcφ hsφ t q
    (1 / ((N : ℝ) + 1)) v
    (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) f
  dsimp only at hS1
  rw [hS1]
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : Option (Option (Fin 2)) → Option (Option (Fin 2)) → ℝ,
      ∀ i j, T₁ i j = 𝔼νBg⟨f (fun r => (σ (some (some r))).1.1) *
          ((((σ i).1.1.2 : ℤ) : ℝ) * (((σ j).1.1.2 : ℤ) : ℝ) *
            (w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ i) k₀)
                (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ i) k₁) *
              w (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ j) k₀)
                (cavityFieldVecBg ∅ t q φ φ p.1 p.2 (σ j) k₂)))⟩[
          p, σ; ρ, Option (Option (Fin 2)), pairFieldEnergy (1 / ((N : ℝ) + 1)) u, ∅, t, q, φ, φ,
          (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] :=
    ⟨fun _ _ => _, fun _ _ => rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T₂ : Option (Option (Fin 2)) → Option (Option (Fin 2)) → ℝ,
      ∀ i j, T₂ i j = 𝔼ρ⟨f (fun r => (σ (some (some r))).1) *
          lastSpinKernel (σ i) (σ j)⟩[p, σ; ρ, Option (Option (Fin 2)),
          fun z => interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z], t,
          (smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
            gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)] :=
    ⟨fun _ _ => _, fun _ _ => rfl⟩
  exact abs_interpDerivative_le_of_pairTerms hP hs hcφ hsφ t q r v hv hPerm h01 h02 h12 f T₁ T₂
    hT₁ hT₂ (fun i j hij => Hn hJ hK h01 h02 h12 v hα hρ' hc hD1 hs.2 hcφ hsφ ht hq hγm hγ hr f
      T₁ T₂ hT₁ hT₂ i j hij)

end SpinGlasses
