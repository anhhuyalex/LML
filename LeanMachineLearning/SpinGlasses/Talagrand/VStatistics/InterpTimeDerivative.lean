/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.CountWithDensity
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.WithDensityTilted
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.FreeEnergyBase
public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.InterpMarginal
import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.SmartPathDerivative
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathAssembly

/-!
# Section 5.5, free energy: the smart-path time derivative of the interpolating system

Talagrand, *Spin Glasses* Vol. I, Proposition 5.2.2 and Corollary 5.2.3 transported to the
interpolating system (5.86)--(5.87). Convention: the repository's `N + 1` is the book's `N`.

At fixed quenched parameters `z` (the shared Gaussians of `θ_k`) and `b_i = √(1-s) z'_i √r` (the
external field), the smart path in the time `t` of the interpolating system is the smart-path
Gibbs measure of the *effective field energy* `V_eff` (`InterpMarginal`: the Gaussian layer `ξ̂`
integrated out) with the *external spin law* `ρ_b = count.withDensity (σ ↦ exp ∑_i σ_i b_i)`
(the external field absorbed into the base measure by `Measure.tilted_withDensity_exp`). Both
ingredients are already covered by the derivative stack for a general field energy and a general
finite spin law, so no integration by parts is redone here.

* `tilted_interpBase_interpEnergy_eq`: the Gibbs law of `interpEnergy` on `interpBase` is the Gibbs
  law of `V(S_{·,s})` on the product of the spin law with density `exp ∑ σ_i b_i` and `γ^M`;
* `extSpin[N, b]` (scoped notation): the external spin law `ρ_b` on the spins of the smart path,
  with the instances `IsFiniteMeasure` and `NeZero`;
* `interpEff[M, V, q, s, z]`, `interpEffPartial[M, V, V', q, s, z]` (scoped notations): the
  effective energy `V_eff` of the interpolating system and its first partials;
* `tilted_smartBase_extSpin`: tilting `ρ_b ⊗ γ^M` by `E` is tilting `count ⊗ γ^M` by
  `E + ∑_i σ_i b_i` (the external field is a spin energy);
* `SmartPathFieldPotential.interpEffectiveExplicit`: `V_eff` is a field energy with the explicit
  partials `effectiveFieldPartial`, constants `(B, D, D₂ + D²)`;
* `hasDerivAt_integral_integral_pi_interpEffective`: **Proposition 5.2.2** for the interpolating
  system: the derivative of `t ↦ ν_{t,s}(f)` for a spin-only observable `f`, as
  `(1/(N+1)) ∑_k ν_t(f pd(U_k)) − v ν_t(f pd(ε ε'))` with `U_k = ε ε' ∂_kV_eff(S) ∂_kV_eff(S')`;
* `smartPathFieldKernel_effectiveFieldPartial`: `U_k` is `c_k² ε ε'` times the product of the two
  Gibbs averages of `∂_kV` over the Gaussian layers of the two replicas (`c_k² = s`);
* `integral_integral_pi_interpEffective_le_exp_mul`: Grönwall, `ν_t(f) ≤ exp(2 n² (M D²/(N+1) +
  v)(1 - t)) ν_1(f)`;
* `integral_integral_pi_interpEffective_pairFieldEnergy_le_exp_mul`: **Corollary 5.2.3**,
  `ν_t(f) ≤ e^{4 n²} ν_1(f)` for the V-statistics energy under `D² α³ ≤ 1`, `v ≤ 1`
  (`v = s r` in the free-energy application).

The averages over `(z, b)` are in `InterpTimeDerivativeIntegrated`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace SpinGlasses

/-- **The external field of (5.87) is absorbed into the spin law.** At fixed disorder, the Gibbs
law of `interpEnergy` on `interpBase` is the Gibbs law of `V(S_{·,s})` on the product of the
spin law `count.withDensity (σ ↦ exp ∑_i σ_i b_i)`, `b_i = √(1-s) z'_i √r`, with the Gaussian law
of `ξ`. -/
theorem tilted_interpBase_interpEnergy_eq {N M : ℕ} (V : (Fin M → ℝ) → ℝ)
    (q r s : ℝ) (ω : InterpDisorder N M) :
    (interpBase N M).tilted (interpEnergy N M V q r s ω) =
      (((Measure.count : Measure (Fin (N + 1) → ℤˣ)).withDensity fun σ => ENNReal.ofReal
          (Real.exp (∑ i, ((σ i : ℤ) : ℝ) * (Real.sqrt (1 - s) * ω.2 i * Real.sqrt r)))).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (fun x => V (interpField N M q s ω x)) := by
  have hh : Measurable fun x : InterpState N M =>
      ∑ i, ((x.1 i : ℤ) : ℝ) * (Real.sqrt (1 - s) * ω.2 i * Real.sqrt r) :=
    (measurable_of_countable (fun σ : Fin (N + 1) → ℤˣ =>
      ∑ i, ((σ i : ℤ) : ℝ) * (Real.sqrt (1 - s) * ω.2 i * Real.sqrt r))).comp measurable_fst
  rw [prod_withDensity_left (measurable_of_countable _)]
  refine Eq.trans ?_ (Measure.tilted_withDensity_exp (interpBase N M) hh).symm
  congr 1
  funext x
  simp only [interpEnergy, mul_assoc, add_comm]

namespace InterpTimeNotation

/-- The external spin law `ρ_b = count.withDensity (σ ↦ exp ∑_i σ_i b_i)` on the spins
`(σ_{<N}, σ_N)` of the smart path (`b_i = √(1-s) z'_i √r`, see
`tilted_interpBase_interpEnergy_eq`). -/
scoped notation "extSpin[" N ", " b "]" =>
  Measure.withDensity (Measure.count : Measure (PerceptronSpin N)) fun σ : PerceptronSpin N =>
    ENNReal.ofReal (Real.exp (∑ i : Fin (N + 1),
      (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst σ) (Prod.snd σ) i : ℤˣ) : ℤ) : ℝ) *
        b i))

/-- The effective field energy `V_eff` of the interpolating system at fixed `(q, s, z)`
(`c = √s`, `Θ_k = √(1-s)(√q z_k + √(1-q) ξ̂_k)`, see `InterpMarginal`). -/
scoped notation "interpEff[" M ", " V ", " q ", " s ", " z "]" =>
  effectiveFieldEnergy V (fun _ : Fin M => Real.sqrt s)
    (fun (ξ : Fin M → ℝ) (k : Fin M) =>
      Real.sqrt (1 - s) * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k))
    (Measure.pi fun _ : Fin M => gaussianReal 0 1)

/-- The first partials of `interpEff[M, V, q, s, z]`: `√s` times Gibbs averages of `∂_kV`. -/
scoped notation "interpEffPartial[" M ", " V ", " V' ", " q ", " s ", " z "]" =>
  effectiveFieldPartial V V' (fun _ : Fin M => Real.sqrt s)
    (fun (ξ : Fin M → ℝ) (k : Fin M) =>
      Real.sqrt (1 - s) * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k))
    (Measure.pi fun _ : Fin M => gaussianReal 0 1)

end InterpTimeNotation

open scoped InterpTimeNotation

/-- The external spin law is a finite measure (the spin space is finite). -/
instance isFiniteMeasure_extSpin {N : ℕ} (b : Fin (N + 1) → ℝ) :
    IsFiniteMeasure (extSpin[N, b]) :=
  isFiniteMeasure_withDensity_ofReal Integrable.of_finite.2

/-- The external spin law is nonzero: every spin configuration has positive weight. -/
instance neZero_extSpin {N : ℕ} (b : Fin (N + 1) → ℝ) : NeZero (extSpin[N, b]) := ⟨by
  intro h
  have h0 := congrArg (fun μ : Measure (PerceptronSpin N) => μ Set.univ) h
  simp only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    FunLike.coe_zero, Pi.zero_apply] at h0
  rw [lintegral_count_fintype] at h0
  have hpos : (0 : ENNReal) < ∑ σ : PerceptronSpin N, ENNReal.ofReal (Real.exp (∑ i : Fin (N + 1),
      (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst σ) (Prod.snd σ) i : ℤˣ) : ℤ) : ℝ) *
        b i)) :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _))
      (Finset.single_le_sum (f := fun σ : PerceptronSpin N => ENNReal.ofReal (Real.exp
        (∑ i : Fin (N + 1), (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst σ) (Prod.snd σ)
          i : ℤˣ) : ℤ) : ℝ) * b i))) (fun _ _ => bot_le) (Finset.mem_univ ((fun _ => 1), 1)))
  exact hpos.ne' h0⟩

/-- **The external field is a spin energy.** Tilting the base law with the external spin law by
`E` is tilting the base law with the counting spin law by `E + ∑_i σ_i b_i`. -/
theorem tilted_smartBase_extSpin {N M : ℕ} (b : Fin (N + 1) → ℝ) {E : SmartPathState N M → ℝ} :
    (smartBase[extSpin[N, b], M]).tilted E =
      ((Measure.count : Measure (PerceptronSpin N)).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        fun x : SmartPathState N M => (∑ i : Fin (N + 1),
          (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst (Prod.fst x))
            (Prod.snd (Prod.fst x)) i : ℤˣ) : ℤ) : ℝ) * b i) + E x := by
  have hh : Measurable fun x : SmartPathState N M => ∑ i : Fin (N + 1),
      (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst (Prod.fst x))
        (Prod.snd (Prod.fst x)) i : ℤˣ) : ℤ) : ℝ) * b i :=
    (measurable_of_countable (fun σ : PerceptronSpin N => ∑ i : Fin (N + 1),
      (((Fin.snoc (α := fun _ : Fin (N + 1) => ℤˣ) (Prod.fst σ) (Prod.snd σ) i : ℤˣ) : ℤ) : ℝ) *
        b i)).comp measurable_fst
  rw [prod_withDensity_left (measurable_of_countable _)]
  exact Measure.tilted_withDensity_exp _ hh

/-- **The effective energy of the interpolating system is a field energy**, with the explicit
partials `effectiveFieldPartial` and `effectiveFieldPartial₂` and the constants
`(B, D, D₂ + D²)` (`s ≤ 1`, so that `|√s| ≤ 1`). This is the explicit form of
`SmartPathFieldPotential.interpEffective`. -/
theorem SmartPathFieldPotential.interpEffectiveExplicit {M : ℕ} {V : (Fin M → ℝ) → ℝ}
    {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {s : ℝ} (hs : s ≤ 1) (q : ℝ)
    (z : Fin M → ℝ) :
    SmartPathFieldPotential interpEff[M, V, q, s, z] interpEffPartial[M, V, V', q, s, z]
      (effectiveFieldPartial₂ V V' V'' (fun _ : Fin M => Real.sqrt s)
        (fun (ξ : Fin M → ℝ) (k : Fin M) =>
          Real.sqrt (1 - s) * (Real.sqrt q * z k + Real.sqrt (1 - q) * ξ k))
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)) B D (D₂ + D ^ 2) :=
  hV.effective (ν := Measure.pi fun _ : Fin M => gaussianReal 0 1)
    (fun _ => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.2 hs |>.trans_eq (by simp))
    (measurable_interpShift q s z)

/-- **Proposition 5.2.2 for the interpolating system.** At fixed quenched parameters `z` and `b`
(`b_i = √(1-s) z'_i √r`), for `0 < t < 1` and a spin-only observable `f` of `R` replicas,
`ν_t'(f) = (1/(N+1)) ∑_k ν_t(f pd(U_k)) − v ν_t(f pd(ε ε'))`, where `ν_t` is the smart-path
Gibbs average of the effective energy `V_eff` with the external spin law, `pd` is the two-replica
combination `replicaPairCombination` and `U_k = ε ε' ∂_kV_eff(S) ∂_kV_eff(S')`
(`smartPathFieldKernel_effectiveFieldPartial` for the factor `c_k² = s`). Here `v` is the variance
of the last field `y` (`v = s r` in the free-energy application) and `Pold` is any finite law of
the old couplings. It is the derivative stack applied to `V_eff` and `ρ_b`. -/
theorem hasDerivAt_integral_integral_pi_interpEffective {N M : ℕ} {R : Type*}
    [Fintype R] [LinearOrder R] {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {s : ℝ} (hs : s ≤ 1) (q : ℝ)
    (z : Fin M → ℝ) (b : Fin (N + 1) → ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) :
    HasDerivAt (fun t' => ∫ ω, ∫ x : R → SmartPathState N M, f (fun r => (x r).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, z] t' ω))
        ∂smartPathDisorder Pold v)
      (1 / ((N : ℝ) + 1) * ∑ k : Fin M, ∫ ω, replicaPairAverage
          ((smartBase[extSpin[N, b], M]).tilted
            (smartPathFieldEnergy interpEff[M, V, q, s, z] t ω))
          (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
          (smartPathFieldKernel interpEffPartial[M, V, V', q, s, z] t ω k)
          ∂(smartPathDisorder Pold v) -
        (v : ℝ) * ∫ ω, replicaPairAverage
          ((smartBase[extSpin[N, b], M]).tilted
            (smartPathFieldEnergy interpEff[M, V, q, s, z] t ω))
          (fun σ : R → SmartPathState N M => f (fun r => (σ r).1)) lastSpinKernel
          ∂(smartPathDisorder Pold v)) t :=
  hasDerivAt_integral_integral_pi_smartPathFieldEnergy_ibp ht (hV.interpEffectiveExplicit hs q z)
    v f

/-- **The kernel `U_k` of the effective energy** is `c_k² ε ε'` times the product of the two Gibbs
averages of `∂_kV` over the auxiliary variables of the two replicas: for the interpolating system
`c_k² = s`, and the two averages are over independent copies `ξ̂, ξ̂'` of the Gaussian layer. -/
theorem smartPathFieldKernel_effectiveFieldPartial {N M : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (V : (Fin M → ℝ) → ℝ) (V' : Fin M → (Fin M → ℝ) → ℝ) (c : Fin M → ℝ) (Θ : Ξ → Fin M → ℝ)
    (ν : Measure Ξ) (t : ℝ) (ω : SmartPathDisorder N M) (k : Fin M) (x y : SmartPathState N M) :
    smartPathFieldKernel (effectiveFieldPartial V V' c Θ ν) t ω k x y =
      c k ^ 2 * (((x.1.2 : ℤ) : ℝ) * ((y.1.2 : ℤ) : ℝ)) *
        ((∫ a, V' k (fun j => c j * smartPathField t ω x j + Θ a j)
            ∂ν.tilted (fun a => V fun j => c j * smartPathField t ω x j + Θ a j)) *
          ∫ a, V' k (fun j => c j * smartPathField t ω y j + Θ a j)
            ∂ν.tilted (fun a => V fun j => c j * smartPathField t ω y j + Θ a j)) := by
  rw [smartPathFieldKernel_eq, effectiveFieldPartial, effectiveFieldPartial]
  ring

/-- **Grönwall along the smart path for the interpolating system** (Corollary 5.2.3 with the
factor `s`), at fixed `(z, b)`. For `f ≥ 0` spin-only and `t ∈ [0, 1]`,
`ν_t(f) ≤ exp(2 n² (M D²/(N+1) + v)(1 - t)) ν_1(f)`, `n` the number of replicas. -/
theorem integral_integral_pi_interpEffective_le_exp_mul {N M : ℕ} {R : Type*} [Fintype R]
    [LinearOrder R] {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) {s : ℝ} (hs : s ≤ 1) (q : ℝ)
    (z : Fin M → ℝ) (b : Fin (N + 1) → ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, ∫ x : R → SmartPathState N M, f (fun r => (x r).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b], M]).tilted
          (smartPathFieldEnergy interpEff[M, V, q, s, z] t ω))
        ∂smartPathDisorder Pold v ≤
      Real.exp (2 * (Fintype.card R : ℝ) ^ 2 * (M * D ^ 2 / ((N : ℝ) + 1) + v) * (1 - t)) *
        ∫ ω, ∫ x : R → SmartPathState N M, f (fun r => (x r).1)
          ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b], M]).tilted
            (smartPathFieldEnergy interpEff[M, V, q, s, z] 1 ω))
          ∂smartPathDisorder Pold v :=
  integral_integral_pi_smartPathFieldEnergy_le_exp_mul (hV.interpEffectiveExplicit hs q z) v f
    hf0 ht

/-- **Corollary 5.2.3 for the interpolating system**, at fixed `(z, b)`: for the V-statistics
energy with `c = 1/(N+1)`, `D² α³ ≤ 1` (`α = M/(N+1)`), `s ≤ 1` and `v ≤ 1`, every spin-only
`f ≥ 0` of `n` replicas satisfies `ν_t(f) ≤ e^{4 n²} ν_1(f)` for `t ∈ [0, 1]`. -/
theorem integral_integral_pi_interpEffective_pairFieldEnergy_le_exp_mul {N M : ℕ} {R : Type*}
    [Fintype R] [LinearOrder R] {u w w₁ : ℝ → ℝ → ℝ} {D : ℝ} (hu : PairPotential u w w₁ D)
    (hα : D ^ 2 * ((M : ℝ) / ((N : ℝ) + 1)) ^ 3 ≤ 1) {s : ℝ} (hs : s ≤ 1) (q : ℝ)
    (z : Fin M → ℝ) (b : Fin (N + 1) → ℝ) {v : ℝ≥0} (hv : (v : ℝ) ≤ 1)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (f : (R → PerceptronSpin N) → ℝ) (hf0 : ∀ σ, 0 ≤ f σ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, ∫ x : R → SmartPathState N M, f (fun r => (x r).1)
        ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b], M]).tilted
          (smartPathFieldEnergy
            interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z] t ω))
        ∂smartPathDisorder Pold v ≤
      Real.exp (4 * (Fintype.card R : ℝ) ^ 2) *
        ∫ ω, ∫ x : R → SmartPathState N M, f (fun r => (x r).1)
          ∂(Measure.pi fun _ : R => (smartBase[extSpin[N, b], M]).tilted
            (smartPathFieldEnergy
              interpEff[M, pairFieldEnergy (1 / ((N : ℝ) + 1)) u, q, s, z] 1 ω))
          ∂smartPathDisorder Pold v :=
  (integral_integral_pi_interpEffective_le_exp_mul (hu.toField (1 / ((N : ℝ) + 1))) hs q z b v f
    hf0 ht).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (gronwall_exponent_pairFieldEnergy_le _ hα hv ht))
      (integral_nonneg fun _ => integral_nonneg fun _ => hf0 _))

end SpinGlasses
