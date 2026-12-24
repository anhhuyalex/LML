/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityGaussianCoordinates
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldSteinOfField

/-!
# Lemma 5.3.2 for observables of the interpolated fields

Talagrand, Section 5.3. `CavityIBP` derives the identity for an observable `f` of the spins only
as the special case of this file with vanishing field partials. The bounds (5.37) and
Theorem 5.4.3 need observables that also depend on the interpolated fields `S̃_k`, `k ∈ J`, of
the replicas, such as `w(S¹₀, S¹₁) w(S²₀, S²₂)`. This file handles any observable `Φ(σ⃗, S̃⃗)` of
the spins and the field vectors of the replicas that is bounded with bounded first and second
field partials (`ReplicaFieldObservable`).

The derivative (`hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field`, in
`CavityDerivative`) is the expected first field derivative of the Gibbs average in the direction of
the field speed `dS̃_k/ds = −sin s S_{k,t} + cos s θ_k`. For each `k ∈ J` this speed is a
combination of standard Gaussian coordinates: the quenched ones `g_{k,j}` and `z_k`, and the
auxiliary ones `ξ_k` and `ξ̂_k` of the one-replica law. The general
integration by parts for a Gaussian vector field,
`ProbabilityTheory.integral_fieldFirstDeriv_comp_field_eq_integral_fieldCrossTerm`, integrates all
of them by parts. The same-replica parts cancel because `S_{k,t}` and `θ_k` have variance one, and
what remains is the cross-replica part `MeasureTheory.fieldCrossTerm` with the covariance kernel
`sin s cos s (q − R^t)`.

The fields of the removed constraints `k ∈ J` have the angle `ψ`; the other fields have a fixed
background angle `φ` (`cavityFieldVecBg`, `InterpCavityPath`) and the spins have any finite nonzero
law `ρ`. The fields off `J` do not move under the integration by parts, so the kernel stays
`sin ψ cos ψ (q − R^t)` and nothing depends on `φ` or `ρ`; the cavity of Section 5.3 is the case
`φ = 0`, `ρ = count`, stated as corollaries with the old names.

## Main statements

* `SpinGlasses.ReplicaFieldObservable`: the hypotheses on the observable.
* `SpinGlasses.replicaFieldObservable_of_spin`: an observable of the spins alone, with vanishing
  field partials.
* `SpinGlasses.integral_fieldFirstDeriv_cavityBg_eq`: one removed constraint `k ∈ J`.
* `SpinGlasses.hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field_eq`: Lemma 5.3.2
  for observables of the interpolated fields, with a background angle and a spin law;
  `…cavityFieldEnergy_field_eq` is the case `φ = 0`, `ρ = count`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Finset
open scoped NNReal SpinGlasses.CavityCoordinateNotation

namespace SpinGlasses

variable {N M : ℕ}

/-- **A bounded observable of the field vectors of the replicas, with bounded first and second
field partials.** `Φ x Y` depends on a parameter `x` (for the cavity, the spins of the replicas) and
on the field vectors `Y r : ι → ℝ` of the replicas `r`. `Φ x` is differentiable with partials
`Φ' k r` (coordinate `k` of the field of the replica `r`). Along every line that moves the
coordinate `k` of all fields at once, `Φ' k r₀` has the derivative `∑_r c_r Φ'' k r₀ r`. -/
structure ReplicaFieldObservable {X R ι : Type*} [MeasurableSpace X] [Fintype R] [Fintype ι]
    [DecidableEq ι] (Φ : X → (R → ι → ℝ) → ℝ) (Φ' : ι → R → X → (R → ι → ℝ) → ℝ)
    (Φ'' : ι → R → R → X → (R → ι → ℝ) → ℝ) (C C' C'' : ℝ) : Prop where
  measurable : Measurable (uncurry Φ)
  measurable_partial : ∀ k r, Measurable (uncurry (Φ' k r))
  measurable_partial₂ : ∀ k r r', Measurable (uncurry (Φ'' k r r'))
  abs_le : ∀ x Y, |Φ x Y| ≤ C
  abs_partial_le : ∀ k r x Y, |Φ' k r x Y| ≤ C'
  abs_partial₂_le : ∀ k r r' x Y, |Φ'' k r r' x Y| ≤ C''
  hasFDerivAt : ∀ x Y, HasFDerivAt (Φ x) (∑ r, ∑ k, Φ' k r x Y •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R => ι → ℝ) r)) Y
  hasDerivAt_partial : ∀ k r₀ x Y (c : R → ℝ), HasDerivAt
    (fun τ => Φ' k r₀ x fun r => update (Y r) k (Y r k + c r * τ)) (∑ r, c r * Φ'' k r₀ r x Y) 0

/-- The velocity of the line that moves the coordinate `k` of every field `Y r` with speed `c r`. -/
theorem hasDerivAt_update_add_mul {R ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : R → ι → ℝ) (k : ι) (c : R → ℝ) :
    HasDerivAt (fun τ : ℝ => fun r => update (Y r) k (Y r k + c r * τ))
      (fun r => Pi.single k (c r)) 0 := by
  refine hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun k' => ?_
  rcases eq_or_ne k' k with rfl | hk
  · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (c r)).const_add (Y r k')
  · simpa [hk] using hasDerivAt_const (0 : ℝ) (Y r k')

/-- Along a line that moves the coordinate `k` of every field, the derivative of a
`ReplicaFieldObservable` is `∑_r c_r Φ'_{k,r}`. -/
theorem ReplicaFieldObservable.hasDerivAt_line {X R ι : Type*} [MeasurableSpace X] [Fintype R]
    [Fintype ι] [DecidableEq ι] {Φ : X → (R → ι → ℝ) → ℝ} {Φ' : ι → R → X → (R → ι → ℝ) → ℝ}
    {Φ'' : ι → R → R → X → (R → ι → ℝ) → ℝ} {C C' C'' : ℝ}
    (h : ReplicaFieldObservable Φ Φ' Φ'' C C' C'') (k : ι) (x : X) (Y : R → ι → ℝ)
    (c : R → ℝ) :
    HasDerivAt (fun τ => Φ x fun r => update (Y r) k (Y r k + c r * τ)) (∑ r, c r * Φ' k r x Y)
      0 := by
  refine (HasFDerivAt.comp_hasDerivAt_of_eq 0 (h.hasFDerivAt x Y)
    (hasDerivAt_update_add_mul Y k c) (by simp)).congr_deriv ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- **A bounded measurable observable of the spins alone is a `ReplicaFieldObservable`.** If the
observable `x ↦ f x` does not depend on the field vectors `Y`, all its field partials vanish. This
is the case of vanishing partials of `ReplicaFieldObservable`, of which
`replicaFieldObservable_const` is the case of a constant `f`. -/
theorem replicaFieldObservable_of_spin {X R ι : Type*} [MeasurableSpace X] [Fintype R]
    [Fintype ι] [DecidableEq ι] {f : X → ℝ} (hf : Measurable f) {C : ℝ}
    (hfb : ∀ x, |f x| ≤ C) :
    ReplicaFieldObservable (fun (x : X) (_ : R → ι → ℝ) => f x)
      (fun _ _ _ _ => 0) (fun _ _ _ _ _ => 0) C 0 0 where
  measurable := hf.comp measurable_fst
  measurable_partial := fun _ _ => measurable_const
  measurable_partial₂ := fun _ _ _ => measurable_const
  abs_le := fun x _ => hfb x
  abs_partial_le := fun _ _ _ _ => by simp
  abs_partial₂_le := fun _ _ _ _ _ => by simp
  hasFDerivAt := fun x Y => by
    simpa only [zero_smul, Finset.sum_const_zero] using hasFDerivAt_const (f x) Y
  hasDerivAt_partial := fun _ _ _ _ _ => by
    simpa only [mul_zero, Finset.sum_const_zero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- **One field of the second interpolation, for an observable of the fields.** For a finite
nonzero spin law `ρ`, `k ∈ J`, `t, q ∈ [0, 1]`, any background angle `φ` and an observable
`Φ(σ⃗, S̃⃗)` of the spins and of the field vectors of the replicas, with partials `Φ'_r`,
`Φ''_{r r'}` in the coordinate `k`, the expected first field derivative of the Gibbs average in the
direction of the speed `dS̃_k/ds` is integrable, and its expectation is the expected cross-replica
part `fieldCrossTerm` with kernel `sin s cos s (q − R^t)`. The fields off `J` (in particular the
background angle `φ`) do not move under the integration by parts. -/
theorem integral_fieldFirstDeriv_cavityBg_eq {R : Type*} [Fintype R] [DecidableEq R]
    {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {V : (Fin M → ℝ) → ℝ}
    {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {J : Finset (Fin M)} {k : Fin M}
    (hk : k ∈ J) (hV : ∀ S r, HasDerivAt (fun r => V (update S k r)) (V' k (update S k r)) r)
    (hV' : ∀ S r, HasDerivAt (fun r => V' k (update S k r)) (V'' k (update S k r)) r)
    (hVm : Measurable V) (hV'm : Measurable (V' k)) (hV''m : Measurable (V'' k)) {B D D₂ : ℝ}
    (hB : ∀ S, V S ≤ B) (hD : ∀ S, |V' k S| ≤ D) (hD₂ : ∀ S, |V'' k S| ≤ D₂) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (φ s : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hPold : ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)))
    (hPoldi : ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold)
    {Φ : (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ}
    {Φ' : R → (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ}
    {Φ'' : R → R → (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ}
    (hΦ : Measurable (uncurry Φ)) (hΦ' : ∀ r, Measurable (uncurry (Φ' r)))
    (hΦ'' : ∀ r r', Measurable (uncurry (Φ'' r r'))) {C C' C'' : ℝ}
    (hΦb : ∀ x Y, |Φ x Y| ≤ C) (hΦ'b : ∀ r x Y, |Φ' r x Y| ≤ C')
    (hΦ''b : ∀ r r' x Y, |Φ'' r r' x Y| ≤ C'')
    (hΦd : ∀ x Y (c : R → ℝ), HasDerivAt (fun τ => Φ x fun r => update (Y r) k (Y r k + c r * τ))
      (∑ r, c r * Φ' r x Y) 0)
    (hΦ'd : ∀ r₀ x Y (c : R → ℝ), HasDerivAt
      (fun τ => Φ' r₀ x fun r => update (Y r) k (Y r k + c r * τ)) (∑ r, c r * Φ'' r₀ r x Y) 0) :
    Integrable (fun p => ((∫ σ, ∑ r, Φ' r (fun r => (σ r).1.1)
          (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r)) *
          cavityFieldDeriv J t q s p.1 p.2 (σ r) k
          ∂(Measure.pi fun _ : R => ((smartBase[ρ, M]).prod
            (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
              (cavityFieldEnergyBg V J t q φ s p.1 p.2))) +
        replicaDiff (((smartBase[ρ, M]).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergyBg V J t q φ s p.1 p.2))
          (fun σ => Φ (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r)))
          (fun x => V' k (cavityFieldVecBg J t q φ s p.1 p.2 x) *
            cavityFieldDeriv J t q s p.1 p.2 x k)))
      ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) ∧
    ∫ p, ((∫ σ, ∑ r, Φ' r (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r)) *
          cavityFieldDeriv J t q s p.1 p.2 (σ r) k
          ∂(Measure.pi fun _ : R => ((smartBase[ρ, M]).prod
            (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
              (cavityFieldEnergyBg V J t q φ s p.1 p.2))) +
        replicaDiff (((smartBase[ρ, M]).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergyBg V J t q φ s p.1 p.2))
          (fun σ => Φ (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r)))
          (fun x => V' k (cavityFieldVecBg J t q φ s p.1 p.2 x) *
            cavityFieldDeriv J t q s p.1 p.2 x k))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) =
      ∫ p, fieldCrossTerm (((smartBase[ρ, M]).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergyBg V J t q φ s p.1 p.2))
          (fun σ => Φ (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r)))
          (fun r σ => Φ' r (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r)))
          (fun r r' σ => Φ'' r r' (fun r => (σ r).1.1)
            (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r)))
          (fun x => V' k (cavityFieldVecBg J t q φ s p.1 p.2 x))
          (fun x y => Real.sin s * Real.cos s *
            (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
  have : NeZero ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    Measure.prod.instNeZero
  obtain ⟨Bb, hc, hs, hn⟩ := exists_abs_cavitySlope_le N t q s
  have key := integral_fieldFirstDeriv_comp_field_eq_integral_fieldCrossTerm
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (S := fun p x => cavityFieldVecBg J t q φ s p.1 p.2 x)
    (π := fun x : SmartPathState N M × (Fin M → ℝ) => x.1.1)
    (h := fun p σ => ((σ.2 : ℤ) : ℝ) * √(1 - t) * p.1.2)
    (I := (Fin N ⊕ Unit) ⊕ Unit) (L := Unit ⊕ Unit)
    (c := Sum.elim (fun j p => quenchedCoord[k, j, p]) fun _ p => p.2 k)
    (upd := Sum.elim (fun j p τ => quenchedLine[k, j, p, τ]) fun _ p τ => (p.1, update p.2 k τ))
    (b := Sum.elim (fun j σ => Real.cos s * cavityCoef N t σ j) fun _ _ => Real.sin s * √q)
    (β := Sum.elim (fun j σ => -Real.sin s * cavityCoef N t σ j) fun _ _ => Real.cos s * √q)
    (d := Sum.elim (fun _ x => x.1.2 k) fun _ x => x.2 k)
    (updb := Sum.elim (fun _ x τ => ((x.1.1, update x.1.2 k τ), x.2)) fun _ x τ =>
      (x.1, update x.2 k τ))
    (b' := Sum.elim (fun _ _ => Real.cos s * √((1 - t) / (N + 1))) fun _ _ => Real.sin s * √(1 - q))
    (β' := Sum.elim (fun _ _ => -Real.sin s * √((1 - t) / (N + 1)))
      fun _ _ => Real.cos s * √(1 - q))
    (measurable_cavityFieldVecBg (N := N) J t q φ s) (by fun_prop) (by fun_prop)
    (fun p => (exists_abs_le_of_finite _).imp fun _ h σ => (le_abs_self _).trans (h σ)) hVm hV'm
    hV''m hV hV' hB hD hD₂ hΦ hΦ' hΦ'' hΦb hΦ'b hΦ''b hΦd hΦ'd
    (Sum.rec (isStdGaussianCoord_cavityQuenchedCoord v hPold) fun _ =>
      isStdGaussianCoord_cavity_z Pold v k)
    (Sum.rec (integrable_cavityQuenchedCoord v hPoldi) fun _ => integrable_cavity_z Pold v k)
    (Sum.rec (cavityQuenchedUpdate_self k) fun _ p => by simp)
    (Sum.rec (fun j p τ => by simp [(cavityQuenchedUpdate_snd_fst k j p τ).1]) fun _ _ _ => rfl)
    (by rintro (j | _) <;> exact measurable_of_finite _)
    (by rintro (j | _) <;> exact measurable_of_finite _)
    (Sum.rec hc.1 fun _ _ => hs.1) (Sum.rec hn.1 fun _ _ => hc.2.1)
    (Sum.rec (fun j p x => ⟨_, fun τ => cavityFieldVecBg_cavityQuenchedUpdate hk t q φ s j p τ x⟩)
      fun _ p x => ⟨_, fun τ => cavityFieldVecBg_update_z hk t q φ s p.1 p.2 τ x⟩)
    (Sum.rec (fun _ => isStdGaussianCoord_cavityBase_xi k) fun _ =>
      isStdGaussianCoord_cavityBase_xiHat k)
    (Sum.rec (fun _ => integrable_cavityBase_xi (ρ := ρ) k) fun _ =>
      integrable_cavityBase_xiHat (ρ := ρ) k)
    (by rintro (_ | _) x <;> simp) (by rintro (_ | _) x τ <;> rfl)
    (by rintro (_ | _) <;> exact measurable_const) (by rintro (_ | _) <;> exact measurable_const)
    (Sum.rec (fun _ _ => hc.2.2.1) fun _ _ => hs.2) (Sum.rec (fun _ _ => hn.2) fun _ _ => hc.2.2.2)
    (Sum.rec (fun _ p x => ⟨_, fun τ => cavityFieldVecBg_update_xi hk t q φ s p.1 p.2 _ _ x.2 τ⟩)
      fun _ p x => ⟨_, fun τ => cavityFieldVecBg_update_xiHat hk t q φ s p.1 p.2 x.1 x.2 τ⟩)
    (cavityFieldDeriv_eq_sum_coordinates hk t q s)
    (Γ := fun σ τ => Real.sin s * Real.cos s * (q - cavityCoef N t σ ⬝ᵥ cavityCoef N t τ))
    (fun σ τ => by
      rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
      exact (sum_cavitySlope_mul_cavitySpeed hq.1 t s σ τ).symm)
    (fun σ => by
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
      exact cavitySlope_mul_cavitySpeed_self ht hq.2 s σ)
  exact key

/-- **Lemma 5.3.2 for observables of the interpolated fields, with a background angle and a spin
law.** For a finite nonzero spin law `ρ`, a field energy `V` (`SmartPathFieldPotential`),
`t, q ∈ [0, 1]`, old rows whose entries in the rows `k ∈ J` are integrable standard Gaussian
coordinates, and an observable `Φ(σ⃗, S̃⃗)` of the spins and of the field vectors of the replicas
(`ReplicaFieldObservable`), the derivative of the quenched replica average along the angle `ψ` on
`J` (the background angle `φ` off `J`) is the sum over `k ∈ J` of the cross-replica parts of the
second field derivatives, with the kernel `sin ψ cos ψ (q − R^t)`. -/
theorem hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field_eq {R : Type*}
    [Fintype R] [DecidableEq R] {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ]
    {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) (J : Finset (Fin M)) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (φ : ℝ) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hPold : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)))
    (hPoldi : ∀ k ∈ J, ∀ i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold)
    {Φ : (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ}
    {Φ' : Fin M → R → (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ}
    {Φ'' : Fin M → R → R → (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ} {C C' C'' : ℝ}
    (hΦ : ReplicaFieldObservable Φ Φ' Φ'' C C' C'') (ψ : ℝ) :
    HasDerivAt (fun ψ => ∫ p, ∫ σ, Φ (fun r => (σ r).1.1)
        (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r)) ∂(Measure.pi fun _ : R =>
          ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergyBg V J t q φ ψ p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)))
      (∑ k ∈ J, ∫ p, fieldCrossTerm (((smartBase[ρ, M]).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergyBg V J t q φ ψ p.1 p.2))
          (fun σ => Φ (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r)))
          (fun r σ => Φ' k r (fun r => (σ r).1.1)
            (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r)))
          (fun r r' σ => Φ'' k r r' (fun r => (σ r).1.1)
            (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r)))
          (fun x => V' k (cavityFieldVecBg J t q φ ψ p.1 p.2 x))
          (fun x y => Real.sin ψ * Real.cos ψ *
            (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) ψ := by
  have : NeZero ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    Measure.prod.instNeZero
  have hspm : Measurable fun σ : R → SmartPathState N M × (Fin M → ℝ) => fun r => (σ r).1.1 := by
    fun_prop
  have hsp2 : Measurable fun p : (R → SmartPathState N M × (Fin M → ℝ)) × (R → Fin M → ℝ) =>
      ((fun r => (p.1 r).1.1), p.2) := (hspm.comp measurable_fst).prodMk measurable_snd
  have h := hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field (ρ := ρ)
    hV.hasFDerivAt hV.abs_le (le_max_right D 0) J (fun k _ => hV.measurable_partial k)
    (fun k _ S => (hV.abs_partial_le k S).trans (le_max_left _ _)) t q φ v
    (fun k hk i => (hPoldi k hk i).abs) (Φ := fun σ Y => Φ (fun r => (σ r).1.1) Y)
    (Φ' := fun k r σ Y => Φ' k r (fun r => (σ r).1.1) Y) (hΦ.measurable.comp hsp2)
    (fun k _ r => (hΦ.measurable_partial k r).comp hsp2) (fun σ Y => hΦ.abs_le _ Y)
    (fun k _ r σ Y => hΦ.abs_partial_le k r _ Y) (fun σ Y => hΦ.hasFDerivAt _ Y) ψ
  have hk (k : Fin M) (hk : k ∈ J) := integral_fieldFirstDeriv_cavityBg_eq (ρ := ρ) hk
    (fun S r => hV.hasDerivAt_comp_update S k r)
    (fun S r => hV.hasDerivAt_partial_comp_update S k r) hV.measurable (hV.measurable_partial k)
    (hV.measurable_partial₂ k) hV.le (hV.abs_partial_le k) (hV.abs_partial₂_le k) ht hq φ ψ v
    (hPold k hk) (hPoldi k hk) hΦ.measurable (hΦ.measurable_partial k) (hΦ.measurable_partial₂ k)
    hΦ.abs_le (hΦ.abs_partial_le k) (hΦ.abs_partial₂_le k) (hΦ.hasDerivAt_line k)
    (hΦ.hasDerivAt_partial k)
  refine h.congr_deriv (Eq.trans ?_ (Finset.sum_congr rfl fun k hk' => (hk k hk').2))
  rw [← integral_finsetSum _ fun k hk' => (hk k hk').1]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  -- one disorder: split the speed of all fields into the speeds of the fields `k ∈ J`
  have hzabs (k : Fin M) : Integrable (fun z : Fin M → ℝ => |z k|)
      (Measure.pi fun _ : Fin M => gaussianReal 0 1) :=
    integrable_abs_eval_pi_gaussianReal 0 1 k
  have hEs := measurable_cavityFieldEnergyBg_slice hV.measurable J t q φ ψ p
  have hEle := ae_of_all ((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    fun x => cavityFieldEnergyBg_le hV.le J t q φ ψ p.1 p.2 x
  have := isProbabilityMeasure_tilted_of_ae_le hEs.aemeasurable hEle
  have hYs := measurable_cavityFieldVecBg_slice J t q φ ψ p
  have hcfd (k : Fin M) : Integrable (fun x => cavityFieldDeriv J t q ψ p.1 p.2 x k)
      (((smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
        (cavityFieldEnergyBg V J t q φ ψ p.1 p.2)) := by
    refine integrable_tilted_of_ae_le hEs.aemeasurable hEle (Integrable.mono' ((integrable_const
      ((Real.sqrt (N + 1 : ℕ))⁻¹ * ∑ i, |p.1.1.1 k i| + Real.sqrt (t / (N + 1)) * |p.1.1.2 k| +
        Real.sqrt q * |p.2 k|)).add ((((integrable_abs_snd_smartPathBase k).comp_fst
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).const_mul
            (Real.sqrt ((1 - t) / (N + 1)))).add
          (((hzabs k).comp_snd (smartBase[ρ, M])).const_mul (Real.sqrt (1 - q)))))
      (Measurable.of_uncurry_left (f := fun (p : SmartPathDisorder N M × (Fin M → ℝ)) x =>
        cavityFieldDeriv J t q ψ p.1 p.2 x k)
        (measurable_cavityFieldDeriv J t q ψ k)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_))
    rw [Real.norm_eq_abs]
    exact abs_cavityFieldDeriv_le J t q ψ p.1 p.2 x k
  have hFm : Measurable fun σ : R → SmartPathState N M × (Fin M → ℝ) =>
      Φ (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r)) :=
    hΦ.measurable.comp (hspm.prodMk (Measurable.of_eval fun r => hYs.comp (measurable_pi_apply r)))
  have hF'm (k : Fin M) (r : R) : Measurable fun σ : R → SmartPathState N M × (Fin M → ℝ) =>
      Φ' k r (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r)) :=
    (hΦ.measurable_partial k r).comp
      (hspm.prodMk (Measurable.of_eval fun r => hYs.comp (measurable_pi_apply r)))
  have e1 : (fun σ : R → SmartPathState N M × (Fin M → ℝ) => ∑ r, ∑ k ∈ J,
      Φ' k r (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r)) *
        cavityFieldDeriv J t q ψ p.1 p.2 (σ r) k) = fun σ => ∑ k ∈ J, ∑ r,
      Φ' k r (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ ψ p.1 p.2 (σ r)) *
        cavityFieldDeriv J t q ψ p.1 p.2 (σ r) k := funext fun σ => Finset.sum_comm
  have e2 : cavityFieldEnergyBgDeriv V' J t q φ ψ p.1 p.2 = fun x =>
      ∑ k ∈ J, V' k (cavityFieldVecBg J t q φ ψ p.1 p.2 x) *
        cavityFieldDeriv J t q ψ p.1 p.2 x k := rfl
  dsimp only
  rw [e1, e2, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ =>
      (integrable_comp_eval (i := r) (hcfd k)).bdd_mul (hF'm k r).aestronglyMeasurable
        (ae_of_all _ fun σ => hΦ.abs_partial_le k r _ _),
    replicaDiff_finset_sum _ _ hFm.aestronglyMeasurable (fun σ => hΦ.abs_le _ _) J
      (fun k x => V' k (cavityFieldVecBg J t q φ ψ p.1 p.2 x) *
        cavityFieldDeriv J t q ψ p.1 p.2 x k)
      fun k _ => (hcfd k).bdd_mul
        ((hV.measurable_partial k).comp hYs).aestronglyMeasurable
        (ae_of_all _ fun x => hV.abs_partial_le k _), ← Finset.sum_add_distrib]

/-- **Lemma 5.3.2 for observables of the interpolated fields.** For a field energy `V`
(`SmartPathFieldPotential`), `t, q ∈ [0, 1]`, old rows whose entries in the rows `k ∈ J` are
integrable standard Gaussian coordinates, and an observable `Φ(σ⃗, S̃⃗)` of the spins and of the
interpolated field vectors of the replicas (`ReplicaFieldObservable`), the derivative of the
quenched replica average along the angle `s` is the sum over `k ∈ J` of the cross-replica parts of
the second field derivatives, with kernel `sin s cos s (q − R^t)`. This is the case `φ = 0`,
`ρ = count` of `hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field_eq`. -/
theorem hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_field_eq {R : Type*} [Fintype R]
    [DecidableEq R] {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}
    (hV : SmartPathFieldPotential V V' V'' B D D₂) (J : Finset (Fin M)) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
    (hPold : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)))
    (hPoldi : ∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold)
    {Φ : (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ}
    {Φ' : Fin M → R → (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ}
    {Φ'' : Fin M → R → R → (R → PerceptronSpin N) → (R → Fin M → ℝ) → ℝ} {C C' C'' : ℝ}
    (hΦ : ReplicaFieldObservable Φ Φ' Φ'' C C' C'') (s : ℝ) :
    HasDerivAt (fun s => ∫ p, ∫ σ, Φ (fun r => (σ r).1.1)
        (fun r => cavityFieldVec J t q s p.1 p.2 (σ r)) ∂(Measure.pi fun _ : R =>
          ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergy V J t q s p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)))
      (∑ k ∈ J, ∫ p, fieldCrossTerm (((smartPathBase N M).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergy V J t q s p.1 p.2))
          (fun σ => Φ (fun r => (σ r).1.1) (fun r => cavityFieldVec J t q s p.1 p.2 (σ r)))
          (fun r σ => Φ' k r (fun r => (σ r).1.1) (fun r => cavityFieldVec J t q s p.1 p.2 (σ r)))
          (fun r r' σ => Φ'' k r r' (fun r => (σ r).1.1)
            (fun r => cavityFieldVec J t q s p.1 p.2 (σ r)))
          (fun x => V' k (cavityFieldVec J t q s p.1 p.2 x))
          (fun x y => Real.sin s * Real.cos s *
            (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) s := by
  have eV : ∀ s, cavityFieldVec (N := N) J t q s = cavityFieldVecBg J t q 0 s := fun s =>
    funext fun ω => funext fun z => funext fun x => cavityFieldVec_eq_bg J t q s ω z x
  have eE : ∀ s, cavityFieldEnergy (N := N) V J t q s = cavityFieldEnergyBg V J t q 0 s :=
    fun s =>
    funext fun ω => funext fun z => funext fun x => cavityFieldEnergy_eq_bg V J t q s ω z x
  simp only [eV, eE]
  exact hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergyBg_field_eq (ρ := Measure.count)
    hV J ht hq 0 v hPold (fun k _ => hPoldi k) hΦ s

end SpinGlasses
