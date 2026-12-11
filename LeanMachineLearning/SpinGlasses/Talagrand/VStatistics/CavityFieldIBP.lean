/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityGaussianCoordinates
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldStein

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
auxiliary ones `ξ_k` and `ξ̂_k` of the one-replica law. The abstract assembly
`ProbabilityTheory.integral_fieldFirstDeriv_eq_integral_fieldCrossTerm` integrates all of them by
parts. The same-replica parts cancel because `S_{k,t}` and `θ_k` have variance one, and what
remains is the cross-replica part `MeasureTheory.fieldCrossTerm` with the covariance kernel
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

/-- Along a line that moves the coordinate `k` of every field, the derivative of a
`ReplicaFieldObservable` is `∑_r c_r Φ'_{k,r}`. -/
theorem ReplicaFieldObservable.hasDerivAt_line {X R ι : Type*} [MeasurableSpace X] [Fintype R]
    [Fintype ι] [DecidableEq ι] {Φ : X → (R → ι → ℝ) → ℝ} {Φ' : ι → R → X → (R → ι → ℝ) → ℝ}
    {Φ'' : ι → R → R → X → (R → ι → ℝ) → ℝ} {C C' C'' : ℝ}
    (h : ReplicaFieldObservable Φ Φ' Φ'' C C' C'') (k : ι) (x : X) (Y : R → ι → ℝ)
    (c : R → ℝ) :
    HasDerivAt (fun τ => Φ x fun r => update (Y r) k (Y r k + c r * τ)) (∑ r, c r * Φ' k r x Y)
      0 := by
  have hγ : HasDerivAt (fun τ : ℝ => fun r => update (Y r) k (Y r k + c r * τ))
      (fun r => Pi.single k (c r)) 0 := by
    refine hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun k' => ?_
    rcases eq_or_ne k' k with rfl | hk
    · simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (c r)).const_add (Y r k')
    · simpa [hk] using hasDerivAt_const (0 : ℝ) (Y r k')
  refine (HasFDerivAt.comp_hasDerivAt_of_eq 0 (h.hasFDerivAt x Y) hγ (by simp)).congr_deriv ?_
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
    Measure.prod.instNeZero _ _
  obtain ⟨Bb, hBb⟩ : ∃ Bb : ℝ, Bb = (Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1)) +
      Real.sqrt q + Real.sqrt ((1 - t) / (N + 1)) + Real.sqrt (1 - q) := ⟨_, rfl⟩
  have hcb0 : 0 ≤ (Real.sqrt (N + 1 : ℕ))⁻¹ := by positivity
  have hcb1 := Real.sqrt_nonneg (t / (N + 1))
  have hq0 := Real.sqrt_nonneg q
  have hc₂0 := Real.sqrt_nonneg ((1 - t) / (N + 1))
  have hq'0 := Real.sqrt_nonneg (1 - q)
  have hYm := measurable_cavityFieldVecBg (N := N) J t q φ s
  -- measurability of the observables
  have hspm : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) => fun r => (p.2 r).1.1 := by
    fun_prop
  have hflm : Measurable fun p : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      (R → SmartPathState N M × (Fin M → ℝ)) =>
      fun r => cavityFieldVecBg J t q φ s p.1.1 p.1.2 (p.2 r) :=
    Measurable.of_eval fun r => measurable_cavityFieldVecBg_comp J t q φ s (by fun_prop)
      (by fun_prop) (by fun_prop)
  -- bounds of the slopes
  have hle1 {x y : ℝ} (hx : |x| ≤ 1) : |x * y| ≤ |y| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hx
  have hcos := Real.abs_cos_le_one s
  have hsin : |-Real.sin s| ≤ 1 := by rw [abs_neg]; exact Real.abs_sin_le_one s
  have hsin' := Real.abs_sin_le_one s
  have hcc (x : SmartPathState N M × (Fin M → ℝ)) (j : Fin N ⊕ Unit) :
      |cavityCoef N t x.1.1 j| ≤ Bb := (abs_cavityCoef_le t x.1.1 j).trans (by linarith)
  have hsq : |Real.sqrt q| ≤ Bb := by rw [abs_of_nonneg hq0]; linarith
  have hsc₂ : |Real.sqrt ((1 - t) / (N + 1))| ≤ Bb := by rw [abs_of_nonneg hc₂0]; linarith
  have hsq' : |Real.sqrt (1 - q)| ≤ Bb := by rw [abs_of_nonneg hq'0]; linarith
  -- derivatives along lines of the field vector
  have hEline (p : SmartPathDisorder N M × (Fin M → ℝ)) (a₀ : SmartPathState N M × (Fin M → ℝ))
      {g : ℝ → SmartPathDisorder N M × (Fin M → ℝ)} {e : ℝ → SmartPathState N M × (Fin M → ℝ)}
      (hg : ∀ τ, (g τ).1.2 = p.1.2) (he : ∀ τ, (e τ).1.1.2 = a₀.1.1.2) {bx A : ℝ}
      (hA : ∀ τ, cavityFieldVecBg J t q φ s (g τ).1 (g τ).2 (e τ) =
        update (cavityFieldVecBg J t q φ s p.1 p.2 a₀) k (A + bx * τ)) (r : ℝ) :
      HasDerivAt (fun τ => cavityFieldEnergyBg V J t q φ s (g τ).1 (g τ).2 (e τ))
        (bx * V' k (cavityFieldVecBg J t q φ s (g r).1 (g r).2 (e r))) r ∧
      HasDerivAt (fun τ => V' k (cavityFieldVecBg J t q φ s (g τ).1 (g τ).2 (e τ)))
        (bx * V'' k (cavityFieldVecBg J t q φ s (g r).1 (g r).2 (e r))) r := by
    simp only [cavityFieldEnergyBg_def, hg, he, hA]
    exact ⟨(hasDerivAt_comp_update_const_add_mul hV _ A bx r).const_add _,
      hasDerivAt_comp_update_const_add_mul (W := V' k) hV' _ A bx r⟩
  have hFline {g : ℝ → SmartPathDisorder N M × (Fin M → ℝ)}
      (p : SmartPathDisorder N M × (Fin M → ℝ)) (σ : R → SmartPathState N M × (Fin M → ℝ))
      (bx : SmartPathState N M × (Fin M → ℝ) → ℝ)
      (hl : ∀ r, ∃ A, ∀ τ, cavityFieldVecBg J t q φ s (g τ).1 (g τ).2 (σ r) =
        update (cavityFieldVecBg J t q φ s p.1 p.2 (σ r)) k (A + bx (σ r) * τ)) (z : ℝ) :
      HasDerivAt (fun τ => Φ (fun r => (σ r).1.1)
          (fun r => cavityFieldVecBg J t q φ s (g τ).1 (g τ).2 (σ r)))
        (∑ r', bx (σ r') * Φ' r' (fun r => (σ r).1.1)
          (fun r => cavityFieldVecBg J t q φ s (g z).1 (g z).2 (σ r))) z ∧
      ∀ r₀, HasDerivAt (fun τ => Φ' r₀ (fun r => (σ r).1.1)
          (fun r => cavityFieldVecBg J t q φ s (g τ).1 (g τ).2 (σ r)))
        (∑ r', bx (σ r') * Φ'' r₀ r' (fun r => (σ r).1.1)
          (fun r => cavityFieldVecBg J t q φ s (g z).1 (g z).2 (σ r))) z := by
    choose A hA using hl
    simp only [hA]
    exact ⟨hasDerivAt_comp_pi_update_const_add_mul (hΦd _) _ A (fun r => bx (σ r)) z,
      fun r₀ => hasDerivAt_comp_pi_update_const_add_mul (hΦ'd r₀ _) _ A (fun r => bx (σ r)) z⟩
  have hFlineb (p : SmartPathDisorder N M × (Fin M → ℝ)) (σ : R → SmartPathState N M × (Fin M → ℝ))
      (r : R) {g : ℝ → SmartPathState N M × (Fin M → ℝ)} (hg : ∀ τ, (g τ).1.1 = (σ r).1.1)
      {bx A : ℝ} (hA : ∀ τ, cavityFieldVecBg J t q φ s p.1 p.2 (g τ) =
        update (cavityFieldVecBg J t q φ s p.1 p.2 (σ r)) k (A + bx * τ)) (z : ℝ) (hz : g z = σ r) :
      HasDerivAt (fun τ => Φ (fun r' => (update σ r (g τ) r').1.1)
          (fun r' => cavityFieldVecBg J t q φ s p.1 p.2 (update σ r (g τ) r')))
        (bx * Φ' r (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r))) z ∧
      HasDerivAt (fun τ => Φ' r (fun r' => (update σ r (g τ) r').1.1)
          (fun r' => cavityFieldVecBg J t q φ s p.1 p.2 (update σ r (g τ) r')))
        (bx * Φ'' r r (fun r => (σ r).1.1)
          (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r))) z := by
    have hsp (τ : ℝ) : (fun r' => (update σ r (g τ) r').1.1) = fun r' => (σ r').1.1 :=
      funext fun r' => by
        rcases eq_or_ne r' r with rfl | h
        · simp [hg]
        · simp [h]
    have hfl (τ : ℝ) : (fun r' => cavityFieldVecBg J t q φ s p.1 p.2 (update σ r (g τ) r')) =
        fun r' => update (cavityFieldVecBg J t q φ s p.1 p.2 (σ r')) k
          ((if r' = r then A else cavityFieldVecBg J t q φ s p.1 p.2 (σ r') k) +
            (if r' = r then bx else 0) * τ) :=
      funext fun r' => by
        rcases eq_or_ne r' r with rfl | h
        · simp [hA]
        · simp [h]
    have e : (fun r' => update (cavityFieldVecBg J t q φ s p.1 p.2 (σ r')) k
          ((if r' = r then A else cavityFieldVecBg J t q φ s p.1 p.2 (σ r') k) +
            (if r' = r then bx else 0) * z)) =
        fun r' => cavityFieldVecBg J t q φ s p.1 p.2 (σ r') := by
      rw [← hfl z, hz, update_eq_self]
    simp only [hsp, hfl]
    refine ⟨(hasDerivAt_comp_pi_update_const_add_mul (hΦd _) _ _ _ z).congr_deriv ?_,
      (hasDerivAt_comp_pi_update_const_add_mul (hΦ'd r _) _ _ _ z).congr_deriv ?_⟩
    all_goals rw [e]; simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  -- the quenched lines
  have hz : Integrable (fun p : SmartPathDisorder N M × (Fin M → ℝ) => p.2 k)
      ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) :=
    (integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k)
      (f := fun x : ℝ => x) (by simpa using integrable_pow_gaussianReal 0 1 1)).comp_snd _
  have hc : ∀ i : (Fin N ⊕ Unit) ⊕ Unit, Integrable
      (Sum.elim (fun j (p : SmartPathDisorder N M × (Fin M → ℝ)) => quenchedCoord[k, j, p])
      (fun _ (p : SmartPathDisorder N M × (Fin M → ℝ)) => p.2 k) i)
      ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)) := by
    rintro (j | u)
    exacts [integrable_cavityQuenchedCoord v hPoldi j, hz]
  have hPc : ∀ i : (Fin N ⊕ Unit) ⊕ Unit, IsStdGaussianCoord
      ((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
      (Sum.elim (fun j (p : SmartPathDisorder N M × (Fin M → ℝ)) => quenchedCoord[k, j, p])
        (fun _ (p : SmartPathDisorder N M × (Fin M → ℝ)) => p.2 k) i)
      (Sum.elim (fun j (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => quenchedLine[k, j, p, τ])
        (fun _ (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => (p.1, update p.2 k τ)) i) := by
    rintro (j | u)
    exacts [isStdGaussianCoord_cavityQuenchedCoord v hPold j, isStdGaussianCoord_cavity_z Pold v k]
  have hupd : ∀ (i : (Fin N ⊕ Unit) ⊕ Unit) (p : SmartPathDisorder N M × (Fin M → ℝ)),
      Sum.elim (fun j (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => quenchedLine[k, j, p, τ])
        (fun _ (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => (p.1, update p.2 k τ)) i p
        (Sum.elim (fun j (p : SmartPathDisorder N M × (Fin M → ℝ)) => quenchedCoord[k, j, p])
          (fun _ (p : SmartPathDisorder N M × (Fin M → ℝ)) => p.2 k) i p) = p := by
    rintro (j | u) p
    · exact cavityQuenchedUpdate_self k j p
    · simp
  have hy : ∀ (i : (Fin N ⊕ Unit) ⊕ Unit) (p : SmartPathDisorder N M × (Fin M → ℝ)) τ,
      (Sum.elim (fun j (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => quenchedLine[k, j, p, τ])
        (fun _ (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => (p.1, update p.2 k τ)) i p τ).1.2 =
        p.1.2 := by
    rintro (j | u) p τ
    exacts [(cavityQuenchedUpdate_snd_fst k j p τ).1, rfl]
  have hlq : ∀ (i : (Fin N ⊕ Unit) ⊕ Unit) (p : SmartPathDisorder N M × (Fin M → ℝ))
      (a : SmartPathState N M × (Fin M → ℝ)),
      ∃ A, ∀ τ, cavityFieldVecBg J t q φ s
        (Sum.elim (fun j (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => quenchedLine[k, j, p, τ])
          (fun _ (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => (p.1, update p.2 k τ)) i p τ).1
        (Sum.elim (fun j (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => quenchedLine[k, j, p, τ])
          (fun _ (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => (p.1, update p.2 k τ)) i p τ).2 a =
        update (cavityFieldVecBg J t q φ s p.1 p.2 a) k
          (A + Sum.elim (fun j (x : SmartPathState N M × (Fin M → ℝ)) =>
            Real.cos s * cavityCoef N t x.1.1 j) (fun _ _ => Real.sin s * Real.sqrt q) i a * τ) :=
      by
    rintro (j | u) p a
    · exact ⟨_, fun τ => cavityFieldVecBg_cavityQuenchedUpdate hk t q φ s j p τ a⟩
    · exact ⟨_, fun τ => cavityFieldVecBg_update_z hk t q φ s p.1 p.2 τ a⟩
  have hEbl : ∀ (i : (Fin N ⊕ Unit) ⊕ Unit) (p : SmartPathDisorder N M × (Fin M → ℝ)), ∃ B', ∀ r a,
      cavityFieldEnergyBg V J t q φ s
        (Sum.elim (fun j (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => quenchedLine[k, j, p, τ])
          (fun _ (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => (p.1, update p.2 k τ)) i p r).1
        (Sum.elim (fun j (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => quenchedLine[k, j, p, τ])
          (fun _ (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => (p.1, update p.2 k τ)) i p r).2 a
        ≤ B' := fun i p =>
    ⟨_, fun r a => (cavityFieldEnergyBg_le hB J t q φ s _ _ a).trans_eq (by rw [hy i p r])⟩
  -- the base lines
  have hlb : ∀ (l : Unit ⊕ Unit) (p : SmartPathDisorder N M × (Fin M → ℝ))
      (a : SmartPathState N M × (Fin M → ℝ)),
      ∃ A, ∀ τ, cavityFieldVecBg J t q φ s p.1 p.2
        (Sum.elim (fun _ (x : SmartPathState N M × (Fin M → ℝ)) τ =>
          ((x.1.1, update x.1.2 k τ), x.2)) (fun _ x τ => (x.1, update x.2 k τ)) l a τ) =
        update (cavityFieldVecBg J t q φ s p.1 p.2 a) k
          (A + Sum.elim (fun _ (_ : SmartPathState N M × (Fin M → ℝ)) =>
            Real.cos s * Real.sqrt ((1 - t) / (N + 1)))
            (fun _ _ => Real.sin s * Real.sqrt (1 - q)) l a * τ) := by
    rintro (u | u) p a
    · exact ⟨_, fun τ => cavityFieldVecBg_update_xi hk t q φ s p.1 p.2 a.1.1 a.1.2 a.2 τ⟩
    · exact ⟨_, fun τ => cavityFieldVecBg_update_xiHat hk t q φ s p.1 p.2 a.1 a.2 τ⟩
  have hupdb : ∀ (l : Unit ⊕ Unit) (a : SmartPathState N M × (Fin M → ℝ)),
      Sum.elim (fun _ (x : SmartPathState N M × (Fin M → ℝ)) τ =>
          ((x.1.1, update x.1.2 k τ), x.2)) (fun _ x τ => (x.1, update x.2 k τ)) l a
        (Sum.elim (fun _ (x : SmartPathState N M × (Fin M → ℝ)) => x.1.2 k)
          (fun _ x => x.2 k) l a) = a := by
    rintro (u | u) a <;> simp
  have hspb : ∀ (l : Unit ⊕ Unit) (a : SmartPathState N M × (Fin M → ℝ)) τ,
      (Sum.elim (fun _ (x : SmartPathState N M × (Fin M → ℝ)) τ =>
          ((x.1.1, update x.1.2 k τ), x.2)) (fun _ x τ => (x.1, update x.2 k τ)) l a τ).1.1 =
        a.1.1 := by
    rintro (u | u) a τ <;> rfl
  -- the covariance algebra
  have hsplitI {f : (Fin N ⊕ Unit) ⊕ Unit → ℝ} :
      ∑ i, f i = (∑ j, f (Sum.inl j)) + f (Sum.inr ()) := by
    rw [Fintype.sum_sum_type (α₁ := Fin N ⊕ Unit) (α₂ := Unit)]
    simp only [Finset.univ_unique, Finset.sum_singleton]
  have hsplitL {f : Unit ⊕ Unit → ℝ} : ∑ l, f l = f (Sum.inl ()) + f (Sum.inr ()) := by
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  have hcancel : ∀ a : SmartPathState N M × (Fin M → ℝ),
      ∑ i, Sum.elim (fun j (x : SmartPathState N M × (Fin M → ℝ)) =>
          Real.cos s * cavityCoef N t x.1.1 j)
          (fun (_ : Unit) _ => Real.sin s * Real.sqrt q) i a *
        Sum.elim (fun j (x : SmartPathState N M × (Fin M → ℝ)) =>
          -Real.sin s * cavityCoef N t x.1.1 j)
          (fun (_ : Unit) _ => Real.cos s * Real.sqrt q) i a +
      ∑ l, Sum.elim (fun (_ : Unit) (_ : SmartPathState N M × (Fin M → ℝ)) =>
          Real.cos s * Real.sqrt ((1 - t) / (N + 1)))
          (fun (_ : Unit) _ => Real.sin s * Real.sqrt (1 - q)) l a *
        Sum.elim (fun (_ : Unit) (_ : SmartPathState N M × (Fin M → ℝ)) =>
          -Real.sin s * Real.sqrt ((1 - t) / (N + 1)))
          (fun (_ : Unit) _ => Real.cos s * Real.sqrt (1 - q)) l a = 0 := by
    intro a
    have h1 := cavityCoef_dotProduct_self_add ht a.1.1
    have h2 := Real.sq_sqrt hq.1
    have h3 := Real.sq_sqrt (sub_nonneg.2 hq.2)
    have h4 : ∑ j, Real.cos s * cavityCoef N t a.1.1 j * (-Real.sin s * cavityCoef N t a.1.1 j) =
        -(Real.sin s * Real.cos s) * (cavityCoef N t a.1.1 ⬝ᵥ cavityCoef N t a.1.1) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplitI, hsplitL]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [h4]
    linear_combination (-(Real.sin s * Real.cos s)) * h1 + (Real.sin s * Real.cos s) * h2 +
      (Real.sin s * Real.cos s) * h3
  have hker : ∀ a a' : SmartPathState N M × (Fin M → ℝ),
      ∑ i, Sum.elim (fun j (x : SmartPathState N M × (Fin M → ℝ)) =>
          Real.cos s * cavityCoef N t x.1.1 j)
          (fun (_ : Unit) _ => Real.sin s * Real.sqrt q) i a *
        Sum.elim (fun j (x : SmartPathState N M × (Fin M → ℝ)) =>
          -Real.sin s * cavityCoef N t x.1.1 j)
          (fun (_ : Unit) _ => Real.cos s * Real.sqrt q) i a' =
      Real.sin s * Real.cos s * (q - cavityCoef N t a.1.1 ⬝ᵥ cavityCoef N t a'.1.1) := by
    intro a a'
    have h2 := Real.sq_sqrt hq.1
    have h4 : ∑ j, Real.cos s * cavityCoef N t a.1.1 j * (-Real.sin s * cavityCoef N t a'.1.1 j) =
        -(Real.sin s * Real.cos s) * (cavityCoef N t a.1.1 ⬝ᵥ cavityCoef N t a'.1.1) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplitI]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [h4]
    linear_combination (Real.sin s * Real.cos s) * h2
  have hspeed : ∀ (p : SmartPathDisorder N M × (Fin M → ℝ)) (a : SmartPathState N M × (Fin M → ℝ)),
      ∑ i, Sum.elim (fun j (x : SmartPathState N M × (Fin M → ℝ)) =>
          -Real.sin s * cavityCoef N t x.1.1 j)
          (fun (_ : Unit) _ => Real.cos s * Real.sqrt q) i a *
        Sum.elim (fun j (p : SmartPathDisorder N M × (Fin M → ℝ)) => quenchedCoord[k, j, p])
          (fun (_ : Unit) (p : SmartPathDisorder N M × (Fin M → ℝ)) => p.2 k) i p +
      ∑ l, Sum.elim (fun (_ : Unit) (_ : SmartPathState N M × (Fin M → ℝ)) =>
          -Real.sin s * Real.sqrt ((1 - t) / (N + 1)))
          (fun (_ : Unit) _ => Real.cos s * Real.sqrt (1 - q)) l a *
        Sum.elim (fun (_ : Unit) (x : SmartPathState N M × (Fin M → ℝ)) => x.1.2 k)
          (fun (_ : Unit) x => x.2 k) l a =
      cavityFieldDeriv J t q s p.1 p.2 a k := by
    intro p a
    have h := mul_cavityFieldDeriv_eq hk t q s 1 p a
    have h5 : ∑ j, -Real.sin s * cavityCoef N t a.1.1 j * quenchedCoord[k, j, p] =
        ∑ j, quenchedCoord[k, j, p] * (-Real.sin s * (cavityCoef N t a.1.1 j * 1)) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsplitI, hsplitL]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [h5]
    linear_combination -h
  have h := integral_fieldFirstDeriv_eq_integral_fieldCrossTerm
    (μ := (smartBase[ρ, M]).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (P := (smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))
    (E := fun p x => cavityFieldEnergyBg V J t q φ s p.1 p.2 x)
    (F := fun p σ => Φ (fun r => (σ r).1.1) (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r)))
    (F' := fun p r σ => Φ' r (fun r => (σ r).1.1)
      (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r)))
    (F'' := fun p r r' σ => Φ'' r r' (fun r => (σ r).1.1)
      (fun r => cavityFieldVecBg J t q φ s p.1 p.2 (σ r)))
    (v₁ := fun p x => V' k (cavityFieldVecBg J t q φ s p.1 p.2 x))
    (v₂ := fun p x => V'' k (cavityFieldVecBg J t q φ s p.1 p.2 x))
    (I := (Fin N ⊕ Unit) ⊕ Unit) (L := Unit ⊕ Unit)
    (c := Sum.elim (fun j (p : SmartPathDisorder N M × (Fin M → ℝ)) => quenchedCoord[k, j, p])
      fun _ p => p.2 k)
    (upd := Sum.elim
      (fun j (p : SmartPathDisorder N M × (Fin M → ℝ)) τ => quenchedLine[k, j, p, τ])
      fun _ p τ => (p.1, update p.2 k τ))
    (b := Sum.elim (fun j x => Real.cos s * cavityCoef N t x.1.1 j)
      fun _ _ => Real.sin s * Real.sqrt q)
    (β := Sum.elim (fun j x => -Real.sin s * cavityCoef N t x.1.1 j)
      fun _ _ => Real.cos s * Real.sqrt q)
    (d := Sum.elim (fun _ x => x.1.2 k) fun _ x => x.2 k)
    (updb := Sum.elim (fun _ x τ => ((x.1.1, update x.1.2 k τ), x.2))
      fun _ x τ => (x.1, update x.2 k τ))
    (b' := Sum.elim (fun _ _ => Real.cos s * Real.sqrt ((1 - t) / (N + 1)))
      fun _ _ => Real.sin s * Real.sqrt (1 - q))
    (β' := Sum.elim (fun _ _ => -Real.sin s * Real.sqrt ((1 - t) / (N + 1)))
      fun _ _ => Real.cos s * Real.sqrt (1 - q))
    (measurable_cavityFieldEnergyBg hVm J t q φ s)
    (fun p => ⟨_, fun a => cavityFieldEnergyBg_le hB J t q φ s p.1 p.2 a⟩)
    (hΦ.comp (hspm.prodMk hflm)) (fun r => (hΦ' r).comp (hspm.prodMk hflm))
    (fun r r' => (hΦ'' r r').comp (hspm.prodMk hflm)) (hV'm.comp hYm) (hV''m.comp hYm)
    (fun _ _ => hΦb _ _) (fun _ r _ => hΦ'b r _ _) (fun _ r r' _ => hΦ''b r r' _ _)
    (fun _ _ => hD _) (fun _ _ => hD₂ _)
    hPc hc hupd hEbl
    (by rintro (j | u); exacts [(measurable_cavityCoef t j).const_mul _, measurable_const])
    (by rintro (j | u); exacts [(measurable_cavityCoef t j).const_mul _, measurable_const])
    (by rintro (j | u) x; exacts [(hle1 hcos).trans (hcc x j), (hle1 hsin').trans hsq])
    (by rintro (j | u) x; exacts [(hle1 hsin).trans (hcc x j), (hle1 hcos).trans hsq])
    (fun i p a r => (hEline p a (hy i p) (fun _ => rfl) (hlq i p a).choose_spec r).1)
    (fun i p a r => (hEline p a (hy i p) (fun _ => rfl) (hlq i p a).choose_spec r).2)
    (fun i p σ r => (hFline p σ _ (fun r => hlq i p (σ r)) r).1)
    (fun i p σ r₀ r => (hFline p σ _ (fun r => hlq i p (σ r)) r).2 r₀)
    (by rintro (u | u); exacts [isStdGaussianCoord_cavityBase_xi k,
      isStdGaussianCoord_cavityBase_xiHat k])
    (by rintro (u | u); exacts [integrable_cavityBase_xi k, integrable_cavityBase_xiHat k])
    hupdb
    (by rintro (u | u) <;> exact measurable_const)
    (by rintro (u | u) <;> exact measurable_const)
    (by rintro (u | u) _; exacts [(hle1 hcos).trans hsc₂, (hle1 hsin').trans hsq'])
    (by rintro (u | u) _; exacts [(hle1 hsin).trans hsc₂, (hle1 hcos).trans hsq'])
    (fun l p a => by
      have h := (hEline p a (g := fun _ => p) (fun _ => rfl)
        (fun τ => congrArg (fun x => x.2) (hspb l a τ)) (hlb l p a).choose_spec
        (Sum.elim (fun _ (x : SmartPathState N M × (Fin M → ℝ)) => x.1.2 k)
          (fun _ x => x.2 k) l a)).1
      rwa [hupdb] at h)
    (fun l p a => by
      have h := (hEline p a (g := fun _ => p) (fun _ => rfl)
        (fun τ => congrArg (fun x => x.2) (hspb l a τ)) (hlb l p a).choose_spec
        (Sum.elim (fun _ (x : SmartPathState N M × (Fin M → ℝ)) => x.1.2 k)
          (fun _ x => x.2 k) l a)).2
      rwa [hupdb] at h)
    (by rintro (u | u) _ _ <;> rfl)
    (fun l p σ r => (hFlineb p σ r (fun τ => hspb l (σ r) τ) (hlb l p (σ r)).choose_spec _
      (hupdb l (σ r))).1)
    (fun l p σ r => (hFlineb p σ r (fun τ => hspb l (σ r) τ) (hlb l p (σ r)).choose_spec _
      (hupdb l (σ r))).2)
    hcancel
  simp only [hspeed, hker] at h
  exact h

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
    Measure.prod.instNeZero _ _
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
    integrable_comp_eval (μ := fun _ : Fin M => gaussianReal 0 1) (i := k)
      (f := fun x : ℝ => |x|) (integrable_abs_id_gaussianReal (m := 0) (v := 1))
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
      (integrable_comp_eval (i := r) (hcfd k)).bdd_mul_of_abs_le (hF'm k r).aestronglyMeasurable
        (ae_of_all _ fun σ => hΦ.abs_partial_le k r _ _),
    replicaDiff_finset_sum _ _ hFm.aestronglyMeasurable (fun σ => hΦ.abs_le _ _) J
      (fun k x => V' k (cavityFieldVecBg J t q φ ψ p.1 p.2 x) *
        cavityFieldDeriv J t q ψ p.1 p.2 x k)
      fun k _ => (hcfd k).bdd_mul_of_abs_le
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
