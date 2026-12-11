/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.VStatistics.CavityFieldIBP
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaFieldPairBridge

/-!
# Lemma 5.3.2: the derivative of the second cavity interpolation for observables of the spins

Talagrand, Section 5.3, Lemma 5.3.2 (the identity behind (5.35)). The derivative of
`s ↦ 𝔼 ν_{t,s}(f)`, for a function `f` of the spins `σ¹, …, σⁿ` only, is the special case of the
derivative for observables of the interpolated fields
(`hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_field_eq`, `CavityFieldIBP`) with
vanishing field partials (`replicaFieldObservable_of_spin`). In that case the cross-replica term
`MeasureTheory.fieldCrossTerm` with kernel `sin s cos s (q − R^t)` and speed `∂_kV(S̃)` is twice
the replica pair average of the kernel `(q − R^t) ∂_kV(S̃) ⊗ ∂_kV(S̃)`
(`MeasureTheory.fieldCrossTerm_zero_partials_eq_two_mul_replicaPairAverage`). A function of the
spins on the finite set of configurations is automatically measurable and bounded, so no such
hypothesis is needed.

## Main statements

* `SpinGlasses.hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_eq`: Lemma 5.3.2 as a
  derivative, for a `SmartPathFieldPotential` and old rows whose entries in the rows `k ∈ J` are
  integrable standard Gaussian coordinates;
  `…_gaussianRows` for the book's i.i.d. `𝒩(0, 1)` rows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Filter Finset
open scoped NNReal Topology

namespace SpinGlasses

variable {N M : ℕ}

/-- **Lemma 5.3.2, the derivative of the second interpolation.** For a field energy `V` with
`|V| ≤ B`, partials `|∂_kV| ≤ D`, diagonal second partials `|∂_k²V| ≤ D₂`
(`SmartPathFieldPotential`), `t, q ∈ [0, 1]`, old rows
with integrable entries that are standard Gaussian coordinates of their law in the rows `k ∈ J`,
and any function `f` of the spins of the replicas,
`d/ds 𝔼 ν_s(f) = 2 sin s cos s 𝔼 ⟨f · pair((q − R^t) ∑_{k∈J} ∂_kV(S̃) ⊗ ∂_kV(S̃))⟩_s`. -/
theorem hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_eq {R : Type*} [Fintype R]
    [LinearOrder R] {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ}
    {B D D₂ : ℝ} (hV : SmartPathFieldPotential V V' V'' B D D₂) (J : Finset (Fin M)) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)}
    [IsFiniteMeasure Pold]
    (hPold : ∀ k ∈ J, ∀ i, IsStdGaussianCoord Pold (fun g => g k i)
      (fun g τ => update g k (update (g k) i τ)))
    (hPoldi : ∀ k i, Integrable (fun g : Fin M → Fin N → ℝ => g k i) Pold)
    (f : (R → PerceptronSpin N) → ℝ) (s : ℝ) :
    HasDerivAt (fun s => ∫ p, ∫ σ, f (fun r => (σ r).1.1) ∂(Measure.pi fun _ : R =>
        ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)))
      (2 * Real.sin s * Real.cos s * ∫ p, replicaPairAverage (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
          ∑ k ∈ J, V' k (cavityFieldVec J t q s p.1 p.2 x) *
            V' k (cavityFieldVec J t q s p.1 p.2 y))
        ∂((smartPathDisorder Pold v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) s := by
  have hf : Measurable f := measurable_of_finite f
  obtain ⟨C, hfb⟩ := exists_abs_le_of_finite f
  have hFm : Measurable fun σ : R → SmartPathState N M × (Fin M → ℝ) => f fun r => (σ r).1.1 :=
    hf.comp (measurable_pi_iff.2 fun r => (measurable_fst.comp measurable_fst).comp
      (measurable_pi_apply r))
  have hRm := measurable_cavityCoef_dotProduct (N := N) (M := M) t
  have hprob := isProbabilityMeasure_tilted_cavityFieldEnergy (N := N) hV.measurable hV.le J t q s
  obtain ⟨cb, hcb⟩ : ∃ cb : ℝ, cb = (Real.sqrt (N + 1 : ℕ))⁻¹ + Real.sqrt (t / (N + 1)) :=
    ⟨_, rfl⟩
  have hY (p : SmartPathDisorder N M × (Fin M → ℝ)) := measurable_cavityFieldVec_slice J t q s p
  have hKm : Measurable (uncurry fun x y : SmartPathState N M × (Fin M → ℝ) =>
      Real.sin s * Real.cos s * (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1)) :=
    measurable_const.mul (measurable_const.sub hRm)
  have hKb (x y : SmartPathState N M × (Fin M → ℝ)) :
      |Real.sin s * Real.cos s * (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1)| ≤
        |q| + (N + 1) * (cb * cb) := by
    have hR := abs_cavityCoef_dotProduct_le t x.1.1 y.1.1
    rw [← hcb] at hR
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ((abs_sub _ _).trans
      (add_le_add le_rfl hR))
    rw [abs_mul]
    nlinarith [abs_nonneg (Real.sin s), abs_nonneg (Real.cos s), Real.abs_sin_le_one s,
      Real.abs_cos_le_one s]
  have hpt (p : SmartPathDisorder N M × (Fin M → ℝ)) (k : Fin M) :
      fieldCrossTerm (((smartPathBase N M).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
          (fun _ _ => 0) (fun _ _ _ => 0) (fun x => V' k (cavityFieldVec J t q s p.1 p.2 x))
          (fun x y => Real.sin s * Real.cos s *
            (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1)) =
        2 * Real.sin s * Real.cos s * replicaPairAverage (((smartPathBase N M).prod
          (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
            (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
          (fun x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
            (V' k (cavityFieldVec J t q s p.1 p.2 x) *
            V' k (cavityFieldVec J t q s p.1 p.2 y))) := by
    have := hprob p
    rw [fieldCrossTerm_zero_partials_eq_two_mul_replicaPairAverage _ hFm (fun σ => hfb _)
      (v := fun x => V' k (cavityFieldVec J t q s p.1 p.2 x))
      ((hV.measurable_partial k).comp (hY p)) (fun a => hV.abs_partial_le k _) hKm
      (fun x y => hKb x y) fun x y => by rw [dotProduct_comm]]
    have e : (fun x y : SmartPathState N M × (Fin M → ℝ) =>
        V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 y) *
          (Real.sin s * Real.cos s * (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1))) =
        fun x y => (Real.sin s * Real.cos s) * ((q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
          (V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 y))) :=
      funext fun x => funext fun y => by ring
    rw [e, replicaPairAverage_const_mul]
    ring
  have hkm (k : Fin M) : Measurable fun q' : (SmartPathDisorder N M × (Fin M → ℝ)) ×
      ((SmartPathState N M × (Fin M → ℝ)) × (SmartPathState N M × (Fin M → ℝ))) =>
      (q - cavityCoef N t q'.2.1.1.1 ⬝ᵥ cavityCoef N t q'.2.2.1.1) *
        (V' k (cavityFieldVec J t q s q'.1.1 q'.1.2 q'.2.1) *
          V' k (cavityFieldVec J t q s q'.1.1 q'.1.2 q'.2.2)) :=
    (measurable_const.sub (hRm.comp measurable_snd)).mul
      (((hV.measurable_partial k).comp (measurable_cavityFieldVec_comp J t q s (by fun_prop)
        (by fun_prop) (by fun_prop))).mul ((hV.measurable_partial k).comp
          (measurable_cavityFieldVec_comp J t q s (by fun_prop) (by fun_prop) (by fun_prop))))
  have hkb (k : Fin M) (x y : SmartPathState N M × (Fin M → ℝ)) (S S' : Fin M → ℝ) :
      |(q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) * (V' k S * V' k S')| ≤
        (|q| + (N + 1) * (cb * cb)) * (D * D) := by
    have hR := abs_cavityCoef_dotProduct_le t x.1.1 y.1.1
    rw [← hcb] at hR
    rw [abs_mul, abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add le_rfl hR))
      (mul_le_mul (hV.abs_partial_le k S) (hV.abs_partial_le k S') (abs_nonneg _)
        ((abs_nonneg _).trans (hV.abs_partial_le k S))) (by positivity)
      (add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (mul_self_nonneg _)))
  have hpa (p : SmartPathDisorder N M × (Fin M → ℝ)) :
      replicaPairAverage (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
          ∑ k ∈ J, V' k (cavityFieldVec J t q s p.1 p.2 x) *
            V' k (cavityFieldVec J t q s p.1 p.2 y)) =
      ∑ k ∈ J, replicaPairAverage (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
          (V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 y))) := by
    have := hprob p
    rw [← replicaPairAverage_finset_sum _ hFm (fun σ => hfb _) J
      (U := fun k x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
        (V' k (cavityFieldVec J t q s p.1 p.2 x) * V' k (cavityFieldVec J t q s p.1 p.2 y)))
      (fun k _ => (measurable_const.sub hRm).mul (((hV.measurable_partial k).comp
        ((measurable_cavityFieldVec_slice J t q s p).comp measurable_fst)).mul
          ((hV.measurable_partial k).comp
            ((measurable_cavityFieldVec_slice J t q s p).comp measurable_snd))))
      (fun k _ x y => hkb k x y _ _)]
    congr 1
    funext x y
    rw [Finset.mul_sum]
  have h := hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_field_eq (R := R) hV J ht hq v
    hPold hPoldi (replicaFieldObservable_of_spin (X := R → PerceptronSpin N) (R := R)
      (ι := Fin M) hf hfb) s
  refine h.congr_deriv ?_
  rw [Finset.sum_congr rfl fun k _ => (integral_congr_ae
    (ae_of_all _ fun p => hpt p k)).trans (integral_const_mul _ _), ← Finset.mul_sum,
    ← integral_finsetSum _ fun k _ => integrable_replicaPairAverage_tilted_of_bound
      (measurable_cavityFieldEnergy (N := N) hV.measurable J t q s) hprob (hkm k)
      (fun p x y => hkb k x y _ _) hFm (fun σ => hfb _)]
  exact congrArg _ (integral_congr_ae (ae_of_all _ fun p => (hpa p).symm))

/-- **Lemma 5.3.2 for the book's Gaussian rows.** -/
theorem hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_gaussianRows {R : Type*}
    [Fintype R] [LinearOrder R] {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ}
    {B D D₂ : ℝ} (hV : SmartPathFieldPotential V V' V'' B D D₂) (J : Finset (Fin M)) {t q : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (v : ℝ≥0)
    (f : (R → PerceptronSpin N) → ℝ) (s : ℝ) :
    HasDerivAt (fun s => ∫ p, ∫ σ, f (fun r => (σ r).1.1) ∂(Measure.pi fun _ : R =>
        ((smartPathBase N M).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2))
        ∂((smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1)))
      (2 * Real.sin s * Real.cos s * ∫ p, replicaPairAverage (((smartPathBase N M).prod
        (Measure.pi fun _ : Fin M => gaussianReal 0 1)).tilted
          (cavityFieldEnergy V J t q s p.1 p.2)) (fun σ => f fun r => (σ r).1.1)
        (fun x y => (q - cavityCoef N t x.1.1 ⬝ᵥ cavityCoef N t y.1.1) *
          ∑ k ∈ J, V' k (cavityFieldVec J t q s p.1 p.2 x) *
            V' k (cavityFieldVec J t q s p.1 p.2 y))
        ∂((smartPathDisorder (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N =>
          gaussianReal 0 1) v).prod (Measure.pi fun _ : Fin M => gaussianReal 0 1))) s :=
  hasDerivAt_integral_integral_pi_tilted_cavityFieldEnergy_eq hV J ht hq v
    (fun k _ i => isStdGaussianCoord_gaussianRows k i)
    (fun k i => integrable_comp_eval (μ := fun _ : Fin M => Measure.pi fun _ : Fin N =>
      gaussianReal 0 1) (i := k) (integrable_comp_eval (μ := fun _ : Fin N => gaussianReal 0 1)
        (i := i) (f := fun x : ℝ => x) (by simpa using integrable_pow_gaussianReal 0 1 1)))
    f s

end SpinGlasses
