/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.DotProduct
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavityCovariance
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathDifferentiation
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairStein
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.ConstraintCavitySpecialization
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathExchangeable
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathIBP

/-!
# Time covariances of the smart-path fields (2.60) and Exercise 2.3.3

Exercise 2.3.3 of Talagrand's Section 2.3. Each field `S^ℓ_{k,t}(σ)` is a linear form in the
Gaussian vector `(g_{·,k}, g_k, ξ_k^ℓ)` indexed by `(Fin N ⊕ Unit) ⊕ R`, with coefficient vector
`Sum.elim (cavityCoef N t σ) (Pi.single ℓ √((1 - t)/(N + 1)))`. Its time derivative
`S'^ℓ_{k,t} = (2 √(N+1))⁻¹ (g_k ε_ℓ / √t - ξ_k^ℓ / √(1-t))` (the book's
`S_{k,t}^{ℓ \prime}`) is the linear form with coefficient vector
`Sum.elim (Sum.elim 0 (ε_σ / (2 √(N+1) √t))) (Pi.single ℓ (-1 / (2 √(N+1) √(1-t))))`
(`hasDerivAt_cavityTimeCoef`).

* `SpinGlasses.cavityTimeCoef_dotProduct`, `cavityTimeCoef_dotProduct_self`,
  `cavityTimeCoef_dotProduct_of_ne`: same-row dot products of (2.60).
* `SpinGlasses.integral_cavityTimeDeriv_mul_smartPathField`: full Gaussian expectation form of
  (2.60), including zero covariance across distinct rows `k ≠ k'` from disjoint coordinates.
* `SpinGlasses.integrable_and_integral_smartPathFieldDeriv_mul_partial`: the one-step Gaussian
  integration by parts formula for `ν_t(F S'^ℓ_{k,t} ∂_kV(S^ℓ_t))`, for a general field energy `V`
  and any observable `F` that depends neither on `a_k` nor on `ξ_k^ℓ`. The integrations by parts in
  `a_k` and `ξ_k^ℓ` are done together (`integrable_and_integral_pi_tilted_coord_sub_coord`), so that
  the diagonal terms cancel.
* `SpinGlasses.sum_integral_smartPathFieldDeriv_sub_eq_replicaPairAverage`: recovery of term I of
  (2.23)--(2.24) in one step, by summing the one-step formula over the replicas and subtracting the
  formula for a new replica.
* `SpinGlasses.integral_smartPathFieldDeriv_mul_deriv_last`,
  `SpinGlasses.integral_smartPathFieldDeriv_mul_deriv_constraint`,
  `SpinGlasses.smartPath_one_step_recovery`: the case `V(S) = ∑_k u(S_k)` of the perceptron.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped BigOperators NNReal

namespace SpinGlasses

section DotProduct

variable {N : ℕ} {t : ℝ} {R : Type*} [Fintype R] [DecidableEq R]

/-- **Relations (2.60) as dot products of coefficient vectors.** For `t ∈ (0,1)`,
`S'^ℓ_σ ⬝ S^{ℓ'}_τ = (ε_σ ε_τ - 1_{ℓ = ℓ'}) / (2 (N + 1))`. -/
theorem cavityTimeCoef_dotProduct (ht : t ∈ Set.Ioo (0 : ℝ) 1) (σ τ : PerceptronSpin N)
    (ℓ ℓ' : R) :
    (Sum.elim (Sum.elim (fun _ : Fin N => (0 : ℝ))
        (fun _ : Unit => ((σ.2 : ℤ) : ℝ) / (2 * Real.sqrt (N + 1 : ℕ) * Real.sqrt t)))
      (Pi.single ℓ (-1 / (2 * Real.sqrt (N + 1 : ℕ) * Real.sqrt (1 - t)))) :
        (Fin N ⊕ Unit) ⊕ R → ℝ) ⬝ᵥ
    (Sum.elim (cavityCoef N t τ) (Pi.single ℓ' (Real.sqrt ((1 - t) / (N + 1)))) :
        (Fin N ⊕ Unit) ⊕ R → ℝ) =
      (((σ.2 : ℤ) : ℝ) * ((τ.2 : ℤ) : ℝ) - if ℓ = ℓ' then 1 else 0) / (2 * (N + 1)) := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
  have hs1 : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.2 (sub_pos.2 ht.2)
  have e1 : Real.sqrt (t / (N + 1)) = Real.sqrt t / Real.sqrt (N + 1 : ℕ) := by
    rw [Real.sqrt_div' _ hN.le]; push_cast; rfl
  have e2 : Real.sqrt ((1 - t) / (N + 1)) = Real.sqrt (1 - t) / Real.sqrt (N + 1 : ℕ) := by
    rw [Real.sqrt_div' _ hN.le]; push_cast; rfl
  have e3 : Real.sqrt (N + 1 : ℕ) * Real.sqrt (N + 1 : ℕ) = N + 1 := by
    rw [Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have hR : ∀ D E : ℝ, ∑ r : R, (Pi.single ℓ D : R → ℝ) r * (Pi.single ℓ' E : R → ℝ) r =
      if ℓ = ℓ' then D * E else 0 := fun D E => by
    by_cases h : ℓ = ℓ'
    · subst h
      simp [Pi.single_apply]
    · simp only [h, ite_false]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : r = ℓ
      · subst hr
        simp [Ne.symm h]
      · simp [Pi.single_apply, hr]
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, cavityCoef,
    Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, zero_mul,
    smul_zero, zero_add, hR]
  have e4 : Real.sqrt (N + 1 : ℕ) ^ 2 = N + 1 := by rw [sq, e3]
  rw [e1, e2]
  split_ifs with h
  · field_simp
    rw [e4]
    ring
  · field_simp
    rw [e4]
    ring

/-- **The coefficient vector of `S'` is the time derivative of that of `S`** (for `t ∈ (0,1)`):
coordinatewise, the derivative of `t ↦ cavityCoef N t σ` is `0` on the old couplings and
`ε_σ / (2 √(N+1) √t)` on `g_{N,M}`, and that of the `ξ`-coefficient `√((1-t)/(N+1))` is
`-1 / (2 √(N+1) √(1-t))`. -/
theorem hasDerivAt_cavityTimeCoef (ht : t ∈ Set.Ioo (0 : ℝ) 1) (σ : PerceptronSpin N) :
    (∀ i : Fin N, HasDerivAt (fun t => cavityCoef N t σ (Sum.inl i)) 0 t) ∧
    HasDerivAt (fun t => cavityCoef N t σ (Sum.inr ()))
      (((σ.2 : ℤ) : ℝ) / (2 * Real.sqrt (N + 1 : ℕ) * Real.sqrt t)) t ∧
    HasDerivAt (fun t => Real.sqrt ((1 - t) / (N + 1)))
      (-1 / (2 * Real.sqrt (N + 1 : ℕ) * Real.sqrt (1 - t))) t := by
  have hL : (0 : ℝ) ≤ N + 1 := by positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
  have hs1 : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.2 (sub_pos.2 ht.2)
  refine ⟨fun i => by simpa [cavityCoef] using hasDerivAt_const t _, ?_, ?_⟩
  · have hp := (Real.hasDerivAt_sqrt_div_const hL ht.1.ne').mul_const ((σ.2 : ℤ) : ℝ)
    refine (by simpa [cavityCoef] using hp : HasDerivAt _ _ t).congr_deriv ?_
    push_cast
    field_simp
  · have hm := (Real.hasDerivAt_sqrt_div_const hL (sub_pos.mpr ht.2).ne').comp t
      ((hasDerivAt_id t).const_sub 1)
    refine hm.congr_deriv ?_
    push_cast
    field_simp

/-- **(2.60), same replica:** `E S'^ℓ S^ℓ = 0`. -/
theorem cavityTimeCoef_dotProduct_self (ht : t ∈ Set.Ioo (0 : ℝ) 1) (σ : PerceptronSpin N)
    (ℓ : R) :
    (Sum.elim (Sum.elim (fun _ : Fin N => (0 : ℝ))
        (fun _ : Unit => ((σ.2 : ℤ) : ℝ) / (2 * Real.sqrt (N + 1 : ℕ) * Real.sqrt t)))
      (Pi.single ℓ (-1 / (2 * Real.sqrt (N + 1 : ℕ) * Real.sqrt (1 - t)))) :
        (Fin N ⊕ Unit) ⊕ R → ℝ) ⬝ᵥ
    (Sum.elim (cavityCoef N t σ) (Pi.single ℓ (Real.sqrt ((1 - t) / (N + 1)))) :
        (Fin N ⊕ Unit) ⊕ R → ℝ) = 0 := by
  rw [cavityTimeCoef_dotProduct ht]
  simp [← sq]

/-- **(2.60), distinct replicas:** `E S'^ℓ S^{ℓ'} = ε_σ ε_τ / (2 (N + 1))` for `ℓ ≠ ℓ'`. -/
theorem cavityTimeCoef_dotProduct_of_ne (ht : t ∈ Set.Ioo (0 : ℝ) 1) (σ τ : PerceptronSpin N)
    {ℓ ℓ' : R} (h : ℓ ≠ ℓ') :
    (Sum.elim (Sum.elim (fun _ : Fin N => (0 : ℝ))
        (fun _ : Unit => ((σ.2 : ℤ) : ℝ) / (2 * Real.sqrt (N + 1 : ℕ) * Real.sqrt t)))
      (Pi.single ℓ (-1 / (2 * Real.sqrt (N + 1 : ℕ) * Real.sqrt (1 - t)))) :
        (Fin N ⊕ Unit) ⊕ R → ℝ) ⬝ᵥ
    (Sum.elim (cavityCoef N t τ) (Pi.single ℓ' (Real.sqrt ((1 - t) / (N + 1)))) :
        (Fin N ⊕ Unit) ⊕ R → ℝ) =
      ((σ.2 : ℤ) : ℝ) * ((τ.2 : ℤ) : ℝ) / (2 * (N + 1)) := by
  rw [cavityTimeCoef_dotProduct ht]
  simp [h]

end DotProduct

/-! ### Full Gaussian expectation form of (2.60) and Exercise 2.3.3 -/

section OneStepStein

universe uJ

/-- The `k`-th field is a linear form in the vector `(g, a, ξ)` of all the Gaussian variables. -/
private theorem smartPathField_eq_dotProduct_all {N M : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (k : Fin M) (x : Fin N → ℝ) (y z : ℝ) (ℓ : R)
    (w : (Fin M × Fin N) ⊕ (Fin M ⊕ (R × Fin M)) → ℝ) :
    (∑ i, w (Sum.inl (k, i)) * x i) + y * w (Sum.inr (Sum.inl k)) +
        z * w (Sum.inr (Sum.inr (ℓ, k))) =
      Sum.elim (fun p => if p.1 = k then x p.2 else 0)
        (Sum.elim (Pi.single k y) (Pi.single (ℓ, k) z)) ⬝ᵥ w := by
  simp [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Pi.single_apply, ite_mul,
    Finset.sum_ite_irrel, mul_comm (x _), add_assoc]

/-- **Gaussian expectation form of relations (2.60) across all rows and replicas.**
Over the i.i.d. standard Gaussian vector `w = (g_{k,i}, a_k, ξ_k^ℓ)`, the expectation of
`S'^ℓ_{k,t}(σ) * S^{ℓ'}_{k',t}(τ)` vanishes when `k ≠ k'` (disjoint Gaussian coordinates) and
equals `(ε_σ ε_τ - 1_{ℓ = ℓ'}) / (2 (N + 1))` when `k = k'`. -/
theorem integral_cavityTimeDeriv_mul_smartPathField
    {N M : ℕ} {R : Type uJ} [Fintype R] [DecidableEq R]
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (k k' : Fin M) (σ τ : PerceptronSpin N) (ℓ ℓ' : R) :
    let K := (Fin M × Fin N) ⊕ (Fin M ⊕ (R × Fin M))
    let γ := Measure.pi fun _ : K => gaussianReal 0 1
    let S' (w : K → ℝ) : ℝ :=
      (1 / (2 * Real.sqrt (N + 1 : ℕ))) *
        (w (Sum.inr (Sum.inl k)) * ((σ.2 : ℤ) : ℝ) / Real.sqrt t -
          w (Sum.inr (Sum.inr (ℓ, k))) / Real.sqrt (1 - t))
    let S (w : K → ℝ) : ℝ :=
      (Real.sqrt (N + 1 : ℕ))⁻¹ * (∑ i : Fin N, w (Sum.inl (k', i)) * ((τ.1 i : ℤ) : ℝ)) +
        Real.sqrt (t / (N + 1)) * w (Sum.inr (Sum.inl k')) * ((τ.2 : ℤ) : ℝ) +
        Real.sqrt ((1 - t) / (N + 1)) * w (Sum.inr (Sum.inr (ℓ', k')))
    ∫ w, S' w * S w ∂γ =
      if k = k' then
        (((σ.2 : ℤ) : ℝ) * ((τ.2 : ℤ) : ℝ) - if ℓ = ℓ' then 1 else 0) / (2 * (N + 1))
      else 0 := by
  intro K γ S' S
  let c' : K → ℝ := Sum.elim 0 (Sum.elim
    (Pi.single k (((σ.2 : ℤ) : ℝ) / (2 * Real.sqrt (N + 1 : ℕ) * Real.sqrt t)))
    (Pi.single (ℓ, k) (-1 / (2 * Real.sqrt (N + 1 : ℕ) * Real.sqrt (1 - t)))))
  let c : K → ℝ := Sum.elim
    (fun p => if p.1 = k' then (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ.1 p.2 : ℤ) : ℝ) else 0)
    (Sum.elim
      (Pi.single k' (Real.sqrt (t / (N + 1)) * ((τ.2 : ℤ) : ℝ)))
      (Pi.single (ℓ', k') (Real.sqrt ((1 - t) / (N + 1)))))
  have hS' (w : K → ℝ) : S' w = c' ⬝ᵥ w := by
    change S' w = ∑ x : K, c' x * w x
    rw [Fintype.sum_sum_type]
    simp only [c', Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add, Fintype.sum_sum_type, Pi.single_apply, ite_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, S']
    ring
  have hS (w : K → ℝ) : S w = c ⬝ᵥ w := by
    refine Eq.trans ?_ (smartPathField_eq_dotProduct_all k'
      (fun i => (Real.sqrt (N + 1 : ℕ))⁻¹ * ((τ.1 i : ℤ) : ℝ)) _ _ ℓ' w)
    simp only [S, Finset.mul_sum]
    ring_nf
  simp_rw [hS', hS]
  rw [integral_dotProduct_mul_dotProduct_pi_gaussianReal]
  have hdot : c' ⬝ᵥ c =
      (Pi.single k (((σ.2 : ℤ) : ℝ) / (2 * Real.sqrt (N + 1 : ℕ) * Real.sqrt t)) : Fin M → ℝ) k' *
        (Real.sqrt (t / (N + 1)) * ((τ.2 : ℤ) : ℝ)) +
      (Pi.single (ℓ, k) (-1 / (2 * Real.sqrt (N + 1 : ℕ) * Real.sqrt (1 - t))) :
        R × Fin M → ℝ) (ℓ', k') * Real.sqrt ((1 - t) / (N + 1)) := by
    dsimp only [c', c]
    rw [sumElim_dotProduct_sumElim, zero_dotProduct, zero_add,
      sumElim_dotProduct_sumElim, dotProduct_single, dotProduct_single]
  rw [hdot]
  by_cases hk : k = k'
  · subst hk
    simp only [↓reduceIte, Pi.single_eq_same]
    rw [← cavityTimeCoef_dotProduct (R := R) ht σ τ ℓ ℓ']
    dsimp only [cavityCoef]
    rw [sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim, single_dotProduct]
    simp [dotProduct, Pi.single_apply, eq_comm]
  · have hk' : k' ≠ k := Ne.symm hk
    have hpair : (ℓ', k') ≠ (ℓ, k) := fun h => hk' (congrArg Prod.snd h)
    rw [Pi.single_eq_of_ne hk', Pi.single_eq_of_ne hpair]
    simp [hk]

/-- Exact state-space split of a `(M + 1)`-constraint replica average into the `M`-constraint
Gibbs law and the last auxiliary Gaussian `ξ_M` indexed by `Unit`. -/
theorem smartPath_last_replica_split_eq
    {N M : ℕ} {J : Type uJ} [Fintype J]
    {u : ℝ → ℝ} (hu : Measurable u) {D : ℝ} (hD : ∀ x, u x ≤ D)
    (t : ℝ) (ω : SmartPathDisorder N (M + 1))
    (G : (J → SmartPathState N M × (Unit → ℝ)) → ℝ) :
    ∫ σ : J → SmartPathState N (M + 1),
      G (fun r => (((σ r).1, Fin.init (σ r).2), fun _ => (σ r).2 (Fin.last M)))
      ∂(Measure.pi fun _ : J => (smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω)) =
    ∫ τ : J → SmartPathState N M × (Unit → ℝ), G τ
      ∂(Measure.pi fun _ : J =>
        (((smartPathBase N M).tilted
            (smartPathEnergy u t ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2))).prod
          (Measure.pi fun _ : Unit => gaussianReal 0 1)).tilted
        fun y : SmartPathState N M × (Unit → ℝ) =>
          u (cavityCoef N t y.1.1 ⬝ᵥ
              Sum.elim (ω.1.1 (Fin.last M)) (fun _ : Unit => ω.1.2 (Fin.last M)) +
            Real.sqrt ((1 - t) / (N + 1)) * y.2 ())) := by
  let γ₁ : Measure ℝ := gaussianReal 0 1
  let e : SmartPathState N (M + 1) ≃ᵐ SmartPathState N M × (Unit → ℝ) :=
    (smartPathStateSplit N M).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (MeasurableEquiv.funUnique Unit ℝ).symm)
  have he_apply (x : SmartPathState N (M + 1)) :
      e x = ((x.1, Fin.init x.2), fun _ => x.2 (Fin.last M)) := by
    change (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.funUnique Unit ℝ).symm) (smartPathStateSplit N M x) = _
    rw [smartPathStateSplit_apply]
    rfl
  have hmp_e : MeasurePreserving ⇑e (smartPathBase N (M + 1))
      ((smartPathBase N M).prod (Measure.pi fun _ : Unit => γ₁)) := by
    have h1 := measurePreserving_smartPathStateSplit N M
    have h2 := (MeasurePreserving.id (smartPathBase N M)).prod
      (measurePreserving_funUnique γ₁ Unit).symm
    exact h2.comp h1
  let E₀ : SmartPathState N M → ℝ :=
    smartPathEnergy u t ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2)
  let V_dst : SmartPathState N M × (Unit → ℝ) → ℝ := fun y =>
    u (cavityCoef N t y.1.1 ⬝ᵥ
        Sum.elim (ω.1.1 (Fin.last M)) (fun _ : Unit => ω.1.2 (Fin.last M)) +
      Real.sqrt ((1 - t) / (N + 1)) * y.2 ())
  have hE_comp : smartPathEnergy u t ω ∘ e.symm = (fun y => E₀ y.1) + V_dst := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    change smartPathEnergy u t ω (e.symm (e x)) = E₀ (e x).1 + V_dst (e x)
    rw [MeasurableEquiv.symm_apply_apply, smartPathEnergy_eq_init_add u t ω x, he_apply]
    dsimp only [E₀, V_dst]
    rw [smartPathField_last_eq_dotProduct]
  have hmap_tilt : ((smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω)).map e =
      (((smartPathBase N M).tilted E₀).prod (Measure.pi fun _ : Unit => γ₁)).tilted V_dst := by
    rw [map_tilted_measurableEquiv e hmp_e, hE_comp]
    have hexp_E₀ : Integrable (fun y : SmartPathState N M × (Unit → ℝ) => Real.exp (E₀ y.1))
        ((smartPathBase N M).prod (Measure.pi fun _ : Unit => γ₁)) :=
      (integrable_exp_perceptron_smart_path_energy hu hD _ t).comp_fst _
    rw [← tilted_tilted hexp_E₀ V_dst, tilted_prod_comp_fst]
  have : IsProbabilityMeasure ((smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω)) :=
    isProbabilityMeasure_tilted_perceptron_smart_path_energy hu hD ω t
  have hrhs := (integral_pi_map_equiv
    ((smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω)) e G).symm
  rw [hmap_tilt] at hrhs
  simp_rw [he_apply] at hrhs
  exact hrhs

private lemma measurable_integral_pi_last_split
    {N M : ℕ} {J : Type uJ} [Fintype J] (t : ℝ)
    {u : ℝ → ℝ} (hu : Measurable u) {D : ℝ} (hD : ∀ x, u x ≤ D)
    {F : (SmartPathDisorder N M × (Fin N ⊕ Unit → ℝ)) →
      (J → SmartPathState N M × (Unit → ℝ)) → ℝ}
    (hF : Measurable fun p : (SmartPathDisorder N M × (Fin N ⊕ Unit → ℝ)) ×
      (J → SmartPathState N M × (Unit → ℝ)) => F p.1 p.2) :
    let μ₀ (ω : SmartPathDisorder N M) :=
      (smartPathBase N M).tilted (smartPathEnergy u t ω)
    let γ_aux := Measure.pi fun _ : Unit => gaussianReal 0 1
    let α_sh (σ : PerceptronSpin N) : Fin N ⊕ Unit → ℝ := cavityCoef N t σ
    let α_aux : Unit → ℝ := fun _ => Real.sqrt ((1 - t) / (N + 1))
    let S (w : Fin N ⊕ Unit → ℝ) (q : SmartPathState N M × (Unit → ℝ)) : ℝ :=
      α_sh q.1.1 ⬝ᵥ w + α_aux ⬝ᵥ q.2
    Measurable fun p => ∫ σ : J → SmartPathState N M × (Unit → ℝ), F p σ
      ∂(Measure.pi fun _ : J => ((μ₀ p.1).prod γ_aux).tilted (fun x => u (S p.2 x))) := by
  intro μ₀ γ_aux α_sh α_aux S
  let Ω := SmartPathDisorder N M
  let W := Fin N ⊕ Unit → ℝ
  let T := SmartPathState N M × (Unit → ℝ)
  have hS : Measurable fun p : W × T => S p.1 p.2 :=
    (Measurable.dotProduct ((measurable_of_finite α_sh).comp (measurable_fst.comp
      (measurable_fst.comp measurable_snd))) measurable_fst).add
      (Measurable.dotProduct measurable_const (measurable_snd.comp measurable_snd))
  let V (p : Ω × W) (x : T) : ℝ := u (S p.2 x)
  have hp : Measurable (fun p : (Ω × W) × T => (p.1.2, p.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hV₀ := (hu.comp hS).comp hp
  have hV : Measurable fun p : (Ω × W) × T => V p.1 p.2 := hV₀
  exact measurable_integral_pi_tilted_prod_tilted (smartPathBase N M) γ_aux
    (E := smartPathEnergy u t) (V := V) (F := F)
    (measurable_smartPathEnergy hu t) (fun ω =>
      integrable_exp_perceptron_smart_path_energy hu hD ω t) hV hF

/-- Transport of a jointly measurable split last-constraint replica average to the full
`(M + 1)`-constraint smart-path Gibbs law. -/
theorem integral_pi_last_split_eq_smartPath
    {N M : ℕ} {J : Type uJ} [Fintype J]
    {u : ℝ → ℝ} (hu : Measurable u) {D : ℝ} (hD : ∀ x, u x ≤ D)
    (t : ℝ) (v : ℝ≥0)
    {G : (SmartPathDisorder N M × (Fin N ⊕ Unit → ℝ)) →
      (J → SmartPathState N M × (Unit → ℝ)) → ℝ}
    (hG : Measurable fun p : (SmartPathDisorder N M × (Fin N ⊕ Unit → ℝ)) ×
      (J → SmartPathState N M × (Unit → ℝ)) => G p.1 p.2) :
    let P₀ := smartPathDisorder (Measure.pi fun _ : Fin M =>
      Measure.pi fun _ : Fin N => gaussianReal 0 1) v
    let Pfull := smartPathDisorder (Measure.pi fun _ : Fin (M + 1) =>
      Measure.pi fun _ : Fin N => gaussianReal 0 1) v
    let γ_sh := Measure.pi fun _ : Fin N ⊕ Unit => gaussianReal 0 1
    let γ_aux := Measure.pi fun _ : Unit => gaussianReal 0 1
    let μ₀ (ω : SmartPathDisorder N M) :=
      (smartPathBase N M).tilted (smartPathEnergy u t ω)
    let α_sh (σ : PerceptronSpin N) : Fin N ⊕ Unit → ℝ := cavityCoef N t σ
    let α_aux : Unit → ℝ := fun _ => Real.sqrt ((1 - t) / (N + 1))
    let S (w : Fin N ⊕ Unit → ℝ) (q : SmartPathState N M × (Unit → ℝ)) : ℝ :=
      α_sh q.1.1 ⬝ᵥ w + α_aux ⬝ᵥ q.2
    let splitΩ (ω : SmartPathDisorder N (M + 1)) :=
      (((Fin.init ω.1.1, Fin.init ω.1.2), ω.2),
        Sum.elim (ω.1.1 (Fin.last M)) (fun _ : Unit => ω.1.2 (Fin.last M)))
    let splitT (x : SmartPathState N (M + 1)) : SmartPathState N M × (Unit → ℝ) :=
      ((x.1, Fin.init x.2), fun _ => x.2 (Fin.last M))
    ∫ p, ∫ σ, G p σ
        ∂(Measure.pi fun _ : J => ((μ₀ p.1).prod γ_aux).tilted (fun x => u (S p.2 x)))
        ∂(P₀.prod γ_sh) =
      ∫ ω, ∫ σ, G (splitΩ ω) (fun r => splitT (σ r))
        ∂(Measure.pi fun _ : J => (smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω))
        ∂Pfull := by
  intro P₀ Pfull γ_sh γ_aux μ₀ α_sh α_aux S splitΩ splitT
  let I (p : SmartPathDisorder N M × (Fin N ⊕ Unit → ℝ)) :=
    ∫ σ, G p σ ∂(Measure.pi fun _ : J => ((μ₀ p.1).prod γ_aux).tilted (fun x => u (S p.2 x)))
  have hIm : Measurable I := measurable_integral_pi_last_split t hu hD hG
  have hmp : MeasurePreserving splitΩ Pfull (P₀.prod γ_sh) :=
    measurePreserving_smartPathDisorder_lastSplit N M v
  rw [← hmp.integral_comp_of_aestronglyMeasurable hIm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hs (x : SmartPathState N M × (Unit → ℝ)) :
      S (splitΩ ω).2 x = cavityCoef N t x.1.1 ⬝ᵥ
          Sum.elim (ω.1.1 (Fin.last M)) (fun _ : Unit => ω.1.2 (Fin.last M)) +
        Real.sqrt ((1 - t) / (N + 1)) * x.2 () := by
    simp [S, α_sh, α_aux, splitΩ, dotProduct]
  change (∫ σ, G (splitΩ ω) σ
      ∂(Measure.pi fun _ : J => ((μ₀ (splitΩ ω).1).prod γ_aux).tilted
        (fun x => u (S (splitΩ ω).2 x)))) = _
  simp_rw [hs]
  exact (smartPath_last_replica_split_eq hu hD t ω (G (splitΩ ω))).symm

end OneStepStein

/-! ### One step of integration by parts for a general field energy -/

section FieldEnergy

variable {N M : ℕ}

variable {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold]
  {ρ : Measure (PerceptronSpin N)} [IsFiniteMeasure ρ] [NeZero ρ] {t : ℝ}
  {V : (Fin M → ℝ) → ℝ} {V' V'' : Fin M → (Fin M → ℝ) → ℝ} {B D D₂ : ℝ}

/-- The energy of the last spin in its random field is bounded. -/
private theorem spin_mul_field_le (t : ℝ) (ω : SmartPathDisorder N M) (x : SmartPathState N M) :
    ((x.1.2 : ℤ) : ℝ) * √(1 - t) * ω.2 ≤ |√(1 - t) * ω.2| := by
  rw [mul_assoc]
  exact (le_abs_self _).trans (by rw [abs_mul, abs_unit_intCast, one_mul])

/-- **One step of Gaussian integration by parts in `a_k` and `ξ_k` together (Exercise 2.3.3).**
Let `S'` be the time derivative of the `k`-th field of the replica `ℓ`, and let the bounded
observable `F` depend neither on `a_k` nor on the variable `ξ_k` of the replica `ℓ`. The variance of
the field does not depend on the time, so the diagonal terms cancel, and `ν_t(F S' ∂_kV(S^ℓ))` is
the sum over the other replicas minus the term of a new replica, with the factor
`1 / (2 (N + 1))`. -/
theorem integrable_and_integral_smartPathFieldDeriv_mul_partial {J : Type*} [Fintype J]
    [DecidableEq J] (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (v : ℝ≥0) (k : Fin M) (ℓ : J) {F : SmartPathDisorder N M → (J → SmartPathState N M) → ℝ}
    (hF : Measurable (uncurry F)) {C : ℝ} (hFb : ∀ ω σ, |F ω σ| ≤ C)
    (hFa : ∀ ω τ, F (smartPathDisorderUpdate ω k τ) = F ω)
    (hFξ : ∀ ω σ τ, F ω (update σ ℓ ((σ ℓ).1, update (σ ℓ).2 k τ)) = F ω σ) :
    let P := smartPathDisorder Pold v
    let μ ω := (smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω)
    let A ω := ∫ σ : J → SmartPathState N M, F ω σ * (1 / (2 * √(N + 1 : ℕ)) *
      (ω.1.2 k * (((σ ℓ).1.2 : ℤ) : ℝ) / √t - (σ ℓ).2 k / √(1 - t))) *
        V' k (smartPathField t ω (σ ℓ)) ∂(Measure.pi fun _ : J => μ ω)
    Integrable A P ∧ ∫ ω, A ω ∂P = 1 / (2 * (N + 1)) *
      ((∑ j ∈ Finset.univ.erase ℓ, ∫ ω, ∫ σ : J → SmartPathState N M,
          F ω σ * smartPathFieldKernel V' t ω k (σ ℓ) (σ j) ∂(Measure.pi fun _ : J => μ ω) ∂P) -
        Fintype.card J * ∫ ω, ∫ σ : Option J → SmartPathState N M, F ω (fun j => σ (some j)) *
          smartPathFieldKernel V' t ω k (σ (some ℓ)) (σ none) ∂(Measure.pi fun _ => μ ω) ∂P) := by
  intro P μ A
  have h := (isStdGaussianCoord_smartPathDisorder_coupling (Pold := Pold) v k)
    |>.integrable_and_integral_pi_tilted_coord_sub_coord
    (hV.hasDerivAt_comp_update · k) (hV.hasDerivAt_partial_comp_update · k) hV.measurable
    (hV.measurable_partial k) (hV.measurable_partial₂ k) hV.le (hV.abs_partial_le k)
    (hV.abs_partial₂_le k) (e := fun ω x => ((x.1.2 : ℤ) : ℝ) * √(1 - t) * ω.2)
    (Y := smartPathField t) (by fun_prop) (measurable_pi_iff.2 (measurable_smartPathField t))
    (fun ω => ⟨|√(1 - t) * ω.2|, spin_mul_field_le t ω⟩)
    (ε := fun x => ((x.1.2 : ℤ) : ℝ)) (by fun_prop) (fun x => by rw [← sq, Int.units_cast_sq])
    hF hFb ℓ (integrable_coupling_smartPathDisorder v k) (smartPathDisorderUpdate_self · k)
    (isStdGaussianCoord_smartPathBase_auxiliary (ρ := ρ) k) (integrable_auxiliary_smartPathBase k)
    (fun x => by simp) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (smartPath_sqrt_scaling_prefactor_eq (N := N) ht.1)
    (smartPath_sqrt_scaling_prefactor_eq (sub_pos.2 ht.2))
    (fun ω x => ⟨_, fun τ => by rw [smartPathField_disorderUpdate_eq]; push_cast; rfl⟩)
    (fun ω x => ⟨_, fun τ => by rw [smartPathField_xi_eq]; push_cast; rfl⟩) hFa hFξ
  have hA : A = fun ω => ∫ σ : J → SmartPathState N M, F ω σ *
      ((1 / (2 * √(N + 1 : ℕ)) * (1 / √t) * (ω.1.2 k * (((σ ℓ).1.2 : ℤ) : ℝ)) -
        1 / (2 * √(N + 1 : ℕ)) * (1 / √(1 - t)) * (σ ℓ).2 k) *
          V' k (smartPathField t ω (σ ℓ))) ∂(Measure.pi fun _ : J => μ ω) := by
    refine funext fun ω => integral_congr_ae (ae_of_all _ fun σ => ?_)
    ring
  simp only [hA, smartPathFieldKernel_eq_mul]
  exact h

/-- **Term I of (2.23)-(2.24) in one step.** The integrations by parts in `a_k` and `ξ_k` together,
for the replica difference of the `k`-th term of the derivative of the energy. The observable `F`
does not depend on the variables `ξ_k`. -/
theorem integral_replicaDiff_smartPathFieldDeriv_mul_partial {R : Type*} [Fintype R]
    [LinearOrder R] (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (v : ℝ≥0) (k : Fin M) {F : (R → SmartPathState N M) → ℝ} (hF : Measurable F) {C : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) (hFξ : ∀ σ ℓ τ, F (update σ ℓ ((σ ℓ).1, update (σ ℓ).2 k τ)) = F σ) :
    let μ ω := (smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω)
    ∫ ω, replicaDiff (μ ω) F (fun x => (1 / (2 * √(N + 1 : ℕ)) *
        (ω.1.2 k * ((x.1.2 : ℤ) : ℝ) / √t - x.2 k / √(1 - t))) * V' k (smartPathField t ω x))
        ∂smartPathDisorder Pold v =
      1 / (N + 1) * ∫ ω, replicaPairAverage (μ ω) F (smartPathFieldKernel V' t ω k)
        ∂smartPathDisorder Pold v := by
  intro μ
  have h := ((isStdGaussianCoord_smartPathDisorder_coupling (Pold := Pold) v k)
    |>.integrable_and_integral_replicaDiff_coord_sub_coord
    (integrable_coupling_smartPathDisorder v k) (smartPathDisorderUpdate_self · k)
    (isStdGaussianCoord_smartPathBase_auxiliary (ρ := ρ) k) (integrable_auxiliary_smartPathBase k)
    (fun x => by simp) (hV.hasDerivAt_comp_update · k) (hV.hasDerivAt_partial_comp_update · k)
    hV.measurable (hV.measurable_partial k) (hV.measurable_partial₂ k) hV.le (hV.abs_partial_le k)
    (hV.abs_partial₂_le k) (e := fun ω x => ((x.1.2 : ℤ) : ℝ) * √(1 - t) * ω.2)
    (Y := smartPathField t) (by fun_prop) (measurable_pi_iff.2 (measurable_smartPathField t))
    (fun ω => ⟨|√(1 - t) * ω.2|, spin_mul_field_le t ω⟩) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (ε := fun x => ((x.1.2 : ℤ) : ℝ)) (by fun_prop) (fun x => by rw [← sq, Int.units_cast_sq])
    (smartPath_sqrt_scaling_prefactor_eq (N := N) ht.1)
    (smartPath_sqrt_scaling_prefactor_eq (sub_pos.2 ht.2))
    (fun ω x => ⟨_, fun τ => by rw [smartPathField_disorderUpdate_eq]; push_cast; rfl⟩)
    (fun ω x => ⟨_, fun τ => by rw [smartPathField_xi_eq]; push_cast; rfl⟩) hF hFb hFξ).2
  have hX (ω : SmartPathDisorder N M) (x : SmartPathState N M) : (1 / (2 * √(N + 1 : ℕ)) *
        (ω.1.2 k * ((x.1.2 : ℤ) : ℝ) / √t - x.2 k / √(1 - t))) * V' k (smartPathField t ω x) =
      (1 / (2 * √(N + 1 : ℕ)) * (1 / √t) * (ω.1.2 k * ((x.1.2 : ℤ) : ℝ)) -
        1 / (2 * √(N + 1 : ℕ)) * (1 / √(1 - t)) * x.2 k) * V' k (smartPathField t ω x) := by
    ring
  have hκ : 2 * (1 / (2 * ((N : ℝ) + 1))) = 1 / (N + 1) := by field_simp
  simp only [hX, funext₂ (smartPathFieldKernel_eq_mul V' t _ k), ← hκ]
  exact h

/-- **Exercise 2.3.3, recovery of term I of (2.23)-(2.24) in one step, for a general field energy
and any constraint `k`.** The one-step formula, summed over the replicas `ℓ ∈ R` minus `|R|` times
the formula for a new replica, is `1 / (N + 1)` times the expected `replicaPairAverage` of the
kernel `ε ε' ∂_kV(S) ∂_kV(S')`. The observable `F` does not depend on the variables `ξ_k`. -/
theorem sum_integral_smartPathFieldDeriv_sub_eq_replicaPairAverage {R : Type*} [Fintype R]
    [LinearOrder R] (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hV : SmartPathFieldPotential V V' V'' B D D₂)
    (v : ℝ≥0) (k : Fin M) {F : (R → SmartPathState N M) → ℝ} (hF : Measurable F) {C : ℝ}
    (hFb : ∀ σ, |F σ| ≤ C) (hFξ : ∀ σ ℓ τ, F (update σ ℓ ((σ ℓ).1, update (σ ℓ).2 k τ)) = F σ) :
    let P := smartPathDisorder Pold v
    let μ ω := (smartBase[ρ, M]).tilted (smartPathFieldEnergy V t ω)
    let X ω (x : SmartPathState N M) := (1 / (2 * √(N + 1 : ℕ)) *
      (ω.1.2 k * ((x.1.2 : ℤ) : ℝ) / √t - x.2 k / √(1 - t))) * V' k (smartPathField t ω x)
    (∑ ℓ, ∫ ω, ∫ σ : R → SmartPathState N M, F σ * X ω (σ ℓ) ∂(Measure.pi fun _ => μ ω) ∂P) -
        Fintype.card R * ∫ ω, ∫ σ : Option R → SmartPathState N M, F (fun r => σ (some r)) *
          X ω (σ none) ∂(Measure.pi fun _ => μ ω) ∂P =
      1 / (N + 1) * ∫ ω, replicaPairAverage (μ ω) F (smartPathFieldKernel V' t ω k) ∂P := by
  intro P μ X
  have hX ω : Measurable (X ω) := (by fun_prop : Measurable fun x : SmartPathState N M =>
    1 / (2 * √(N + 1 : ℕ)) * (ω.1.2 k * ((x.1.2 : ℤ) : ℝ) / √t - x.2 k / √(1 - t))).mul
      ((hV.measurable_partial k).comp (measurable_pi_iff.2 fun k' =>
        (measurable_smartPathField t k').comp measurable_prodMk_left))
  have hμ ω : IsProbabilityMeasure (μ ω) := isProbabilityMeasure_tilted_of_ae_le
    (μ := smartBase[ρ, M]) ((measurable_smartPathFieldEnergy hV.measurable t).comp
      measurable_prodMk_left).aemeasurable
    (ae_of_all _ fun x => add_le_add (spin_mul_field_le t ω x) (hV.le _))
  have hlift (ℓ : R) ω : ∫ σ : R → SmartPathState N M, F σ * X ω (σ ℓ) ∂(Measure.pi fun _ => μ ω) =
      ∫ σ : Option R → SmartPathState N M, F (fun r => σ (some r)) * X ω (σ (some ℓ))
        ∂(Measure.pi fun _ => μ ω) :=
    (integral_pi_comp_injective (μ ω) (Option.some_injective R)
      (fun σ : R → SmartPathState N M => F σ * X ω (σ ℓ))
      (hF.mul ((hX ω).comp (measurable_pi_apply ℓ))).aestronglyMeasurable).symm
  have hF' : Measurable fun σ : Option R → SmartPathState N M => F fun r => σ (some r) :=
    hF.comp (by fun_prop)
  have hI (o : Option R) : Integrable (fun ω => ∫ σ : Option R → SmartPathState N M,
      F (fun r => σ (some r)) * X ω (σ o) ∂(Measure.pi fun _ => μ ω)) P := by
    refine (integrable_and_integral_smartPathFieldDeriv_mul_partial (Pold := Pold) (ρ := ρ) ht hV v
      k o (F := fun _ σ => F fun r => σ (some r)) (hF'.comp measurable_snd) (fun _ σ => hFb _)
      (fun _ _ => rfl) fun _ σ τ => ?_).1.congr (ae_of_all _ fun ω =>
        integral_congr_ae (ae_of_all _ fun σ => mul_assoc _ _ _))
    rcases o with _ | ℓ
    · simp
    · simpa only [← update_comp_eq_of_injective' _ (Option.some_injective R)] using
        hFξ (fun r => σ (some r)) ℓ τ
  rw [← integral_replicaDiff_smartPathFieldDeriv_mul_partial ht hV v k hF hFb hFξ]
  simp only [hlift]
  rw [← integral_finsetSum _ fun ℓ _ => hI (some ℓ), ← integral_const_mul,
    ← integral_sub (integrable_finsetSum _ fun ℓ _ => hI (some ℓ)) ((hI none).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun ω => (replicaDiff_eq (μ ω) F (X ω)).symm)

end FieldEnergy

/-! ### Exercise 2.3.3 for the perceptron -/

section Perceptron

/-- **Exercise 2.3.3, one-step Stein formula for the last constraint.**
For a bounded jointly measurable observable `f` of the old disorder and old replica states,
`ν_t(S'^ℓ_{M,t} u'(S^ℓ_{M,t}) f)` equals
`1/(2(N+1)) (∑_{j ≠ ℓ} ν_t(ε_ℓ ε_j u'(S^ℓ) u'(S^j) f) - |J| ν_t(ε_ℓ ε_* u'(S^ℓ) u'(S^*) f))`. -/
theorem integral_smartPathFieldDeriv_mul_deriv_last
    {N M : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {u : ℝ → ℝ} {B D D₂ : ℝ} (hu : SmartPathPotential₂ u B D D₂)
    (v : ℝ≥0) (ℓ : J)
    {f : SmartPathDisorder N M → (J → SmartPathState N M) → ℝ}
    (hf : Measurable fun p : SmartPathDisorder N M × (J → SmartPathState N M) => f p.1 p.2)
    {C_f : ℝ} (hfb : ∀ ω a, |f ω a| ≤ C_f) :
    let P := smartPathDisorder
      (Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin N => gaussianReal 0 1) v
    let S' (ω : SmartPathDisorder N (M + 1)) (x : SmartPathState N (M + 1)) : ℝ :=
      (1 / (2 * Real.sqrt (N + 1 : ℕ))) *
        (ω.1.2 (Fin.last M) * ((x.1.2 : ℤ) : ℝ) / Real.sqrt t -
          x.2 (Fin.last M) / Real.sqrt (1 - t))
    let f_ext (ω : SmartPathDisorder N (M + 1)) (σ : J → SmartPathState N (M + 1)) : ℝ :=
      f ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2) (fun r => ((σ r).1, Fin.init (σ r).2))
    ∫ ω, ∫ σ : J → SmartPathState N (M + 1),
        f_ext ω σ * S' ω (σ ℓ) * deriv u (smartPathField t ω (σ ℓ) (Fin.last M))
        ∂(Measure.pi fun _ : J => (smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω)) ∂P =
      (1 / (2 * (N + 1))) *
        ((∑ j ∈ Finset.univ.erase ℓ,
          ∫ ω, ∫ σ : J → SmartPathState N (M + 1),
            f_ext ω σ * (((σ ℓ).1.2 : ℤ) : ℝ) * (((σ j).1.2 : ℤ) : ℝ) *
              deriv u (smartPathField t ω (σ ℓ) (Fin.last M)) *
              deriv u (smartPathField t ω (σ j) (Fin.last M))
            ∂(Measure.pi fun _ : J =>
              (smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω)) ∂P) -
        (Fintype.card J : ℝ) *
          ∫ ω, ∫ σ : Option J → SmartPathState N (M + 1),
            f_ext ω (fun r => σ (some r)) *
              (((σ (some ℓ)).1.2 : ℤ) : ℝ) * (((σ none).1.2 : ℤ) : ℝ) *
              deriv u (smartPathField t ω (σ (some ℓ)) (Fin.last M)) *
              deriv u (smartPathField t ω (σ none) (Fin.last M))
            ∂(Measure.pi fun _ : Option J =>
              (smartPathBase N (M + 1)).tilted (smartPathEnergy u t ω)) ∂P) := by
  have hi : Measurable fun p : SmartPathDisorder N (M + 1) × (J → SmartPathState N (M + 1)) =>
      ((((Fin.init p.1.1.1, Fin.init p.1.1.2), p.1.2), fun r => ((p.2 r).1, Fin.init (p.2 r).2)) :
        SmartPathDisorder N M × (J → SmartPathState N M)) := by
    simp only [Fin.init_def]
    fun_prop
  have h := (integrable_and_integral_smartPathFieldDeriv_mul_partial (ρ := Measure.count)
    (Pold := Measure.pi fun _ : Fin (M + 1) => Measure.pi fun _ : Fin N => gaussianReal 0 1) ht
    hu.toField v (Fin.last M) ℓ
    (F := fun ω σ => f ((Fin.init ω.1.1, Fin.init ω.1.2), ω.2) fun r => ((σ r).1, Fin.init (σ r).2))
    (hf.comp hi) (fun _ _ => hfb _ _)
    (fun ω τ => by simp [smartPathDisorderUpdate]) fun ω σ τ => congrArg _ (funext fun r => by
      rcases eq_or_ne r ℓ with rfl | hr <;> simp [*])).2
  simp only [smartPathFieldKernel_eq, ← mul_assoc] at h ⊢
  exact h

/-- **Exercise 2.3.3, one-step Stein formula for any constraint `k` (spin-only observable).** -/
theorem integral_smartPathFieldDeriv_mul_deriv_constraint
    {N M : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {u : ℝ → ℝ} {B D D₂ : ℝ} (hu : SmartPathPotential₂ u B D D₂)
    (v : ℝ≥0) (k : Fin M) (ℓ : J)
    (f : (J → PerceptronSpin N) → ℝ) :
    let P := smartPathDisorder
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v
    let μ (ω : SmartPathDisorder N M) :=
      (smartPathBase N M).tilted (smartPathEnergy u t ω)
    let S' (ω : SmartPathDisorder N M) (x : SmartPathState N M) : ℝ :=
      (1 / (2 * Real.sqrt (N + 1 : ℕ))) *
        (ω.1.2 k * ((x.1.2 : ℤ) : ℝ) / Real.sqrt t - x.2 k / Real.sqrt (1 - t))
    ∫ ω, ∫ σ : J → SmartPathState N M,
        f (fun r => (σ r).1) * S' ω (σ ℓ) * deriv u (smartPathField t ω (σ ℓ) k)
        ∂(Measure.pi fun _ : J => μ ω) ∂P =
      (1 / (2 * (N + 1))) *
        ((∑ j ∈ Finset.univ.erase ℓ,
          ∫ ω, ∫ σ : J → SmartPathState N M,
            f (fun r => (σ r).1) * (((σ ℓ).1.2 : ℤ) : ℝ) * (((σ j).1.2 : ℤ) : ℝ) *
              deriv u (smartPathField t ω (σ ℓ) k) * deriv u (smartPathField t ω (σ j) k)
            ∂(Measure.pi fun _ : J => μ ω) ∂P) -
        (Fintype.card J : ℝ) *
          ∫ ω, ∫ σ : Option J → SmartPathState N M,
            f (fun r => (σ (some r)).1) *
              (((σ (some ℓ)).1.2 : ℤ) : ℝ) * (((σ none).1.2 : ℤ) : ℝ) *
              deriv u (smartPathField t ω (σ (some ℓ)) k) *
              deriv u (smartPathField t ω (σ none) k)
            ∂(Measure.pi fun _ : Option J => μ ω) ∂P) := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have h := (integrable_and_integral_smartPathFieldDeriv_mul_partial (ρ := Measure.count)
    (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) ht
    hu.toField v k ℓ (F := fun _ σ => f fun r => (σ r).1)
    ((measurable_of_finite f).comp (by fun_prop)) (fun _ _ => hC _) (fun _ _ => rfl)
    fun _ σ τ => congrArg f (funext fun r => by rcases eq_or_ne r ℓ with rfl | hr <;> simp [*])).2
  simp only [smartPathFieldKernel_eq, ← mul_assoc] at h ⊢
  exact h

/-- **Exercise 2.3.3, recovery of term I of (2.23)--(2.24) in one step.**
Summing the one-step formula for the constraint `k` over `ℓ ∈ R` and subtracting `|R|` times the
formula for a new replica gives `(1 / (N + 1))` times the expected `replicaPairAverage` of
`smartPathPotentialKernel`, without separate integrations by parts in `a_k` and `ξ_k`. Summing over
the `M` constraints gives the load factor `α = M / (N + 1)` of term I. -/
theorem smartPath_one_step_recovery
    {N M : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {u : ℝ → ℝ} {B D D₂ : ℝ} (hu : SmartPathPotential₂ u B D D₂)
    (v : ℝ≥0) (k : Fin M) (f : (R → PerceptronSpin N) → ℝ) :
    let P := smartPathDisorder
      (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) v
    let μ (ω : SmartPathDisorder N M) :=
      (smartPathBase N M).tilted (smartPathEnergy u t ω)
    let S' (ω : SmartPathDisorder N M) (x : SmartPathState N M) : ℝ :=
      (1 / (2 * Real.sqrt (N + 1 : ℕ))) *
        (ω.1.2 k * ((x.1.2 : ℤ) : ℝ) / Real.sqrt t -
          x.2 k / Real.sqrt (1 - t))
    (∑ ℓ : R, ∫ ω, ∫ σ : R → SmartPathState N M,
        f (fun r => (σ r).1) * S' ω (σ ℓ) * deriv u (smartPathField t ω (σ ℓ) k)
        ∂(Measure.pi fun _ : R => μ ω) ∂P) -
      (Fintype.card R : ℝ) *
        ∫ ω, ∫ σ : Option R → SmartPathState N M,
          f (fun r => (σ (some r)).1) * S' ω (σ none) *
            deriv u (smartPathField t ω (σ none) k)
          ∂(Measure.pi fun _ : Option R => μ ω) ∂P =
      (1 / (N + 1)) * ∫ ω, replicaPairAverage (μ ω)
        (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
        (smartPathPotentialKernel u t ω k) ∂P := by
  obtain ⟨C, hC⟩ := exists_abs_le_of_finite f
  have h := sum_integral_smartPathFieldDeriv_sub_eq_replicaPairAverage
    (ρ := Measure.count)
    (Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1) ht
    hu.toField v k (F := fun σ => f fun r => (σ r).1) ((measurable_of_finite f).comp (by fun_prop))
    (fun _ => hC _) fun σ ℓ τ => congrArg f (funext fun r => by
      rcases eq_or_ne r ℓ with rfl | hr <;> simp [*])
  simp only [← mul_assoc] at h ⊢
  exact h

end Perceptron

end SpinGlasses
