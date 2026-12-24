/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaPairAverageTriple
public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.InterpolatingSmartPathDerivative

/-!
# The last constraint along the `(s, t)`-smart path

Talagrand Volume I, Section 2.4. The constraints are exchangeable, so the sum over the constraints
in the derivative of the smart path is a multiple of the term of the last constraint. An average of
the system with `M + 1` constraints is an average of the system with `M` constraints, tilted by the
potential of the last constraint. This is the form in which the cavity bounds of
`InterpolatingCavityBound.lean` apply.

## Main statements

* `hasDerivAt_integral_interpSP_ibp`: the derivative with the term of the last constraint only;
* `integral_pi_interpSP_last_split_eq`: the last constraint is split off from the disorder and the
  state, with special cases for functions of the spins.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal Topology

namespace SpinGlasses

universe uR

/-! ### Exchangeability of the constraints -/

/-- A permutation of the constraints acts on the states. -/
def interpSPStatePerm {N M : ℕ} (π : Equiv.Perm (Fin M)) : InterpSPState N M ≃ᵐ InterpSPState N M :=
  (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.arrowCongr' π.symm (.refl _))

/-- `interpSPStatePerm` permutes the auxiliary variables. -/
theorem interpSPStatePerm_apply {N M : ℕ} (π : Equiv.Perm (Fin M)) (x : InterpSPState N M) :
    interpSPStatePerm π x = (x.1, fun k => x.2 (π k)) := rfl

/-- A permutation of the constraints preserves the base law. -/
theorem measurePreserving_interpSPStatePerm {N M : ℕ} (π : Equiv.Perm (Fin M)) :
    MeasurePreserving (interpSPStatePerm (N := N) π) (interpSPBase N M) (interpSPBase N M) := by
  rw [interpSPBase_def]
  exact (MeasurePreserving.id _).prod (measurePreserving_pi_comp_injective _ π.injective)

/-- A permutation of the constraints acts on the disorder. -/
def interpSPDisorderPerm {N M : ℕ} (π : Equiv.Perm (Fin M)) :
    InterpSPDisorder N M ≃ᵐ InterpSPDisorder N M :=
  (((MeasurableEquiv.arrowCongr' π.symm (.refl _)).prodCongr
    (MeasurableEquiv.arrowCongr' π.symm (.refl _))).prodCongr
    (MeasurableEquiv.arrowCongr' π.symm (.refl _))).prodCongr (.refl _)

/-- `interpSPDisorderPerm` permutes the couplings and the fields of the constraints. -/
theorem interpSPDisorderPerm_apply {N M : ℕ} (π : Equiv.Perm (Fin M)) (ω : InterpSPDisorder N M) :
    interpSPDisorderPerm π ω = (((fun k => ω.1.1.1 (π k), fun k => ω.1.1.2 (π k)),
      fun k => ω.1.2 (π k)), ω.2) := rfl

/-- A permutation of the constraints preserves the law of the disorder. -/
theorem measurePreserving_interpSPDisorderPerm {N M : ℕ} (v : ℝ≥0) (π : Equiv.Perm (Fin M)) :
    MeasurePreserving (interpSPDisorderPerm (N := N) π) (interpSPDisorder N M v)
      (interpSPDisorder N M v) := by
  rw [interpSPDisorder_def]
  exact (((measurePreserving_pi_comp_injective _ π.injective).prod
    (measurePreserving_pi_comp_injective _ π.injective)).prod
    (measurePreserving_pi_comp_injective _ π.injective)).prod (.id _)

/-- A permutation of the disorder and of the state permutes the constraint fields. -/
theorem interpSPField_perm {N M : ℕ} (s t q : ℝ) (π : Equiv.Perm (Fin M))
    (ω : InterpSPDisorder N M) (x : InterpSPState N M) (k : Fin M) :
    interpSPField s t q (interpSPDisorderPerm π ω) (interpSPStatePerm π x) k =
      interpSPField s t q ω x (π k) := rfl

/-- The energy does not change under a permutation of the constraints. -/
theorem interpSPEnergy_perm {N M : ℕ} (u : ℝ → ℝ) (s t q r : ℝ) (π : Equiv.Perm (Fin M))
    (ω : InterpSPDisorder N M) (x : InterpSPState N M) :
    interpSPEnergy u s t q r (interpSPDisorderPerm π ω) (interpSPStatePerm π x) =
      interpSPEnergy u s t q r ω x := by
  simp only [interpSPEnergy_def, interpSPField_perm,
    Equiv.sum_comp π fun k => u (interpSPField s t q ω x k)]
  rfl

/-- **Full IBP derivative of `t ↦ ν_{t, s}(f)` for `M + 1` constraints (`t ∈ (0, 1)`).** -/
theorem hasDerivAt_integral_interpSP_ibp
    {N M : ℕ} {R : Type uR} [Fintype R] [LinearOrder R]
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (q r : ℝ) (v : ℝ≥0)
    {u : ℝ → ℝ} {B D D₂ : ℝ} (hu : SmartPathPotential₂ u B D D₂)
    (f : (R → PerceptronSpin N) → ℝ) :
    let P := interpSPDisorder N (M + 1) v
    let μ (ω : InterpSPDisorder N (M + 1)) :=
      (interpSPBase N (M + 1)).tilted (interpSPEnergy u s t q r ω)
    let U (ω : InterpSPDisorder N (M + 1)) (a b : InterpSPState N (M + 1)) : ℝ :=
      ((a.1.2 : ℤ) : ℝ) * ((b.1.2 : ℤ) : ℝ) *
        deriv u (interpSPField s t q ω a (Fin.last M)) *
        deriv u (interpSPField s t q ω b (Fin.last M))
    HasDerivAt
      (fun t' => ∫ ω, ∫ x : R → InterpSPState N (M + 1), f (fun l => (x l).1)
        ∂(Measure.pi fun _ : R => (interpSPBase N (M + 1)).tilted (interpSPEnergy u s t' q r ω))
        ∂P)
      ((((M : ℝ) + 1) / ((N : ℝ) + 1)) * s *
          (∫ ω, replicaPairAverage (μ ω)
            (fun σ : R → InterpSPState N (M + 1) => f (fun r' => (σ r').1)) (U ω) ∂P) -
        (v : ℝ) *
          (∫ ω, replicaPairAverage (μ ω)
            (fun σ : R → InterpSPState N (M + 1) => f (fun r' => (σ r').1))
            (fun a b => ((a.1.2 : ℤ) : ℝ) * ((b.1.2 : ℤ) : ℝ)) ∂P)) t := by
  intro P μ U
  refine (hasDerivAt_integral_interpSP_sum hs ht q r v hu f).congr_deriv ?_
  have hk (k : Fin (M + 1)) := integral_replicaPairAverage_tilted_comp_equiv
    (E := interpSPEnergy u s t q r) (interpSPDisorderPerm (N := N) (Equiv.swap k (Fin.last M)))
    (interpSPStatePerm (Equiv.swap k (Fin.last M))) (measurePreserving_interpSPDisorderPerm v _)
    (measurePreserving_interpSPStatePerm _) (interpSPEnergy_perm u s t q r _)
    (F := fun x : R → InterpSPState N (M + 1) => f fun l => (x l).1) (fun _ => rfl) (U := U)
    (U' := fun ω a b => ((a.1.2 : ℤ) : ℝ) * ((b.1.2 : ℤ) : ℝ) *
      deriv u (interpSPField s t q ω a k) * deriv u (interpSPField s t q ω b k))
    (fun ω a b => by
      simp only [U, interpSPField_perm, Equiv.swap_apply_right]
      rfl)
  simp only [← hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### Splitting off the last constraint -/

/-- Measurable equivalence splitting `InterpSPState N (M + 1)` into
`InterpSPState N M × (Fin 2 → ℝ)`. -/
noncomputable def interpSPStateSplit (N M : ℕ) :
    InterpSPState N (M + 1) ≃ᵐ InterpSPState N M × (Fin 2 → ℝ) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (PerceptronSpin N))
    (MeasurableEquiv.finSuccProd (Fin 2 → ℝ) M)).trans MeasurableEquiv.prodAssoc.symm

/-- The defining formula of `interpSPStateSplit`, for rewriting. -/
theorem interpSPStateSplit_def (N M : ℕ) :
    interpSPStateSplit N M =
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (PerceptronSpin N))
      (MeasurableEquiv.finSuccProd (Fin 2 → ℝ) M)).trans MeasurableEquiv.prodAssoc.symm := rfl

/-- `interpSPStateSplit` separates the auxiliary variables of the last constraint. -/
theorem interpSPStateSplit_apply {N M : ℕ} (x : InterpSPState N (M + 1)) :
    interpSPStateSplit N M x = ((x.1, Fin.init x.2), x.2 (Fin.last M)) := by
  simp [interpSPStateSplit, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_prodCongr,
    MeasurableEquiv.coe_refl, Fin.init_def]

/-- The base law of `M + 1` constraints is the base law of `M` constraints times the law of the two
auxiliary Gaussians of the last constraint. -/
theorem measurePreserving_interpSPStateSplit (N M : ℕ) :
    MeasurePreserving ⇑(interpSPStateSplit N M)
      (interpSPBase N (M + 1))
      ((interpSPBase N M).prod (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)) := by
  simp only [interpSPBase_def, interpSPStateSplit_def]
  exact (measurePreserving_prodAssoc _ _ _).symm.comp
    ((MeasurePreserving.id _).prod (measurePreserving_finSuccProd _ M))

/-- Splitting the `(M + 1)`-constraint disorder `InterpSPDisorder N (M + 1)` into the `M`-constraint
disorder `InterpSPDisorder N M` and the independent standard Gaussian block `((g_M, a_M), z_M)`
indexed by `(Fin N ⊕ Unit) ⊕ Unit` is measure-preserving. -/
theorem measurePreserving_interpSPDisorder_lastSplit (N M : ℕ) (v : ℝ≥0) :
    MeasurePreserving
      (fun ω : InterpSPDisorder N (M + 1) =>
        (((((Fin.init ω.1.1.1, Fin.init ω.1.1.2), Fin.init ω.1.2), ω.2) : InterpSPDisorder N M),
          (Sum.elim (Sum.elim (ω.1.1.1 (Fin.last M)) (fun _ : Unit => ω.1.1.2 (Fin.last M)))
            (fun _ : Unit => ω.1.2 (Fin.last M)) : ((Fin N ⊕ Unit) ⊕ Unit) → ℝ)))
      (interpSPDisorder N (M + 1) v)
      ((interpSPDisorder N M v).prod
        (Measure.pi fun _ : ((Fin N ⊕ Unit) ⊕ Unit) => gaussianReal 0 1)) := by
  simp only [interpSPDisorder_def]
  exact measurePreserving_lastRow_twoAux_sumPi_split (ι := Fin N) (X := ℝ)
    (gaussianReal 0 1)
    ((Measure.pi fun _ : Fin N => gaussianReal 0 1).prod
      ((gaussianReal 0 v).prod (gaussianReal 0 1))) M

/-- The field of the last constraint is the linear form of the disorder of this constraint and of
its two auxiliary Gaussians. -/
theorem interpSPField_last_eq {N M : ℕ} (s t q : ℝ) (ω : InterpSPDisorder N (M + 1))
    (x : InterpSPState N (M + 1)) :
    interpSPField s t q ω x (Fin.last M) =
      Sum.elim (Real.sqrt s • cavityCoef N t x.1) (fun _ => Real.sqrt (1 - s) * Real.sqrt q) ⬝ᵥ
          Sum.elim (Sum.elim (ω.1.1.1 (Fin.last M)) (fun _ : Unit => ω.1.1.2 (Fin.last M)))
            (fun _ : Unit => ω.1.2 (Fin.last M)) +
        ![Real.sqrt s * Real.sqrt ((1 - t) / (N + 1)),
          Real.sqrt (1 - s) * Real.sqrt (1 - q)] ⬝ᵥ x.2 (Fin.last M) := by
  have hnoaux : smartPathFieldNoAux t (ω.1.1, ω.2.2.1) (x.1, 0) (Fin.last M) =
      cavityCoef N t x.1 ⬝ᵥ
        Sum.elim (ω.1.1.1 (Fin.last M)) (fun _ : Unit => ω.1.1.2 (Fin.last M)) := by
    simp only [smartPathFieldNoAux_eq, cavityCoef, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (by ring)
    push_cast; ring
  rw [interpSPField_def, hnoaux, sumElim_dotProduct_sumElim, smul_dotProduct, smul_eq_mul]
  simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The linear form of the last constraint is jointly measurable in the disorder and the state. -/
theorem measurable_lastConstraintForm {N M : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (α : PerceptronSpin N → ι → ℝ) (β : κ → ℝ) :
    Measurable fun p : (ι → ℝ) × (InterpSPState N M × (κ → ℝ)) =>
      α p.2.1.1 ⬝ᵥ p.1 + β ⬝ᵥ p.2.2 := by
  have hα := measurable_of_finite α
  fun_prop

/-- The last constraint field is jointly measurable in the disorder and the state. -/
theorem measurable_lastConstraintField {N M : ℕ} (s t q : ℝ) :
    Measurable fun p : (((Fin N ⊕ Unit) ⊕ Unit) → ℝ) × (InterpSPState N M × (Fin 2 → ℝ)) =>
      Sum.elim (Real.sqrt s • cavityCoef N t p.2.1.1)
          (fun _ => Real.sqrt (1 - s) * Real.sqrt q) ⬝ᵥ p.1 +
        ![Real.sqrt s * Real.sqrt ((1 - t) / (N + 1)),
          Real.sqrt (1 - s) * Real.sqrt (1 - q)] ⬝ᵥ p.2.2 := by
  exact measurable_lastConstraintForm (M := M) (fun σ : PerceptronSpin N =>
    (Sum.elim (Real.sqrt s • cavityCoef N t σ) (fun _ => Real.sqrt (1 - s) * Real.sqrt q) :
      (Fin N ⊕ Unit) ⊕ Unit → ℝ)) ![Real.sqrt s * Real.sqrt ((1 - t) / (N + 1)),
    Real.sqrt (1 - s) * Real.sqrt (1 - q)]

/-- Energy split of `interpSPEnergy` at `Fin.last M`, matching `X_fn` of
`InterpolatingCavityBound`. -/
theorem interpSPEnergy_eq_init_add {N M : ℕ} (u : ℝ → ℝ) (s t q r : ℝ)
    (ω : InterpSPDisorder N (M + 1)) (x : InterpSPState N (M + 1)) :
    let ω₀ : InterpSPDisorder N M :=
      (((Fin.init ω.1.1.1, Fin.init ω.1.1.2), Fin.init ω.1.2), ω.2)
    let w₁ : ((Fin N ⊕ Unit) ⊕ Unit) → ℝ :=
      Sum.elim (Sum.elim (ω.1.1.1 (Fin.last M)) (fun _ : Unit => ω.1.1.2 (Fin.last M)))
        (fun _ : Unit => ω.1.2 (Fin.last M))
    let x₀ : InterpSPState N M := (x.1, Fin.init x.2)
    let η : Fin 2 → ℝ := x.2 (Fin.last M)
    interpSPEnergy u s t q r ω x =
      interpSPEnergy u s t q r ω₀ x₀ +
      u (Sum.elim (Real.sqrt s • cavityCoef N t x.1)
          (fun _ => Real.sqrt (1 - s) * Real.sqrt q) ⬝ᵥ w₁ +
        ![Real.sqrt s * Real.sqrt ((1 - t) / (N + 1)),
          Real.sqrt (1 - s) * Real.sqrt (1 - q)] ⬝ᵥ η) := by
  intro ω₀ w₁ x₀ η
  simp only [interpSPEnergy_def]
  rw [Fin.sum_univ_castSucc]
  have hinit (k : Fin M) : interpSPField s t q ω x k.castSucc = interpSPField s t q ω₀ x₀ k := rfl
  simp_rw [hinit, interpSPField_last_eq]
  ring

/-- The energy of the first `M` constraints plus the term of the last constraint is jointly
measurable in the split disorder and the split state. -/
theorem measurable_interpSPEnergy_add_lastConstraint {N M : ℕ} {u : ℝ → ℝ} (hu : Measurable u)
    (s t q r : ℝ) :
    Measurable fun p : (InterpSPDisorder N M × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) ×
        (InterpSPState N M × (Fin 2 → ℝ)) =>
      interpSPEnergy u s t q r p.1.1 p.2.1 +
        u (Sum.elim (Real.sqrt s • cavityCoef N t p.2.1.1)
            (fun _ => Real.sqrt (1 - s) * Real.sqrt q) ⬝ᵥ p.1.2 +
          ![Real.sqrt s * Real.sqrt ((1 - t) / (N + 1)),
            Real.sqrt (1 - s) * Real.sqrt (1 - q)] ⬝ᵥ p.2.2) := by
  have h₁ : Measurable fun p : (InterpSPDisorder N M × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) ×
      (InterpSPState N M × (Fin 2 → ℝ)) => (p.1.1, p.2.1) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have h₂ : Measurable fun p : (InterpSPDisorder N M × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) ×
      (InterpSPState N M × (Fin 2 → ℝ)) => (p.1.2, p.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hE := (measurable_interpSPEnergy (N := N) (M := M) hu s t q r).comp h₁
  have hX := (measurable_lastConstraintField (N := N) (M := M) s t q).comp h₂
  exact hE.add (hu.comp hX)

/-- **Transport of a jointly measurable split last-constraint replica average to the full
`(M + 1)`-constraint `(s, t)`-interpolating smart path.** -/
theorem integral_pi_interpSP_last_split_eq.{uJ}
    {N M : ℕ} {J : Type uJ} [Fintype J]
    {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s t q r : ℝ) (v : ℝ≥0)
    {G : (InterpSPDisorder N M × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) →
      (J → InterpSPState N M × (Fin 2 → ℝ)) → ℝ}
    (hGm : Measurable fun p : (InterpSPDisorder N M × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) ×
      (J → InterpSPState N M × (Fin 2 → ℝ)) => G p.1 p.2) :
    let P₀ := interpSPDisorder N M v
    let P₁ := interpSPDisorder N (M + 1) v
    let γ₁ := Measure.pi fun _ : ((Fin N ⊕ Unit) ⊕ Unit) => gaussianReal 0 1
    let γ₂ := Measure.pi fun _ : Fin 2 => gaussianReal 0 1
    let μ₀ (ω₀ : InterpSPDisorder N M) :=
      (interpSPBase N M).tilted (interpSPEnergy u s t q r ω₀)
    let X_fn (w₁ : ((Fin N ⊕ Unit) ⊕ Unit) → ℝ) (y : InterpSPState N M × (Fin 2 → ℝ)) : ℝ :=
      Sum.elim (Real.sqrt s • cavityCoef N t y.1.1)
        (fun _ => Real.sqrt (1 - s) * Real.sqrt q) ⬝ᵥ w₁ +
      ![Real.sqrt s * Real.sqrt ((1 - t) / (N + 1)),
        Real.sqrt (1 - s) * Real.sqrt (1 - q)] ⬝ᵥ y.2
    let splitΩ (ω : InterpSPDisorder N (M + 1)) :
        InterpSPDisorder N M × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ) :=
      ((((Fin.init ω.1.1.1, Fin.init ω.1.1.2), Fin.init ω.1.2), ω.2),
        Sum.elim (Sum.elim (ω.1.1.1 (Fin.last M)) (fun _ : Unit => ω.1.1.2 (Fin.last M)))
          (fun _ : Unit => ω.1.2 (Fin.last M)))
    ∫ p, ∫ a : J → InterpSPState N M × (Fin 2 → ℝ), G p a
        ∂(Measure.pi fun _ : J => ((μ₀ p.1).prod γ₂).tilted (fun y => u (X_fn p.2 y)))
        ∂(P₀.prod γ₁) =
      ∫ ω, ∫ x : J → InterpSPState N (M + 1),
        G (splitΩ ω) (fun j => interpSPStateSplit N M (x j))
        ∂(Measure.pi fun _ : J => (interpSPBase N (M + 1)).tilted (interpSPEnergy u s t q r ω))
        ∂P₁ := by
  intro P₀ P₁ γ₁ γ₂ μ₀ X_fn splitΩ
  have hsplit : MeasurePreserving splitΩ P₁ (P₀.prod γ₁) :=
    measurePreserving_interpSPDisorder_lastSplit N M v
  let γ (p : InterpSPDisorder N M × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ))
      (y : InterpSPState N M × (Fin 2 → ℝ)) : ℝ :=
    interpSPEnergy u s t q r p.1 y.1 + u (X_fn p.2 y)
  have hγ : Measurable fun p : (InterpSPDisorder N M × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) ×
      (InterpSPState N M × (Fin 2 → ℝ)) => γ p.1 p.2 :=
    measurable_interpSPEnergy_add_lastConstraint hu s t q r
  have hν p : ((μ₀ p.1).prod γ₂).tilted (fun y => u (X_fn p.2 y)) =
      ((interpSPBase N M).prod γ₂).tilted (γ p) := by
    rw [← tilted_prod_comp_fst, tilted_tilted
      ((integrable_exp_interpSPEnergy hu hB s t q r p.1).comp_fst γ₂)]
    rfl
  have hE ω : interpSPEnergy u s t q r ω = fun x => γ (splitΩ ω) (interpSPStateSplit N M x) := by
    funext x
    rw [interpSPEnergy_eq_init_add, interpSPStateSplit_apply]
  have key := integral_integral_pi_tilted_comp_of_map_eq (R := J) (Tz := splitΩ)
    (Tξ := interpSPStateSplit N M) hsplit.measurable (interpSPStateSplit N M).measurable
    hsplit.map_eq (measurePreserving_interpSPStateSplit N M).map_eq (h := G) (γ := γ) hGm hγ
  simp only [← hE] at key
  simp only [hν]
  exact key.symm

/-- Spin-only corollary of `integral_pi_interpSP_last_split_eq`. -/
theorem integral_pi_interpSP_last_split_spinOnly_eq.{uJ}
    {N M : ℕ} {J : Type uJ} [Fintype J]
    {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s t q r : ℝ) (v : ℝ≥0)
    (b : (J → PerceptronSpin N) → ℝ) :
    let P₀ := interpSPDisorder N M v
    let P₁ := interpSPDisorder N (M + 1) v
    let γ₁ := Measure.pi fun _ : ((Fin N ⊕ Unit) ⊕ Unit) => gaussianReal 0 1
    let γ₂ := Measure.pi fun _ : Fin 2 => gaussianReal 0 1
    let μ₀ (ω₀ : InterpSPDisorder N M) :=
      (interpSPBase N M).tilted (interpSPEnergy u s t q r ω₀)
    let X_fn (w₁ : ((Fin N ⊕ Unit) ⊕ Unit) → ℝ) (y : InterpSPState N M × (Fin 2 → ℝ)) : ℝ :=
      Sum.elim (Real.sqrt s • cavityCoef N t y.1.1)
        (fun _ => Real.sqrt (1 - s) * Real.sqrt q) ⬝ᵥ w₁ +
      ![Real.sqrt s * Real.sqrt ((1 - t) / (N + 1)),
        Real.sqrt (1 - s) * Real.sqrt (1 - q)] ⬝ᵥ y.2
    ∫ p, ∫ a : J → InterpSPState N M × (Fin 2 → ℝ), b (fun j => (a j).1.1)
        ∂(Measure.pi fun _ : J => ((μ₀ p.1).prod γ₂).tilted (fun y => u (X_fn p.2 y)))
        ∂(P₀.prod γ₁) =
      ∫ ω, ∫ x : J → InterpSPState N (M + 1), b (fun j => (x j).1)
        ∂(Measure.pi fun _ : J => (interpSPBase N (M + 1)).tilted (interpSPEnergy u s t q r ω))
        ∂P₁ := by
  intro P₀ P₁ γ₁ γ₂ μ₀ X_fn
  let G : (InterpSPDisorder N M × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) →
      (J → InterpSPState N M × (Fin 2 → ℝ)) → ℝ :=
    fun _ a => b (fun j => (a j).1.1)
  have hGm : Measurable fun p : (InterpSPDisorder N M × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) ×
      (J → InterpSPState N M × (Fin 2 → ℝ)) => G p.1 p.2 :=
    (measurable_of_finite b).comp (measurable_pi_iff.2 fun j =>
      measurable_fst.comp (measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)))
  have heq := integral_pi_interpSP_last_split_eq hu hB s t q r v (G := G) hGm
  refine heq.trans
    (integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae (ae_of_all _ fun x => ?_)))
  dsimp only [G]
  exact congrArg b (funext fun j => by simp [interpSPStateSplit_apply])

/-- Corollary of `integral_pi_interpSP_last_split_eq` for an observable of the spins times a
function `φ` of the last constraint field of two replicas. -/
theorem integral_pi_interpSP_last_split_spin_mul_field_eq.{uJ}
    {N M : ℕ} {J : Type uJ} [Fintype J]
    {u : ℝ → ℝ} (hu : Measurable u) {B : ℝ} (hB : ∀ x, u x ≤ B)
    (s t q r : ℝ) (v : ℝ≥0)
    (b : (J → PerceptronSpin N) → ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) (i j : J) :
    let P₀ := interpSPDisorder N M v
    let P₁ := interpSPDisorder N (M + 1) v
    let γ₁ := Measure.pi fun _ : ((Fin N ⊕ Unit) ⊕ Unit) => gaussianReal 0 1
    let γ₂ := Measure.pi fun _ : Fin 2 => gaussianReal 0 1
    let μ₀ (ω₀ : InterpSPDisorder N M) :=
      (interpSPBase N M).tilted (interpSPEnergy u s t q r ω₀)
    let X_fn (w₁ : ((Fin N ⊕ Unit) ⊕ Unit) → ℝ) (y : InterpSPState N M × (Fin 2 → ℝ)) : ℝ :=
      Sum.elim (Real.sqrt s • cavityCoef N t y.1.1)
        (fun _ => Real.sqrt (1 - s) * Real.sqrt q) ⬝ᵥ w₁ +
      ![Real.sqrt s * Real.sqrt ((1 - t) / (N + 1)),
        Real.sqrt (1 - s) * Real.sqrt (1 - q)] ⬝ᵥ y.2
    ∫ p, ∫ a : J → InterpSPState N M × (Fin 2 → ℝ),
        b (fun k => (a k).1.1) * (φ (X_fn p.2 (a i)) * φ (X_fn p.2 (a j)))
        ∂(Measure.pi fun _ : J => ((μ₀ p.1).prod γ₂).tilted (fun y => u (X_fn p.2 y)))
        ∂(P₀.prod γ₁) =
      ∫ ω, ∫ x : J → InterpSPState N (M + 1),
        b (fun k => (x k).1) * (φ (interpSPField s t q ω (x i) (Fin.last M)) *
          φ (interpSPField s t q ω (x j) (Fin.last M)))
        ∂(Measure.pi fun _ : J => (interpSPBase N (M + 1)).tilted (interpSPEnergy u s t q r ω))
        ∂P₁ := by
  intro P₀ P₁ γ₁ γ₂ μ₀ X_fn
  let G : (InterpSPDisorder N M × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) →
      (J → InterpSPState N M × (Fin 2 → ℝ)) → ℝ :=
    fun p a => b (fun k => (a k).1.1) * (φ (X_fn p.2 (a i)) * φ (X_fn p.2 (a j)))
  have hGm : Measurable fun p : (InterpSPDisorder N M × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) ×
      (J → InterpSPState N M × (Fin 2 → ℝ)) => G p.1 p.2 := by
    have hb := measurable_of_finite b
    have hXm : Measurable fun p : (((Fin N ⊕ Unit) ⊕ Unit) → ℝ) ×
        (InterpSPState N M × (Fin 2 → ℝ)) => X_fn p.1 p.2 := measurable_lastConstraintField s t q
    have hX (k : J) : Measurable fun p : (InterpSPDisorder N M ×
        (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) × (J → InterpSPState N M × (Fin 2 → ℝ)) =>
        φ (X_fn p.1.2 (p.2 k)) := by
      have hp : Measurable fun p : (InterpSPDisorder N M × (((Fin N ⊕ Unit) ⊕ Unit) → ℝ)) ×
          (J → InterpSPState N M × (Fin 2 → ℝ)) => (p.1.2, p.2 k) := by fun_prop
      have hX := hXm.comp hp
      exact hφ.comp hX
    exact (hb.comp (by fun_prop)).mul ((hX i).mul (hX j))
  refine (integral_pi_interpSP_last_split_eq hu hB s t q r v (G := G) hGm).trans
    (integral_congr_ae (ae_of_all _ fun _ => integral_congr_ae (ae_of_all _ fun x => ?_)))
  simp only [G, X_fn, interpSPStateSplit_apply, interpSPField_last_eq]

end SpinGlasses
