/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.SpinGlasses.Talagrand.Perceptron.SmartPathAssembly
public import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaEquivariance

/-!
# Exchangeable constraints on the smart path

Talagrand, Section 2.2, Proposition 2.2.3, Step 6, and Section 5.3, (5.20)--(5.22). A permutation
`π` of the constraints acts on the disorder (row `l` and coupling `l` become those of `π l`) and on
the states (the auxiliary coordinate `ξ_l` becomes `ξ_{π l}`). The field of the permuted pair is
the permuted field, so a field energy `V` invariant under permutations of its arguments is
unchanged, and the Gibbs law of the permuted disorder is the image of the original one. When the
law of the old rows is invariant as well, every expected replica average is unchanged; the
constraint sum of the derivative of the smart path is then `M` times the term of one constraint
(the book's `α` times the last one).

* `smartPathStatePerm`, `smartPathDisorderPerm`: the two actions;
* `smartPathField_perm`, `smartPathFieldEnergy_perm`, `smartPathFieldKernel_perm`: the
  transformation rules;
* `integral_integral_pi_tilted_smartPathPerm`: every expected replica integral is invariant;
  `integral_replicaPairAverage_smartPathPerm` and `integral_replicaDiff_smartPathPerm` are the
  pair average and replica difference cases.

The swaps `Equiv.swap i j` give the Chapter 2 statements.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace SpinGlasses

variable {N M : ℕ}

/-! ### The action of a permutation of the constraints -/

/-- Permute the auxiliary coordinates of a state: `ξ ↦ ξ ∘ π`. -/
def smartPathStatePerm (π : Equiv.Perm (Fin M)) : SmartPathState N M ≃ᵐ SmartPathState N M where
  toFun x := (x.1, fun l => x.2 (π l))
  invFun x := (x.1, fun l => x.2 (π.symm l))
  left_inv x := Prod.ext rfl (funext fun l => by simp)
  right_inv x := Prod.ext rfl (funext fun l => by simp)
  measurable_toFun := measurable_fst.prodMk (measurable_pi_iff.2 fun l =>
    (measurable_pi_apply (π l)).comp measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_pi_iff.2 fun l =>
    (measurable_pi_apply (π.symm l)).comp measurable_snd)

theorem smartPathStatePerm_apply (π : Equiv.Perm (Fin M)) (x : SmartPathState N M) :
    smartPathStatePerm π x = (x.1, fun l => x.2 (π l)) := rfl

theorem smartPathStatePerm_symm_apply (π : Equiv.Perm (Fin M)) (x : SmartPathState N M) :
    (smartPathStatePerm π).symm x = (x.1, fun l => x.2 (π.symm l)) := rfl

/-- A swap acts as an involution on the states. -/
theorem smartPathStatePerm_swap_swap (i j : Fin M) (x : SmartPathState N M) :
    smartPathStatePerm (Equiv.swap i j) (smartPathStatePerm (Equiv.swap i j) x) = x :=
  Prod.ext rfl (funext fun l => by simp [smartPathStatePerm_apply])

/-- Permute the constraints of the disorder: row `l` and coupling `l` become those of `π l`. -/
def smartPathDisorderPerm (π : Equiv.Perm (Fin M)) :
    SmartPathDisorder N M ≃ᵐ SmartPathDisorder N M where
  toFun ω := ((fun l => ω.1.1 (π l), fun l => ω.1.2 (π l)), ω.2)
  invFun ω := ((fun l => ω.1.1 (π.symm l), fun l => ω.1.2 (π.symm l)), ω.2)
  left_inv ω := by simp
  right_inv ω := by simp
  measurable_toFun := ((measurable_pi_iff.2 fun l => (measurable_pi_apply (π l)).comp
    (measurable_fst.comp measurable_fst)).prodMk (measurable_pi_iff.2 fun l =>
    (measurable_pi_apply (π l)).comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  measurable_invFun := ((measurable_pi_iff.2 fun l => (measurable_pi_apply (π.symm l)).comp
    (measurable_fst.comp measurable_fst)).prodMk (measurable_pi_iff.2 fun l =>
    (measurable_pi_apply (π.symm l)).comp (measurable_snd.comp measurable_fst))).prodMk
    measurable_snd

theorem smartPathDisorderPerm_apply (π : Equiv.Perm (Fin M)) (ω : SmartPathDisorder N M) :
    smartPathDisorderPerm π ω = ((fun l => ω.1.1 (π l), fun l => ω.1.2 (π l)), ω.2) := rfl

/-- The field of the permuted pair is the permuted field: `S_l(π·ω, π·x) = S_{π l}(ω, x)`. -/
theorem smartPathField_perm (t : ℝ) (π : Equiv.Perm (Fin M)) (ω : SmartPathDisorder N M)
    (x : SmartPathState N M) (l : Fin M) :
    smartPathField t (smartPathDisorderPerm π ω) (smartPathStatePerm π x) l =
      smartPathField t ω x (π l) := by
  simp only [smartPathField_eq, smartPathFieldNoAux_eq, smartPathDisorderPerm_apply,
    smartPathStatePerm_apply]

/-- A field energy invariant under permutations of its arguments is invariant under the action
of a permutation on the disorder and the state. -/
theorem smartPathFieldEnergy_perm {V : (Fin M → ℝ) → ℝ} (π : Equiv.Perm (Fin M))
    (hV : ∀ S, V (S ∘ π) = V S) (t : ℝ) (ω : SmartPathDisorder N M) (x : SmartPathState N M) :
    smartPathFieldEnergy V t (smartPathDisorderPerm π ω) (smartPathStatePerm π x) =
      smartPathFieldEnergy V t ω x := by
  simp only [smartPathFieldEnergy_eq, smartPathField_perm]
  exact congrArg _ (hV fun k => smartPathField t ω x k)

/-- The Chapter 2 energy `∑_k u(S_k)` is invariant under every permutation. -/
theorem smartPathEnergy_perm (u : ℝ → ℝ) (t : ℝ) (π : Equiv.Perm (Fin M))
    (ω : SmartPathDisorder N M) (x : SmartPathState N M) :
    smartPathEnergy u t (smartPathDisorderPerm π ω) (smartPathStatePerm π x) =
      smartPathEnergy u t ω x :=
  smartPathFieldEnergy_perm (V := fun S => ∑ k, u (S k)) π
    (fun S => Equiv.sum_comp π fun k => u (S k)) t ω x

/-- The interaction kernel of an equivariant family of partials: `U_k(π·ω) = U_{π k}(ω)`. -/
theorem smartPathFieldKernel_perm {V' : Fin M → (Fin M → ℝ) → ℝ} (π : Equiv.Perm (Fin M))
    (hV' : ∀ k S, V' k (S ∘ π) = V' (π k) S) (t : ℝ) (ω : SmartPathDisorder N M) (k : Fin M)
    (a b : SmartPathState N M) :
    smartPathFieldKernel V' t (smartPathDisorderPerm π ω) k (smartPathStatePerm π a)
        (smartPathStatePerm π b) = smartPathFieldKernel V' t ω (π k) a b := by
  have h (x : SmartPathState N M) : V' k (smartPathField t (smartPathDisorderPerm π ω)
      (smartPathStatePerm π x)) = V' (π k) (smartPathField t ω x) := by
    rw [← hV']
    exact congrArg _ (funext fun l => smartPathField_perm t π ω x l)
  simp only [smartPathFieldKernel_eq_mul, h]
  rfl

/-- The constraint permutation preserves any base law that is a product of a law of the spins
and an i.i.d. law of the auxiliary coordinates, in particular `smartPathBase`. -/
theorem measurePreserving_smartPathStatePerm (π : Equiv.Perm (Fin M)) :
    MeasurePreserving (smartPathStatePerm (N := N) π) (smartPathBase N M)
      (smartPathBase N M) :=
  (MeasurePreserving.id (Measure.count : Measure (PerceptronSpin N))).prod
    (measurePreserving_pi_comp_injective (gaussianReal 0 1) π.injective)

/-- The constraint permutation preserves the disorder law when the old rows are exchangeable
under `π`. -/
theorem measurePreserving_smartPathDisorderPerm {Pold : Measure (Fin M → Fin N → ℝ)}
    [IsFiniteMeasure Pold] (v : ℝ≥0) (π : Equiv.Perm (Fin M))
    (hP : Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (π l)) = Pold) :
    MeasurePreserving (smartPathDisorderPerm (N := N) π) (smartPathDisorder Pold v)
      (smartPathDisorder Pold v) :=
  ((MeasurePreserving.mk (measurable_pi_iff.2 fun l => measurable_pi_apply (π l)) hP).prod
    (measurePreserving_pi_comp_injective (gaussianReal 0 1) π.injective)).prod
    (MeasurePreserving.id (gaussianReal 0 v))

/-- I.i.d. rows are exchangeable. -/
theorem map_comp_perm_pi_eq (ρ : Measure (Fin N → ℝ)) [IsProbabilityMeasure ρ]
    (π : Equiv.Perm (Fin M)) :
    (Measure.pi fun _ : Fin M => ρ).map (fun g : Fin M → Fin N → ℝ => fun l => g (π l)) =
      Measure.pi fun _ : Fin M => ρ :=
  (measurePreserving_pi_comp_injective ρ π.injective).map_eq

/-! ### Invariance of the expected replica averages -/

section Invariance

variable {μ : Measure (SmartPathState N M)}
  {E : SmartPathDisorder N M → SmartPathState N M → ℝ} {P : Measure (SmartPathDisorder N M)}
  (π : Equiv.Perm (Fin M))

/-- The Gibbs law of the permuted disorder is the image of the original one. -/
theorem tilted_smartPathPerm (hμ : MeasurePreserving (smartPathStatePerm π) μ μ)
    (hE : ∀ ω x, E (smartPathDisorderPerm π ω) (smartPathStatePerm π x) = E ω x)
    (ω : SmartPathDisorder N M) :
    μ.tilted (E (smartPathDisorderPerm π ω)) = (μ.tilted (E ω)).map (smartPathStatePerm π) := by
  rw [map_tilted_measurableEquiv (smartPathStatePerm π) hμ]
  congr 1
  funext x
  rw [Function.comp_apply, ← hE ω ((smartPathStatePerm π).symm x),
    MeasurableEquiv.apply_symm_apply]

/-- **Exchangeability of the expected replica integrals.** If the permutation preserves the
disorder law and the base law and leaves the energy invariant, then two replica observables
`H, H'` related by `H(π·ω, π·σ) = H'(ω, σ)` have the same expected Gibbs average. -/
theorem integral_integral_pi_tilted_smartPathPerm
    (hP : MeasurePreserving (smartPathDisorderPerm π) P P)
    (hμ : MeasurePreserving (smartPathStatePerm π) μ μ)
    (hE : ∀ ω x, E (smartPathDisorderPerm π ω) (smartPathStatePerm π x) = E ω x)
    {ι : Type*} [Fintype ι] {H H' : SmartPathDisorder N M → (ι → SmartPathState N M) → ℝ}
    (hH : ∀ ω σ, H (smartPathDisorderPerm π ω) (fun r => smartPathStatePerm π (σ r)) = H' ω σ) :
    ∫ ω, ∫ σ, H ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P =
      ∫ ω, ∫ σ, H' ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω)) ∂P := by
  rw [← hP.integral_comp'
    (fun ω => ∫ σ, H ω σ ∂(Measure.pi fun _ : ι => μ.tilted (E ω)))]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [tilted_smartPathPerm π hμ hE ω, integral_pi_map_equiv _ (smartPathStatePerm π)]
  exact integral_congr_ae (ae_of_all _ fun σ => hH ω σ)

/-- **Exchangeability of the pair averages** of a spin-only observable, for kernels related by
`U(π·ω, π·a, π·b) = U'(ω, a, b)`. -/
theorem integral_replicaPairAverage_smartPathPerm {R : Type*} [Fintype R] [LinearOrder R]
    (hP : MeasurePreserving (smartPathDisorderPerm π) P P)
    (hμ : MeasurePreserving (smartPathStatePerm π) μ μ)
    (hE : ∀ ω x, E (smartPathDisorderPerm π ω) (smartPathStatePerm π x) = E ω x)
    {U U' : SmartPathDisorder N M → SmartPathState N M → SmartPathState N M → ℝ}
    (hU : ∀ ω a b, U (smartPathDisorderPerm π ω) (smartPathStatePerm π a)
      (smartPathStatePerm π b) = U' ω a b)
    (f : (R → PerceptronSpin N) → ℝ) :
    ∫ ω, replicaPairAverage (μ.tilted (E ω)) (fun σ => f fun r => (σ r).1) (U ω) ∂P =
      ∫ ω, replicaPairAverage (μ.tilted (E ω)) (fun σ => f fun r => (σ r).1) (U' ω) ∂P := by
  simp only [replicaPairAverage_eq]
  refine integral_integral_pi_tilted_smartPathPerm π hP hμ hE fun ω σ => ?_
  simp only [replicaPairCombination_eq, hU]
  rfl

/-- **Exchangeability of the replica differences** of a spin-only observable, for one-replica
observables related by `h(π·ω, π·a) = h'(ω, a)`. -/
theorem integral_replicaDiff_smartPathPerm {R : Type*} [Fintype R]
    (hP : MeasurePreserving (smartPathDisorderPerm π) P P)
    (hμ : MeasurePreserving (smartPathStatePerm π) μ μ)
    (hE : ∀ ω x, E (smartPathDisorderPerm π ω) (smartPathStatePerm π x) = E ω x)
    (hprob : ∀ ω, IsProbabilityMeasure (μ.tilted (E ω)))
    {h h' : SmartPathDisorder N M → SmartPathState N M → ℝ}
    (hh : ∀ ω a, h (smartPathDisorderPerm π ω) (smartPathStatePerm π a) = h' ω a)
    (f : (R → PerceptronSpin N) → ℝ) :
    ∫ ω, replicaDiff (μ.tilted (E ω)) (fun σ => f fun r => (σ r).1) (h ω) ∂P =
      ∫ ω, replicaDiff (μ.tilted (E ω)) (fun σ => f fun r => (σ r).1) (h' ω) ∂P := by
  rw [← hP.integral_comp'
    (fun ω => replicaDiff (μ.tilted (E ω)) (fun σ => f fun r => (σ r).1) (h ω))]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have := hprob ω
  dsimp only
  rw [tilted_smartPathPerm π hμ hE ω, replicaDiff_map_equiv]
  simp only [hh]
  rfl

end Invariance

/-! ### Chapter 2: swapping two constraints -/

/-- **Equal expected pair averages for exchangeable constraints.** If the old rows are invariant
under swapping `i ↔ j`, then the swapped constraints have the same expected pair average of the
potential kernel. -/
theorem integral_replicaPairAverage_swap {μ : Measure (SmartPathState N M)}
    {R : Type*} [Fintype R] [LinearOrder R] {t : ℝ} {u : ℝ → ℝ} (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold] (i j : Fin M)
    (hμ : MeasurePreserving (smartPathStatePerm (N := N) (Equiv.swap i j)) μ μ)
    (hP : Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (Equiv.swap i j l)) = Pold)
    (f : (R → PerceptronSpin N) → ℝ) (k : Fin M) :
    ∫ ω, replicaPairAverage (μ.tilted (smartPathEnergy u t ω))
        (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
        (smartPathPotentialKernel u t ω (Equiv.swap i j k)) ∂(smartPathDisorder Pold v) =
      ∫ ω, replicaPairAverage (μ.tilted (smartPathEnergy u t ω))
        (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
        (smartPathPotentialKernel u t ω k) ∂(smartPathDisorder Pold v) :=
  (integral_replicaPairAverage_smartPathPerm (Equiv.swap i j)
    (measurePreserving_smartPathDisorderPerm v _ hP) hμ (smartPathEnergy_perm u t _)
    (fun ω a b => by
      simp only [smartPathPotentialKernel_eq_mul, smartPathField_perm]
      rfl) f).symm

/-- **Equal expected diagonal terms for exchangeable constraints.** -/
theorem integral_replicaDiff_diag_swap {μ : Measure (SmartPathState N M)} [IsFiniteMeasure μ]
    [NeZero μ] {R : Type*} [Fintype R] {t : ℝ}
    {u : ℝ → ℝ} {B D : ℝ} (hu : SmartPathPotential u B D) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold] (i j : Fin M)
    (hμ : MeasurePreserving (smartPathStatePerm (N := N) (Equiv.swap i j)) μ μ)
    (hP : Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (Equiv.swap i j l)) = Pold)
    (f : (R → PerceptronSpin N) → ℝ) (k : Fin M) :
    ∫ ω, replicaDiff (μ.tilted (smartPathEnergy u t ω))
        (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
        (fun x => deriv (deriv u) (smartPathField t ω x (Equiv.swap i j k)) +
          deriv u (smartPathField t ω x (Equiv.swap i j k)) ^ 2) ∂(smartPathDisorder Pold v) =
      ∫ ω, replicaDiff (μ.tilted (smartPathEnergy u t ω))
        (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
        (fun x => deriv (deriv u) (smartPathField t ω x k) +
          deriv u (smartPathField t ω x k) ^ 2) ∂(smartPathDisorder Pold v) :=
  (integral_replicaDiff_smartPathPerm (Equiv.swap i j)
    (measurePreserving_smartPathDisorderPerm v _ hP) hμ (smartPathEnergy_perm u t _)
    (fun ω => isProbabilityMeasure_tilted_perceptron_smart_path_energy hu.measurable
      (fun x => hu.le x) ω t)
    (fun ω a => by simp only [smartPathField_perm]) f).symm

/-- **Proposition 2.2.3, exchangeable form (Step 6).** If the old rows are exchangeable, i.e. their
law is invariant under swapping any constraint `k` with a fixed constraint `j₀` (the book's last
one), the sum over the constraints in the derivative is `M` times the term of `j₀`: the printed
`α = M/(N+1)` form `(M/(N+1)) 𝔼⟨f pd(U_{j₀})⟩_t − v 𝔼⟨f pd(ε ε')⟩_t`. Exchangeability is a
hypothesis on the law of the rows (the book derives it from independence); it is never assumed
for the observable or the expectation. -/
theorem hasDerivAt_integral_integral_pi_perceptron_smart_path_exchangeable {R : Type*}
    [Fintype R] [LinearOrder R] {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {u : ℝ → ℝ}
    {B D D₂ : ℝ} (hu : SmartPathPotential₂ u B D D₂) (v : ℝ≥0)
    {Pold : Measure (Fin M → Fin N → ℝ)} [IsFiniteMeasure Pold] (j₀ : Fin M)
    (hPold : ∀ k : Fin M,
      Pold.map (fun g : Fin M → Fin N → ℝ => fun l => g (Equiv.swap k j₀ l)) = Pold)
    (f : (R → PerceptronSpin N) → ℝ) :
    HasDerivAt (fun s => ∫ ω, ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u s ω))
        ∂smartPathDisorder Pold v)
      ((M : ℝ) / ((N : ℝ) + 1) * ∫ ω, replicaPairAverage
          ((smartPathBase N M).tilted (smartPathEnergy u t ω))
          (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
          (smartPathPotentialKernel u t ω j₀) ∂(smartPathDisorder Pold v) -
        (v : ℝ) * ∫ ω, replicaPairAverage ((smartPathBase N M).tilted (smartPathEnergy u t ω))
          (fun σ : R → SmartPathState N M => f (fun r => (σ r).1)) lastSpinKernel
          ∂(smartPathDisorder Pold v)) t := by
  have h := hasDerivAt_integral_integral_pi_perceptron_smart_path_ibp (t := t) ht hu v
    (ρ := (Measure.count : Measure (PerceptronSpin N))) (Pold := Pold) f
  refine h.congr_deriv ?_
  have hk (k : Fin M) : ∫ ω, replicaPairAverage ((smartPathBase N M).tilted
      (smartPathEnergy u t ω)) (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
      (smartPathPotentialKernel u t ω k) ∂(smartPathDisorder Pold v) =
      ∫ ω, replicaPairAverage ((smartPathBase N M).tilted (smartPathEnergy u t ω))
      (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
      (smartPathPotentialKernel u t ω j₀) ∂(smartPathDisorder Pold v) := by
    have := integral_replicaPairAverage_swap (μ := smartPathBase N M) (t := t) (u := u) v k j₀
      (measurePreserving_smartPathStatePerm _) (hPold k) f j₀
    simpa using this
  simp only [smartPathBase_eq] at hk ⊢
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Proposition 2.2.3, Gaussian rows.** Every row gives the same contribution as the
chosen row `j₀` because the product disorder law is unchanged by the row swap. -/
theorem hasDerivAt_integral_integral_pi_perceptron_smart_path_gaussian_rows {R : Type*}
    [Fintype R] [LinearOrder R] {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) {u : ℝ → ℝ}
    {B D D₂ : ℝ} (hu : SmartPathPotential₂ u B D D₂) (v : ℝ≥0)
    (j₀ : Fin M)
    (f : (R → PerceptronSpin N) → ℝ) :
    let Pold := Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin N => gaussianReal 0 1
    HasDerivAt (fun s => ∫ ω, ∫ σ : R → SmartPathState N M, f (fun r => (σ r).1)
        ∂(Measure.pi fun _ : R => (smartPathBase N M).tilted (smartPathEnergy u s ω))
        ∂smartPathDisorder Pold v)
      ((M : ℝ) / ((N : ℝ) + 1) * ∫ ω, replicaPairAverage
          ((smartPathBase N M).tilted (smartPathEnergy u t ω))
          (fun σ : R → SmartPathState N M => f (fun r => (σ r).1))
          (smartPathPotentialKernel u t ω j₀) ∂(smartPathDisorder Pold v) -
        (v : ℝ) * ∫ ω, replicaPairAverage ((smartPathBase N M).tilted (smartPathEnergy u t ω))
          (fun σ : R → SmartPathState N M => f (fun r => (σ r).1)) lastSpinKernel
          ∂(smartPathDisorder Pold v)) t := by
  exact hasDerivAt_integral_integral_pi_perceptron_smart_path_exchangeable ht hu v j₀
    (fun k => map_comp_perm_pi_eq _ (Equiv.swap k j₀)) f

end SpinGlasses
