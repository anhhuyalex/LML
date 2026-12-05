/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Embedding
public import LeanMachineLearning.SpinGlasses.Gibbs.GibbsMeasure
public import LeanMachineLearning.SpinGlasses.Talagrand.GuerraReplicaSymmetric.SKReplicaSymmetricBound
public import LeanMachineLearning.ForMathlib.Algebra.BigOperators.HypercubeProduct
public import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.FiniteHyperbolic

/-!
# The finite Gibbs cavity identity

This module begins Talagrand's cavity-method formalization (Section 1.6) with the exact
last-spin calculation.  It deliberately introduces no cavity-system structure or custom Gibbs
measure: an energy on `α × ℤˣ` is written directly as `A a + ε * L a`, and the Gibbs law remains
`Measure.count.tilted`.

The reusable finite-fibre calculation is
`MeasureTheory.integral_count_tilted_fiber` in `GibbsMeasure.lean`.  The theorem below is its Ising
specialization, where summing the last spin produces `cosh`.  For the random cavity path, the
Gaussian replica derivative is already supplied by
`SpinGlasses.hasDerivAt_integral_replica_trig` in `GaussianInterpolationReplica.lean`; the later
path theorem should specialize that existing result rather than repeat Gaussian integration by
parts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology Real Matrix

namespace SpinGlasses

variable {α : Type*} [Finite α] [Nonempty α] [MeasurableSpace α]
  [MeasurableSingletonClass α]

/-- **Finite Gibbs cavity identity.**  For any finite base configuration space `α`, an Ising
last-spin energy `ε ↦ ε L(a)` can be summed out exactly.  The numerator is the cavity average of
the observable weighted by the two possible last spins, and the denominator is the cavity average
of `cosh L`.  This is Proposition 1.6.1 before specializing `α` to the first `N` SK spins. -/
theorem integral_count_tilted_cavity_units (A L : α → ℝ) (f : α → ℤˣ → ℝ) :
    ∫ x : α × ℤˣ, f x.1 x.2
      ∂(Measure.count.tilted fun x => A x.1 + (x.2 : ℝ) * L x.1) =
      (∫ a, (f a 1 * Real.exp (L a) + f a (-1) * Real.exp (-L a)) / 2
        ∂(Measure.count.tilted A)) /
      (∫ a, Real.cosh (L a) ∂(Measure.count.tilted A)) := by
  let _ := Fintype.ofFinite α
  rw [integral_count_tilted_fiber A (fun a (ε : ℤˣ) => (ε : ℝ) * L a) f]
  simp_rw [sum_units_int]
  norm_num
  rw [integral_count_tilted, integral_count_tilted]
  simp_rw [Real.cosh_eq]
  let Z : ℝ := ∑ a, Real.exp (A a)
  let P : ℝ := ∑ a, Real.exp (A a) *
    (Real.exp (L a) * f a 1 + Real.exp (-L a) * f a (-1))
  let Q : ℝ := ∑ a, Real.exp (A a) * (Real.exp (L a) + Real.exp (-L a))
  change P / Q = _
  have hnum :
      (∑ a, Real.exp (A a) / Z *
        ((f a 1 * Real.exp (L a) + f a (-1) * Real.exp (-L a)) / 2)) =
        P / (Z * 2) := by
    calc
      _ = ∑ a, (Real.exp (A a) *
          (Real.exp (L a) * f a 1 + Real.exp (-L a) * f a (-1))) / (Z * 2) := by
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = _ := by rw [← Finset.sum_div]
  have hden :
      (∑ a, Real.exp (A a) / Z * ((Real.exp (L a) + Real.exp (-L a)) / 2)) =
        Q / (Z * 2) := by
    calc
      _ = ∑ a, (Real.exp (A a) * (Real.exp (L a) + Real.exp (-L a))) / (Z * 2) := by
        apply Finset.sum_congr rfl
        intro a ha
        ring
      _ = _ := by rw [← Finset.sum_div]
  rw [show (∑ b, Real.exp (A b)) = Z by rfl, hnum, hden]
  have hZ : Z ≠ 0 := by
    dsimp [Z]
    positivity
  exact (div_div_div_cancel_right₀ (mul_ne_zero hZ two_ne_zero) P Q).symm

/-- **Last-coordinate form of the finite Gibbs cavity identity.**  This is
`integral_count_tilted_cavity_units` after the canonical `Fin.snoc` coordinate split.  It states
Proposition 1.6.1 on the actual SK configuration type, while retaining arbitrary base energy and
field.  The change of variables itself is the generic
`integral_count_tilted_equiv`, so other finite-spin models can use their own equivalence. -/
theorem integral_count_tilted_fin_snoc_cavity_units (N : ℕ)
    (A L : (Fin N → ℤˣ) → ℝ) (f : (Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ σ, f σ ∂(Measure.count.tilted fun σ =>
      A (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) * L (fun i => σ i.castSucc)) =
      (∫ ρ, (f (Fin.snoc ρ 1) * Real.exp (L ρ) +
          f (Fin.snoc ρ (-1)) * Real.exp (-L ρ)) / 2 ∂(Measure.count.tilted A)) /
        (∫ ρ, Real.cosh (L ρ) ∂(Measure.count.tilted A)) := by
  let e : ((Fin N → ℤˣ) × ℤˣ) ≃ (Fin (N + 1) → ℤˣ) :=
    (MeasurableEquiv.finSuccProd ℤˣ N).symm.toEquiv
  rw [integral_count_tilted_equiv e _ f]
  simp only [e, MeasurableEquiv.coe_toEquiv, MeasurableEquiv.finSuccProd_symm_apply,
    Fin.snoc_castSucc, Fin.snoc_last]
  change ∫ x : (Fin N → ℤˣ) × ℤˣ, f (Fin.snoc x.1 x.2)
    ∂(Measure.count.tilted fun x => A x.1 + (x.2 : ℝ) * L x.1) = _
  exact integral_count_tilted_cavity_units A L fun ρ ε => f (Fin.snoc ρ ε)

/-- **Distinguished-site form of the finite Gibbs cavity identity.** The same identity as
`integral_count_tilted_fin_snoc_cavity_units` for configurations on `Option ι`, the extra site being
`none`; `fun o => o.elim ε ρ` is the configuration equal to `ρ` on the old sites and to `ε` at the
new one. -/
theorem integral_count_tilted_option_cavity_units {ι : Type*} [Finite ι]
    (A L : (ι → ℤˣ) → ℝ) (f : (Option ι → ℤˣ) → ℝ) :
    ∫ σ, f σ ∂(Measure.count.tilted fun σ : Option ι → ℤˣ =>
      A (fun i => σ (some i)) + (σ none : ℝ) * L (fun i => σ (some i))) =
      (∫ ρ, (f (fun o => o.elim 1 ρ) * Real.exp (L ρ) +
          f (fun o => o.elim (-1) ρ) * Real.exp (-L ρ)) / 2 ∂(Measure.count.tilted A)) /
        (∫ ρ, Real.cosh (L ρ) ∂(Measure.count.tilted A)) := by
  let e : ((ι → ℤˣ) × ℤˣ) ≃ (Option ι → ℤˣ) :=
    (Equiv.prodComm _ _).trans (Equiv.piOptionEquivProd (β := fun _ => ℤˣ)).symm
  have he : ∀ x, e x = fun o => o.elim x.2 x.1 := fun x => funext fun o => by cases o <;> rfl
  rw [integral_count_tilted_equiv e _ f]
  simp only [he, Option.elim_none, Option.elim_some]
  exact integral_count_tilted_cavity_units A L fun ρ ε => f fun o => o.elim ε ρ

/-- **Cavity formula for an observable of the old spins.**  The Gibbs average of a function of the
first `N` spins in the `(N+1)`-spin system with last-spin field `L` is the `cosh L`-weighted average
over the old Gibbs measure, divided by `⟨cosh L⟩`.  For `φ = 1` it is trivial, for
`φ ρ = ρ_i` it is the cavity formula for an old magnetization. -/
theorem integral_comp_castSucc_count_tilted_snoc (N : ℕ) (A L : (Fin N → ℤˣ) → ℝ)
    (φ : (Fin N → ℤˣ) → ℝ) :
    ∫ σ : Fin (N + 1) → ℤˣ, φ (fun i => σ i.castSucc) ∂(Measure.count.tilted fun σ =>
      A (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) * L (fun i => σ i.castSucc)) =
      (∫ ρ, φ ρ * Real.cosh (L ρ) ∂(Measure.count.tilted A)) /
        ∫ ρ, Real.cosh (L ρ) ∂(Measure.count.tilted A) := by
  rw [integral_count_tilted_fin_snoc_cavity_units N A L (fun σ => φ (fun i => σ i.castSucc))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ρ => ?_)
  simp only [Fin.snoc_castSucc, Real.cosh_eq]
  ring

/-- **The change of an old magnetization when a spin is added.**  In the `(N+1)`-spin system the
Gibbs mean of an observable `φ` of the first `N` spins differs from its mean in the `N`-spin system
by `⟨(φ - ⟨φ⟩) cosh L⟩ / ⟨cosh L⟩`, all averages being over the old Gibbs measure. -/
theorem integral_comp_castSucc_sub_integral (N : ℕ) (A L : (Fin N → ℤˣ) → ℝ)
    (φ : (Fin N → ℤˣ) → ℝ) :
    (∫ σ : Fin (N + 1) → ℤˣ, φ (fun i => σ i.castSucc) ∂(Measure.count.tilted fun σ =>
      A (fun i => σ i.castSucc) + (σ (Fin.last N) : ℝ) * L (fun i => σ i.castSucc))) -
        ∫ ρ, φ ρ ∂(Measure.count.tilted A) =
      (∫ ρ, (φ ρ - ∫ ρ', φ ρ' ∂(Measure.count.tilted A)) * Real.cosh (L ρ)
        ∂(Measure.count.tilted A)) / ∫ ρ, Real.cosh (L ρ) ∂(Measure.count.tilted A) := by
  rw [integral_comp_castSucc_count_tilted_snoc]
  have hd : 0 < ∫ ρ, Real.cosh (L ρ) ∂(Measure.count.tilted A) :=
    lt_of_lt_of_le one_pos (one_le_integral_cosh _ L)
  simp only [sub_mul]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul]
  field_simp

/-- **Covariance of the interacting last-spin cavity field.**  The field
`ε β M^{-1/2} ∑ᵢ gᵢ ρᵢ` has covariance
`β² ε ε' M⁻¹ (ρ · ρ')`.  In the `(N+1)`-spin SK model take `M = N+1`;
thus the first `N` spins are normalized by the total number of spins.  The proof is only a
coefficient reindexing of the generic
Gaussian linear-form covariance, so it applies without choosing an SK Hamiltonian or a Gibbs
measure. -/
theorem integral_last_spin_cavity_field_mul (N : ℕ) (M β : ℝ) (hM : 0 ≤ M)
    (σ τ : Fin (N + 1) → ℤˣ) :
    ∫ g : Fin N → ℝ,
      ((Real.sqrt M)⁻¹ * β * (σ (Fin.last N) : ℝ) *
        ∑ i, g i * (σ i.castSucc : ℝ)) *
      ((Real.sqrt M)⁻¹ * β * (τ (Fin.last N) : ℝ) *
        ∑ i, g i * (τ i.castSucc : ℝ))
      ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1) =
      β ^ 2 * (σ (Fin.last N) : ℝ) * (τ (Fin.last N) : ℝ) *
        (M⁻¹ *
          ((fun i : Fin N => (σ i.castSucc : ℝ)) ⬝ᵥ
            fun i : Fin N => (τ i.castSucc : ℝ))) := by
  let a : Fin N → ℝ := fun i => (σ (Fin.last N) : ℝ) * (σ i.castSucc : ℝ)
  let b : Fin N → ℝ := fun i => (τ (Fin.last N) : ℝ) * (τ i.castSucc : ℝ)
  have hmain := integral_normalized_gaussian_linear_form_mul M β hM a b
  have hab : a ⬝ᵥ b = (σ (Fin.last N) : ℝ) * (τ (Fin.last N) : ℝ) *
      ((fun i : Fin N => (σ i.castSucc : ℝ)) ⬝ᵥ
        fun i : Fin N => (τ i.castSucc : ℝ)) := by
    simp only [a, b, dotProduct]
    calc
      _ = ∑ i : Fin N, ((σ (Fin.last N) : ℝ) * (τ (Fin.last N) : ℝ)) *
          ((σ i.castSucc : ℝ) * (τ i.castSucc : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.mul_sum]
  rw [hab] at hmain
  simpa only [a, b, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hmain

private theorem oldPair_injective (N : ℕ) : Function.Injective (fun p : FinPairs N =>
    (⟨(p.val.1.castSucc, p.val.2.castSucc),
      Fin.castSucc_lt_castSucc_iff.mpr p.property⟩ : FinPairs (N + 1))) := by
  intro p q h
  apply Subtype.ext
  exact Prod.ext (Fin.castSucc_injective N (congrArg (fun x => x.val.1) h))
    (Fin.castSucc_injective N (congrArg (fun x => x.val.2) h))

private theorem lastPair_injective (N : ℕ) : Function.Injective (fun i : Fin N =>
    (⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩ : FinPairs (N + 1))) := by
  intro i j h
  exact Fin.castSucc_injective N (congrArg (fun x => x.val.1) h)

/-- Every pair of sites in `Fin (N+1)` is either an old pair or an edge to the last site.
This is the combinatorial split used for the disorder coordinates. -/
noncomputable def finPairsSuccEquiv (N : ℕ) : FinPairs N ⊕ Fin N ≃ FinPairs (N + 1) :=
  Equiv.ofBijective (Sum.elim
    (fun p : FinPairs N =>
      (⟨(p.val.1.castSucc, p.val.2.castSucc),
        Fin.castSucc_lt_castSucc_iff.mpr p.property⟩ : FinPairs (N + 1)))
    (fun i : Fin N =>
      (⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩ : FinPairs (N + 1)))) (by
    constructor
    · intro x y h
      cases x with
      | inl p =>
        cases y with
        | inl q => exact congrArg Sum.inl (oldPair_injective N h)
        | inr j =>
          exfalso
          have he := congrArg (fun p : FinPairs (N + 1) => p.val.2) h
          exact (Fin.castSucc_ne_last _ he)
      | inr i =>
        cases y with
        | inl q =>
          exfalso
          have he := congrArg (fun p : FinPairs (N + 1) => p.val.2) h.symm
          exact (Fin.castSucc_ne_last _ he)
        | inr j => exact congrArg Sum.inr (lastPair_injective N h)
    · intro p
      by_cases h : p.val.2 = Fin.last N
      · have hp : p.val.1 ≠ Fin.last N := ne_of_lt (by simpa only [h] using p.property)
        rcases Fin.exists_castSucc_eq.mpr hp with ⟨i, hi⟩
        exact ⟨Sum.inr i, Subtype.ext (Prod.ext hi h.symm)⟩
      · rcases Fin.exists_castSucc_eq.mpr h with ⟨j, hj⟩
        have hiLast : p.val.1 ≠ Fin.last N := ne_of_lt (lt_of_lt_of_le p.property (Fin.le_last _))
        rcases Fin.exists_castSucc_eq.mpr hiLast with ⟨i, hi⟩
        have hij : i < j := by
          apply Fin.castSucc_lt_castSucc_iff.mp
          simpa only [hi, hj] using p.property
        exact ⟨Sum.inl ⟨(i, j), hij⟩, Subtype.ext (Prod.ext hi hj)⟩)

/-- The SK interaction sum splits into old interactions and the `N` new edges. -/
theorem sum_finPairs_succ_cavity (N : ℕ) (g : FinPairs (N + 1) → ℝ)
    (s : Fin (N + 1) → ℝ) :
    (∑ p : FinPairs (N + 1), g p * s p.val.1 * s p.val.2) =
      (∑ p : FinPairs N, g ⟨(p.val.1.castSucc, p.val.2.castSucc),
          Fin.castSucc_lt_castSucc_iff.mpr p.property⟩ * s p.val.1.castSucc *
        s p.val.2.castSucc) +
      s (Fin.last N) * ∑ i : Fin N,
        g ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩ * s i.castSucc := by
  rw [← (finPairsSuccEquiv N).sum_comp]
  simp only [Fintype.sum_sum_type, finPairsSuccEquiv, Equiv.ofBijective_apply,
    Sum.elim_inl, Sum.elim_inr]
  rw [Finset.mul_sum]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The same decomposition in the Hamiltonian's Ising-spin notation. -/
theorem sum_sk_pairs_succ_cavity (N : ℕ) (g : FinPairs (N + 1) → ℝ)
    (σ : Fin (N + 1) → ℤˣ) :
    (∑ p : FinPairs (N + 1),
      g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) =
      (∑ p : FinPairs N,
        g ⟨(p.val.1.castSucc, p.val.2.castSucc),
          Fin.castSucc_lt_castSucc_iff.mpr p.property⟩ * (σ p.val.1.castSucc : ℝ) *
          (σ p.val.2.castSucc : ℝ)) +
        (σ (Fin.last N) : ℝ) *
          ∑ i : Fin N, g ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩ *
            (σ i.castSucc : ℝ) :=
  sum_finPairs_succ_cavity N g fun i => (σ i : ℝ)

/-- At the coupled endpoint the cavity interaction is exactly the full SK pair
interaction. The old-pair part retains the `N+1` normalization, not the
normalization of a separate `N`-spin SK system. -/
theorem sk_cavity_energy_coupled_eq (N : ℕ) (β h : ℝ)
    (g : FinPairs (N + 1) → ℝ) (σ : Fin (N + 1) → ℤˣ) :
    (Real.sqrt (N + 1))⁻¹ * β *
        (∑ p : FinPairs N,
          g ⟨(p.val.1.castSucc, p.val.2.castSucc),
            Fin.castSucc_lt_castSucc_iff.mpr p.property⟩ * (σ p.val.1.castSucc : ℝ) *
            (σ p.val.2.castSucc : ℝ)) +
      (Real.sqrt (N + 1))⁻¹ * β * (σ (Fin.last N) : ℝ) *
        (∑ i : Fin N, g ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩ *
          (σ i.castSucc : ℝ)) +
      h * ∑ i : Fin (N + 1), (σ i : ℝ) =
    (Real.sqrt (N + 1))⁻¹ * β *
        (∑ p : FinPairs (N + 1),
          g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) +
      h * ∑ i : Fin (N + 1), (σ i : ℝ) := by
  rw [sum_sk_pairs_succ_cavity]
  ring

/-- The measurable equivalence splitting the disorder of the `(N+1)`-spin SK model into the
couplings of the old pairs and the `N` couplings of the new spin. -/
noncomputable def skCavityDisorderEquiv (N : ℕ) :
    (FinPairs (N + 1) → ℝ) ≃ᵐ (FinPairs N → ℝ) × (Fin N → ℝ) :=
  (MeasurableEquiv.arrowCongr' (finPairsSuccEquiv N).symm (MeasurableEquiv.refl ℝ)).trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ : FinPairs N ⊕ Fin N => ℝ)

theorem skCavityDisorderEquiv_apply (N : ℕ) (g : FinPairs (N + 1) → ℝ) :
    skCavityDisorderEquiv N g =
      (fun p : FinPairs N => g ⟨(p.val.1.castSucc, p.val.2.castSucc),
          Fin.castSucc_lt_castSucc_iff.mpr p.property⟩,
        fun i : Fin N => g ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩) := by
  apply Prod.ext
  · funext p
    simp [skCavityDisorderEquiv, MeasurableEquiv.arrowCongr', Equiv.arrowCongr',
      Equiv.arrowCongr, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      finPairsSuccEquiv]
  · funext i
    simp [skCavityDisorderEquiv, MeasurableEquiv.arrowCongr', Equiv.arrowCongr',
      Equiv.arrowCongr, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      finPairsSuccEquiv]

theorem measurePreserving_skCavityDisorderEquiv (N : ℕ) :
    MeasurePreserving (skCavityDisorderEquiv N)
      (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
      ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ : FinPairs N ⊕ Fin N => gaussianReal 0 1)).comp
    (measurePreserving_arrowCongr' (fun _ : FinPairs (N + 1) => gaussianReal 0 1)
      (fun _ : FinPairs N ⊕ Fin N => gaussianReal 0 1) (finPairsSuccEquiv N).symm
      (MeasurableEquiv.refl ℝ) (fun _ => MeasurePreserving.id _))

/-- Independence of the old couplings and the new edges of an i.i.d. Gaussian SK disorder. -/
theorem measurePreserving_sk_cavity_disorder (N : ℕ) :
    MeasurePreserving
      (fun g : FinPairs (N + 1) → ℝ =>
        (fun p : FinPairs N => g ⟨(p.val.1.castSucc, p.val.2.castSucc),
            Fin.castSucc_lt_castSucc_iff.mpr p.property⟩,
          fun i : Fin N => g ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩))
      (Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1)
      ((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := by
  convert measurePreserving_skCavityDisorderEquiv N using 1
  funext g
  exact (skCavityDisorderEquiv_apply N g).symm

/-- **Integration over the split SK disorder.**  An integral over the `(N+1)`-spin disorder of a
function of (old couplings, new edges) is the integral over the product of the two Gaussian
disorders.  No measurability or integrability is needed since the split is an equivalence. -/
theorem integral_comp_sk_cavity_disorder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (F : (FinPairs N → ℝ) × (Fin N → ℝ) → E) :
    ∫ g : FinPairs (N + 1) → ℝ,
      F (fun p : FinPairs N => g ⟨(p.val.1.castSucc, p.val.2.castSucc),
          Fin.castSucc_lt_castSucc_iff.mpr p.property⟩,
        fun i : Fin N => g ⟨(i.castSucc, Fin.last N), Fin.castSucc_lt_last i⟩)
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) =
      ∫ w, F w ∂((Measure.pi fun _ : FinPairs N => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin N => gaussianReal 0 1)) := by
  have := (measurePreserving_skCavityDisorderEquiv N).integral_comp' F
  simpa only [skCavityDisorderEquiv_apply] using this

end SpinGlasses
