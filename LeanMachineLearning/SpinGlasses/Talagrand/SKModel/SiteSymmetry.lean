/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Pi.Basic
import LeanMachineLearning.ForMathlib.Probability.Gibbs.ReplicaMarginal
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.Notation
import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.ReplicaAverage
import LeanMachineLearning.SpinGlasses.Talagrand.SpinDecorrelation.SpinDecorrelation
import LeanMachineLearning.ForMathlib.MeasureTheory.Integral.Tilted.FiniteTilted
import LeanMachineLearning.ForMathlib.MeasureTheory.MeasurableSpace.Units
public import LeanMachineLearning.SpinGlasses.Talagrand.SKModel.FinPairs
import LeanMachineLearning.ForMathlib.Probability.Gibbs.SiteSymmetry

/-!
# Symmetry between the sites of the Sherrington-Kirkpatrick model

A permutation `π` of the sites `Fin N` relabels the pairs `i < j` of the interaction couplings by
sorting `{π i, π j}`.  This relabelling `SpinGlasses.pairPerm π` is a permutation of
`FinPairs N`, hence preserves the i.i.d. Gaussian law of the couplings; together with the
invariance of the field term, this is the symmetry between sites used in Proposition 1.4.14.

## Main declarations

* `SpinGlasses.pairPerm`: the permutation of the pairs `i < j` induced by a permutation of sites.
* `SpinGlasses.sum_pairs_pairPerm`: the pair sum `∑_{i<j} gᵢⱼ sπ(i) sπ(j)` is the pair sum of
  the relabelled couplings.
* `SpinGlasses.skSymmCoupling`, `SpinGlasses.skSymmCoupling_comp_pairPerm`: the symmetric
  extension `g_{ij} = g_{ji}` of the couplings and its relabelling.
* `SpinGlasses.gibbsWeight_comp_pairPerm`, `SpinGlasses.exists_measurePreserving_sk_gibbsWeight`:
  relabelling the couplings by `pairPerm π` (which preserves their Gaussian law) relabels the
  Gibbs weights by `π`.
* `SpinGlasses.sk_gibbsWeight_siteSymmetric`: the SK Gibbs weights form a site-symmetric random
  state.
* `SpinGlasses.sk_replica_site_perm`: the disorder average of an observable of `R` replicas is
  unchanged when the sites of all replicas are relabelled by a common permutation.
* `SpinGlasses.sk_covariance_pow_site_perm`: the same for powers of a Gibbs covariance.
* `SpinGlasses.sk_replica_avg_site_mean`, `SpinGlasses.sk_overlap_mul_eq_last_site_of_perm`: in the
  average of a site mean against a site-symmetric observable, the mean may be replaced by its value
  at the last site.

## References

* M. Talagrand, *Spin Glasses: A Challenge for Mathematicians*, Vol. I, Section 1.4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace SpinGlasses

variable {N : ℕ}

/-- Sorting the image of a pair `i < j` under a permutation recovers the pair after sorting the
image under the inverse permutation. -/
theorem min_max_sort_sort (e : Equiv.Perm (Fin N)) {i j : Fin N} (hij : i < j) :
    min (e.symm (min (e i) (e j))) (e.symm (max (e i) (e j))) = i ∧
      max (e.symm (min (e i) (e j))) (e.symm (max (e i) (e j))) = j := by
  rcases lt_or_gt_of_ne (e.injective.ne hij.ne) with h | h
  · simp [min_eq_left h.le, max_eq_right h.le, min_eq_left hij.le, max_eq_right hij.le]
  · simp [min_eq_right h.le, max_eq_left h.le, min_eq_right hij.le, max_eq_left hij.le]

/-- **The permutation of the pairs `i < j` induced by a permutation of the sites:** the pair
`(i, j)` goes to the sorted pair `{π i, π j}`. -/
def pairPerm (π : Equiv.Perm (Fin N)) : Equiv.Perm (FinPairs N) where
  toFun p := ⟨(min (π p.val.1) (π p.val.2), max (π p.val.1) (π p.val.2)),
    min_lt_max.2 fun h => p.property.ne (π.injective h)⟩
  invFun p := ⟨(min (π.symm p.val.1) (π.symm p.val.2), max (π.symm p.val.1) (π.symm p.val.2)),
    min_lt_max.2 fun h => p.property.ne (π.symm.injective h)⟩
  left_inv p := Subtype.ext (Prod.ext (min_max_sort_sort π p.property).1
      (min_max_sort_sort π p.property).2)
  right_inv p := Subtype.ext (by
    simpa using Prod.ext (min_max_sort_sort π.symm p.property).1
        (min_max_sort_sort π.symm p.property).2)

/-- **The pair sum under a relabelling of the sites.**  Summing the couplings against the spins
at the images `π i`, `π j` of the sites of each pair is the pair sum of the relabelled couplings
`g ∘ (pairPerm π).symm` against the original spins. -/
theorem sum_pairs_pairPerm (π : Equiv.Perm (Fin N)) (g : FinPairs N → ℝ) (s : Fin N → ℝ) :
    ∑ p : FinPairs N, g p * s (π p.val.1) * s (π p.val.2) =
      ∑ p : FinPairs N, g ((pairPerm π).symm p) * s p.val.1 * s p.val.2 := by
  have hp : ∀ p : FinPairs N, s (π p.val.1) * s (π p.val.2) =
      s (pairPerm π p).val.1 * s (pairPerm π p).val.2 := fun p => by
    rcases lt_or_gt_of_ne (π.injective.ne p.property.ne) with h | h
    · simp [pairPerm, min_eq_left h.le, max_eq_right h.le]
    · simp [pairPerm, min_eq_right h.le, max_eq_left h.le, mul_comm]
  calc ∑ p : FinPairs N, g p * s (π p.val.1) * s (π p.val.2)
      = ∑ p : FinPairs N, (fun q => g ((pairPerm π).symm q) * s q.val.1 * s q.val.2)
          (pairPerm π p) :=
        Finset.sum_congr rfl fun p _ => by
          simp only [Equiv.symm_apply_apply, mul_assoc, hp]
    _ = _ := Equiv.sum_comp (pairPerm π) fun q => g ((pairPerm π).symm q) * s q.val.1 * s q.val.2

/-- **The symmetric coupling field.**  The symmetric extension of the couplings
`g : FinPairs N → ℝ`: `g_{ij}` for `i < j`, `g_{ji}` for `j < i`, and `0` on the diagonal. -/
def skSymmCoupling (g : FinPairs N → ℝ) (i j : Fin N) : ℝ :=
  if hij : i < j then g ⟨(i, j), hij⟩
  else if hji : j < i then g ⟨(j, i), hji⟩ else 0

/-- The symmetric coupling field is symmetric in its site arguments. -/
theorem skSymmCoupling_comm (g : FinPairs N → ℝ) (i j : Fin N) :
    skSymmCoupling g i j = skSymmCoupling g j i := by
  dsimp [skSymmCoupling]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp
  · simp [h, not_lt.mpr h.le]

/-- **The symmetric coupling field under a relabelling of the sites.** -/
theorem skSymmCoupling_comp_pairPerm (π : Equiv.Perm (Fin N)) (g : FinPairs N → ℝ)
    (i j : Fin N) :
    skSymmCoupling (g ∘ (pairPerm π).symm) i j = skSymmCoupling g (π.symm i) (π.symm j) := by
  dsimp [skSymmCoupling]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : π.symm i ≠ π.symm j := π.symm.injective.ne hij.ne
    simp only [hij, ↓reduceDIte]
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [h, ↓reduceDIte]
      simp [pairPerm, min_eq_left h.le, max_eq_right h.le]
    · simp only [not_lt.mpr h.le, h, ↓reduceDIte]
      simp [pairPerm, min_eq_right h.le, max_eq_left h.le]
  · simp
  · have hne : π.symm j ≠ π.symm i := π.symm.injective.ne hji.ne
    simp only [not_lt.mpr hji.le, hji, ↓reduceDIte]
    rcases lt_or_gt_of_ne hne with h | h
    · simp only [not_lt.mpr h.le, h, ↓reduceDIte]
      simp [pairPerm, min_eq_left h.le, max_eq_right h.le]
    · simp only [h, ↓reduceDIte]
      simp [pairPerm, min_eq_right h.le, max_eq_left h.le]

/-- **Relabelling the couplings relabels the configurations.**  For the SK energy `E` (pair
couplings `g`, external field `h`), the energy of `τ` under the relabelled couplings
`g ∘ (pairPerm π).symm` is the energy of `τ ∘ π` under `g`. -/
theorem sk_energy_comp_pairPerm (β h : ℝ) (π : Equiv.Perm (Fin N))
    (E : (FinPairs N → ℝ) → (Fin N → ℤˣ) → ℝ)
    (hE : ∀ g a, E g a = (Real.sqrt N)⁻¹ * β *
      (∑ p : FinPairs N, g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((a i : ℤ) : ℝ))
    (g : FinPairs N → ℝ) (τ : Fin N → ℤˣ) : E (g ∘ (pairPerm π).symm) τ = E g (τ ∘ π) := by
  rw [hE, hE]
  have h1 := sum_pairs_pairPerm π g (fun i => ((τ i : ℤ) : ℝ))
  have h2 : ∑ i, ((τ (π i) : ℤ) : ℝ) = ∑ i, ((τ i : ℤ) : ℝ) :=
    Equiv.sum_comp π fun i => ((τ i : ℤ) : ℝ)
  simp only [Function.comp_apply]
  rw [h2, ← h1]

/-- **Relabelling the couplings relabels the Gibbs weights.**  With the SK energy `E` (pair
couplings `g`, external field `h`), the Gibbs weight of `σ` under the relabelled couplings
`g ∘ (pairPerm π).symm` is the weight of `σ ∘ π` under `g`: `G_{g ∘ (pairPerm π).symm}(σ) =
G_g(σ ∘ π)`; the configuration relabelling is `Equiv.arrowCongr π.symm (Equiv.refl _)`. -/
theorem gibbsWeight_comp_pairPerm (β h : ℝ) (π : Equiv.Perm (Fin N))
    (E : (FinPairs N → ℝ) → (Fin N → ℤˣ) → ℝ)
    (hE : ∀ g a, E g a = (Real.sqrt N)⁻¹ * β *
      (∑ p : FinPairs N, g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((a i : ℤ) : ℝ))
    (g : FinPairs N → ℝ) (σ : Fin N → ℤˣ) :
    Real.exp (E (g ∘ (pairPerm π).symm) σ) / ∑ b, Real.exp (E (g ∘ (pairPerm π).symm) b) =
      Real.exp (E g (Equiv.arrowCongr π.symm (Equiv.refl _) σ)) / ∑ b, Real.exp (E g b) := by
  have hact : ∀ τ : Fin N → ℤˣ, Equiv.arrowCongr π.symm (Equiv.refl (ℤˣ)) τ = τ ∘ π := fun τ => by
    ext i; simp
  have hEc : ∀ τ : Fin N → ℤˣ, E (g ∘ (pairPerm π).symm) τ = E g (τ ∘ π) :=
    sk_energy_comp_pairPerm β h π E hE g
  exact gibbsWeight_comp_equiv (E g) (E (g ∘ (pairPerm π).symm))
    (Equiv.arrowCongr π.symm (Equiv.refl ℤˣ)) (fun τ => by rw [hEc, hact]) σ

/-- **The Gibbs weights of the SK model are site-symmetric in law.**  For every permutation `π` of
the sites there is a measure-preserving relabelling `φ` of the Gaussian couplings under which the
Gibbs weight of the relabelled configuration is the weight of the original one
(`gibbsWeight_comp_pairPerm`, with `φ g = g ∘ (pairPerm π).symm`). -/
theorem exists_measurePreserving_sk_gibbsWeight (β h : ℝ) (π : Equiv.Perm (Fin N))
    (E : (FinPairs N → ℝ) → (Fin N → ℤˣ) → ℝ)
    (hE : ∀ g a, E g a = (Real.sqrt N)⁻¹ * β *
      (∑ p : FinPairs N, g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((a i : ℤ) : ℝ)) :
    ∃ φ : (FinPairs N → ℝ) → (FinPairs N → ℝ),
      MeasurePreserving φ (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
        (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ∧
      ∀ g σ, Real.exp (E (φ g) σ) / ∑ b, Real.exp (E (φ g) b) =
        Real.exp (E g (Equiv.arrowCongr π.symm (Equiv.refl _) σ)) / ∑ b, Real.exp (E g b) :=
  ⟨fun g => g ∘ (pairPerm π).symm,
    measurePreserving_comp_equiv_symm (gaussianReal 0 1) (pairPerm π),
    gibbsWeight_comp_pairPerm β h π E hE⟩

/-- **The SK Gibbs weights as a site-symmetric random state.**  For an energy `E g a` of the SK
form, the Gibbs weights `exp (E g σ) / ∑_b exp (E g b)` are nonnegative, sum to one, depend
measurably on the couplings `g`, and their law is invariant under every relabelling of the sites:
exactly the hypotheses of `integral_sq_prod_sub_prod_le_finset` for the observables
`ξᵢ(σ) = σᵢ`. -/
theorem sk_gibbsWeight_siteSymmetric (β h : ℝ) (E : (FinPairs N → ℝ) → (Fin N → ℤˣ) → ℝ)
    (hE : ∀ g a, E g a = (Real.sqrt N)⁻¹ * β *
      (∑ p : FinPairs N, g p * ((a p.val.1 : ℤ) : ℝ) * ((a p.val.2 : ℤ) : ℝ)) +
        h * ∑ i, ((a i : ℤ) : ℝ)) :
    (∀ g σ, 0 ≤ Real.exp (E g σ) / ∑ b, Real.exp (E g b)) ∧
      (∀ g, ∑ σ, Real.exp (E g σ) / ∑ b, Real.exp (E g b) = 1) ∧
      (∀ σ, Measurable fun g => Real.exp (E g σ) / ∑ b, Real.exp (E g b)) ∧
      ∀ π : Equiv.Perm (Fin N), ∃ φ : (FinPairs N → ℝ) → (FinPairs N → ℝ),
        MeasurePreserving φ (Measure.pi fun _ : FinPairs N => gaussianReal 0 1)
          (Measure.pi fun _ : FinPairs N => gaussianReal 0 1) ∧
        ∀ g σ, Real.exp (E (φ g) σ) / ∑ b, Real.exp (E (φ g) b) =
          Real.exp (E g (Equiv.arrowCongr π.symm (Equiv.refl ℤˣ) σ)) / ∑ b, Real.exp (E g b) := by
  have hEm : ∀ a, Measurable fun g => E g a := fun a => by
    simp only [hE]; fun_prop
  obtain ⟨hw0, hw1, hwm⟩ := gibbsWeight_nonneg_sum_measurable hEm
  exact ⟨hw0, hw1, hwm, fun π => exists_measurePreserving_sk_gibbsWeight β h π E hE⟩

/-- **Site symmetry of an `R`-replica SK average.** Relabelling the sites of all replicas by a
permutation does not change the disorder average of an observable of the replicas. -/
theorem sk_replica_site_perm (N : ℕ) (β h : ℝ) {R : Type*} [Fintype R]
    (Esk : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ)
    (hEsk : ∀ g σ, Esk g σ = (Real.sqrt (N + 1))⁻¹ * β *
      (∑ p : FinPairs (N + 1), g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) + h * ∑ i, (σ i : ℝ))
    (pm : Equiv.Perm (Fin (N + 1))) (Θ : (R → Fin (N + 1) → ℤˣ) → ℝ) :
    ∫ g, ∫ σ : R → Fin (N + 1) → ℤˣ, Θ (fun r i => σ r (pm i))
        ∂(Measure.pi fun _ : R => Measure.count.tilted (Esk g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) =
    ∫ g, ∫ σ : R → Fin (N + 1) → ℤˣ, Θ σ
        ∂(Measure.pi fun _ : R => Measure.count.tilted (Esk g))
      ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  have hE (g : FinPairs (N + 1) → ℝ) (x : Fin (N + 1) → ℤˣ) :
      Esk g (Equiv.arrowCongr pm (Equiv.refl ℤˣ) x) =
        Esk (MeasurableEquiv.arrowCongr' (pairPerm pm.symm) (MeasurableEquiv.refl ℝ) g) x :=
    (sk_energy_comp_pairPerm β h pm.symm Esk (fun g a => by simp [hEsk]) g x).symm
  exact integral_integral_pi_count_tilted_comp_equiv _
    (measurePreserving_arrowCongr' (fun _ : FinPairs (N + 1) => gaussianReal 0 1)
      (fun _ => gaussianReal 0 1) (pairPerm pm.symm) (MeasurableEquiv.refl ℝ)
      fun _ => MeasurePreserving.id _) _ Esk hE Θ

/-- Disorder-averaged powers of a Gibbs covariance are invariant under a common
permutation of the two sites, for every nonnegative integer power. -/
theorem sk_covariance_pow_site_perm (N k : ℕ) (β h : ℝ)
    (E : (FinPairs (N + 1) → ℝ) → (Fin (N + 1) → ℤˣ) → ℝ)
    (hE : ∀ g σ, E g σ = (Real.sqrt (N + 1))⁻¹ * β *
      (∑ p : FinPairs (N + 1), g p * (σ p.val.1 : ℝ) * (σ p.val.2 : ℝ)) + h * ∑ i, (σ i : ℝ))
    (pm : Equiv.Perm (Fin (N + 1))) (i j : Fin (N + 1)) :
    ∫ g : FinPairs (N + 1) → ℝ,
      ((∫ σ : Fin (N + 1) → ℤˣ, (σ (pm i) : ℝ) * (σ (pm j) : ℝ)
          ∂(Measure.count.tilted (E g))) -
        (∫ σ : Fin (N + 1) → ℤˣ, (σ (pm i) : ℝ) ∂(Measure.count.tilted (E g))) *
          (∫ σ : Fin (N + 1) → ℤˣ, (σ (pm j) : ℝ) ∂(Measure.count.tilted (E g)))) ^ k
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) =
    ∫ g : FinPairs (N + 1) → ℝ,
      ((∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) * (σ j : ℝ) ∂(Measure.count.tilted (E g))) -
        (∫ σ : Fin (N + 1) → ℤˣ, (σ i : ℝ) ∂(Measure.count.tilted (E g))) *
          (∫ σ : Fin (N + 1) → ℤˣ, (σ j : ℝ) ∂(Measure.count.tilted (E g)))) ^ k
        ∂(Measure.pi fun _ : FinPairs (N + 1) => gaussianReal 0 1) := by
  simp_rw [fun i j g => cov_pow_eq_two_inv_pow_mul_integral (Measure.count.tilted (E g))
    (a := fun x => (x i : ℝ)) (b := fun x => (x j : ℝ)) .of_discrete .of_discrete]
  simp_rw [integral_const_mul]
  congr 1
  let Θ : (Fin (2 * k) → Fin (N + 1) → ℤˣ) → ℝ := fun ρ =>
    ∏ w : Fin k,
      ((ρ ⟨2 * w.val, by omega⟩ i : ℝ) - (ρ ⟨2 * w.val + 1, by omega⟩ i : ℝ)) *
      ((ρ ⟨2 * w.val, by omega⟩ j : ℝ) - (ρ ⟨2 * w.val + 1, by omega⟩ j : ℝ))
  exact sk_replica_site_perm N β h E hE pm Θ

section ReplicaAverage

variable (N n : ℕ) (β h q : ℝ)
  (ν : ((Fin n → Fin (N + 1) → ℤˣ) → ℝ) → ℝ)
  (hν : skReplicaAverage% N β h ν n)

include hν in
/-- **Symmetry between sites (Talagrand, Eq. (1.309)), for an arbitrary one-site observable.**
If `H` is invariant under relabelling the sites, the site average of a one-site observable `ξ`
of the spins of the `n` replicas, multiplied by `H`, has the same average as the last site. -/
theorem sk_replica_avg_site_mean (ξ : (Fin n → ℤˣ) → ℝ) (H : (Fin n → Fin (N + 1) → ℤˣ) → ℝ)
    (hH : ∀ (pm : Equiv.Perm (Fin (N + 1))) σ, H (fun r i => σ r (pm i)) = H σ) :
    ν (fun σ => ((N + 1 : ℝ)⁻¹ * ∑ s : Fin (N + 1), ξ (fun r => σ r s)) * H σ) =
      ν (fun σ => ξ (fun r => σ r (Fin.last N)) * H σ) := by
  obtain ⟨-, hsmul, -, -⟩ := sk_replica_avg_calculus N n β h ν hν
  have hs : ∀ s : Fin (N + 1), ν (fun σ => ξ (fun r => σ r s) * H σ) =
      ν (fun σ => ξ (fun r => σ r (Fin.last N)) * H σ) := fun s => by
    have key := sk_replica_site_perm (R := Fin n) N β h _ (fun _ _ => rfl)
      (Equiv.swap s (Fin.last N))
      (fun σ : Fin n → Fin (N + 1) → ℤˣ => ξ (fun r => σ r (Fin.last N)) * H σ)
    simp only [hH, Equiv.swap_apply_right] at key
    rw [hν, hν]
    exact key
  have hsum := sk_replica_avg_finset_sum N n β h ν hν (Finset.univ : Finset (Fin (N + 1)))
    (fun _ => (1 : ℝ)) (fun s σ => ξ (fun r => σ r s) * H σ)
  simp only [one_mul] at hsum
  have h1 : (fun σ : Fin n → Fin (N + 1) → ℤˣ =>
      ((N + 1 : ℝ)⁻¹ * ∑ s : Fin (N + 1), ξ (fun r => σ r s)) * H σ) =
      fun σ => (N + 1 : ℝ)⁻¹ * ∑ s : Fin (N + 1), ξ (fun r => σ r s) * H σ := by
    funext σ
    rw [mul_assoc, Finset.sum_mul]
  rw [h1, sk_replica_avg_smul N n β h ν hν, hsum]
  simp only [hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

include hν in
/-- **Site symmetry for a product of an overlap with a site-symmetric observable** (Eq. (1.240)
in its general form): if `Ψ` is invariant under permutations of the sites, then
`ν((R_{xy} - q) Ψ) = ν((ε_xε_y - q) Ψ)` where `ε` is the last spin. -/
theorem sk_overlap_mul_eq_last_site_of_perm (x y : Fin n)
    (Ψ : (Fin n → Fin (N + 1) → ℤˣ) → ℝ)
    (hΨ : ∀ (pm : Equiv.Perm (Fin (N + 1))) σ, Ψ (fun r i => σ r (pm i)) = Ψ σ) :
    ν (fun σ => ((N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ x i : ℝ)) ⬝ᵥ
        fun i : Fin (N + 1) => (σ y i : ℝ)) - q) * Ψ σ) =
      ν (fun σ => (((σ x (Fin.last N) : ℤˣ) : ℝ) * ((σ y (Fin.last N) : ℤˣ) : ℝ) - q) * Ψ σ) := by
  have key := sk_replica_avg_site_mean N n β h ν hν
    (fun c : Fin n → ℤˣ => ((c x : ℤˣ) : ℝ) * ((c y : ℤˣ) : ℝ) - q) Ψ hΨ
  have hpt : ∀ σ : Fin n → Fin (N + 1) → ℤˣ,
      (N + 1 : ℝ)⁻¹ * ∑ s : Fin (N + 1), (((σ x s : ℤˣ) : ℝ) * ((σ y s : ℤˣ) : ℝ) - q) =
        (N + 1 : ℝ)⁻¹ * ((fun i : Fin (N + 1) => (σ x i : ℝ)) ⬝ᵥ
          fun i : Fin (N + 1) => (σ y i : ℝ)) - q := fun σ => by
    have hM : (N + 1 : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, dotProduct]
    push_cast
    field_simp
  simpa only [hpt] using key

end ReplicaAverage

end SpinGlasses
