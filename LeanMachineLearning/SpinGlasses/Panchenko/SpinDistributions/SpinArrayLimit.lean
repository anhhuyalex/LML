/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

import LeanMachineLearning.ForMathlib.MeasureTheory.Function.L2SectionInner
import LeanMachineLearning.ForMathlib.MeasureTheory.Measure.ProbabilityMeasureLimit
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.AldousHoover.CodedArrayMoments
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.AldousHoover.Separate
import LeanMachineLearning.ForMathlib.Probability.Exchangeable.ProductOfAverages
import LeanMachineLearning.ForMathlib.Probability.Gibbs.AnnealedReplicaSymmetry
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure
import LeanMachineLearning.ForMathlib.Probability.ExchangeableMixture

/-!
# Limits of the array of all spins

Let `σ l` be replicas of a system of `N` spins with symmetry between the sites. The law of the array
`(σ l i)` of all spins of all replicas has limits along subsequences. A limit is invariant under
permutations of the rows and of the columns, so the Aldous–Hoover theorem represents it by one
function `τ (w, u, v, x)`. Its average `s (w, u, v)` over `x` describes all moments of the spins,
and the integrals of products of `s` over `v` are the limits of the multi-overlaps.

The spins can be in any compact metrizable space. For Ising spins this space is `{-1, 1}`. The main
example is the sequence of the replicas of a system with a random Hamiltonian. If the law of the
Hamiltonian is invariant under permutations of the sites, which is the book's assumption (4.1), then
the law of the replicas has the symmetries between the replicas and between the sites.

## Main results

* `SpinGlasses.exists_tendsto_spinArray`: the limits and their representation, Eq. (4.5).
* `SpinGlasses.map_annealed_replicas_eq_of_identDistrib`: the symmetry between the sites,
  Eq. (4.1), gives the symmetries of the law of all spins of all replicas.
* `SpinGlasses.exists_tendsto_spinArray_of_identDistrib`: the limits for a random Hamiltonian with
  the symmetry (4.1).
* `SpinGlasses.tendsto_integral_prod_multiOverlap`: the moments of the spins, Eq. (4.24), and the
  joint moments of the multi-overlaps, Eq. (4.9).
* `SpinGlasses.exists_random_measure_L2`: the random measure on `L²`, Eq. (4.7).

## References

* [D. Panchenko, *The Sherrington-Kirkpatrick Model*, Springer, 2013], Section 4.1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Function Filter Topology Finset

local notation "I" => unitInterval

namespace SpinGlasses

/-- The array of all spins of all replicas, where the sites `i ≥ N` get the spin `e`. -/
scoped[SpinArray] notation "spinArray[" N ", " e "]" => fun (σ : ℕ → Fin N → _) (p : ℕ × ℕ) =>
  Function.extend Fin.val (σ (Prod.fst p)) (fun _ => e) (Prod.snd p)

open scoped SpinArray

/-- The array is the configuration at the sites of the system. -/
theorem spinArray_apply_of_lt {E : Type*} {N : ℕ} (e : E) (σ : ℕ → Fin N → E) {p : ℕ × ℕ}
    (h : p.2 < N) : spinArray[N, e] σ p = σ p.1 ⟨p.2, h⟩ :=
  Fin.val_injective.extend_apply (σ p.1) _ ⟨p.2, h⟩

/-- The array of all spins is a measurable function of the replicas. -/
theorem measurable_spinArray {E : Type*} [MeasurableSpace E] (N : ℕ) (e : E) :
    Measurable spinArray[N, e] := measurable_pi_iff.2 fun p => by
  by_cases h : p.2 < N
  · have h1 : ∀ σ : ℕ → Fin N → E, spinArray[N, e] σ p = σ p.1 ⟨p.2, h⟩ := fun σ =>
      spinArray_apply_of_lt e σ h
    simp only [h1]
    fun_prop
  · have h1 : ∀ σ : ℕ → Fin N → E, spinArray[N, e] σ p = e := fun σ =>
      extend_apply' _ _ _ fun ⟨i, hi⟩ => h (hi ▸ i.isLt)
    simp only [h1]
    fun_prop

/-- A permutation of finitely many sites acts on the array of spins as a permutation of the sites
of the system, for all large systems. -/
theorem eventually_exists_perm_spinArray_comp {π : Equiv.Perm ℕ} (hπ : {i | π i ≠ i}.Finite) :
    ∀ᶠ N in atTop, ∃ π' : Equiv.Perm (Fin N), ∀ {E : Type*} (e : E) (σ : ℕ → Fin N → E)
      (ρ : ℕ → ℕ) (p : ℕ × ℕ), spinArray[N, e] σ (ρ p.1, π p.2) =
        spinArray[N, e] (fun l i => σ (ρ l) (π' i)) p := by
  obtain ⟨M, hM⟩ := hπ.bddAbove
  filter_upwards [eventually_gt_atTop M] with N hN
  have h : ∀ i, π i < N ↔ i < N := fun i => by
    by_cases hi : π i = i
    · rw [hi]
    · have h1 := hM (show i ∈ {i | π i ≠ i} from hi)
      have h2 := hM (show π i ∈ {i | π i ≠ i} from fun h => hi (π.injective h))
      constructor <;> intro <;> omega
  let π' : Equiv.Perm (Fin N) := Fin.equivSubtype.permCongr.symm (π.subtypePerm (p := (· < N)) h)
  refine ⟨π', fun e σ ρ p => ?_⟩
  by_cases hp : p.2 < N
  · exact (Fin.val_injective.extend_apply (σ (ρ p.1)) _ ⟨π p.2, (h _).2 hp⟩).trans
      (Fin.val_injective.extend_apply (fun i => σ (ρ p.1) (π' i)) _ ⟨p.2, hp⟩).symm
  · exact (extend_apply' _ _ _ fun ⟨(i : Fin N), hi⟩ => hp
      ((h _).1 (hi.symm.trans_lt i.isLt))).trans
      (extend_apply' (fun i => σ (ρ p.1) (π' i)) (fun _ => e) _ fun ⟨(i : Fin N), hi⟩ =>
        hp (hi.symm.trans_lt i.isLt)).symm

variable {E : Type*} [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [CompactSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The limits of the laws of all spins** (Panchenko, Section 4.1). Let `Q N` be the law of a
sequence of configurations `σ l` of `N` spins that is invariant under permutations of the replicas
`l` and of the sites. The spins are in a compact metrizable space `E`. Then the laws of the arrays
of all spins converge along a subsequence. The limit is separately exchangeable, so it is the law of
the array `τ (w, u l, v i, x (l, i))` of a measurable function `τ` of independent uniform variables
(the Aldous–Hoover representation, Eq. (4.5)). -/
theorem exists_tendsto_spinArray (e : E) (Q : ∀ N, ProbabilityMeasure (ℕ → Fin N → E))
    (hrow : ∀ N (π : Equiv.Perm ℕ), {l | π l ≠ l}.Finite →
      (Q N : Measure (ℕ → Fin N → E)).map (fun σ l => σ (π l)) = Q N)
    (hcol : ∀ N (π : Equiv.Perm (Fin N)),
      (Q N : Measure (ℕ → Fin N → E)).map (fun σ l i => σ l (π i)) = Q N) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (ℕ × ℕ → E)) (τ : I × I × I × I → E), StrictMono φ ∧
      Tendsto (fun k => (Q (φ k)).map spinArray[φ k, e]) atTop (𝓝 μ) ∧ Measurable τ ∧
      (μ : Measure (ℕ × ℕ → E)) =
        (((volume : Measure I).prod ((Measure.infinitePi fun _ : ℕ => (volume : Measure I)).prod
          (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => (volume : Measure I))).map
        fun η p => τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p) := by
  obtain ⟨μ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq fun N => (Q N).map spinArray[N, e]
  have hexch : ∀ (e₁ e₂ : Equiv.Perm ℕ), {l | e₁ l ≠ l}.Finite → {l | e₂ l ≠ l}.Finite →
      IdentDistrib (fun (A : ℕ × ℕ → E) (p : ℕ × ℕ) => A (e₁ p.1, e₂ p.2))
        (fun (A : ℕ × ℕ → E) p => A p) (μ : Measure (ℕ × ℕ → E)) μ := fun e₁ e₂ h₁ h₂ => by
    have hT : Continuous fun (A : ℕ × ℕ → E) (p : ℕ × ℕ) => A (e₁ p.1, e₂ p.2) := by fun_prop
    refine ⟨hT.measurable.aemeasurable, measurable_id.aemeasurable, ?_⟩
    refine (congrArg ProbabilityMeasure.toMeasure (ProbabilityMeasure.map_eq_of_tendsto hT
      ((hφ.tendsto_atTop.eventually (eventually_exists_perm_spinArray_comp h₂)).mono
        fun k ⟨π', hπ'⟩ => ProbabilityMeasure.toMeasure_injective ?_) hlim)).trans
          Measure.map_id.symm
    change ((Q (φ k) : Measure (ℕ → Fin (φ k) → E)).map spinArray[φ k, e]).map _ =
      (Q (φ k) : Measure (ℕ → Fin (φ k) → E)).map _
    have hs := measurable_spinArray (φ k) e
    have hg : Measurable fun (σ : ℕ → Fin (φ k) → E) l i => σ l (π' i) := by fun_prop
    have hr : Measurable fun (σ : ℕ → Fin (φ k) → E) l => σ (e₁ l) := by fun_prop
    conv_rhs => rw [← hcol (φ k) π', ← hrow (φ k) e₁ h₁]
    rw [Measure.map_map hT.measurable hs, Measure.map_map hg hr, Measure.map_map hs (hg.comp hr)]
    congr 1
    funext σ p
    exact hπ' e σ e₁ p
  have hne : Nonempty E := ⟨e⟩
  have : PolishSpace E := by
    let := TopologicalSpace.metrizableSpaceMetric E
    infer_instance
  obtain ⟨τ, hτ, hid⟩ := exists_aldousHoover_representation_separately
    (s := fun p (A : ℕ × ℕ → E) => A p) measurable_pi_apply hexch
  exact ⟨φ, μ, τ, hφ, hlim, hτ, Measure.map_id.symm.trans hid.map_eq⟩

/-- **The symmetries of the law of the replicas** (Panchenko, Section 4.1). Let the law of the
random Hamiltonian `H` on the configurations `σ : Fin N → E` be invariant under permutations of the
sites, Eq. (4.1). Choose the Hamiltonian and then independent replicas `σ l` from its Gibbs measure.
Then the law of `(σ l)` is invariant under permutations of the replicas and of the sites. -/
theorem map_annealed_replicas_eq_of_identDistrib {E : Type*} [Finite E] [Nonempty E]
    [MeasurableSpace E] [MeasurableSingletonClass E] {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H : Ω → (Fin N → E) → ℝ}
    (hsym : ∀ π : Equiv.Perm (Fin N), IdentDistrib (fun ω σ => H ω (σ ∘ π)) H P P)
    {Q : Measure (ℕ → Fin N → E)}
    (hQ : Q = P.bind fun ω => Measure.infinitePi fun _ => Measure.count.tilted (H ω)) :
    (∀ π : Equiv.Perm ℕ, Q.map (fun σ l => σ (π l)) = Q) ∧
      ∀ π : Equiv.Perm (Fin N), Q.map (fun σ l i => σ l (π i)) = Q := by
  subst hQ
  exact ⟨fun π => (Measure.measurePreserving_comp_bind_infinitePi_count_tilted
    (hsym 1).aemeasurable_snd π.injective).map_eq, fun π =>
    (Measure.measurePreserving_bind_infinitePi_count_tilted_of_identDistrib
      (π.symm.arrowCongr (.refl E)) (hsym π)).map_eq⟩

/-- **The limits of the laws of all spins for a random Hamiltonian** (Panchenko, Section 4.1). For
every `N` let `H N` be a random Hamiltonian on `N` spins with finitely many values, whose law is
invariant under permutations of the sites, Eq. (4.1). Let `Q N` be the law of a sequence of replicas
from the Gibbs measure of `H N`. Then the laws of the arrays of all spins converge along a
subsequence, and the limit has the Aldous–Hoover representation, Eq. (4.5). -/
theorem exists_tendsto_spinArray_of_identDistrib {E : Type*} [Finite E] [TopologicalSpace E]
    [DiscreteTopology E] [MeasurableSpace E] [BorelSpace E] (e : E) {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)} {H : ∀ N, Ω N → (Fin N → E) → ℝ}
    (hsym : ∀ N (π : Equiv.Perm (Fin N)),
      IdentDistrib (fun ω σ => H N ω (σ ∘ π)) (H N) (P N) (P N))
    (Q : ∀ N, ProbabilityMeasure (ℕ → Fin N → E)) (hQ : ∀ N, (Q N : Measure (ℕ → Fin N → E)) =
      (P N).bind fun ω => Measure.infinitePi fun _ => Measure.count.tilted (H N ω)) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (ℕ × ℕ → E)) (τ : I × I × I × I → E), StrictMono φ ∧
      Tendsto (fun k => (Q (φ k)).map spinArray[φ k, e]) atTop (𝓝 μ) ∧ Measurable τ ∧
      (μ : Measure (ℕ × ℕ → E)) =
        (((volume : Measure I).prod ((Measure.infinitePi fun _ : ℕ => (volume : Measure I)).prod
          (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => (volume : Measure I))).map
        fun η p => τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p) := by
  have : Nonempty E := ⟨e⟩
  have h := fun N => map_annealed_replicas_eq_of_identDistrib (hsym N) (hQ N)
  exact exists_tendsto_spinArray e Q (fun N π _ => (h N).1 π) fun N => (h N).2

/-- **Products of averages over the sites.** If the laws of the arrays of all spins converge to `μ`,
and they are invariant under permutations of the sites, then the mean of a product over `j` of
averages `(1 / N) ∑ i, h j (spins at i)` converges to the mean for `μ` of the product of `h j` at
distinct sites `i j`. -/
theorem tendsto_integral_prod_average {ι J 𝕜 : Type*} [Fintype J] [RCLike 𝕜] {l : Filter ι}
    {N : ι → ℕ} (hN : Tendsto N l atTop) (e : E) {Q : ∀ k, ProbabilityMeasure (ℕ → Fin (N k) → E)}
    (hcol : ∀ k (π : Equiv.Perm (Fin (N k))), (Q k : Measure (ℕ → Fin (N k) → E)).map
      (fun σ l i => σ l (π i)) = Q k) {μ : ProbabilityMeasure (ℕ × ℕ → E)}
    (hlim : Tendsto (fun k => (Q k).map spinArray[N k, e]) l (𝓝 μ)) {h : J → (ℕ → E) → 𝕜}
    (hh : ∀ j, Continuous (h j)) (i : J ↪ ℕ) :
    Tendsto (fun k => ∫ σ, ∏ j, ((N k : 𝕜)⁻¹ * ∑ i, h j fun l => σ l i)
        ∂(Q k : Measure (ℕ → Fin (N k) → E))) l
      (𝓝 (∫ A : ℕ × ℕ → E, ∏ j, h j (fun l => A (l, i j)) ∂(μ : Measure (ℕ × ℕ → E)))) := by
  choose C hC using fun j => (isCompact_range (hh j)).isBounded.exists_norm_le
  obtain ⟨C', hC'⟩ := Finite.exists_le C
  have hb : ∀ j y, ‖h j y‖ ≤ C' := fun j y => (hC j _ ⟨y, rfl⟩).trans (hC' j)
  let g : BoundedContinuousFunction (ℕ × ℕ → E) 𝕜 := BoundedContinuousFunction.mkOfCompact
    ⟨fun A => ∏ j, h j fun l => A (l, i j), continuous_finsetProd _ fun j _ =>
      (hh j).comp (by fun_prop)⟩
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).1 hlim g
  have h2 : Tendsto (fun k => 2 * C' ^ Fintype.card J *
      (Fintype.card J * (Fintype.card J - 1) / (N k : ℝ))) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (Fintype.card J * (Fintype.card J - 1) : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp hN)).const_mul (2 * C' ^ Fintype.card J))
  obtain ⟨M, hM⟩ := Finite.exists_le i
  refine tendsto_of_tendsto_of_dist h1 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h2)
  filter_upwards [hN.eventually_gt_atTop M] with k hk
  let i' : J ↪ Fin (N k) := ⟨fun j => ⟨i j, (hM j).trans_lt hk⟩, fun j j' h =>
    i.injective (congrArg Fin.val h)⟩
  have h3 := norm_integral_prod_average_sub_le (P := (Q k : Measure (ℕ → Fin (N k) → E)))
    (X := fun σ i l => σ l i) (by fun_prop) (fun π => by
      have h4 : Measurable fun (σ : ℕ → Fin (N k) → E) i l => σ l i := by fun_prop
      conv_rhs => rw [← hcol k π]
      rw [Measure.map_map h4 (by fun_prop)]
      rfl) (fun j => (hh j).measurable) hb i'
  rw [Fintype.card_fin] at h3
  refine le_of_eq_of_le ?_ h3
  rw [dist_comm, dist_eq_norm]
  congr 2
  refine (integral_map (measurable_spinArray _ e).aemeasurable
    g.continuous.measurable.aestronglyMeasurable).trans
      (integral_congr_ae (ae_of_all _ fun σ => ?_))
  refine Finset.prod_congr rfl fun j _ => congrArg (h j) (funext fun l => ?_)
  exact Fin.val_injective.extend_apply (σ l) _ (i' j)

/-- **The limits of the spins and of the multi-overlaps** (Panchenko, Section 4.1). Let the laws of
the arrays of all spins converge to the law of the array `τ (w, u l, v i, x (l, i))`, and let
`s (w, u, v)` be the mean of `f (τ (w, u, v, x))` in `x`, for a continuous function `f`.

* The mean of a product of `f` at the spins `p ∈ F` converges to the mean of the product of
  `s (w, u l, v i)`, where `p = (l, i)`.
* The joint moments of the multi-overlaps `(1 / N) ∑ i, ∏ l ∈ L, f (σ l i)` converge to the joint
  moments of `∫ v, ∏ l ∈ L, s (w, u l, v)`. -/
theorem tendsto_integral_prod_multiOverlap {ι 𝕜 : Type*} [RCLike 𝕜] {l : Filter ι}
    {N : ι → ℕ} (hN : Tendsto N l atTop) (e : E) {Q : ∀ k, ProbabilityMeasure (ℕ → Fin (N k) → E)}
    (hcol : ∀ k (π : Equiv.Perm (Fin (N k))), (Q k : Measure (ℕ → Fin (N k) → E)).map
      (fun σ l i => σ l (π i)) = Q k) {μ : ProbabilityMeasure (ℕ × ℕ → E)}
    (hlim : Tendsto (fun k => (Q k).map spinArray[N k, e]) l (𝓝 μ)) {τ : I × I × I × I → E}
    (hτ : Measurable τ) (hμ : (μ : Measure (ℕ × ℕ → E)) =
        (((volume : Measure I).prod ((Measure.infinitePi fun _ : ℕ => (volume : Measure I)).prod
          (Measure.infinitePi fun _ : ℕ => (volume : Measure I)))).prod
          (Measure.infinitePi fun _ : ℕ × ℕ => (volume : Measure I))).map
        fun η p => τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p)) {f : E → 𝕜} (hf : Continuous f) :
    (∀ F : Finset (ℕ × ℕ), Tendsto (fun k => ∫ σ, ∏ p ∈ F, f (spinArray[N k, e] σ p)
        ∂(Q k : Measure (ℕ → Fin (N k) → E))) l
      (𝓝 (∫ y : I × (ℕ → I) × (ℕ → I), ∏ p ∈ F,
          ∫ x, f (τ (y.1, y.2.1 p.1, y.2.2 p.2, x)) ∂(volume : Measure I)
        ∂((volume : Measure I).prod ((Measure.infinitePi fun _ => volume).prod
          (Measure.infinitePi fun _ => volume)))))) ∧
    ∀ {J : Type*} [Fintype J] (L : J → Finset ℕ),
      Tendsto (fun k => ∫ σ, ∏ j, ((N k : 𝕜)⁻¹ * ∑ i, ∏ l ∈ L j, f (σ l i))
        ∂(Q k : Measure (ℕ → Fin (N k) → E))) l
      (𝓝 (∫ y : I × (ℕ → I), ∏ j, ∫ v, ∏ l ∈ L j,
          ∫ x, f (τ (y.1, y.2 l, v, x)) ∂(volume : Measure I) ∂(volume : Measure I)
        ∂((volume : Measure I).prod (Measure.infinitePi fun _ => volume)))) := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_norm_le
  have hC' : ∀ y, ‖f y‖ ≤ C := fun y => hC _ ⟨y, rfl⟩
  have hτm : Measurable fun (η : (I × (ℕ → I) × (ℕ → I)) × (ℕ × ℕ → I)) (p : ℕ × ℕ) =>
      τ (η.1.1, η.1.2.1 p.1, η.1.2.2 p.2, η.2 p) := by fun_prop
  refine ⟨fun F => ?_, fun {J} _ L => ?_⟩
  · let g : BoundedContinuousFunction (ℕ × ℕ → E) 𝕜 := BoundedContinuousFunction.mkOfCompact
      ⟨fun A => ∏ p ∈ F, f (A p), continuous_finsetProd _ fun p _ => hf.comp (by fun_prop)⟩
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).1 hlim g
    have hg := g.continuous.measurable.aestronglyMeasurable (μ := (μ : Measure (ℕ × ℕ → E)))
    rw [hμ] at h1 hg
    rw [integral_map hτm.aemeasurable hg] at h1
    rw [← integral_prod_aldousHoover_entries hτ F (f := fun _ => f) (fun _ => hf.measurable)
      fun _ => hC']
    refine h1.congr fun k => ?_
    exact integral_map (measurable_spinArray _ e).aemeasurable
      g.continuous.measurable.aestronglyMeasurable
  · let i : J ↪ ℕ := (Fintype.equivFin J).toEmbedding.trans Fin.valEmbedding
    have h1 := tendsto_integral_prod_average hN e hcol hlim (h := fun j y => ∏ l ∈ L j, f (y l))
      (fun j => continuous_finsetProd _ fun l _ => hf.comp (by fun_prop)) i
    have hg : Measurable fun A : ℕ × ℕ → E => ∏ j, ∏ l ∈ L j, f (A (l, i j)) :=
      Finset.measurable_prod _ fun j _ => Finset.measurable_prod _ fun l _ =>
        hf.measurable.comp (by fun_prop)
    rwa [hμ, integral_map hτm.aemeasurable hg.aestronglyMeasurable,
      integral_prod_aldousHoover_columns i hτ L hf.measurable hC'] at h1

/-- **The random measure of the limit** (Panchenko, Eq. (4.7), for three uniform variables and
bounded `s`). Let `s (w, u, v)` be a measurable function with square-integrable sections
`s (w, u, ·)`, let `Φ (w, u)` be the class of `s (w, u, ·)` in `L²(ρ)`, and let `G w` be the law of
`Φ (w, u)` for `u ~ ν`. Then `G` is a random measure, and the family `Φ (w, u l)` for independent
`u l ~ ν` is a sample of `G w`. The inner products of the classes are the overlaps. -/
theorem exists_random_measure_L2 {ι W U V : Type*} [MeasurableSpace W] [MeasurableSpace U]
    [MeasurableSpace V] {μ : Measure W} [SFinite μ] {ν : Measure U} [IsProbabilityMeasure ν]
    {ρ : Measure V} [SFinite ρ] {mL : MeasurableSpace (Lp ℝ 2 ρ)} [BorelSpace (Lp ℝ 2 ρ)]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 ρ)] {s : (W × U) × V → ℝ} (hs : Measurable s)
    (hs2 : ∀ q, MemLp (fun v => s (q, v)) 2 ρ) :
    ∃ Φ : W × U → Lp ℝ 2 ρ, Measurable Φ ∧
      (∀ q, Φ q =ᵐ[ρ] fun v => s (q, v)) ∧
      (∀ q q', inner ℝ (Φ q) (Φ q') = ∫ v, s (q, v) * s (q', v) ∂ρ) ∧
      Measurable (fun w => ν.map fun u => Φ (w, u)) ∧
      (μ.prod (Measure.infinitePi fun _ : ι => ν)).map (fun y l => Φ (y.1, y.2 l)) =
        μ.bind fun w => Measure.infinitePi fun _ : ι => ν.map fun u => Φ (w, u) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨Φ, hΦ, h1, h2⟩ := exists_measurable_forall_inner_eq_integral hs hs2
  exact ⟨Φ, hΦ, h1, fun q q' => (h2 q q').trans (integral_congr_ae (ae_of_all _ fun v => by
    simp [mul_comm])), Measure.measurable_map_curry hΦ _, Measure.map_prod_infinitePi_eq_bind hΦ⟩

end SpinGlasses
