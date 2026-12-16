/-
Copyright (c) 2026 LML Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LML Contributors
-/
module

public import LeanMachineLearning.ForMathlib.MeasureTheory.ConditionalExpectation.L2Projection
public import LeanMachineLearning.ForMathlib.Probability.Independence.InfinitePi
public import LeanMachineLearning.ForMathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.CondDistrib
-- Exact equality depends on the chosen disintegration, whose definition is not exposed.
import all Mathlib.Probability.Kernel.CondDistrib

/-!
# Conditional expectations only depend on the joint law

If `A` takes values in a standard Borel space, the conditional expectation `P[F ∘ A | σ(B)]` is a
fixed function of `B`, namely `y ↦ ∫ F d(condDistrib A B P y)`, and `condDistrib A B P` is by
definition the disintegration of the joint law `P.map (B, A)`.  Hence everything computed from
`P[F ∘ A | σ(B)]` is determined by the law of the pair `(B, A)`:

* the conditional expectations of two pairs with the same law are the same function of `B`
  (`condExp_comp_ae_eq_of_map_eq`);
* their `L²` norms agree (`integral_sq_condExp_comp_eq_of_map_eq`), even on different probability
  spaces;
* if the law of a family is invariant under a re-indexing which fixes the target, then the target is
  predicted as well from the re-indexed family as from the whole family
  (`condExp_comp_ae_eq_compl_of_identDistrib`).

The second statement is how exchangeability enters the proofs of Lemmas 1.5 and 1.6 of
[Panchenko, 2013, §1.4]: exchangeability gives equality in law of pairs, and this file turns that
into equality of the `L²` norms of conditional expectations.

## Main declarations

* `ProbabilityTheory.condExp_comp_ae_eq_of_map_eq_of_integrable` (Banach-valued `F`, integrable)
  and its bounded real case `ProbabilityTheory.condExp_comp_ae_eq_of_map_eq`
* `ProbabilityTheory.integral_sq_condExp_comp_eq_integral_condDistrib_of_integrable` and its
  bounded case `ProbabilityTheory.integral_sq_condExp_comp_eq_integral_condDistrib`
* `ProbabilityTheory.integral_sq_condExp_comp_eq_of_map_eq`
* `ProbabilityTheory.condDistrib_swap_ae_eq`: the conditional law given an exchangeable pair is
  symmetric in the pair.
* `ProbabilityTheory.condExp_comp_ae_eq_of_range_subset`,
  `ProbabilityTheory.condExp_comp_ae_eq_compl_of_identDistrib`: the common core of Lemmas 1.5 and
  1.6.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

variable {Ω Ω' β E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  {mβ : MeasurableSpace β} {mE : MeasurableSpace E} [StandardBorelSpace E] [Nonempty E]
  {P : Measure Ω} {P' : Measure Ω'} {B : Ω → β} {A : Ω → E} {F : E → ℝ}

/-- `condDistrib` only depends on the joint law of `(B, A)`. -/
theorem condDistrib_eq_of_map_eq [IsFiniteMeasure P] [IsFiniteMeasure P'] {B' : Ω' → β}
    {A' : Ω' → E} (h : P.map (fun ω => (B ω, A ω)) = P'.map (fun ω => (B' ω, A' ω))) :
    condDistrib A B P = condDistrib A' B' P' := by
  have key : ∀ (ρ ρ' : Measure (β × E)) [IsFiniteMeasure ρ] [IsFiniteMeasure ρ'], ρ = ρ' →
      ρ.condKernel = ρ'.condKernel := by
    rintro ρ ρ' _ _ rfl
    rfl
  rw [condDistrib.eq_def, condDistrib.eq_def]
  exact key _ _ h

/-- The `L²` norm of `P[F ∘ A | σ(B)]` is the `L²(P.map B)` norm of
`y ↦ ∫ F d(condDistrib A B P y)`, for any `F` with `F ∘ A` integrable. -/
theorem integral_sq_condExp_comp_eq_integral_condDistrib_of_integrable [IsFiniteMeasure P]
    (hB : Measurable B) (hA : AEMeasurable A P) (hF : Measurable F)
    (hint : Integrable (fun ω => F (A ω)) P) :
    ∫ ω, P[fun ω => F (A ω) | mβ.comap B] ω ^ 2 ∂P =
      ∫ y, (∫ x, F x ∂condDistrib A B P y) ^ 2 ∂P.map B := by
  have hψ : StronglyMeasurable fun y => ∫ x, F x ∂condDistrib A B P y :=
    hF.stronglyMeasurable.integral_kernel
  have hψ2 : StronglyMeasurable fun y => (∫ x, F x ∂condDistrib A B P y) ^ 2 := hψ.pow 2
  rw [integral_map hB.aemeasurable hψ2.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [condExp_ae_eq_integral_condDistrib hB hA hF.stronglyMeasurable hint] with ω hω
  rw [hω]

/-- The `L²` norm of `P[F ∘ A | σ(B)]` is the `L²(P.map B)` norm of
`y ↦ ∫ F d(condDistrib A B P y)`, for bounded `F`
(see `integral_sq_condExp_comp_eq_integral_condDistrib_of_integrable`). -/
theorem integral_sq_condExp_comp_eq_integral_condDistrib [IsFiniteMeasure P] (hB : Measurable B)
    (hA : AEMeasurable A P) (hF : Measurable F) (hFb : ∃ C, ∀ x, |F x| ≤ C) :
    ∫ ω, P[fun ω => F (A ω) | mβ.comap B] ω ^ 2 ∂P =
      ∫ y, (∫ x, F x ∂condDistrib A B P y) ^ 2 ∂P.map B := by
  obtain ⟨C, hC⟩ := hFb
  exact integral_sq_condExp_comp_eq_integral_condDistrib_of_integrable hB hA hF
    (Integrable.of_bound (hF.comp_aemeasurable hA).aestronglyMeasurable C
      (.of_forall fun ω => by simpa using hC (A ω)))

/-- If `(B, A)` and `(B', A')` have the same law, then `P[F ∘ A | σ(B)]` and `P'[F ∘ A' | σ(B')]`
have the same `L²` norm (even though they live on different probability spaces). -/
theorem integral_sq_condExp_comp_eq_of_map_eq [IsFiniteMeasure P] [IsFiniteMeasure P']
    {B' : Ω' → β} {A' : Ω' → E} (hB : Measurable B) (hA : AEMeasurable A P) (hB' : Measurable B')
    (hA' : AEMeasurable A' P') (hF : Measurable F) (hFb : ∃ C, ∀ x, |F x| ≤ C)
    (h : P.map (fun ω => (B ω, A ω)) = P'.map (fun ω => (B' ω, A' ω))) :
    ∫ ω, P[fun ω => F (A ω) | mβ.comap B] ω ^ 2 ∂P =
      ∫ ω, P'[fun ω => F (A' ω) | mβ.comap B'] ω ^ 2 ∂P' := by
  rw [integral_sq_condExp_comp_eq_integral_condDistrib hB hA hF hFb,
    integral_sq_condExp_comp_eq_integral_condDistrib hB' hA' hF hFb]
  have hm : P.map B = P'.map B' := by
    rw [← Measure.fst_map_prodMk₀ hB.aemeasurable hA,
      ← Measure.fst_map_prodMk₀ hB'.aemeasurable hA', h]
  rw [condDistrib_eq_of_map_eq h, hm]

/-- If `(B, A)` and `(B, A')` have the same law under `P`, then `P[F ∘ A | σ(B)]` and
`P[F ∘ A' | σ(B)]` coincide almost surely, for any strongly measurable `F` valued in a real
Banach space with `F ∘ A`, `F ∘ A'` integrable: the conditional expectation is the same function
of `B`. -/
theorem condExp_comp_ae_eq_of_map_eq_of_integrable [IsFiniteMeasure P] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {F : E → G} {A' : Ω → E}
    (hB : Measurable B) (hA : AEMeasurable A P) (hA' : AEMeasurable A' P)
    (hF : StronglyMeasurable F) (hint : Integrable (fun ω => F (A ω)) P)
    (hint' : Integrable (fun ω => F (A' ω)) P)
    (h : P.map (fun ω => (B ω, A ω)) = P.map (fun ω => (B ω, A' ω))) :
    P[fun ω => F (A ω) | mβ.comap B] =ᵐ[P] P[fun ω => F (A' ω) | mβ.comap B] := by
  filter_upwards [condExp_ae_eq_integral_condDistrib hB hA hF hint,
    condExp_ae_eq_integral_condDistrib hB hA' hF hint'] with ω h1 h2
  rw [h1, h2, condDistrib_eq_of_map_eq h]

/-- If `(B, A)` and `(B, A')` have the same law under `P`, then `P[F ∘ A | σ(B)]` and
`P[F ∘ A' | σ(B)]` coincide almost surely for bounded real `F`: the conditional expectation is the
same function of `B` (see `condExp_comp_ae_eq_of_map_eq_of_integrable`). -/
theorem condExp_comp_ae_eq_of_map_eq [IsFiniteMeasure P] {A' : Ω → E} (hB : Measurable B)
    (hA : AEMeasurable A P) (hA' : AEMeasurable A' P) (hF : Measurable F)
    (hFb : ∃ C, ∀ x, |F x| ≤ C)
    (h : P.map (fun ω => (B ω, A ω)) = P.map (fun ω => (B ω, A' ω))) :
    P[fun ω => F (A ω) | mβ.comap B] =ᵐ[P] P[fun ω => F (A' ω) | mβ.comap B] := by
  obtain ⟨C, hC⟩ := hFb
  have hint : ∀ {A : Ω → E}, AEMeasurable A P → Integrable (fun ω => F (A ω)) P := fun hA =>
    Integrable.of_bound (hF.comp_aemeasurable hA).aestronglyMeasurable C
      (.of_forall fun ω => by simpa using hC _)
  exact condExp_comp_ae_eq_of_map_eq_of_integrable hB hA hA' hF.stronglyMeasurable (hint hA)
    (hint hA') h

/-- **Predicting from a smaller set of cells.** Let `s : T → Ω → E` be a family of random variables,
`t : T` a target, and let the cells of `a : κ → T` be among those of `a' : κ → T`. If
`((s (a k))_k, s t)` and `((s (a' k))_k, s t)` have the same law, then predicting `F (s t)` from the
cells of `a` is as good as predicting it from the cells of `a'`: the conditional expectations
coincide almost surely. Their `L²` norms agree because the laws do
(`integral_sq_condExp_comp_eq_of_map_eq`), and for nested `σ`-algebras equal norms give equal
conditional expectations. -/
theorem condExp_comp_ae_eq_of_range_subset [IsFiniteMeasure P] {T κ : Type*} {s : T → Ω → E}
    (hs : ∀ c, Measurable (s c)) {a a' : κ → T} (hsub : range a ⊆ range a') {t : T}
    (hF : Measurable F) (hFb : ∃ C, ∀ x, |F x| ≤ C)
    (hid : IdentDistrib (fun ω => (fun k => s (a k) ω, s t ω))
      (fun ω => (fun k => s (a' k) ω, s t ω)) P P) :
    P[fun ω => F (s t ω) | ⨆ c ∈ range a, mE.comap (s c)] =ᵐ[P]
      P[fun ω => F (s t ω) | ⨆ c ∈ range a', mE.comap (s c)] := by
  have hm (b : κ → T) : Measurable fun ω k => s (b k) ω := measurable_pi_iff.2 fun k => hs _
  have h := integral_sq_condExp_comp_eq_of_map_eq (hm a) (hs t).aemeasurable (hm a')
    (hs t).aemeasurable hF hFb hid.map_eq
  rw [MeasurableSpace.comap_pi_range a s, MeasurableSpace.comap_pi_range a' s] at h
  obtain ⟨C, hC⟩ := hFb
  exact condExp_ae_eq_of_integral_sq_condExp_eq (biSup_mono hsub)
    (iSup₂_le fun c _ => (hs c).comap_le)
    (MemLp.of_bound (hF.comp (hs t)).aestronglyMeasurable C
      (ae_of_all _ fun ω => by simpa using hC _)) h

/-- **The common core of Lemmas 1.5 and 1.6 of [Panchenko, 2013, §1.4].** Let the law of the family
`(s c)_c` be invariant under a re-indexing `a : T → T` which fixes the target `t`. Let `C` be a set
of cells which contains the images under `a` of all cells other than `t`, but not `t` itself. Then
knowing the cells in `C` is as good as knowing all cells other than `t` for predicting `F (s t)`. -/
theorem condExp_comp_ae_eq_compl_of_identDistrib [IsFiniteMeasure P] {T : Type*} {s : T → Ω → E}
    (hs : ∀ c, Measurable (s c)) {a : T → T}
    (hid : IdentDistrib (fun ω c => s (a c) ω) (fun ω c => s c ω) P P) {t : T} (ht : a t = t)
    {C : Set T} (hC : a '' {t}ᶜ ⊆ C) (hC' : t ∉ C) (hF : Measurable F)
    (hFb : ∃ C, ∀ x, |F x| ≤ C) :
    P[fun ω => F (s t ω) | ⨆ c ∈ C, mE.comap (s c)] =ᵐ[P]
      P[fun ω => F (s t ω) | ⨆ c ∈ ({t}ᶜ : Set T), mE.comap (s c)] := by
  have hCt : C ⊆ {t}ᶜ := fun c hc hct => hC' (hct ▸ hc)
  have key := condExp_comp_ae_eq_of_range_subset hs (a := fun k : ({t}ᶜ : Set T) => a k)
    (a' := Subtype.val) (t := t)
    (by rw [Subtype.range_val]; rintro _ ⟨k, rfl⟩; exact hCt (hC ⟨k, k.2, rfl⟩)) hF hFb (by
      have hu : Measurable fun ξ : T → E => ((fun k : ({t}ᶜ : Set T) => ξ k), ξ t) := by fun_prop
      simpa only [Function.comp_def, ht] using hid.comp hu)
  have hr : range (fun k : ({t}ᶜ : Set T) => a k) = a '' {t}ᶜ := by
    ext x; simp
  rw [Subtype.range_val, hr] at key
  exact condExp_ae_eq_of_le_of_le (biSup_mono hC) (biSup_mono hCt)
    (iSup₂_le fun c _ => (hs c).comap_le) key

/-- **The conditional law given an exchangeable pair is symmetric.** If `((B, A), Y)` and
`((A, B), Y)` have the same law, then `condDistrib Y (A, B)` takes the same value at `(x, x')`
and at `(x', x)` for almost every `(x, x')` in the law of `(A, B)`. -/
theorem condDistrib_swap_ae_eq [IsFiniteMeasure P] {α : Type*} [MeasurableSpace α] {A B : Ω → α}
    {Y : Ω → E} (hA : Measurable A) (hB : Measurable B) (hY : Measurable Y)
    (h : IdentDistrib (fun ω => ((B ω, A ω), Y ω)) (fun ω => ((A ω, B ω), Y ω)) P P) :
    ∀ᵐ p ∂P.map (fun ω => (A ω, B ω)),
      condDistrib Y (fun ω => (A ω, B ω)) P p.swap = condDistrib Y (fun ω => (A ω, B ω)) P p := by
  set ν := condDistrib Y (fun ω => (A ω, B ω)) P with hν
  set μ := P.map fun ω => (A ω, B ω) with hμdef
  have hAB : Measurable fun ω => (A ω, B ω) := hA.prodMk hB
  set T : (α × α) × E → (α × α) × E := fun p => (p.1.swap, p.2) with hTdef
  have hT : Measurable T := by fun_prop
  have hTT : T ∘ T = id := funext fun p => by simp [hTdef]
  have hρ : μ ⊗ₘ ν = P.map fun ω => ((A ω, B ω), Y ω) :=
    compProd_map_condDistrib hAB.aemeasurable hY.aemeasurable
  have hμ : μ.map Prod.swap = μ := by
    rw [hμdef, Measure.map_map measurable_swap hAB]
    exact (h.comp measurable_fst).map_eq
  have hρT : (μ ⊗ₘ ν).map T = μ ⊗ₘ ν := by
    rw [hρ, Measure.map_map hT (hAB.prodMk hY)]
    exact h.map_eq
  have hM : (μ ⊗ₘ ν.comap Prod.swap measurable_swap).map T = μ ⊗ₘ ν := by
    have := Measure.map_compProd_comap μ ν measurable_swap
    rwa [hμ] at this
  have hM' : μ ⊗ₘ ν.comap Prod.swap measurable_swap = μ ⊗ₘ ν := by
    have h1 := congrArg (Measure.map T) hM
    rw [Measure.map_map hT hT, hTT, Measure.map_id, hρT] at h1
    exact h1
  filter_upwards [Kernel.ae_eq_of_compProd_eq hM'] with p hp
  exact hp


end ProbabilityTheory
